import OMAStatements.S_rich_words_threshold_five

/-!
# Disproof of `rich-words-threshold-five`

The answer is **no**. We construct a uniformly recurrent, aperiodic, reversal-closed infinite
word `z : ℕ → Fin 5` that is palindrome-rich (`OMA.S_rich_words_threshold_five.IsRich z`) and
satisfies `critExp z ≤ (35 / 17 : ℝ)`.

The counterexample is due to **Tomás Correia** (2026-12-08), *"A computer-assisted construction
of a five-letter rich word with critical exponent 35/17"*, Version 1.0, Zenodo DOI
`10.5281/zenodo.24967752`. Richness is proved via the characterization of **Bucci, De Luca,
Glen, and Zamboni** (2009), *"A connection between palindromic and factor complexity using
return words"*, arXiv:0802.1332 (Theorem 1.1 and Section 3.2).
-/

namespace RichWordsFiveDisproof

open OMA.S_rich_words_threshold_five

/-! ## Part 1: Morphisms `φ`, `π`, structural words `P k`, `W k`, and finite certificates -/

def phi : Fin 10 → List (Fin 10)
  | ⟨0, _⟩ => [0, 1]
  | ⟨1, _⟩ => [0, 2]
  | ⟨2, _⟩ => [0, 3]
  | ⟨3, _⟩ => [0, 4]
  | ⟨4, _⟩ => [0, 5]
  | ⟨5, _⟩ => [0, 6]
  | ⟨6, _⟩ => [0, 7]
  | ⟨7, _⟩ => [0, 8]
  | ⟨8, _⟩ => [0, 9]
  | ⟨9, _⟩ => [0, 9, 9]

def pi : Fin 10 → List (Fin 5)
  | ⟨0, _⟩ => [0, 1]
  | ⟨1, _⟩ => [0, 1, 1]
  | ⟨2, _⟩ => [0]
  | ⟨3, _⟩ => [0, 2]
  | ⟨4, _⟩ => [0, 2, 2]
  | ⟨5, _⟩ => [0, 2, 2, 3, 2, 2]
  | ⟨6, _⟩ => [0, 2, 2, 3, 4, 3, 2, 2]
  | ⟨7, _⟩ => [0, 2, 2, 3, 4, 3, 2, 2, 3, 4, 3, 4, 4, 3, 4, 3, 2, 2, 3, 4, 3, 2, 2]
  | ⟨8, _⟩ => [0, 2, 2, 3, 4, 3, 2, 2, 3, 4, 3, 4, 4, 3, 4, 3, 3, 4, 3, 4, 4, 3, 4, 3, 2, 2, 3, 4, 3, 2, 2]
  | ⟨9, _⟩ => [0, 2, 2, 3, 4, 3, 2, 2, 3, 4, 3, 4, 4, 3, 4, 3, 3, 4, 3, 4, 4, 3, 4, 3, 2, 3, 4, 3, 4, 4, 3, 4, 3, 3, 4, 3, 4, 4, 3, 4, 3, 2, 2, 3, 4, 3, 2, 2]

def applyPhi (w : List (Fin 10)) : List (Fin 10) := w.flatMap phi
def applyPi (w : List (Fin 10)) : List (Fin 5) := w.flatMap pi

def iterPhi : ℕ → List (Fin 10) → List (Fin 10)
  | 0, w => w
  | n + 1, w => iterPhi n (applyPhi w)

lemma phi_head_zero : ∀ c : Fin 10, (phi c).head? = some 0 := by decide
lemma phi_tail_ne_zero : ∀ c : Fin 10, ∀ x ∈ (phi c).tail, x ≠ 0 := by decide
lemma phi_len_ge_two : ∀ c : Fin 10, 2 ≤ (phi c).length := by decide
lemma phi_len_le_three : ∀ c : Fin 10, (phi c).length ≤ 3 := by decide
lemma phi_injective : Function.Injective phi := by decide
lemma phi_pal_append_zero : ∀ c : Fin 10, (phi c ++ [0]).reverse = phi c ++ [0] := by decide

lemma pi_head_zero : ∀ c : Fin 10, (pi c).head? = some 0 := by decide
lemma pi_tail_ne_zero : ∀ c : Fin 10, ∀ x ∈ (pi c).tail, x ≠ 0 := by decide
lemma pi_len_ge_one : ∀ c : Fin 10, 1 ≤ (pi c).length := by decide
lemma pi_len_le_48 : ∀ c : Fin 10, (pi c).length ≤ 48 := by decide
lemma pi_injective : Function.Injective pi := by decide
lemma pi_pal_append_zero : ∀ c : Fin 10, (pi c ++ [0]).reverse = pi c ++ [0] := by decide

lemma phi_cons_tail (c : Fin 10) : phi c = 0 :: (phi c).tail := by
  have h := phi_head_zero c
  cases hc : phi c with
  | nil => simp [hc] at h
  | cons a t => simp [hc] at h; simp [h]

lemma pi_cons_tail (c : Fin 10) : pi c = 0 :: (pi c).tail := by
  have h := pi_head_zero c
  cases hc : pi c with
  | nil => simp [hc] at h
  | cons a t => simp [hc] at h; simp [h]

lemma pi_tail_pal (c : Fin 10) : (pi c).tail.reverse = (pi c).tail := by
  fin_cases c <;> decide

lemma pi_reverse_eq_tail_zero (c : Fin 10) : (pi c).reverse = (pi c).tail ++ [0] := by
  fin_cases c <;> decide

lemma phi_tail_pal (c : Fin 10) : (phi c).tail.reverse = (phi c).tail := by
  fin_cases c <;> decide

lemma phi_reverse_eq_tail_zero (c : Fin 10) : (phi c).reverse = (phi c).tail ++ [0] := by
  fin_cases c <;> decide

lemma zero_not_mem_phi_tail (c : Fin 10) : (0 : Fin 10) ∉ (phi c).tail := fun h =>
  phi_tail_ne_zero c 0 h rfl

lemma zero_not_mem_pi_tail (c : Fin 10) : (0 : Fin 5) ∉ (pi c).tail := fun h =>
  pi_tail_ne_zero c 0 h rfl

lemma applyPhi_append (u v : List (Fin 10)) :
    applyPhi (u ++ v) = applyPhi u ++ applyPhi v := List.flatMap_append

lemma applyPi_append (u v : List (Fin 10)) :
    applyPi (u ++ v) = applyPi u ++ applyPi v := List.flatMap_append

lemma iterPhi_append (n : ℕ) (u v : List (Fin 10)) :
    iterPhi n (u ++ v) = iterPhi n u ++ iterPhi n v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => simp [iterPhi, applyPhi_append, ih]

lemma iterPhi_succ_right (n : ℕ) (w : List (Fin 10)) :
    iterPhi (n + 1) w = applyPhi (iterPhi n w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => exact ih (applyPhi w)

lemma applyPhi_len_ge (w : List (Fin 10)) : 2 * w.length ≤ (applyPhi w).length := by
  induction w with
  | nil => simp [applyPhi]
  | cons a t ih =>
    have hcons : (applyPhi (a :: t)).length = (phi a).length + (applyPhi t).length := by
      simp [applyPhi]
    have ha := phi_len_ge_two a
    simp only [List.length_cons]
    omega

lemma applyPhi_len_le (w : List (Fin 10)) : (applyPhi w).length ≤ 3 * w.length := by
  induction w with
  | nil => simp [applyPhi]
  | cons a t ih =>
    have hcons : (applyPhi (a :: t)).length = (phi a).length + (applyPhi t).length := by
      simp [applyPhi]
    have ha := phi_len_le_three a
    simp only [List.length_cons]
    omega

lemma applyPi_len_ge (w : List (Fin 10)) : w.length ≤ (applyPi w).length := by
  induction w with
  | nil => simp [applyPi]
  | cons a t ih =>
    have hcons : (applyPi (a :: t)).length = (pi a).length + (applyPi t).length := by
      simp [applyPi]
    have ha := pi_len_ge_one a
    simp only [List.length_cons]
    omega

lemma applyPi_len_le (w : List (Fin 10)) : (applyPi w).length ≤ 48 * w.length := by
  induction w with
  | nil => simp [applyPi]
  | cons a t ih =>
    have hcons : (applyPi (a :: t)).length = (pi a).length + (applyPi t).length := by
      simp [applyPi]
    have ha := pi_len_le_48 a
    simp only [List.length_cons]
    omega

/-! ### Structural words `P k` and `W k` -/

def P : ℕ → List (Fin 10)
  | 0 => []
  | k + 1 => P k ++ (if h : k < 10 then [⟨k, h⟩] else []) ++ P k

def W (k : Fin 10) : List (Fin 10) := 9 :: P k.val

lemma P_length : ∀ k : ℕ, k ≤ 10 → (P k).length = 2 ^ k - 1 := by
  intro k hk
  induction k with
  | zero => simp [P]
  | succ k ih =>
    have hk' : k < 10 := by omega
    simp only [P, hk', ↓reduceDIte, List.length_append, List.length_singleton]
    rw [ih (by omega)]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega

lemma P_lt : ∀ k : ℕ, k ≤ 10 → ∀ c ∈ P k, c.val < k := by
  intro k hk
  induction k with
  | zero => simp [P]
  | succ k ih =>
    have hk' : k < 10 := by omega
    intro c hc
    simp only [P, hk', ↓reduceDIte, List.mem_append, List.mem_singleton] at hc
    rcases hc with (h | h) | h
    · have := ih (by omega) c h; omega
    · subst h; change k < k + 1; omega
    · have := ih (by omega) c h; omega

lemma applyPhi_P_succ : ∀ k : ℕ, k < 9 → applyPhi (P k) ++ [0] = P (k + 1) := by
  intro k hk
  induction k with
  | zero => decide
  | succ k ih =>
    have hk' : k < 10 := by omega
    have hks : k + 1 < 10 := by omega
    have ih' := ih (by omega)
    have hphi : phi ⟨k, hk'⟩ = [0, ⟨k + 1, hks⟩] := by
      have hk9 : k < 9 := by omega
      interval_cases k <;> rfl
    change applyPhi (P k ++ (if h : k < 10 then [⟨k, h⟩] else []) ++ P k) ++ [0] =
      P (k + 1) ++ (if h : k + 1 < 10 then [⟨k + 1, h⟩] else []) ++ P (k + 1)
    simp only [hk', hks, ↓reduceDIte, applyPhi_append, show applyPhi [⟨k, hk'⟩] = [0, ⟨k + 1, hks⟩] by simp [applyPhi, hphi]]
    rw [show ([0, ⟨k + 1, hks⟩] : List (Fin 10)) = [0] ++ [⟨k + 1, hks⟩] from rfl]
    simp only [List.append_assoc]
    rw [← List.append_assoc (applyPhi (P k)) [0], ih']

lemma applyPhi_P_nine : applyPhi (P 9) ++ [0] = P 9 ++ [9] ++ P 9 := by
  have h8 : applyPhi (P 8) ++ [0] = P 9 := applyPhi_P_succ 8 (by omega)
  change applyPhi (P 8 ++ [8] ++ P 8) ++ [0] = P 9 ++ [9] ++ P 9
  simp only [applyPhi_append, show applyPhi [8] = [0] ++ [9] by rfl, List.append_assoc]
  rw [h8, ← List.append_assoc (applyPhi (P 8)) [0], h8]

lemma applyPhi_W_tail (k : Fin 10) :
    (applyPhi (W k)).tail ++ [0] = (phi k).flatMap W := by
  have h9 : applyPhi (W k) = 0 :: ([9, 9] ++ applyPhi (P k.val)) := by
    simp [W, applyPhi, phi]
  rw [h9, List.tail_cons, List.append_assoc]
  by_cases hk : k.val < 9
  · have hpk : applyPhi (P k.val) ++ [0] = P (k.val + 1) := applyPhi_P_succ k.val hk
    rw [hpk]
    have hphi : phi k = [0, ⟨k.val + 1, by omega⟩] := by
      rcases k with ⟨kv, hkv⟩
      interval_cases kv <;> rfl
    rw [hphi]
    simp [W, P, show k.val < 10 by omega]
  · have hk9 : k = 9 := Fin.ext (by omega)
    subst hk9
    change [9, 9] ++ (applyPhi (P 9) ++ [0]) = (phi 9).flatMap W
    rw [applyPhi_P_nine]
    change [9, 9] ++ (P 9 ++ [9] ++ P 9) = W 0 ++ (W 9 ++ (W 9 ++ []))
    unfold W
    change [9, 9] ++ (P 9 ++ [9] ++ P 9) = (9 :: P 0) ++ ((9 :: P 9) ++ ((9 :: P 9) ++ []))
    rw [show P 0 = [] from rfl]
    simp only [List.append_assoc, List.append_nil, List.cons_append, List.nil_append]

lemma applyPhi_P_succ_prefix : ∀ k : ℕ, k ≤ 9 → P k <+: applyPhi (P k) := by
  intro k hk
  by_cases h9 : k < 9
  · have h := applyPhi_P_succ k h9
    have hp : P k <+: applyPhi (P k) ++ [0] := by
      rw [h]; change P k <+: P k ++ (if h' : k < 10 then [⟨k, h'⟩] else []) ++ P k
      exact ⟨(if h' : k < 10 then [⟨k, h'⟩] else []) ++ P k, by simp [List.append_assoc]⟩
    have hle : (P k).length ≤ (applyPhi (P k)).length := by
      have := applyPhi_len_ge (P k); omega
    rcases hp with ⟨r, hr⟩
    cases r using List.reverseRecOn with
    | nil =>
      have : (P k).length = (applyPhi (P k)).length + 1 := by
        have := congrArg List.length hr; simp at this; omega
      omega
    | append_singleton r' x =>
      rw [← List.append_assoc] at hr
      exact ⟨r', List.append_inj_left' hr (by simp)⟩
  · have hk9 : k = 9 := by omega
    subst hk9
    have hp : P 9 <+: applyPhi (P 9) ++ [0] := by
      rw [applyPhi_P_nine]; exact ⟨[9] ++ P 9, by simp [List.append_assoc]⟩
    have hle : (P 9).length ≤ (applyPhi (P 9)).length := by
      have := applyPhi_len_ge (P 9); omega
    rcases hp with ⟨r, hr⟩
    cases r using List.reverseRecOn with
    | nil =>
      have := congrArg List.length hr; simp at this; omega
    | append_singleton r' x =>
      rw [← List.append_assoc] at hr
      exact ⟨r', List.append_inj_left' hr (by simp)⟩

/-! ### `Vec10` count vectors and the 18-seed chain check -/

structure Vec10 where
  v0 : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ
  v4 : ℤ
  v5 : ℤ
  v6 : ℤ
  v7 : ℤ
  v8 : ℤ
  v9 : ℤ
  deriving DecidableEq, Repr

namespace Vec10

def zero : Vec10 := ⟨0,0,0,0,0,0,0,0,0,0⟩

def add (a b : Vec10) : Vec10 :=
  ⟨a.v0+b.v0, a.v1+b.v1, a.v2+b.v2, a.v3+b.v3, a.v4+b.v4,
   a.v5+b.v5, a.v6+b.v6, a.v7+b.v7, a.v8+b.v8, a.v9+b.v9⟩

def sub (a b : Vec10) : Vec10 :=
  ⟨a.v0-b.v0, a.v1-b.v1, a.v2-b.v2, a.v3-b.v3, a.v4-b.v4,
   a.v5-b.v5, a.v6-b.v6, a.v7-b.v7, a.v8-b.v8, a.v9-b.v9⟩

def scale (c : ℤ) (a : Vec10) : Vec10 :=
  ⟨c*a.v0, c*a.v1, c*a.v2, c*a.v3, c*a.v4,
   c*a.v5, c*a.v6, c*a.v7, c*a.v8, c*a.v9⟩

def basis : Fin 10 → Vec10
  | ⟨0, _⟩ => ⟨1,0,0,0,0,0,0,0,0,0⟩
  | ⟨1, _⟩ => ⟨0,1,0,0,0,0,0,0,0,0⟩
  | ⟨2, _⟩ => ⟨0,0,1,0,0,0,0,0,0,0⟩
  | ⟨3, _⟩ => ⟨0,0,0,1,0,0,0,0,0,0⟩
  | ⟨4, _⟩ => ⟨0,0,0,0,1,0,0,0,0,0⟩
  | ⟨5, _⟩ => ⟨0,0,0,0,0,1,0,0,0,0⟩
  | ⟨6, _⟩ => ⟨0,0,0,0,0,0,1,0,0,0⟩
  | ⟨7, _⟩ => ⟨0,0,0,0,0,0,0,1,0,0⟩
  | ⟨8, _⟩ => ⟨0,0,0,0,0,0,0,0,1,0⟩
  | ⟨9, _⟩ => ⟨0,0,0,0,0,0,0,0,0,1⟩

def sumAll (v : Vec10) : ℤ :=
  v.v0 + v.v1 + v.v2 + v.v3 + v.v4 + v.v5 + v.v6 + v.v7 + v.v8 + v.v9

def matMul (v : Vec10) : Vec10 :=
  ⟨sumAll v, v.v0, v.v1, v.v2, v.v3, v.v4, v.v5, v.v6, v.v7, v.v8 + 2 * v.v9⟩

def hDot (v : Vec10) : ℤ :=
  2*v.v0 + 3*v.v1 + v.v2 + 2*v.v3 + 3*v.v4 + 6*v.v5 + 8*v.v6 + 23*v.v7 + 31*v.v8 + 48*v.v9

def allGe (c : ℤ) (v : Vec10) : Bool :=
  decide (c ≤ v.v0) && decide (c ≤ v.v1) && decide (c ≤ v.v2) && decide (c ≤ v.v3) && decide (c ≤ v.v4) &&
  decide (c ≤ v.v5) && decide (c ≤ v.v6) && decide (c ≤ v.v7) && decide (c ≤ v.v8) && decide (c ≤ v.v9)

def countVec : List (Fin 10) → Vec10
  | [] => zero
  | c :: t => add (basis c) (countVec t)

lemma add_zero_left (v : Vec10) : add zero v = v := by cases v; simp [add, zero]

lemma add_assoc (a b c : Vec10) : add (add a b) c = add a (add b c) := by
  cases a; cases b; cases c; simp [add]; omega

lemma countVec_append (u v : List (Fin 10)) :
    countVec (u ++ v) = add (countVec u) (countVec v) := by
  induction u with
  | nil => simp [countVec, add_zero_left]
  | cons a t ih => simp [countVec, ih, add_assoc]

lemma hDot_add (a b : Vec10) : hDot (add a b) = hDot a + hDot b := by
  cases a; cases b; simp [hDot, add]; ring

lemma hDot_countVec (w : List (Fin 10)) : hDot (countVec w) = (applyPi w).length := by
  induction w with
  | nil => simp [countVec, hDot, zero, applyPi]
  | cons a t ih =>
    have hcons : (applyPi (a :: t)).length = (pi a).length + (applyPi t).length := by
      simp [applyPi]
    rw [hcons, countVec, hDot_add, ih]
    have h2 : hDot (basis a) = (pi a).length := by fin_cases a <;> decide
    omega

lemma matMul_add (a b : Vec10) : matMul (add a b) = add (matMul a) (matMul b) := by
  cases a; cases b; simp [matMul, add, sumAll]; omega

lemma countVec_applyPhi (w : List (Fin 10)) : countVec (applyPhi w) = matMul (countVec w) := by
  induction w with
  | nil => simp [applyPhi, countVec, matMul, sumAll, zero]
  | cons a t ih =>
    have hcons : applyPhi (a :: t) = phi a ++ applyPhi t := by simp [applyPhi]
    rw [hcons, countVec_append, ih, countVec, matMul_add]
    have h2 : countVec (phi a) = matMul (basis a) := by fin_cases a <;> decide
    rw [h2]

lemma invariant_step (v r : Vec10) (b : ℤ) (hb : b ≤ 2)
    (hD : allGe 17 (sub (scale 18 r) (scale 17 v)) = true) :
    allGe 17 (sub (scale 18 (matMul r)) (scale 17 (add (matMul v) ⟨1,0,0,0,0,0,0,0,0,b⟩))) = true := by
  unfold allGe at hD ⊢
  simp only [Bool.and_eq_true, sub, scale, matMul, sumAll, add] at hD ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hD
  have h0' := of_decide_eq_true h0; have h1' := of_decide_eq_true h1
  have h2' := of_decide_eq_true h2; have h3' := of_decide_eq_true h3
  have h4' := of_decide_eq_true h4; have h5' := of_decide_eq_true h5
  have h6' := of_decide_eq_true h6; have h7' := of_decide_eq_true h7
  have h8' := of_decide_eq_true h8; have h9' := of_decide_eq_true h9
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    exact decide_eq_true (by omega)

lemma hDot_of_allGe17 (d : Vec10) (hd : allGe 17 d = true) : 833 ≤ hDot d := by
  simp only [allGe, Bool.and_eq_true, decide_eq_true_eq] at hd
  simp only [hDot]; omega

def lcsPi : ℕ → ℤ
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 7 | 7 => 15 | 8 => 24 | _ => 24

theorem lcsPi_le_24 (n : ℕ) : lcsPi n ≤ 24 := by
  match n with
  | 0|1|2|3|4|5|6|7|8 => simp [lcsPi]
  | _ + 9 => simp [lcsPi]

def aChain (i j n : ℕ) : ℤ := lcsPi ((i + n) % 9) + 1 + lcsPi ((j + n) % 9)
def bChain (i j n : ℕ) : ℤ :=
  (if (i + n) % 9 == 8 then 1 else 0) + (if (j + n) % 9 == 8 then 1 else 0)

lemma aChain_le_49 (i j n : ℕ) : aChain i j n ≤ 49 := by
  have h1 := lcsPi_le_24 ((i + n) % 9)
  have h2 := lcsPi_le_24 ((j + n) % 9)
  simp only [aChain]; omega

lemma bChain_le_2 (i j n : ℕ) : bChain i j n ≤ 2 := by
  simp only [bChain]; split_ifs <;> omega

def checkChain (i j : ℕ) (s : ℕ) (v r : Vec10) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let d := sub (scale 18 r) (scale 17 v)
    if hDot d < 17 * aChain i j s then false
    else if allGe 17 d then true
    else checkChain i j (s + 1) (add (matMul v) ⟨1,0,0,0,0,0,0,0,0, bChain i j s⟩) (matMul r) fuel

def chainV (i j s : ℕ) (v : Vec10) : ℕ → Vec10
  | 0 => v
  | t + 1 => add (matMul (chainV i j s v t)) ⟨1,0,0,0,0,0,0,0,0, bChain i j (s + t)⟩

def chainR (r : Vec10) : ℕ → Vec10
  | 0 => r
  | t + 1 => matMul (chainR r t)

lemma chainR_shift (r : Vec10) (t : ℕ) : chainR (matMul r) t = chainR r (t + 1) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [chainR, ih]

lemma chainV_shift (i j s : ℕ) (v : Vec10) (t : ℕ) :
    chainV i j (s + 1) (add (matMul v) ⟨1,0,0,0,0,0,0,0,0, bChain i j s⟩) t =
    chainV i j s v (t + 1) := by
  induction t with
  | zero => simp [chainV]
  | succ t ih => simp only [chainV, ih]; rw [show s + 1 + t = s + (t + 1) by omega]

lemma allGe17_propagate (i j s : ℕ) (v r : Vec10)
    (h0 : allGe 17 (sub (scale 18 r) (scale 17 v)) = true) :
    ∀ t : ℕ, allGe 17 (sub (scale 18 (chainR r t)) (scale 17 (chainV i j s v t))) = true := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih => exact invariant_step _ _ (bChain i j (s + t)) (bChain_le_2 _ _ _) ih

lemma checkChain_sound (i j fuel : ℕ) :
    ∀ s v r, checkChain i j s v r fuel = true →
    ∀ t : ℕ, 17 * aChain i j (s + t) ≤ hDot (sub (scale 18 (chainR r t)) (scale 17 (chainV i j s v t))) := by
  induction fuel with
  | zero => intro s v r h; simp [checkChain] at h
  | succ fuel ih =>
    intro s v r h t
    simp only [checkChain] at h
    by_cases h1 : hDot (sub (scale 18 r) (scale 17 v)) < 17 * aChain i j s
    · simp [h1] at h
    · by_cases h2 : allGe 17 (sub (scale 18 r) (scale 17 v)) = true
      · have h833 := hDot_of_allGe17 _ (allGe17_propagate i j s v r h2 t)
        have ha := aChain_le_49 i j (s + t)
        omega
      · simp [h1, h2] at h
        cases t with
        | zero => simp [chainR, chainV]; omega
        | succ t =>
          rw [← chainV_shift, ← chainR_shift, show s + (t + 1) = s + 1 + t by omega]
          exact ih (s + 1) _ _ h t

def vP : Fin 10 → Vec10
  | ⟨0, _⟩ => zero
  | ⟨1, _⟩ => ⟨1,0,0,0,0,0,0,0,0,0⟩
  | ⟨2, _⟩ => ⟨2,1,0,0,0,0,0,0,0,0⟩
  | ⟨3, _⟩ => ⟨4,2,1,0,0,0,0,0,0,0⟩
  | ⟨4, _⟩ => ⟨8,4,2,1,0,0,0,0,0,0⟩
  | ⟨5, _⟩ => ⟨16,8,4,2,1,0,0,0,0,0⟩
  | ⟨6, _⟩ => ⟨32,16,8,4,2,1,0,0,0,0⟩
  | ⟨7, _⟩ => ⟨64,32,16,8,4,2,1,0,0,0⟩
  | ⟨8, _⟩ => ⟨128,64,32,16,8,4,2,1,0,0⟩
  | ⟨9, _⟩ => ⟨256,128,64,32,16,8,4,2,1,0⟩

def vW (k : Fin 10) : Vec10 := add (basis 9) (vP k)

def sumVW_P : Fin 10 → Vec10
  | ⟨0, _⟩ => ⟨0,0,0,0,0,0,0,0,0,0⟩
  | ⟨1, _⟩ => ⟨0,0,0,0,0,0,0,0,0,1⟩
  | ⟨2, _⟩ => ⟨1,0,0,0,0,0,0,0,0,3⟩
  | ⟨3, _⟩ => ⟨4,1,0,0,0,0,0,0,0,7⟩
  | ⟨4, _⟩ => ⟨12,4,1,0,0,0,0,0,0,15⟩
  | ⟨5, _⟩ => ⟨32,12,4,1,0,0,0,0,0,31⟩
  | ⟨6, _⟩ => ⟨80,32,12,4,1,0,0,0,0,63⟩
  | ⟨7, _⟩ => ⟨192,80,32,12,4,1,0,0,0,127⟩
  | ⟨8, _⟩ => ⟨448,192,80,32,12,4,1,0,0,255⟩
  | ⟨9, _⟩ => ⟨1024,448,192,80,32,12,4,1,0,511⟩

def sumVW : List (Fin 10) → Vec10
  | [] => zero
  | c :: t => add (vW c) (sumVW t)

lemma sumVW_append (u v : List (Fin 10)) : sumVW (u ++ v) = add (sumVW u) (sumVW v) := by
  induction u with
  | nil => simp [sumVW, add_zero_left]
  | cons a t ih => simp [sumVW, ih, add_assoc]

lemma countVec_P_step : ∀ k : ℕ, (hk : k < 9) →
    vP ⟨k + 1, by omega⟩ = add (vP ⟨k, by omega⟩) (add (basis ⟨k, by omega⟩) (vP ⟨k, by omega⟩)) := by
  intro k hk; interval_cases k <;> rfl

lemma countVec_P (k : Fin 10) : countVec (P k.val) = vP k := by
  rcases k with ⟨kv, hkv⟩
  induction kv with
  | zero => rfl
  | succ kv ih =>
    have hlt : kv < 9 := by omega
    have h10 : kv < 10 := by omega
    change countVec (P kv ++ (if h : kv < 10 then [⟨kv, h⟩] else []) ++ P kv) = vP ⟨kv + 1, hkv⟩
    simp only [h10, ↓reduceDIte, countVec_append, countVec, ih (by omega)]
    rw [countVec_P_step kv hlt]
    cases basis ⟨kv, h10⟩; cases vP ⟨kv, by omega⟩; simp [add, zero]; omega

lemma countVec_W (k : Fin 10) : countVec (W k) = vW k := by
  simp [W, countVec, vW, countVec_P]

lemma sumVW_P_step : ∀ k : ℕ, (hk : k < 9) →
    sumVW_P ⟨k + 1, by omega⟩ = add (sumVW_P ⟨k, by omega⟩) (add (vW ⟨k, by omega⟩) (sumVW_P ⟨k, by omega⟩)) := by
  intro k hk; interval_cases k <;> rfl

lemma sumVW_P_eq (k : Fin 10) : sumVW (P k.val) = sumVW_P k := by
  rcases k with ⟨kv, hkv⟩
  induction kv with
  | zero => rfl
  | succ kv ih =>
    have hlt : kv < 9 := by omega
    have h10 : kv < 10 := by omega
    change sumVW (P kv ++ (if h : kv < 10 then [⟨kv, h⟩] else []) ++ P kv) = sumVW_P ⟨kv + 1, hkv⟩
    simp only [h10, ↓reduceDIte, sumVW_append, sumVW, ih (by omega)]
    rw [sumVW_P_step kv hlt]
    cases vW ⟨kv, h10⟩; cases sumVW_P ⟨kv, by omega⟩; simp [add, zero]; omega

lemma countVec_flatMap_W (w : List (Fin 10)) : countVec (w.flatMap W) = sumVW w := by
  induction w with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, countVec_append, countVec_W, sumVW, ih]

def rvecsNine : List Vec10 := (List.finRange 10).map vW
def rvecsMid (m : Fin 10) : List Vec10 :=
  ((List.finRange 10).filter (fun k => m.val ≤ k.val)).map (fun k => add (vW k) (sumVW_P m)) ++
  ((List.finRange 10).filter (fun j => j.val < m.val)).map (fun j => add (vW 9) (sumVW_P j))
def rvecsP8 : List Vec10 :=
  add (vP 8) (basis 8) :: (List.finRange 9).map (fun j => add (vW 8) (sumVW_P ⟨j.val, by omega⟩))

theorem check_seed0 : rvecsNine.all (fun r => checkChain 0 0 0 (basis 9) r 60) = true := by decide
theorem check_mid1 : (rvecsMid 1).all (fun r => checkChain 1 0 0 (add (vP 1) (basis 9)) r 60) = true := by decide
theorem check_mid2 : (rvecsMid 2).all (fun r => checkChain 2 0 0 (add (vP 2) (basis 9)) r 60) = true := by decide
theorem check_mid3 : (rvecsMid 3).all (fun r => checkChain 3 0 0 (add (vP 3) (basis 9)) r 60) = true := by decide
theorem check_mid4 : (rvecsMid 4).all (fun r => checkChain 4 0 0 (add (vP 4) (basis 9)) r 60) = true := by decide
theorem check_mid5 : (rvecsMid 5).all (fun r => checkChain 5 0 0 (add (vP 5) (basis 9)) r 60) = true := by decide
theorem check_mid6 : (rvecsMid 6).all (fun r => checkChain 6 0 0 (add (vP 6) (basis 9)) r 60) = true := by decide
theorem check_mid7 : (rvecsMid 7).all (fun r => checkChain 7 0 0 (add (vP 7) (basis 9)) r 60) = true := by decide
theorem check_mid8 : (rvecsMid 8).all (fun r => checkChain 8 0 0 (add (vP 8) (basis 9)) r 60) = true := by decide
theorem check_P8 : rvecsP8.all (fun r => checkChain 8 8 0 (vP 8) r 60) = true := by decide

end Vec10

/-! ### Left-special suffixes of `π(0..9)`, `P(0..7)` lifts, and `no0` DFS check -/

def lcsAux {α : Type*} [DecidableEq α] : List α → List α → List α
  | a :: as, b :: bs => if a = b then a :: lcsAux as bs else []
  | _, _ => []

def lcs {α : Type*} [DecidableEq α] (u v : List α) : List α :=
  (lcsAux u.reverse v.reverse).reverse

def lsWord : Fin 8 → List (Fin 5)
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [1]
  | ⟨2, _⟩ => [2]
  | ⟨3, _⟩ => [2, 2]
  | ⟨4, _⟩ => [3, 2, 2]
  | ⟨5, _⟩ => [2, 2, 3, 4, 3, 2, 2]
  | ⟨6, _⟩ => [3, 4, 3, 4, 4, 3, 4, 3, 2, 2, 3, 4, 3, 2, 2]
  | ⟨7, _⟩ => [2, 3, 4, 3, 4, 4, 3, 4, 3, 3, 4, 3, 4, 4, 3, 4, 3, 2, 2, 3, 4, 3, 2, 2]

lemma lcs_pi_len_eq : ∀ a b : Fin 10, a ≠ b →
    (lcs (pi a) (pi b)).length =
      (if (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) then 1
       else if a.val ≤ 2 ∨ b.val ≤ 2 then 0
       else Vec10.lcsPi (min a.val b.val)).toNat := by decide

lemma lcs_pi_mem_lsWord : ∀ a b : Fin 10, a ≠ b →
    ∃ i : Fin 8, lcs (pi a) (pi b) = lsWord i := by decide

lemma lcs_pi_len_lt : ∀ a b : Fin 10, a ≠ b →
    (lcs (pi a) (pi b)).length < (pi a).length := by decide

def checkBilatMask (mask : Nat) (isPal : Bool) : Bool :=
  let nE := ((List.finRange 5).flatMap fun a => (List.finRange 5).filter fun b => mask.testBit (a.val * 5 + b.val)).length
  let nL := ((List.finRange 5).filter fun a => (List.finRange 5).any fun b => mask.testBit (a.val * 5 + b.val)).length
  let nR := ((List.finRange 5).filter fun b => (List.finRange 5).any fun a => mask.testBit (a.val * 5 + b.val)).length
  let nD := ((List.finRange 5).filter fun a => mask.testBit (a.val * 5 + a.val)).length
  if isPal then (nE : ℤ) - nL - nR + 1 == (nD : ℤ) - 1
  else (nE : ℤ) - nL - nR + 1 == 0

def B_P (k : Fin 10) (a b : Fin 10) : Bool :=
  (a == k && k.val < b.val) || (b == k && k.val < a.val) || (a == 9 && b == 9)

def matchSuffix (w s : List (Fin 5)) : Option (Fin 5) :=
  if w.length < s.length && w.isSuffixOf s then
    s[s.length - w.length - 1]?
  else none

def matchPrefix (w s : List (Fin 5)) : Option (Fin 5) :=
  if w.length < s.length && w.isPrefixOf s then
    s[w.length]?
  else none

def liftMaskP (k : Fin 10) (x y : List (Fin 5)) : Nat :=
  (List.finRange 10).foldl (fun acc a =>
    match matchSuffix x (pi a) with
    | none => acc
    | some la =>
      (List.finRange 10).foldl (fun acc2 b =>
        if B_P k a b then
          match matchPrefix y ((pi b).tail ++ [0]) with
          | none => acc2
          | some rb => acc2 ||| (1 <<< (la.val * 5 + rb.val))
        else acc2) acc) 0

def isBispecialMask (mask : Nat) : Bool :=
  let nL := ((List.finRange 5).filter fun a => (List.finRange 5).any fun b => mask.testBit (a.val * 5 + b.val)).length
  let nR := ((List.finRange 5).filter fun b => (List.finRange 5).any fun a => mask.testBit (a.val * 5 + b.val)).length
  2 ≤ nL && 2 ≤ nR

def lenPiP : Fin 10 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 7
  | ⟨3, _⟩ => 15
  | ⟨4, _⟩ => 32
  | ⟨5, _⟩ => 67
  | ⟨6, _⟩ => 140
  | ⟨7, _⟩ => 288
  | ⟨8, _⟩ => 599
  | ⟨9, _⟩ => 1229

lemma lenPiP_step : ∀ k : ℕ, (hk : k < 9) →
    lenPiP ⟨k + 1, by omega⟩ = 2 * lenPiP ⟨k, by omega⟩ + (pi ⟨k, by omega⟩).length := by
  intro k hk; interval_cases k <;> rfl

lemma lenPi_P (k : Fin 10) : (applyPi (P k.val)).length = lenPiP k := by
  rcases k with ⟨kv, hkv⟩
  induction kv with
  | zero => rfl
  | succ kv ih =>
    have hlt : kv < 9 := by omega
    have h10 : kv < 10 := by omega
    change (applyPi (P kv ++ (if h : kv < 10 then [⟨kv, h⟩] else []) ++ P kv)).length = lenPiP ⟨kv + 1, hkv⟩
    simp only [h10, ↓reduceDIte, applyPi_append, List.length_append, ih (by omega)]
    have hs : (applyPi [⟨kv, h10⟩]).length = (pi ⟨kv, h10⟩).length := by simp [applyPi]
    rw [hs, lenPiP_step kv hlt]
    omega

def checkLiftsP (k : Fin 10) : Bool :=
  (List.finRange 8).all fun i =>
    (List.finRange 8).all fun j =>
      let x := lsWord i
      let y := (lsWord j).reverse
      let mask := liftMaskP k x y
      if isBispecialMask mask then
        checkBilatMask mask (i == j) &&
        (List.finRange 9).all fun m =>
          let m10 : Fin 10 := ⟨m.val, by omega⟩
          if m.val < k.val || (k.val == 0 && m.val == 0) then true
          else if x.length < (pi m10).length && x.isSuffixOf (pi m10) &&
                  y.length < (pi m10).length && y.isPrefixOf ((pi m10).tail ++ [0]) then
            decide (17 * (x.length + lenPiP k + 1 + y.length) ≤ 18 * (lenPiP k + (pi m10).length))
          else true
      else true

theorem check_liftsP_0 : checkLiftsP 0 = true := by decide
theorem check_liftsP_1 : checkLiftsP 1 = true := by decide
theorem check_liftsP_2 : checkLiftsP 2 = true := by decide
theorem check_liftsP_3 : checkLiftsP 3 = true := by decide
theorem check_liftsP_4 : checkLiftsP 4 = true := by decide
theorem check_liftsP_5 : checkLiftsP 5 = true := by decide
theorem check_liftsP_6 : checkLiftsP 6 = true := by decide
theorem check_liftsP_7 : checkLiftsP 7 = true := by decide

/-- Zero-padded words `t_i = [0] ++ (pi i).tail ++ [0]` for the `no0` DFS check. -/
def paddedPi (i : Fin 10) : List (Fin 5) := 0 :: ((pi i).tail ++ [0])

def allNo0Occs (c : Fin 5) : List (Fin 10 × ℕ) :=
  (List.finRange 10).flatMap fun i =>
    let t := paddedPi i
    (List.range t.length).filterMap fun pos =>
      if 0 < pos && pos + 1 < t.length && t[pos]? == some c then some (i, pos) else none

def no0Mask (len : ℕ) (occs : List (Fin 10 × ℕ)) : Nat :=
  occs.foldl (fun acc ⟨i, pos⟩ =>
    let t := paddedPi i
    match t[pos - 1]?, t[pos + len]? with
    | some la, some rb => acc ||| (1 <<< (la.val * 5 + rb.val))
    | _, _ => acc) 0

def isLeftSpecMask (mask : Nat) : Bool :=
  2 ≤ ((List.finRange 5).filter fun a => (List.finRange 5).any fun b => mask.testBit (a.val * 5 + b.val)).length

def checkNo0DFS (w : List (Fin 5)) (occs : List (Fin 10 × ℕ)) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let mask := no0Mask w.length occs
    if !isLeftSpecMask mask then true
    else
      let okBilat := if isBispecialMask mask then checkBilatMask mask (w.reverse == w) else true
      let okRep := occs.all fun ⟨i, p1⟩ =>
        occs.all fun ⟨j, p2⟩ =>
          if i == j && p1 < p2 && p2 < p1 + w.length then
            decide (17 * w.length ≤ 18 * (p2 - p1))
          else true
      let okRec := ([1, 2, 3, 4] : List (Fin 5)).all fun c =>
        let noccs := occs.filter fun ⟨i, pos⟩ => (paddedPi i)[pos + w.length]? == some c
        if noccs.isEmpty then true else checkNo0DFS (w ++ [c]) noccs fuel
      okBilat && okRep && okRec

theorem check_no0_1 : checkNo0DFS [1] (allNo0Occs 1) 25 = true := by decide
theorem check_no0_2 : checkNo0DFS [2] (allNo0Occs 2) 25 = true := by decide
theorem check_no0_3 : checkNo0DFS [3] (allNo0Occs 3) 25 = true := by decide
theorem check_no0_4 : checkNo0DFS [4] (allNo0Occs 4) 25 = true := by decide

/-! ### Part 5 (Root Bound): IVT on `x⁵ - 2x⁴ - 1` over `[37/18, 3]` -/

lemma exists_root_gt_37_div_18 :
    ∃ r : ℝ, 2 < r ∧ r < 3 ∧ r ^ 5 - 2 * r ^ 4 - 1 = 0 ∧
      (35 / 17 : ℝ) < 1 + 1 / (3 - r) := by
  let f : ℝ → ℝ := fun x => x ^ 5 - 2 * x ^ 4 - 1
  have hf_cont : ContinuousOn f (Set.Icc (37 / 18 : ℝ) 3) := by
    fun_prop
  have hf_lo : f (37 / 18 : ℝ) < 0 := by
    dsimp [f]; norm_num
  have hf_hi : 0 < f 3 := by
    dsimp [f]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (f (37 / 18 : ℝ)) (f 3) := ⟨hf_lo.le, hf_hi.le⟩
  obtain ⟨r, ⟨hr_lo, hr_hi⟩, hfr⟩ := intermediate_value_Icc (by norm_num : (37 / 18 : ℝ) ≤ 3) hf_cont hmem
  have hr_gt : (37 / 18 : ℝ) < r := by
    rcases eq_or_lt_of_le hr_lo with rfl | h
    · linarith
    · exact h
  have hr_lt : r < 3 := by
    rcases eq_or_lt_of_le hr_hi with rfl | h
    · linarith
    · exact h
  refine ⟨r, by linarith, hr_lt, hfr, ?_⟩
  have hden : 0 < 3 - r := by linarith
  have hlt : 3 - r < 17 / 18 := by linarith
  have hdiv : (18 / 17 : ℝ) < 1 / (3 - r) := by
    rw [lt_div_iff₀ hden]
    linarith
  linarith

/-! ## Part 2: Infinite words `u10`, `t`, `z`, structural decomposition, and `0`-delimited lifting -/

def blockEq {α : Type*} (x : ℕ → α) (i : ℕ) (w : List α) : Prop :=
  ∀ j (hj : j < w.length), x (i + j) = w[j]

def IsFactor {α : Type*} (x : ℕ → α) (w : List α) : Prop :=
  ∃ i : ℕ, blockEq x i w

lemma blockEq_nil {α : Type*} (x : ℕ → α) (i : ℕ) : blockEq x i [] := by
  intro j hj; simp at hj

lemma blockEq_append {α : Type*} {x : ℕ → α} {i : ℕ} {u v : List α} :
    blockEq x i (u ++ v) ↔ blockEq x i u ∧ blockEq x (i + u.length) v := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have := h j (by simp; omega)
      simpa [List.getElem_append_left hj] using this
    · have := h (u.length + j) (by simp; omega)
      have hlen : i + (u.length + j) = i + u.length + j := by omega
      rw [hlen] at this
      simpa [List.getElem_append_right (by omega : u.length ≤ u.length + j)] using this
  · rintro ⟨hu, hv⟩ j hj
    simp only [List.length_append] at hj
    by_cases hju : j < u.length
    · simpa [List.getElem_append_left hju] using hu j hju
    · have hsub : j - u.length < v.length := by omega
      have h1 := hv (j - u.length) hsub
      rw [show i + u.length + (j - u.length) = i + j by omega] at h1
      simpa [List.getElem_append_right (by omega : u.length ≤ j)] using h1

lemma blockEq_singleton {α : Type*} {x : ℕ → α} {i : ℕ} {a : α} :
    blockEq x i [a] ↔ x i = a := by
  constructor
  · intro h; simpa using h 0 (by simp)
  · intro h j hj
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simpa using h

lemma blockEq_cons {α : Type*} {x : ℕ → α} {i : ℕ} {a : α} {t : List α} :
    blockEq x i (a :: t) ↔ x i = a ∧ blockEq x (i + 1) t := by
  rw [show a :: t = [a] ++ t from rfl, blockEq_append, blockEq_singleton]
  simp

lemma IsFactor_of_append_left {α : Type*} {x : ℕ → α} {u v : List α}
    (h : IsFactor x (u ++ v)) : IsFactor x v := by
  obtain ⟨i, hi⟩ := h; exact ⟨i + u.length, (blockEq_append.mp hi).2⟩

lemma IsFactor_of_append_right {α : Type*} {x : ℕ → α} {u v : List α}
    (h : IsFactor x (u ++ v)) : IsFactor x u := by
  obtain ⟨i, hi⟩ := h; exact ⟨i, (blockEq_append.mp hi).1⟩

lemma IsFactor_of_infix {α : Type*} {x : ℕ → α} {u v : List α}
    (huv : u <:+: v) (hv : IsFactor x v) : IsFactor x u := by
  rcases huv with ⟨l, r, rfl⟩
  rw [List.append_assoc] at hv
  exact IsFactor_of_append_right (IsFactor_of_append_left hv)

lemma blockEq_eq_of_prefix {α : Type*} {x : ℕ → α} {i : ℕ} {u v : List α}
    (hp : u <+: v) (hv : blockEq x i v) : blockEq x i u := by
  rcases hp with ⟨r, rfl⟩
  exact (blockEq_append.mp hv).1

lemma blockEq_eq_of_prefix_list {α : Type*} {u v : List α} (hp : u <+: v)
    {i : ℕ} (hi : i < u.length) : v[i]'(lt_of_lt_of_le hi hp.length_le) = u[i] := by
  rcases hp with ⟨r, rfl⟩
  exact List.getElem_append_left hi

lemma blockEq_take {α : Type*} {x : ℕ → α} {i : ℕ} {w : List α} (k : ℕ)
    (h : blockEq x i w) : blockEq x i (w.take k) := by
  intro j hj
  simp only [List.length_take] at hj
  have h1 := h j (by omega)
  simpa [List.getElem_take] using h1

lemma blockEq_drop {α : Type*} {x : ℕ → α} {i : ℕ} {w : List α} (k : ℕ)
    (h : blockEq x i w) : blockEq x (i + k) (w.drop k) := by
  intro j hj
  simp only [List.length_drop] at hj
  have h1 := h (k + j) (by omega)
  rw [show i + (k + j) = i + k + j by omega] at h1
  simpa [List.getElem_drop] using h1

lemma blockEq_block {α : Type*} (x : ℕ → α) (i m : ℕ) :
    blockEq x i (List.ofFn fun k : Fin m => x (i + k)) := by
  intro j hj; simp at hj ⊢

lemma blockEq_eq_ofFn {α : Type*} {x : ℕ → α} {i : ℕ} {w : List α}
    (h : blockEq x i w) : (List.ofFn fun k : Fin w.length => x (i + k)) = w := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2; simp; exact h j h2

lemma applyPhi_prefix_mono {u v : List (Fin 10)} (h : u <+: v) :
    applyPhi u <+: applyPhi v := by
  rcases h with ⟨r, rfl⟩; exact ⟨applyPhi r, by rw [applyPhi_append]⟩

lemma iterPhi_prefix_mono (n : ℕ) {u v : List (Fin 10)} (h : u <+: v) :
    iterPhi n u <+: iterPhi n v := by
  induction n generalizing u v with
  | zero => exact h
  | succ n ih => exact ih (applyPhi_prefix_mono h)

lemma iterPhi_zero_prefix_succ (n : ℕ) : iterPhi n [0] <+: iterPhi (n + 1) [0] := by
  induction n with
  | zero => exact ⟨[1], rfl⟩
  | succ n ih =>
    conv_rhs => rw [iterPhi_succ_right (n + 1) [0]]
    conv_lhs => rw [iterPhi_succ_right n [0]]
    exact applyPhi_prefix_mono ih

lemma iterPhi_zero_prefix_of_le {m n : ℕ} (h : m ≤ n) : iterPhi m [0] <+: iterPhi n [0] := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (iterPhi_zero_prefix_succ _)

lemma iterPhi_zero_len_ge (n : ℕ) : 2 ^ n ≤ (iterPhi n [0]).length := by
  induction n with
  | zero => simp [iterPhi]
  | succ n ih =>
    rw [iterPhi_succ_right]
    have := applyPhi_len_ge (iterPhi n [0])
    have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega

/-- The infinite fixed point `u₁₀ = φ^ω(0)`. -/
def u10 (i : ℕ) : Fin 10 := (iterPhi (i + 1) [0]).getD i 0

lemma u10_eq_getElem {n i : ℕ} (hi : i < (iterPhi n [0]).length) :
    u10 i = (iterPhi n [0])[i] := by
  unfold u10
  have h1 : i < (iterPhi (i + 1) [0]).length := by
    have := iterPhi_zero_len_ge (i + 1)
    have : i < 2 ^ (i + 1) := lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < 2)) (by
      exact Nat.pow_le_pow_right (by omega) (by omega))
    omega
  rw [List.getD_eq_getElem _ _ h1]
  rcases le_total n (i + 1) with hle | hle
  · exact blockEq_eq_of_prefix_list (iterPhi_zero_prefix_of_le hle) hi
  · exact (blockEq_eq_of_prefix_list (iterPhi_zero_prefix_of_le hle) h1).symm

lemma blockEq_u10_iterPhi (n : ℕ) : blockEq u10 0 (iterPhi n [0]) := by
  intro j hj; simpa using u10_eq_getElem hj

/-- Cumulative length of `θ` on the first `k` letters of `x`. -/
def prefixLen {α : Type*} (θ : Fin 10 → List α) (x : ℕ → Fin 10) : ℕ → ℕ
  | 0 => 0
  | k + 1 => prefixLen θ x k + (θ (x k)).length

lemma prefixLen_add {α : Type*} (θ : Fin 10 → List α) (x : ℕ → Fin 10) (k m : ℕ) :
    prefixLen θ x (k + m) = prefixLen θ x k + ((List.ofFn fun j : Fin m => x (k + j)).flatMap θ).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show k + (m + 1) = (k + m) + 1 by omega, prefixLen, ih, List.ofFn_succ',
      List.concat_eq_append, List.flatMap_append, List.length_append]
    simp only [List.flatMap_singleton, Fin.val_castSucc, Fin.val_last]
    omega

lemma prefixLen_eq_flatMap_len {α : Type*} (θ : Fin 10 → List α) (x : ℕ → Fin 10) (k : ℕ) :
    prefixLen θ x k = ((List.ofFn fun j : Fin k => x j).flatMap θ).length := by
  simpa [prefixLen] using prefixLen_add θ x 0 k

lemma prefixLen_strictMono {α : Type*} {θ : Fin 10 → List α} (hpos : ∀ c, 1 ≤ (θ c).length)
    (x : ℕ → Fin 10) : StrictMono (prefixLen θ x) := by
  intro a b hab
  induction hab with
  | refl => rw [prefixLen]; have := hpos (x a); omega
  | @step m _ ih => rw [prefixLen]; have := hpos (x m); omega

lemma prefixLen_ge {α : Type*} {θ : Fin 10 → List α} (hpos : ∀ c, 1 ≤ (θ c).length)
    (x : ℕ → Fin 10) (k : ℕ) : k ≤ prefixLen θ x k := by
  induction k with
  | zero => simp [prefixLen]
  | succ k ih => rw [prefixLen]; have := hpos (x k); omega

/-- `y` is the infinite image of `x` under `θ`. -/
def IsImage {α : Type*} (θ : Fin 10 → List α) (x : ℕ → Fin 10) (y : ℕ → α) : Prop :=
  ∀ k, blockEq y (prefixLen θ x k) (θ (x k))

lemma IsImage_blockEq_flatMap {α : Type*} {θ : Fin 10 → List α} {x : ℕ → Fin 10} {y : ℕ → α}
    (hy : IsImage θ x y) (k : ℕ) (w : List (Fin 10)) (hw : blockEq x k w) :
    blockEq y (prefixLen θ x k) (w.flatMap θ) := by
  induction w generalizing k with
  | nil => exact blockEq_nil _ _
  | cons a t ih =>
    rw [blockEq_cons] at hw
    rw [List.flatMap_cons, blockEq_append]
    refine ⟨?_, ?_⟩
    · have := hy k; rwa [hw.1] at this
    · have hplen : prefixLen θ x k + (θ a).length = prefixLen θ x (k + 1) := by
        simp [prefixLen, hw.1]
      rw [hplen]
      exact ih (k + 1) hw.2

lemma u10_isImage_phi : IsImage phi u10 u10 := by
  intro k
  have hklen : k + 1 ≤ (iterPhi (k + 1) [0]).length := by
    have := iterPhi_zero_len_ge (k + 1)
    have : k < 2 ^ (k + 1) := lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < 2)) (by
      exact Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have hp : blockEq u10 0 (applyPhi (iterPhi (k + 1) [0])) := by
    rw [← iterPhi_succ_right]; exact blockEq_u10_iterPhi (k + 2)
  have hblk := blockEq_u10_iterPhi (k + 1)
  have heq : iterPhi (k + 1) [0] = (List.ofFn fun j : Fin k => u10 j) ++ [u10 k] ++
      (iterPhi (k + 1) [0]).drop (k + 1) := by
    have hsplit : iterPhi (k + 1) [0] = (iterPhi (k + 1) [0]).take (k + 1) ++ (iterPhi (k + 1) [0]).drop (k + 1) :=
      (List.take_append_drop _ _).symm
    have h1 : (iterPhi (k + 1) [0]).take (k + 1) = (iterPhi (k + 1) [0]).take k ++ [(iterPhi (k + 1) [0])[k]] :=
      List.take_succ_eq_append_getElem (l := iterPhi (k + 1) [0]) (i := k) (by omega)
    have h2 : (iterPhi (k + 1) [0]).take k = List.ofFn fun j : Fin k => u10 j := by
      have := (blockEq_eq_ofFn (blockEq_take k hblk)).symm
      rw [show ((iterPhi (k + 1) [0]).take k).length = k by simp; omega] at this
      simpa using this
    have h3 : (iterPhi (k + 1) [0])[k] = u10 k := (u10_eq_getElem (by omega)).symm
    rw [h1, h2, h3] at hsplit
    exact hsplit
  rw [heq, applyPhi_append, applyPhi_append, blockEq_append, blockEq_append] at hp
  have hlen : 0 + (applyPhi (List.ofFn fun j : Fin k => u10 j)).length = prefixLen phi u10 k := by
    simp [applyPhi, prefixLen_eq_flatMap_len]
  rw [hlen] at hp
  have hp12 := hp.1.2
  intro j hj
  simpa [applyPhi] using hp12 j (by simpa [applyPhi] using hj)

lemma isImage_find_block {α : Type*} {θ : Fin 10 → List α} (hpos : ∀ c, 1 ≤ (θ c).length)
    (x : ℕ → Fin 10) (i : ℕ) :
    ∃ k : ℕ, prefixLen θ x k ≤ i ∧ i < prefixLen θ x (k + 1) := by
  have hmono := prefixLen_strictMono hpos x
  induction i with
  | zero => exact ⟨0, by simp [prefixLen], by simp [prefixLen]; have := hpos (x 0); omega⟩
  | succ i ih =>
    obtain ⟨k, hk1, hk2⟩ := ih
    by_cases hlt : i + 1 < prefixLen θ x (k + 1)
    · exact ⟨k, by omega, hlt⟩
    · refine ⟨k + 1, by omega, ?_⟩
      change i + 1 < prefixLen θ x (k + 1) + (θ (x (k + 1))).length
      have := hpos (x (k + 1))
      omega

/-- The infinite word `z : ℕ → Fin 5`, image of `u₁₀` under `π`. -/
noncomputable def z (i : ℕ) : Fin 5 :=
  let k := Nat.find (isImage_find_block pi_len_ge_one u10 i)
  (pi (u10 k)).getD (i - prefixLen pi u10 k) 0

lemma z_isImage_pi : IsImage pi u10 z := by
  intro k j hj
  unfold z
  set i := prefixLen pi u10 k + j
  have hspec := Nat.find_spec (isImage_find_block pi_len_ge_one u10 i)
  have hkeq : Nat.find (isImage_find_block pi_len_ge_one u10 i) = k := by
    set k' := Nat.find (isImage_find_block pi_len_ge_one u10 i)
    have h1 : prefixLen pi u10 k' ≤ i := hspec.1
    have h2 : i < prefixLen pi u10 (k' + 1) := hspec.2
    have h3 : prefixLen pi u10 k ≤ i := by omega
    have h4 : i < prefixLen pi u10 (k + 1) := by simp [prefixLen]; omega
    have hmono := prefixLen_strictMono pi_len_ge_one u10
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : prefixLen pi u10 (k' + 1) ≤ prefixLen pi u10 k := hmono.monotone (by omega)
      omega
    · have : prefixLen pi u10 (k + 1) ≤ prefixLen pi u10 k' := hmono.monotone (by omega)
      omega
  change (pi (u10 (Nat.find _))).getD (i - prefixLen pi u10 (Nat.find _)) 0 = (pi (u10 k))[j]
  rw [hkeq, show i - prefixLen pi u10 k = j by omega, List.getD_eq_getElem _ _ hj]

/-! ### General `0`-delimited decoding and bilateral lifting theorem -/

structure ZeroDelim {α : Type*} (θ : Fin 10 → List α) (z0 : α) : Prop where
  head_eq : ∀ c, (θ c).head? = some z0
  tail_not_mem : ∀ c, z0 ∉ (θ c).tail
  inj : Function.Injective θ

lemma ZeroDelim.pos {α : Type*} {θ : Fin 10 → List α} {z0 : α} (h : ZeroDelim θ z0) (c : Fin 10) :
    1 ≤ (θ c).length := by
  have hh := h.head_eq c
  cases hc : θ c with
  | nil => simp [hc] at hh
  | cons a t => simp

lemma ZeroDelim.cons_tail {α : Type*} {θ : Fin 10 → List α} {z0 : α} (h : ZeroDelim θ z0) (c : Fin 10) :
    θ c = z0 :: (θ c).tail := by
  have hh := h.head_eq c
  cases hc : θ c with
  | nil => simp [hc] at hh
  | cons a t => simp [hc] at hh; simp [hh]

lemma ZeroDelim.tail_len {α : Type*} {θ : Fin 10 → List α} {z0 : α} (_h : ZeroDelim θ z0) (c : Fin 10) :
    (θ c).tail.length = (θ c).length - 1 := List.length_tail

lemma ZeroDelim.getElem_zero {α : Type*} {θ : Fin 10 → List α} {z0 : α} (h : ZeroDelim θ z0) (c : Fin 10) :
    (θ c)[0]'(h.pos c) = z0 := by
  have hc := congrArg (fun l => l[0]?) (h.cons_tail c)
  rw [List.getElem?_eq_getElem (h.pos c)] at hc
  simpa using hc

lemma ZeroDelim.getElem_succ {α : Type*} {θ : Fin 10 → List α} {z0 : α} (h : ZeroDelim θ z0) (c : Fin 10)
    (j : ℕ) (hj : j < (θ c).tail.length) :
    (θ c)[j + 1]'(by rw [List.length_tail] at hj; omega) = (θ c).tail[j] := by
  have hc := congrArg (fun l => l[j + 1]?) (h.cons_tail c)
  rw [List.getElem?_eq_getElem (by rw [List.length_tail] at hj; omega)] at hc
  have h2 : (z0 :: (θ c).tail)[j + 1]? = some (θ c).tail[j] := List.getElem?_eq_getElem hj
  rw [h2] at hc
  exact Option.some.inj hc

lemma zeroDelim_phi : ZeroDelim phi 0 :=
  ⟨phi_head_zero, zero_not_mem_phi_tail, phi_injective⟩

lemma zeroDelim_pi : ZeroDelim pi 0 :=
  ⟨pi_head_zero, zero_not_mem_pi_tail, pi_injective⟩

lemma IsImage_eq_zero_iff {α : Type*} {θ : Fin 10 → List α} {z0 : α} (hd : ZeroDelim θ z0)
    {x : ℕ → Fin 10} {y : ℕ → α} (hy : IsImage θ x y) (i : ℕ) :
    y i = z0 ↔ ∃ k, i = prefixLen θ x k := by
  constructor
  · intro hi
    obtain ⟨k, hk1, hk2⟩ := isImage_find_block hd.pos x i
    set j := i - prefixLen θ x k
    have hj : j < (θ (x k)).length := by simp [prefixLen] at hk2; omega
    have hval := hy k j hj
    rw [show prefixLen θ x k + j = i by omega, hi] at hval
    cases hj0 : j with
    | zero => exact ⟨k, by omega⟩
    | succ j' =>
      exfalso
      have hj' : j' < (θ (x k)).tail.length := by rw [hd.tail_len]; omega
      have hmem : z0 ∈ (θ (x k)).tail := by
        rw [List.mem_iff_getElem]
        refine ⟨j', hj', ?_⟩
        rw [← hd.getElem_succ (x k) j' hj']
        simpa [hj0] using hval.symm
      exact hd.tail_not_mem (x k) hmem
  · rintro ⟨k, rfl⟩
    have hval := hy k 0 (hd.pos (x k))
    rw [Nat.add_zero] at hval
    rw [hval, hd.getElem_zero]

lemma IsImage_decode_exact {α : Type*} {θ : Fin 10 → List α} {z0 : α} (hd : ZeroDelim θ z0)
    {x : ℕ → Fin 10} {y : ℕ → α} (hy : IsImage θ x y) (k : ℕ) (v : List (Fin 10))
    (h : blockEq y (prefixLen θ x k) (v.flatMap θ ++ [z0])) :
    blockEq x k v := by
  induction v generalizing k with
  | nil => exact blockEq_nil _ _
  | cons a t ih =>
    have hflat : (a :: t).flatMap θ ++ [z0] = θ a ++ (t.flatMap θ ++ [z0]) := by
      simp [List.flatMap_cons, List.append_assoc]
    rw [hflat, blockEq_append] at h
    have hnext_z0 : y (prefixLen θ x k + (θ a).length) = z0 := by
      have := h.2 0 (by simp)
      have hh : (t.flatMap θ ++ [z0])[0]'(by simp) = z0 := by
        cases t with
        | nil => simp
        | cons b t' =>
          have hpos_b := hd.pos b
          have hgz := hd.getElem_zero b
          have hlt : 0 < (θ b).length := by omega
          simpa [List.flatMap_cons, List.append_assoc, List.getElem_append_left hlt] using hgz
      simpa [hh] using this
    have hlen_eq : (θ a).length = (θ (x k)).length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · set j := (θ a).length
        have hpos_a := hd.pos a
        have hval := hy k j hlt
        rw [hnext_z0] at hval
        have hj' : j - 1 < (θ (x k)).tail.length := by rw [hd.tail_len]; omega
        have hmem : z0 ∈ (θ (x k)).tail := by
          rw [List.mem_iff_getElem]
          refine ⟨j - 1, hj', ?_⟩
          rw [← hd.getElem_succ (x k) (j - 1) hj']
          simpa [show j - 1 + 1 = j by omega] using hval.symm
        exact hd.tail_not_mem (x k) hmem
      · set j := (θ (x k)).length
        have hpos_xk := hd.pos (x k)
        have hz : y (prefixLen θ x k + j) = z0 := by
          rw [show prefixLen θ x k + j = prefixLen θ x (k + 1) by rfl]
          exact (IsImage_eq_zero_iff hd hy _).mpr ⟨k + 1, rfl⟩
        have hval := h.1 j hgt
        rw [hz] at hval
        have hj' : j - 1 < (θ a).tail.length := by rw [hd.tail_len]; omega
        have hmem : z0 ∈ (θ a).tail := by
          rw [List.mem_iff_getElem]
          refine ⟨j - 1, hj', ?_⟩
          rw [← hd.getElem_succ a (j - 1) hj']
          simpa [show j - 1 + 1 = j by omega] using hval.symm
        exact hd.tail_not_mem a hmem
    have hθ_eq : θ a = θ (x k) := by
      apply List.ext_getElem hlen_eq
      intro j h1 h2
      have hv1 := h.1 j h1
      have hv2 := hy k j h2
      exact hv1.symm.trans hv2
    have ha_eq : x k = a := (hd.inj hθ_eq).symm
    rw [blockEq_cons]
    refine ⟨ha_eq, ?_⟩
    have hp : prefixLen θ x k + (θ a).length = prefixLen θ x (k + 1) := by
      simp [prefixLen, ha_eq]
    rw [hp] at h
    exact ih (k + 1) h.2

/-- Match `w` as a proper suffix of `s`, returning the preceding letter. -/
def matchSuffixGen {α : Type*} [DecidableEq α] (w s : List α) : Option α :=
  if w.length < s.length && w.isSuffixOf s then s[s.length - w.length - 1]? else none

/-- Match `w` as a proper prefix of `s`, returning the following letter. -/
def matchPrefixGen {α : Type*} [DecidableEq α] (w s : List α) : Option α :=
  if w.length < s.length && w.isPrefixOf s then s[w.length]? else none

lemma matchSuffixGen_eq_some_iff {α : Type*} [DecidableEq α] (w s : List α) (la : α) :
    matchSuffixGen w s = some la ↔ ∃ p, s = p ++ [la] ++ w := by
  unfold matchSuffixGen
  constructor
  · intro h
    split_ifs at h with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.isSuffixOf_iff_suffix] at hcond
      rcases hcond.2 with ⟨pre, rfl⟩
      have hlen : (pre ++ w).length - w.length - 1 = pre.length - 1 := by simp
      rw [hlen] at h
      have hpre_pos : 0 < pre.length := by simp at hcond; omega
      have hget : (pre ++ w)[pre.length - 1]? = some pre[pre.length - 1] := by
        rw [List.getElem?_append_left (by omega)]
        exact List.getElem?_eq_getElem (by omega)
      rw [hget] at h
      have hla : pre[pre.length - 1] = la := Option.some.inj h
      refine ⟨pre.dropLast, ?_⟩
      have hdp : pre = pre.dropLast ++ [pre[pre.length - 1]] := by
        have hne : pre ≠ [] := by intro he; simp [he] at hpre_pos
        simpa [List.getLast_eq_getElem] using (List.dropLast_append_getLast hne).symm
      conv_lhs => rw [hdp, hla]
  · rintro ⟨p, rfl⟩
    have hlt : w.length < (p ++ [la] ++ w).length := by simp only [List.length_append, List.length_singleton]; omega
    have hsuf : w.isSuffixOf (p ++ [la] ++ w) = true := by
      rw [List.isSuffixOf_iff_suffix]; exact ⟨p ++ [la], by simp [List.append_assoc]⟩
    simp only [hlt, hsuf, decide_true, Bool.true_and, ↓reduceIte]
    have hidx : (p ++ [la] ++ w).length - w.length - 1 = p.length := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [hidx, List.getElem?_append_left (by simp only [List.length_append, List.length_singleton]; omega),
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

lemma matchPrefixGen_eq_some_iff {α : Type*} [DecidableEq α] (w s : List α) (rb : α) :
    matchPrefixGen w s = some rb ↔ ∃ q, s = w ++ [rb] ++ q := by
  unfold matchPrefixGen
  constructor
  · intro h
    split_ifs at h with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.isPrefixOf_iff_prefix] at hcond
      rcases hcond.2 with ⟨suf, rfl⟩
      have hlen : suf.length > 0 := by simp at hcond; omega
      rw [List.getElem?_append_right (by omega), show w.length - w.length = 0 by omega,
        List.getElem?_eq_getElem hlen] at h
      have hrb : suf[0] = rb := Option.some.inj h
      cases suf with
      | nil => simp at hlen
      | cons b q =>
        simp at hrb; subst hrb
        exact ⟨q, by simp [List.append_assoc]⟩
  · rintro ⟨q, rfl⟩
    have hlt : w.length < (w ++ [rb] ++ q).length := by simp
    have hpre : w.isPrefixOf (w ++ [rb] ++ q) = true := by
      rw [List.isPrefixOf_iff_prefix]; exact ⟨[rb] ++ q, by simp [List.append_assoc]⟩
    simp only [hlt, hpre, decide_true, Bool.true_and, ↓reduceIte]
    rw [List.append_assoc, List.getElem?_append_right (by omega)]
    simp

lemma blockEq_suffix_in_prev {α : Type*} {θ : Fin 10 → List α} {z0 : α} (hd : ZeroDelim θ z0)
    [DecidableEq α] {x : ℕ → Fin 10} {y : ℕ → α} (hy : IsImage θ x y)
    {k : ℕ} (hk : 1 ≤ k) {sx : List α} (hnsx : z0 ∉ sx) {la : α}
    (hsx : blockEq y (prefixLen θ x k - sx.length - 1) (la :: sx))
    (hpos : sx.length + 1 ≤ prefixLen θ x k) :
    matchSuffixGen sx (θ (x (k - 1))) = some la := by
  have hplen : prefixLen θ x k = prefixLen θ x (k - 1) + (θ (x (k - 1))).length := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, prefixLen]
  have hlt : sx.length < (θ (x (k - 1))).length := by
    by_contra hge; push Not at hge
    have hlen_pos := hd.pos (x (k - 1))
    set idx := (θ (x (k - 1))).length
    have h1 : prefixLen θ x k - sx.length - 1 + (sx.length + 1 - idx) = prefixLen θ x (k - 1) := by
      omega
    have hget := hsx (sx.length + 1 - idx) (by simp; omega)
    rw [h1] at hget
    have hz : y (prefixLen θ x (k - 1)) = z0 := (IsImage_eq_zero_iff hd hy _).mpr ⟨k - 1, rfl⟩
    rw [hz] at hget
    have hpos_j : sx.length + 1 - idx < (la :: sx).length := by simp; omega
    by_cases heq : sx.length + 1 - idx = 0
    · -- then sx.length = idx - 1, wait: hge says idx ≤ sx.length, contradiction!
      omega
    · have hmem : z0 ∈ sx := by
        rw [List.mem_iff_getElem]
        refine ⟨sx.length - idx, ?_, ?_⟩
        · omega
        · have : (la :: sx)[sx.length + 1 - idx] = sx[sx.length - idx]'(by omega) := by
            have : sx.length + 1 - idx = (sx.length - idx) + 1 := by omega
            simp [this]
          rw [← this]; exact hget.symm
      exact hnsx hmem
  rw [matchSuffixGen_eq_some_iff]
  set p_len := (θ (x (k - 1))).length - sx.length - 1
  refine ⟨(θ (x (k - 1))).take p_len, ?_⟩
  apply List.ext_getElem
  · simp [p_len]; omega
  · intro j h1 h2
    have hlen_eq : (θ (x (k - 1))).length = p_len + 1 + sx.length := by omega
    have hyj := hy (k - 1) j h1
    by_cases hjp : j < p_len
    · rw [List.getElem_of_eq (List.append_assoc _ _ _) h2, List.getElem_append_left (by simp; omega), List.getElem_take]
    · by_cases hjeq : j = p_len
      · subst hjeq
        have hget := hsx 0 (by simp)
        rw [Nat.add_zero] at hget
        have hpos_eq : prefixLen θ x k - sx.length - 1 = prefixLen θ x (k - 1) + p_len := by omega
        rw [hpos_eq] at hget
        have hres : (θ (x (k - 1)))[p_len] = la := hyj.symm.trans hget
        rw [List.getElem_of_eq (List.append_assoc _ _ _) h2, List.getElem_append_right (by simp)]
        simp [show p_len - min p_len (θ (x (k - 1))).length = 0 by omega, hres]
      · set j' := j - p_len - 1
        have hj' : j' < sx.length := by omega
        have hget := hsx (j' + 1) (by simp; omega)
        have hpos_eq : prefixLen θ x k - sx.length - 1 + (j' + 1) = prefixLen θ x (k - 1) + j := by omega
        rw [hpos_eq] at hget
        have hres : (θ (x (k - 1)))[j] = sx[j'] := hyj.symm.trans hget
        rw [List.getElem_of_eq (List.append_assoc _ _ _) h2, List.getElem_append_right (by simp; omega)]
        have hlen_t : ((θ (x (k - 1))).take p_len).length = p_len := by simp; omega
        have hres2 : ([la] ++ sx)[j - ((θ (x (k - 1))).take p_len).length]'(by simp [hlen_t]; omega) = sx[j'] := by
          rw [List.getElem_append_right (by simp only [List.length_singleton]; omega)]
          have hsub : j - ((θ (x (k - 1))).take p_len).length - 1 = j' := by omega
          congr 1
        exact hres.trans hres2.symm

lemma blockEq_prefix_in_next {α : Type*} {θ : Fin 10 → List α} {z0 : α} (hd : ZeroDelim θ z0)
    [DecidableEq α] {x : ℕ → Fin 10} {y : ℕ → α} (hy : IsImage θ x y)
    {m : ℕ} {py : List α} (hnpy : z0 ∉ py) {rb : α}
    (hpy : blockEq y (prefixLen θ x m + 1) (py ++ [rb])) :
    matchPrefixGen py ((θ (x m)).tail ++ [z0]) = some rb := by
  have htlen : (θ (x m)).tail.length = (θ (x m)).length - 1 := hd.tail_len (x m)
  have hlt : py.length < ((θ (x m)).tail ++ [z0]).length := by
    by_contra hge; push Not at hge
    simp only [List.length_append, List.length_singleton] at hge
    set j := (θ (x m)).tail.length
    have hpos_xm := hd.pos (x m)
    have hz : y (prefixLen θ x m + 1 + j) = z0 := by
      have : prefixLen θ x m + 1 + j = prefixLen θ x (m + 1) := by simp [prefixLen, htlen]; omega
      rw [this]; exact (IsImage_eq_zero_iff hd hy _).mpr ⟨m + 1, rfl⟩
    have hget := hpy j (by simp; omega)
    rw [hz] at hget
    have hmem : z0 ∈ py := by
      rw [List.mem_iff_getElem]
      exact ⟨j, by omega, by simpa [List.getElem_append_left (by omega : j < py.length)] using hget.symm⟩
    exact hnpy hmem
  rw [matchPrefixGen_eq_some_iff]
  set q := ((θ (x m)).tail ++ [z0]).drop (py.length + 1)
  refine ⟨q, ?_⟩
  have hstep : ∀ j (hj : j < py.length + 1),
      ((θ (x m)).tail ++ [z0])[j]'(by omega) = (py ++ [rb])[j]'(by simp; omega) := by
    intro j hj
    have hget := hpy j (by simp; omega)
    by_cases hjt : j < (θ (x m)).tail.length
    · have hv := hy m (j + 1) (by omega)
      have heq_t : (θ (x m))[j + 1]'(by omega) = (θ (x m)).tail[j] := hd.getElem_succ (x m) j hjt
      rw [show prefixLen θ x m + (j + 1) = prefixLen θ x m + 1 + j by omega] at hv
      rw [List.getElem_append_left hjt, ← heq_t, ← hv, hget]
    · have hjeq : j = (θ (x m)).tail.length := by
        simp only [List.length_append, List.length_singleton] at hlt; omega
      subst hjeq
      have hz : y (prefixLen θ x m + 1 + (θ (x m)).tail.length) = z0 := by
        have : prefixLen θ x m + 1 + (θ (x m)).tail.length = prefixLen θ x (m + 1) := by
          simp [prefixLen, htlen]; have := hd.pos (x m); omega
        rw [this]; exact (IsImage_eq_zero_iff hd hy _).mpr ⟨m + 1, rfl⟩
      rw [List.getElem_append_right (Nat.le_refl _)]
      simpa [← hz] using hget
  apply List.ext_getElem
  · simp [q]; simp only [List.length_append, List.length_singleton] at hlt; omega
  · intro j h1 h2
    simp only [List.length_append, List.length_singleton] at hlt
    by_cases hj : j < py.length + 1
    · rw [List.getElem_append_left (as := py ++ [rb]) (by simp; omega)]
      exact hstep j hj
    · have hlen_p : (py ++ [rb]).length = py.length + 1 := by simp
      have hge : (py ++ [rb]).length ≤ j := by omega
      rw [List.getElem_append_right hge]
      have hql : j - (py ++ [rb]).length < q.length := by
        simp only [q, List.length_drop, List.length_append, List.length_singleton] at h1 ⊢; omega
      simp only [q, List.getElem_drop]
      congr 1; omega

/-- Exact bilateral extension characterization for any `z0`-containing factor under a `ZeroDelim` morphism! -/
theorem IsImage_bilat_iff {α : Type*} [DecidableEq α] {θ : Fin 10 → List α} {z0 : α}
    (hd : ZeroDelim θ z0) {x : ℕ → Fin 10} {y : ℕ → α} (hy : IsImage θ x y)
    (v : List (Fin 10)) (sx py : List α) (hnsx : z0 ∉ sx) (hnpy : z0 ∉ py)
    (la rb : α) :
    IsFactor y (la :: (sx ++ v.flatMap θ ++ [z0] ++ py ++ [rb])) ↔
    ∃ a b : Fin 10,
      IsFactor x (a :: (v ++ [b])) ∧
      matchSuffixGen sx (θ a) = some la ∧
      matchPrefixGen py ((θ b).tail ++ [z0]) = some rb := by
  constructor
  · rintro ⟨i, hi⟩
    rw [blockEq_cons] at hi
    rw [show sx ++ v.flatMap θ ++ [z0] ++ py ++ [rb] = sx ++ (v.flatMap θ ++ [z0]) ++ (py ++ [rb])
      by simp [List.append_assoc]] at hi
    have hsplit := blockEq_append.mp hi.2
    have hsplit1 := blockEq_append.mp hsplit.1
    have hz0 : y (i + 1 + sx.length + (v.flatMap θ).length) = z0 := by
      have := hsplit1.2 (v.flatMap θ).length (by simp)
      simpa using this
    have hz0_first : y (i + 1 + sx.length) = z0 := by
      cases v with
      | nil => simpa using hz0
      | cons c vt =>
        have hpos_c := hd.pos c
        have h0lt : 0 < (List.flatMap θ (c :: vt) ++ [z0]).length := by
          simp only [List.flatMap_cons, List.length_append, List.length_singleton]; omega
        have hval0 := hsplit1.2 0 h0lt
        rw [Nat.add_zero] at hval0
        have hgz := hd.getElem_zero c
        have heq_f : List.flatMap θ (c :: vt) ++ [z0] = θ c ++ (List.flatMap θ vt ++ [z0]) := by
          rw [List.flatMap_cons, List.append_assoc]
        have hget0 : (List.flatMap θ (c :: vt) ++ [z0])[0]'h0lt = z0 := by
          rw [List.getElem_of_eq heq_f h0lt, List.getElem_append_left (by omega)]
          exact hgz
        exact hval0.trans hget0
    obtain ⟨k, hk⟩ := (IsImage_eq_zero_iff hd hy _).mp hz0_first
    have hk_pos : 1 ≤ k := by
      by_contra h0; push Not at h0
      have hk0 : k = 0 := by omega
      subst hk0; simp [prefixLen] at hk
    have hv_fac : blockEq x k v := IsImage_decode_exact hd hy k v (hk ▸ hsplit1.2)
    have hlen_end : i + 1 + sx.length + (v.flatMap θ).length = prefixLen θ x (k + v.length) := by
      rw [hk, prefixLen_add, (blockEq_eq_ofFn hv_fac)]
    refine ⟨x (k - 1), x (k + v.length), ?_, ?_, ?_⟩
    · refine ⟨k - 1, ?_⟩
      rw [blockEq_cons, blockEq_append, blockEq_singleton]
      refine ⟨rfl, ?_, ?_⟩
      · rwa [show k - 1 + 1 = k by omega]
      · rw [show k - 1 + 1 + v.length = k + v.length by omega]
    · have hsx_blk : blockEq y (prefixLen θ x k - sx.length - 1) (la :: sx) := by
        rw [show prefixLen θ x k - sx.length - 1 = i by omega, blockEq_cons]
        exact ⟨hi.1, hsplit1.1⟩
      exact blockEq_suffix_in_prev hd hy hk_pos hnsx hsx_blk (by omega)
    · have hpy_blk : blockEq y (prefixLen θ x (k + v.length) + 1) (py ++ [rb]) := by
        have hpos : i + 1 + (sx ++ (v.flatMap θ ++ [z0])).length = prefixLen θ x (k + v.length) + 1 := by
          simp only [List.length_append, List.length_singleton]; omega
        rw [← hpos]; exact hsplit.2
      exact blockEq_prefix_in_next hd hy hnpy hpy_blk
  · rintro ⟨a, b, ⟨k, hk⟩, hsuf, hpre⟩
    rw [blockEq_cons, blockEq_append, blockEq_singleton] at hk
    rw [matchSuffixGen_eq_some_iff] at hsuf
    rw [matchPrefixGen_eq_some_iff] at hpre
    obtain ⟨pa, hpa⟩ := hsuf
    obtain ⟨qb, hqb⟩ := hpre
    have himg_a : blockEq y (prefixLen θ x k) (θ a) := by have := hy k; rwa [hk.1] at this
    have himg_v : blockEq y (prefixLen θ x (k + 1)) (v.flatMap θ) :=
      IsImage_blockEq_flatMap hy (k + 1) v hk.2.1
    have himg_b : blockEq y (prefixLen θ x (k + 1 + v.length)) (θ b) := by
      have := hy (k + 1 + v.length); rwa [hk.2.2] at this
    have himg_z : y (prefixLen θ x (k + 1 + v.length + 1)) = z0 :=
      (IsImage_eq_zero_iff hd hy _).mpr ⟨k + 1 + v.length + 1, rfl⟩
    have himg_b' : blockEq y (prefixLen θ x (k + 1 + v.length)) ([z0] ++ (py ++ [rb] ++ qb)) := by
      have h1 : blockEq y (prefixLen θ x (k + 1 + v.length)) (θ b ++ [z0]) := by
        rw [blockEq_append, blockEq_singleton]
        refine ⟨himg_b, ?_⟩
        have hlen : prefixLen θ x (k + 1 + v.length) + (θ b).length = prefixLen θ x (k + 1 + v.length + 1) := by
          simp [prefixLen, hk.2.2]
        rw [hlen]; exact himg_z
      have heq_b : θ b ++ [z0] = [z0] ++ (py ++ [rb] ++ qb) := by
        rw [hd.cons_tail b, show z0 :: (θ b).tail = [z0] ++ (θ b).tail from rfl,
          List.append_assoc, hqb]
      rwa [heq_b] at h1
    have hfull : blockEq y (prefixLen θ x k) ((pa ++ [la] ++ sx) ++ (v.flatMap θ ++ ([z0] ++ (py ++ [rb] ++ qb)))) := by
      rw [blockEq_append]
      refine ⟨by rwa [← hpa], ?_⟩
      rw [blockEq_append]
      refine ⟨?_, ?_⟩
      · have hlen : prefixLen θ x k + (pa ++ [la] ++ sx).length = prefixLen θ x (k + 1) := by
          rw [← hpa]; simp [prefixLen, hk.1]
        rw [hlen]; exact himg_v
      · have hlen : prefixLen θ x k + (pa ++ [la] ++ sx).length + (v.flatMap θ).length =
            prefixLen θ x (k + 1 + v.length) := by
          rw [← hpa, show prefixLen θ x k + (θ a).length = prefixLen θ x (k + 1) by simp [prefixLen, hk.1]]
          have hadd := prefixLen_add θ x (k + 1) v.length
          rw [blockEq_eq_ofFn hk.2.1] at hadd
          exact hadd.symm
        rw [hlen]; exact himg_b'
    refine ⟨prefixLen θ x k + pa.length, ?_⟩
    have hrearr : (pa ++ [la] ++ sx) ++ (v.flatMap θ ++ ([z0] ++ (py ++ [rb] ++ qb))) =
        pa ++ ((la :: (sx ++ v.flatMap θ ++ [z0] ++ py ++ [rb])) ++ qb) := by
      simp [List.append_assoc]
    rw [hrearr, blockEq_append, blockEq_append] at hfull
    exact hfull.2.1

/-! ### Part 2b: `t`, `u₁₀ = P 9 ++ W(t)`, bigrams `S`, `B([9])`, uniform recurrence, aperiodicity, reversal closure -/

lemma P_pal (k : ℕ) : (P k).reverse = P k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [P, List.reverse_append, ih]
    split_ifs with h <;> simp [List.append_assoc]

lemma applyPhi_append_zero_rev (w : List (Fin 10)) :
    (applyPhi w ++ [0]).reverse = applyPhi w.reverse ++ [0] := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    have hcons : applyPhi (a :: t) = phi a ++ applyPhi t := List.flatMap_cons
    rw [hcons, List.append_assoc, List.reverse_append, ih, List.reverse_cons,
      applyPhi_append, List.append_assoc]
    have hs : applyPhi [a] = phi a := by simp [applyPhi]
    rw [hs, phi_reverse_eq_tail_zero a]
    simp only [List.append_assoc, List.singleton_append]
    rw [← List.cons_append, ← phi_cons_tail a]

lemma applyPi_append_zero_rev (w : List (Fin 10)) :
    (applyPi w ++ [0]).reverse = applyPi w.reverse ++ [0] := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    have hcons : applyPi (a :: t) = pi a ++ applyPi t := List.flatMap_cons
    rw [hcons, List.append_assoc, List.reverse_append, ih, List.reverse_cons,
      applyPi_append, List.append_assoc]
    have hs : applyPi [a] = pi a := by simp [applyPi]
    rw [hs, pi_reverse_eq_tail_zero a]
    simp only [List.append_assoc, List.singleton_append]
    rw [← List.cons_append, ← pi_cons_tail a]

lemma applyPhi_flatMap_W_tail (w : List (Fin 10)) (hw : w ≠ []) :
    (applyPhi (w.flatMap W)).tail ++ [0] = (applyPhi w).flatMap W := by
  induction w with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => simpa [applyPhi] using applyPhi_W_tail a
    | cons b t' =>
      have hne : b :: t' ≠ [] := List.cons_ne_nil _ _
      have hcons_a : applyPhi (W a) = 0 :: (applyPhi (W a)).tail := by
        simp [W, applyPhi, phi]
      have hcons_b : applyPhi ((b :: t').flatMap W) = 0 :: (applyPhi ((b :: t').flatMap W)).tail := by
        simp [W, applyPhi, phi]
      have hsplit : applyPhi ((a :: b :: t').flatMap W) =
          0 :: ((applyPhi (W a)).tail ++ [0] ++ (applyPhi ((b :: t').flatMap W)).tail) := by
        rw [List.flatMap_cons, applyPhi_append]
        conv_lhs => rw [hcons_a, hcons_b]
        simp [List.append_assoc]
      rw [hsplit, List.tail_cons, List.append_assoc, ih hne, applyPhi_W_tail a]
      simp [applyPhi, List.flatMap_append]

def iterT : ℕ → List (Fin 10)
  | 0 => [9]
  | n + 1 => 9 :: applyPhi (iterT n)

lemma iterT_prefix_succ (n : ℕ) : iterT n <+: iterT (n + 1) := by
  induction n with
  | zero => exact ⟨[0, 9, 9], rfl⟩
  | succ n ih =>
    simp only [iterT]
    exact List.cons_prefix_cons.mpr ⟨rfl, applyPhi_prefix_mono ih⟩

lemma iterT_prefix_of_le {m n : ℕ} (h : m ≤ n) : iterT m <+: iterT n := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (iterT_prefix_succ _)

lemma iterT_ne_nil (n : ℕ) : iterT n ≠ [] := by
  cases n <;> simp [iterT]

lemma iterT_len_ge (n : ℕ) : n + 1 ≤ (iterT n).length := by
  induction n with
  | zero => simp [iterT]
  | succ n ih =>
    simp only [iterT, List.length_cons]
    have := applyPhi_len_ge (iterT n)
    omega

/-- The infinite word `t = 9 :: φ(t)`. -/
def tWord (i : ℕ) : Fin 10 := (iterT i).getD i 9

lemma tWord_eq_getElem {n i : ℕ} (hi : i < (iterT n).length) :
    tWord i = (iterT n)[i] := by
  unfold tWord
  have h1 : i < (iterT i).length := by have := iterT_len_ge i; omega
  rw [List.getD_eq_getElem _ _ h1]
  rcases le_total n i with hle | hle
  · exact blockEq_eq_of_prefix_list (iterT_prefix_of_le hle) hi
  · exact (blockEq_eq_of_prefix_list (iterT_prefix_of_le hle) h1).symm

lemma tWord_zero : tWord 0 = 9 := by rfl

lemma blockEq_tWord_iterT (n : ℕ) : blockEq tWord 0 (iterT n) := by
  intro j hj; simpa using tWord_eq_getElem hj

lemma tWord_isImage_phi : IsImage phi tWord (fun i => tWord (i + 1)) := by
  intro k
  have hklen : k + 1 ≤ (iterT k).length := iterT_len_ge k
  have hp : blockEq tWord 0 (9 :: applyPhi (iterT k)) := blockEq_tWord_iterT (k + 1)
  have hblk := blockEq_tWord_iterT k
  have heq : iterT k = (List.ofFn fun j : Fin k => tWord j) ++ [tWord k] ++
      (iterT k).drop (k + 1) := by
    have hsplit : iterT k = (iterT k).take (k + 1) ++ (iterT k).drop (k + 1) :=
      (List.take_append_drop _ _).symm
    have h1 : (iterT k).take (k + 1) = (iterT k).take k ++ [(iterT k)[k]] :=
      List.take_succ_eq_append_getElem (l := iterT k) (i := k) (by omega)
    have h2 : (iterT k).take k = List.ofFn fun j : Fin k => tWord j := by
      have := (blockEq_eq_ofFn (blockEq_take k hblk)).symm
      rw [show ((iterT k).take k).length = k by simp; omega] at this
      simpa using this
    have h3 : (iterT k)[k] = tWord k := (tWord_eq_getElem (by omega)).symm
    rw [h1, h2, h3] at hsplit; exact hsplit
  rw [blockEq_cons] at hp
  have hp2 := hp.2
  rw [heq, applyPhi_append, applyPhi_append, blockEq_append, blockEq_append] at hp2
  have hlen : 0 + 1 + (applyPhi (List.ofFn fun j : Fin k => tWord j)).length =
      1 + prefixLen phi tWord k := by
    simp [applyPhi, prefixLen_eq_flatMap_len]
  rw [hlen] at hp2
  have hp12 := hp2.1.2
  intro j hj
  have hval := hp12 j (by simpa [applyPhi] using hj)
  have hidx : 1 + prefixLen phi tWord k + j = prefixLen phi tWord k + j + 1 := by omega
  rw [hidx] at hval
  simpa [applyPhi] using hval

def Fseq (n : ℕ) : List (Fin 10) := P 9 ++ (iterT n).flatMap W

lemma applyPhi_Fseq_succ (n : ℕ) : applyPhi (Fseq n) ++ [0] = Fseq (n + 1) := by
  unfold Fseq
  rw [applyPhi_append]
  have hcons : applyPhi ((iterT n).flatMap W) = 0 :: (applyPhi ((iterT n).flatMap W)).tail := by
    cases ht : iterT n with
    | nil => exact absurd ht (iterT_ne_nil n)
    | cons a r =>
      have h1 : (a :: r).flatMap W = 9 :: (P a.val ++ r.flatMap W) := by
        simp only [List.flatMap_cons, W, List.cons_append]
      rw [h1]
      change phi 9 ++ applyPhi (P a.val ++ r.flatMap W) = _
      change 0 :: 9 :: 9 :: applyPhi (P a.val ++ r.flatMap W) = _
      rfl
  rw [hcons, show 0 :: (applyPhi ((iterT n).flatMap W)).tail = [0] ++ (applyPhi ((iterT n).flatMap W)).tail from rfl]
  simp only [List.append_assoc]
  rw [← List.append_assoc (applyPhi (P 9)) [0], applyPhi_P_nine, applyPhi_flatMap_W_tail _ (iterT_ne_nil n)]
  rw [show iterT (n + 1) = 9 :: applyPhi (iterT n) from rfl, List.flatMap_cons]
  have hW9 : W 9 = 9 :: P 9 := rfl
  rw [hW9]; simp only [List.cons_append, List.append_assoc, List.nil_append]

lemma iterPhi_ten_eq : iterPhi 10 [0] = Fseq 0 ++ [9, 9] := by
  have h1 : ∀ k ≤ 9, iterPhi k [0] = P k ++ (if h : k < 10 then [⟨k, h⟩] else []) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterPhi_succ_right, ih (by omega)]
      have hk9 : k < 9 := by omega
      have hk10 : k < 10 := by omega
      have hks : k + 1 < 10 := by omega
      simp only [hk10, hks, ↓reduceDIte, applyPhi_append]
      have hphi : applyPhi [⟨k, hk10⟩] = [0, ⟨k + 1, hks⟩] := by
        simp only [applyPhi, List.flatMap_singleton]
        interval_cases k <;> rfl
      rw [hphi, show ([0, ⟨k + 1, hks⟩] : List (Fin 10)) = [0] ++ [⟨k + 1, hks⟩] from rfl,
        ← List.append_assoc, applyPhi_P_succ k hk9]
  rw [iterPhi_succ_right 9 [0], h1 9 (by omega)]
  simp only [show (9 : ℕ) < 10 by omega, ↓reduceDIte, applyPhi_append]
  have h9 : applyPhi [9] = [0, 9, 9] := rfl
  rw [show (⟨9, _⟩ : Fin 10) = 9 from rfl, h9,
    show ([0, 9, 9] : List (Fin 10)) = [0] ++ [9, 9] from rfl,
    ← List.append_assoc, applyPhi_P_nine]
  simp [Fseq, iterT, W, List.append_assoc]

lemma Fseq_append_nine_prefix (n : ℕ) : Fseq n ++ [9] <+: iterPhi (n + 10) [0] := by
  induction n with
  | zero =>
    rw [iterPhi_ten_eq]; exact ⟨[9], by simp only [List.append_assoc, List.singleton_append]⟩
  | succ n ih =>
    rcases ih with ⟨r, hr⟩
    rw [show n + 1 + 10 = (n + 10) + 1 by omega, iterPhi_succ_right, ← hr,
      applyPhi_append, applyPhi_append]
    have h9 : applyPhi [9] = [0, 9, 9] := rfl
    rw [h9]
    refine ⟨[9] ++ applyPhi r, ?_⟩
    rw [← applyPhi_Fseq_succ n]; simp only [List.append_assoc, List.cons_append, List.nil_append]

lemma u10_P9_prefix : blockEq u10 0 (P 9) := by
  have hblk := blockEq_u10_iterPhi 10
  rw [iterPhi_ten_eq] at hblk
  have hF := (blockEq_append.mp hblk).1
  unfold Fseq at hF
  exact (blockEq_append.mp hF).1

lemma W_getElem_zero (c : Fin 10) : (W c)[0]'(by change 0 < (P c.val).length + 1; omega) = 9 := by
  change (9 :: P c.val)[0]'(by simp) = 9; simp only [List.getElem_cons_zero]

lemma W_getElem_succ (c : Fin 10) (j : ℕ) (hj : j < (P c.val).length) :
    (W c)[j + 1]'(by change j + 1 < (P c.val).length + 1; omega) = (P c.val)[j] := by
  change (9 :: P c.val)[j + 1]'(by simp; omega) = (P c.val)[j]; simp only [List.getElem_cons_succ]

lemma u10_W_tWord_isImage : IsImage W tWord (fun i => u10 ((P 9).length + i)) := by
  intro k
  have hklen : k + 1 ≤ (iterT k).length := iterT_len_ge k
  have hblk := blockEq_u10_iterPhi (k + 10)
  rcases Fseq_append_nine_prefix k with ⟨r, hr⟩
  rw [← hr] at hblk
  have hF := (blockEq_append.mp (blockEq_append.mp hblk).1).1
  unfold Fseq at hF
  have hW := (blockEq_append.mp hF).2
  have heq : iterT k = (List.ofFn fun j : Fin k => tWord j) ++ [tWord k] ++
      (iterT k).drop (k + 1) := by
    have hsplit : iterT k = (iterT k).take (k + 1) ++ (iterT k).drop (k + 1) :=
      (List.take_append_drop _ _).symm
    have h1 : (iterT k).take (k + 1) = (iterT k).take k ++ [(iterT k)[k]] :=
      List.take_succ_eq_append_getElem (l := iterT k) (i := k) (by omega)
    have h2 : (iterT k).take k = List.ofFn fun j : Fin k => tWord j := by
      have := (blockEq_eq_ofFn (blockEq_take k (blockEq_tWord_iterT k))).symm
      rw [show ((iterT k).take k).length = k by simp; omega] at this
      simpa using this
    have h3 : (iterT k)[k] = tWord k := (tWord_eq_getElem (by omega)).symm
    rw [h1, h2, h3] at hsplit; exact hsplit
  rw [heq, List.flatMap_append, List.flatMap_append, blockEq_append, blockEq_append] at hW
  have hlen : (List.flatMap W (List.ofFn fun j : Fin k => tWord j)).length = prefixLen W tWord k :=
    (prefixLen_eq_flatMap_len W tWord k).symm
  have hW12 := hW.1.2
  intro j hj
  have hval := hW12 j (by simpa only [List.flatMap_singleton] using hj)
  simp only [Nat.zero_add, List.flatMap_singleton] at hval
  rw [hlen, show (P 9).length + prefixLen W tWord k + j =
    (P 9).length + (prefixLen W tWord k + j) by omega] at hval
  exact hval

lemma W_pos (c : Fin 10) : 1 ≤ (W c).length := by simp [W]

lemma P_mem_nine_false {k : ℕ} (hk : k ≤ 9) : (9 : Fin 10) ∉ P k := by
  intro h; have := P_lt k (by omega) 9 h; change 9 < k at this; omega

lemma u10_eq_nine_iff (i : ℕ) :
    u10 i = 9 ↔ ∃ k, i = (P 9).length + prefixLen W tWord k := by
  constructor
  · intro hi
    by_cases hlt : i < (P 9).length
    · exfalso
      have hval := u10_P9_prefix i hlt
      rw [Nat.zero_add, hi] at hval
      have : (9 : Fin 10) ∈ P 9 := List.mem_iff_getElem.mpr ⟨i, hlt, hval.symm⟩
      exact P_mem_nine_false (le_refl 9) this
    · set i' := i - (P 9).length
      obtain ⟨k, hk1, hk2⟩ := isImage_find_block W_pos tWord i'
      set j := i' - prefixLen W tWord k
      have hj : j < (W (tWord k)).length := by simp only [prefixLen] at hk2; omega
      have hval := u10_W_tWord_isImage k j hj
      dsimp only at hval
      rw [show (P 9).length + (prefixLen W tWord k + j) = i by omega, hi] at hval
      cases hj0 : j with
      | zero => exact ⟨k, by omega⟩
      | succ j' =>
        exfalso
        have hj' : j' < (P (tWord k).val).length := by
          have : (W (tWord k)).length = (P (tWord k).val).length + 1 := rfl
          omega
        have hmem : (9 : Fin 10) ∈ P (tWord k).val :=
          List.mem_iff_getElem.mpr ⟨j', hj', by
            have hget : (W (tWord k))[j' + 1]'(by rw [← hj0]; exact hj) = (P (tWord k).val)[j'] := rfl
            rw [← hget]; simpa [hj0] using hval.symm⟩
        exact P_mem_nine_false (by omega) hmem
  · rintro ⟨k, hk⟩
    rw [hk]
    have hval := u10_W_tWord_isImage k 0 (W_pos (tWord k))
    dsimp only at hval
    rw [Nat.add_zero] at hval
    exact hval.trans (W_getElem_zero (tWord k))

/-! ### Bigram set `S` and `00 ∉ u₁₀` -/

def inS (a b : Fin 10) : Bool :=
  (a == 0 && b != 0) || (b == 0 && a != 0) || (a == 9 && b == 9)

lemma inS_phi_pair : ∀ a b : Fin 10, inS a b = true →
    ∀ j : Fin 6, ∀ (h : j.val + 1 < (phi a ++ phi b).length),
      inS (phi a ++ phi b)[j.val] (phi a ++ phi b)[j.val + 1] = true := by decide

lemma inS_phi_pair' (a b : Fin 10) (hab : inS a b = true)
    (j : ℕ) (hj : j + 1 < (phi a ++ phi b).length) :
    inS (phi a ++ phi b)[j] (phi a ++ phi b)[j + 1] = true := by
  have hle : (phi a ++ phi b).length ≤ 6 := by
    simp only [List.length_append]; have := phi_len_le_three a; have := phi_len_le_three b; omega
  exact inS_phi_pair a b hab ⟨j, by omega⟩ hj

lemma inS_phi_single : ∀ c : Fin 10, ∀ j : Fin 3, ∀ (h : j.val + 1 < (phi c).length),
    inS (phi c)[j.val] (phi c)[j.val + 1] = true := by decide

lemma iterPhi_bigrams_inS (n : ℕ) :
    ∀ j (hj : j + 1 < (iterPhi n [0]).length),
      inS (iterPhi n [0])[j] (iterPhi n [0])[j + 1] = true := by
  induction n with
  | zero => intro j hj; simp [iterPhi] at hj
  | succ n ih =>
    intro j hj
    have heq : iterPhi (n + 1) [0] = applyPhi (iterPhi n [0]) := iterPhi_succ_right n [0]
    have hj' : j + 1 < (applyPhi (iterPhi n [0])).length := by rwa [← heq]
    have hget : ∀ m (hm : m < (iterPhi (n + 1) [0]).length),
        (iterPhi (n + 1) [0])[m] = (applyPhi (iterPhi n [0]))[m]'(by rwa [← heq]) :=
      fun m hm => List.getElem_of_eq heq hm
    rw [hget j (by omega), hget (j + 1) hj]
    set w := iterPhi n [0]
    have hstep : ∀ (l : List (Fin 10)),
        (∀ j (hj : j + 1 < l.length), inS l[j] l[j + 1] = true) →
        ∀ j (hj : j + 1 < (applyPhi l).length),
          inS (applyPhi l)[j] (applyPhi l)[j + 1] = true := by
      intro l
      induction l with
      | nil => intro _ j hj; simp [applyPhi] at hj
      | cons a r ihr =>
        intro hl j hj
        cases r with
        | nil =>
          have hj' : j + 1 < (phi a).length := by simpa [applyPhi] using hj
          have hle : (phi a).length ≤ 3 := phi_len_le_three a
          simpa [applyPhi] using inS_phi_single a ⟨j, by omega⟩ hj'
        | cons b r' =>
          have hab : inS a b = true := hl 0 (by simp)
          have hr' : ∀ k (hk : k + 1 < (b :: r').length), inS (b :: r')[k] (b :: r')[k + 1] = true :=
            fun k hk => hl (k + 1) (by simp at hk ⊢; omega)
          have hcons : applyPhi (a :: b :: r') = phi a ++ applyPhi (b :: r') := List.flatMap_cons
          have hj' : j + 1 < (phi a ++ applyPhi (b :: r')).length := by rwa [← hcons]
          have hget_eq : ∀ m (hm : m < (applyPhi (a :: b :: r')).length),
              (applyPhi (a :: b :: r'))[m] = (phi a ++ applyPhi (b :: r'))[m]'(by rwa [← hcons]) :=
            fun m hm => List.getElem_of_eq hcons hm
          rw [hget_eq j (by omega), hget_eq (j + 1) hj]
          by_cases h1 : j + 1 < (phi a ++ phi b).length
          · have hpre : phi a ++ phi b <+: phi a ++ applyPhi (b :: r') := by
              rw [show applyPhi (b :: r') = phi b ++ applyPhi r' from List.flatMap_cons,
                ← List.append_assoc]
              exact ⟨applyPhi r', rfl⟩
            rw [blockEq_eq_of_prefix_list hpre (by omega),
              blockEq_eq_of_prefix_list hpre h1]
            exact inS_phi_pair' a b hab j h1
          · have hlen_b := phi_len_ge_two b
            have hge : (phi a).length ≤ j := by simp only [List.length_append] at h1; omega
            have hsub : j - (phi a).length + 1 < (applyPhi (b :: r')).length := by
              simp only [List.length_append] at hj'; omega
            rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
            have hidx : j + 1 - (phi a).length = j - (phi a).length + 1 := by omega
            have hres := ihr hr' (j - (phi a).length) hsub
            simpa [hidx] using hres
    exact hstep w ih j hj'

lemma u10_bigram_inS (i : ℕ) : inS (u10 i) (u10 (i + 1)) = true := by
  have hlen : i + 2 ≤ (iterPhi (i + 2) [0]).length := by
    have := iterPhi_zero_len_ge (i + 2)
    have : i + 1 < 2 ^ (i + 2) := lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < 2)) (by
      exact Nat.pow_le_pow_right (by omega) (by omega))
    omega
  rw [u10_eq_getElem (by omega : i < (iterPhi (i + 2) [0]).length),
    u10_eq_getElem (by omega : i + 1 < (iterPhi (i + 2) [0]).length)]
  exact iterPhi_bigrams_inS (i + 2) i (by omega)

lemma zero_zero_not_factor_u10 : ¬ IsFactor u10 [0, 0] := by
  rintro ⟨i, hi⟩
  have h0 : u10 i = 0 := by simpa using hi 0 (by simp)
  have h1 : u10 (i + 1) = 0 := by simpa using hi 1 (by simp)
  have hb := u10_bigram_inS i
  rw [h0, h1] at hb; simp [inS] at hb

lemma tWord_all_letters (c : Fin 10) : IsFactor tWord [c] := by
  suffices h : ∃ n, c ∈ iterT n by
    obtain ⟨n, hn⟩ := h
    rw [List.mem_iff_getElem] at hn
    obtain ⟨j, hj, hcj⟩ := hn
    exact ⟨j, blockEq_singleton.mpr ((tWord_eq_getElem hj).trans hcj)⟩
  have hmem_phi : ∀ (n : ℕ) (a x : Fin 10), a ∈ iterT n → x ∈ phi a → x ∈ iterT (n + 1) := by
    intro n a x ha hx
    exact List.mem_cons_of_mem 9 (List.mem_flatMap.mpr ⟨a, ha, hx⟩)
  have hle8 : ∀ k, (hk : k ≤ 8) → (⟨k, by omega⟩ : Fin 10) ∈ iterT (k + 1) := by
    intro k hk
    induction k with
    | zero => exact hmem_phi 0 9 0 (by simp [iterT]) (by decide)
    | succ k ih =>
      refine hmem_phi (k + 1) ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (ih (by omega)) ?_
      have hphi : phi ⟨k, by omega⟩ = [0, ⟨k + 1, by omega⟩] := by
        have hk8 : k < 8 := by omega
        match k, hk8 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      rw [hphi]; simp
  by_cases h9 : c.val = 9
  · exact ⟨0, by simp [iterT]; exact Fin.ext h9⟩
  · exact ⟨c.val + 1, hle8 c.val (by omega)⟩

lemma u10_has_W (c : Fin 10) : IsFactor u10 (W c) := by
  obtain ⟨k, hk⟩ := tWord_all_letters c
  rw [blockEq_singleton] at hk
  refine ⟨(P 9).length + prefixLen W tWord k, ?_⟩
  have hblk := u10_W_tWord_isImage k
  have hW_eq : W (tWord k) = W c := congrArg W hk
  intro j hj
  have h1 := hblk j (by rw [hW_eq]; exact hj)
  dsimp only at h1
  rw [show (P 9).length + prefixLen W tWord k + j = (P 9).length + (prefixLen W tWord k + j) by omega, h1]
  exact List.getElem_of_eq hW_eq (by rw [hW_eq]; exact hj)

lemma P_ne_nil {k : ℕ} (hk1 : 1 ≤ k) (hk9 : k ≤ 9) : P k ≠ [] := by
  intro h; have := P_length k (by omega); simp [h] at this
  have : 2 ≤ 2 ^ k := by calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
  omega

lemma P_head_zero {k : ℕ} (hk1 : 1 ≤ k) (hk9 : k ≤ 9) : (P k).head? = some 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h0 : k = 0
    · subst h0; rfl
    · have hne := P_ne_nil (k := k) (by omega) (by omega)
      have hsplit : P (k + 1) = P k ++ ((if h : k < 10 then [⟨k, h⟩] else []) ++ P k) := by
        simp [P, List.append_assoc]
      rw [hsplit, List.head?_append_of_ne_nil _ hne]
      exact ih (by omega) (by omega)

lemma P_prefix_of_ge {k m : ℕ} (hkm : k ≤ m) (hm9 : m ≤ 9) : P k <+: P m := by
  induction hkm with
  | refl => exact List.prefix_refl _
  | @step m' _ ih =>
    refine ih (by omega) |>.trans ?_
    change P m' <+: P m' ++ (if h : m' < 10 then [⟨m', h⟩] else []) ++ P m'
    exact ⟨(if h : m' < 10 then [⟨m', h⟩] else []) ++ P m', by simp [List.append_assoc]⟩

lemma P_suffix_of_ge {k m : ℕ} (hkm : k ≤ m) (hm9 : m ≤ 9) : P k <:+ P m := by
  have h := (P_prefix_of_ge hkm hm9).reverse
  simpa [P_pal] using h

lemma P_getLast_zero {k : ℕ} (hk1 : 1 ≤ k) (hk9 : k ≤ 9) : (P k).getLast? = some 0 := by
  rw [← P_pal k, List.getLast?_reverse]; exact P_head_zero hk1 hk9

lemma isFactor_two_u10_iff (a b : Fin 10) : IsFactor u10 [a, b] ↔ inS a b = true := by
  constructor
  · rintro ⟨i, hi⟩
    have h0 : u10 i = a := by simpa using hi 0 (by simp)
    have h1 : u10 (i + 1) = b := by simpa using hi 1 (by simp)
    simpa [h0, h1] using u10_bigram_inS i
  · intro hab
    have hW9 : ∀ c : Fin 10, (1 ≤ c.val) → IsFactor u10 [0, c] ∧ IsFactor u10 [c, 0] := by
      intro c hc
      by_cases h9 : c.val = 9
      · have hc9 : c = 9 := Fin.ext h9
        subst hc9
        constructor
        · refine ⟨(P 9).length - 1, ?_⟩
          have hlen := P_length 9 (by omega)
          have h9' : u10 (P 9).length = 9 := (u10_eq_nine_iff _).mpr ⟨0, by simp [prefixLen]⟩
          have hlast_opt : (P 9).getLast? = some 0 := P_getLast_zero (by omega) (by omega)
          have hlast : (P 9)[(P 9).length - 1]'(by omega) = 0 := by
            rw [List.getLast?_eq_getElem?] at hlast_opt
            rw [List.getElem?_eq_getElem (by omega)] at hlast_opt
            exact Option.some.inj hlast_opt
          have h0' : u10 ((P 9).length - 1) = 0 := by
            have := u10_P9_prefix ((P 9).length - 1) (by omega)
            rw [Nat.zero_add] at this; exact this.trans hlast
          rw [blockEq_cons, blockEq_singleton]
          refine ⟨h0', ?_⟩
          have : (P 9).length - 1 + 1 = (P 9).length := by omega
          rw [this]; exact h9'
        · obtain ⟨i, hi⟩ := u10_has_W 9
          have hlen9 : 0 < (P 9).length := by rw [P_length 9 (by omega)]; omega
          have hhead_opt : (P 9).head? = some 0 := P_head_zero (by omega) (by omega)
          have h0' : (P 9)[0]'hlen9 = 0 := by
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen9] at hhead_opt
            exact Option.some.inj hhead_opt
          refine ⟨i, ?_⟩
          rw [blockEq_cons, blockEq_singleton]
          have hhi0 := hi 0 (by change 0 < (P 9).length + 1; omega)
          have hhi1 := hi 1 (by change 1 < (P 9).length + 1; omega)
          have hw0 : (W 9)[0]'(by change 0 < (P 9).length + 1; omega) = 9 := W_getElem_zero 9
          have hw1 : (W 9)[1]'(by change 1 < (P 9).length + 1; omega) = (P 9)[0]'hlen9 := W_getElem_succ 9 0 hlen9
          exact ⟨by rw [Nat.add_zero] at hhi0; exact hhi0.trans hw0,
            by exact hhi1.trans (hw1.trans h0')⟩
      · have hcv : 1 ≤ c.val ∧ c.val ≤ 8 := ⟨hc, by omega⟩
        have hP9 : IsFactor u10 (P 9) := ⟨0, u10_P9_prefix⟩
        have hsub : ∀ k (hk1 : 1 ≤ k) (hk8 : k ≤ 8), ([0, ⟨k, by omega⟩] <:+: P (k + 1) ∧ [⟨k, by omega⟩, 0] <:+: P (k + 1)) := by
          intro k hk1 hk8
          have hPk_ne := P_ne_nil hk1 (by omega)
          have hPk_head := P_head_zero hk1 (by omega)
          have hPk_last := P_getLast_zero hk1 (by omega)
          constructor
          · refine ⟨(P k).dropLast, P k, ?_⟩
            have hd := List.dropLast_append_getLast hPk_ne
            have hgl : (P k).getLast hPk_ne = 0 := by
              rw [List.getLast?_eq_some_getLast hPk_ne] at hPk_last
              exact Option.some.inj hPk_last
            rw [hgl] at hd
            have hpk : P (k + 1) = P k ++ [⟨k, by omega⟩] ++ P k := by simp [P, show k < 10 by omega]
            rw [hpk, ← hd]; simp [List.append_assoc]
          · refine ⟨P k, (P k).tail, ?_⟩
            have hc' : P k = 0 :: (P k).tail := by
              cases hpk : P k with
              | nil => exact absurd hpk hPk_ne
              | cons a r => simp [hpk] at hPk_head; simp [hPk_head]
            have hpk : P (k + 1) = P k ++ [⟨k, by omega⟩] ++ P k := by simp [P, show k < 10 by omega]
            rw [hpk, hc']; simp [List.append_assoc]
        have hP9_sub : P (c.val + 1) <:+: P 9 := (P_prefix_of_ge (by omega) (le_refl 9)).isInfix
        have ⟨h0c, hc0⟩ := hsub c.val hcv.1 hcv.2
        exact ⟨IsFactor_of_infix (h0c.trans hP9_sub) hP9, IsFactor_of_infix (hc0.trans hP9_sub) hP9⟩
    simp only [inS, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hab
    rcases hab with (⟨rfl, hb⟩ | ⟨rfl, ha⟩) | ⟨rfl, rfl⟩
    · exact (hW9 b (by have := b.isLt; by_contra h; exact hb (Fin.ext (by omega)))).1
    · exact (hW9 a (by have := a.isLt; by_contra h; exact ha (Fin.ext (by omega)))).2
    · refine ⟨(iterPhi 10 [0]).length - 2, ?_⟩
      have hblk := blockEq_u10_iterPhi 10
      rw [iterPhi_ten_eq] at hblk
      have h2 := (blockEq_append.mp hblk).2
      rw [iterPhi_ten_eq]
      have hidx : (Fseq 0 ++ [9, 9]).length - 2 = 0 + (Fseq 0).length := by simp
      rw [hidx]; exact h2

/-! ### Uniform recurrence of `u₁₀` and `z` -/

lemma u10_factor_in_iterPhi (w : List (Fin 10)) (hw : IsFactor u10 w) :
    ∃ N : ℕ, w <:+: iterPhi N [0] := by
  obtain ⟨i, hi⟩ := hw
  refine ⟨i + w.length, ?_⟩
  have hlen : i + w.length ≤ (iterPhi (i + w.length) [0]).length := by
    have := iterPhi_zero_len_ge (i + w.length)
    have : i + w.length < 2 ^ (i + w.length) := Nat.lt_pow_self (by omega : 1 < 2)
    omega
  have hblk := blockEq_u10_iterPhi (i + w.length)
  refine ⟨(iterPhi (i + w.length) [0]).take i, (iterPhi (i + w.length) [0]).drop (i + w.length), ?_⟩
  have hmid : ((iterPhi (i + w.length) [0]).drop i).take w.length = w := by
    apply List.ext_getElem
    · simp; omega
    · intro j h1 h2
      simp only [List.getElem_take, List.getElem_drop]
      have hval := hblk (i + j) (by omega)
      rw [Nat.zero_add] at hval
      exact hval.symm.trans (hi j h2)
  have hsplit := (List.take_append_drop i (iterPhi (i + w.length) [0])).symm
  have hsplit2 := (List.take_append_drop w.length ((iterPhi (i + w.length) [0]).drop i)).symm
  rw [hmid, List.drop_drop] at hsplit2
  rw [hsplit2, ← List.append_assoc] at hsplit
  exact hsplit.symm

lemma iterPhi_len_le_pow (n : ℕ) (w : List (Fin 10)) :
    (iterPhi n w).length ≤ 3 ^ n * w.length := by
  induction n generalizing w with
  | zero => simp [iterPhi]
  | succ n ih =>
    rw [iterPhi]
    have h1 := ih (applyPhi w)
    have h2 := applyPhi_len_le w
    calc (iterPhi n (applyPhi w)).length ≤ 3 ^ n * (applyPhi w).length := h1
      _ ≤ 3 ^ n * (3 * w.length) := Nat.mul_le_mul_left _ h2
      _ = 3 ^ (n + 1) * w.length := by ring

lemma iterPhi_isImage (n : ℕ) :
    ∀ k, blockEq u10 (prefixLen (fun c => iterPhi n [c]) u10 k) (iterPhi n [u10 k]) := by
  induction n with
  | zero =>
    intro k
    have hplen : prefixLen (fun c => iterPhi 0 [c]) u10 k = k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        change prefixLen (fun c => iterPhi 0 [c]) u10 k + (iterPhi 0 [u10 k]).length = k + 1
        rw [ih]; rfl
    rw [hplen]; exact blockEq_singleton.mpr rfl
  | succ n ih =>
    intro k
    have hklen : k + 1 ≤ (iterPhi (k + 1) [0]).length := by
      have := iterPhi_zero_len_ge (k + 1)
      have : k < 2 ^ (k + 1) := lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < 2))
        (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    have hblk := blockEq_u10_iterPhi (k + 1)
    have hp := blockEq_u10_iterPhi (k + 1 + n + 1)
    have hcomp : ∀ m, iterPhi m (iterPhi (k + 1) [0]) = iterPhi (k + 1 + m) [0] := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm =>
        rw [iterPhi_succ_right m (iterPhi (k + 1) [0]), ihm,
          show k + 1 + (m + 1) = (k + 1 + m) + 1 by omega, ← iterPhi_succ_right]
    rw [show k + 1 + n + 1 = k + 1 + (n + 1) by omega, ← hcomp (n + 1)] at hp
    have heq : iterPhi (k + 1) [0] = (List.ofFn fun j : Fin k => u10 j) ++ [u10 k] ++
        (iterPhi (k + 1) [0]).drop (k + 1) := by
      have hsplit := (List.take_append_drop (k + 1) (iterPhi (k + 1) [0])).symm
      have h1 := List.take_succ_eq_append_getElem (l := iterPhi (k + 1) [0]) (i := k) (by omega)
      have h2 : (iterPhi (k + 1) [0]).take k = List.ofFn fun j : Fin k => u10 j := by
        have := (blockEq_eq_ofFn (blockEq_take k hblk)).symm
        rw [show ((iterPhi (k + 1) [0]).take k).length = k by simp; omega] at this
        simpa using this
      rw [h1, h2, (u10_eq_getElem (by omega)).symm] at hsplit; exact hsplit
    rw [heq, iterPhi_append, iterPhi_append, blockEq_append, blockEq_append] at hp
    have hflat : ∀ (m : ℕ) (w : List (Fin 10)), iterPhi m w = w.flatMap (fun c => iterPhi m [c]) := by
      intro m w; induction w with
      | nil => induction m with | zero => rfl | succ m ihm => simp [iterPhi, applyPhi, ihm]
      | cons a r ihr =>
        rw [show a :: r = [a] ++ r from rfl, iterPhi_append, ihr]
        rfl
    have hlen : 0 + (iterPhi (n + 1) (List.ofFn fun j : Fin k => u10 j)).length =
        prefixLen (fun c => iterPhi (n + 1) [c]) u10 k := by
      rw [Nat.zero_add, hflat (n + 1), prefixLen_eq_flatMap_len]
    rw [hlen] at hp; exact hp.1.2

def UniformlyRecurrent {α : Type*} (x : ℕ → α) : Prop :=
  ∀ w : List α, IsFactor x w → ∃ R : ℕ, ∀ i : ℕ, ∃ j : ℕ, i ≤ j ∧ j + w.length ≤ i + R ∧ blockEq x j w

lemma u10_uniformly_recurrent : UniformlyRecurrent u10 := by
  intro w hw
  obtain ⟨N, hN⟩ := u10_factor_in_iterPhi w hw
  have hpos : ∀ c : Fin 10, 1 ≤ (iterPhi (N + 1) [c]).length := by
    intro c
    have h0 : [0] <+: iterPhi 1 [c] := by
      have : iterPhi 1 [c] = phi c := by simp [iterPhi, applyPhi]
      rw [this, phi_cons_tail c]; exact ⟨(phi c).tail, rfl⟩
    have hp : iterPhi N [0] <+: iterPhi (N + 1) [c] := by
      have hcomp : iterPhi (N + 1) [c] = iterPhi N (iterPhi 1 [c]) := rfl
      rw [hcomp]; exact iterPhi_prefix_mono N h0
    have := iterPhi_zero_len_ge N
    have := hp.length_le
    have : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by omega)
    omega
  refine ⟨2 * 3 ^ (N + 1), fun i => ?_⟩
  obtain ⟨k, hk1, hk2⟩ := isImage_find_block hpos u10 i
  set k' := if prefixLen (fun c => iterPhi (N + 1) [c]) u10 k = i then k else k + 1
  have hblk_k' := iterPhi_isImage (N + 1) k'
  have hlen_le : ∀ c : Fin 10, (iterPhi (N + 1) [c]).length ≤ 3 ^ (N + 1) := by
    intro c; simpa using iterPhi_len_le_pow (N + 1) [c]
  have hpre : iterPhi N [0] <+: iterPhi (N + 1) [u10 k'] := by
    have h0 : [0] <+: iterPhi 1 [u10 k'] := by
      have : iterPhi 1 [u10 k'] = phi (u10 k') := by simp [iterPhi, applyPhi]
      rw [this, phi_cons_tail]; exact ⟨_, rfl⟩
    have hcomp : iterPhi (N + 1) [u10 k'] = iterPhi N (iterPhi 1 [u10 k']) := rfl
    rw [hcomp]; exact iterPhi_prefix_mono N h0
  have hwin : w <:+: iterPhi (N + 1) [u10 k'] := hN.trans hpre.isInfix
  rcases hwin with ⟨l, r, hlr⟩
  refine ⟨prefixLen (fun c => iterPhi (N + 1) [c]) u10 k' + l.length, ?_, ?_, ?_⟩
  · have : i ≤ prefixLen (fun c => iterPhi (N + 1) [c]) u10 k' := by
      dsimp [k']; split_ifs with heq <;> omega
    omega
  · have hbound : prefixLen (fun c => iterPhi (N + 1) [c]) u10 k' + (iterPhi (N + 1) [u10 k']).length ≤
        i + 2 * 3 ^ (N + 1) := by
      dsimp [k']; split_ifs with heq
      · have := hlen_le (u10 k); omega
      · have h1 := hlen_le (u10 (k + 1))
        have h2 : prefixLen (fun c => iterPhi (N + 1) [c]) u10 (k + 1) ≤ i + 3 ^ (N + 1) := by
          have hstep : prefixLen (fun c => iterPhi (N + 1) [c]) u10 (k + 1) =
              prefixLen (fun c => iterPhi (N + 1) [c]) u10 k + (iterPhi (N + 1) [u10 k]).length := rfl
          have := hlen_le (u10 k); omega
        omega
    have hwlen : l.length + w.length ≤ (iterPhi (N + 1) [u10 k']).length := by
      rw [← hlr]; simp
    omega
  · rw [← hlr, blockEq_append, blockEq_append] at hblk_k'
    exact hblk_k'.1.2

lemma z_factor_in_applyPi (w : List (Fin 5)) (hw : IsFactor z w) :
    ∃ v : List (Fin 10), IsFactor u10 v ∧ w <:+: v.flatMap pi := by
  obtain ⟨i, hi⟩ := hw
  obtain ⟨k1, hk1_lo, _⟩ := isImage_find_block pi_len_ge_one u10 i
  obtain ⟨k2, _, hk2_hi⟩ := isImage_find_block pi_len_ge_one u10 (i + w.length)
  set v := List.ofFn fun j : Fin (k2 + 1 - k1) => u10 (k1 + j)
  refine ⟨v, ⟨k1, blockEq_block u10 k1 _⟩, ?_⟩
  have hblk := IsImage_blockEq_flatMap z_isImage_pi k1 v (blockEq_block u10 k1 _)
  have hlen : prefixLen pi u10 k1 + (v.flatMap pi).length = prefixLen pi u10 (k1 + (k2 + 1 - k1)) :=
    (prefixLen_add pi u10 k1 (k2 + 1 - k1)).symm
  have hge : i + w.length ≤ prefixLen pi u10 k1 + (v.flatMap pi).length := by
    rw [hlen]
    have hle : k2 + 1 ≤ k1 + (k2 + 1 - k1) := by omega
    have := (prefixLen_strictMono pi_len_ge_one u10).monotone hle
    omega
  set off := i - prefixLen pi u10 k1
  refine ⟨(v.flatMap pi).take off, (v.flatMap pi).drop (off + w.length), ?_⟩
  have hmid : ((v.flatMap pi).drop off).take w.length = w := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro j h1 h2
      simp only [List.getElem_take, List.getElem_drop]
      have hv := hblk (off + j) (by omega)
      rw [show prefixLen pi u10 k1 + (off + j) = i + j by omega] at hv
      exact hv.symm.trans (hi j h2)
  have hsplit := (List.take_append_drop off (v.flatMap pi)).symm
  have hsplit2 := (List.take_append_drop w.length ((v.flatMap pi).drop off)).symm
  rw [hmid, List.drop_drop] at hsplit2
  rw [hsplit2, ← List.append_assoc] at hsplit
  exact hsplit.symm

lemma z_uniformly_recurrent : UniformlyRecurrent z := by
  intro w hw
  obtain ⟨v, hv, hwv⟩ := z_factor_in_applyPi w hw
  obtain ⟨Rv, hRv⟩ := u10_uniformly_recurrent v hv
  refine ⟨48 * (Rv + 1), fun i => ?_⟩
  obtain ⟨k, hk1, hk2⟩ := isImage_find_block pi_len_ge_one u10 i
  set k' := if prefixLen pi u10 k = i then k else k + 1
  obtain ⟨j, hj1, hj2, hbj⟩ := hRv k'
  have hblk_j := IsImage_blockEq_flatMap z_isImage_pi j v hbj
  rcases hwv with ⟨l, r, hlr⟩
  refine ⟨prefixLen pi u10 j + l.length, ?_, ?_, ?_⟩
  · have : k' ≤ j := hj1
    have hle : i ≤ prefixLen pi u10 k' := by dsimp [k']; split_ifs <;> omega
    have := (prefixLen_strictMono pi_len_ge_one u10).monotone hj1
    omega
  · have hstep_le : ∀ a b, prefixLen pi u10 (a + b) ≤ prefixLen pi u10 a + 48 * b := by
      intro a b; induction b with
      | zero => simp
      | succ b ih =>
        rw [show a + (b + 1) = (a + b) + 1 by omega, prefixLen]
        have := pi_len_le_48 (u10 (a + b)); omega
    have hk'_le : prefixLen pi u10 k' ≤ i + 48 := by
      dsimp [k']; split_ifs
      · omega
      · have : prefixLen pi u10 (k + 1) = prefixLen pi u10 k + (pi (u10 k)).length := rfl
        have := pi_len_le_48 (u10 k); omega
    have hdiff : j + v.length ≤ k' + Rv := hj2
    have hlen_end : prefixLen pi u10 j + (v.flatMap pi).length = prefixLen pi u10 (j + v.length) := by
      rw [prefixLen_add, blockEq_eq_ofFn hbj]
    have hbound1 : prefixLen pi u10 (j + v.length) ≤ prefixLen pi u10 (k' + Rv) :=
      (prefixLen_strictMono pi_len_ge_one u10).monotone hdiff
    have hbound2 := hstep_le k' Rv
    have hwlen : l.length + w.length ≤ (v.flatMap pi).length := by rw [← hlr]; simp
    omega
  · rw [← hlr, blockEq_append, blockEq_append] at hblk_j
    exact hblk_j.1.2

/-! ### Reversal closure of `z` -/

def Qpal : ℕ → List (Fin 10)
  | 0 => []
  | n + 1 => applyPhi (Qpal n) ++ [0]

lemma Qpal_rev (n : ℕ) : (Qpal n).reverse = Qpal n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Qpal, applyPhi_append_zero_rev, ih]

lemma Qpal_len_ge (n : ℕ) : n ≤ (Qpal n).length := by
  induction n with
  | zero => simp [Qpal]
  | succ n ih => simp only [Qpal, List.length_append, List.length_singleton]; have := applyPhi_len_ge (Qpal n); omega

lemma Qpal_isFactor_u10 (n : ℕ) : IsFactor u10 (Qpal n) := by
  induction n with
  | zero => exact ⟨0, blockEq_nil _ _⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨prefixLen phi u10 k, ?_⟩
    have hblk := IsImage_blockEq_flatMap u10_isImage_phi k (Qpal n) hk
    have hz : u10 (prefixLen phi u10 k + (applyPhi (Qpal n)).length) = 0 := by
      have hlen : prefixLen phi u10 k + (applyPhi (Qpal n)).length = prefixLen phi u10 (k + (Qpal n).length) := by
        rw [prefixLen_add, blockEq_eq_ofFn hk]; rfl
      rw [hlen]
      exact (IsImage_eq_zero_iff zeroDelim_phi u10_isImage_phi _).mpr ⟨k + (Qpal n).length, rfl⟩
    rw [Qpal, blockEq_append, blockEq_singleton]
    exact ⟨hblk, hz⟩

lemma z_has_pal_factor_ge (n : ℕ) : ∃ p : List (Fin 5), IsFactor z p ∧ p.reverse = p ∧ n ≤ p.length := by
  refine ⟨applyPi (Qpal n) ++ [0], ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := Qpal_isFactor_u10 n
    refine ⟨prefixLen pi u10 k, ?_⟩
    have hblk := IsImage_blockEq_flatMap z_isImage_pi k (Qpal n) hk
    have hz : z (prefixLen pi u10 k + (applyPi (Qpal n)).length) = 0 := by
      have hlen : prefixLen pi u10 k + (applyPi (Qpal n)).length = prefixLen pi u10 (k + (Qpal n).length) := by
        rw [prefixLen_add, blockEq_eq_ofFn hk]; rfl
      rw [hlen]
      exact (IsImage_eq_zero_iff zeroDelim_pi z_isImage_pi _).mpr ⟨k + (Qpal n).length, rfl⟩
    rw [blockEq_append, blockEq_singleton]
    exact ⟨hblk, hz⟩
  · rw [applyPi_append_zero_rev, Qpal_rev]
  · simp only [List.length_append, List.length_singleton]
    have := applyPi_len_ge (Qpal n)
    have := Qpal_len_ge n
    omega

lemma z_rev_closed (w : List (Fin 5)) (hw : IsFactor z w) : IsFactor z w.reverse := by
  obtain ⟨R, hR⟩ := z_uniformly_recurrent w hw
  obtain ⟨p, ⟨ip, hip⟩, hprev, hplen⟩ := z_has_pal_factor_ge R
  obtain ⟨j, hj1, hj2, hbj⟩ := hR ip
  have hwp : w <:+: p := by
    set off := j - ip
    refine ⟨p.take off, p.drop (off + w.length), ?_⟩
    have hmid : (p.drop off).take w.length = w := by
      apply List.ext_getElem
      · simp; omega
      · intro m h1 h2
        simp only [List.getElem_take, List.getElem_drop]
        have := hip (off + m) (by omega)
        rw [show ip + (off + m) = j + m by omega] at this
        exact this.symm.trans (hbj m h2)
    have hs1 := (List.take_append_drop off p).symm
    have hs2 := (List.take_append_drop w.length (p.drop off)).symm
    rw [hmid, List.drop_drop] at hs2
    rw [hs2, ← List.append_assoc] at hs1
    exact hs1.symm
  rcases hwp with ⟨l, r, hlr⟩
  have hrev : w.reverse <:+: p := by
    refine ⟨r.reverse, l.reverse, ?_⟩
    rw [← hprev, ← hlr]; simp [List.reverse_append, List.append_assoc]
  exact IsFactor_of_infix hrev ⟨ip, hip⟩

/-! ### Aperiodicity of `u₁₀` and `z` -/

lemma IsImage_periodic_pullback {α : Type*} {θ : Fin 10 → List α} {z0 : α} (hd : ZeroDelim θ z0)
    {x : ℕ → Fin 10} {y : ℕ → α} (hy : IsImage θ x y) {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ i, y (i + p) = y i) :
    ∃ q : ℕ, 1 ≤ q ∧ p = prefixLen θ x q ∧ ∀ k, x (k + q) = x k := by
  have hz0 : y 0 = z0 := (IsImage_eq_zero_iff hd hy 0).mpr ⟨0, rfl⟩
  have hzp : y p = z0 := by simpa using (hper 0).trans hz0
  obtain ⟨q, hq⟩ := (IsImage_eq_zero_iff hd hy p).mp hzp
  have hq_pos : 1 ≤ q := by
    by_contra h0; push Not at h0
    have : q = 0 := by omega
    subst this; simp [prefixLen] at hq; omega
  have hshift : ∀ k, prefixLen θ x (k + q) = prefixLen θ x k + p := by
    intro k
    induction k with
    | zero => simp [prefixLen, hq]
    | succ k ih =>
      have hzk : y (prefixLen θ x k + p) = z0 := by
        rw [hper]; exact (IsImage_eq_zero_iff hd hy _).mpr ⟨k, rfl⟩
      have hzk_eq : prefixLen θ x (k + q) = prefixLen θ x k + p := ih
      have hlen_eq : (θ (x (k + q))).length = (θ (x k)).length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · set j := (θ (x (k + q))).length
          have hpos_kq := hd.pos (x (k + q))
          have hval : y (prefixLen θ x k + j) = z0 := by
            rw [← hper (prefixLen θ x k + j), show prefixLen θ x k + j + p = prefixLen θ x (k + q + 1) by
              simp [prefixLen, hzk_eq]; omega]
            exact (IsImage_eq_zero_iff hd hy _).mpr ⟨k + q + 1, rfl⟩
          have hyj := hy k j hlt
          rw [hval] at hyj
          have hj' : j - 1 < (θ (x k)).tail.length := by rw [hd.tail_len]; omega
          have hmem : z0 ∈ (θ (x k)).tail := List.mem_iff_getElem.mpr
            ⟨j - 1, hj', by rw [← hd.getElem_succ (x k) (j - 1) hj']; simpa [show j - 1 + 1 = j by omega] using hyj.symm⟩
          exact hd.tail_not_mem (x k) hmem
        · set j := (θ (x k)).length
          have hpos_k := hd.pos (x k)
          have hval : y (prefixLen θ x (k + q) + j) = z0 := by
            rw [hzk_eq, show prefixLen θ x k + p + j = prefixLen θ x (k + 1) + p by simp [prefixLen]; omega, hper]
            exact (IsImage_eq_zero_iff hd hy _).mpr ⟨k + 1, rfl⟩
          have hyj := hy (k + q) j hgt
          rw [hval] at hyj
          have hj' : j - 1 < (θ (x (k + q))).tail.length := by rw [hd.tail_len]; omega
          have hmem : z0 ∈ (θ (x (k + q))).tail := List.mem_iff_getElem.mpr
            ⟨j - 1, hj', by rw [← hd.getElem_succ (x (k + q)) (j - 1) hj']; simpa [show j - 1 + 1 = j by omega] using hyj.symm⟩
          exact hd.tail_not_mem (x (k + q)) hmem
      simp [show k + 1 + q = (k + q) + 1 by omega, prefixLen, hzk_eq, hlen_eq]; omega
  refine ⟨q, hq_pos, hq, fun k => ?_⟩
  have hlen_eq : (θ (x (k + q))).length = (θ (x k)).length := by
    have h1 := hshift k
    have h2 := hshift (k + 1)
    simp only [show k + 1 + q = (k + q) + 1 by omega, prefixLen] at h2
    omega
  apply hd.inj
  apply List.ext_getElem hlen_eq
  intro j h1 h2
  have hv1 := hy (k + q) j h1
  have hv2 := hy k j h2
  rw [hshift k, show prefixLen θ x k + p + j = prefixLen θ x k + j + p by omega, hper] at hv1
  exact hv1.symm.trans hv2

lemma u10_not_periodic (p : ℕ) (hp : 1 ≤ p) : ∃ i : ℕ, u10 (i + p) ≠ u10 i := by
  classical
  by_contra h
  push Not at h
  have hex : ∃ p, 1 ≤ p ∧ ∀ i, u10 (i + p) = u10 i := ⟨p, hp, h⟩
  set p0 := Nat.find hex
  obtain ⟨hp0, hper0⟩ := Nat.find_spec hex
  obtain ⟨q, hq, hqeq, hper_q⟩ := IsImage_periodic_pullback zeroDelim_phi u10_isImage_phi hp0 hper0
  have hq_lt : q < p0 := by
    have hge : 2 * q ≤ prefixLen phi u10 q := by
      clear hqeq hper_q hper0 hp0
      induction q with
      | zero => simp [prefixLen]
      | succ q ih => rw [prefixLen]; have := phi_len_ge_two (u10 q); omega
    omega
  exact Nat.find_min hex hq_lt ⟨hq, hper_q⟩

lemma z_not_periodic (p : ℕ) (hp : 1 ≤ p) : ∃ i : ℕ, z (i + p) ≠ z i := by
  by_contra h
  push Not at h
  obtain ⟨q, hq, _, hper_q⟩ := IsImage_periodic_pullback zeroDelim_pi z_isImage_pi hp h
  obtain ⟨i, hi⟩ := u10_not_periodic q hq
  exact hi (hper_q i)

lemma z_not_eventually_periodic (N p : ℕ) (hp : 1 ≤ p) : ∃ i : ℕ, N ≤ i ∧ z (i + p) ≠ z i := by
  obtain ⟨i0, hi0⟩ := z_not_periodic p hp
  set w := List.ofFn fun k : Fin (p + 1) => z (i0 + k)
  obtain ⟨R, hR⟩ := z_uniformly_recurrent w ⟨i0, blockEq_block z i0 (p + 1)⟩
  obtain ⟨j, hj1, _, hbj⟩ := hR N
  refine ⟨j, hj1, ?_⟩
  have h0 : z j = z i0 := by simpa [w] using hbj 0 (by simp [w])
  have hp' : z (j + p) = z (i0 + p) := by
    have := hbj p (by simp [w]); simp only [w, List.getElem_ofFn] at this; exact this
  rw [h0, hp']; exact hi0

/-! ## Part 3: Bispecial classification of `u₁₀` and `z`, and return-word lower bounds -/

def slice {α : Type*} (x : ℕ → α) (i m : ℕ) : List α :=
  List.ofFn fun k : Fin m => x (i + k)

lemma slice_length {α : Type*} (x : ℕ → α) (i m : ℕ) : (slice x i m).length = m := by
  simp [slice]

lemma slice_getElem {α : Type*} (x : ℕ → α) (i m j : ℕ) (hj : j < m) :
    (slice x i m)[j]'(by simp [slice, hj]) = x (i + j) := by
  simp [slice]

lemma slice_add {α : Type*} (x : ℕ → α) (i a b : ℕ) :
    slice x i (a + b) = slice x i a ++ slice x (i + a) b := by
  apply List.ext_getElem
  · simp [slice]
  · intro j h1 h2
    simp only [slice, List.getElem_ofFn]
    by_cases hja : j < a
    · rw [List.getElem_append_left (by simp [hja])]; simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn, List.getElem_ofFn]; congr 1; omega

lemma slice_eq_of_blockEq {α : Type*} {x : ℕ → α} {i : ℕ} {w : List α} (h : blockEq x i w) :
    slice x i w.length = w := blockEq_eq_ofFn h

lemma blockEq_slice {α : Type*} (x : ℕ → α) (i m : ℕ) : blockEq x i (slice x i m) :=
  blockEq_block x i m

lemma P_mem_lt_false {k : ℕ} (hk : k ≤ 9) {c : Fin 10} (hc : k ≤ c.val) : c ∉ P k := by
  intro h; have := P_lt k (by omega) c h; omega

lemma P_eq_len_eq {k m : ℕ} (hk : k ≤ 9) (hm : m ≤ 9) (h : (P k).length = (P m).length) : k = m := by
  rw [P_length k (by omega), P_length m (by omega)] at h
  have h1 := Nat.one_le_pow k 2 (by omega)
  have h2 := Nat.one_le_pow m 2 (by omega)
  have heq : 2 ^ k = 2 ^ m := by omega
  exact Nat.pow_right_injective (by omega : 2 ≤ 2) heq

/-- If `P k` occurs inside `P m` (`k ≤ m ≤ 9`), describe its boundary neighbors. -/
lemma P_occ_in_P {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hm9 : m ≤ 9)
    (l r : List (Fin 10)) (h : P m = l ++ P k ++ r) :
    (l = [] ∧ r = []) ∨
    (l = [] ∧ r.head? = some ⟨k, by omega⟩) ∨
    (r = [] ∧ l.getLast? = some ⟨k, by omega⟩) ∨
    (∃ a b : Fin 10, l.getLast? = some a ∧ r.head? = some b ∧
      ((a.val = k ∧ k < b.val ∧ b.val < m) ∨ (b.val = k ∧ k < a.val ∧ a.val < m))) := by
  induction hkm generalizing l r with
  | refl =>
    have hlen := congrArg List.length h; simp only [List.length_append] at hlen
    left; exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
  | @step m' hkm' ih =>
    have hkm'_le : k ≤ m' := hkm'
    have hm'10 : m' < 10 := by omega
    have hk9 : k ≤ 9 := by omega
    have hk10 : k < 10 := by omega
    have hsplit : P (m' + 1) = P m' ++ [⟨m', hm'10⟩] ++ P m' := by simp [P, hm'10]
    rw [hsplit] at h
    have hnot : (⟨m', hm'10⟩ : Fin 10) ∉ P k := P_mem_lt_false (by omega) (by omega)
    have hno_mid : (P m').length < l.length ∨ l.length + (P k).length ≤ (P m').length := by
      by_contra hmid; push Not at hmid
      have hmid1 : l.length ≤ (P m').length := hmid.1
      have hmid2 : (P m').length < l.length + (P k).length := hmid.2
      have hget := congrArg (fun s : List (Fin 10) => s[(P m').length]?) h
      have hL : (P m' ++ [⟨m', hm'10⟩] ++ P m')[(P m').length]? = some ⟨m', hm'10⟩ := by
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have hR : (l ++ P k ++ r)[(P m').length]? = (P k)[(P m').length - l.length]? := by
        rw [List.append_assoc, List.getElem?_append_right hmid1,
          List.getElem?_append_left (by omega)]
      rw [hL, hR, List.getElem?_eq_getElem (by omega)] at hget
      exact hnot (List.mem_iff_getElem.mpr ⟨(P m').length - l.length, by omega, (Option.some.inj hget).symm⟩)
    rcases hno_mid with hgt | hle
    · have hge : (P m').length + 1 ≤ l.length := by omega
      set l' := l.drop ((P m').length + 1)
      have hdrop := congrArg (List.drop ((P m').length + 1)) h
      have hDL : (P m' ++ [(⟨m', hm'10⟩ : Fin 10)] ++ P m').drop ((P m').length + 1) = P m' := by
        have hlen1 : (P m' ++ [(⟨m', hm'10⟩ : Fin 10)]).length = (P m').length + 1 := by simp
        rw [← hlen1, List.drop_left]
      have hDR : (l ++ P k ++ r).drop ((P m').length + 1) = l' ++ P k ++ r := by
        rw [List.append_assoc, List.drop_append_of_le_length hge, List.append_assoc]
      rw [hDL, hDR] at hdrop
      have hl_eq : l = P m' ++ [⟨m', hm'10⟩] ++ l' := by
        have h1 : (P m' ++ [⟨m', hm'10⟩] ++ l') ++ (P k ++ r) = l ++ (P k ++ r) := by
          calc (P m' ++ [⟨m', hm'10⟩] ++ l') ++ (P k ++ r)
              = P m' ++ [⟨m', hm'10⟩] ++ (l' ++ P k ++ r) := by simp [List.append_assoc]
            _ = P m' ++ [⟨m', hm'10⟩] ++ P m' := by rw [← hdrop]
            _ = l ++ (P k ++ r) := by rw [h, List.append_assoc]
        exact (List.append_cancel_right h1).symm
      rcases ih (by omega) l' r hdrop with ⟨hl', hr'⟩ | ⟨hl', hr'h⟩ | ⟨hr', hl'⟩ | ⟨a, b, ha, hb, hab⟩
      · right; right; left; refine ⟨hr', ?_⟩
        have hkm_eq : k = m' := P_eq_len_eq (by omega) (by omega) (by
          have := congrArg List.length hdrop; simp [hl', hr'] at this; exact this.symm)
        simp only [hl_eq, hl', List.append_nil, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton]
        exact congrArg some (Fin.ext hkm_eq.symm)
      · right; right; right
        refine ⟨⟨m', hm'10⟩, ⟨k, hk10⟩, ?_, hr'h, Or.inr ⟨rfl, ?_, by simp only; omega⟩⟩
        · simp only [hl_eq, hl', List.append_nil, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton]
        · have hne : (P m').length ≠ (P k).length := by
            have := congrArg List.length hdrop; simp [hl'] at this
            intro heq; have hr_nil : r = [] := List.eq_nil_of_length_eq_zero (by omega)
            simp [hr_nil] at hr'h
          have hne_km : k ≠ m' := fun heq => hne (by rw [heq])
          simp only; omega
      · right; right; left; refine ⟨hr', ?_⟩
        rw [hl_eq, List.getLast?_append_of_ne_nil _ (by intro hn; simp [hn] at hl')]
        exact hl'
      · right; right; right
        refine ⟨a, b, ?_, hb, ?_⟩
        · rw [hl_eq, List.getLast?_append_of_ne_nil _ (by intro hn; simp [hn] at ha)]
          exact ha
        · rcases hab with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact Or.inl ⟨h1, h2, by omega⟩
          · exact Or.inr ⟨h1, h2, by omega⟩
    · set r' := (P m').drop (l.length + (P k).length)
      have htake := congrArg (List.take (P m').length) h
      have hTL : (P m' ++ [(⟨m', hm'10⟩ : Fin 10)] ++ P m').take (P m').length = P m' := by
        rw [List.append_assoc, List.take_left]
      have hTR : (l ++ P k ++ r).take (P m').length = l ++ P k ++ r.take ((P m').length - (l.length + (P k).length)) := by
        rw [List.take_append, show (l ++ P k).length = l.length + (P k).length by simp,
          List.take_of_length_le (by simp; omega)]
      rw [hTL, hTR] at htake
      have hlen_r' : r.take ((P m').length - (l.length + (P k).length)) = r' := by
        have := congrArg (List.drop (l.length + (P k).length)) htake
        rw [← List.length_append (as := l) (bs := P k), List.drop_left] at this
        rw [List.length_append] at this
        exact this.symm
      rw [hlen_r'] at htake
      have hr_eq : r = r' ++ [⟨m', hm'10⟩] ++ P m' := by
        have h1 : (l ++ P k) ++ r = (l ++ P k) ++ (r' ++ [⟨m', hm'10⟩] ++ P m') := by
          calc (l ++ P k) ++ r
              = P m' ++ [⟨m', hm'10⟩] ++ P m' := h.symm
            _ = (l ++ P k ++ r') ++ [⟨m', hm'10⟩] ++ P m' := by rw [htake]
            _ = (l ++ P k) ++ (r' ++ [⟨m', hm'10⟩] ++ P m') := by simp [List.append_assoc]
        exact List.append_cancel_left h1
      rcases ih (by omega) l r' htake with ⟨hl', hr'⟩ | ⟨hl', hr'h⟩ | ⟨hr', hl'⟩ | ⟨a, b, ha, hb, hab⟩
      · right; left; refine ⟨hl', ?_⟩
        have hkm_eq : k = m' := P_eq_len_eq (by omega) (by omega) (by
          have := congrArg List.length htake; simp [hl', hr'] at this; exact this.symm)
        simp only [hr_eq, hr', List.nil_append, List.cons_append, List.head?_cons]
        exact congrArg some (Fin.ext hkm_eq.symm)
      · right; left; refine ⟨hl', ?_⟩
        rw [hr_eq, List.append_assoc, List.head?_append_of_ne_nil _ (by intro hn; simp [hn] at hr'h)]
        exact hr'h
      · right; right; right
        refine ⟨⟨k, hk10⟩, ⟨m', hm'10⟩, hl', ?_, Or.inl ⟨rfl, ?_, by simp only; omega⟩⟩
        · simp only [hr_eq, hr', List.nil_append, List.cons_append, List.head?_cons]
        · have hne : (P m').length ≠ (P k).length := by
            have := congrArg List.length htake; simp [hr'] at this
            intro heq; have hl_nil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
            simp [hl_nil] at hl'
          have hne_km : k ≠ m' := fun heq => hne (by rw [heq])
          simp only; omega
      · right; right; right
        refine ⟨a, b, ha, ?_, ?_⟩
        · rw [hr_eq, List.append_assoc, List.head?_append_of_ne_nil _ (by intro hn; simp [hn] at hb)]
          exact hb
        · rcases hab with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact Or.inl ⟨h1, h2, by omega⟩
          · exact Or.inr ⟨h1, h2, by omega⟩

lemma tWord_no_zero_zero (i : ℕ) : ¬ (tWord i = 0 ∧ tWord (i + 1) = 0) := by
  rintro ⟨h0, h1⟩
  cases i with
  | zero => exact absurd h0 (by rw [tWord_zero]; decide)
  | succ i' =>
    obtain ⟨k, hk⟩ := (IsImage_eq_zero_iff zeroDelim_phi tWord_isImage_phi i').mp h0
    have hpos : 1 < (phi (tWord k)).length := phi_len_ge_two (tWord k)
    have hval := tWord_isImage_phi k 1 hpos
    rw [show prefixLen phi tWord k + 1 = i' + 1 by omega] at hval
    have hne : (phi (tWord k))[1]'hpos ≠ 0 := by
      have ht : 0 < (phi (tWord k)).tail.length := by rw [zeroDelim_phi.tail_len]; omega
      rw [zeroDelim_phi.getElem_succ (tWord k) 0 ht]
      exact phi_tail_ne_zero (tWord k) _ (List.mem_iff_getElem.mpr ⟨0, ht, rfl⟩)
    exact hne (hval.symm.trans h1)

lemma tWord_mid_neighbors (i : ℕ) (h1 : 1 ≤ (tWord i).val) (h8 : (tWord i).val ≤ 8) :
    tWord (i + 1) = 0 ∧ ∃ i', i = i' + 1 ∧ tWord i' = 0 := by
  cases i with
  | zero => rw [tWord_zero] at h8; simp at h8
  | succ i' =>
    obtain ⟨k, hk1, hk2⟩ := isImage_find_block zeroDelim_phi.pos tWord i'
    set j := i' - prefixLen phi tWord k
    have hj : j < (phi (tWord k)).length := by simp [prefixLen] at hk2; omega
    have hval := tWord_isImage_phi k j hj
    rw [show prefixLen phi tWord k + j = i' by omega] at hval
    have hlen2 : (phi (tWord k)).length = 2 := by
      by_contra hne
      have hk9 : tWord k = 9 := by
        rcases htk : tWord k with ⟨kv, hkv⟩
        interval_cases kv <;> simp_all [phi]
      have hphi9 : phi (tWord k) = [0, 9, 9] := by rw [hk9]; rfl
      have hval' : tWord (i' + 1) = ([0, 9, 9] : List (Fin 10))[j]'(by rw [← hphi9]; exact hj) := by
        rw [show tWord (i' + 1) = (phi (tWord k))[j] from hval]
        exact List.getElem_of_eq hphi9 hj
      have hjv : j = 0 ∨ j = 1 ∨ j = 2 := by
        have : (phi (tWord k)).length = 3 := by rw [hphi9]; rfl
        omega
      rcases hjv with hj0 | hj1 | hj2
      · have : ([0, 9, 9] : List (Fin 10))[j]'(by rw [← hphi9]; exact hj) = 0 := by simp [hj0]
        rw [this] at hval'; rw [hval'] at h1; simp at h1
      · have : ([0, 9, 9] : List (Fin 10))[j]'(by rw [← hphi9]; exact hj) = 9 := by simp [hj1]
        rw [this] at hval'; rw [hval'] at h8; simp at h8
      · have : ([0, 9, 9] : List (Fin 10))[j]'(by rw [← hphi9]; exact hj) = 9 := by simp [hj2]
        rw [this] at hval'; rw [hval'] at h8; simp at h8
    have hj_eq : j = 1 := by
      rcases (show j = 0 ∨ j = 1 by omega) with hj0 | hj1
      · exfalso
        have hz : (phi (tWord k))[0]'(zeroDelim_phi.pos _) = 0 := zeroDelim_phi.getElem_zero _
        have hval0 : tWord (i' + 1) = (phi (tWord k))[0]'(zeroDelim_phi.pos _) := by
          simpa [hj0] using hval
        rw [hz] at hval0; rw [hval0] at h1; simp at h1
      · exact hj1
    constructor
    · have : prefixLen phi tWord k + 2 = prefixLen phi tWord (k + 1) := by
        simp [prefixLen, hlen2]
      have hz := (IsImage_eq_zero_iff zeroDelim_phi tWord_isImage_phi _).mpr ⟨k + 1, rfl⟩
      change tWord (prefixLen phi tWord (k + 1) + 1) = 0 at hz
      have hidx : prefixLen phi tWord (k + 1) + 1 = i' + 1 + 1 := by omega
      rwa [hidx] at hz
    · refine ⟨prefixLen phi tWord k + 1, by omega, ?_⟩
      have hval0 := tWord_isImage_phi k 0 (zeroDelim_phi.pos _)
      rw [Nat.add_zero] at hval0
      exact hval0.trans (zeroDelim_phi.getElem_zero _)

lemma isFactor_nine_bilat_iff (a b : Fin 10) :
    IsFactor u10 [a, 9, b] ↔ (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 9) ∨ (a = 9 ∧ b = 0) := by
  constructor
  · rintro ⟨i, hi⟩
    rw [blockEq_cons, blockEq_cons, blockEq_singleton] at hi
    obtain ⟨ha, h9, hb⟩ := hi
    have hna : inS a 9 = true := by rw [← ha, ← h9]; exact u10_bigram_inS i
    have hnb : inS 9 b = true := by rw [← h9, ← hb]; exact u10_bigram_inS (i + 1)
    have ha' : a = 0 ∨ a = 9 := by
      simp only [inS, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hna
      rcases hna with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩
      · left; exact h
      · exfalso; exact absurd h (by decide)
      · right; exact h
    have hb' : b = 0 ∨ b = 9 := by
      simp only [inS, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hnb
      rcases hnb with (⟨h, _⟩ | ⟨h, _⟩) | ⟨_, h⟩
      · exfalso; exact absurd h (by decide)
      · left; exact h
      · right; exact h
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · left; exact ⟨rfl, rfl⟩
    · right; left; exact ⟨rfl, rfl⟩
    · right; right; exact ⟨rfl, rfl⟩
    · exfalso
      obtain ⟨k, hk⟩ := (u10_eq_nine_iff (i + 1)).mp h9
      have hk1 : u10 (i + 2) = 9 := hb
      have htk0 : tWord k = 0 := by
        by_contra hne
        have hpos : 1 ≤ (tWord k).val := by by_contra h0; exact hne (Fin.ext (by omega))
        have hP_pos : 0 < (P (tWord k).val).length := by
          rw [P_length _ (by omega)]
          have : 2 ≤ 2 ^ (tWord k).val := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (tWord k).val := Nat.pow_le_pow_right (by omega) hpos
          omega
        have hval := u10_W_tWord_isImage k 1 (by change 1 < (P (tWord k).val).length + 1; omega)
        dsimp only at hval
        have hhead : (P (tWord k).val)[0]'hP_pos = 0 := by
          have ho := P_head_zero hpos (by omega)
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hP_pos] at ho
          exact Option.some.inj ho
        have hidx : (P 9).length + (prefixLen W tWord k + 1) = i + 2 := by omega
        rw [hidx] at hval
        have hw1 : (W (tWord k))[1]'(by change 1 < (P (tWord k).val).length + 1; omega) =
            (P (tWord k).val)[0]'hP_pos := rfl
        rw [hw1, hhead] at hval
        exact absurd (hk1.symm.trans hval) (by decide)
      have hk_pos : 1 ≤ k := by
        by_contra h0; have : k = 0 := by omega
        subst this; rw [tWord_zero] at htk0; exact absurd htk0 (by decide)
      have htk_prev0 : tWord (k - 1) = 0 := by
        by_contra hne
        have hpos : 1 ≤ (tWord (k - 1)).val := by by_contra h0; exact hne (Fin.ext (by omega))
        have hplen : prefixLen W tWord k = prefixLen W tWord (k - 1) + (W (tWord (k - 1))).length := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, prefixLen]
        have hP_pos : 0 < (P (tWord (k - 1)).val).length := by
          rw [P_length _ (by omega)]
          have : 2 ≤ 2 ^ (tWord (k - 1)).val := by calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (tWord (k - 1)).val := Nat.pow_le_pow_right (by omega) hpos
          omega
        have hlast_o := P_getLast_zero hpos (by omega)
        have hlast : (P (tWord (k - 1)).val)[(P (tWord (k - 1)).val).length - 1]'(by omega) = 0 := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast_o
          exact Option.some.inj hlast_o
        have hval := u10_W_tWord_isImage (k - 1) (P (tWord (k - 1)).val).length
          (by change (P (tWord (k - 1)).val).length < (P (tWord (k - 1)).val).length + 1; omega)
        dsimp only at hval
        have hidx : (P 9).length + (prefixLen W tWord (k - 1) + (P (tWord (k - 1)).val).length) = i := by
          have hwl : (W (tWord (k - 1))).length = (P (tWord (k - 1)).val).length + 1 := rfl
          omega
        rw [hidx] at hval
        have hget : (W (tWord (k - 1)))[(P (tWord (k - 1)).val).length]'(by
            change (P (tWord (k - 1)).val).length < (P (tWord (k - 1)).val).length + 1; omega) = 0 := by
          have hpos' : (P (tWord (k - 1)).val).length = ((P (tWord (k - 1)).val).length - 1) + 1 := by omega
          calc (W (tWord (k - 1)))[(P (tWord (k - 1)).val).length]'_
              = (W (tWord (k - 1)))[((P (tWord (k - 1)).val).length - 1) + 1]'_ := by congr 1
            _ = (P (tWord (k - 1)).val)[(P (tWord (k - 1)).val).length - 1]'(by omega) := W_getElem_succ _ _ (by omega)
            _ = 0 := hlast
        rw [hget] at hval
        exact absurd (ha.symm.trans hval) (by decide)
      exact tWord_no_zero_zero (k - 1) ⟨htk_prev0, by rwa [show k - 1 + 1 = k by omega]⟩
  · have h_it2 : blockEq tWord 0 (iterT 2) := blockEq_tWord_iterT 2
    have h_it2_eq : iterT 2 = [9, 0, 9, 9, 0, 1, 0, 9, 9, 0, 9, 9] := by decide
    rw [h_it2_eq] at h_it2
    have hW_slice : ∀ k (w : List (Fin 10)), blockEq tWord k w → IsFactor u10 (w.flatMap W) := by
      intro k w hw
      have hblk := IsImage_blockEq_flatMap u10_W_tWord_isImage k w hw
      refine ⟨(P 9).length + prefixLen W tWord k, ?_⟩
      intro j hj
      have := hblk j hj
      dsimp only at this
      rwa [show (P 9).length + prefixLen W tWord k + j = (P 9).length + (prefixLen W tWord k + j) by omega]
    have h_t0 : blockEq tWord 0 [9, 0, 9] := by
      intro j hj
      have hjlt : j < 3 := by simp at hj; omega
      have := h_it2 j (by simp; omega)
      interval_cases j <;> simpa using this
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have h80 : IsFactor u10 [8, 0] := (isFactor_two_u10_iff 8 0).mpr (by decide)
      obtain ⟨k, hk⟩ := h80
      have himg := IsImage_blockEq_flatMap u10_isImage_phi k [8, 0] hk
      exact IsFactor_of_infix (by refine ⟨[], [1], by decide⟩) ⟨prefixLen phi u10 k, himg⟩
    · have hfac := hW_slice 0 [9, 0, 9] h_t0
      have hlast := P_getLast_zero (by omega : 1 ≤ 9) (by omega)
      have hne := P_ne_nil (by omega : 1 ≤ 9) (by omega)
      have hgl : (P 9).getLast hne = 0 := by
        rw [List.getLast?_eq_some_getLast hne] at hlast; exact Option.some.inj hlast
      have hsub : [0, 9, 9] <:+: ([9, 0, 9] : List (Fin 10)).flatMap W := by
        refine ⟨9 :: (P 9).dropLast, P 9, ?_⟩
        have hd := List.dropLast_append_getLast hne; rw [hgl] at hd
        have hfl : ([9, 0, 9] : List (Fin 10)).flatMap W = (9 :: P 9) ++ [9] ++ (9 :: P 9) := by
          rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_singleton]
          rw [show W 9 = 9 :: P 9 from rfl, show W 0 = [9] from rfl]
          simp only [List.append_assoc]
        rw [hfl]
        calc (9 :: (P 9).dropLast) ++ [0, 9, 9] ++ P 9
            = (9 :: ((P 9).dropLast ++ [0])) ++ [9] ++ (9 :: P 9) := by
              simp only [List.append_assoc, List.cons_append, List.nil_append]
          _ = (9 :: P 9) ++ [9] ++ (9 :: P 9) := by rw [hd]
      exact IsFactor_of_infix hsub hfac
    · have hfac := hW_slice 0 [9, 0, 9] h_t0
      have hhead := P_head_zero (by omega : 1 ≤ 9) (by omega)
      have hne := P_ne_nil (by omega : 1 ≤ 9) (by omega)
      have hc : P 9 = 0 :: (P 9).tail := by
        cases hp : P 9 with | nil => exact absurd hp hne | cons a r => simp [hp] at hhead; simp [hhead]
      have hsub : [9, 9, 0] <:+: ([9, 0, 9] : List (Fin 10)).flatMap W := by
        refine ⟨9 :: P 9, (P 9).tail, ?_⟩
        have hfl : ([9, 0, 9] : List (Fin 10)).flatMap W = (9 :: P 9) ++ [9] ++ (9 :: P 9) := by
          rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_singleton]
          rw [show W 9 = 9 :: P 9 from rfl, show W 0 = [9] from rfl]
          simp only [List.append_assoc]
        rw [hfl]
        calc (9 :: P 9) ++ [9, 9, 0] ++ (P 9).tail
            = (9 :: P 9) ++ [9] ++ (9 :: (0 :: (P 9).tail)) := by
              simp only [List.append_assoc, List.cons_append, List.nil_append]
          _ = (9 :: P 9) ++ [9] ++ (9 :: P 9) := by rw [← hc]
      exact IsFactor_of_infix hsub hfac

/-!
### Part 3b: `cornerB` certificates, `isFactor_P_bilat_iff`, and `tWord_ret_spec`

To be appended inside `namespace RichWordsFiveDisproof` after `proof_wip.lean`.
-/

namespace Vec10

/-- Componentwise `≤` on `Vec10`. -/
def leV (a b : Vec10) : Prop :=
  a.v0 ≤ b.v0 ∧ a.v1 ≤ b.v1 ∧ a.v2 ≤ b.v2 ∧ a.v3 ≤ b.v3 ∧ a.v4 ≤ b.v4 ∧
  a.v5 ≤ b.v5 ∧ a.v6 ≤ b.v6 ∧ a.v7 ≤ b.v7 ∧ a.v8 ≤ b.v8 ∧ a.v9 ≤ b.v9

lemma leV_refl (a : Vec10) : leV a a := by
  cases a; simp [leV]

lemma leV_trans {a b c : Vec10} (h1 : leV a b) (h2 : leV b c) : leV a c := by
  cases a; cases b; cases c; simp only [leV] at h1 h2 ⊢; omega

lemma add_leV_right (a b : Vec10) (hb : leV zero b) : leV a (add a b) := by
  cases a; cases b; simp only [leV, zero, add] at hb ⊢; omega

lemma add_leV_left (a b : Vec10) (ha : leV zero a) : leV b (add a b) := by
  cases a; cases b; simp only [leV, zero, add] at ha ⊢; omega

lemma zero_leV_countVec (w : List (Fin 10)) : leV zero (countVec w) := by
  induction w with
  | nil => simp [leV, zero, countVec]
  | cons a t ih =>
    simp only [countVec]
    have hb : leV zero (basis a) := by fin_cases a <;> simp [leV, zero, basis]
    exact leV_trans ih (add_leV_left (basis a) (countVec t) hb)

lemma matMul_mono {a b : Vec10} (h : leV a b) : leV (matMul a) (matMul b) := by
  cases a; cases b; simp only [leV, matMul, sumAll] at h ⊢; omega

lemma chainR_mono {a b : Vec10} (h : leV a b) (t : ℕ) : leV (chainR a t) (chainR b t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact matMul_mono ih

lemma hDot_sub_mono_r {v r1 r2 : Vec10} (h : leV r1 r2) :
    hDot (sub (scale 18 r1) (scale 17 v)) ≤ hDot (sub (scale 18 r2) (scale 17 v)) := by
  cases v; cases r1; cases r2; simp only [leV, hDot, sub, scale] at h ⊢; omega

lemma checkChain_sound_of_le (i j fuel : ℕ) (s : ℕ) (v r0 r : Vec10)
    (hchk : checkChain i j s v r0 fuel = true) (hle : leV r0 r) (t : ℕ) :
    17 * aChain i j (s + t) ≤ hDot (sub (scale 18 (chainR r t)) (scale 17 (chainV i j s v t))) :=
  le_trans (checkChain_sound i j fuel s v r0 hchk t)
    (hDot_sub_mono_r (chainR_mono hle t))

lemma leV_vW8_vW9 : leV (vW 8) (vW 9) := by
  simp [leV, vW, basis, vP, add]

lemma leV_add_mono_left {a b c : Vec10} (h : leV a b) : leV (add a c) (add b c) := by
  cases a; cases b; cases c; simp only [leV, add] at h ⊢; omega

end Vec10

/-! ### `cornerB` bilateral sets and exact `phi`/`pi` lift certificates -/

def cornerB (i j : Fin 9) (k : Fin 4) (a b : Fin 10) : Bool :=
  let i10 : Fin 10 := ⟨i.val, by omega⟩
  let j10 : Fin 10 := ⟨j.val, by omega⟩
  match k with
  | ⟨0, _⟩ => (a == i10 && b == j10) || (a == i10 && b == 9) || (a == 9 && b == j10)
  | ⟨1, _⟩ => (a == i10 && b == 9) || (a == 9 && b == j10) || (a == 9 && b == 9)
  | ⟨2, _⟩ => (a == i10 && b == j10) || (a == i10 && b == 9) || (a == 9 && b == 9)
  | ⟨3, _⟩ => (a == i10 && b == j10) || (a == 9 && b == j10) || (a == 9 && b == 9)

def liftB_phi (B : Fin 10 → Fin 10 → Bool) (x y : List (Fin 10)) (la rb : Fin 10) : Bool :=
  (List.finRange 10).any fun a =>
    match matchSuffixGen x (phi a) with
    | none => false
    | some la' =>
      la' == la &&
      (List.finRange 10).any fun b =>
        B a b &&
        match matchPrefixGen y ((phi b).tail ++ [0]) with
        | none => false
        | some rb' => rb' == rb

def isBispecialB (B : Fin 10 → Fin 10 → Bool) : Bool :=
  let nL := ((List.finRange 10).filter fun a => (List.finRange 10).any fun b => B a b).length
  let nR := ((List.finRange 10).filter fun b => (List.finRange 10).any fun a => B a b).length
  2 ≤ nL && 2 ≤ nR

def phiExtCands : List (List (Fin 10)) := [[], [9]]

lemma matchSuffix_phi_nil : ∀ a : Fin 10,
    matchSuffixGen ([] : List (Fin 10)) (phi a) =
      some (if h : a.val < 9 then ⟨a.val + 1, by omega⟩ else 9) := by decide

lemma matchSuffix_phi_nine : ∀ a : Fin 10,
    matchSuffixGen ([9] : List (Fin 10)) (phi a) =
      if a = 8 then some 0 else if a = 9 then some 9 else none := by decide

lemma matchPrefix_phi_nil : ∀ b : Fin 10,
    matchPrefixGen ([] : List (Fin 10)) ((phi b).tail ++ [0]) =
      some (if h : b.val < 9 then ⟨b.val + 1, by omega⟩ else 9) := by decide

lemma matchPrefix_phi_nine : ∀ b : Fin 10,
    matchPrefixGen ([9] : List (Fin 10)) ((phi b).tail ++ [0]) =
      if b = 8 then some 0 else if b = 9 then some 9 else none := by decide

private def phiMatchL (x : List (Fin 10)) (a : Fin 10) : Option (Fin 10) :=
  if x = [] then some (if h : a.val < 9 then ⟨a.val + 1, by omega⟩ else 9)
  else if a = 8 then some 0 else if a = 9 then some 9 else none

private lemma liftB_phi_cornerB_eq (i j : Fin 9) (k : Fin 4) (x y : List (Fin 10))
    (hx : x = [] ∨ x = [9]) (hy : y = [] ∨ y = [9]) (la rb : Fin 10) :
    liftB_phi (cornerB i j k) x y la rb = true ↔
      ∃ a b : Fin 10, cornerB i j k a b = true ∧ phiMatchL x a = some la ∧ phiMatchL y b = some rb := by
  have hmL : ∀ a, matchSuffixGen x (phi a) = phiMatchL x a := by
    intro a; rcases hx with rfl | rfl
    · simpa [phiMatchL] using matchSuffix_phi_nil a
    · simpa [phiMatchL] using matchSuffix_phi_nine a
  have hmR : ∀ b, matchPrefixGen y ((phi b).tail ++ [0]) = phiMatchL y b := by
    intro b; rcases hy with rfl | rfl
    · simpa [phiMatchL] using matchPrefix_phi_nil b
    · simpa [phiMatchL] using matchPrefix_phi_nine b
  unfold liftB_phi
  simp only [List.any_eq_true, List.mem_finRange, true_and, hmL, hmR]
  constructor
  · rintro ⟨a, h⟩
    cases hs : phiMatchL x a with
    | none => simp [hs] at h
    | some la' =>
      rw [hs] at h
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_finRange, true_and] at h
      obtain ⟨hla, b, hbab, hbp⟩ := h
      cases hp : phiMatchL y b with
      | none => simp [hp] at hbp
      | some rb' =>
        rw [hp] at hbp
        simp only [beq_iff_eq] at hbp
        exact ⟨a, b, hbab, hla ▸ hs, hbp ▸ hp⟩
  · rintro ⟨a, b, hbab, hs, hp⟩
    refine ⟨a, ?_⟩
    rw [hs]
    simp only [Bool.and_eq_true, beq_iff_eq, true_and, List.any_eq_true, List.mem_finRange]
    exact ⟨b, hbab, by rw [hp]; simp⟩

lemma phiExt_cornerB_exact : ∀ (i j : Fin 9) (k : Fin 4) (x y : List (Fin 10)),
    x ∈ phiExtCands → y ∈ phiExtCands →
    (isBispecialB (liftB_phi (cornerB i j k) x y) = true ↔
      x = (if i.val = 8 then [9] else []) ∧ y = (if j.val = 8 then [9] else [])) ∧
    (∀ a b : Fin 10,
      liftB_phi (cornerB i j k) (if i.val = 8 then [9] else []) (if j.val = 8 then [9] else []) a b =
        cornerB ⟨(i.val + 1) % 9, Nat.mod_lt _ (by omega)⟩ ⟨(j.val + 1) % 9, Nat.mod_lt _ (by omega)⟩ k a b) := by
  have hmemL_all : ∀ (i j : Fin 9) (k : Fin 4) (a b : Fin 10),
      cornerB i j k a b = true → a = ⟨i.val, by omega⟩ ∨ a = 9 := by
    intro i j k a b h
    fin_cases k <;> simp only [cornerB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h <;>
      rcases h with (⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩ <;> simp [h1]
  have hmemR_all : ∀ (i j : Fin 9) (k : Fin 4) (a b : Fin 10),
      cornerB i j k a b = true → b = ⟨j.val, by omega⟩ ∨ b = 9 := by
    intro i j k a b h
    fin_cases k <;> simp only [cornerB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h <;>
      rcases h with (⟨_, h2⟩ | ⟨_, h2⟩) | ⟨_, h2⟩ <;> simp [h2]
  have hhasL : ∀ (i j : Fin 9) (k : Fin 4),
      (∃ b, cornerB i j k ⟨i.val, by omega⟩ b = true) ∧ (∃ b, cornerB i j k 9 b = true) := by
    intro i j k; fin_cases k
    · exact ⟨⟨9, by simp [cornerB]⟩, ⟨⟨j.val, by omega⟩, by simp [cornerB]⟩⟩
    · exact ⟨⟨9, by simp [cornerB]⟩, ⟨9, by simp [cornerB]⟩⟩
    · exact ⟨⟨9, by simp [cornerB]⟩, ⟨9, by simp [cornerB]⟩⟩
    · exact ⟨⟨⟨j.val, by omega⟩, by simp [cornerB]⟩, ⟨9, by simp [cornerB]⟩⟩
  have hhasR : ∀ (i j : Fin 9) (k : Fin 4),
      (∃ a, cornerB i j k a ⟨j.val, by omega⟩ = true) ∧ (∃ a, cornerB i j k a 9 = true) := by
    intro i j k; fin_cases k
    · exact ⟨⟨9, by simp [cornerB]⟩, ⟨⟨i.val, by omega⟩, by simp [cornerB]⟩⟩
    · exact ⟨⟨9, by simp [cornerB]⟩, ⟨9, by simp [cornerB]⟩⟩
    · exact ⟨⟨⟨i.val, by omega⟩, by simp [cornerB]⟩, ⟨9, by simp [cornerB]⟩⟩
    · exact ⟨⟨9, by simp [cornerB]⟩, ⟨9, by simp [cornerB]⟩⟩
  intro i j k x y hx hy
  simp only [phiExtCands, List.mem_cons, List.not_mem_nil, or_false] at hx hy
  have hlift : ∀ a b : Fin 10,
      liftB_phi (cornerB i j k) (if i.val = 8 then [9] else []) (if j.val = 8 then [9] else []) a b =
        cornerB ⟨(i.val + 1) % 9, Nat.mod_lt _ (by omega)⟩ ⟨(j.val + 1) % 9, Nat.mod_lt _ (by omega)⟩ k a b := by
    intro a b
    apply Bool.eq_iff_iff.mpr
    rw [liftB_phi_cornerB_eq i j k _ _ (by split_ifs <;> simp) (by split_ifs <;> simp)]
    have hM_iff : ∀ (m : Fin 9) (u : Fin 10), (u = ⟨m.val, by omega⟩ ∨ u = 9) →
        ∀ c : Fin 10,
          phiMatchL (if m.val = 8 then [9] else []) u = some c ↔
          (u = ⟨m.val, by omega⟩ ∧ c = ⟨(m.val + 1) % 9, by omega⟩) ∨ (u = 9 ∧ c = 9) := by
      intro m u hu c
      rcases hu with rfl | rfl <;> fin_cases m <;>
        simp [phiMatchL] <;> exact ⟨Eq.symm, Eq.symm⟩
    have hL_iff := hM_iff i
    have hR_iff := hM_iff j
    have hni : (⟨i.val, by omega⟩ : Fin 10) ≠ 9 := by intro h; have := congrArg Fin.val h; simp at this; omega
    have hnj : (⟨j.val, by omega⟩ : Fin 10) ≠ 9 := by intro h; have := congrArg Fin.val h; simp at this; omega
    have hni' : (⟨(i.val + 1) % 9, by omega⟩ : Fin 10) ≠ 9 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hnj' : (⟨(j.val + 1) % 9, by omega⟩ : Fin 10) ≠ 9 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    constructor
    · rintro ⟨u, v, huv, hlu, hrv⟩
      have hu := hmemL_all i j k u v huv
      have hv := hmemR_all i j k u v huv
      rw [hL_iff u hu a] at hlu
      rw [hR_iff v hv b] at hrv
      fin_cases k <;> simp only [cornerB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at huv ⊢ <;>
        rcases hlu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hrv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals
        first
        | (simp only [true_and, and_true, true_or, or_true]; done)
        | (exfalso
           rcases huv with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;>
             first | exact hni h1 | exact hni h1.symm | exact hnj h2 | exact hnj h2.symm)
    · intro hab
      fin_cases k <;> simp only [cornerB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hab
      all_goals
        rcases hab with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
        all_goals
          first
          | exact ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, by simp [cornerB],
              (hL_iff _ (Or.inl rfl) _).mpr (Or.inl ⟨rfl, rfl⟩),
              (hR_iff _ (Or.inl rfl) _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
          | exact ⟨⟨i.val, by omega⟩, 9, by simp [cornerB],
              (hL_iff _ (Or.inl rfl) _).mpr (Or.inl ⟨rfl, rfl⟩),
              (hR_iff _ (Or.inr rfl) _).mpr (Or.inr ⟨rfl, rfl⟩)⟩
          | exact ⟨9, ⟨j.val, by omega⟩, by simp [cornerB],
              (hL_iff _ (Or.inr rfl) _).mpr (Or.inr ⟨rfl, rfl⟩),
              (hR_iff _ (Or.inl rfl) _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
          | exact ⟨9, 9, by simp [cornerB],
              (hL_iff _ (Or.inr rfl) _).mpr (Or.inr ⟨rfl, rfl⟩),
              (hR_iff _ (Or.inr rfl) _).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  refine ⟨?_, hlift⟩
  have hsub_len : ∀ {p q : Fin 10 → Bool} (l : List (Fin 10)),
      (∀ a ∈ l, p a = true → q a = true) → (l.filter p).length ≤ (l.filter q).length := by
    intro p q l h; induction l with
    | nil => simp
    | cons a r ih =>
      simp only [List.filter_cons]
      by_cases hp : p a = true
      · simp [hp, h a (by simp) hp]; exact ih (fun x hx => h x (by simp [hx]))
      · by_cases hq : q a = true
        · simp [hp, hq]; exact Nat.le_succ_of_le (ih (fun x hx => h x (by simp [hx])))
        · simp [hp, hq]; exact ih (fun x hx => h x (by simp [hx]))
  have hiff_xy : isBispecialB (liftB_phi (cornerB i j k) x y) = true ↔
      x = (if i.val = 8 then [9] else []) ∧ y = (if j.val = 8 then [9] else []) := by
    have hcard_pair : ∀ (c1 c2 : Fin 10), c1 ≠ c2 →
        2 ≤ ((List.finRange 10).filter fun a => decide (a = c1 ∨ a = c2)).length := by
      intro c1 c2 hne
      have hsub : ({c1, c2} : Finset (Fin 10)) ⊆
          (((List.finRange 10).filter fun a => decide (a = c1 ∨ a = c2)).toFinset) := by
        intro a ha; simp at ha ⊢; exact ha
      have hnd : ((List.finRange 10).filter fun a => decide (a = c1 ∨ a = c2)).Nodup :=
        (List.nodup_finRange 10).filter _
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne, List.toFinset_card_of_nodup hnd] at this
      exact this
    have hcard_le1 : ∀ (c : Fin 10),
        ¬ (2 ≤ ((List.finRange 10).filter fun a => decide (a = c)).length) := by
      intro c
      have hnd : ((List.finRange 10).filter fun a => decide (a = c)).Nodup :=
        (List.nodup_finRange 10).filter _
      have hle : (((List.finRange 10).filter fun a => decide (a = c)).toFinset) ⊆ {c} := by
        intro a ha; simp at ha ⊢; exact ha
      have := Finset.card_le_card hle
      rw [Finset.card_singleton, List.toFinset_card_of_nodup hnd] at this
      omega
    have hcard0 : ¬ (2 ≤ ((List.finRange 10).filter fun (_ : Fin 10) => false).length) := by decide
    constructor
    · intro hbis
      unfold isBispecialB at hbis
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbis
      have hokx : x = if i.val = 8 then [9] else [] := by
        by_contra hne
        have hbad : ∃ (c : Fin 10), ∀ la rb : Fin 10,
            liftB_phi (cornerB i j k) x y la rb = true → la = c := by
          rcases hx with rfl | rfl <;> by_cases h8 : i.val = 8
          · refine ⟨9, fun la rb h => ?_⟩
            obtain ⟨u, v, huv, hlu, _⟩ := (liftB_phi_cornerB_eq i j k [] y (Or.inl rfl) hy la rb).mp h
            rcases hmemL_all i j k u v huv with rfl | rfl <;> simp [phiMatchL, h8] at hlu <;> exact hlu.symm
          · exact absurd (by simp [h8]) hne
          · exact absurd (by simp [h8]) hne
          · refine ⟨9, fun la rb h => ?_⟩
            obtain ⟨u, v, huv, hlu, _⟩ := (liftB_phi_cornerB_eq i j k [9] y (Or.inr rfl) hy la rb).mp h
            rcases hmemL_all i j k u v huv with rfl | rfl
            · have : (⟨i.val, by omega⟩ : Fin 10) ≠ 8 := by intro hc; have := congrArg Fin.val hc; simp at this; omega
              have : (⟨i.val, by omega⟩ : Fin 10) ≠ 9 := by intro hc; have := congrArg Fin.val hc; simp at this; omega
              simp [phiMatchL, *] at hlu
            · simp [phiMatchL] at hlu; exact hlu.symm
        obtain ⟨c, hc⟩ := hbad
        have hle : ((List.finRange 10).filter fun a => (List.finRange 10).any fun b => liftB_phi (cornerB i j k) x y a b).length ≤
            ((List.finRange 10).filter fun a => decide (a = c)).length :=
          hsub_len (List.finRange 10) (fun a _ ha => by
            simp only [List.any_eq_true, List.mem_finRange, true_and] at ha
            obtain ⟨b, hb⟩ := ha; simp [hc a b hb])
        exact hcard_le1 c (le_trans hbis.1 hle)
      have hoky : y = if j.val = 8 then [9] else [] := by
        by_contra hne
        have hbad : ∃ (c : Fin 10), ∀ la rb : Fin 10,
            liftB_phi (cornerB i j k) x y la rb = true → rb = c := by
          rcases hy with rfl | rfl <;> by_cases h8 : j.val = 8
          · refine ⟨9, fun la rb h => ?_⟩
            obtain ⟨u, v, huv, _, hrv⟩ := (liftB_phi_cornerB_eq i j k x [] hx (Or.inl rfl) la rb).mp h
            rcases hmemR_all i j k u v huv with rfl | rfl <;> simp [phiMatchL, h8] at hrv <;> exact hrv.symm
          · exact absurd (by simp [h8]) hne
          · exact absurd (by simp [h8]) hne
          · refine ⟨9, fun la rb h => ?_⟩
            obtain ⟨u, v, huv, _, hrv⟩ := (liftB_phi_cornerB_eq i j k x [9] hx (Or.inr rfl) la rb).mp h
            rcases hmemR_all i j k u v huv with rfl | rfl
            · have : (⟨j.val, by omega⟩ : Fin 10) ≠ 8 := by intro hc; have := congrArg Fin.val hc; simp at this; omega
              have : (⟨j.val, by omega⟩ : Fin 10) ≠ 9 := by intro hc; have := congrArg Fin.val hc; simp at this; omega
              simp [phiMatchL, *] at hrv
            · simp [phiMatchL] at hrv; exact hrv.symm
        obtain ⟨c, hc⟩ := hbad
        have hle : ((List.finRange 10).filter fun b => (List.finRange 10).any fun a => liftB_phi (cornerB i j k) x y a b).length ≤
            ((List.finRange 10).filter fun b => decide (b = c)).length :=
          hsub_len (List.finRange 10) (fun b _ hb => by
            simp only [List.any_eq_true, List.mem_finRange, true_and] at hb
            obtain ⟨a, ha⟩ := hb; simp [hc a b ha])
        exact hcard_le1 c (le_trans hbis.2 hle)
      exact ⟨hokx, hoky⟩
    · rintro ⟨rfl, rfl⟩
      unfold isBispecialB
      simp only [hlift, Bool.and_eq_true, decide_eq_true_eq]
      let i' : Fin 9 := ⟨(i.val + 1) % 9, Nat.mod_lt _ (by omega)⟩
      let j' : Fin 9 := ⟨(j.val + 1) % 9, Nat.mod_lt _ (by omega)⟩
      have hni' : (⟨i'.val, by omega⟩ : Fin 10) ≠ 9 := by intro h; have := congrArg Fin.val h; simp at this; omega
      have hnj' : (⟨j'.val, by omega⟩ : Fin 10) ≠ 9 := by intro h; have := congrArg Fin.val h; simp at this; omega
      constructor
      · have hle := hcard_pair ⟨i'.val, by omega⟩ 9 hni'
        refine le_trans hle (hsub_len (List.finRange 10) (fun a _ ha => by
          simp only [decide_eq_true_eq] at ha
          simp only [List.any_eq_true, List.mem_finRange, true_and]
          rcases ha with rfl | rfl
          · exact (hhasL i' j' k).1
          · exact (hhasL i' j' k).2))
      · have hle := hcard_pair ⟨j'.val, by omega⟩ 9 hnj'
        refine le_trans hle (hsub_len (List.finRange 10) (fun b _ hb => by
          simp only [decide_eq_true_eq] at hb
          simp only [List.any_eq_true, List.mem_finRange, true_and]
          rcases hb with rfl | rfl
          · exact (hhasR i' j' k).1
          · exact (hhasR i' j' k).2))
  exact hiff_xy

lemma B_P_zero_eq_inS : ∀ a b : Fin 10, B_P 0 a b = inS a b := by decide

lemma B_P_eight_eq_cornerB : ∀ a b : Fin 10, B_P 8 a b = cornerB 8 8 1 a b := by decide

lemma phiExt_B_P_exact_bool : ∀ (k : Fin 8) (bx by_ : Bool),
    let x : List (Fin 10) := if bx then [9] else []
    let y : List (Fin 10) := if by_ then [9] else []
    (isBispecialB (liftB_phi (B_P ⟨k.val, by omega⟩) x y) = true ↔ !(bx && by_)) := by
  decide

lemma phiExt_B_P_exact : ∀ (k : Fin 8) (x y : List (Fin 10)),
    x ∈ phiExtCands → y ∈ phiExtCands →
    (isBispecialB (liftB_phi (B_P ⟨k.val, by omega⟩) x y) = true ↔
      (x = [] ∧ y = []) ∨ (x = [] ∧ y = [9]) ∨ (x = [9] ∧ y = [])) := by
  intro k x y hx hy
  simp only [phiExtCands, List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simpa using phiExt_B_P_exact_bool k false false
  · simpa using phiExt_B_P_exact_bool k false true
  · simpa using phiExt_B_P_exact_bool k true false
  · simpa using phiExt_B_P_exact_bool k true true

lemma phiExt_B_P_lift_00 : ∀ (k : Fin 8) (a b : Fin 10),
    liftB_phi (B_P ⟨k.val, by omega⟩) [] [] a b = B_P ⟨k.val + 1, by omega⟩ a b := by
  decide

lemma phiExt_B_P_lift_09 : ∀ (k : Fin 8) (a b : Fin 10),
    liftB_phi (B_P ⟨k.val, by omega⟩) [] [9] a b = cornerB ⟨k.val + 1, by omega⟩ 0 2 a b := by
  decide

lemma phiExt_B_P_lift_90 : ∀ (k : Fin 8) (a b : Fin 10),
    liftB_phi (B_P ⟨k.val, by omega⟩) [9] [] a b = cornerB 0 ⟨k.val + 1, by omega⟩ 3 a b := by
  decide

def liftMaskPi (B : Fin 10 → Fin 10 → Bool) (x y : List (Fin 5)) : Nat :=
  (List.finRange 10).foldl (fun acc a =>
    match matchSuffix x (pi a) with
    | none => acc
    | some la =>
      (List.finRange 10).foldl (fun acc2 b =>
        if B a b then
          match matchPrefix y ((pi b).tail ++ [0]) with
          | none => acc2
          | some rb => acc2 ||| (1 <<< (la.val * 5 + rb.val))
        else acc2) acc) 0

lemma lcs_pi_i_9_len : ∀ i : Fin 9,
    (lcs (pi ⟨i.val, by omega⟩) (pi 9)).length = (Vec10.lcsPi i.val).toNat := by decide

/-- Left and right letters of `pi i` vs `pi 9` right outside their longest common suffix. -/
lemma pi_lcs_diff_letters : ∀ i : Fin 9,
    let a : Fin 10 := ⟨i.val, by omega⟩
    let sx := lcs (pi a) (pi 9)
    matchSuffixGen sx (pi a) ≠ none ∧
    matchSuffixGen sx (pi 9) ≠ none ∧
    matchSuffixGen sx (pi a) ≠ matchSuffixGen sx (pi 9) ∧
    matchPrefixGen sx.reverse ((pi a).tail ++ [0]) = matchSuffixGen sx (pi a) ∧
    matchPrefixGen sx.reverse ((pi 9).tail ++ [0]) = matchSuffixGen sx (pi 9) := by
  decide

/-- If `sx` is a common suffix of `pi a` and `pi 9` with distinct preceding letters,
    then `sx = lcs (pi a) (pi 9)`. -/
lemma eq_lcs_of_matchSuffix_ne (a : Fin 9) (sx : List (Fin 5)) (la1 la2 : Fin 5)
    (h1 : matchSuffixGen sx (pi ⟨a.val, by omega⟩) = some la1)
    (h2 : matchSuffixGen sx (pi 9) = some la2)
    (hne : la1 ≠ la2) :
    sx = lcs (pi ⟨a.val, by omega⟩) (pi 9) := by
  have haux : ∀ (u v : List (Fin 5)) (t : List (Fin 5)) (c1 c2 : Fin 5),
      t.length < u.length → t.length < v.length →
      t <+: u → t <+: v →
      u[t.length]? = some c1 → v[t.length]? = some c2 → c1 ≠ c2 →
      t = lcsAux u v := by
    intro u v t c1 c2
    induction t generalizing u v with
    | nil =>
      intro hu hv _ _ h1' h2' hne'
      cases u with
      | nil => simp at hu
      | cons x xs =>
        cases v with
        | nil => simp at hv
        | cons y ys =>
          simp only [List.length_nil, List.getElem?_cons_zero, Option.some.injEq] at h1' h2'
          have : x ≠ y := by rwa [← h1', ← h2'] at hne'
          simp [lcsAux, this]
    | cons d ds ih =>
      intro hu hv hpu hpv h1' h2' hne'
      cases u with
      | nil => simp at hu
      | cons x xs =>
        cases v with
        | nil => simp at hv
        | cons y ys =>
          have hdx : d = x := by
            rcases hpu with ⟨r, hr⟩; simpa using congrArg List.head? hr
          have hdy : d = y := by
            rcases hpv with ⟨r, hr⟩; simpa using congrArg List.head? hr
          have hxy : x = y := hdx.symm.trans hdy
          subst hxy; subst hdx
          have hp1 : ds <+: xs := by rcases hpu with ⟨r, hr⟩; exact ⟨r, by simpa using hr⟩
          have hp2 : ds <+: ys := by rcases hpv with ⟨r, hr⟩; exact ⟨r, by simpa using hr⟩
          simp only [List.length_cons, List.getElem?_cons_succ] at hu hv h1' h2'
          simp only [lcsAux, ↓reduceIte, List.cons.injEq, true_and]
          exact ih xs ys (by omega) (by omega) hp1 hp2 h1' h2' hne'
  obtain ⟨p1, hp1⟩ := (matchSuffixGen_eq_some_iff sx (pi ⟨a.val, by omega⟩) la1).mp h1
  obtain ⟨p2, hp2⟩ := (matchSuffixGen_eq_some_iff sx (pi 9) la2).mp h2
  have hl1 : sx.length < (pi ⟨a.val, by omega⟩).length := by
    have := congrArg List.length hp1; simp only [List.length_append, List.length_singleton] at this; omega
  have hl2 : sx.length < (pi 9).length := by
    have := congrArg List.length hp2; simp only [List.length_append, List.length_singleton] at this; omega
  have hpr1 : sx.reverse <+: (pi ⟨a.val, by omega⟩).reverse :=
    ⟨la1 :: p1.reverse, by
      have := congrArg List.reverse hp1
      rw [List.reverse_append, List.reverse_append, List.reverse_singleton] at this
      simpa only [List.singleton_append] using this.symm⟩
  have hpr2 : sx.reverse <+: (pi 9).reverse :=
    ⟨la2 :: p2.reverse, by
      have := congrArg List.reverse hp2
      rw [List.reverse_append, List.reverse_append, List.reverse_singleton] at this
      simpa only [List.singleton_append] using this.symm⟩
  have hget1 : (pi ⟨a.val, by omega⟩).reverse[sx.reverse.length]? = some la1 := by
    have := congrArg List.reverse hp1
    rw [List.reverse_append, List.reverse_append, List.reverse_singleton] at this
    rw [this, List.getElem?_append_right le_rfl]; simp
  have hget2 : (pi 9).reverse[sx.reverse.length]? = some la2 := by
    have := congrArg List.reverse hp2
    rw [List.reverse_append, List.reverse_append, List.reverse_singleton] at this
    rw [this, List.getElem?_append_right le_rfl]; simp
  have hrev := haux (pi ⟨a.val, by omega⟩).reverse (pi 9).reverse sx.reverse la1 la2
    (by simp [hl1]) (by simp [hl2]) hpr1 hpr2 hget1 hget2 hne
  unfold lcs
  have := congrArg List.reverse hrev
  simpa using this

/-- Every `cornerB` `pi`-lift is uniquely determined with `|E|-|L|-|R|+1 = |D|-1` (if pal) else `0`. -/
lemma cornerB_pi_len_and_bilat (i j : Fin 9) (k : Fin 4) (sx py : List (Fin 5))
    (hL : ∃ l1 l2 : Fin 5, l1 ≠ l2 ∧
      (∃ a1 b1, cornerB i j k a1 b1 = true ∧ matchSuffixGen sx (pi a1) = some l1 ∧ (matchPrefixGen py ((pi b1).tail ++ [0])).isSome) ∧
      (∃ a2 b2, cornerB i j k a2 b2 = true ∧ matchSuffixGen sx (pi a2) = some l2 ∧ (matchPrefixGen py ((pi b2).tail ++ [0])).isSome))
    (hR : ∃ r1 r2 : Fin 5, r1 ≠ r2 ∧
      (∃ a1 b1, cornerB i j k a1 b1 = true ∧ (matchSuffixGen sx (pi a1)).isSome ∧ matchPrefixGen py ((pi b1).tail ++ [0]) = some r1) ∧
      (∃ a2 b2, cornerB i j k a2 b2 = true ∧ (matchSuffixGen sx (pi a2)).isSome ∧ matchPrefixGen py ((pi b2).tail ++ [0]) = some r2)) :
    sx = lcs (pi ⟨i.val, by omega⟩) (pi 9) ∧
    py = (lcs (pi ⟨j.val, by omega⟩) (pi 9)).reverse ∧
    sx.length = (Vec10.lcsPi i.val).toNat ∧
    py.length = (Vec10.lcsPi j.val).toNat := by
  obtain ⟨l1, l2, hlne, ⟨a1, b1, hB1, hm1, _⟩, ⟨a2, b2, hB2, hm2, _⟩⟩ := hL
  obtain ⟨r1, r2, hrne, ⟨a1', b1', hB1', _, hp1⟩, ⟨a2', b2', hB2', _, hp2⟩⟩ := hR
  have hmemL : ∀ a b, cornerB i j k a b = true → a = ⟨i.val, by omega⟩ ∨ a = 9 := by
    intro a b h; fin_cases k <;> simp [cornerB] at h <;> tauto
  have hmemR : ∀ a b, cornerB i j k a b = true → b = ⟨j.val, by omega⟩ ∨ b = 9 := by
    intro a b h; fin_cases k <;> simp [cornerB] at h <;> tauto
  have hsx : sx = lcs (pi ⟨i.val, by omega⟩) (pi 9) := by
    rcases hmemL a1 b1 hB1 with h1a | h1a <;> rcases hmemL a2 b2 hB2 with h2a | h2a
    · rw [h1a] at hm1; rw [h2a] at hm2; rw [hm1] at hm2; exact absurd (Option.some.inj hm2) hlne
    · rw [h1a] at hm1; rw [h2a] at hm2; exact eq_lcs_of_matchSuffix_ne i sx l1 l2 hm1 hm2 hlne
    · rw [h1a] at hm1; rw [h2a] at hm2; exact eq_lcs_of_matchSuffix_ne i sx l2 l1 hm2 hm1 hlne.symm
    · rw [h1a] at hm1; rw [h2a] at hm2; rw [hm1] at hm2; exact absurd (Option.some.inj hm2) hlne
  have hpy_rev : py.reverse = lcs (pi ⟨j.val, by omega⟩) (pi 9) := by
    have hms : ∀ b r, matchPrefixGen py ((pi b).tail ++ [0]) = some r →
        matchSuffixGen py.reverse (pi b) = some r := by
      intro b r hp
      obtain ⟨q, hq⟩ := (matchPrefixGen_eq_some_iff py ((pi b).tail ++ [0]) r).mp hp
      rw [← pi_reverse_eq_tail_zero b] at hq
      rw [matchSuffixGen_eq_some_iff]
      refine ⟨q.reverse, ?_⟩
      have := congrArg List.reverse hq
      simpa only [List.reverse_reverse, List.reverse_append, List.reverse_singleton, List.append_assoc] using this
    have hp1' := hms b1' r1 hp1; have hp2' := hms b2' r2 hp2
    rcases hmemR a1' b1' hB1' with h1b | h1b <;> rcases hmemR a2' b2' hB2' with h2b | h2b
    · rw [h1b] at hp1'; rw [h2b] at hp2'; rw [hp1'] at hp2'; exact absurd (Option.some.inj hp2') hrne
    · rw [h1b] at hp1'; rw [h2b] at hp2'; exact eq_lcs_of_matchSuffix_ne j py.reverse r1 r2 hp1' hp2' hrne
    · rw [h1b] at hp1'; rw [h2b] at hp2'; exact eq_lcs_of_matchSuffix_ne j py.reverse r2 r1 hp2' hp1' hrne.symm
    · rw [h1b] at hp1'; rw [h2b] at hp2'; rw [hp1'] at hp2'; exact absurd (Option.some.inj hp2') hrne
  have hpy : py = (lcs (pi ⟨j.val, by omega⟩) (pi 9)).reverse := by
    have := congrArg List.reverse hpy_rev; simpa using this
  exact ⟨hsx, hpy, by rw [hsx]; exact lcs_pi_i_9_len i, by rw [hpy, List.length_reverse]; exact lcs_pi_i_9_len j⟩

/-! ### Bilateral characterization of `P k` in `u10` (`1 ≤ k ≤ 8`) -/

lemma isFactor_P_bilat_iff {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (a b : Fin 10) :
    IsFactor u10 (a :: P k ++ [b]) ↔ B_P ⟨k, by omega⟩ a b = true := by
  have hk9 : k ≤ 9 := by omega
  have hk10 : k < 10 := by omega
  have hPne : P k ≠ [] := P_ne_nil hk1 hk9
  have hP9_not : (9 : Fin 10) ∉ P k := P_mem_nine_false hk9
  constructor
  · rintro ⟨i, hi⟩
    have hsplit : blockEq u10 i [a] ∧ blockEq u10 (i + 1) (P k) ∧
        blockEq u10 (i + 1 + (P k).length) [b] := by
      have h1 := blockEq_append.mp (show blockEq u10 i ((a :: P k) ++ [b]) from hi)
      have h2 := blockEq_append.mp (show blockEq u10 i ([a] ++ P k) from h1.1)
      refine ⟨h2.1, h2.2, ?_⟩
      have heq_idx : i + 1 + (P k).length = i + (a :: P k).length := by simp; omega
      rw [heq_idx]; exact h1.2
    have ha_eq : u10 i = a := blockEq_singleton.mp hsplit.1
    have hb_eq : u10 (i + 1 + (P k).length) = b := blockEq_singleton.mp hsplit.2.2
    have hno9_mid : ∀ t, t < (P k).length → u10 (i + 1 + t) ≠ 9 := by
      intro t ht h9
      apply hP9_not
      have hget := hsplit.2.1 t ht
      rw [h9] at hget
      exact hget ▸ List.mem_iff_getElem.mpr ⟨t, ht, rfl⟩
    by_cases hltP9 : i + 1 < (P 9).length
    · have hend_le : i + 1 + (P k).length ≤ (P 9).length := by
        by_contra hgt; push Not at hgt
        have h9 : u10 (P 9).length = 9 := (u10_eq_nine_iff (P 9).length).mpr ⟨0, by simp [prefixLen]⟩
        exact hno9_mid ((P 9).length - (i + 1)) (by omega)
          (by rwa [show i + 1 + ((P 9).length - (i + 1)) = (P 9).length by omega])
      have hl_eq : (P 9).take (i + 1) ++ P k ++ (P 9).drop (i + 1 + (P k).length) = P 9 := by
        apply List.ext_getElem (by
          have hP9l : (P 9).length = 2 ^ 9 - 1 := P_length 9 (by omega)
          simp only [List.length_append, List.length_take, List.length_drop]; omega)
        intro t h1 h2
        by_cases h_1 : t < i + 1
        · rw [List.getElem_append_left (by simp only [List.length_append, List.length_take]; omega),
            List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]
        · by_cases h_2 : t < i + 1 + (P k).length
          · rw [List.getElem_append_left (by simp only [List.length_append, List.length_take]; omega),
              List.getElem_append_right (by simp only [List.length_take]; omega)]
            have hmin : min (i + 1) (P 9).length = i + 1 := Nat.min_eq_left (by omega)
            have hPk := hsplit.2.1 (t - (i + 1)) (by omega)
            have hP9 := u10_P9_prefix t h2
            rw [Nat.zero_add] at hP9
            rw [show i + 1 + (t - (i + 1)) = t by omega] at hPk
            have hres := hPk.symm.trans hP9
            simpa only [List.length_take, hmin] using hres
          · rw [List.getElem_append_right (by simp only [List.length_append, List.length_take]; omega)]
            have hmin : min (i + 1) (P 9).length = i + 1 := Nat.min_eq_left (by omega)
            have hidx : i + 1 + (P k).length + (t - (i + 1 + (P k).length)) = t := by omega
            simp only [List.length_append, List.length_take, hmin, List.getElem_drop, hidx]
      have hocc := P_occ_in_P hk1 hk9 le_rfl ((P 9).take (i + 1)) ((P 9).drop (i + 1 + (P k).length)) hl_eq.symm
      have hl_ne : (P 9).take (i + 1) ≠ [] := by
        intro hn; have := congrArg List.length hn; simp only [List.length_take, List.length_nil] at this; omega
      have ha_gl : ((P 9).take (i + 1)).getLast? = some a := by
        rw [List.getLast?_eq_some_getLast hl_ne, List.getLast_eq_getElem]
        have hmin : min (i + 1) (P 9).length = i + 1 := Nat.min_eq_left (by omega)
        simp only [List.length_take, hmin, List.getElem_take]
        have hP9 := u10_P9_prefix i (by omega)
        rw [Nat.zero_add] at hP9
        exact congrArg some (hP9.symm.trans ha_eq)
      rcases hocc with ⟨hl, _⟩ | ⟨hl, _⟩ | ⟨hr, hgl⟩ | ⟨a', b', hgl, hhd, hab'⟩
      · exact absurd hl hl_ne
      · exact absurd hl hl_ne
      · have hlen_r : ((P 9).drop (i + 1 + (P k).length)).length = 0 := by simp [hr]
        simp only [List.length_drop] at hlen_r
        have heq_end : i + 1 + (P k).length = (P 9).length := by omega
        have hb9 : b = 9 := by
          rw [← hb_eq, heq_end]; exact (u10_eq_nine_iff _).mpr ⟨0, by simp [prefixLen]⟩
        rw [ha_gl] at hgl; have hak : a = ⟨k, hk10⟩ := Option.some.inj hgl
        simp [B_P, hak, hb9, show k < 9 by omega]
      · rw [ha_gl] at hgl; have ha' : a' = a := (Option.some.inj hgl).symm; subst ha'
        have hr_ne : (P 9).drop (i + 1 + (P k).length) ≠ [] := by
          intro hn; rw [hn] at hhd; simp at hhd
        have hlt' : i + 1 + (P k).length < (P 9).length := by
          by_contra hge; apply hr_ne; exact List.drop_eq_nil_of_le (by omega)
        have hb_hd : ((P 9).drop (i + 1 + (P k).length)).head? = some b := by
          rw [List.head?_eq_some_head hr_ne, List.head_eq_getElem]
          simp only [List.getElem_drop, Nat.add_zero]
          have hP9 := u10_P9_prefix (i + 1 + (P k).length) hlt'
          rw [Nat.zero_add] at hP9
          exact congrArg some (hP9.symm.trans hb_eq)
        rw [hb_hd] at hhd; have hb' : b' = b := (Option.some.inj hhd).symm; subst hb'
        rcases hab' with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;>
          simp [B_P, Fin.ext_iff, h1, h2, show k < b'.val ∨ k < a'.val by omega]
    · let off := i + 1 - (P 9).length
      have hoff_eq : (P 9).length + off = i + 1 := by omega
      obtain ⟨q, hq1, hq2⟩ := isImage_find_block W_pos tWord off
      have hW_start : u10 ((P 9).length + prefixLen W tWord q) = 9 :=
        (u10_eq_nine_iff _).mpr ⟨q, rfl⟩
      have hW_next : u10 ((P 9).length + prefixLen W tWord (q + 1)) = 9 :=
        (u10_eq_nine_iff _).mpr ⟨q + 1, rfl⟩
      have hoff_gt : prefixLen W tWord q < off := by
        by_contra hle; push Not at hle
        have heq : off = prefixLen W tWord q := by omega
        exact hno9_mid 0 (List.length_pos_iff.mpr hPne)
          (by rw [Nat.add_zero, ← hoff_eq, heq]; exact hW_start)
      have hend_le : off + (P k).length ≤ prefixLen W tWord (q + 1) := by
        by_contra hgt; push Not at hgt
        exact hno9_mid (prefixLen W tWord (q + 1) - off) (by omega)
          (by rw [show i + 1 + (prefixLen W tWord (q + 1) - off) = (P 9).length + prefixLen W tWord (q + 1) by omega]
              exact hW_next)
      let m := (tWord q).val
      have hm9 : m ≤ 9 := by omega
      let rel := off - (prefixLen W tWord q + 1)
      have hWq_len : (W (tWord q)).length = (P m).length + 1 := by simp [W, m]
      have hrel_le : rel + (P k).length ≤ (P m).length := by
        have hstep : prefixLen W tWord (q + 1) = prefixLen W tWord q + (W (tWord q)).length := rfl
        omega
      have hP_get : ∀ t, (ht : t < (P m).length) →
          u10 ((P 9).length + prefixLen W tWord q + 1 + t) = (P m)[t]'ht := by
        intro t ht
        have := u10_W_tWord_isImage q (t + 1) (by rw [hWq_len]; omega)
        rw [W_getElem_succ (tWord q) t ht] at this
        have hidx : (P 9).length + (prefixLen W tWord q + (t + 1)) =
          (P 9).length + prefixLen W tWord q + 1 + t := by omega
        dsimp only at this
        rwa [hidx] at this
      have hkm : k ≤ m := by
        by_contra hlt; push Not at hlt
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hc_in : (⟨k', by omega⟩ : Fin 10) ∈ P (k' + 1) := by
          simp [P, show k' < 10 by omega]
        obtain ⟨t, ht, htk⟩ := List.mem_iff_getElem.mp hc_in
        have heq : (P (k' + 1))[t]'ht = (P m)[rel + t]'(by omega) :=
          (hsplit.2.1 t ht).symm.trans (by
            have hidx : i + 1 + t = (P 9).length + prefixLen W tWord q + 1 + (rel + t) := by omega
            rw [hidx]; exact hP_get (rel + t) (by omega))
        have hmem_m : (⟨k', by omega⟩ : Fin 10) ∈ P m := by
          rw [← htk, heq]; exact List.mem_iff_getElem.mpr ⟨rel + t, by omega, rfl⟩
        have := P_lt m (by omega) _ hmem_m; simp at this; omega
      have hl_eq : (P m).take rel ++ P k ++ (P m).drop (rel + (P k).length) = P m := by
        apply List.ext_getElem (by simp only [List.length_append, List.length_take, List.length_drop]; omega)
        intro t h1 h2
        by_cases h_1 : t < rel
        · rw [List.getElem_append_left (by simp only [List.length_append, List.length_take]; omega),
            List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]
        · by_cases h_2 : t < rel + (P k).length
          · rw [List.getElem_append_left (by simp only [List.length_append, List.length_take]; omega),
              List.getElem_append_right (by simp only [List.length_take]; omega)]
            have hmin : min rel (P m).length = rel := Nat.min_eq_left (by omega)
            have hPk := hsplit.2.1 (t - rel) (by omega)
            have hPm := hP_get t h2
            rw [show i + 1 + (t - rel) = (P 9).length + prefixLen W tWord q + 1 + t by omega] at hPk
            simpa only [List.length_take, hmin] using hPk.symm.trans hPm
          · rw [List.getElem_append_right (by simp only [List.length_append, List.length_take]; omega)]
            have hmin : min rel (P m).length = rel := Nat.min_eq_left (by omega)
            have hidx : rel + (P k).length + (t - (rel + (P k).length)) = t := by omega
            simp only [List.length_append, List.length_take, hmin, List.getElem_drop, hidx]
      have hocc := P_occ_in_P hk1 hkm hm9 ((P m).take rel) ((P m).drop (rel + (P k).length)) hl_eq.symm
      have ha_of_pos : 0 < rel → ((P m).take rel).getLast? = some a := by
        intro hpos
        have hl_ne : (P m).take rel ≠ [] := by intro hn; have := congrArg List.length hn; simp only [List.length_take, List.length_nil] at this; omega
        rw [List.getLast?_eq_some_getLast hl_ne, List.getLast_eq_getElem]
        have hmin : min rel (P m).length = rel := Nat.min_eq_left (by omega)
        simp only [List.length_take, hmin, List.getElem_take]
        have := hP_get (rel - 1) (by omega)
        rw [show (P 9).length + prefixLen W tWord q + 1 + (rel - 1) = i by omega] at this
        exact congrArg some (this.symm.trans ha_eq)
      have hb_of_lt : rel + (P k).length < (P m).length →
          ((P m).drop (rel + (P k).length)).head? = some b := by
        intro hlt'
        have hr_ne : (P m).drop (rel + (P k).length) ≠ [] := by
          intro hn; have := congrArg List.length hn; simp only [List.length_drop, List.length_nil] at this; omega
        rw [List.head?_eq_some_head hr_ne, List.head_eq_getElem]
        simp only [List.getElem_drop, Nat.add_zero]
        have := hP_get (rel + (P k).length) hlt'
        rw [show (P 9).length + prefixLen W tWord q + 1 + (rel + (P k).length) =
          i + 1 + (P k).length by omega] at this
        exact congrArg some (this.symm.trans hb_eq)
      have ha9_of_zero : rel = 0 → a = 9 := by
        intro h0; rw [← ha_eq, show i = (P 9).length + prefixLen W tWord q by omega]; exact hW_start
      have hb9_of_end : rel + (P k).length = (P m).length → b = 9 := by
        intro he
        have hlen_p : prefixLen W tWord (q + 1) = prefixLen W tWord q + (P m).length + 1 := by
          have : prefixLen W tWord (q + 1) = prefixLen W tWord q + (W (tWord q)).length := rfl
          omega
        rw [← hb_eq, show i + 1 + (P k).length = (P 9).length + prefixLen W tWord (q + 1) by omega]
        exact hW_next
      rcases hocc with ⟨hl, hr⟩ | ⟨hl, hhd⟩ | ⟨hr, hgl⟩ | ⟨a', b', hgl, hhd, hab'⟩
      · have hrel0 : rel = 0 := by
          have := congrArg List.length hl; simp only [List.length_take, List.length_nil] at this; omega
        have hrend : rel + (P k).length = (P m).length := by
          have := congrArg List.length hr; simp only [List.length_drop, List.length_nil] at this; omega
        simp [B_P, ha9_of_zero hrel0, hb9_of_end hrend]
      · have hrel0 : rel = 0 := by
          have := congrArg List.length hl; simp only [List.length_take, List.length_nil] at this; omega
        have hlt' : rel + (P k).length < (P m).length := by
          by_contra hge; rw [List.drop_eq_nil_of_le (by omega)] at hhd; simp at hhd
        rw [hb_of_lt hlt'] at hhd
        have hbk : b = ⟨k, hk10⟩ := Option.some.inj hhd
        simp [B_P, ha9_of_zero hrel0, hbk, show k < 9 by omega]
      · have hrend : rel + (P k).length = (P m).length := by have := congrArg List.length hr; simp at this; omega
        have hpos : 0 < rel := by
          by_contra h0; rw [show rel = 0 by omega] at hgl; simp at hgl
        rw [ha_of_pos hpos] at hgl
        have hak : a = ⟨k, hk10⟩ := Option.some.inj hgl
        simp [B_P, hak, hb9_of_end hrend, show k < 9 by omega]
      · have hpos : 0 < rel := by
          by_contra h0; rw [show rel = 0 by omega] at hgl; simp at hgl
        have hlt' : rel + (P k).length < (P m).length := by
          by_contra hge; rw [List.drop_eq_nil_of_le (by omega)] at hhd; simp at hhd
        rw [ha_of_pos hpos] at hgl; rw [hb_of_lt hlt'] at hhd
        have ha' : a' = a := (Option.some.inj hgl).symm; subst ha'
        have hb' : b' = b := (Option.some.inj hhd).symm; subst hb'
        rcases hab' with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · simp [B_P, Fin.ext_iff, h1, h2]
        · simp [B_P, Fin.ext_iff, h1, h2]
  · intro hB
    simp only [B_P, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hB
    rcases hB with (⟨rfl, hkb⟩ | ⟨rfl, hka⟩) | ⟨rfl, rfl⟩
    · -- `(k, b)` with `k < b ≤ 9`
      by_cases hb9 : b = 9
      · subst hb9
        obtain ⟨q, hq⟩ := tWord_all_letters ⟨k + 1, by omega⟩
        have hq' : tWord q = ⟨k + 1, by omega⟩ := blockEq_singleton.mp hq
        have hW : IsFactor u10 (W ⟨k + 1, by omega⟩ ++ [9]) := by
          refine ⟨(P 9).length + prefixLen W tWord q, ?_⟩
          have h1 := IsImage_blockEq_flatMap u10_W_tWord_isImage q [⟨k + 1, by omega⟩] hq
          have hnext9 : u10 ((P 9).length + prefixLen W tWord (q + 1)) = 9 :=
            (u10_eq_nine_iff _).mpr ⟨q + 1, rfl⟩
          have hlen_w : prefixLen W tWord (q + 1) = prefixLen W tWord q + (W ⟨k + 1, by omega⟩).length := by
            simp [prefixLen, hq']
          apply blockEq_append.mpr
          refine ⟨?_, ?_⟩
          · intro j hj; simpa [Nat.add_assoc] using h1 j (by simpa using hj)
          · apply blockEq_singleton.mpr
            rw [show (P 9).length + prefixLen W tWord q + (W ⟨k + 1, by omega⟩).length =
              (P 9).length + prefixLen W tWord (q + 1) by omega]
            exact hnext9
        have hinf : (⟨k, hk10⟩ : Fin 10) :: P k ++ [9] <:+: W ⟨k + 1, by omega⟩ ++ [9] := by
          refine ⟨9 :: P k, [], ?_⟩
          simp [W, P, hk10, List.append_assoc]
        exact IsFactor_of_infix hinf hW
      · have hb8 : b.val ≤ 8 := by omega
        have hW := u10_has_W ⟨b.val + 1, by omega⟩
        have hsuf : P (k + 1) <:+ P b.val := P_suffix_of_ge (by omega) (by omega)
        rcases hsuf with ⟨pre, hpre⟩
        have hinf : (⟨k, hk10⟩ : Fin 10) :: P k ++ [b] <:+: W ⟨b.val + 1, by omega⟩ := by
          refine ⟨9 :: (pre ++ P k), P b.val, ?_⟩
          have hPb : P (b.val + 1) = P b.val ++ [b] ++ P b.val := by
            simp [P, show b.val < 10 by omega, Fin.ext_iff]
          rw [W, hPb, ← hpre]
          simp [P, hk10, List.append_assoc]
        exact IsFactor_of_infix hinf hW
    · -- `(a, k)` with `k < a ≤ 9`
      by_cases ha9 : a = 9
      · subst ha9
        have hW := u10_has_W ⟨k + 1, by omega⟩
        have hinf : (9 : Fin 10) :: P k ++ [⟨k, hk10⟩] <:+: W ⟨k + 1, by omega⟩ := by
          refine ⟨[], P k, ?_⟩
          simp [W, P, hk10, List.append_assoc]
        exact IsFactor_of_infix hinf hW
      · have ha8 : a.val ≤ 8 := by omega
        have hW := u10_has_W ⟨a.val + 1, by omega⟩
        have hpre : P (k + 1) <+: P a.val := P_prefix_of_ge (by omega) (by omega)
        rcases hpre with ⟨suf, hsuf⟩
        have hinf : a :: P k ++ [⟨k, hk10⟩] <:+: W ⟨a.val + 1, by omega⟩ := by
          refine ⟨9 :: P a.val, P k ++ suf, ?_⟩
          have hPa : P (a.val + 1) = P a.val ++ [a] ++ P a.val := by
            simp [P, show a.val < 10 by omega, Fin.ext_iff]
          rw [W, hPa, ← hsuf]
          simp [P, hk10, List.append_assoc]
        exact IsFactor_of_infix hinf hW
    · -- `(9, 9)`
      obtain ⟨q, hq⟩ := tWord_all_letters ⟨k, hk10⟩
      have hq' : tWord q = ⟨k, hk10⟩ := blockEq_singleton.mp hq
      have hnext9 : u10 ((P 9).length + prefixLen W tWord (q + 1)) = 9 :=
        (u10_eq_nine_iff _).mpr ⟨q + 1, rfl⟩
      refine ⟨(P 9).length + prefixLen W tWord q, ?_⟩
      have h1 := IsImage_blockEq_flatMap u10_W_tWord_isImage q [⟨k, hk10⟩] hq
      have hlen_w : prefixLen W tWord (q + 1) = prefixLen W tWord q + (W ⟨k, hk10⟩).length := by
        simp [prefixLen, hq']
      apply blockEq_append.mpr
      refine ⟨?_, ?_⟩
      · intro j hj
        have h := h1 j (by simpa [W] using hj)
        simpa [W, Nat.add_assoc] using h
      · apply blockEq_singleton.mpr
        rw [show (P 9).length + prefixLen W tWord q + ((9 : Fin 10) :: P k).length =
          (P 9).length + prefixLen W tWord (q + 1) by simp [W] at hlen_w ⊢; omega]
        exact hnext9

/-! ### Return word classification in `tWord` (`tWord_ret_spec`) -/

def isRetT (m : ℕ) (w : List (Fin 10)) : Prop :=
  (∃ k : Fin 10, m ≤ k.val ∧ w = k :: P m) ∨
  (∃ j : ℕ, j < m ∧ w = 9 :: P j)

lemma phi_has_ge_iff {m : ℕ} (hm : m ≤ 8) (c : Fin 10) :
    (∃ x ∈ phi c, m + 1 ≤ x.val) ↔ m ≤ c.val := by
  fin_cases c <;> simp [phi] <;> omega

lemma tWord_ret_spec (m : ℕ) (hm : m ≤ 9) :
    ∀ i j : ℕ, i < j → m ≤ (tWord i).val → m ≤ (tWord j).val →
    (∀ t, i < t → t < j → (tWord t).val < m) →
    (∃ k : Fin 10, m ≤ k.val ∧ slice tWord i (j - i) = k :: P m) ∨
    (∃ s : ℕ, s < m ∧ slice tWord i (j - i) = 9 :: P s ∧ tWord j = 9) := by
  induction m with
  | zero =>
    intro i j hij _ _ hmid
    have hj : j = i + 1 := by
      by_contra hne
      have := hmid (i + 1) (by omega) (by omega)
      omega
    left
    refine ⟨tWord i, by omega, ?_⟩
    subst hj; simp [slice, P]
  | succ m ih =>
    intro i j hij hi hj hmid
    have hm8 : m ≤ 8 := by omega
    by_cases hi0 : i = 0
    · subst hi0
      have ht0 : tWord 0 = 9 := tWord_zero
      have ht2 : tWord 2 = 9 := by
        have := tWord_isImage_phi 0 1 (by simp [phi, ht0])
        simpa [prefixLen, ht0, phi] using this
      have hj_eq : j = 2 := by
        by_contra hne
        have hlt := hmid 2 (by omega) (by
          have h2 : j ≠ 1 := by
            intro hj1; subst hj1
            have ht1 : tWord 1 = 0 := by
              have := tWord_isImage_phi 0 0 (by simp [phi, ht0])
              simpa [prefixLen, ht0, phi] using this
            rw [ht1] at hj; simp at hj
          omega)
        rw [ht2] at hlt; simp at hlt; omega
      have hslice : slice tWord 0 2 = [9, 0] := by
        have ht1 : tWord 1 = 0 := by
          have := tWord_isImage_phi 0 0 (by simp [phi, ht0])
          simpa [prefixLen, ht0, phi] using this
        apply List.ext_getElem (by simp [slice])
        intro t h1 h2
        have ht_lt : t < 2 := by simp only [slice_length] at h1; omega
        simp only [slice, List.getElem_ofFn]
        interval_cases t <;> simp [ht0, ht1]
      subst hj_eq; rw [hslice]
      by_cases hm0 : m = 0
      · subst hm0; left; exact ⟨9, by decide, by decide⟩
      · right; exact ⟨1, by omega, by decide, ht2⟩
    · obtain ⟨a, ha1, ha2⟩ := isImage_find_block zeroDelim_phi.pos tWord (i - 1)
      obtain ⟨b, hb1, hb2⟩ := isImage_find_block zeroDelim_phi.pos tWord (j - 1)
      let ra := (i - 1) - prefixLen phi tWord a
      let rb := (j - 1) - prefixLen phi tWord b
      have hra_lt : ra < (phi (tWord a)).length := by
        have : prefixLen phi tWord (a + 1) = prefixLen phi tWord a + (phi (tWord a)).length := rfl; omega
      have hrb_lt : rb < (phi (tWord b)).length := by
        have : prefixLen phi tWord (b + 1) = prefixLen phi tWord b + (phi (tWord b)).length := rfl; omega
      have hta_val : tWord i = (phi (tWord a))[ra]'hra_lt := by
        have := tWord_isImage_phi a ra hra_lt
        have hidx : prefixLen phi tWord a + ra + 1 = i := by omega
        simpa only [hidx] using this
      have htb_val : tWord j = (phi (tWord b))[rb]'hrb_lt := by
        have := tWord_isImage_phi b rb hrb_lt
        have hidx : prefixLen phi tWord b + rb + 1 = j := by omega
        simpa only [hidx] using this
      have hra_pos : 1 ≤ ra := by
        by_contra h0
        have := zeroDelim_phi.getElem_zero (tWord a)
        have : tWord i = 0 := by
          rw [hta_val]; convert this using 2; omega
        rw [this] at hi; simp at hi
      have hrb_pos : 1 ≤ rb := by
        by_contra h0
        have := zeroDelim_phi.getElem_zero (tWord b)
        have : tWord j = 0 := by
          rw [htb_val]; convert this using 2; omega
        rw [this] at hj; simp at hj
      have hab : a ≤ b := by
        by_contra hgt; push Not at hgt
        have hstep_b : prefixLen phi tWord (b + 1) ≤ prefixLen phi tWord a := by
          by_cases he : b + 1 = a
          · rw [he]
          · exact le_of_lt (prefixLen_strictMono zeroDelim_phi.pos tWord (by omega))
        omega
      by_cases heq : a = b
      · subst heq
        have hlen3 : (phi (tWord a)).length = 3 := by
          have := phi_len_le_three (tWord a); omega
        have ht9 : tWord a = 9 := by
          rcases h : tWord a with ⟨v, hv⟩; interval_cases v <;> simp_all [phi]
        have hra1 : ra = 1 := by omega
        have hrb2 : rb = 2 := by omega
        have hj_eq : j = i + 1 := by omega
        have hti9 : tWord i = 9 := by rw [hta_val]; simp [ht9, phi, hra1]
        have htj9 : tWord j = 9 := by rw [htb_val]; simp [ht9, phi, hrb2]
        right; refine ⟨0, by omega, ?_, htj9⟩
        subst hj_eq; simp [slice, P, hti9]
      · have halt : a < b := by omega
        have hm_a : m ≤ (tWord a).val :=
          (phi_has_ge_iff hm8 (tWord a)).mp ⟨tWord i, by rw [hta_val]; exact List.mem_iff_getElem.mpr ⟨ra, hra_lt, rfl⟩, hi⟩
        have hm_b : m ≤ (tWord b).val :=
          (phi_has_ge_iff hm8 (tWord b)).mp ⟨tWord j, by rw [htb_val]; exact List.mem_iff_getElem.mpr ⟨rb, hrb_lt, rfl⟩, hj⟩
        have hmid_ab : ∀ c, a < c → c < b → (tWord c).val < m := by
          intro c hc1 hc2
          by_contra hge; push Not at hge
          obtain ⟨x, hx, hxm⟩ := (phi_has_ge_iff hm8 (tWord c)).mpr hge
          obtain ⟨r, hr, hrx⟩ := List.mem_iff_getElem.mp hx
          have htr := tWord_isImage_phi c r hr
          have h1 : prefixLen phi tWord (a + 1) ≤ prefixLen phi tWord c := by
            by_cases h' : a + 1 = c
            · rw [h']
            · exact le_of_lt (prefixLen_strictMono zeroDelim_phi.pos tWord (show a + 1 < c by omega))
          have h2 : prefixLen phi tWord (c + 1) ≤ prefixLen phi tWord b := by
            by_cases h' : c + 1 = b
            · rw [h']
            · exact le_of_lt (prefixLen_strictMono zeroDelim_phi.pos tWord (show c + 1 < b by omega))
          have hstep_c : prefixLen phi tWord (c + 1) = prefixLen phi tWord c + (phi (tWord c)).length := rfl
          have hlo : i < prefixLen phi tWord c + r + 1 := by
            have : r ≥ 1 := by
              by_contra h0; have : r = 0 := by omega
              subst this; rw [zeroDelim_phi.getElem_zero] at hrx; rw [← hrx] at hxm; simp at hxm
            omega
          have hhi : prefixLen phi tWord c + r + 1 < j := by omega
          have := hmid (prefixLen phi tWord c + r + 1) hlo hhi
          dsimp only at htr
          rw [htr, hrx] at this; omega
        have hra_last : ra + 1 = (phi (tWord a)).length := by
          by_contra hne
          have hlen3 : (phi (tWord a)).length = 3 := by
            have := phi_len_le_three (tWord a); omega
          have ht9 : tWord a = 9 := by
            rcases h : tWord a with ⟨v, hv⟩; interval_cases v <;> simp_all [phi]
          have hra1 : ra = 1 := by omega
          have hi1 : tWord (i + 1) = 9 := by
            have := tWord_isImage_phi a 2 (by rw [ht9]; decide)
            have hidx : prefixLen phi tWord a + 2 + 1 = i + 1 := by omega
            dsimp only at this; rw [hidx] at this
            simpa [ht9, phi] using this
          have h1 : prefixLen phi tWord (a + 1) ≤ prefixLen phi tWord b := by
            by_cases h' : a + 1 = b
            · rw [h']
            · exact le_of_lt (prefixLen_strictMono zeroDelim_phi.pos tWord (show a + 1 < b by omega))
          have hstep_a : prefixLen phi tWord (a + 1) = prefixLen phi tWord a + (phi (tWord a)).length := rfl
          have hlt_j : i + 1 < j := by omega
          have := hmid (i + 1) (by omega) hlt_j
          rw [hi1] at this; simp at this; omega
        have hrb_one : rb = 1 := by
          by_contra hne
          have hlen3 : (phi (tWord b)).length = 3 := by
            have := phi_len_le_three (tWord b); omega
          have ht9 : tWord b = 9 := by
            rcases h : tWord b with ⟨v, hv⟩; interval_cases v <;> simp_all [phi]
          have hrb2 : rb = 2 := by omega
          have hj1 : tWord (j - 1) = 9 := by
            have := tWord_isImage_phi b 1 (by rw [ht9]; decide)
            have hidx : prefixLen phi tWord b + 1 + 1 = j - 1 := by omega
            dsimp only at this; rw [hidx] at this
            simpa [ht9, phi] using this
          have h1 : prefixLen phi tWord (a + 1) ≤ prefixLen phi tWord b := by
            by_cases h' : a + 1 = b
            · rw [h']
            · exact le_of_lt (prefixLen_strictMono zeroDelim_phi.pos tWord (show a + 1 < b by omega))
          have hgt_i : i < j - 1 := by omega
          have := hmid (j - 1) hgt_i (by omega)
          rw [hj1] at this; simp at this; omega
        have hslice_eq : slice tWord i (j - i) =
            tWord i :: (applyPhi (slice tWord (a + 1) (b - a - 1)) ++ [0]) := by
          have hstep_a : prefixLen phi tWord (a + 1) = prefixLen phi tWord a + (phi (tWord a)).length := rfl
          have hi1_eq : i + 1 = prefixLen phi tWord (a + 1) + 1 := by omega
          have hj1_eq : j - 1 = prefixLen phi tWord b + 1 := by omega
          have hlen_app : (applyPhi (slice tWord (a + 1) (b - a - 1))).length =
              prefixLen phi tWord b - prefixLen phi tWord (a + 1) := by
            have hlen_f : ∀ n : ℕ, ((slice tWord (a + 1) n).flatMap phi).length =
                prefixLen phi tWord (a + 1 + n) - prefixLen phi tWord (a + 1) := by
              intro n; induction n with
              | zero => simp [slice, prefixLen]
              | succ n ihn =>
                have hs := slice_add tWord (a + 1) n 1
                rw [hs, List.flatMap_append, List.length_append, ihn]
                have h1 : slice tWord (a + 1 + n) 1 = [tWord (a + 1 + n)] := by simp [slice]
                rw [h1, List.flatMap_singleton]
                have hm' : prefixLen phi tWord (a + 1) ≤ prefixLen phi tWord (a + 1 + n) := by
                  clear ihn h1 hs
                  induction n with
                  | zero => simp
                  | succ n ih' =>
                    have hstep_n : prefixLen phi tWord (a + 1 + (n + 1)) =
                        prefixLen phi tWord (a + 1 + n) + (phi (tWord (a + 1 + n))).length := rfl
                    omega
                have hstep_n : prefixLen phi tWord (a + 1 + (n + 1)) =
                    prefixLen phi tWord (a + 1 + n) + (phi (tWord (a + 1 + n))).length := rfl
                omega
            simpa [applyPhi, show a + 1 + (b - a - 1) = b by omega] using hlen_f (b - a - 1)
          have hblk_mid : blockEq (fun t => tWord (t + 1)) (prefixLen phi tWord (a + 1))
              (applyPhi (slice tWord (a + 1) (b - a - 1))) :=
            IsImage_blockEq_flatMap tWord_isImage_phi (a + 1)
              (slice tWord (a + 1) (b - a - 1)) (blockEq_slice tWord (a + 1) (b - a - 1))
          have hzero_end : tWord (j - 1) = 0 := by
            have := tWord_isImage_phi b 0 (zeroDelim_phi.pos _)
            dsimp only at this
            rw [Nat.add_zero] at this
            rw [zeroDelim_phi.getElem_zero] at this
            rwa [← hj1_eq] at this
          have h1_ab : prefixLen phi tWord (a + 1) ≤ prefixLen phi tWord b := by
            by_cases h' : a + 1 = b
            · rw [h']
            · exact le_of_lt (prefixLen_strictMono zeroDelim_phi.pos tWord (show a + 1 < b by omega))
          have hlen_rhs : (tWord i :: (applyPhi (slice tWord (a + 1) (b - a - 1)) ++ [0])).length = j - i := by
            rw [List.length_cons, List.length_append, List.length_singleton, hlen_app]; omega
          apply List.ext_getElem ((slice_length _ _ _).trans hlen_rhs.symm)
          intro t h1 h2
          cases t with
          | zero => simp [slice]
          | succ t' =>
            simp only [List.getElem_cons_succ]
            by_cases htm : t' < (applyPhi (slice tWord (a + 1) (b - a - 1))).length
            · rw [List.getElem_append_left htm]
              have := hblk_mid t' htm
              dsimp only at this
              have hidx : prefixLen phi tWord (a + 1) + t' + 1 = i + (t' + 1) := by omega
              rw [hidx] at this
              exact (slice_getElem tWord i (j - i) (t' + 1) (by rw [slice_length] at h1; exact h1)).trans this
            · have hteq : t' = (applyPhi (slice tWord (a + 1) (b - a - 1))).length := by
                rw [hlen_rhs] at h2; rw [slice_length] at h1; omega
              subst hteq
              rw [List.getElem_append_right le_rfl]; simp only [Nat.sub_self, List.getElem_singleton]
              have hidx : i + ((applyPhi (slice tWord (a + 1) (b - a - 1))).length + 1) = j - 1 := by omega
              exact (slice_getElem tWord i (j - i) _ (by rw [slice_length] at h1; exact h1)).trans (by rw [hidx]; exact hzero_end)
        have hih := ih (by omega) a b halt hm_a hm_b hmid_ab
        have hdrop : slice tWord (a + 1) (b - a - 1) = (slice tWord a (b - a)).tail := by
          apply List.ext_getElem (by simp [slice])
          intro t h1 h2; simp only [slice, List.getElem_ofFn, List.getElem_tail]
          congr 1; omega
        rw [hslice_eq, hdrop]
        rcases hih with ⟨c, hcm, hceq⟩ | ⟨s, hsm, hseq, htb9⟩
        · rw [hceq, List.tail_cons, applyPhi_P_succ m (by omega)]
          left; exact ⟨tWord i, hi, rfl⟩
        · rw [hseq, List.tail_cons, applyPhi_P_succ s (by omega)]
          have ht9 : tWord a = 9 := by
            have := congrArg (fun l => l[0]?) hseq
            rw [List.getElem?_eq_getElem (by simp [slice]; omega)] at this
            simpa [slice] using Option.some.inj this
          have hti9 : tWord i = 9 := by
            have hlen3 : (phi 9).length = 3 := rfl
            have hra2 : ra = 2 := by rw [ht9] at hra_last; omega
            rw [hta_val]; simp [ht9, phi, hra2]
          have htj9 : tWord j = 9 := by
            rw [htb_val]; simp [htb9, phi, hrb_one]
          right; exact ⟨s + 1, by omega, by rw [hti9], htj9⟩

/-!
### Part 3b Closure (`part3b_close.lean`)

Closes:
- `matchSuffix_phi_mem_cands`, `matchPrefix_phi_mem_cands`, `liftB_phi_iff`
- `u10_nonzero_bigram_eq`, `u10_bispecial_no_zero`
- `IsImage_zero_factor_decomp`, `IsImage_zero_occ_decode`
- `isRetWord`, `ret_le_of_phi_lift`, `ret_nine_mem`, `ret_nine_Pm_mem`, `ret_Pm_nine_mem`, `ret_P8_mem`
- `IsChainU10`, `u10_bispecial_classify`
- `checkBilatMask_sound`, `liftsP_sound`, `no0_sound`, `cornerB_bilat_sound`, `cornerB_rep_bound`
- `z_all_letters`, `z_bilat_eq`, `z_bispecial_rep_bound`

To be appended inside `namespace RichWordsFiveDisproof` after `part3b_lemmas.lean`.
-/

namespace Vec10

lemma add_comm (a b : Vec10) : add a b = add b a := by
  cases a; cases b; simp only [add]; congr 1 <;> omega

lemma hDot_sub_scale (r v : Vec10) :
    hDot (sub (scale 18 r) (scale 17 v)) = 18 * hDot r - 17 * hDot v := by
  cases r; cases v; simp only [hDot, sub, scale]; ring

lemma aChain_symm (i j n : ℕ) : aChain i j n = aChain j i n := by
  simp only [aChain]; omega

lemma bChain_symm (i j n : ℕ) : bChain i j n = bChain j i n := by
  simp only [bChain]; omega

lemma checkChain_symm (i j fuel : ℕ) :
    ∀ s v r, checkChain i j s v r fuel = checkChain j i s v r fuel := by
  induction fuel with
  | zero => intro s v r; rfl
  | succ fuel ih =>
    intro s v r
    simp only [checkChain, aChain_symm i j s, bChain_symm i j s]
    split_ifs <;> try rfl
    exact ih (s + 1) _ _

end Vec10

lemma matchSuffix_phi_mem_cands (sx : List (Fin 10)) (a1 a2 : Fin 10) (la1 la2 : Fin 10)
    (h1 : matchSuffixGen sx (phi a1) = some la1)
    (h2 : matchSuffixGen sx (phi a2) = some la2)
    (hne : la1 ≠ la2) : sx ∈ phiExtCands := by
  obtain ⟨p1, hp1⟩ := (matchSuffixGen_eq_some_iff sx (phi a1) la1).mp h1
  obtain ⟨p2, hp2⟩ := (matchSuffixGen_eq_some_iff sx (phi a2) la2).mp h2
  have hne_a : a1 ≠ a2 := fun h => by rw [h, h2] at h1; exact hne (Option.some.inj h1).symm
  have hlen : sx.length ≤ 1 := by
    have hl1 := congrArg List.length hp1
    have hl2 := congrArg List.length hp2
    simp only [List.length_append, List.length_singleton] at hl1 hl2
    by_contra hgt; push Not at hgt
    have ha1 : a1 = 9 := by fin_cases a1 <;> simp [phi] at hl1 ⊢ <;> first | rfl | omega
    have ha2 : a2 = 9 := by fin_cases a2 <;> simp [phi] at hl2 ⊢ <;> first | rfl | omega
    exact hne_a (ha1.trans ha2.symm)
  cases sx with
  | nil => simp [phiExtCands]
  | cons c r =>
    cases r with
    | cons _ _ => simp at hlen
    | nil =>
      have hc_last : ∀ a : Fin 10, (∃ p la, phi a = p ++ [la] ++ [c]) →
          (c = 9 ∧ (a = 8 ∨ a = 9)) ∨ (c ≠ 9 ∧ a.val + 1 = c.val) := by
        intro a ⟨p, la, hp⟩
        have hlast := congrArg List.getLast? hp
        simp only [List.append_assoc, List.singleton_append,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_cons_cons, List.getLast?_singleton] at hlast
        fin_cases a <;> simp only [phi, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast <;>
          (try (subst hlast; decide)) <;> (rcases hlast.symm with rfl; decide)
      rcases hc_last a1 ⟨p1, la1, hp1⟩ with ⟨rfl, _⟩ | ⟨hc9, ha1⟩
      · simp [phiExtCands]
      · rcases hc_last a2 ⟨p2, la2, hp2⟩ with ⟨rfl, _⟩ | ⟨_, ha2⟩
        · exact absurd rfl hc9
        · exact absurd (Fin.ext (by omega)) hne_a

lemma matchPrefix_phi_mem_cands (py : List (Fin 10)) (b1 b2 : Fin 10) (rb1 rb2 : Fin 10)
    (h1 : matchPrefixGen py ((phi b1).tail ++ [0]) = some rb1)
    (h2 : matchPrefixGen py ((phi b2).tail ++ [0]) = some rb2)
    (hne : rb1 ≠ rb2) : py ∈ phiExtCands := by
  obtain ⟨q1, hq1⟩ := (matchPrefixGen_eq_some_iff py ((phi b1).tail ++ [0]) rb1).mp h1
  obtain ⟨q2, hq2⟩ := (matchPrefixGen_eq_some_iff py ((phi b2).tail ++ [0]) rb2).mp h2
  have hne_b : b1 ≠ b2 := fun h => by rw [h, h2] at h1; exact hne (Option.some.inj h1).symm
  have hlen : py.length ≤ 1 := by
    have hl1 := congrArg List.length hq1
    have hl2 := congrArg List.length hq2
    simp only [List.length_append, List.length_singleton] at hl1 hl2
    by_contra hgt; push Not at hgt
    have hb1 : b1 = 9 := by fin_cases b1 <;> simp [phi] at hl1 ⊢ <;> first | rfl | omega
    have hb2 : b2 = 9 := by fin_cases b2 <;> simp [phi] at hl2 ⊢ <;> first | rfl | omega
    exact hne_b (hb1.trans hb2.symm)
  cases py with
  | nil => simp [phiExtCands]
  | cons c r =>
    cases r with
    | cons _ _ => simp at hlen
    | nil =>
      have hc_head : ∀ b : Fin 10, (∃ q rb, (phi b).tail ++ [0] = [c] ++ [rb] ++ q) →
          (c = 9 ∧ (b = 8 ∨ b = 9)) ∨ (c ≠ 9 ∧ b.val + 1 = c.val) := by
        intro b ⟨q, rb, hq⟩
        have hhead := congrArg List.head? hq
        simp only [List.append_assoc, List.singleton_append, List.head?_cons] at hhead
        fin_cases b <;> simp only [phi, List.tail_cons, List.cons_append, List.nil_append,
          List.head?_cons, Option.some.injEq] at hhead <;> (try (subst hhead; decide)) <;> (rcases hhead.symm with rfl; decide)
      rcases hc_head b1 ⟨q1, rb1, hq1⟩ with ⟨rfl, _⟩ | ⟨hc9, hb1⟩
      · simp [phiExtCands]
      · rcases hc_head b2 ⟨q2, rb2, hq2⟩ with ⟨rfl, _⟩ | ⟨_, hb2⟩
        · exact absurd rfl hc9
        · exact absurd (Fin.ext (by omega)) hne_b

/-! ### Helper: `liftB_phi` matches `IsFactor u10` extensions -/

lemma liftB_phi_iff (u : List (Fin 10)) (B : Fin 10 → Fin 10 → Bool)
    (hB : ∀ a b, IsFactor u10 (a :: u ++ [b]) ↔ B a b = true)
    (sx py : List (Fin 10)) (hnsx : (0 : Fin 10) ∉ sx) (hnpy : (0 : Fin 10) ∉ py)
    (la rb : Fin 10) :
    IsFactor u10 (la :: (sx ++ applyPhi u ++ [0] ++ py) ++ [rb]) ↔
    liftB_phi B sx py la rb = true := by
  rw [show la :: (sx ++ applyPhi u ++ [0] ++ py) ++ [rb] =
    la :: (sx ++ u.flatMap phi ++ [0] ++ py ++ [rb]) by simp [applyPhi, List.append_assoc]]
  rw [IsImage_bilat_iff zeroDelim_phi u10_isImage_phi u sx py hnsx hnpy la rb]
  unfold liftB_phi
  simp only [List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a, b, hfac, hs, hp⟩
    refine ⟨a, ?_⟩
    rw [hs]
    simp only [beq_self_eq_true, Bool.true_and, List.any_eq_true, List.mem_finRange, true_and]
    exact ⟨b, by rw [(hB a b).mp (by simpa [List.append_assoc] using hfac), hp]; simp⟩
  · rintro ⟨a, h⟩
    cases hs : matchSuffixGen sx (phi a) with
    | none => rw [hs] at h; simp at h
    | some la' =>
      rw [hs] at h
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_finRange, true_and] at h
      obtain ⟨hla, b, hbab, hbp⟩ := h
      cases hp : matchPrefixGen py ((phi b).tail ++ [0]) with
      | none => rw [hp] at hbp; simp at hbp
      | some rb' =>
        rw [hp] at hbp
        simp only [beq_iff_eq] at hbp
        exact ⟨a, b, by simpa [List.append_assoc] using (hB a b).mpr hbab,
          hla ▸ hs, hbp ▸ hp⟩

/-! ### Generic `0`-delimited factor decomposition and occurrence decoding -/

lemma IsImage_flatMap_len {α : Type*} {θ : Fin 10 → List α} {x : ℕ → Fin 10}
    (q m : ℕ) :
    ((slice x q m).flatMap θ).length = prefixLen θ x (q + m) - prefixLen θ x q := by
  induction m with
  | zero => simp [slice, prefixLen]
  | succ m ihm =>
    rw [slice_add x q m 1, List.flatMap_append, List.length_append, ihm]
    have hs1 : slice x (q + m) 1 = [x (q + m)] := by simp [slice]
    rw [hs1, List.flatMap_singleton]
    have hle : prefixLen θ x q ≤ prefixLen θ x (q + m) := by
      clear ihm hs1; induction m with
      | zero => simp
      | succ m ih' => rw [show q + (m + 1) = (q + m) + 1 by omega, prefixLen]; omega
    rw [show q + (m + 1) = (q + m) + 1 by omega, prefixLen]; omega

lemma IsImage_slice_flatMap {α : Type*} {θ : Fin 10 → List α} {x : ℕ → Fin 10} {y : ℕ → α}
    (hy : IsImage θ x y) (q m : ℕ) :
    slice y (prefixLen θ x q) (prefixLen θ x (q + m) - prefixLen θ x q) =
      (slice x q m).flatMap θ := by
  have hblk := IsImage_blockEq_flatMap hy q (slice x q m) (blockEq_slice x q m)
  rw [← IsImage_flatMap_len (θ := θ) (x := x) q m]
  exact slice_eq_of_blockEq hblk

lemma IsImage_zero_occ_decode {α : Type*} {θ : Fin 10 → List α} {z0 : α}
    (hd : ZeroDelim θ z0) {x : ℕ → Fin 10} {y : ℕ → α} (hy : IsImage θ x y)
    (v : List (Fin 10)) (sx py : List α) (pos : ℕ)
    (hpos : blockEq y pos (sx ++ v.flatMap θ ++ [z0] ++ py)) :
    ∃ q : ℕ, pos + sx.length = prefixLen θ x q ∧ blockEq x q v := by
  have h1 := blockEq_append.mp (show blockEq y pos (sx ++ (v.flatMap θ ++ [z0]) ++ py) by
    simpa [List.append_assoc] using hpos)
  have h2 := blockEq_append.mp h1.1
  have hz0 : y (pos + sx.length) = z0 := by
    cases v with
    | nil => simpa using h2.2 0 (by simp)
    | cons c t =>
      have hpos_c := hd.pos c
      have hlen_ct : 0 < ((c :: t).flatMap θ ++ [z0]).length := by
        simp only [List.flatMap_cons, List.length_append, List.length_singleton]; omega
      have hv := h2.2 0 hlen_ct
      rw [Nat.add_zero] at hv
      have hg : ((c :: t).flatMap θ ++ [z0])[0]'hlen_ct = z0 := by
        rw [List.getElem_append_left (by simp only [List.flatMap_cons, List.length_append]; omega)]
        have hfl : ((c :: t).flatMap θ)[0]'(by simp only [List.flatMap_cons, List.length_append]; omega) =
            (θ c ++ t.flatMap θ)[0]'(by simp only [List.length_append]; omega) := rfl
        rw [hfl, List.getElem_append_left (by omega)]
        exact hd.getElem_zero c
      exact hv.trans hg
  obtain ⟨q, hq⟩ := (IsImage_eq_zero_iff hd hy _).mp hz0
  exact ⟨q, hq, IsImage_decode_exact hd hy q v (hq ▸ h2.2)⟩

lemma IsImage_zero_factor_decomp {α : Type*} [DecidableEq α] {θ : Fin 10 → List α} {z0 : α}
    (hd : ZeroDelim θ z0) {x : ℕ → Fin 10} {y : ℕ → α} (hy : IsImage θ x y)
    {w : List α} (hw : IsFactor y w) (h0 : z0 ∈ w) :
    ∃ (v : List (Fin 10)) (sx py : List α),
      z0 ∉ sx ∧ z0 ∉ py ∧ w = sx ++ v.flatMap θ ++ [z0] ++ py ∧ IsFactor x v := by
  obtain ⟨pos, hpos⟩ := hw
  let S : Finset ℕ := (Finset.range w.length).filter fun k => w[k]? = some z0
  have hSne : S.Nonempty := by
    obtain ⟨k, hk, hkw⟩ := List.mem_iff_getElem.mp h0
    exact ⟨k, by simp [S, hk, List.getElem?_eq_getElem hk, hkw]⟩
  let k1 := S.min' hSne
  let k2 := S.max' hSne
  have hk1_mem := Finset.min'_mem S hSne
  have hk2_mem := Finset.max'_mem S hSne
  simp only [S, Finset.mem_filter, Finset.mem_range] at hk1_mem hk2_mem
  have hk1_lt : k1 < w.length := hk1_mem.1
  have hk2_lt : k2 < w.length := hk2_mem.1
  have hk1_le_k2 : k1 ≤ k2 := Finset.min'_le S k2 (Finset.max'_mem S hSne)
  have hzk1 : y (pos + k1) = z0 := by
    have := hpos k1 hk1_mem.1
    rw [List.getElem?_eq_getElem hk1_mem.1] at hk1_mem
    exact this.trans (Option.some.inj hk1_mem.2)
  have hzk2 : y (pos + k2) = z0 := by
    have := hpos k2 hk2_mem.1
    rw [List.getElem?_eq_getElem hk2_mem.1] at hk2_mem
    exact this.trans (Option.some.inj hk2_mem.2)
  obtain ⟨q1, hq1⟩ := (IsImage_eq_zero_iff hd hy _).mp hzk1
  obtain ⟨q2, hq2⟩ := (IsImage_eq_zero_iff hd hy _).mp hzk2
  have hq1_le_q2 : q1 ≤ q2 := by
    by_contra hgt; push Not at hgt
    have := prefixLen_strictMono hd.pos x hgt
    omega
  refine ⟨slice x q1 (q2 - q1), w.take k1, w.drop (k2 + 1), ?_, ?_, ?_, ⟨q1, blockEq_slice x q1 (q2 - q1)⟩⟩
  · intro hm
    obtain ⟨t, ht, htz⟩ := List.mem_iff_getElem.mp hm
    have ht1 : t < k1 := by simp only [List.length_take] at ht; omega
    have htw : w[t]? = some z0 := by
      rw [List.getElem?_eq_getElem (by omega)]
      simpa [List.getElem_take] using congrArg some htz
    have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htw⟩
    have := Finset.min'_le S t htS
    omega
  · intro hm
    obtain ⟨t, ht, htz⟩ := List.mem_iff_getElem.mp hm
    simp only [List.length_drop] at ht
    have htw : w[k2 + 1 + t]? = some z0 := by
      rw [List.getElem?_eq_getElem (by omega)]
      simpa [List.getElem_drop] using congrArg some htz
    have htS : k2 + 1 + t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htw⟩
    have := Finset.le_max' S (k2 + 1 + t) htS
    omega
  · have hdiff : k2 - k1 = prefixLen θ x (q1 + (q2 - q1)) - prefixLen θ x q1 := by
      rw [show q1 + (q2 - q1) = q2 by omega]; omega
    have hflat : (slice x q1 (q2 - q1)).flatMap θ = slice y (pos + k1) (k2 - k1) := by
      rw [hdiff, ← IsImage_slice_flatMap hy q1 (q2 - q1), ← hq1]
    rw [hflat]
    have hmid_len : (slice y (pos + k1) (k2 - k1)).length = k2 - k1 := slice_length _ _ _
    have htake_len : (w.take k1).length = k1 := List.length_take_of_le (le_of_lt hk1_mem.1)
    have hlen_rhs : (w.take k1 ++ slice y (pos + k1) (k2 - k1) ++ [z0] ++ w.drop (k2 + 1)).length = w.length := by
      simp only [List.length_append, htake_len, hmid_len, List.length_singleton, List.length_drop]
      omega
    apply List.ext_getElem hlen_rhs.symm
    intro t h1 h2
    by_cases ht3 : t < k2 + 1
    · rw [List.getElem_append_left (by simp only [List.length_append, htake_len, hmid_len, List.length_singleton]; omega)]
      by_cases ht2 : t < k2
      · rw [List.getElem_append_left (by simp only [List.length_append, htake_len, hmid_len]; omega)]
        by_cases ht1 : t < k1
        · rw [List.getElem_append_left (by rw [htake_len]; exact ht1), List.getElem_take]
        · rw [List.getElem_append_right (by rw [htake_len]; omega)]
          simp only [htake_len]
          rw [slice_getElem y (pos + k1) (k2 - k1) (t - k1) (by omega),
            show pos + k1 + (t - k1) = pos + t by omega]
          exact (hpos t h1).symm
      · have hte : t = k2 := by omega
        subst hte
        rw [List.getElem_append_right (by simp only [List.length_append, htake_len, hmid_len]; omega)]
        simp only [List.length_append, htake_len, hmid_len, show k1 + (k2 - k1) = k2 by omega,
          Nat.sub_self, List.getElem_singleton]
        exact (hpos k2 h1).symm.trans hzk2
    · rw [List.getElem_append_right (by simp only [List.length_append, htake_len, hmid_len, List.length_singleton]; omega)]
      simp only [List.length_append, htake_len, hmid_len, List.length_singleton, List.getElem_drop]
      congr 1; omega

/-! ### Only `[9]` is bispecial in `u10` without `0` -/

lemma u10_nonzero_bigram_eq (a b : Fin 10) (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : IsFactor u10 [a, b]) : a = 9 ∧ b = 9 := by
  have h := (isFactor_two_u10_iff a b).mp hf
  fin_cases a <;> fin_cases b <;> simp_all [inS]

lemma u10_bispecial_no_zero (w : List (Fin 10)) (hw : IsFactor u10 w) (hne_w : w ≠ []) (h0 : (0 : Fin 10) ∉ w)
    (hL : ∃ a1 a2 : Fin 10, a1 ≠ a2 ∧ IsFactor u10 (a1 :: w) ∧ IsFactor u10 (a2 :: w))
    (hR : ∃ b1 b2 : Fin 10, b1 ≠ b2 ∧ IsFactor u10 (w ++ [b1]) ∧ IsFactor u10 (w ++ [b2])) :
    w = [9] := by
  cases w with
  | nil => exact absurd rfl hne_w
  | cons a t =>
    have ha0 : a ≠ 0 := fun h => h0 (by simp [h])
    cases t with
    | nil =>
      by_contra hne
      have ha9 : a ≠ 9 := fun h => hne (by simp [h])
      obtain ⟨a1, a2, h12, hf1, hf2⟩ := hL
      have h1 := (isFactor_two_u10_iff a1 a).mp hf1
      have h2 := (isFactor_two_u10_iff a2 a).mp hf2
      have hzero : ∀ c : Fin 10, inS c a = true → c = 0 := by
        intro c hc
        fin_cases a <;> fin_cases c <;> simp_all [inS]
      exact h12 ((hzero a1 h1).trans (hzero a2 h2).symm)
    | cons b r =>
      have hb0 : b ≠ 0 := fun h => h0 (by simp [h])
      have h99 : a = 9 ∧ b = 9 :=
        u10_nonzero_bigram_eq a b ha0 hb0
          (IsFactor_of_infix ⟨[], r, by simp⟩ hw)
      rcases h99 with ⟨rfl, rfl⟩
      cases r with
      | nil =>
        exfalso
        obtain ⟨a1, a2, h12, hf1, hf2⟩ := hL
        have hzero : ∀ c : Fin 10, IsFactor u10 [c, 9, 9] → c = 0 := by
          intro c hc
          rcases (isFactor_nine_bilat_iff c 9).mp hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
          · exact h
          · exact h
          · exact absurd h (by decide)
        exact h12 ((hzero a1 hf1).trans (hzero a2 hf2).symm)
      | cons c s =>
        exfalso
        have hc0 : c ≠ 0 := fun h => h0 (by simp [h])
        have h99' : (9 : Fin 10) = 9 ∧ c = 9 :=
          u10_nonzero_bigram_eq 9 c (by decide) hc0
            (IsFactor_of_infix ⟨[9], s, by simp⟩ hw)
        have hc9 : c = 9 := h99'.2
        subst hc9
        have h999 : IsFactor u10 [9, 9, 9] :=
          IsFactor_of_infix ⟨[], s, by simp⟩ hw
        rcases (isFactor_nine_bilat_iff 9 9).mp h999 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;>
          exact absurd h (by decide)

/-! ### Return words and `u10` base return vector lemmas -/

def isRetWord {α : Type*} (x : ℕ → α) (u r : List α) : Prop :=
  ∃ i j : ℕ, i < j ∧ blockEq x i u ∧ blockEq x j u ∧
    (∀ t, i < t → t < j → ¬ blockEq x t u) ∧ r = slice x i (j - i)

lemma countVec_cyclic_shift {x : ℕ → Fin 10} (i j m : ℕ) (hij : i < j)
    (heq : slice x i m = slice x j m) :
    Vec10.countVec (slice x i (j - i)) = Vec10.countVec (slice x (i + m) (j - i)) := by
  have hcat : slice x i m ++ slice x (i + m) (j - i) =
      slice x i (j - i) ++ slice x (i + (j - i)) m := by
    have h_a : m + (j - i) = (j - i) + m := by omega
    rw [← slice_add, ← slice_add, h_a]
  rw [show i + (j - i) = j by omega, heq] at hcat
  have hc := congrArg Vec10.countVec hcat
  simp only [Vec10.countVec_append] at hc
  cases h1' : Vec10.countVec (slice x j m)
  cases h2' : Vec10.countVec (slice x (i + m) (j - i))
  cases h3' : Vec10.countVec (slice x i (j - i))
  simp only [h1', h2', h3', Vec10.add] at hc
  simp only [Vec10.mk.injEq] at hc
  congr 1 <;> omega

lemma ret_le_of_phi_lift (u sx py r' : List (Fin 10))
    (hr' : isRetWord u10 (sx ++ applyPhi u ++ [0] ++ py) r') :
    ∃ r : List (Fin 10), isRetWord u10 u r ∧ Vec10.leV (Vec10.matMul (Vec10.countVec r)) (Vec10.countVec r') := by
  classical
  obtain ⟨i', j', hij', hi', hj', _, rfl⟩ := hr'
  obtain ⟨q1, hq1, hu1⟩ := IsImage_zero_occ_decode zeroDelim_phi u10_isImage_phi u sx py i' hi'
  obtain ⟨q2, hq2, hu2⟩ := IsImage_zero_occ_decode zeroDelim_phi u10_isImage_phi u sx py j' hj'
  have hq12 : q1 < q2 := by
    by_contra hge; push Not at hge
    have hle : prefixLen phi u10 q2 ≤ prefixLen phi u10 q1 := by
      by_cases he : q1 = q2
      · subst he; exact le_rfl
      · exact le_of_lt (prefixLen_strictMono zeroDelim_phi.pos u10 (by omega))
    omega
  have hex : ∃ d : ℕ, 1 ≤ d ∧ q1 + d ≤ q2 ∧ blockEq u10 (q1 + d) u :=
    ⟨q2 - q1, by omega, by omega, by rwa [show q1 + (q2 - q1) = q2 by omega]⟩
  let d := Nat.find hex
  have hd_spec := Nat.find_spec hex
  have hd1 : 1 ≤ d := hd_spec.1
  have hd_le : q1 + d ≤ q2 := hd_spec.2.1
  have huq : blockEq u10 (q1 + d) u := hd_spec.2.2
  have hmid : ∀ t, q1 < t → t < q1 + d → ¬ blockEq u10 t u := by
    intro t ht1 ht2 hbt
    exact Nat.find_min hex (show t - q1 < d by omega) ⟨by omega, by omega, by rwa [show q1 + (t - q1) = t by omega]⟩
  refine ⟨slice u10 q1 d, ⟨q1, q1 + d, by omega, hu1, huq, hmid, by simp [Nat.add_sub_cancel_left]⟩, ?_⟩
  have hpref_eq : slice u10 i' sx.length = slice u10 j' sx.length := by
    have h1 := blockEq_append.mp (show blockEq u10 i' (sx ++ (applyPhi u ++ [0] ++ py)) by
      simpa [List.append_assoc] using hi')
    have h2 := blockEq_append.mp (show blockEq u10 j' (sx ++ (applyPhi u ++ [0] ++ py)) by
      simpa [List.append_assoc] using hj')
    rw [slice_eq_of_blockEq h1.1, slice_eq_of_blockEq h2.1]
  rw [countVec_cyclic_shift i' j' sx.length hij' hpref_eq, hq1,
    show j' - i' = prefixLen phi u10 (q1 + (q2 - q1)) - prefixLen phi u10 q1 by
      rw [show q1 + (q2 - q1) = q2 by omega]; omega,
    IsImage_slice_flatMap u10_isImage_phi q1 (q2 - q1)]
  rw [show q2 - q1 = d + (q2 - (q1 + d)) by omega, slice_add u10 q1 d (q2 - (q1 + d)),
    List.flatMap_append, Vec10.countVec_append,
    show (slice u10 q1 d).flatMap phi = applyPhi (slice u10 q1 d) from rfl,
    Vec10.countVec_applyPhi]
  exact Vec10.add_leV_right _ _ (Vec10.zero_leV_countVec _)

/-! ### Base return vector lemmas for `[9]`, `9 :: P m`, `P m ++ [9]`, `P 8` -/

lemma u10_slice_W_flatMap (q1 q2 : ℕ) (hq : q1 ≤ q2) :
    slice u10 ((P 9).length + prefixLen W tWord q1) (prefixLen W tWord q2 - prefixLen W tWord q1) =
      (slice tWord q1 (q2 - q1)).flatMap W := by
  have hlen : ((slice tWord q1 (q2 - q1)).flatMap W).length = prefixLen W tWord q2 - prefixLen W tWord q1 := by
    simpa [show q1 + (q2 - q1) = q2 by omega] using IsImage_flatMap_len (θ := W) (x := tWord) q1 (q2 - q1)
  rw [← hlen]
  have hblk := IsImage_blockEq_flatMap u10_W_tWord_isImage q1 (slice tWord q1 (q2 - q1)) (blockEq_slice tWord q1 (q2 - q1))
  exact slice_eq_of_blockEq (fun t ht => by
    have := hblk t ht; dsimp only at this
    rwa [show (P 9).length + prefixLen W tWord q1 + t = (P 9).length + (prefixLen W tWord q1 + t) by omega])

lemma ret_nine_mem (r : List (Fin 10)) (hr : isRetWord u10 [9] r) :
    Vec10.countVec r ∈ Vec10.rvecsNine := by
  obtain ⟨i, j, hij, hi, hj, hmid, rfl⟩ := hr
  obtain ⟨q1, hq1⟩ := (u10_eq_nine_iff i).mp (blockEq_singleton.mp hi)
  obtain ⟨q2, hq2⟩ := (u10_eq_nine_iff j).mp (blockEq_singleton.mp hj)
  have hq1_lt : q1 < q2 := by
    by_contra hge; push Not at hge
    have : prefixLen W tWord q2 ≤ prefixLen W tWord q1 := by
      by_cases he : q1 = q2
      · subst he; exact le_rfl
      · exact le_of_lt (prefixLen_strictMono W_pos tWord (by omega))
    omega
  have hq2_eq : q2 = q1 + 1 := by
    by_contra hne
    have h1 := prefixLen_strictMono W_pos tWord (show q1 < q1 + 1 by omega)
    have h2 := prefixLen_strictMono W_pos tWord (show q1 + 1 < q2 by omega)
    have h9 : u10 ((P 9).length + prefixLen W tWord (q1 + 1)) = 9 :=
      (u10_eq_nine_iff _).mpr ⟨q1 + 1, rfl⟩
    exact hmid ((P 9).length + prefixLen W tWord (q1 + 1)) (by omega) (by omega) (blockEq_singleton.mpr h9)
  subst hq2_eq
  have hsl : slice u10 i (j - i) = W (tWord q1) := by
    have hlen : j - i = (W (tWord q1)).length := by simp [hq1, hq2, prefixLen]; omega
    rw [hlen]
    exact slice_eq_of_blockEq (fun t ht => by
      have := u10_W_tWord_isImage q1 t ht
      rwa [show i + t = (P 9).length + (prefixLen W tWord q1 + t) by omega])
  rw [hsl, Vec10.countVec_W]
  simp [Vec10.rvecsNine]

lemma ret_nine_Pm_mem {m : ℕ} (hm1 : 1 ≤ m) (hm8 : m ≤ 8) (r : List (Fin 10))
    (hr : isRetWord u10 (9 :: P m) r) :
    Vec10.countVec r ∈ Vec10.rvecsMid ⟨m, by omega⟩ := by
  obtain ⟨i, j, hij, hi, hj, hmid, rfl⟩ := hr
  have hocc : ∀ pos, blockEq u10 pos (9 :: P m) →
      ∃ q : ℕ, pos = (P 9).length + prefixLen W tWord q ∧ m ≤ (tWord q).val := by
    intro pos hpos
    rw [blockEq_cons] at hpos
    obtain ⟨q, hq⟩ := (u10_eq_nine_iff pos).mp hpos.1
    refine ⟨q, hq, ?_⟩
    by_contra hlt; push Not at hlt
    have hPm_eq : P m = P (m - 1) ++ [⟨m - 1, by omega⟩] ++ P (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      simp only [P, show m - 1 < 10 by omega, ↓reduceDIte]
    have hc_in : (⟨m - 1, by omega⟩ : Fin 10) ∈ P m := by rw [hPm_eq]; simp
    obtain ⟨t, ht, htk⟩ := List.mem_iff_getElem.mp hc_in
    have hPm_len : (P m).length ≤ (P (tWord q).val).length := by
      by_contra hgt; push Not at hgt
      have h9 : u10 ((P 9).length + prefixLen W tWord (q + 1)) = 9 :=
        (u10_eq_nine_iff _).mpr ⟨q + 1, rfl⟩
      have hlen_w : (W (tWord q)).length = (P (tWord q).val).length + 1 := rfl
      have hval := hpos.2 (P (tWord q).val).length (by omega)
      rw [show pos + 1 + (P (tWord q).val).length = (P 9).length + prefixLen W tWord (q + 1) by
        simp [hq, prefixLen, hlen_w]; omega, h9] at hval
      exact P_mem_nine_false (by omega : m ≤ 9) (hval ▸ List.mem_iff_getElem.mpr ⟨_, by omega, rfl⟩)
    have hval := u10_W_tWord_isImage q (t + 1) (by change t + 1 < (P (tWord q).val).length + 1; omega)
    dsimp only at hval
    rw [W_getElem_succ (tWord q) t (by omega)] at hval
    have hget := hpos.2 t ht
    rw [show pos + 1 + t = (P 9).length + (prefixLen W tWord q + (t + 1)) by omega] at hget
    have heq := hget.symm.trans hval
    rw [htk] at heq
    have := P_lt (tWord q).val (by omega) _ (heq ▸ List.mem_iff_getElem.mpr ⟨t, by omega, rfl⟩)
    simp at this; omega
  obtain ⟨q1, hq1, hm_q1⟩ := hocc i hi
  obtain ⟨q2, hq2, hm_q2⟩ := hocc j hj
  have hq12 : q1 < q2 := by
    by_contra hge; push Not at hge
    have : prefixLen W tWord q2 ≤ prefixLen W tWord q1 := by
      by_cases he : q1 = q2
      · subst he; exact le_rfl
      · exact le_of_lt (prefixLen_strictMono W_pos tWord (by omega))
    omega
  have hmid_t : ∀ c, q1 < c → c < q2 → (tWord c).val < m := by
    intro c hc1 hc2
    by_contra hge; push Not at hge
    have h1 := prefixLen_strictMono W_pos tWord hc1
    have h2 := prefixLen_strictMono W_pos tWord hc2
    have hbc : blockEq u10 ((P 9).length + prefixLen W tWord c) (9 :: P m) := by
      rw [blockEq_cons]; refine ⟨(u10_eq_nine_iff _).mpr ⟨c, rfl⟩, ?_⟩
      have hpre : P m <+: P (tWord c).val := P_prefix_of_ge hge (by omega)
      have hPm_le : (P m).length ≤ (P (tWord c).val).length := hpre.length_le
      intro t ht
      have hval := u10_W_tWord_isImage c (t + 1) (by change t + 1 < (P (tWord c).val).length + 1; omega)
      dsimp only at hval
      rw [W_getElem_succ (tWord c) t (by omega)] at hval
      rw [show (P 9).length + prefixLen W tWord c + 1 + t =
        (P 9).length + (prefixLen W tWord c + (t + 1)) by omega, hval]
      rcases hpre with ⟨suf, hsuf⟩
      have hget_eq : ∀ {l1 l2 : List (Fin 10)} (h : l1 = l2) (n : ℕ) (h1 : n < l1.length),
          l1[n]'h1 = l2[n]'(h ▸ h1) := by rintro l _ rfl _ _; rfl
      rw [hget_eq hsuf.symm t (by omega), List.getElem_append_left ht]
    exact hmid ((P 9).length + prefixLen W tWord c) (by omega) (by omega) hbc
  have hsl : slice u10 i (j - i) = (slice tWord q1 (q2 - q1)).flatMap W := by
    rw [hq1, show j - ((P 9).length + prefixLen W tWord q1) = prefixLen W tWord q2 - prefixLen W tWord q1 by omega]
    exact u10_slice_W_flatMap q1 q2 (le_of_lt hq12)
  rw [hsl, Vec10.countVec_flatMap_W]
  rcases tWord_ret_spec m (by omega) q1 q2 hq12 hm_q1 hm_q2 hmid_t with ⟨k, hkm, hkeq⟩ | ⟨s, hsm, hseq, _⟩
  · rw [hkeq, Vec10.sumVW, Vec10.sumVW_P_eq ⟨m, by omega⟩]
    simp only [Vec10.rvecsMid, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    left; exact ⟨k, hkm, rfl⟩
  · rw [hseq, Vec10.sumVW, Vec10.sumVW_P_eq ⟨s, by omega⟩]
    simp only [Vec10.rvecsMid, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    right; exact ⟨⟨s, by omega⟩, hsm, rfl⟩

lemma ret_Pm_nine_mem {m : ℕ} (hm1 : 1 ≤ m) (hm8 : m ≤ 8) (r : List (Fin 10))
    (hr : isRetWord u10 (P m ++ [9]) r) :
    Vec10.countVec r ∈ Vec10.rvecsMid ⟨m, by omega⟩ := by
  obtain ⟨i, j, hij, hi, hj, hmid, rfl⟩ := hr
  have hocc : ∀ pos, blockEq u10 pos (P m ++ [9]) →
      ∃ q : ℕ, pos + (P m).length = (P 9).length + prefixLen W tWord q ∧
        (1 ≤ q → m ≤ (tWord (q - 1)).val) := by
    intro pos hpos
    rw [blockEq_append, blockEq_singleton] at hpos
    obtain ⟨q, hq⟩ := (u10_eq_nine_iff (pos + (P m).length)).mp hpos.2
    refine ⟨q, hq, fun hq1 => ?_⟩
    by_contra hlt; push Not at hlt
    have hstep : prefixLen W tWord q = prefixLen W tWord (q - 1) + (W (tWord (q - 1))).length := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega, prefixLen]
    have hwl : (W (tWord (q - 1))).length = (P (tWord (q - 1)).val).length + 1 := rfl
    have hPm_le : (P m).length ≤ (P (tWord (q - 1)).val).length := by
      by_contra hgt; push Not at hgt
      have h9 : u10 ((P 9).length + prefixLen W tWord (q - 1)) = 9 :=
        (u10_eq_nine_iff _).mpr ⟨q - 1, rfl⟩
      have hidx : (P 9).length + prefixLen W tWord (q - 1) =
          pos + ((P m).length - (P (tWord (q - 1)).val).length - 1) := by omega
      have hval := hpos.1 ((P m).length - (P (tWord (q - 1)).val).length - 1) (by omega)
      rw [← hidx, h9] at hval
      exact P_mem_nine_false (by omega : m ≤ 9) (hval ▸ List.mem_iff_getElem.mpr ⟨_, by omega, rfl⟩)
    have hPm_eq : P m = P (m - 1) ++ [⟨m - 1, by omega⟩] ++ P (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      simp only [P, show m - 1 < 10 by omega, ↓reduceDIte]
    have hc_in : (⟨m - 1, by omega⟩ : Fin 10) ∈ P m := by rw [hPm_eq]; simp
    obtain ⟨t, ht, htk⟩ := List.mem_iff_getElem.mp hc_in
    let u := (P (tWord (q - 1)).val).length - (P m).length + t
    have hval := u10_W_tWord_isImage (q - 1) (u + 1) (by change u + 1 < (P (tWord (q - 1)).val).length + 1; omega)
    rw [W_getElem_succ (tWord (q - 1)) u (by omega)] at hval
    have hget := hpos.1 t ht
    rw [show pos + t = (P 9).length + (prefixLen W tWord (q - 1) + (u + 1)) by omega] at hget
    have heq := hget.symm.trans hval
    rw [htk] at heq
    have := P_lt (tWord (q - 1)).val (by omega) _ (heq ▸ List.mem_iff_getElem.mpr ⟨u, by omega, rfl⟩)
    simp at this; omega
  have hmk_occ : ∀ c : ℕ, m ≤ (tWord c).val →
      blockEq u10 ((P 9).length + prefixLen W tWord (c + 1) - (P m).length) (P m ++ [9]) := by
    intro c hc
    have hsuf : P m <:+ P (tWord c).val := P_suffix_of_ge hc (by omega)
    have hPm_le : (P m).length ≤ (P (tWord c).val).length := hsuf.length_le
    have hstep : prefixLen W tWord (c + 1) = prefixLen W tWord c + ((P (tWord c).val).length + 1) := rfl
    rw [blockEq_append, blockEq_singleton]
    refine ⟨fun t ht => ?_, ?_⟩
    · let u := (P (tWord c).val).length - (P m).length + t
      have hval := u10_W_tWord_isImage c (u + 1) (by change u + 1 < (P (tWord c).val).length + 1; omega)
      dsimp only at hval
      rw [W_getElem_succ (tWord c) u (by omega)] at hval
      rw [show (P 9).length + prefixLen W tWord (c + 1) - (P m).length + t =
        (P 9).length + (prefixLen W tWord c + (u + 1)) by omega, hval]
      rcases hsuf with ⟨pre, hpre⟩
      have hpre_len : pre.length = (P (tWord c).val).length - (P m).length := by
        have := congrArg List.length hpre; simp at this; omega
      have hget_eq : ∀ {l1 l2 : List (Fin 10)} (h : l1 = l2) (n : ℕ) (h1 : n < l1.length),
          l1[n]'h1 = l2[n]'(h ▸ h1) := by rintro l _ rfl _ _; rfl
      have hidx_eq : ∀ {l : List (Fin 10)} {a b : ℕ} (ha : a < l.length) (hb : b < l.length),
          a = b → l[a]'ha = l[b]'hb := by rintro l a _ ha hb rfl; rfl
      rw [hget_eq hpre.symm u (by omega), List.getElem_append_right (by omega)]
      exact hidx_eq _ ht (by omega)
    · rw [show (P 9).length + prefixLen W tWord (c + 1) - (P m).length + (P m).length =
        (P 9).length + prefixLen W tWord (c + 1) by omega]
      exact (u10_eq_nine_iff _).mpr ⟨c + 1, rfl⟩
  obtain ⟨q1, hq1, hm_q1⟩ := hocc i hi
  obtain ⟨q2, hq2, hm_q2⟩ := hocc j hj
  have hq12 : q1 < q2 := by
    by_contra hge; push Not at hge
    have : prefixLen W tWord q2 ≤ prefixLen W tWord q1 := by
      by_cases he : q1 = q2
      · subst he; exact le_rfl
      · exact le_of_lt (prefixLen_strictMono W_pos tWord (by omega))
    omega
  have hpref_eq : slice u10 i (P m).length = slice u10 j (P m).length := by
    rw [slice_eq_of_blockEq (blockEq_append.mp hi).1, slice_eq_of_blockEq (blockEq_append.mp hj).1]
  rw [countVec_cyclic_shift i j (P m).length hij hpref_eq, hq1,
    show j - i = prefixLen W tWord q2 - prefixLen W tWord q1 by omega,
    u10_slice_W_flatMap q1 q2 (le_of_lt hq12), Vec10.countVec_flatMap_W]
  by_cases hq1_zero : q1 = 0
  · subst hq1_zero
    have hq2_eq : q2 = 1 := by
      by_contra hne
      have h1 := prefixLen_strictMono W_pos tWord (show 0 < 0 + 1 by omega)
      have h2 := prefixLen_strictMono W_pos tWord (show 0 + 1 < q2 by omega)
      have hstep : prefixLen W tWord (0 + 1) = (P 9).length + 1 := by
        simp only [prefixLen, tWord_zero, W, List.length_cons, Nat.zero_add]; rfl
      have hPm_le : (P m).length ≤ (P 9).length := (P_suffix_of_ge (by omega : m ≤ 9) le_rfl).length_le
      have hbc := hmk_occ 0 (by rw [tWord_zero]; simp; omega)
      exact hmid ((P 9).length + prefixLen W tWord (0 + 1) - (P m).length) (by omega) (by omega) hbc
    subst hq2_eq
    have hsl1 : slice tWord 0 1 = [9] := by simp [slice, tWord_zero]
    rw [hsl1]
    simp only [Vec10.sumVW, Vec10.rvecsMid, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    right; exact ⟨0, by simp only [Fin.val_zero]; omega, rfl⟩
  · have hq1_pos : 1 ≤ q1 := by omega
    have hmid_t : ∀ c, q1 - 1 < c → c < q2 - 1 → (tWord c).val < m := by
      intro c hc1 hc2
      by_contra hge; push Not at hge
      have h1 := prefixLen_strictMono W_pos tWord (show q1 < c + 1 by omega)
      have h2 := prefixLen_strictMono W_pos tWord (show c + 1 < q2 by omega)
      have hstep : prefixLen W tWord (c + 1) = prefixLen W tWord c + ((P (tWord c).val).length + 1) := rfl
      have hPm_le : (P m).length ≤ (P (tWord c).val).length := (P_suffix_of_ge hge (by omega)).length_le
      have hbc := hmk_occ c hge
      exact hmid ((P 9).length + prefixLen W tWord (c + 1) - (P m).length) (by omega) (by omega) hbc
    have hspec := tWord_ret_spec m (by omega) (q1 - 1) (q2 - 1) (by omega) (hm_q1 hq1_pos) (hm_q2 (by omega)) hmid_t
    have hshift_slice : slice tWord q1 (q2 - q1) =
        (slice tWord (q1 - 1) ((q2 - 1) - (q1 - 1))).tail ++ [tWord (q2 - 1)] := by
      have hlen : (q2 - 1) - (q1 - 1) = q2 - q1 := by omega
      rw [hlen]
      apply List.ext_getElem (by simp [slice]; omega)
      intro t h1 h2
      simp only [slice_length] at h1
      rw [slice_getElem tWord q1 (q2 - q1) t h1]
      by_cases ht : t < q2 - q1 - 1
      · rw [List.getElem_append_left (by simp [slice]; omega), List.getElem_tail,
          slice_getElem tWord (q1 - 1) (q2 - q1) (t + 1) (by omega)]
        congr 1; omega
      · have hte : t = q2 - q1 - 1 := by omega
        subst hte
        rw [List.getElem_append_right (by simp only [List.length_tail, slice_length]; omega)]
        simp only [List.length_tail, slice_length, Nat.sub_self, List.getElem_singleton]
        congr 1; omega
    rw [hshift_slice]
    rcases hspec with ⟨k, hkm, hkeq⟩ | ⟨s, hsm, hseq, htj9⟩
    · rw [hkeq, List.tail_cons, Vec10.sumVW_append, Vec10.sumVW_P_eq ⟨m, by omega⟩]
      have h1 : Vec10.sumVW [tWord (q2 - 1)] = Vec10.vW (tWord (q2 - 1)) := by
        simp [Vec10.sumVW, Vec10.add_comm, Vec10.add_zero_left]
      rw [h1, Vec10.add_comm]
      simp only [Vec10.rvecsMid, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      left; exact ⟨tWord (q2 - 1), hm_q2 (by omega), rfl⟩
    · rw [hseq, htj9, List.tail_cons, Vec10.sumVW_append, Vec10.sumVW_P_eq ⟨s, by omega⟩]
      have h1 : Vec10.sumVW [9] = Vec10.vW 9 := by
        simp [Vec10.sumVW, Vec10.add_comm, Vec10.add_zero_left]
      rw [h1, Vec10.add_comm]
      simp only [Vec10.rvecsMid, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      right; exact ⟨⟨s, by omega⟩, hsm, rfl⟩

lemma ret_P8_mem (r : List (Fin 10)) (hr : isRetWord u10 (P 8) r) :
    Vec10.countVec r ∈ Vec10.rvecsP8 := by
  obtain ⟨i, j, hij, hi, hj, hmid, rfl⟩ := hr
  have hP8_len : (P 8).length = 255 := by rw [P_length 8 (by omega)]; norm_num
  have hP9_len : (P 9).length = 511 := by rw [P_length 9 (by omega)]; norm_num
  have hP9_eq : P 9 = P 8 ++ [8] ++ P 8 := by
    change P (8 + 1) = P 8 ++ [8] ++ P 8
    simp only [P, show (8 : ℕ) < 10 by omega, ↓reduceDIte]; rfl
  have hget_eq : ∀ {l1 l2 : List (Fin 10)} (h : l1 = l2) (n : ℕ) (h1 : n < l1.length),
      l1[n]'h1 = l2[n]'(h ▸ h1) := by rintro l _ rfl _ _; rfl
  have hidx_eq : ∀ {l : List (Fin 10)} {a b : ℕ} (ha : a < l.length) (hb : b < l.length),
      a = b → l[a]'ha = l[b]'hb := by rintro l a _ ha hb rfl; rfl
  have hcvP8 : Vec10.countVec (P 8) = Vec10.vP 8 := Vec10.countVec_P 8
  have h8_not : (8 : Fin 10) ∉ P 8 := P_mem_lt_false (by omega) le_rfl
  have h9_not : (9 : Fin 10) ∉ P 8 := P_mem_nine_false (by omega)
  have hocc : ∀ pos, blockEq u10 pos (P 8) →
      (u10 (pos + 255) = 8 ∧ blockEq u10 (pos + 256) (P 8)) ∨
      (∃ q : ℕ, pos + 255 = (P 9).length + prefixLen W tWord q ∧
        (1 ≤ q → 8 ≤ (tWord (q - 1)).val)) := by
    intro pos hpos
    by_cases hlt : pos < (P 9).length
    · have hle : pos + 255 ≤ 511 := by
        by_contra hgt; push Not at hgt
        have h9 : u10 511 = 9 := by rw [← hP9_len]; exact (u10_eq_nine_iff _).mpr ⟨0, by simp [prefixLen]⟩
        have hv := hpos (511 - pos) (by omega)
        rw [show pos + (511 - pos) = 511 by omega, h9] at hv
        exact h9_not (hv ▸ List.mem_iff_getElem.mpr ⟨_, by omega, rfl⟩)
      have hu255 : u10 255 = 8 := by
        have h := u10_P9_prefix 255 (by omega)
        rw [Nat.zero_add] at h
        have hg : (P 9)[255]'(by omega) = 8 := by
          rw [hget_eq hP9_eq 255 (by omega), List.getElem_append_left (by simp only [List.length_append, hP8_len, List.length_singleton]; omega),
            List.getElem_append_right (by rw [hP8_len])]
          simp only [hP8_len, Nat.sub_self, List.getElem_singleton]
        exact h.trans hg
      have hpos_cases : pos = 0 ∨ pos = 256 := by
        by_cases hp0 : pos = 0
        · left; exact hp0
        · by_cases hp256 : pos = 256
          · right; exact hp256
          · exfalso
            have hlt255 : pos ≤ 255 ∧ 255 < pos + 255 := by omega
            have hv := hpos (255 - pos) (by omega)
            rw [show pos + (255 - pos) = 255 by omega, hu255] at hv
            exact h8_not (hv ▸ List.mem_iff_getElem.mpr ⟨_, by omega, rfl⟩)
      rcases hpos_cases with rfl | rfl
      · left; refine ⟨by simpa using hu255, fun t ht => ?_⟩
        have h := u10_P9_prefix (256 + t) (by omega)
        rw [Nat.zero_add] at h
        have hg : (P 9)[256 + t]'(by omega) = (P 8)[t]'ht := by
          rw [hget_eq hP9_eq (256 + t) (by omega), List.getElem_append_right (by simp only [List.length_append, hP8_len, List.length_singleton]; omega)]
          exact hidx_eq _ ht (by simp only [List.length_append, hP8_len, List.length_singleton]; omega)
        exact h.trans hg
      · right; exact ⟨0, by simp [prefixLen, hP9_len], fun h => by omega⟩
    · obtain ⟨q, hq1, hq2⟩ := isImage_find_block W_pos tWord (pos - (P 9).length)
      let off := (pos - (P 9).length) - prefixLen W tWord q
      have hstep : prefixLen W tWord (q + 1) = prefixLen W tWord q + ((P (tWord q).val).length + 1) := rfl
      have hoff_pos : 1 ≤ off := by
        by_contra h0
        have h9 : u10 pos = 9 := by
          rw [show pos = (P 9).length + prefixLen W tWord q by omega]
          exact (u10_eq_nine_iff _).mpr ⟨q, rfl⟩
        have hv := hpos 0 (by omega)
        rw [Nat.add_zero, h9] at hv
        exact h9_not (hv ▸ List.mem_iff_getElem.mpr ⟨0, by omega, rfl⟩)
      have hoff_le : off + 255 ≤ (P (tWord q).val).length + 1 := by
        by_contra hgt; push Not at hgt
        have h9 : u10 ((P 9).length + prefixLen W tWord (q + 1)) = 9 :=
          (u10_eq_nine_iff _).mpr ⟨q + 1, rfl⟩
        have hidx := hpos ((P 9).length + prefixLen W tWord (q + 1) - pos) (by omega)
        rw [show pos + ((P 9).length + prefixLen W tWord (q + 1) - pos) =
          (P 9).length + prefixLen W tWord (q + 1) by omega, h9] at hidx
        exact h9_not (hidx ▸ List.mem_iff_getElem.mpr ⟨_, by omega, rfl⟩)
      have htq_ge8 : 8 ≤ (tWord q).val := by
        by_contra hlt8; push Not at hlt8
        have hlen_lt : (P (tWord q).val).length < 255 := by
          rw [P_length _ (by omega)]
          have hpow : 2 ^ (tWord q).val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        omega
      by_cases htq8 : (tWord q).val = 8
      · have hPlen : (P (tWord q).val).length = 255 := by rw [htq8]; exact hP8_len
        have hoff1 : off = 1 := by omega
        right; exact ⟨q + 1, by omega, fun _ => by simpa using htq_ge8⟩
      · have htq9 : (tWord q).val = 9 := by omega
        have hPlen : (P (tWord q).val).length = 511 := by rw [htq9]; exact hP9_len
        have hu8 : u10 ((P 9).length + prefixLen W tWord q + 256) = 8 := by
          have h := u10_W_tWord_isImage q 256 (by change 256 < (P (tWord q).val).length + 1; omega)
          dsimp only at h
          rw [show (P 9).length + (prefixLen W tWord q + 256) = (P 9).length + prefixLen W tWord q + 256 by omega] at h
          rw [h, W_getElem_succ (tWord q) 255 (by omega), hget_eq (congrArg P htq9) 255 (by omega),
            hget_eq hP9_eq 255 (by omega), List.getElem_append_left (by simp only [List.length_append, hP8_len, List.length_singleton]; omega),
            List.getElem_append_right (by rw [hP8_len])]
          simp only [hP8_len, Nat.sub_self, List.getElem_singleton]
        have hoff_cases : off = 1 ∨ off = 257 := by
          by_cases h1 : off = 1
          · left; exact h1
          · by_cases h2 : off = 257
            · right; exact h2
            · exfalso
              have hv := hpos (256 - off) (by omega)
              rw [show pos + (256 - off) = (P 9).length + prefixLen W tWord q + 256 by omega, hu8] at hv
              exact h8_not (hv ▸ List.mem_iff_getElem.mpr ⟨_, by omega, rfl⟩)
        rcases hoff_cases with h1 | h2
        · left
          refine ⟨by rw [show pos + 255 = (P 9).length + prefixLen W tWord q + 256 by omega]; exact hu8, fun t ht => ?_⟩
          have h := u10_W_tWord_isImage q ((256 + t) + 1) (by change (256 + t) + 1 < (P (tWord q).val).length + 1; omega)
          dsimp only at h
          rw [W_getElem_succ (tWord q) (256 + t) (by omega)] at h
          rw [show pos + 256 + t = (P 9).length + (prefixLen W tWord q + ((256 + t) + 1)) by omega, h,
            hget_eq (congrArg P htq9) (256 + t) (by omega), hget_eq hP9_eq (256 + t) (by omega),
            List.getElem_append_right (by simp only [List.length_append, hP8_len, List.length_singleton]; omega)]
          exact hidx_eq _ ht (by simp only [List.length_append, hP8_len, List.length_singleton]; omega)
        · right; exact ⟨q + 1, by omega, fun _ => by simpa using htq_ge8⟩
  have hmk_P8 : ∀ c : ℕ, 8 ≤ (tWord c).val →
      blockEq u10 ((P 9).length + prefixLen W tWord c + 1) (P 8) := by
    intro c hc t ht
    have hpre : P 8 <+: P (tWord c).val := P_prefix_of_ge hc (by omega)
    have hPm_le : (P 8).length ≤ (P (tWord c).val).length := hpre.length_le
    have hval := u10_W_tWord_isImage c (t + 1) (by change t + 1 < (P (tWord c).val).length + 1; omega)
    dsimp only at hval
    rw [W_getElem_succ (tWord c) t (by omega)] at hval
    rw [show (P 9).length + prefixLen W tWord c + 1 + t =
      (P 9).length + (prefixLen W tWord c + (t + 1)) by omega, hval]
    rcases hpre with ⟨suf, hsuf⟩
    rw [hget_eq hsuf.symm t (by omega), List.getElem_append_left ht]
  rcases hocc i hi with ⟨hu8, hnext⟩ | ⟨q1, hq1, hm_q1⟩
  · have hj_eq : j = i + 256 := by
      by_contra hne
      by_cases hlt : j < i + 256
      · have hv := hj (i + 255 - j) (by omega)
        rw [show j + (i + 255 - j) = i + 255 by omega, hu8] at hv
        exact h8_not (hv ▸ List.mem_iff_getElem.mpr ⟨_, by omega, rfl⟩)
      · exact hmid (i + 256) (by omega) (by omega) hnext
    subst hj_eq
    have hsl : slice u10 i (i + 256 - i) = P 8 ++ [8] := by
      rw [show i + 256 - i = (P 8 ++ [8]).length by simp [hP8_len]]
      exact slice_eq_of_blockEq (blockEq_append.mpr ⟨hi, blockEq_singleton.mpr (by simpa [hP8_len] using hu8)⟩)
    rw [hsl, Vec10.countVec_append, hcvP8]
    simp [Vec10.rvecsP8, Vec10.countVec, Vec10.add_comm, Vec10.add_zero_left]
  · -- Find least q2 ≥ q1 with 8 ≤ (tWord q2).val (via j)
    have hj_gt9 : (P 9).length + prefixLen W tWord q1 < j := by
      by_contra hle; push Not at hle
      have h9 : u10 ((P 9).length + prefixLen W tWord q1) = 9 := (u10_eq_nine_iff _).mpr ⟨q1, rfl⟩
      have hv := hj ((P 9).length + prefixLen W tWord q1 - j) (by omega)
      rw [show j + ((P 9).length + prefixLen W tWord q1 - j) = (P 9).length + prefixLen W tWord q1 by omega, h9] at hv
      exact h9_not (hv ▸ List.mem_iff_getElem.mpr ⟨_, by omega, rfl⟩)
    obtain ⟨q2, hq2_1, hq2_2⟩ := isImage_find_block W_pos tWord (j - (P 9).length)
    have hq1_le_q2 : q1 ≤ q2 := by
      by_contra hgt; push Not at hgt
      have hstep : prefixLen W tWord (q2 + 1) ≤ prefixLen W tWord q1 := by
        by_cases he : q2 + 1 = q1
        · rw [he]
        · exact le_of_lt (prefixLen_strictMono W_pos tWord (by omega))
      omega
    have hq2_ge8 : 8 ≤ (tWord q2).val := by
      by_contra hlt8; push Not at hlt8
      have hstep : prefixLen W tWord (q2 + 1) = prefixLen W tWord q2 + ((P (tWord q2).val).length + 1) := rfl
      have hlen_lt : (P (tWord q2).val).length < 255 := by
        rw [P_length _ (by omega)]
        have hpow : 2 ^ (tWord q2).val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have h9_1 : u10 ((P 9).length + prefixLen W tWord q2) = 9 := (u10_eq_nine_iff _).mpr ⟨q2, rfl⟩
      have h9_2 : u10 ((P 9).length + prefixLen W tWord (q2 + 1)) = 9 := (u10_eq_nine_iff _).mpr ⟨q2 + 1, rfl⟩
      by_cases he0 : j = (P 9).length + prefixLen W tWord q2
      · have hv := hj 0 (by omega); rw [Nat.add_zero, he0, h9_1] at hv
        exact h9_not (hv ▸ List.mem_iff_getElem.mpr ⟨0, by omega, rfl⟩)
      · have hv := hj ((P 9).length + prefixLen W tWord (q2 + 1) - j) (by omega)
        rw [show j + ((P 9).length + prefixLen W tWord (q2 + 1) - j) =
          (P 9).length + prefixLen W tWord (q2 + 1) by omega, h9_2] at hv
        exact h9_not (hv ▸ List.mem_iff_getElem.mpr ⟨_, by omega, rfl⟩)
    have hj_eq : j = (P 9).length + prefixLen W tWord q2 + 1 := by
      by_contra hne
      have hj_ne0 : j ≠ (P 9).length + prefixLen W tWord q2 := by
        intro he; have hv := hj 0 (by omega); rw [Nat.add_zero, he, (u10_eq_nine_iff _).mpr ⟨q2, rfl⟩] at hv
        exact h9_not (hv ▸ List.mem_iff_getElem.mpr ⟨0, by omega, rfl⟩)
      have h1 : prefixLen W tWord q1 ≤ prefixLen W tWord q2 := by
        by_cases he : q1 = q2
        · rw [he]
        · exact le_of_lt (prefixLen_strictMono W_pos tWord (by omega))
      exact hmid ((P 9).length + prefixLen W tWord q2 + 1) (by omega) (by omega) (hmk_P8 q2 hq2_ge8)
    have hsplit_sl : slice u10 i (j - i) = P 8 ++ (slice tWord q1 (q2 - q1)).flatMap W ++ [9] := by
      have hlen1 : j - i = (255 + (prefixLen W tWord q2 - prefixLen W tWord q1)) + 1 := by omega
      rw [hlen1, slice_add u10 i (255 + (prefixLen W tWord q2 - prefixLen W tWord q1)) 1,
        slice_add u10 i 255 (prefixLen W tWord q2 - prefixLen W tWord q1)]
      have ha : slice u10 i 255 = P 8 := by rw [← hP8_len]; exact slice_eq_of_blockEq hi
      have hb : slice u10 (i + 255) (prefixLen W tWord q2 - prefixLen W tWord q1) =
          (slice tWord q1 (q2 - q1)).flatMap W := by
        rw [hq1]; exact u10_slice_W_flatMap q1 q2 hq1_le_q2
      have hc : slice u10 (i + (255 + (prefixLen W tWord q2 - prefixLen W tWord q1))) 1 = [9] := by
        have hidx : i + (255 + (prefixLen W tWord q2 - prefixLen W tWord q1)) = (P 9).length + prefixLen W tWord q2 := by
          have : prefixLen W tWord q1 ≤ prefixLen W tWord q2 := by
            by_cases he : q1 = q2
            · rw [he]
            · exact le_of_lt (prefixLen_strictMono W_pos tWord (by omega))
          omega
        rw [hidx]; simp [slice, (u10_eq_nine_iff _).mpr ⟨q2, rfl⟩]
      rw [ha, hb, hc]
    rw [hsplit_sl, Vec10.countVec_append, Vec10.countVec_append, hcvP8, Vec10.countVec_flatMap_W]
    have hcv9 : Vec10.countVec [9] = Vec10.basis 9 := by simp [Vec10.countVec, Vec10.add_comm, Vec10.add_zero_left]
    rw [hcv9]
    have hrearr : Vec10.add (Vec10.add (Vec10.vP 8) (Vec10.sumVW (slice tWord q1 (q2 - q1)))) (Vec10.basis 9) =
        Vec10.add (Vec10.vW 8) (Vec10.sumVW (slice tWord q1 (q2 - q1))) := by
      simp only [Vec10.vW]
      rw [Vec10.add_assoc, Vec10.add_comm (Vec10.sumVW _) (Vec10.basis 9), ← Vec10.add_assoc,
        Vec10.add_comm (Vec10.vP 8) (Vec10.basis 9), Vec10.add_assoc]
    rw [hrearr]
    by_cases hq1_zero : q1 = 0
    · subst hq1_zero
      have hq2_zero : q2 = 0 := by
        by_contra hne
        have h1 := prefixLen_strictMono W_pos tWord (show 0 < q2 by omega)
        exact hmid ((P 9).length + prefixLen W tWord 0 + 1) (by omega) (by omega) (hmk_P8 0 (by rw [tWord_zero]; simp))
      subst hq2_zero
      simp only [Nat.sub_self, slice, List.ofFn_zero, Vec10.sumVW, Vec10.rvecsP8, List.mem_cons, List.mem_map, List.mem_finRange, true_and]
      right; exact ⟨0, rfl⟩
    · have hq1_pos : 1 ≤ q1 := by omega
      have hmid_t : ∀ c, q1 - 1 < c → c < q2 → (tWord c).val < 8 := by
        intro c hc1 hc2
        by_contra hge; push Not at hge
        have h1 : prefixLen W tWord q1 ≤ prefixLen W tWord c := by
          by_cases he : q1 = c
          · rw [he]
          · exact le_of_lt (prefixLen_strictMono W_pos tWord (by omega))
        have h2 := prefixLen_strictMono W_pos tWord hc2
        exact hmid ((P 9).length + prefixLen W tWord c + 1) (by omega) (by omega) (hmk_P8 c hge)
      have hspec := tWord_ret_spec 8 (by omega) (q1 - 1) q2 (by omega) (hm_q1 hq1_pos) hq2_ge8 hmid_t
      have htail : slice tWord q1 (q2 - q1) = (slice tWord (q1 - 1) (q2 - (q1 - 1))).tail := by
        apply List.ext_getElem (by simp [slice]; omega)
        intro t h1 h2
        simp only [slice, List.getElem_ofFn, List.getElem_tail]
        congr 1; omega
      rw [htail]
      have hsum8 : Vec10.sumVW (P 8) = Vec10.sumVW_P 8 := Vec10.sumVW_P_eq 8
      rcases hspec with ⟨k, _, hkeq⟩ | ⟨s, hsm, hseq, _⟩
      · rw [hkeq, List.tail_cons, hsum8]
        simp only [Vec10.rvecsP8, List.mem_cons, List.mem_map, List.mem_finRange, true_and]
        right; exact ⟨8, rfl⟩
      · rw [hseq, List.tail_cons, Vec10.sumVW_P_eq ⟨s, by omega⟩]
        simp only [Vec10.rvecsP8, List.mem_cons, List.mem_map, List.mem_finRange, true_and]
        right; exact ⟨⟨s, by omega⟩, rfl⟩

/-! ### Complete classification of bispecial factors of `u10` (`IsChainU10`) -/

def IsChainU10 (w : List (Fin 10)) : Prop :=
  ∃ (i0 j0 : Fin 9) (k : Fin 4) (v0 : Vec10) (t : ℕ),
    ((k = 0 ∨ k = 1) → i0 = j0) ∧
    (∀ a b : Fin 10, IsFactor u10 (a :: w ++ [b]) ↔
      cornerB ⟨(i0.val + t) % 9, Nat.mod_lt _ (by omega)⟩
              ⟨(j0.val + t) % 9, Nat.mod_lt _ (by omega)⟩ k a b = true) ∧
    Vec10.countVec w = Vec10.chainV i0.val j0.val 0 v0 t ∧
    (∀ r : List (Fin 10), isRetWord u10 w r →
      ∃ r0 : Vec10, Vec10.checkChain i0.val j0.val 0 v0 r0 60 = true ∧
        Vec10.leV (Vec10.chainR r0 t) (Vec10.countVec r))

lemma check_mid_all (m : Fin 9) (hm : 1 ≤ m.val) :
    ∀ r ∈ Vec10.rvecsMid ⟨m.val, by omega⟩,
      Vec10.checkChain m.val 0 0 (Vec10.add (Vec10.vP ⟨m.val, by omega⟩) (Vec10.basis 9)) r 60 = true := by
  fin_cases m
  · simp at hm
  · exact List.all_eq_true.mp Vec10.check_mid1
  · exact List.all_eq_true.mp Vec10.check_mid2
  · exact List.all_eq_true.mp Vec10.check_mid3
  · exact List.all_eq_true.mp Vec10.check_mid4
  · exact List.all_eq_true.mp Vec10.check_mid5
  · exact List.all_eq_true.mp Vec10.check_mid6
  · exact List.all_eq_true.mp Vec10.check_mid7
  · exact List.all_eq_true.mp Vec10.check_mid8

lemma isChainU10_nine : IsChainU10 [9] := by
  refine ⟨0, 0, 0, Vec10.basis 9, 0, fun _ => rfl, ?_, ?_, ?_⟩
  · intro a b
    change IsFactor u10 [a, 9, b] ↔ _
    rw [isFactor_nine_bilat_iff]
    fin_cases a <;> fin_cases b <;> decide
  · simp [Vec10.chainV, Vec10.countVec, Vec10.add_comm, Vec10.add_zero_left]
  · intro r hr
    exact ⟨Vec10.countVec r, List.all_eq_true.mp Vec10.check_seed0 _ (ret_nine_mem r hr), Vec10.leV_refl _⟩

lemma isChainU10_P8 : IsChainU10 (P 8) := by
  refine ⟨8, 8, 1, Vec10.vP 8, 0, fun _ => rfl, ?_, ?_, ?_⟩
  · intro a b
    rw [isFactor_P_bilat_iff (by omega) (by omega)]
    change B_P 8 a b = true ↔ cornerB 8 8 1 a b = true
    rw [B_P_eight_eq_cornerB]
  · exact Vec10.countVec_P 8
  · intro r hr
    exact ⟨Vec10.countVec r, List.all_eq_true.mp Vec10.check_P8 _ (ret_P8_mem r hr), Vec10.leV_refl _⟩

lemma isFactor_P_bilat_fin8 (k : Fin 8) (a b : Fin 10) :
    IsFactor u10 (a :: P k.val ++ [b]) ↔ B_P ⟨k.val, by omega⟩ a b = true := by
  by_cases hk0 : k.val = 0
  · have hk0' : k = 0 := Fin.ext hk0
    subst hk0'
    simp only [Fin.val_zero, P, List.nil_append, List.singleton_append, isFactor_two_u10_iff]
    change inS a b = true ↔ B_P 0 a b = true
    rw [B_P_zero_eq_inS]
  · exact isFactor_P_bilat_iff (by omega) (by omega) a b

lemma isChainU10_Pm_nine (k : Fin 8) : IsChainU10 (P (k.val + 1) ++ [9]) := by
  let m : Fin 9 := ⟨k.val + 1, by omega⟩
  have hB : ∀ a b : Fin 10, IsFactor u10 (a :: P k.val ++ [b]) ↔ B_P ⟨k.val, by omega⟩ a b = true :=
    isFactor_P_bilat_fin8 k
  have hword : P (k.val + 1) ++ [9] = [] ++ applyPhi (P k.val) ++ [0] ++ [9] := by
    simp [applyPhi_P_succ k.val (by omega)]
  have hcvPm : Vec10.countVec (P (k.val + 1)) = Vec10.vP ⟨m.val, by omega⟩ :=
    Vec10.countVec_P ⟨k.val + 1, by omega⟩
  refine ⟨m, 0, 2, Vec10.add (Vec10.vP ⟨m.val, by omega⟩) (Vec10.basis 9), 0,
    fun h => by rcases h with h | h <;> exact absurd h (by decide), ?_, ?_, ?_⟩
  · intro a b
    rw [hword, liftB_phi_iff (P k.val) (B_P ⟨k.val, by omega⟩) hB [] [9] (by decide) (by decide),
      phiExt_B_P_lift_09 k a b]
    have hmod : (m.val + 0) % 9 = m.val := Nat.mod_eq_of_lt m.isLt
    simp [m, hmod]
  · simp only [Vec10.chainV, Vec10.countVec_append, hcvPm]
    simp [Vec10.countVec, Vec10.add_comm, Vec10.add_zero_left]
  · intro r hr
    exact ⟨Vec10.countVec r, check_mid_all m (by dsimp [m]; omega) _
      (ret_Pm_nine_mem (by dsimp [m]; omega) (by dsimp [m]; omega) r hr), Vec10.leV_refl _⟩

lemma isChainU10_nine_Pm (k : Fin 8) : IsChainU10 (9 :: P (k.val + 1)) := by
  let m : Fin 9 := ⟨k.val + 1, by omega⟩
  have hB : ∀ a b : Fin 10, IsFactor u10 (a :: P k.val ++ [b]) ↔ B_P ⟨k.val, by omega⟩ a b = true :=
    isFactor_P_bilat_fin8 k
  have hword : 9 :: P (k.val + 1) = [9] ++ applyPhi (P k.val) ++ [0] ++ [] := by
    simp [applyPhi_P_succ k.val (by omega)]
  have hcvPm : Vec10.countVec (P (k.val + 1)) = Vec10.vP ⟨m.val, by omega⟩ :=
    Vec10.countVec_P ⟨k.val + 1, by omega⟩
  refine ⟨0, m, 3, Vec10.add (Vec10.vP ⟨m.val, by omega⟩) (Vec10.basis 9), 0,
    fun h => by rcases h with h | h <;> exact absurd h (by decide), ?_, ?_, ?_⟩
  · intro a b
    rw [hword, liftB_phi_iff (P k.val) (B_P ⟨k.val, by omega⟩) hB [9] [] (by decide) (by decide),
      phiExt_B_P_lift_90 k a b]
    have hmod : (m.val + 0) % 9 = m.val := Nat.mod_eq_of_lt m.isLt
    simp [m, hmod]
  · simp only [Vec10.chainV, Vec10.countVec, hcvPm]
    rw [Vec10.add_comm]
  · intro r hr
    refine ⟨Vec10.countVec r, ?_, Vec10.leV_refl _⟩
    change Vec10.checkChain 0 m.val 0 _ _ 60 = true
    rw [Vec10.checkChain_symm 0 m.val]
    exact check_mid_all m (by dsimp [m]; omega) _
      (ret_nine_Pm_mem (by dsimp [m]; omega) (by dsimp [m]; omega) r hr)

lemma isChainU10_step {u : List (Fin 10)} (i0 j0 : Fin 9) (k : Fin 4) (v0 : Vec10) (t : ℕ)
    (hsym : (k = 0 ∨ k = 1) → i0 = j0)
    (hB : ∀ a b : Fin 10, IsFactor u10 (a :: u ++ [b]) ↔
      cornerB ⟨(i0.val + t) % 9, Nat.mod_lt _ (by omega)⟩
              ⟨(j0.val + t) % 9, Nat.mod_lt _ (by omega)⟩ k a b = true)
    (hcv : Vec10.countVec u = Vec10.chainV i0.val j0.val 0 v0 t)
    (hret : ∀ r : List (Fin 10), isRetWord u10 u r →
      ∃ r0 : Vec10, Vec10.checkChain i0.val j0.val 0 v0 r0 60 = true ∧
        Vec10.leV (Vec10.chainR r0 t) (Vec10.countVec r)) :
    IsChainU10 ((if (i0.val + t) % 9 = 8 then [9] else []) ++ applyPhi u ++ [0] ++
      (if (j0.val + t) % 9 = 8 then [9] else [])) := by
  let i : Fin 9 := ⟨(i0.val + t) % 9, Nat.mod_lt _ (by omega)⟩
  let j : Fin 9 := ⟨(j0.val + t) % 9, Nat.mod_lt _ (by omega)⟩
  let sx : List (Fin 10) := if i.val = 8 then [9] else []
  let py : List (Fin 10) := if j.val = 8 then [9] else []
  have hnsx : (0 : Fin 10) ∉ sx := by dsimp [sx]; split_ifs <;> decide
  have hnpy : (0 : Fin 10) ∉ py := by dsimp [py]; split_ifs <;> decide
  refine ⟨i0, j0, k, v0, t + 1, hsym, ?_, ?_, ?_⟩
  · intro a b
    rw [liftB_phi_iff u (cornerB i j k) hB sx py hnsx hnpy]
    have hstep := (phiExt_cornerB_exact i j k sx py (by dsimp [sx, phiExtCands]; split_ifs <;> simp)
      (by dsimp [py, phiExtCands]; split_ifs <;> simp)).2 a b
    rw [hstep]
    have hi' : ((i0.val + t) % 9 + 1) % 9 = (i0.val + (t + 1)) % 9 := by omega
    have hj' : ((j0.val + t) % 9 + 1) % 9 = (j0.val + (t + 1)) % 9 := by omega
    simp only [i, j, hi', hj']
  · simp only [Vec10.countVec_append, Vec10.countVec_applyPhi, hcv, Vec10.chainV, Nat.zero_add]
    have hcv_sx : Vec10.countVec sx = ⟨0,0,0,0,0,0,0,0,0, if (i0.val + t) % 9 == 8 then 1 else 0⟩ := by
      dsimp [sx, i]; by_cases h8 : (i0.val + t) % 9 = 8 <;> simp [h8, Vec10.countVec, Vec10.basis, Vec10.zero, Vec10.add]
    have hcv_py : Vec10.countVec py = ⟨0,0,0,0,0,0,0,0,0, if (j0.val + t) % 9 == 8 then 1 else 0⟩ := by
      dsimp [py, j]; by_cases h8 : (j0.val + t) % 9 = 8 <;> simp [h8, Vec10.countVec, Vec10.basis, Vec10.zero, Vec10.add]
    have hcv_0 : Vec10.countVec [0] = ⟨1,0,0,0,0,0,0,0,0,0⟩ := by
      simp [Vec10.countVec, Vec10.basis, Vec10.zero, Vec10.add]
    rw [hcv_sx, hcv_py, hcv_0]
    cases Vec10.matMul (Vec10.chainV i0.val j0.val 0 v0 t)
    simp only [Vec10.add, Vec10.bChain]
    congr 1 <;> omega
  · intro r' hr'
    obtain ⟨r, hr, hle⟩ := ret_le_of_phi_lift u sx py r' hr'
    obtain ⟨r0, hchk, hle0⟩ := hret r hr
    exact ⟨r0, hchk, Vec10.leV_trans (Vec10.matMul_mono hle0) hle⟩

lemma u10_bispecial_classify : ∀ (w : List (Fin 10)),
    IsFactor u10 w →
    (∃ a1 a2 : Fin 10, a1 ≠ a2 ∧ IsFactor u10 (a1 :: w) ∧ IsFactor u10 (a2 :: w)) →
    (∃ b1 b2 : Fin 10, b1 ≠ b2 ∧ IsFactor u10 (w ++ [b1]) ∧ IsFactor u10 (w ++ [b2])) →
    (∃ k : Fin 8, w = P k.val) ∨ IsChainU10 w := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    intro hw hL hR
    by_cases hnil : w = []
    · left; exact ⟨0, hnil⟩
    · by_cases h0 : (0 : Fin 10) ∈ w
      · obtain ⟨v, sx, py, hnsx, hnpy, hw_eq, hv_fac⟩ :=
          IsImage_zero_factor_decomp zeroDelim_phi u10_isImage_phi hw h0
        have hv_len : v.length < n := by
          have h1 := applyPhi_len_ge v
          have h2 := congrArg List.length hw_eq
          simp only [List.length_append, List.length_singleton] at h2
          change 2 * v.length ≤ (v.flatMap phi).length at h1
          omega
        have hrec_u10 : ∀ u, IsFactor u10 u → ∃ a b : Fin 10, IsFactor u10 (a :: u ++ [b]) := by
          intro u hu
          obtain ⟨R, hR⟩ := u10_uniformly_recurrent u hu
          obtain ⟨j, hj1, _, hbj⟩ := hR 1
          refine ⟨u10 (j - 1), u10 (j + u.length), j - 1, ?_⟩
          rw [List.cons_append, blockEq_cons, blockEq_append, blockEq_singleton]
          refine ⟨rfl, ?_, ?_⟩
          · rwa [show j - 1 + 1 = j by omega]
          · rw [show j - 1 + 1 + u.length = j + u.length by omega]
        have hL_bil : ∃ la1 la2 : Fin 10, la1 ≠ la2 ∧
            (∃ rb1, IsFactor u10 (la1 :: w ++ [rb1])) ∧ (∃ rb2, IsFactor u10 (la2 :: w ++ [rb2])) := by
          obtain ⟨a1, a2, h12, hf1, hf2⟩ := hL
          obtain ⟨_, rb1, h1⟩ := hrec_u10 (a1 :: w) hf1
          obtain ⟨_, rb2, h2⟩ := hrec_u10 (a2 :: w) hf2
          exact ⟨a1, a2, h12,
            ⟨rb1, IsFactor_of_append_left (show IsFactor u10 ([_] ++ (a1 :: w ++ [rb1])) from h1)⟩,
            ⟨rb2, IsFactor_of_append_left (show IsFactor u10 ([_] ++ (a2 :: w ++ [rb2])) from h2)⟩⟩
        have hR_bil : ∃ rb1 rb2 : Fin 10, rb1 ≠ rb2 ∧
            (∃ la1, IsFactor u10 (la1 :: w ++ [rb1])) ∧ (∃ la2, IsFactor u10 (la2 :: w ++ [rb2])) := by
          obtain ⟨b1, b2, h12, hf1, hf2⟩ := hR
          obtain ⟨la1, _, h1⟩ := hrec_u10 (w ++ [b1]) hf1
          obtain ⟨la2, _, h2⟩ := hrec_u10 (w ++ [b2]) hf2
          exact ⟨b1, b2, h12,
            ⟨la1, IsFactor_of_append_right (show IsFactor u10 ((la1 :: w ++ [b1]) ++ [_]) by simpa [List.append_assoc] using h1)⟩,
            ⟨la2, IsFactor_of_append_right (show IsFactor u10 ((la2 :: w ++ [b2]) ++ [_]) by simpa [List.append_assoc] using h2)⟩⟩
        obtain ⟨la1, la2, hla12, ⟨rb1, hbil1⟩, ⟨rb2, hbil2⟩⟩ := hL_bil
        obtain ⟨rb1', rb2', hrb12, ⟨la1', hbil1'⟩, ⟨la2', hbil2'⟩⟩ := hR_bil
        rw [hw_eq] at hbil1 hbil2 hbil1' hbil2'
        have hd1 := (IsImage_bilat_iff zeroDelim_phi u10_isImage_phi v sx py hnsx hnpy la1 rb1).mp
          (by simpa [List.append_assoc] using hbil1)
        have hd2 := (IsImage_bilat_iff zeroDelim_phi u10_isImage_phi v sx py hnsx hnpy la2 rb2).mp
          (by simpa [List.append_assoc] using hbil2)
        have hd1' := (IsImage_bilat_iff zeroDelim_phi u10_isImage_phi v sx py hnsx hnpy la1' rb1').mp
          (by simpa [List.append_assoc] using hbil1')
        have hd2' := (IsImage_bilat_iff zeroDelim_phi u10_isImage_phi v sx py hnsx hnpy la2' rb2').mp
          (by simpa [List.append_assoc] using hbil2')
        obtain ⟨a1, b1, hfab1, hms1, _⟩ := hd1
        obtain ⟨a2, b2, hfab2, hms2, _⟩ := hd2
        obtain ⟨a1', b1', hfab1', _, hmp1'⟩ := hd1'
        obtain ⟨a2', b2', hfab2', _, hmp2'⟩ := hd2'
        have hsx_cand : sx ∈ phiExtCands := matchSuffix_phi_mem_cands sx a1 a2 la1 la2 hms1 hms2 hla12
        have hpy_cand : py ∈ phiExtCands := matchPrefix_phi_mem_cands py b1' b2' rb1' rb2' hmp1' hmp2' hrb12
        have hvL : ∃ c1 c2 : Fin 10, c1 ≠ c2 ∧ IsFactor u10 (c1 :: v) ∧ IsFactor u10 (c2 :: v) := by
          refine ⟨a1, a2, ?_, IsFactor_of_append_right (by simpa [List.append_assoc] using hfab1),
            IsFactor_of_append_right (by simpa [List.append_assoc] using hfab2)⟩
          intro he; rw [he, hms2] at hms1; exact hla12 (Option.some.inj hms1).symm
        have hvR : ∃ d1 d2 : Fin 10, d1 ≠ d2 ∧ IsFactor u10 (v ++ [d1]) ∧ IsFactor u10 (v ++ [d2]) := by
          refine ⟨b1', b2', ?_, IsFactor_of_append_left (show IsFactor u10 ([a1'] ++ (v ++ [b1'])) from hfab1'),
            IsFactor_of_append_left (show IsFactor u10 ([a2'] ++ (v ++ [b2'])) from hfab2')⟩
          intro he; rw [he, hmp2'] at hmp1'; exact hrb12 (Option.some.inj hmp1').symm
        have hbis_lift : ∀ B : Fin 10 → Fin 10 → Bool,
            (∀ a b, IsFactor u10 (a :: v ++ [b]) ↔ B a b = true) →
            isBispecialB (liftB_phi B sx py) = true := by
          intro B hB
          have h1 := (liftB_phi_iff v B hB sx py hnsx hnpy la1 rb1).mp hbil1
          have h2 := (liftB_phi_iff v B hB sx py hnsx hnpy la2 rb2).mp hbil2
          have h3 := (liftB_phi_iff v B hB sx py hnsx hnpy la1' rb1').mp hbil1'
          have h4 := (liftB_phi_iff v B hB sx py hnsx hnpy la2' rb2').mp hbil2'
          unfold isBispecialB
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · have hsub : ({la1, la2} : Finset (Fin 10)) ⊆
                ((List.finRange 10).filter fun a => (List.finRange 10).any fun b => liftB_phi B sx py a b).toFinset := by
              intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
              simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, List.any_eq_true]
              rcases hc with rfl | rfl
              · exact ⟨rb1, h1⟩
              · exact ⟨rb2, h2⟩
            have := Finset.card_le_card hsub
            rw [Finset.card_pair hla12, List.toFinset_card_of_nodup ((List.nodup_finRange 10).filter _)] at this
            exact this
          · have hsub : ({rb1', rb2'} : Finset (Fin 10)) ⊆
                ((List.finRange 10).filter fun b => (List.finRange 10).any fun a => liftB_phi B sx py a b).toFinset := by
              intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
              simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, List.any_eq_true]
              rcases hc with rfl | rfl
              · exact ⟨la1', h3⟩
              · exact ⟨la2', h4⟩
            have := Finset.card_le_card hsub
            rw [Finset.card_pair hrb12, List.toFinset_card_of_nodup ((List.nodup_finRange 10).filter _)] at this
            exact this
        rcases ih v.length hv_len v rfl hv_fac hvL hvR with ⟨k, rfl⟩ | ⟨i0, j0, k, v0, t, hsym, hB, hcv, hret⟩
        · have hB := isFactor_P_bilat_fin8 k
          have hbis := hbis_lift (B_P ⟨k.val, by omega⟩) hB
          have hP_succ : (P k.val).flatMap phi ++ [0] = P (k.val + 1) := applyPhi_P_succ k.val (by omega)
          rcases (phiExt_B_P_exact k sx py hsx_cand hpy_cand).mp hbis with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hw' : w = P (k.val + 1) := by
              rw [hw_eq]; simp only [List.nil_append, List.append_nil, hP_succ]
            rw [hw']
            by_cases hk7 : k.val < 7
            · left; exact ⟨⟨k.val + 1, by omega⟩, rfl⟩
            · have : k.val + 1 = 8 := by omega
              rw [this]; right; exact isChainU10_P8
          · have hw' : w = P (k.val + 1) ++ [9] := by
              rw [hw_eq]; simp only [List.nil_append, hP_succ]
            rw [hw']; right; exact isChainU10_Pm_nine k
          · have hw' : w = 9 :: P (k.val + 1) := by
              rw [hw_eq, List.append_nil, List.append_assoc, hP_succ]; rfl
            rw [hw']; right; exact isChainU10_nine_Pm k
        · let i : Fin 9 := ⟨(i0.val + t) % 9, Nat.mod_lt _ (by omega)⟩
          let j : Fin 9 := ⟨(j0.val + t) % 9, Nat.mod_lt _ (by omega)⟩
          have hbis := hbis_lift (cornerB i j k) hB
          obtain ⟨rfl, rfl⟩ := (phiExt_cornerB_exact i j k sx py hsx_cand hpy_cand).1.mp hbis
          rw [hw_eq]
          right; exact isChainU10_step i0 j0 k v0 t hsym hB hcv hret
      · right
        rw [u10_bispecial_no_zero w hw hnil h0 hL hR]
        exact isChainU10_nine

/-! ### Mask soundness and bilateral / repetition bounds on `z` -/

lemma checkBilatMask_sound (E : Fin 5 → Fin 5 → Prop) [∀ a b, Decidable (E a b)]
    (mask : Nat) (isPal : Bool)
    (hmask : ∀ a b : Fin 5, E a b ↔ mask.testBit (a.val * 5 + b.val) = true)
    (hchk : checkBilatMask mask isPal = true) :
    ((Finset.univ.filter fun ab : Fin 5 × Fin 5 => E ab.1 ab.2).card : ℤ) -
      (Finset.univ.filter fun a : Fin 5 => ∃ b, E a b).card -
      (Finset.univ.filter fun b : Fin 5 => ∃ a, E a b).card + 1 =
      if isPal = true then ((Finset.univ.filter fun a : Fin 5 => E a a).card : ℤ) - 1 else 0 := by
  classical
  have hE : (Finset.univ.filter fun ab : Fin 5 × Fin 5 => E ab.1 ab.2).card =
      ((List.finRange 5).flatMap fun a => (List.finRange 5).filter fun b => mask.testBit (a.val * 5 + b.val)).length := by
    have hcard_row : ∀ a : Fin 5,
        (Finset.univ.filter fun b : Fin 5 => E a b).card =
        ((List.finRange 5).filter fun b => mask.testBit (a.val * 5 + b.val)).length := by
      intro a
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
      congr 1; ext b; simp [hmask]
    have hprod : (Finset.univ.filter fun ab : Fin 5 × Fin 5 => E ab.1 ab.2).card =
        ∑ a : Fin 5, (Finset.univ.filter fun b : Fin 5 => E a b).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun ab _ => ⟨ab.1, ab.2⟩) ?_ ?_ ?_
      · intro ab hab; simp at hab ⊢; exact hab
      · intro ab1 _ ab2 _ h; cases ab1; cases ab2; simp at h; exact Prod.ext h.1 h.2
      · intro s hs; simp at hs; exact ⟨(s.1, s.2), by simp [hs], rfl⟩
    rw [hprod, List.length_flatMap]
    have hsum : (∑ a : Fin 5, (Finset.univ.filter fun b : Fin 5 => E a b).card) =
        ((List.finRange 5).map fun a => ((List.finRange 5).filter fun b => mask.testBit (a.val * 5 + b.val)).length).sum := by
      rw [← Fin.sum_univ_def (fun a : Fin 5 => ((List.finRange 5).filter fun b => mask.testBit (a.val * 5 + b.val)).length)]
      exact Finset.sum_congr rfl fun a _ => hcard_row a
    simpa [List.map_map] using hsum
  have hL : (Finset.univ.filter fun a : Fin 5 => ∃ b, E a b).card =
      ((List.finRange 5).filter fun a => (List.finRange 5).any fun b => mask.testBit (a.val * 5 + b.val)).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
    congr 1; ext a; simp [hmask]
  have hR : (Finset.univ.filter fun b : Fin 5 => ∃ a, E a b).card =
      ((List.finRange 5).filter fun b => (List.finRange 5).any fun a => mask.testBit (a.val * 5 + b.val)).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
    congr 1; ext b; simp [hmask]
  have hD : (Finset.univ.filter fun a : Fin 5 => E a a).card =
      ((List.finRange 5).filter fun a => mask.testBit (a.val * 5 + a.val)).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
    congr 1; ext a; simp [hmask]
  rw [hE, hL, hR, hD]
  unfold checkBilatMask at hchk
  cases isPal <;> simp at hchk ⊢ <;> exact hchk

lemma eq_lcs_of_matchSuffix_ne_gen (a1 a2 : Fin 10) (sx : List (Fin 5)) (la1 la2 : Fin 5)
    (h1 : matchSuffixGen sx (pi a1) = some la1)
    (h2 : matchSuffixGen sx (pi a2) = some la2)
    (hne : la1 ≠ la2) :
    sx = lcs (pi a1) (pi a2) := by
  have haux : ∀ (u v : List (Fin 5)) (t : List (Fin 5)) (c1 c2 : Fin 5),
      t.length < u.length → t.length < v.length →
      t <+: u → t <+: v →
      u[t.length]? = some c1 → v[t.length]? = some c2 → c1 ≠ c2 →
      t = lcsAux u v := by
    intro u v t c1 c2
    induction t generalizing u v with
    | nil =>
      intro hu hv _ _ h1' h2' hne'
      cases u with
      | nil => simp at hu
      | cons x xs =>
        cases v with
        | nil => simp at hv
        | cons y ys =>
          simp only [List.length_nil, List.getElem?_cons_zero, Option.some.injEq] at h1' h2'
          have : x ≠ y := by rwa [← h1', ← h2'] at hne'
          simp [lcsAux, this]
    | cons d ds ih =>
      intro hu hv hpu hpv h1' h2' hne'
      cases u with
      | nil => simp at hu
      | cons x xs =>
        cases v with
        | nil => simp at hv
        | cons y ys =>
          have hdx : d = x := by rcases hpu with ⟨r, hr⟩; simpa using congrArg List.head? hr
          have hdy : d = y := by rcases hpv with ⟨r, hr⟩; simpa using congrArg List.head? hr
          have hxy : x = y := hdx.symm.trans hdy
          subst hxy; subst hdx
          have hp1 : ds <+: xs := by rcases hpu with ⟨r, hr⟩; exact ⟨r, by simpa using hr⟩
          have hp2 : ds <+: ys := by rcases hpv with ⟨r, hr⟩; exact ⟨r, by simpa using hr⟩
          simp only [List.length_cons, List.getElem?_cons_succ] at hu hv h1' h2'
          simp only [lcsAux, ↓reduceIte, List.cons.injEq, true_and]
          exact ih xs ys (by omega) (by omega) hp1 hp2 h1' h2' hne'
  obtain ⟨p1, hp1⟩ := (matchSuffixGen_eq_some_iff sx (pi a1) la1).mp h1
  obtain ⟨p2, hp2⟩ := (matchSuffixGen_eq_some_iff sx (pi a2) la2).mp h2
  have hl1 : sx.length < (pi a1).length := by
    have := congrArg List.length hp1; simp only [List.length_append, List.length_singleton] at this; omega
  have hl2 : sx.length < (pi a2).length := by
    have := congrArg List.length hp2; simp only [List.length_append, List.length_singleton] at this; omega
  have hpr1 : sx.reverse <+: (pi a1).reverse :=
    ⟨la1 :: p1.reverse, by
      have := congrArg List.reverse hp1
      rw [List.reverse_append, List.reverse_append, List.reverse_singleton] at this
      simpa only [List.singleton_append] using this.symm⟩
  have hpr2 : sx.reverse <+: (pi a2).reverse :=
    ⟨la2 :: p2.reverse, by
      have := congrArg List.reverse hp2
      rw [List.reverse_append, List.reverse_append, List.reverse_singleton] at this
      simpa only [List.singleton_append] using this.symm⟩
  have hget1 : (pi a1).reverse[sx.reverse.length]? = some la1 := by
    have := congrArg List.reverse hp1
    rw [List.reverse_append, List.reverse_append, List.reverse_singleton] at this
    rw [this, List.getElem?_append_right le_rfl]; simp
  have hget2 : (pi a2).reverse[sx.reverse.length]? = some la2 := by
    have := congrArg List.reverse hp2
    rw [List.reverse_append, List.reverse_append, List.reverse_singleton] at this
    rw [this, List.getElem?_append_right le_rfl]; simp
  have hrev := haux (pi a1).reverse (pi a2).reverse sx.reverse la1 la2
    (by simp [hl1]) (by simp [hl2]) hpr1 hpr2 hget1 hget2 hne
  unfold lcs
  have := congrArg List.reverse hrev
  simpa using this

lemma matchPrefix_pi_eq_matchSuffix_rev (b : Fin 10) (py : List (Fin 5)) (rb : Fin 5) :
    matchPrefixGen py ((pi b).tail ++ [0]) = some rb ↔ matchSuffixGen py.reverse (pi b) = some rb := by
  rw [matchPrefixGen_eq_some_iff, matchSuffixGen_eq_some_iff, ← pi_reverse_eq_tail_zero b]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q.reverse, ?_⟩
    have := congrArg List.reverse hq
    simpa only [List.reverse_reverse, List.reverse_append, List.reverse_singleton, List.append_assoc] using this
  · rintro ⟨p, hp⟩
    refine ⟨p.reverse, ?_⟩
    have := congrArg List.reverse hp
    simpa only [List.reverse_reverse, List.reverse_append, List.reverse_singleton, List.append_assoc] using this

lemma foldl_or_bit_testBit {α : Type*} (l : List α) (f : α → Nat) (init : Nat) (k : Nat) :
    (l.foldl (fun acc x => acc ||| f x) init).testBit k =
      (init.testBit k || l.any (fun x => (f x).testBit k)) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.any_cons, ih, Nat.testBit_or, Bool.or_assoc]

lemma liftMaskP_testBit (k : Fin 10) (x y : List (Fin 5)) (la rb : Fin 5) :
    (liftMaskP k x y).testBit (la.val * 5 + rb.val) = true ↔
      ∃ a b : Fin 10, B_P k a b = true ∧
        matchSuffixGen x (pi a) = some la ∧
        matchPrefixGen y ((pi b).tail ++ [0]) = some rb := by
  have hstep_inner : ∀ (acc : Nat) (a : Fin 10) (la' : Fin 5) (bs : List (Fin 10)),
      ((bs.foldl (fun acc2 b =>
        if B_P k a b then
          match matchPrefix y ((pi b).tail ++ [0]) with
          | none => acc2
          | some rb' => acc2 ||| (1 <<< (la'.val * 5 + rb'.val))
        else acc2) acc).testBit (la.val * 5 + rb.val) = true) ↔
      (acc.testBit (la.val * 5 + rb.val) = true ∨
        ∃ b ∈ bs, B_P k a b = true ∧ la' = la ∧ matchPrefixGen y ((pi b).tail ++ [0]) = some rb) := by
    intro acc a la' bs
    induction bs generalizing acc with
    | nil => simp
    | cons b bs ih =>
      simp only [List.foldl_cons, ih, List.mem_cons]
      by_cases hB : B_P k a b = true
      · simp only [hB, ↓reduceIte]
        cases hp : matchPrefix y ((pi b).tail ++ [0]) with
        | none =>
          constructor
          · rintro (h | ⟨b', hb', h1, h2, h3⟩)
            · left; exact h
            · right; exact ⟨b', Or.inr hb', h1, h2, h3⟩
          · rintro (h | ⟨b', rfl | hb', h1, h2, h3⟩)
            · left; exact h
            · exfalso; change matchPrefix y ((pi b').tail ++ [0]) = some rb at h3; rw [hp] at h3; simp at h3
            · right; exact ⟨b', hb', h1, h2, h3⟩
        | some rb' =>
          simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, ge_iff_le]
          have hbit : (la'.val * 5 + rb'.val ≤ la.val * 5 + rb.val ∧
              Nat.testBit 1 (la.val * 5 + rb.val - (la'.val * 5 + rb'.val)) = true) ↔
              (la' = la ∧ rb' = rb) := by
            have h1 : ∀ n : ℕ, Nat.testBit 1 n = true ↔ n = 0 := by
              intro n; cases n with
              | zero => simp
              | succ n => simp [Nat.testBit_succ]
            rw [h1]
            constructor
            · rintro ⟨hle, hsub⟩
              have heq : la'.val * 5 + rb'.val = la.val * 5 + rb.val := by omega
              exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            · rintro ⟨rfl, rfl⟩; exact ⟨le_rfl, Nat.sub_self _⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, hbit]
          constructor
          · rintro ((h | ⟨rfl, rfl⟩) | ⟨b', hb', h1, h2, h3⟩)
            · left; exact h
            · right; exact ⟨b, Or.inl rfl, hB, rfl, hp⟩
            · right; exact ⟨b', Or.inr hb', h1, h2, h3⟩
          · rintro (h | ⟨b', rfl | hb', h1, rfl, h3⟩)
            · left; left; exact h
            · left; right
              change matchPrefix y ((pi b').tail ++ [0]) = some rb at h3
              rw [hp] at h3; exact ⟨rfl, Option.some.inj h3⟩
            · right; exact ⟨b', hb', h1, rfl, h3⟩
      · simp only [hB, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro (h | ⟨b', hb', h1, h2, h3⟩)
          · left; exact h
          · right; exact ⟨b', Or.inr hb', h1, h2, h3⟩
        · rintro (h | ⟨b', rfl | hb', h1, h2, h3⟩)
          · left; exact h
          · exact absurd h1 hB
          · right; exact ⟨b', hb', h1, h2, h3⟩
  have hstep_outer : ∀ (acc : Nat) (as : List (Fin 10)),
      ((as.foldl (fun acc a =>
        match matchSuffix x (pi a) with
        | none => acc
        | some la' =>
          (List.finRange 10).foldl (fun acc2 b =>
            if B_P k a b then
              match matchPrefix y ((pi b).tail ++ [0]) with
              | none => acc2
              | some rb' => acc2 ||| (1 <<< (la'.val * 5 + rb'.val))
            else acc2) acc) acc).testBit (la.val * 5 + rb.val) = true) ↔
      (acc.testBit (la.val * 5 + rb.val) = true ∨
        ∃ a ∈ as, ∃ b : Fin 10, B_P k a b = true ∧
          matchSuffixGen x (pi a) = some la ∧ matchPrefixGen y ((pi b).tail ++ [0]) = some rb) := by
    intro acc as
    induction as generalizing acc with
    | nil => simp
    | cons a as ih =>
      simp only [List.foldl_cons, ih, List.mem_cons]
      cases hs : matchSuffix x (pi a) with
      | none =>
        constructor
        · rintro (h | ⟨a', ha', b, h1, h2, h3⟩)
          · left; exact h
          · right; exact ⟨a', Or.inr ha', b, h1, h2, h3⟩
        · rintro (h | ⟨a', rfl | ha', b, h1, h2, h3⟩)
          · left; exact h
          · exfalso; change matchSuffix x (pi a') = some la at h2; rw [hs] at h2; simp at h2
          · right; exact ⟨a', ha', b, h1, h2, h3⟩
      | some la' =>
        simp only [hstep_inner, List.mem_finRange, true_and]
        constructor
        · rintro ((h | ⟨b, h1, rfl, h3⟩) | ⟨a', ha', b, h1, h2, h3⟩)
          · left; exact h
          · right; exact ⟨a, Or.inl rfl, b, h1, hs, h3⟩
          · right; exact ⟨a', Or.inr ha', b, h1, h2, h3⟩
        · rintro (h | ⟨a', rfl | ha', b, h1, h2, h3⟩)
          · left; left; exact h
          · left; right
            change matchSuffix x (pi a') = some la at h2
            rw [hs] at h2
            exact ⟨b, h1, Option.some.inj h2, h3⟩
          · right; exact ⟨a', ha', b, h1, h2, h3⟩
  unfold liftMaskP
  rw [hstep_outer 0 (List.finRange 10)]
  simp

lemma check_liftsP_all (k : Fin 8) : checkLiftsP ⟨k.val, by omega⟩ = true := by
  fin_cases k
  · exact check_liftsP_0
  · exact check_liftsP_1
  · exact check_liftsP_2
  · exact check_liftsP_3
  · exact check_liftsP_4
  · exact check_liftsP_5
  · exact check_liftsP_6
  · exact check_liftsP_7

lemma lsWord_injective : Function.Injective lsWord := by decide
lemma lsWord_no_zero : ∀ i : Fin 8, (0 : Fin 5) ∉ lsWord i := by decide
lemma lsWord_len_le_24 : ∀ i : Fin 8, (lsWord i).length ≤ 24 := by decide

lemma not_isFactor_u10_101 : ¬ IsFactor u10 [1, 0, 1] := by
  intro h
  have h1 := (IsImage_bilat_iff zeroDelim_phi u10_isImage_phi [] [] [] (by decide) (by decide) 1 1).mp
    (by simpa using h)
  obtain ⟨a, b, hfab, hs, hp⟩ := h1
  have ha : a = 0 := by fin_cases a <;> simp [matchSuffixGen, phi] at hs ⊢
  have hb : b = 0 := by fin_cases b <;> simp [matchPrefixGen, phi] at hp ⊢
  subst ha; subst hb
  have := (isFactor_two_u10_iff 0 0).mp hfab
  simp [inS] at this

lemma u10_all_letters (c : Fin 10) : IsFactor u10 [c] := by
  have hW9 := u10_has_W 9
  have hmem : c ∈ W 9 := by
    by_cases h9 : c = 9
    · subst h9; simp [W]
    · simp only [W, List.mem_cons]; right
      have hlt : c.val < 9 := by omega
      have hsub : ∀ k : ℕ, k ≤ 9 → ∀ x : Fin 10, x.val < k → x ∈ P k := by
        intro k hk; induction k with
        | zero => intro x hx; omega
        | succ k ih =>
          intro x hx
          have hk10 : k < 10 := by omega
          simp only [P, hk10, ↓reduceDIte, List.mem_append, List.mem_singleton]
          by_cases hxk : x.val = k
          · left; right; exact Fin.ext hxk
          · left; left; exact ih (by omega) x (by omega)
      exact hsub 9 le_rfl c hlt
  obtain ⟨t, ht, htc⟩ := List.mem_iff_getElem.mp hmem
  exact IsFactor_of_infix ⟨(W 9).take t, (W 9).drop (t + 1), by
    rw [← htc, List.take_append_getElem ht, List.take_append_drop]⟩ hW9

lemma paddedPi_eq (c : Fin 10) : paddedPi c = pi c ++ [0] := by fin_cases c <;> decide
lemma paddedPi_length (c : Fin 10) : (paddedPi c).length = (pi c).length + 1 := by fin_cases c <;> decide
lemma pi_tail_append_zero_length (c : Fin 10) : ((pi c).tail ++ [0]).length = (pi c).length := by fin_cases c <;> decide

lemma z_blockEq_paddedPi (k : ℕ) : blockEq z (prefixLen pi u10 k) (paddedPi (u10 k)) := by
  intro t ht
  have hlen : (paddedPi (u10 k)).length = (pi (u10 k)).length + 1 := paddedPi_length (u10 k)
  have hpi : paddedPi (u10 k) = pi (u10 k) ++ [0] := paddedPi_eq (u10 k)
  have hget_eq : ∀ {l1 l2 : List (Fin 5)} (h : l1 = l2) (n : ℕ) (h1 : n < l1.length),
      l1[n]'h1 = l2[n]'(h ▸ h1) := by rintro l _ rfl _ _; rfl
  by_cases hlt : t < (pi (u10 k)).length
  · have hz := z_isImage_pi k t hlt
    rw [hz, hget_eq hpi t ht, List.getElem_append_left hlt]
  · have hte : t = (pi (u10 k)).length := by omega
    subst hte
    have hz : z (prefixLen pi u10 k + (pi (u10 k)).length) = 0 := by
      rw [show prefixLen pi u10 k + (pi (u10 k)).length = prefixLen pi u10 (k + 1) from rfl]
      exact (IsImage_eq_zero_iff zeroDelim_pi z_isImage_pi _).mpr ⟨k + 1, rfl⟩
    rw [hz, hget_eq hpi _ ht, List.getElem_append_right le_rfl]; simp

open Classical in
lemma liftsP_sound (k : Fin 8) (sx py : List (Fin 5))
    (hnsx : (0 : Fin 5) ∉ sx) (hnpy : (0 : Fin 5) ∉ py)
    (hL : 2 ≤ (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: (sx ++ applyPi (P k.val) ++ [0] ++ py))).card)
    (hR : 2 ≤ (Finset.univ.filter fun b : Fin 5 => IsFactor z ((sx ++ applyPi (P k.val) ++ [0] ++ py) ++ [b])).card) :
    let w := sx ++ applyPi (P k.val) ++ [0] ++ py
    (((Finset.univ.filter fun ab : Fin 5 × Fin 5 => IsFactor z (ab.1 :: w ++ [ab.2])).card : ℤ) -
      (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: w)).card -
      (Finset.univ.filter fun b : Fin 5 => IsFactor z (w ++ [b])).card + 1 =
      if w.reverse = w then ((Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: w ++ [a])).card : ℤ) - 1 else 0) ∧
    (∀ p : ℕ, 1 ≤ p → p < w.length →
      (∃ pos : ℕ, blockEq z pos w ∧ blockEq z (pos + p) w) → 17 * w.length ≤ 18 * p) := by
  classical
  dsimp only
  set w := sx ++ applyPi (P k.val) ++ [0] ++ py
  have hB : ∀ a b : Fin 10, IsFactor u10 (a :: P k.val ++ [b]) ↔ B_P ⟨k.val, by omega⟩ a b = true :=
    isFactor_P_bilat_fin8 k
  have hE_iff : ∀ la rb : Fin 5, IsFactor z (la :: w ++ [rb]) ↔
      (liftMaskP ⟨k.val, by omega⟩ sx py).testBit (la.val * 5 + rb.val) = true := by
    intro la rb
    rw [show la :: w ++ [rb] = la :: (sx ++ (P k.val).flatMap pi ++ [0] ++ py ++ [rb]) by
      simp [w, applyPi, List.append_assoc]]
    rw [IsImage_bilat_iff zeroDelim_pi z_isImage_pi (P k.val) sx py hnsx hnpy la rb,
      liftMaskP_testBit]
    constructor
    · rintro ⟨a, b, hfac, hs, hp⟩
      exact ⟨a, b, (hB a b).mp (by simpa [List.append_assoc] using hfac), hs, hp⟩
    · rintro ⟨a, b, hbab, hs, hp⟩
      exact ⟨a, b, by simpa [List.append_assoc] using (hB a b).mpr hbab, hs, hp⟩
  have hrec_z : ∀ u, IsFactor z u → ∃ a b : Fin 5, IsFactor z (a :: u ++ [b]) := by
    intro u hu
    obtain ⟨R, hR⟩ := z_uniformly_recurrent u hu
    obtain ⟨j, hj1, _, hbj⟩ := hR 1
    refine ⟨z (j - 1), z (j + u.length), j - 1, ?_⟩
    rw [List.cons_append, blockEq_cons, blockEq_append, blockEq_singleton]
    exact ⟨rfl, by rwa [show j - 1 + 1 = j by omega], by rw [show j - 1 + 1 + u.length = j + u.length by omega]⟩
  have hL_eq : (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: w)) =
      (Finset.univ.filter fun a : Fin 5 => ∃ b, IsFactor z (a :: w ++ [b])) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; obtain ⟨_, b, hb⟩ := hrec_z (a :: w) h
      exact ⟨b, IsFactor_of_append_left (show IsFactor z ([_] ++ (a :: w ++ [b])) from hb)⟩
    · rintro ⟨b, hb⟩; exact IsFactor_of_append_right hb
  have hR_eq : (Finset.univ.filter fun b : Fin 5 => IsFactor z (w ++ [b])) =
      (Finset.univ.filter fun b : Fin 5 => ∃ a, IsFactor z (a :: w ++ [b])) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; obtain ⟨a, _, ha⟩ := hrec_z (w ++ [b]) h
      exact ⟨a, IsFactor_of_append_right (show IsFactor z ((a :: w ++ [b]) ++ [_]) by simpa [List.append_assoc] using ha)⟩
    · rintro ⟨a, ha⟩; exact IsFactor_of_append_left (show IsFactor z ([a] ++ (w ++ [b])) from ha)
  obtain ⟨la1, hla1, la2, hla2, hla12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: w)).card)
  rw [hL_eq] at hla1 hla2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hla1 hla2
  obtain ⟨rb1, hbil1⟩ := hla1; obtain ⟨rb2, hbil2⟩ := hla2
  obtain ⟨a1, b1, _, hms1, _⟩ := (liftMaskP_testBit _ _ _ _ _).mp ((hE_iff la1 rb1).mp hbil1)
  obtain ⟨a2, b2, _, hms2, _⟩ := (liftMaskP_testBit _ _ _ _ _).mp ((hE_iff la2 rb2).mp hbil2)
  have ha12 : a1 ≠ a2 := fun he => by rw [he, hms2] at hms1; exact hla12 (Option.some.inj hms1).symm
  have hsx_lcs : sx = lcs (pi a1) (pi a2) := eq_lcs_of_matchSuffix_ne_gen a1 a2 sx la1 la2 hms1 hms2 hla12
  obtain ⟨i, hi_eq⟩ := lcs_pi_mem_lsWord a1 a2 ha12
  have hsx_eq : sx = lsWord i := hsx_lcs.trans hi_eq
  obtain ⟨rb1', hrb1', rb2', hrb2', hrb12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun b : Fin 5 => IsFactor z (w ++ [b])).card)
  rw [hR_eq] at hrb1' hrb2'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrb1' hrb2'
  obtain ⟨la1', hbil1'⟩ := hrb1'; obtain ⟨la2', hbil2'⟩ := hrb2'
  obtain ⟨a1', b1', _, _, hmp1'⟩ := (liftMaskP_testBit _ _ _ _ _).mp ((hE_iff la1' rb1').mp hbil1')
  obtain ⟨a2', b2', _, _, hmp2'⟩ := (liftMaskP_testBit _ _ _ _ _).mp ((hE_iff la2' rb2').mp hbil2')
  have hb12 : b1' ≠ b2' := fun he => by rw [he, hmp2'] at hmp1'; exact hrb12 (Option.some.inj hmp1').symm
  have hpy_lcs : py.reverse = lcs (pi b1') (pi b2') :=
    eq_lcs_of_matchSuffix_ne_gen b1' b2' py.reverse rb1' rb2'
      ((matchPrefix_pi_eq_matchSuffix_rev b1' py rb1').mp hmp1')
      ((matchPrefix_pi_eq_matchSuffix_rev b2' py rb2').mp hmp2') hrb12
  obtain ⟨j, hj_eq⟩ := lcs_pi_mem_lsWord b1' b2' hb12
  have hpy_eq : py = (lsWord j).reverse := by
    have := congrArg List.reverse (hpy_lcs.trans hj_eq); simpa using this
  have hchk_all := check_liftsP_all k
  unfold checkLiftsP at hchk_all
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hchk_all
  have hchk_ij := hchk_all i j
  have hbis_mask : isBispecialMask (liftMaskP ⟨k.val, by omega⟩ (lsWord i) (lsWord j).reverse) = true := by
    unfold isBispecialMask
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hL_len : ((List.finRange 5).filter fun a => (List.finRange 5).any fun b =>
        (liftMaskP ⟨k.val, by omega⟩ (lsWord i) (lsWord j).reverse).testBit (a.val * 5 + b.val)).length =
        (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: w)).card := by
      rw [hL_eq, ← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
      congr 1; ext a
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        List.any_eq_true, Finset.mem_filter, Finset.mem_univ, hE_iff, hsx_eq, hpy_eq]
    have hR_len : ((List.finRange 5).filter fun b => (List.finRange 5).any fun a =>
        (liftMaskP ⟨k.val, by omega⟩ (lsWord i) (lsWord j).reverse).testBit (a.val * 5 + b.val)).length =
        (Finset.univ.filter fun b : Fin 5 => IsFactor z (w ++ [b])).card := by
      rw [hR_eq, ← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
      congr 1; ext b
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        List.any_eq_true, Finset.mem_filter, Finset.mem_univ, hE_iff, hsx_eq, hpy_eq]
    rw [hL_len, hR_len]; exact ⟨hL, hR⟩
  rw [if_pos hbis_mask] at hchk_ij
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hchk_ij
  have hpal_iff : w.reverse = w ↔ i = j := by
    have hrev_w : w.reverse = lsWord j ++ applyPi (P k.val) ++ [0] ++ (lsWord i).reverse := by
      dsimp only [w]
      rw [hsx_eq, hpy_eq]
      have hmid : (applyPi (P k.val) ++ [0]).reverse = applyPi (P k.val) ++ [0] := by
        rw [applyPi_append_zero_rev, P_pal]
      calc (lsWord i ++ applyPi (P k.val) ++ [0] ++ (lsWord j).reverse).reverse
          = (lsWord j).reverse.reverse ++ (applyPi (P k.val) ++ [0]).reverse ++ (lsWord i).reverse := by
            simp [List.append_assoc]
        _ = lsWord j ++ applyPi (P k.val) ++ [0] ++ (lsWord i).reverse := by
            rw [List.reverse_reverse, hmid]; simp [List.append_assoc]
    constructor
    · intro hrev
      have heq_w : lsWord j ++ (applyPi (P k.val) ++ [0] ++ (lsWord i).reverse) =
          lsWord i ++ (applyPi (P k.val) ++ [0] ++ (lsWord j).reverse) := by
        simpa [w, hsx_eq, hpy_eq, List.append_assoc] using hrev_w.symm.trans hrev
      have hhead0 : ∀ u : List (Fin 5), (applyPi (P k.val) ++ [0] ++ u)[0]? = some 0 := by
        intro u
        cases hp : P k.val with
        | nil => simp [applyPi]
        | cons c r =>
          rw [applyPi, List.flatMap_cons, List.append_assoc, List.append_assoc, pi_cons_tail c]
          simp only [List.cons_append, List.getElem?_cons_zero]
      have hlen_eq : (lsWord j).length = (lsWord i).length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := congrArg (fun l : List (Fin 5) => l[(lsWord j).length]?) heq_w
          rw [List.getElem?_append_right le_rfl, Nat.sub_self, hhead0,
            List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at h1
          exact lsWord_no_zero i (Option.some.inj h1 ▸ List.mem_iff_getElem.mpr ⟨_, hlt, rfl⟩)
        · have h1 := congrArg (fun l : List (Fin 5) => l[(lsWord i).length]?) heq_w
          rw [List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt,
            List.getElem?_append_right le_rfl, Nat.sub_self, hhead0] at h1
          exact lsWord_no_zero j ((Option.some.inj h1).symm ▸ List.mem_iff_getElem.mpr ⟨_, hgt, rfl⟩)
      exact (lsWord_injective (by
        have := congrArg (List.take (lsWord i).length) heq_w
        simpa [hlen_eq] using this)).symm
    · rintro rfl; rw [hrev_w]; simp [w, hsx_eq, hpy_eq]
  constructor
  · rw [hL_eq, hR_eq]
    have hbm := checkBilatMask_sound (fun a b => IsFactor z (a :: w ++ [b]))
      (liftMaskP ⟨k.val, by omega⟩ sx py) (i == j) hE_iff (by simpa [hsx_eq, hpy_eq] using hchk_ij.1)
    convert hbm using 2
    simp [hpal_iff]
  · intro p hp hp_lt ⟨pos, hpos1, hpos2⟩
    obtain ⟨q1, hq1, hP1⟩ := IsImage_zero_occ_decode zeroDelim_pi z_isImage_pi (P k.val) sx py pos hpos1
    obtain ⟨q2, hq2, hP2⟩ := IsImage_zero_occ_decode zeroDelim_pi z_isImage_pi (P k.val) sx py (pos + p) hpos2
    have hq12 : q1 < q2 := by
      by_contra hge; push Not at hge
      have : prefixLen pi u10 q2 ≤ prefixLen pi u10 q1 := by
        by_cases he : q1 = q2
        · subst he; exact le_rfl
        · exact le_of_lt (prefixLen_strictMono zeroDelim_pi.pos u10 (by omega))
      omega
    have hp_eq : p = (applyPi (slice u10 q1 (q2 - q1))).length := by
      have := IsImage_flatMap_len (θ := pi) (x := u10) q1 (q2 - q1)
      rw [show q1 + (q2 - q1) = q2 by omega] at this
      change ((slice u10 q1 (q2 - q1)).flatMap pi).length = _ at this
      change p = ((slice u10 q1 (q2 - q1)).flatMap pi).length
      omega
    have hge_len : q1 + (P k.val).length + 1 ≤ q2 := by
      by_cases hk0 : k.val = 0
      · simp [hk0, P]; omega
      · by_contra hlt; push Not at hlt
        let b := u10 (q1 + (P k.val).length)
        have hrec_u : ∃ a : Fin 10, IsFactor u10 (a :: P k.val ++ [b]) := by
          have hf : IsFactor u10 (P k.val ++ [b]) := ⟨q1, blockEq_append.mpr ⟨hP1, blockEq_singleton.mpr rfl⟩⟩
          obtain ⟨R, hRu⟩ := u10_uniformly_recurrent (P k.val ++ [b]) hf
          obtain ⟨t, ht1, _, hbt⟩ := hRu 1
          exact ⟨u10 (t - 1), t - 1, blockEq_cons.mpr ⟨rfl, by rwa [show t - 1 + 1 = t by omega]⟩⟩
        obtain ⟨a, ha⟩ := hrec_u
        have hkb : k.val ≤ b.val := by
          have := (hB a b).mp ha
          simp only [B_P, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
          rcases this with (⟨_, h⟩ | ⟨hb, _⟩) | ⟨_, hb⟩
          · omega
          · rw [hb]
          · rw [hb]; simp; omega
        have hb_in : b ∈ P k.val := by
          have h1 := hP2 (q1 + (P k.val).length - q2) (by omega)
          rw [show q2 + (q1 + (P k.val).length - q2) = q1 + (P k.val).length by omega] at h1
          exact List.mem_iff_getElem.mpr ⟨_, by omega, h1.symm⟩
        exact P_mem_lt_false (by omega) hkb hb_in
    let b := u10 (q1 + (P k.val).length)
    let d := u10 (q2 - 1)
    have hpy_sub : py.length < (pi b).length ∧ py.isPrefixOf ((pi b).tail ++ [0]) = true := by
      have h1 := blockEq_append.mp (show blockEq z pos ((sx ++ applyPi (P k.val) ++ [0]) ++ py) by
        simpa [w, List.append_assoc] using hpos1)
      have hidx_b : pos + (sx ++ applyPi (P k.val) ++ [0]).length = prefixLen pi u10 (q1 + (P k.val).length) + 1 := by
        have hfl := IsImage_flatMap_len (θ := pi) (x := u10) q1 (P k.val).length
        rw [slice_eq_of_blockEq hP1] at hfl
        have hple : prefixLen pi u10 q1 ≤ prefixLen pi u10 (q1 + (P k.val).length) := by
          by_cases h0 : (P k.val).length = 0
          · simp [h0]
          · exact le_of_lt (prefixLen_strictMono zeroDelim_pi.pos u10 (by omega))
        simp only [List.length_append, List.length_singleton, applyPi]
        omega
      have hpy_blk : blockEq z (prefixLen pi u10 (q1 + (P k.val).length) + 1) py := by
        rw [← hidx_b]; exact h1.2
      have hpad : blockEq z (prefixLen pi u10 (q1 + (P k.val).length)) (paddedPi b) :=
        z_blockEq_paddedPi (q1 + (P k.val).length)
      have hpy_lt : py.length < (pi b).length := by
        by_contra hge; push Not at hge
        have h0 := hpy_blk ((pi b).length - 1) (by have := pi_len_ge_one b; omega)
        have h0_eq : z (prefixLen pi u10 (q1 + (P k.val).length) + (pi b).length) = 0 := by
          rw [show prefixLen pi u10 (q1 + (P k.val).length) + (pi b).length =
            prefixLen pi u10 (q1 + (P k.val).length + 1) from rfl]
          exact (IsImage_eq_zero_iff zeroDelim_pi z_isImage_pi _).mpr ⟨q1 + (P k.val).length + 1, rfl⟩
        rw [show prefixLen pi u10 (q1 + (P k.val).length) + 1 + ((pi b).length - 1) =
          prefixLen pi u10 (q1 + (P k.val).length) + (pi b).length by have := pi_len_ge_one b; omega, h0_eq] at h0
        exact hnpy (h0 ▸ List.mem_iff_getElem.mpr ⟨_, by have := pi_len_ge_one b; omega, rfl⟩)
      refine ⟨hpy_lt, List.isPrefixOf_iff_prefix.mpr ⟨((pi b).tail ++ [0]).drop py.length, ?_⟩⟩
      have hlen_t : ((pi b).tail ++ [0]).length = (pi b).length := pi_tail_append_zero_length b
      apply List.ext_getElem (by simp [hlen_t]; omega)
      intro t h1 h2
      by_cases ht : t < py.length
      · rw [List.getElem_append_left ht]
        have hz1 := hpy_blk t ht
        have hz2 := hpad (t + 1) (by rw [paddedPi_length]; omega)
        rw [show prefixLen pi u10 (q1 + (P k.val).length) + 1 + t =
          prefixLen pi u10 (q1 + (P k.val).length) + (t + 1) by omega] at hz1
        have heq := hz1.symm.trans hz2
        simpa [paddedPi] using heq
      · rw [List.getElem_append_right (by omega), List.getElem_drop]; congr 1; omega
    have hsx_sub : sx.length < (pi d).length ∧ sx.isSuffixOf (pi d) = true := by
      have h1 := blockEq_append.mp (show blockEq z (pos + p) (sx ++ (applyPi (P k.val) ++ [0] ++ py)) by
        simpa [w, List.append_assoc] using hpos2)
      have hstep_d : prefixLen pi u10 q2 = prefixLen pi u10 (q2 - 1) + (pi d).length := by
        conv_lhs => rw [show q2 = (q2 - 1) + 1 by omega, prefixLen]
      have hsx_lt : sx.length < (pi d).length := by
        by_contra hge; push Not at hge
        have h0 := h1.1 (sx.length - (pi d).length) (by have := pi_len_ge_one d; omega)
        have hidx : pos + p + (sx.length - (pi d).length) = prefixLen pi u10 (q2 - 1) := by omega
        rw [hidx, (IsImage_eq_zero_iff zeroDelim_pi z_isImage_pi _).mpr ⟨q2 - 1, rfl⟩] at h0
        exact hnsx (h0 ▸ List.mem_iff_getElem.mpr ⟨_, by have := pi_len_ge_one d; omega, rfl⟩)
      refine ⟨hsx_lt, List.isSuffixOf_iff_suffix.mpr ⟨(pi d).take ((pi d).length - sx.length), ?_⟩⟩
      apply List.ext_getElem (by simp; omega)
      intro t h1' h2'
      by_cases ht : t < (pi d).length - sx.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_take, Nat.min_eq_left (by omega : (pi d).length - sx.length ≤ (pi d).length)]
        have hz1 := h1.1 (t - ((pi d).length - sx.length)) (by omega)
        have hz2 := z_isImage_pi (q2 - 1) t (by omega)
        rw [show pos + p + (t - ((pi d).length - sx.length)) = prefixLen pi u10 (q2 - 1) + t by omega] at hz1
        exact hz1.symm.trans hz2
    have hq2_eq : q2 = q1 + (P k.val).length + 1 := by
      by_contra hne
      have hgt : q1 + (P k.val).length + 1 < q2 := by omega
      let mid := q2 - 1 - (q1 + (P k.val).length + 1)
      have hsplit1 : slice u10 q1 (q2 - q1) =
          P k.val ++ [b] ++ slice u10 (q1 + (P k.val).length + 1) mid ++ [d] := by
        have hlen_s : q2 - q1 = (((P k.val).length + 1) + mid) + 1 := by omega
        rw [hlen_s, slice_add u10 q1 (((P k.val).length + 1) + mid) 1,
          slice_add u10 q1 ((P k.val).length + 1) mid,
          slice_add u10 q1 (P k.val).length 1]
        have ha : slice u10 q1 (P k.val).length = P k.val := slice_eq_of_blockEq hP1
        have hb : slice u10 (q1 + (P k.val).length) 1 = [b] := by simp [slice, b]
        have hm : q1 + ((P k.val).length + 1) = q1 + (P k.val).length + 1 := by omega
        have hd : slice u10 (q1 + (((P k.val).length + 1) + mid)) 1 = [d] := by
          rw [show q1 + (((P k.val).length + 1) + mid) = q2 - 1 by omega]
          simp [slice, d]
        rw [ha, hb, hm, hd]
      have hp_ge : (applyPi (P k.val)).length + (pi b).length + (pi d).length ≤ p := by
        have hlen_fl := congrArg (fun l => (applyPi l).length) hsplit1
        simp only [applyPi_append, List.length_append] at hlen_fl
        have hb1 : (applyPi [b]).length = (pi b).length := by simp [applyPi]
        have hd1 : (applyPi [d]).length = (pi d).length := by simp [applyPi]
        omega
      have hw_len : w.length = sx.length + (applyPi (P k.val)).length + 1 + py.length := by
        simp [w]; omega
      omega
    have hbd : d = b := by dsimp [b, d]; congr 1; omega
    have hp_exact : p = lenPiP ⟨k.val, by omega⟩ + (pi b).length := by
      rw [hp_eq, hq2_eq, show q1 + (P k.val).length + 1 - q1 = (P k.val).length + 1 by omega,
        slice_add, slice_eq_of_blockEq hP1, show slice u10 (q1 + (P k.val).length) 1 = [b] by simp [slice, b],
        applyPi_append, List.length_append, lenPi_P ⟨k.val, by omega⟩]
      simp [applyPi]
    have hw_exact : w.length = (lsWord i).length + lenPiP ⟨k.val, by omega⟩ + 1 + (lsWord j).length := by
      simp [w, hsx_eq, hpy_eq, lenPi_P ⟨k.val, by omega⟩]; omega
    rw [hw_exact, hp_exact]
    by_cases hb9 : b.val = 9
    · have hb9' : b = 9 := Fin.ext hb9
      have hlen9 : (pi b).length = 48 := by rw [hb9']; decide
      have hi24 := lsWord_len_le_24 i
      have hj24 := lsWord_len_le_24 j
      omega
    · let m9 : Fin 9 := ⟨b.val, by omega⟩
      have hchk_m := hchk_ij.2 m9
      have hkb : k.val ≤ b.val := by
        by_cases hk0 : k.val = 0
        · omega
        · have hf : IsFactor u10 (P k.val ++ [b]) := ⟨q1, blockEq_append.mpr ⟨hP1, blockEq_singleton.mpr rfl⟩⟩
          obtain ⟨R, hRu⟩ := u10_uniformly_recurrent (P k.val ++ [b]) hf
          obtain ⟨t, ht1, _, hbt⟩ := hRu 1
          have ha := (hB (u10 (t - 1)) b).mp ⟨t - 1, blockEq_cons.mpr ⟨rfl, by rwa [show t - 1 + 1 = t by omega]⟩⟩
          simp only [B_P, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
          rcases ha with (⟨_, h⟩ | ⟨hb, _⟩) | ⟨_, hb⟩
          · omega
          · rw [hb]
          · rw [hb]; simp; omega
      by_cases hk0b0 : k.val = 0 ∧ b.val = 0
      · exfalso
        have hk0 : k.val = 0 := hk0b0.1
        have hb0 : b = 0 := Fin.ext hk0b0.2
        have hpi0_len : (pi 0).length = 2 := rfl
        have hlen0 : (pi b).length = 2 := by rw [hb0]; rfl
        have hlenP0 : lenPiP ⟨k.val, by omega⟩ = 0 := by simp [hk0, lenPiP]
        rw [hw_exact, hp_exact, hlen0, hlenP0] at hp_lt
        rw [hsx_eq, hbd, hb0] at hsx_sub
        rw [hpy_eq, hb0] at hpy_sub
        have hi_le1 : (lsWord i).length ≤ 1 := by omega
        have hj_le1 : (lsWord j).length ≤ 1 := by simp [List.length_reverse] at hpy_sub; omega
        have hsx_1 : lsWord i = [1] := by
          have h2 : 1 ≤ (lsWord i).length := by omega
          fin_cases i
          · simp [lsWord] at h2
          · rfl
          · exfalso; exact absurd hsx_sub.2 (by decide)
          · simp [lsWord] at hi_le1
          · simp [lsWord] at hi_le1
          · simp [lsWord] at hi_le1
          · simp [lsWord] at hi_le1
          · simp [lsWord] at hi_le1
        have hpy_1 : (lsWord j).reverse = [1] := by
          have h2 : 1 ≤ (lsWord j).length := by omega
          fin_cases j
          · simp [lsWord] at h2
          · rfl
          · exfalso; exact absurd hpy_sub.2 (by decide)
          · simp [lsWord] at hj_le1
          · simp [lsWord] at hj_le1
          · simp [lsWord] at hj_le1
          · simp [lsWord] at hj_le1
          · simp [lsWord] at hj_le1
        have h101 : IsFactor u10 [1, 0, 1] := by
          have hq1_pos : 1 ≤ q1 := by
            by_contra h0; have hq1z : q1 = 0 := by omega
            subst hq1z; simp [prefixLen] at hq1; rw [hsx_eq, hsx_1] at hq1; simp at hq1
          have hprev : u10 (q1 - 1) = 0 ∨ u10 (q1 - 1) = 1 := by
            have hstep : prefixLen pi u10 q1 = prefixLen pi u10 (q1 - 1) + (pi (u10 (q1 - 1))).length := by
              conv_lhs => rw [show q1 = (q1 - 1) + 1 by omega, prefixLen]
            have hz_prev : z (prefixLen pi u10 q1 - 1) = 1 := by
              have := hpos1 0 (by simp [w, hsx_eq, hsx_1])
              rw [Nat.add_zero] at this
              have hidx : pos = prefixLen pi u10 q1 - 1 := by rw [hsx_eq, hsx_1] at hq1; simp at hq1; omega
              rw [hidx] at this; rw [this]; simp [w, hsx_eq, hsx_1]
            have hlast := z_isImage_pi (q1 - 1) ((pi (u10 (q1 - 1))).length - 1) (by have := pi_len_ge_one (u10 (q1 - 1)); omega)
            rw [show prefixLen pi u10 (q1 - 1) + ((pi (u10 (q1 - 1))).length - 1) = prefixLen pi u10 q1 - 1 by
              have := pi_len_ge_one (u10 (q1 - 1)); omega] at hlast
            have hval := hz_prev.symm.trans hlast
            rcases hc : u10 (q1 - 1) with ⟨v, hv⟩
            interval_cases v <;> simp [hc, pi] at hval ⊢
          have hnext : u10 (q1 + 1) = 0 ∨ u10 (q1 + 1) = 1 := by
            have hq2_1 : q2 = q1 + 1 := by simp [hk0, P] at hq2_eq; exact hq2_eq
            have hz_next : z (prefixLen pi u10 (q1 + 1) + 1) = 1 := by
              have h2 := hpos2 2 (by simp [w, hsx_eq, hsx_1, hpy_eq, hpy_1, hk0, P, applyPi])
              have hidx : pos + p + 2 = prefixLen pi u10 (q1 + 1) + 1 := by
                rw [hsx_eq, hsx_1, hq2_1] at hq2; simp at hq2; omega
              rw [hidx] at h2; rw [h2]; simp [w, hsx_eq, hsx_1, hpy_eq, hpy_1, hk0, P, applyPi]
            have h1 := z_blockEq_paddedPi (q1 + 1) 1 (by rw [paddedPi_length]; have := pi_len_ge_one (u10 (q1 + 1)); omega)
            have hval := hz_next.symm.trans h1
            rcases hc : u10 (q1 + 1) with ⟨v, hv⟩
            interval_cases v <;> simp [hc, paddedPi, pi] at hval ⊢
          have hq1_0 : u10 q1 = 0 := by simpa [hk0, P, b] using hb0
          have hprev1 : u10 (q1 - 1) = 1 := by
            rcases hprev with h0 | h1
            · exfalso; have := (isFactor_two_u10_iff 0 0).mp ⟨q1 - 1, fun t ht => by
                have ht2 : t < 2 := by simp at ht; omega
                interval_cases t
                · simpa using h0
                · simpa [show q1 - 1 + 1 = q1 by omega] using hq1_0⟩
              simp [inS] at this
            · exact h1
          have hnext1 : u10 (q1 + 1) = 1 := by
            rcases hnext with h0 | h1
            · exfalso; have := (isFactor_two_u10_iff 0 0).mp ⟨q1, fun t ht => by
                have ht2 : t < 2 := by simp at ht; omega
                interval_cases t
                · simpa using hq1_0
                · simpa using h0⟩
              simp [inS] at this
            · exact h1
          refine ⟨q1 - 1, fun t ht => ?_⟩
          have ht3 : t < 3 := by simp at ht; omega
          interval_cases t
          · simpa using hprev1
          · simpa [show q1 - 1 + 1 = q1 by omega] using hq1_0
          · simpa [show q1 - 1 + 2 = q1 + 1 by omega] using hnext1
        exact not_isFactor_u10_101 h101
      · have hcond1 : (m9.val < k.val || (k.val == 0 && m9.val == 0)) = false := by
          simp [m9]; omega
        rw [hcond1] at hchk_m
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk_m
        have hmb : (⟨m9.val, by omega⟩ : Fin 10) = b := Fin.ext rfl
        rw [hmb, ← hsx_eq, ← hpy_eq] at hchk_m
        rw [if_pos ⟨⟨⟨by rw [← hbd]; exact decide_eq_true hsx_sub.1, by rw [← hbd]; exact hsx_sub.2⟩,
          decide_eq_true hpy_sub.1⟩, hpy_sub.2⟩] at hchk_m
        simp only [decide_eq_true_eq, hsx_eq, hpy_eq, List.length_reverse] at hchk_m
        exact hchk_m

/-! ### Soundness of `checkNo0DFS` (`no0_sound`) -/

lemma paddedPi_getLast_zero (i : Fin 10) : (paddedPi i)[(paddedPi i).length - 1]'(by simp [paddedPi]) = 0 := by
  fin_cases i <;> decide

lemma no0_occ_iff (w : List (Fin 5)) (hw_ne : w ≠ []) (h0 : (0 : Fin 5) ∉ w)
    (la rb : Fin 5) :
    IsFactor z (la :: w ++ [rb]) ↔
      ∃ (i : Fin 10) (pos : ℕ),
        0 < pos ∧ pos + w.length < (paddedPi i).length ∧
        (∀ t < w.length, (paddedPi i)[pos + t]? = w[t]?) ∧
        (paddedPi i)[pos - 1]? = some la ∧
        (paddedPi i)[pos + w.length]? = some rb := by
  constructor
  · rintro ⟨j, hj⟩
    rw [List.cons_append, blockEq_cons, blockEq_append, blockEq_singleton] at hj
    obtain ⟨hla, hw_blk, hrb⟩ := hj
    obtain ⟨k, hk1, hk2⟩ := isImage_find_block zeroDelim_pi.pos u10 (j + 1)
    let i := u10 k
    let pos := (j + 1) - prefixLen pi u10 k
    have hstep : prefixLen pi u10 (k + 1) = prefixLen pi u10 k + (pi i).length := rfl
    have hpad_len : (paddedPi i).length = (pi i).length + 1 := paddedPi_length i
    have hpos_gt0 : 0 < pos := by
      by_contra hle
      have he : j + 1 = prefixLen pi u10 k := by omega
      have h0z : z (j + 1) = 0 := by rw [he]; exact (IsImage_eq_zero_iff zeroDelim_pi z_isImage_pi _).mpr ⟨k, rfl⟩
      have hv := hw_blk 0 (List.length_pos_of_ne_nil hw_ne)
      rw [Nat.add_zero, h0z] at hv
      exact h0 (hv ▸ List.mem_iff_getElem.mpr ⟨0, List.length_pos_of_ne_nil hw_ne, rfl⟩)
    have hpos_end : pos + w.length < (paddedPi i).length := by
      by_contra hge; push Not at hge
      have h0z : z (prefixLen pi u10 (k + 1)) = 0 :=
        (IsImage_eq_zero_iff zeroDelim_pi z_isImage_pi _).mpr ⟨k + 1, rfl⟩
      have hv := hw_blk (prefixLen pi u10 (k + 1) - (j + 1)) (by omega)
      rw [show j + 1 + (prefixLen pi u10 (k + 1) - (j + 1)) = prefixLen pi u10 (k + 1) by omega, h0z] at hv
      exact h0 (hv ▸ List.mem_iff_getElem.mpr ⟨_, by omega, rfl⟩)
    have hpad : blockEq z (prefixLen pi u10 k) (paddedPi i) := z_blockEq_paddedPi k
    refine ⟨i, pos, hpos_gt0, hpos_end, ?_, ?_, ?_⟩
    · intro t ht
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem ht]
      congr 1
      have h1 := hpad (pos + t) (by omega)
      have h2 := hw_blk t ht
      rw [show prefixLen pi u10 k + (pos + t) = j + 1 + t by omega] at h1
      exact h1.symm.trans h2
    · rw [List.getElem?_eq_getElem (by omega)]
      congr 1
      have h1 := hpad (pos - 1) (by omega)
      rw [show prefixLen pi u10 k + (pos - 1) = j by omega] at h1
      exact h1.symm.trans hla
    · rw [List.getElem?_eq_getElem hpos_end]
      congr 1
      have h1 := hpad (pos + w.length) hpos_end
      rw [show prefixLen pi u10 k + (pos + w.length) = j + 1 + w.length by omega] at h1
      exact h1.symm.trans hrb
  · rintro ⟨i, pos, hpos0, hpos_end, hmatch, hla, hrb⟩
    obtain ⟨k, hk⟩ := u10_all_letters i
    have hik : u10 k = i := blockEq_singleton.mp hk
    have hpad := z_blockEq_paddedPi k
    rw [hik] at hpad
    refine ⟨prefixLen pi u10 k + (pos - 1), ?_⟩
    rw [List.cons_append, blockEq_cons, blockEq_append, blockEq_singleton]
    refine ⟨?_, fun t ht => ?_, ?_⟩
    · have h1 := hpad (pos - 1) (by omega)
      rw [List.getElem?_eq_getElem (by omega)] at hla
      exact h1.trans (Option.some.inj hla)
    · have h1 := hpad (pos + t) (by omega)
      have hm := hmatch t ht
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem ht] at hm
      rw [show prefixLen pi u10 k + (pos - 1) + 1 + t = prefixLen pi u10 k + (pos + t) by omega]
      exact h1.trans (Option.some.inj hm)
    · have h1 := hpad (pos + w.length) hpos_end
      rw [List.getElem?_eq_getElem hpos_end] at hrb
      rw [show prefixLen pi u10 k + (pos - 1) + 1 + w.length = prefixLen pi u10 k + (pos + w.length) by omega]
      exact h1.trans (Option.some.inj hrb)

lemma no0Mask_testBit (len : ℕ) (occs : List (Fin 10 × ℕ)) (la rb : Fin 5) :
    (no0Mask len occs).testBit (la.val * 5 + rb.val) = true ↔
      ∃ ip ∈ occs, (paddedPi ip.1)[ip.2 - 1]? = some la ∧ (paddedPi ip.1)[ip.2 + len]? = some rb := by
  have hgen : ∀ (acc : Nat) (l : List (Fin 10 × ℕ)),
      ((l.foldl (fun acc ⟨i, pos⟩ =>
        let t := paddedPi i
        match t[pos - 1]?, t[pos + len]? with
        | some la', some rb' => acc ||| (1 <<< (la'.val * 5 + rb'.val))
        | _, _ => acc) acc).testBit (la.val * 5 + rb.val) = true) ↔
      (acc.testBit (la.val * 5 + rb.val) = true ∨
        ∃ ip ∈ l, (paddedPi ip.1)[ip.2 - 1]? = some la ∧ (paddedPi ip.1)[ip.2 + len]? = some rb) := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons ip l ih =>
      rcases ip with ⟨i, pos⟩
      simp only [List.foldl_cons, ih, List.mem_cons]
      cases h1 : (paddedPi i)[pos - 1]? with
      | none =>
        simp only [h1]
        constructor
        · rintro (h | ⟨ip', hip', ha, hb⟩)
          · left; exact h
          · right; exact ⟨ip', Or.inr hip', ha, hb⟩
        · rintro (h | ⟨ip', rfl | hip', ha, hb⟩)
          · left; exact h
          · rw [h1] at ha; simp at ha
          · right; exact ⟨ip', hip', ha, hb⟩
      | some la' =>
        cases h2 : (paddedPi i)[pos + len]? with
        | none =>
          simp only [h1, h2]
          constructor
          · rintro (h | ⟨ip', hip', ha, hb⟩)
            · left; exact h
            · right; exact ⟨ip', Or.inr hip', ha, hb⟩
          · rintro (h | ⟨ip', rfl | hip', ha, hb⟩)
            · left; exact h
            · rw [h2] at hb; simp at hb
            · right; exact ⟨ip', hip', ha, hb⟩
        | some rb' =>
          simp only [h1, h2, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, ge_iff_le]
          have hbit : (la'.val * 5 + rb'.val ≤ la.val * 5 + rb.val ∧
              Nat.testBit 1 (la.val * 5 + rb.val - (la'.val * 5 + rb'.val)) = true) ↔
              (la' = la ∧ rb' = rb) := by
            have h01 : ∀ n : ℕ, Nat.testBit 1 n = true ↔ n = 0 := by
              intro n; cases n with | zero => simp | succ n => simp [Nat.testBit_succ]
            rw [h01]
            constructor
            · rintro ⟨hle, hsub⟩
              have heq : la'.val * 5 + rb'.val = la.val * 5 + rb.val := by omega
              exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            · rintro ⟨rfl, rfl⟩; exact ⟨le_rfl, Nat.sub_self _⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, hbit]
          constructor
          · rintro ((h | ⟨rfl, rfl⟩) | ⟨ip', hip', ha, hb⟩)
            · left; exact h
            · right; exact ⟨(i, pos), Or.inl rfl, h1, h2⟩
            · right; exact ⟨ip', Or.inr hip', ha, hb⟩
          · rintro (h | ⟨ip', rfl | hip', ha, hb⟩)
            · left; left; exact h
            · left; right; rw [h1] at ha; rw [h2] at hb; exact ⟨Option.some.inj ha, Option.some.inj hb⟩
            · right; exact ⟨ip', hip', ha, hb⟩
  unfold no0Mask
  simpa using hgen 0 occs

open Classical in
lemma no0_sound (w : List (Fin 5)) (hw_ne : w ≠ []) (h0 : (0 : Fin 5) ∉ w)
    (hL : 2 ≤ (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: w)).card)
    (hR : 2 ≤ (Finset.univ.filter fun b : Fin 5 => IsFactor z (w ++ [b])).card) :
    (((Finset.univ.filter fun ab : Fin 5 × Fin 5 => IsFactor z (ab.1 :: w ++ [ab.2])).card : ℤ) -
      (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: w)).card -
      (Finset.univ.filter fun b : Fin 5 => IsFactor z (w ++ [b])).card + 1 =
      if w.reverse = w then ((Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: w ++ [a])).card : ℤ) - 1 else 0) ∧
    (∀ p : ℕ, 1 ≤ p → p < w.length →
      (∃ pos : ℕ, blockEq z pos w ∧ blockEq z (pos + p) w) → 17 * w.length ≤ 18 * p) := by
  classical
  have hrec_z : ∀ u, IsFactor z u → ∃ a b : Fin 5, IsFactor z (a :: u ++ [b]) := by
    intro u hu
    obtain ⟨R, hRu⟩ := z_uniformly_recurrent u hu
    obtain ⟨j, hj1, _, hbj⟩ := hRu 1
    refine ⟨z (j - 1), z (j + u.length), j - 1, ?_⟩
    rw [List.cons_append, blockEq_cons, blockEq_append, blockEq_singleton]
    exact ⟨rfl, by rwa [show j - 1 + 1 = j by omega], by rw [show j - 1 + 1 + u.length = j + u.length by omega]⟩
  have hwalk : ∀ (rest : List (Fin 5)) (cur : List (Fin 5)) (occs : List (Fin 10 × ℕ)) (fuel : ℕ),
      cur ≠ [] → (0 : Fin 5) ∉ cur → (0 : Fin 5) ∉ rest →
      (∀ ip : Fin 10 × ℕ, ip ∈ occs ↔
        0 < ip.2 ∧ ip.2 + cur.length < (paddedPi ip.1).length ∧
        ∀ t < cur.length, (paddedPi ip.1)[ip.2 + t]? = cur[t]?) →
      2 ≤ (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: (cur ++ rest))).card →
      checkNo0DFS cur occs fuel = true →
      ∃ occs_f : List (Fin 10 × ℕ),
        (∀ ip : Fin 10 × ℕ, ip ∈ occs_f ↔
          0 < ip.2 ∧ ip.2 + (cur ++ rest).length < (paddedPi ip.1).length ∧
          ∀ t < (cur ++ rest).length, (paddedPi ip.1)[ip.2 + t]? = (cur ++ rest)[t]?) ∧
        (isBispecialMask (no0Mask (cur ++ rest).length occs_f) = true →
          checkBilatMask (no0Mask (cur ++ rest).length occs_f) ((cur ++ rest).reverse == (cur ++ rest)) = true) ∧
        (∀ ip1 ∈ occs_f, ∀ ip2 ∈ occs_f,
          ip1.1 = ip2.1 → ip1.2 < ip2.2 → ip2.2 < ip1.2 + (cur ++ rest).length →
          17 * (cur ++ rest).length ≤ 18 * (ip2.2 - ip1.2)) := by
    intro rest
    induction rest with
    | nil =>
      intro cur occs fuel hne h0c _ hoccs hLc hdfs
      cases fuel with
      | zero => simp [checkNo0DFS] at hdfs
      | succ fuel =>
        simp only [List.append_nil] at hLc ⊢
        have hE_cur : ∀ la rb : Fin 5, IsFactor z (la :: cur ++ [rb]) ↔
            (no0Mask cur.length occs).testBit (la.val * 5 + rb.val) = true := by
          intro la rb; rw [no0_occ_iff cur hne h0c, no0Mask_testBit]
          constructor
          · rintro ⟨i, pos, h1, h2, h3, h4, h5⟩
            exact ⟨(i, pos), (hoccs (i, pos)).mpr ⟨h1, h2, h3⟩, h4, h5⟩
          · rintro ⟨⟨i, pos⟩, hm, h4, h5⟩
            obtain ⟨h1, h2, h3⟩ := (hoccs (i, pos)).mp hm
            exact ⟨i, pos, h1, h2, h3, h4, h5⟩
        have hL_cur : isLeftSpecMask (no0Mask cur.length occs) = true := by
          unfold isLeftSpecMask
          simp only [decide_eq_true_eq]
          have hcard : ((List.finRange 5).filter fun a => (List.finRange 5).any fun b =>
              (no0Mask cur.length occs).testBit (a.val * 5 + b.val)).length =
              (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: cur)).card := by
            rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
            congr 1; ext a; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
              List.any_eq_true, Finset.mem_filter, Finset.mem_univ]
            constructor
            · rintro ⟨b, hb⟩; exact IsFactor_of_append_right ((hE_cur a b).mpr hb)
            · intro h; obtain ⟨_, b, hb⟩ := hrec_z (a :: cur) h
              exact ⟨b, (hE_cur a b).mp (IsFactor_of_append_left (show IsFactor z ([_] ++ (a :: cur ++ [b])) from hb))⟩
          rw [hcard]; exact hLc
        simp only [checkNo0DFS, hL_cur, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hdfs
        refine ⟨occs, hoccs, ?_, ?_⟩
        · intro hbis; have h1 := hdfs.1.1; rwa [if_pos hbis] at h1
        · intro ip1 h1 ip2 h2 heq hlt1 hlt2
          have hrep := hdfs.1.2
          simp only [List.all_eq_true] at hrep
          have h := hrep ip1 h1 ip2 h2
          rcases ip1 with ⟨i1, p1⟩; rcases ip2 with ⟨i2, p2⟩
          dsimp only at heq hlt1 hlt2 h
          simp [heq, hlt1, hlt2] at h
          exact h
    | cons c r ih =>
      intro cur occs fuel hne h0c h0r hoccs hLc hdfs
      cases fuel with
      | zero => simp [checkNo0DFS] at hdfs
      | succ fuel =>
        have hE_cur : ∀ la rb : Fin 5, IsFactor z (la :: cur ++ [rb]) ↔
            (no0Mask cur.length occs).testBit (la.val * 5 + rb.val) = true := by
          intro la rb; rw [no0_occ_iff cur hne h0c, no0Mask_testBit]
          constructor
          · rintro ⟨i, pos, h1, h2, h3, h4, h5⟩
            exact ⟨(i, pos), (hoccs (i, pos)).mpr ⟨h1, h2, h3⟩, h4, h5⟩
          · rintro ⟨⟨i, pos⟩, hm, h4, h5⟩
            obtain ⟨h1, h2, h3⟩ := (hoccs (i, pos)).mp hm
            exact ⟨i, pos, h1, h2, h3, h4, h5⟩
        have hLc_sub : 2 ≤ (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: cur)).card := by
          refine le_trans hLc (Finset.card_le_card fun a ha => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          exact IsFactor_of_append_right (show IsFactor z ((a :: cur) ++ (c :: r)) by simpa using ha)
        have hL_cur : isLeftSpecMask (no0Mask cur.length occs) = true := by
          unfold isLeftSpecMask
          simp only [decide_eq_true_eq]
          have hcard : ((List.finRange 5).filter fun a => (List.finRange 5).any fun b =>
              (no0Mask cur.length occs).testBit (a.val * 5 + b.val)).length =
              (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: cur)).card := by
            rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
            congr 1; ext a; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
              List.any_eq_true, Finset.mem_filter, Finset.mem_univ]
            constructor
            · rintro ⟨b, hb⟩; exact IsFactor_of_append_right ((hE_cur a b).mpr hb)
            · intro h; obtain ⟨_, b, hb⟩ := hrec_z (a :: cur) h
              exact ⟨b, (hE_cur a b).mp (IsFactor_of_append_left (show IsFactor z ([_] ++ (a :: cur ++ [b])) from hb))⟩
          rw [hcard]; exact hLc_sub
        simp only [checkNo0DFS, hL_cur, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hdfs
        have hc0 : c ≠ 0 := fun h => h0r (by simp [h])
        have hc_mem : c ∈ ([1, 2, 3, 4] : List (Fin 5)) := by
          fin_cases c
          · exact absurd rfl hc0
          · decide
          · decide
          · decide
          · decide
        have hrec_c := (List.all_eq_true.mp hdfs.2) c hc_mem
        let noccs := occs.filter fun ⟨i, pos⟩ => (paddedPi i)[pos + cur.length]? == some c
        have hnoccs_spec : ∀ ip : Fin 10 × ℕ, ip ∈ noccs ↔
            0 < ip.2 ∧ ip.2 + (cur ++ [c]).length < (paddedPi ip.1).length ∧
            ∀ t < (cur ++ [c]).length, (paddedPi ip.1)[ip.2 + t]? = (cur ++ [c])[t]? := by
          intro ⟨i, pos⟩
          simp only [noccs, List.mem_filter, hoccs, beq_iff_eq, List.length_append, List.length_singleton]
          constructor
          · rintro ⟨⟨h1, h2, h3⟩, h4⟩
            have hlt_end : pos + (cur.length + 1) < (paddedPi i).length := by
              by_contra hge
              have he : pos + cur.length = (paddedPi i).length - 1 := by omega
              rw [he, List.getElem?_eq_getElem (by omega), paddedPi_getLast_zero i] at h4
              exact hc0 (Option.some.inj h4).symm
            refine ⟨h1, hlt_end, fun t ht => ?_⟩
            by_cases htc : t < cur.length
            · rw [h3 t htc, List.getElem?_append_left htc]
            · have hte : t = cur.length := by omega
              subst hte; rw [List.getElem?_append_right le_rfl]; simpa using h4
          · rintro ⟨h1, h2, h3⟩
            refine ⟨⟨h1, by omega, fun t ht => ?_⟩, ?_⟩
            · have := h3 t (by omega); rwa [List.getElem?_append_left ht] at this
            · have := h3 cur.length (by omega); rwa [List.getElem?_append_right le_rfl, Nat.sub_self] at this
        have hnoccs_ne : noccs.isEmpty = false := by
          have hne_L : (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: (cur ++ c :: r))).Nonempty :=
            Finset.card_pos.mp (by omega)
          obtain ⟨a, ha⟩ := hne_L
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          have hf_cc : IsFactor z (cur ++ [c]) :=
            IsFactor_of_append_right (show IsFactor z ((cur ++ [c]) ++ r) by
              simpa [List.append_assoc] using IsFactor_of_append_left (show IsFactor z ([a] ++ (cur ++ c :: r)) from ha))
          obtain ⟨a0, b0, hab0⟩ := hrec_z (cur ++ [c]) hf_cc
          obtain ⟨i, pos, h1, h2, h3, _, _⟩ := (no0_occ_iff (cur ++ [c]) (by simp) (by simp [h0c, hc0.symm]) a0 b0).mp hab0
          have hmem : (i, pos) ∈ noccs := (hnoccs_spec (i, pos)).mpr ⟨h1, h2, h3⟩
          cases hne : noccs with
          | nil => rw [hne] at hmem; simp at hmem
          | cons _ _ => rfl
        rw [hnoccs_ne] at hrec_c
        simp only [Bool.false_eq_true, ↓reduceIte] at hrec_c
        have hstep := ih (cur ++ [c]) noccs fuel (by simp) (by simp [h0c, hc0.symm])
          (fun h => h0r (by simp [h])) hnoccs_spec
          (by simpa [List.append_assoc] using hLc) hrec_c
        simpa [List.append_assoc] using hstep
  cases w with
  | nil => exact absurd rfl hw_ne
  | cons c r =>
    have hc0 : c ≠ 0 := fun h => h0 (by simp [h])
    have h0r : (0 : Fin 5) ∉ r := fun h => h0 (by simp [h])
    have hinit_dfs : checkNo0DFS [c] (allNo0Occs c) 25 = true := by
      fin_cases c
      · exact absurd rfl hc0
      · exact check_no0_1
      · exact check_no0_2
      · exact check_no0_3
      · exact check_no0_4
    have hinit_occs : ∀ ip : Fin 10 × ℕ, ip ∈ allNo0Occs c ↔
        0 < ip.2 ∧ ip.2 + ([c] : List (Fin 5)).length < (paddedPi ip.1).length ∧
        ∀ t < ([c] : List (Fin 5)).length, (paddedPi ip.1)[ip.2 + t]? = ([c] : List (Fin 5))[t]? := by
      intro ⟨i, pos⟩
      unfold allNo0Occs
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap, List.mem_range,
        List.length_singleton]
      constructor
      · rintro ⟨i', pos', hpos', hcond⟩
        split_ifs at hcond with hc'
        · simp only [Option.some.injEq, Prod.mk.injEq] at hcond
          rcases hcond with ⟨rfl, rfl⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc'
          refine ⟨hc'.1.1, hc'.1.2, fun t ht => ?_⟩
          have ht0 : t = 0 := by omega
          subst ht0; simpa using hc'.2
      · rintro ⟨h1, h2, h3⟩
        refine ⟨i, pos, by omega, ?_⟩
        have hc' : (0 < pos && pos + 1 < (paddedPi i).length && ((paddedPi i)[pos]? == some c)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact ⟨⟨h1, h2⟩, by simpa using h3 0 (by omega)⟩
        simp [hc']
    obtain ⟨occs_f, hoccs_f, hbil_f, hrep_f⟩ :=
      hwalk r [c] (allNo0Occs c) 25 (by simp) (by simp [hc0.symm]) h0r hinit_occs (by simpa using hL) hinit_dfs
    simp only [List.singleton_append] at hoccs_f hbil_f hrep_f
    have hE_iff : ∀ la rb : Fin 5, IsFactor z (la :: (c :: r) ++ [rb]) ↔
        (no0Mask (c :: r).length occs_f).testBit (la.val * 5 + rb.val) = true := by
      intro la rb
      rw [no0_occ_iff (c :: r) (by simp) h0, no0Mask_testBit]
      constructor
      · rintro ⟨i, pos, h1, h2, h3, h4, h5⟩
        exact ⟨(i, pos), (hoccs_f (i, pos)).mpr ⟨h1, h2, h3⟩, h4, h5⟩
      · rintro ⟨⟨i, pos⟩, hm, h4, h5⟩
        obtain ⟨h1, h2, h3⟩ := (hoccs_f (i, pos)).mp hm
        exact ⟨i, pos, h1, h2, h3, h4, h5⟩
    have hL_eq : (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: c :: r)) =
        (Finset.univ.filter fun a : Fin 5 => ∃ b, IsFactor z (a :: (c :: r) ++ [b])) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; obtain ⟨_, b, hb⟩ := hrec_z (a :: c :: r) h
        exact ⟨b, IsFactor_of_append_left (show IsFactor z ([_] ++ (a :: (c :: r) ++ [b])) from hb)⟩
      · rintro ⟨b, hb⟩; exact IsFactor_of_append_right hb
    have hR_eq : (Finset.univ.filter fun b : Fin 5 => IsFactor z ((c :: r) ++ [b])) =
        (Finset.univ.filter fun b : Fin 5 => ∃ a, IsFactor z (a :: (c :: r) ++ [b])) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; obtain ⟨a, _, ha⟩ := hrec_z ((c :: r) ++ [b]) h
        exact ⟨a, IsFactor_of_append_right (show IsFactor z ((a :: (c :: r) ++ [b]) ++ [_]) by simpa [List.append_assoc] using ha)⟩
      · rintro ⟨a, ha⟩; exact IsFactor_of_append_left (show IsFactor z ([a] ++ ((c :: r) ++ [b])) from ha)
    constructor
    · have hbis : isBispecialMask (no0Mask (c :: r).length occs_f) = true := by
        unfold isBispecialMask; simp only [Bool.and_eq_true, decide_eq_true_eq]
        have h1 : ((List.finRange 5).filter fun a => (List.finRange 5).any fun b =>
            (no0Mask (c :: r).length occs_f).testBit (a.val * 5 + b.val)).length =
            (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: c :: r)).card := by
          rw [hL_eq, ← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
          congr 1; ext a
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            List.any_eq_true, Finset.mem_filter, Finset.mem_univ, hE_iff]
        have h2 : ((List.finRange 5).filter fun b => (List.finRange 5).any fun a =>
            (no0Mask (c :: r).length occs_f).testBit (a.val * 5 + b.val)).length =
            (Finset.univ.filter fun b : Fin 5 => IsFactor z ((c :: r) ++ [b])).card := by
          rw [hR_eq, ← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
          congr 1; ext b
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            List.any_eq_true, Finset.mem_filter, Finset.mem_univ, hE_iff]
        rw [h1, h2]; exact ⟨hL, hR⟩
      rw [hL_eq, hR_eq]
      have hbm := checkBilatMask_sound (fun a b => IsFactor z (a :: (c :: r) ++ [b]))
        (no0Mask (c :: r).length occs_f) ((c :: r).reverse == (c :: r)) hE_iff (hbil_f hbis)
      simpa using hbm
    · intro p hp hp_lt ⟨pos, hpos1, hpos2⟩
      obtain ⟨k, hk1, hk2⟩ := isImage_find_block zeroDelim_pi.pos u10 pos
      let i := u10 k
      let p1 := pos - prefixLen pi u10 k
      let p2 := (pos + p) - prefixLen pi u10 k
      have hstep : prefixLen pi u10 (k + 1) = prefixLen pi u10 k + (pi i).length := rfl
      have hpad_len : (paddedPi i).length = (pi i).length + 1 := paddedPi_length i
      have hp1_gt0 : 0 < p1 := by
        by_contra hle
        have he : pos = prefixLen pi u10 k := by omega
        have h0z : z pos = 0 := by rw [he]; exact (IsImage_eq_zero_iff zeroDelim_pi z_isImage_pi _).mpr ⟨k, rfl⟩
        have hv := hpos1 0 (by simp); rw [Nat.add_zero, h0z] at hv
        exact hc0 (by simpa using hv.symm)
      have hp1_end : p1 + (c :: r).length < (paddedPi i).length := by
        by_contra hge; push Not at hge
        have h0z : z (prefixLen pi u10 (k + 1)) = 0 :=
          (IsImage_eq_zero_iff zeroDelim_pi z_isImage_pi _).mpr ⟨k + 1, rfl⟩
        have hv := hpos1 (prefixLen pi u10 (k + 1) - pos) (by omega)
        rw [show pos + (prefixLen pi u10 (k + 1) - pos) = prefixLen pi u10 (k + 1) by omega, h0z] at hv
        exact h0 (hv ▸ List.mem_iff_getElem.mpr ⟨_, by omega, rfl⟩)
      have hp2_end : p2 + (c :: r).length < (paddedPi i).length := by
        by_contra hge; push Not at hge
        have h0z : z (prefixLen pi u10 (k + 1)) = 0 :=
          (IsImage_eq_zero_iff zeroDelim_pi z_isImage_pi _).mpr ⟨k + 1, rfl⟩
        have hv := hpos2 (prefixLen pi u10 (k + 1) - (pos + p)) (by omega)
        rw [show pos + p + (prefixLen pi u10 (k + 1) - (pos + p)) = prefixLen pi u10 (k + 1) by omega, h0z] at hv
        exact h0 (hv ▸ List.mem_iff_getElem.mpr ⟨_, by omega, rfl⟩)
      have hpad : blockEq z (prefixLen pi u10 k) (paddedPi i) := z_blockEq_paddedPi k
      have hm1 : (i, p1) ∈ occs_f := (hoccs_f (i, p1)).mpr ⟨hp1_gt0, hp1_end, fun t ht => by
        have hlt1 : p1 + t < (paddedPi i).length := by omega
        rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem ht]
        congr 1
        have h1 := hpad (p1 + t) hlt1
        have h2 := hpos1 t ht
        rw [show prefixLen pi u10 k + (p1 + t) = pos + t by omega] at h1
        exact h1.symm.trans h2⟩
      have hm2 : (i, p2) ∈ occs_f := (hoccs_f (i, p2)).mpr ⟨by omega, hp2_end, fun t ht => by
        have hlt2 : p2 + t < (paddedPi i).length := by omega
        rw [List.getElem?_eq_getElem hlt2, List.getElem?_eq_getElem ht]
        congr 1
        have h1 := hpad (p2 + t) hlt2
        have h2 := hpos2 t ht
        rw [show prefixLen pi u10 k + (p2 + t) = pos + p + t by omega] at h1
        exact h1.symm.trans h2⟩
      have := hrep_f (i, p1) hm1 (i, p2) hm2 rfl (by omega) (by omega)
      simpa [show p2 - p1 = p by omega] using this

/-! ### `cornerB` bilateral & repetition bounds for `IsChainU10` lifts -/

/-- Any L-shaped 3-edge relation `{(u, v), (u, w), (x, v)}` (`u ≠ x`, `v ≠ w`), if symmetric,
    has `u = v`, `w = x`, and diagonal `{u}` of cardinality 1. -/
lemma lshape_sym_diag {u x v w : Fin 5} (hux : u ≠ x) (hvw : v ≠ w)
    (hsym : ∀ a b : Fin 5,
      ((a = u ∧ b = v) ∨ (a = u ∧ b = w) ∨ (a = x ∧ b = v)) ↔
      ((b = u ∧ a = v) ∨ (b = u ∧ a = w) ∨ (b = x ∧ a = v))) :
    u = v ∧ w = x := by
  have h1 := (hsym u v).mp (Or.inl ⟨rfl, rfl⟩)
  have h2 := (hsym u w).mp (Or.inr (Or.inl ⟨rfl, rfl⟩))
  rcases h1 with ⟨hvu, _⟩ | ⟨hvu, huw⟩ | ⟨hvx, huv⟩
  · subst hvu
    rcases h2 with ⟨hwv, _⟩ | ⟨hwv, _⟩ | ⟨hwx, _⟩
    · exact absurd hwv hvw.symm
    · exact absurd hwv hvw.symm
    · exact ⟨rfl, hwx⟩
  · exact absurd (hvu.trans huw) hvw
  · exact absurd (huv.trans hvx) hux

open Classical in
lemma cornerB_chain_sound {u : List (Fin 10)} (hch : IsChainU10 u)
    (sx py : List (Fin 5)) (hnsx : (0 : Fin 5) ∉ sx) (hnpy : (0 : Fin 5) ∉ py)
    (hL : 2 ≤ (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: (sx ++ applyPi u ++ [0] ++ py))).card)
    (hR : 2 ≤ (Finset.univ.filter fun b : Fin 5 => IsFactor z ((sx ++ applyPi u ++ [0] ++ py) ++ [b])).card) :
    let w := sx ++ applyPi u ++ [0] ++ py
    (((Finset.univ.filter fun ab : Fin 5 × Fin 5 => IsFactor z (ab.1 :: w ++ [ab.2])).card : ℤ) -
      (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: w)).card -
      (Finset.univ.filter fun b : Fin 5 => IsFactor z (w ++ [b])).card + 1 =
      if w.reverse = w then ((Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: w ++ [a])).card : ℤ) - 1 else 0) ∧
    (∀ p : ℕ, 1 ≤ p → p < w.length →
      (∃ pos : ℕ, blockEq z pos w ∧ blockEq z (pos + p) w) → 17 * w.length ≤ 18 * p) := by
  classical
  dsimp only
  set w := sx ++ applyPi u ++ [0] ++ py
  obtain ⟨i0, j0, k, v0, t, hsym, hB, hcv, hret⟩ := hch
  let i : Fin 9 := ⟨(i0.val + t) % 9, Nat.mod_lt _ (by omega)⟩
  let j : Fin 9 := ⟨(j0.val + t) % 9, Nat.mod_lt _ (by omega)⟩
  have hrec_z : ∀ s, IsFactor z s → ∃ a b : Fin 5, IsFactor z (a :: s ++ [b]) := by
    intro s hs
    obtain ⟨R, hRs⟩ := z_uniformly_recurrent s hs
    obtain ⟨m, hm1, _, hbm⟩ := hRs 1
    refine ⟨z (m - 1), z (m + s.length), m - 1, ?_⟩
    rw [List.cons_append, blockEq_cons, blockEq_append, blockEq_singleton]
    exact ⟨rfl, by rwa [show m - 1 + 1 = m by omega], by rw [show m - 1 + 1 + s.length = m + s.length by omega]⟩
  have hbil_iff : ∀ la rb : Fin 5, IsFactor z (la :: w ++ [rb]) ↔
      ∃ a b : Fin 10, cornerB i j k a b = true ∧
        matchSuffixGen sx (pi a) = some la ∧ matchPrefixGen py ((pi b).tail ++ [0]) = some rb := by
    intro la rb
    rw [show la :: w ++ [rb] = la :: (sx ++ u.flatMap pi ++ [0] ++ py ++ [rb]) by
      simp [w, applyPi, List.append_assoc]]
    rw [IsImage_bilat_iff zeroDelim_pi z_isImage_pi u sx py hnsx hnpy la rb]
    constructor
    · rintro ⟨a, b, hfac, hs, hp⟩
      exact ⟨a, b, (hB a b).mp (by simpa [List.append_assoc] using hfac), hs, hp⟩
    · rintro ⟨a, b, hbab, hs, hp⟩
      exact ⟨a, b, by simpa [List.append_assoc] using (hB a b).mpr hbab, hs, hp⟩
  have hL_eq : (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: w)) =
      (Finset.univ.filter fun a : Fin 5 => ∃ b, IsFactor z (a :: w ++ [b])) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; obtain ⟨_, b, hb⟩ := hrec_z (a :: w) h
      exact ⟨b, IsFactor_of_append_left (show IsFactor z ([_] ++ (a :: w ++ [b])) from hb)⟩
    · rintro ⟨b, hb⟩; exact IsFactor_of_append_right hb
  have hR_eq : (Finset.univ.filter fun b : Fin 5 => IsFactor z (w ++ [b])) =
      (Finset.univ.filter fun b : Fin 5 => ∃ a, IsFactor z (a :: w ++ [b])) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; obtain ⟨a, _, ha⟩ := hrec_z (w ++ [b]) h
      exact ⟨a, IsFactor_of_append_right (show IsFactor z ((a :: w ++ [b]) ++ [_]) by simpa [List.append_assoc] using ha)⟩
    · rintro ⟨a, ha⟩; exact IsFactor_of_append_left (show IsFactor z ([a] ++ (w ++ [b])) from ha)
  have hL_cond : ∃ l1 l2 : Fin 5, l1 ≠ l2 ∧
      (∃ a1 b1, cornerB i j k a1 b1 = true ∧ matchSuffixGen sx (pi a1) = some l1 ∧ (matchPrefixGen py ((pi b1).tail ++ [0])).isSome) ∧
      (∃ a2 b2, cornerB i j k a2 b2 = true ∧ matchSuffixGen sx (pi a2) = some l2 ∧ (matchPrefixGen py ((pi b2).tail ++ [0])).isSome) := by
    obtain ⟨l1, hl1, l2, hl2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: w)).card)
    rw [hL_eq] at hl1 hl2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl1 hl2
    obtain ⟨r1, hr1⟩ := hl1; obtain ⟨r2, hr2⟩ := hl2
    obtain ⟨a1, b1, hb1, hm1, hp1⟩ := (hbil_iff l1 r1).mp hr1
    obtain ⟨a2, b2, hb2, hm2, hp2⟩ := (hbil_iff l2 r2).mp hr2
    exact ⟨l1, l2, hne, ⟨a1, b1, hb1, hm1, by rw [hp1]; rfl⟩, ⟨a2, b2, hb2, hm2, by rw [hp2]; rfl⟩⟩
  have hR_cond : ∃ r1 r2 : Fin 5, r1 ≠ r2 ∧
      (∃ a1 b1, cornerB i j k a1 b1 = true ∧ (matchSuffixGen sx (pi a1)).isSome ∧ matchPrefixGen py ((pi b1).tail ++ [0]) = some r1) ∧
      (∃ a2 b2, cornerB i j k a2 b2 = true ∧ (matchSuffixGen sx (pi a2)).isSome ∧ matchPrefixGen py ((pi b2).tail ++ [0]) = some r2) := by
    obtain ⟨r1, hr1, r2, hr2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun b : Fin 5 => IsFactor z (w ++ [b])).card)
    rw [hR_eq] at hr1 hr2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
    obtain ⟨l1, hl1⟩ := hr1; obtain ⟨l2, hl2⟩ := hr2
    obtain ⟨a1, b1, hb1, hm1, hp1⟩ := (hbil_iff l1 r1).mp hl1
    obtain ⟨a2, b2, hb2, hm2, hp2⟩ := (hbil_iff l2 r2).mp hl2
    exact ⟨r1, r2, hne, ⟨a1, b1, hb1, by rw [hm1]; rfl, hp1⟩, ⟨a2, b2, hb2, by rw [hm2]; rfl, hp2⟩⟩
  obtain ⟨hsx_eq, hpy_eq, hsx_len, hpy_len⟩ := cornerB_pi_len_and_bilat i j k sx py hL_cond hR_cond
  obtain ⟨hli_ne, hl9_ne, hl_diff, hpi_i, hpi_9⟩ := pi_lcs_diff_letters i
  obtain ⟨hrj_ne, hr9_ne, hr_diff, hpj_j, hpj_9⟩ := pi_lcs_diff_letters j
  obtain ⟨li, hli⟩ := Option.ne_none_iff_exists'.mp hli_ne
  obtain ⟨l9, hl9⟩ := Option.ne_none_iff_exists'.mp hl9_ne
  obtain ⟨rj, hrj⟩ := Option.ne_none_iff_exists'.mp hrj_ne
  obtain ⟨r9, hr9⟩ := Option.ne_none_iff_exists'.mp hr9_ne
  have hli_l9 : li ≠ l9 := fun h => hl_diff (by rw [hli, hl9, h])
  have hrj_r9 : rj ≠ r9 := fun h => hr_diff (by rw [hrj, hr9, h])
  have hms_i : matchSuffixGen sx (pi ⟨i.val, by omega⟩) = some li := hsx_eq ▸ hli
  have hms_9 : matchSuffixGen sx (pi 9) = some l9 := hsx_eq ▸ hl9
  have hmp_j : matchPrefixGen py ((pi ⟨j.val, by omega⟩).tail ++ [0]) = some rj := by
    rw [hpy_eq, hpj_j]; exact hrj
  have hmp_9 : matchPrefixGen py ((pi 9).tail ++ [0]) = some r9 := by
    rw [hpy_eq, hpj_9]; exact hr9
  have hLshape : ∃ (uL xL vR wR : Fin 5), uL ≠ xL ∧ vR ≠ wR ∧
      ∀ a b : Fin 5, IsFactor z (a :: w ++ [b]) ↔
        (a = uL ∧ b = vR) ∨ (a = uL ∧ b = wR) ∨ (a = xL ∧ b = vR) := by
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hk_cases with rfl | rfl | rfl | rfl
    · refine ⟨li, l9, rj, r9, hli_l9, hrj_r9, fun a b => ?_⟩
      rw [hbil_iff]; constructor
      · rintro ⟨u1, v1, hcb, hmu, hmv⟩
        simp only [cornerB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcb
        rcases hcb with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
        · rw [hms_i] at hmu; rw [hmp_j] at hmv; left; exact ⟨(Option.some.inj hmu).symm, (Option.some.inj hmv).symm⟩
        · rw [hms_i] at hmu; rw [hmp_9] at hmv; right; left; exact ⟨(Option.some.inj hmu).symm, (Option.some.inj hmv).symm⟩
        · rw [hms_9] at hmu; rw [hmp_j] at hmv; right; right; exact ⟨(Option.some.inj hmu).symm, (Option.some.inj hmv).symm⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, by simp [cornerB], hms_i, hmp_j⟩
        · exact ⟨⟨i.val, by omega⟩, 9, by simp [cornerB], hms_i, hmp_9⟩
        · exact ⟨9, ⟨j.val, by omega⟩, by simp [cornerB], hms_9, hmp_j⟩
    · refine ⟨l9, li, r9, rj, hli_l9.symm, hrj_r9.symm, fun a b => ?_⟩
      rw [hbil_iff]; constructor
      · rintro ⟨u1, v1, hcb, hmu, hmv⟩
        simp only [cornerB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcb
        rcases hcb with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
        · rw [hms_i] at hmu; rw [hmp_9] at hmv; right; right; exact ⟨(Option.some.inj hmu).symm, (Option.some.inj hmv).symm⟩
        · rw [hms_9] at hmu; rw [hmp_j] at hmv; right; left; exact ⟨(Option.some.inj hmu).symm, (Option.some.inj hmv).symm⟩
        · rw [hms_9] at hmu; rw [hmp_9] at hmv; left; exact ⟨(Option.some.inj hmu).symm, (Option.some.inj hmv).symm⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨9, 9, by simp [cornerB], hms_9, hmp_9⟩
        · exact ⟨9, ⟨j.val, by omega⟩, by simp [cornerB], hms_9, hmp_j⟩
        · exact ⟨⟨i.val, by omega⟩, 9, by simp [cornerB], hms_i, hmp_9⟩
    · refine ⟨li, l9, r9, rj, hli_l9, hrj_r9.symm, fun a b => ?_⟩
      rw [hbil_iff]; constructor
      · rintro ⟨u1, v1, hcb, hmu, hmv⟩
        simp only [cornerB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcb
        rcases hcb with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
        · rw [hms_i] at hmu; rw [hmp_j] at hmv; right; left; exact ⟨(Option.some.inj hmu).symm, (Option.some.inj hmv).symm⟩
        · rw [hms_i] at hmu; rw [hmp_9] at hmv; left; exact ⟨(Option.some.inj hmu).symm, (Option.some.inj hmv).symm⟩
        · rw [hms_9] at hmu; rw [hmp_9] at hmv; right; right; exact ⟨(Option.some.inj hmu).symm, (Option.some.inj hmv).symm⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨i.val, by omega⟩, 9, by simp [cornerB], hms_i, hmp_9⟩
        · exact ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, by simp [cornerB], hms_i, hmp_j⟩
        · exact ⟨9, 9, by simp [cornerB], hms_9, hmp_9⟩
    · refine ⟨l9, li, rj, r9, hli_l9.symm, hrj_r9, fun a b => ?_⟩
      rw [hbil_iff]; constructor
      · rintro ⟨u1, v1, hcb, hmu, hmv⟩
        simp only [cornerB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcb
        rcases hcb with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
        · rw [hms_i] at hmu; rw [hmp_j] at hmv; right; right; exact ⟨(Option.some.inj hmu).symm, (Option.some.inj hmv).symm⟩
        · rw [hms_9] at hmu; rw [hmp_j] at hmv; left; exact ⟨(Option.some.inj hmu).symm, (Option.some.inj hmv).symm⟩
        · rw [hms_9] at hmu; rw [hmp_9] at hmv; right; left; exact ⟨(Option.some.inj hmu).symm, (Option.some.inj hmv).symm⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨9, ⟨j.val, by omega⟩, by simp [cornerB], hms_9, hmp_j⟩
        · exact ⟨9, 9, by simp [cornerB], hms_9, hmp_9⟩
        · exact ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, by simp [cornerB], hms_i, hmp_j⟩
  constructor
  · obtain ⟨uL, xL, vR, wR, hux, hvw, hE⟩ := hLshape
    have hcardL : (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: w)).card = 2 := by
      rw [hL_eq]
      have hset : (Finset.univ.filter fun a : Fin 5 => ∃ b, IsFactor z (a :: w ++ [b])) = {uL, xL} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, hE]
        constructor
        · rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨vR, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨vR, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      rw [hset, Finset.card_pair hux]
    have hcardR : (Finset.univ.filter fun b : Fin 5 => IsFactor z (w ++ [b])).card = 2 := by
      rw [hR_eq]
      have hset : (Finset.univ.filter fun b : Fin 5 => ∃ a, IsFactor z (a :: w ++ [b])) = {vR, wR} := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, hE]
        constructor
        · rintro ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
        · rintro (rfl | rfl)
          · exact ⟨uL, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨uL, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      rw [hset, Finset.card_pair hvw]
    have hcardE : (Finset.univ.filter fun ab : Fin 5 × Fin 5 => IsFactor z (ab.1 :: w ++ [ab.2])).card = 3 := by
      have hset : (Finset.univ.filter fun ab : Fin 5 × Fin 5 => IsFactor z (ab.1 :: w ++ [ab.2])) =
          {(uL, vR), (uL, wR), (xL, vR)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq, hE]
      rw [hset, Finset.card_insert_of_notMem (by simp [hvw, hux]), Finset.card_pair (by simp [hux])]
    rw [hcardE, hcardL, hcardR]
    split_ifs with hpal
    · have hsymE : ∀ a b : Fin 5,
          ((a = uL ∧ b = vR) ∨ (a = uL ∧ b = wR) ∨ (a = xL ∧ b = vR)) ↔
          ((b = uL ∧ a = vR) ∨ (b = uL ∧ a = wR) ∨ (b = xL ∧ a = vR)) := by
        intro a b; rw [← hE a b, ← hE b a]
        constructor <;> intro hf
        · simpa [List.reverse_append, hpal, List.append_assoc] using z_rev_closed _ hf
        · simpa [List.reverse_append, hpal, List.append_assoc] using z_rev_closed _ hf
      obtain ⟨rfl, rfl⟩ := lshape_sym_diag hux hvw hsymE
      have hsetD : (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: w ++ [a])) = {uL} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hE]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
          · rfl
          · exact absurd h hux
          · exact absurd h.symm hux
        · rintro rfl; left; exact ⟨rfl, rfl⟩
      rw [hsetD, Finset.card_singleton]; norm_num
    · norm_num
  · intro p hp hp_lt ⟨pos, hpos1, hpos2⟩
    obtain ⟨q1, hq1, hu1⟩ := IsImage_zero_occ_decode zeroDelim_pi z_isImage_pi u sx py pos hpos1
    obtain ⟨q2, hq2, hu2⟩ := IsImage_zero_occ_decode zeroDelim_pi z_isImage_pi u sx py (pos + p) hpos2
    have hq12 : q1 < q2 := by
      by_contra hge; push Not at hge
      have : prefixLen pi u10 q2 ≤ prefixLen pi u10 q1 := by
        by_cases he : q1 = q2
        · subst he; exact le_rfl
        · exact le_of_lt (prefixLen_strictMono zeroDelim_pi.pos u10 (by omega))
      omega
    have hex : ∃ d : ℕ, 1 ≤ d ∧ q1 + d ≤ q2 ∧ blockEq u10 (q1 + d) u :=
      ⟨q2 - q1, by omega, by omega, by rwa [show q1 + (q2 - q1) = q2 by omega]⟩
    let d := Nat.find hex
    have hd_spec := Nat.find_spec hex
    have hr_ret : isRetWord u10 u (slice u10 q1 d) :=
      ⟨q1, q1 + d, by omega, hu1, hd_spec.2.2, fun s hs1 hs2 hbs =>
        Nat.find_min hex (show s - q1 < d by omega) ⟨by omega, by omega, by rwa [show q1 + (s - q1) = s by omega]⟩,
        by simp⟩
    obtain ⟨r0, hchk, hle0⟩ := hret (slice u10 q1 d) hr_ret
    have hbound : 17 * Vec10.aChain i0.val j0.val (0 + t) ≤
        Vec10.hDot (Vec10.sub (Vec10.scale 18 (Vec10.countVec (slice u10 q1 d)))
          (Vec10.scale 17 (Vec10.chainV i0.val j0.val 0 v0 t))) :=
      le_trans (Vec10.checkChain_sound i0.val j0.val 60 0 v0 r0 hchk t) (Vec10.hDot_sub_mono_r hle0)
    rw [Nat.zero_add, ← hcv, Vec10.hDot_sub_scale, Vec10.hDot_countVec, Vec10.hDot_countVec] at hbound
    have hr_le_p : (applyPi (slice u10 q1 d)).length ≤ p := by
      have hp_eq : p = (applyPi (slice u10 q1 (q2 - q1))).length := by
        have := IsImage_flatMap_len (θ := pi) (x := u10) q1 (q2 - q1)
        rw [show q1 + (q2 - q1) = q2 by omega] at this
        change p = ((slice u10 q1 (q2 - q1)).flatMap pi).length; omega
      rw [hp_eq, show q2 - q1 = d + (q2 - (q1 + d)) by omega, slice_add u10 q1 d (q2 - (q1 + d)),
        applyPi_append, List.length_append]
      omega
    have ha_eq : Vec10.aChain i0.val j0.val t = (sx.length : ℤ) + 1 + (py.length : ℤ) := by
      have hlcs_nonneg : ∀ n : ℕ, 0 ≤ Vec10.lcsPi n := by
        intro n; match n with | 0|1|2|3|4|5|6|7|8 => decide | _ + 9 => simp [Vec10.lcsPi]
      simp only [Vec10.aChain, hsx_len, hpy_len, i, j]
      rw [Int.toNat_of_nonneg (hlcs_nonneg _), Int.toNat_of_nonneg (hlcs_nonneg _)]
    have hw_len : w.length = sx.length + (applyPi u).length + 1 + py.length := by simp [w]; omega
    rw [ha_eq] at hbound
    have h17_int : (17 : ℤ) * (w.length : ℤ) ≤ 18 * (p : ℤ) := by
      have hr_int : ((applyPi (slice u10 q1 d)).length : ℤ) ≤ (p : ℤ) := by exact_mod_cast hr_le_p
      have hw_int : (w.length : ℤ) = (sx.length : ℤ) + ((applyPi u).length : ℤ) + 1 + (py.length : ℤ) := by
        exact_mod_cast hw_len
      linarith
    exact_mod_cast h17_int

/-! ### Empty factor `w = []` bilateral check on `z` -/

lemma z_bigram_iff (a b : Fin 5) :
    IsFactor z [a, b] ↔ ∃ i : Fin 10, [a, b] <:+: paddedPi i := by
  constructor
  · rintro ⟨j, hj⟩
    have ha : z j = a := by simpa using hj 0 (by simp)
    have hb : z (j + 1) = b := by simpa using hj 1 (by simp)
    obtain ⟨k, hk1, hk2⟩ := isImage_find_block zeroDelim_pi.pos u10 j
    let pos := j - prefixLen pi u10 k
    have hstep : prefixLen pi u10 (k + 1) = prefixLen pi u10 k + (pi (u10 k)).length := rfl
    have hpad_len : (paddedPi (u10 k)).length = (pi (u10 k)).length + 1 := paddedPi_length (u10 k)
    have hpad := z_blockEq_paddedPi k
    refine ⟨u10 k, (paddedPi (u10 k)).take pos, (paddedPi (u10 k)).drop (pos + 2), ?_⟩
    have htake_len : ((paddedPi (u10 k)).take pos).length = pos := List.length_take_of_le (by omega)
    apply List.ext_getElem (by simp only [List.length_append, htake_len, List.length_cons, List.length_nil, List.length_drop]; omega)
    intro t h1 h2
    by_cases ht2 : t < pos + 2
    · rw [List.getElem_append_left (by simp only [List.length_append, htake_len, List.length_cons, List.length_nil]; omega)]
      by_cases ht1 : t < pos
      · rw [List.getElem_append_left (by rw [htake_len]; exact ht1), List.getElem_take]
      · rw [List.getElem_append_right (by rw [htake_len]; omega)]
        simp only [htake_len]
        have h0 : t = pos ∨ t = pos + 1 := by omega
        rcases h0 with rfl | rfl
        · simp only [Nat.sub_self, List.getElem_cons_zero]
          have := hpad pos (by omega); rw [show prefixLen pi u10 k + pos = j by omega] at this
          exact ha.symm.trans this
        · simp only [show pos + 1 - pos = 1 by omega, List.getElem_cons_succ, List.getElem_cons_zero]
          have := hpad (pos + 1) (by omega); rw [show prefixLen pi u10 k + (pos + 1) = j + 1 by omega] at this
          exact hb.symm.trans this
    · rw [List.getElem_append_right (by simp only [List.length_append, htake_len, List.length_cons, List.length_nil]; omega)]
      simp only [List.length_append, htake_len, List.length_cons, List.length_nil, List.getElem_drop]
      congr 1; omega
  · rintro ⟨i, hinf⟩
    obtain ⟨k, hk⟩ := u10_all_letters i
    have hik : u10 k = i := blockEq_singleton.mp hk
    have hpad : IsFactor z (paddedPi i) := ⟨prefixLen pi u10 k, hik ▸ z_blockEq_paddedPi k⟩
    exact IsFactor_of_infix hinf hpad

def zBigramMask : Nat :=
  (List.finRange 5).foldl (fun acc a =>
    (List.finRange 5).foldl (fun acc2 b =>
      if (List.finRange 10).any (fun i => [a, b] <:+: paddedPi i) then
        acc2 ||| (1 <<< (a.val * 5 + b.val))
      else acc2) acc) 0

lemma zBigramMask_testBit : ∀ a b : Fin 5,
    zBigramMask.testBit (a.val * 5 + b.val) = (List.finRange 10).any (fun i => [a, b] <:+: paddedPi i) := by
  decide

lemma check_zBigram : checkBilatMask zBigramMask true = true := by decide

/-! ### Final Connection to `part4_full.lean` and `part5_critexp.lean` -/

lemma z_all_letters (a : Fin 5) : IsFactor z [a] := by
  have hpi : ∀ c : Fin 10, IsFactor z (pi c) := by
    intro c; obtain ⟨k, hk⟩ := u10_all_letters c
    exact ⟨prefixLen pi u10 k, by simpa using IsImage_blockEq_flatMap z_isImage_pi k [c] hk⟩
  by_cases ha1 : a = 1
  · subst ha1
    exact IsFactor_of_infix ⟨[0], [], by decide⟩ (hpi 0)
  · have hmem : a ∈ pi 6 := by fin_cases a <;> first | exact absurd rfl ha1 | decide
    obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.mp hmem
    exact IsFactor_of_infix ⟨(pi 6).take j, (pi 6).drop (j + 1), by
      rw [← hja, List.take_append_getElem hj, List.take_append_drop]⟩ (hpi 6)

open Classical in
lemma z_bispecial_both (w : List (Fin 5)) (hw : IsFactor z w)
    (hL : 2 ≤ (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: w)).card)
    (hR : 2 ≤ (Finset.univ.filter fun b : Fin 5 => IsFactor z (w ++ [b])).card) :
    (((Finset.univ.filter fun ab : Fin 5 × Fin 5 => IsFactor z (ab.1 :: w ++ [ab.2])).card : ℤ) -
      (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: w)).card -
      (Finset.univ.filter fun b : Fin 5 => IsFactor z (w ++ [b])).card + 1 =
      if w.reverse = w then ((Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: w ++ [a])).card : ℤ) - 1 else 0) ∧
    (∀ p : ℕ, 1 ≤ p → p < w.length →
      (∃ pos : ℕ, blockEq z pos w ∧ blockEq z (pos + p) w) → 17 * w.length ≤ 18 * p) := by
  classical
  by_cases hnil : w = []
  · subst hnil
    constructor
    · have hE_iff : ∀ a b : Fin 5, IsFactor z (a :: ([] : List (Fin 5)) ++ [b]) ↔
          zBigramMask.testBit (a.val * 5 + b.val) = true := by
        intro a b; simp only [List.nil_append, List.singleton_append, z_bigram_iff, zBigramMask_testBit,
          List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
      have hrec_z : ∀ s, IsFactor z s → ∃ a b : Fin 5, IsFactor z (a :: s ++ [b]) := by
        intro s hs; obtain ⟨R, hRs⟩ := z_uniformly_recurrent s hs; obtain ⟨m, hm1, _, hbm⟩ := hRs 1
        refine ⟨z (m - 1), z (m + s.length), m - 1, ?_⟩
        rw [List.cons_append, blockEq_cons, blockEq_append, blockEq_singleton]
        exact ⟨rfl, by rwa [show m - 1 + 1 = m by omega], by rw [show m - 1 + 1 + s.length = m + s.length by omega]⟩
      have hL_eq : (Finset.univ.filter fun a : Fin 5 => IsFactor z [a]) =
          (Finset.univ.filter fun a : Fin 5 => ∃ b, IsFactor z (a :: ([] : List (Fin 5)) ++ [b])) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; obtain ⟨_, b, hb⟩ := hrec_z [a] h
          exact ⟨b, IsFactor_of_append_left (show IsFactor z ([_] ++ [a, b]) from hb)⟩
        · rintro ⟨b, hb⟩; exact IsFactor_of_append_right (show IsFactor z ([a] ++ [b]) from hb)
      have hR_eq : (Finset.univ.filter fun b : Fin 5 => IsFactor z [b]) =
          (Finset.univ.filter fun b : Fin 5 => ∃ a, IsFactor z (a :: ([] : List (Fin 5)) ++ [b])) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; obtain ⟨a, _, ha⟩ := hrec_z [b] h
          exact ⟨a, IsFactor_of_append_right (show IsFactor z ([a, b] ++ [_]) by simpa using ha)⟩
        · rintro ⟨a, ha⟩; exact IsFactor_of_append_left (show IsFactor z ([a] ++ [b]) from ha)
      have hbm := checkBilatMask_sound (fun a b => IsFactor z (a :: ([] : List (Fin 5)) ++ [b]))
        zBigramMask true hE_iff check_zBigram
      rw [← hL_eq, ← hR_eq] at hbm
      simpa only [List.nil_append, List.reverse_nil, ↓reduceIte] using hbm
    · intro p _ hp; simp at hp
  · by_cases h0 : (0 : Fin 5) ∈ w
    · obtain ⟨v, sx, py, hnsx, hnpy, hw_eq, hv_fac⟩ :=
        IsImage_zero_factor_decomp zeroDelim_pi z_isImage_pi hw h0
      have hrec_z : ∀ s, IsFactor z s → ∃ a b : Fin 5, IsFactor z (a :: s ++ [b]) := by
        intro s hs; obtain ⟨R, hRs⟩ := z_uniformly_recurrent s hs; obtain ⟨m, hm1, _, hbm⟩ := hRs 1
        refine ⟨z (m - 1), z (m + s.length), m - 1, ?_⟩
        rw [List.cons_append, blockEq_cons, blockEq_append, blockEq_singleton]
        exact ⟨rfl, by rwa [show m - 1 + 1 = m by omega], by rw [show m - 1 + 1 + s.length = m + s.length by omega]⟩
      obtain ⟨l1, hl1, l2, hl2, hl12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun a : Fin 5 => IsFactor z (a :: w)).card)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl1 hl2
      obtain ⟨_, r1, hr1⟩ := hrec_z (l1 :: w) hl1
      obtain ⟨_, r2, hr2⟩ := hrec_z (l2 :: w) hl2
      have hbil1 := IsFactor_of_append_left (show IsFactor z ([_] ++ (l1 :: w ++ [r1])) from hr1)
      have hbil2 := IsFactor_of_append_left (show IsFactor z ([_] ++ (l2 :: w ++ [r2])) from hr2)
      rw [hw_eq] at hbil1 hbil2
      obtain ⟨a1, b1, hfab1, hms1, _⟩ := (IsImage_bilat_iff zeroDelim_pi z_isImage_pi v sx py hnsx hnpy l1 r1).mp
        (by simpa [List.append_assoc] using hbil1)
      obtain ⟨a2, b2, hfab2, hms2, _⟩ := (IsImage_bilat_iff zeroDelim_pi z_isImage_pi v sx py hnsx hnpy l2 r2).mp
        (by simpa [List.append_assoc] using hbil2)
      have hvL : ∃ c1 c2 : Fin 10, c1 ≠ c2 ∧ IsFactor u10 (c1 :: v) ∧ IsFactor u10 (c2 :: v) :=
        ⟨a1, a2, fun he => by rw [he, hms2] at hms1; exact hl12 (Option.some.inj hms1).symm,
          IsFactor_of_append_right (by simpa [List.append_assoc] using hfab1),
          IsFactor_of_append_right (by simpa [List.append_assoc] using hfab2)⟩
      obtain ⟨r1', hr1', r2', hr2', hr12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun b : Fin 5 => IsFactor z (w ++ [b])).card)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1' hr2'
      obtain ⟨l1', _, hl1'⟩ := hrec_z (w ++ [r1']) hr1'
      obtain ⟨l2', _, hl2'⟩ := hrec_z (w ++ [r2']) hr2'
      have hbil1' := IsFactor_of_append_right (show IsFactor z ((l1' :: w ++ [r1']) ++ [_]) by simpa [List.append_assoc] using hl1')
      have hbil2' := IsFactor_of_append_right (show IsFactor z ((l2' :: w ++ [r2']) ++ [_]) by simpa [List.append_assoc] using hl2')
      rw [hw_eq] at hbil1' hbil2'
      obtain ⟨a1', b1', hfab1', _, hmp1'⟩ := (IsImage_bilat_iff zeroDelim_pi z_isImage_pi v sx py hnsx hnpy l1' r1').mp
        (by simpa [List.append_assoc] using hbil1')
      obtain ⟨a2', b2', hfab2', _, hmp2'⟩ := (IsImage_bilat_iff zeroDelim_pi z_isImage_pi v sx py hnsx hnpy l2' r2').mp
        (by simpa [List.append_assoc] using hbil2')
      have hvR : ∃ d1 d2 : Fin 10, d1 ≠ d2 ∧ IsFactor u10 (v ++ [d1]) ∧ IsFactor u10 (v ++ [d2]) :=
        ⟨b1', b2', fun he => by rw [he, hmp2'] at hmp1'; exact hr12 (Option.some.inj hmp1').symm,
          IsFactor_of_append_left (show IsFactor u10 ([a1'] ++ (v ++ [b1'])) from hfab1'),
          IsFactor_of_append_left (show IsFactor u10 ([a2'] ++ (v ++ [b2'])) from hfab2')⟩
      rw [hw_eq] at hL hR ⊢
      rcases u10_bispecial_classify v hv_fac hvL hvR with ⟨k, rfl⟩ | hch
      · exact liftsP_sound k sx py hnsx hnpy hL hR
      · exact cornerB_chain_sound hch sx py hnsx hnpy hL hR
    · exact no0_sound w hnil h0 hL hR

end RichWordsFiveDisproof

namespace RichWordsFiveBDLGZ

/-- `blockEq x i w` means `x[i .. i + |w| - 1] = w`. -/
def blockEq (x : ℕ → Fin 5) (i : ℕ) (w : List (Fin 5)) : Prop :=
  ∀ j (hj : j < w.length), x (i + j) = w[j]

def IsFactor (x : ℕ → Fin 5) (w : List (Fin 5)) : Prop :=
  ∃ i : ℕ, blockEq x i w

def slice (x : ℕ → Fin 5) (i m : ℕ) : List (Fin 5) :=
  List.ofFn fun k : Fin m => x (i + k)

lemma slice_length (x : ℕ → Fin 5) (i m : ℕ) : (slice x i m).length = m := by
  simp [slice]

lemma slice_getElem (x : ℕ → Fin 5) (i m j : ℕ) (hj : j < m) :
    (slice x i m)[j]'(by simp [slice, hj]) = x (i + j) := by
  simp [slice]

lemma blockEq_slice (x : ℕ → Fin 5) (i m : ℕ) : blockEq x i (slice x i m) := by
  intro j hj; simp [slice]

lemma slice_eq_of_blockEq {x : ℕ → Fin 5} {i : ℕ} {w : List (Fin 5)} (h : blockEq x i w) :
    slice x i w.length = w := by
  apply List.ext_getElem (by simp [slice])
  intro j h1 h2; simp [slice, h j h2]

lemma slice_add (x : ℕ → Fin 5) (i a b : ℕ) :
    slice x i (a + b) = slice x i a ++ slice x (i + a) b := by
  apply List.ext_getElem (by simp [slice])
  intro j h1 h2
  simp only [slice, List.getElem_ofFn]
  by_cases hja : j < a
  · rw [List.getElem_append_left (by simp [hja])]; simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_ofFn, List.getElem_ofFn]
    congr 1; omega

lemma slice_isFactor (x : ℕ → Fin 5) (i m : ℕ) : IsFactor x (slice x i m) :=
  ⟨i, blockEq_slice x i m⟩

lemma isFactor_of_infix {x : ℕ → Fin 5} {u v : List (Fin 5)} (huv : u <:+: v) (hv : IsFactor x v) :
    IsFactor x u := by
  rcases huv with ⟨p, s, rfl⟩
  rcases hv with ⟨i, hi⟩
  refine ⟨i + p.length, fun j hj => ?_⟩
  have h1 := hi (p.length + j) (by simp; omega)
  rw [← Nat.add_assoc] at h1
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)] at h1
  simpa using h1

/-- Finite set of all factors of `x` of length `n`. -/
noncomputable def factorSet (x : ℕ → Fin 5) (n : ℕ) : Finset (List (Fin 5)) := by
  classical
  exact ((Fintype.piFinset fun _ : Fin n => (Finset.univ : Finset (Fin 5))).image List.ofFn).filter
    (IsFactor x)

lemma mem_factorSet_iff (x : ℕ → Fin 5) (n : ℕ) (w : List (Fin 5)) :
    w ∈ factorSet x n ↔ w.length = n ∧ IsFactor x w := by
  classical
  unfold factorSet
  simp only [Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_univ,
    implies_true, true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, hf⟩; exact ⟨by simp, hf⟩
  · rintro ⟨hlen, hf⟩
    refine ⟨⟨fun k : Fin n => w[k.val]'(by omega), ?_⟩, hf⟩
    apply List.ext_getElem (by simp [hlen])
    intro j h1 h2; simp

lemma factorSet_card_ge_one (x : ℕ → Fin 5) (n : ℕ) : 1 ≤ (factorSet x n).card := by
  exact Finset.card_pos.mpr ⟨slice x 0 n, (mem_factorSet_iff x n _).mpr ⟨slice_length x 0 n, slice_isFactor x 0 n⟩⟩

noncomputable def palSet (x : ℕ → Fin 5) (n : ℕ) : Finset (List (Fin 5)) := by
  classical
  exact (factorSet x n).filter (fun w => w.reverse = w)

lemma mem_palSet_iff (x : ℕ → Fin 5) (n : ℕ) (w : List (Fin 5)) :
    w ∈ palSet x n ↔ w.length = n ∧ IsFactor x w ∧ w.reverse = w := by
  classical
  simp [palSet, mem_factorSet_iff, and_assoc]

noncomputable def leftExt (x : ℕ → Fin 5) (u : List (Fin 5)) : Finset (Fin 5) := by
  classical
  exact Finset.univ.filter fun a => IsFactor x (a :: u)

noncomputable def rightExt (x : ℕ → Fin 5) (u : List (Fin 5)) : Finset (Fin 5) := by
  classical
  exact Finset.univ.filter fun b => IsFactor x (u ++ [b])

noncomputable def bilatExt (x : ℕ → Fin 5) (u : List (Fin 5)) : Finset (Fin 5 × Fin 5) := by
  classical
  exact Finset.univ.filter fun p => IsFactor x (p.1 :: u ++ [p.2])

noncomputable def palExt (x : ℕ → Fin 5) (u : List (Fin 5)) : Finset (Fin 5) := by
  classical
  exact Finset.univ.filter fun a => IsFactor x (a :: u ++ [a])

lemma leftExt_nonempty (x : ℕ → Fin 5) (hRec : ∀ w, IsFactor x w → ∃ i, 1 ≤ i ∧ blockEq x i w)
    {u : List (Fin 5)} (hu : IsFactor x u) : (leftExt x u).Nonempty := by
  classical
  obtain ⟨i, hi1, hi⟩ := hRec u hu
  refine ⟨x (i - 1), ?_⟩
  simp only [leftExt, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨i - 1, fun j hj => ?_⟩
  cases j with
  | zero => simp
  | succ j' =>
    have hj' : j' < u.length := by simp at hj; omega
    have h := hi j' hj'
    rw [show i - 1 + (j' + 1) = i + j' by omega]; exact h

lemma rightExt_nonempty (x : ℕ → Fin 5) {u : List (Fin 5)} (hu : IsFactor x u) :
    (rightExt x u).Nonempty := by
  classical
  obtain ⟨i, hi⟩ := hu
  refine ⟨x (i + u.length), ?_⟩
  simp only [rightExt, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨i, fun j hj => ?_⟩
  by_cases hju : j < u.length
  · rw [List.getElem_append_left hju]; exact hi j hju
  · have hjeq : j = u.length := by simp at hj; omega
    subst hjeq; simp

lemma palExt_eq_leftExt_of_card_one (x : ℕ → Fin 5)
    (hRev : ∀ w, IsFactor x w → IsFactor x w.reverse)
    (hRec : ∀ w, IsFactor x w → ∃ i, 1 ≤ i ∧ blockEq x i w)
    {u : List (Fin 5)} (hu : IsFactor x u) (hpal : u.reverse = u)
    (h1 : (leftExt x u).card = 1) :
    (bilatExt x u).card = 1 ∧ (palExt x u).card = 1 := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
  have ha_mem : a ∈ leftExt x u := by simp [ha]
  have hau : IsFactor x (a :: u) := by simpa [leftExt] using ha_mem
  have hua : IsFactor x (u ++ [a]) := by
    have := hRev (a :: u) hau; simpa [hpal] using this
  have hr_eq : rightExt x u = {a} := by
    ext b; simp only [rightExt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hub
      have := hRev (u ++ [b]) hub
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, hpal] at this
      have hb : b ∈ leftExt x u := by simpa [leftExt] using this
      rw [ha, Finset.mem_singleton] at hb; exact hb
    · rintro rfl; exact hua
  have hbil_sub : bilatExt x u = {(a, a)} := by
    ext ⟨c, d⟩
    simp only [bilatExt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · intro hcd
      have hc : IsFactor x (c :: u) := isFactor_of_infix ⟨[], [d], by simp⟩ hcd
      have hd : IsFactor x (u ++ [d]) := isFactor_of_infix ⟨[c], [], by simp⟩ hcd
      have hc' : c ∈ leftExt x u := by simpa [leftExt] using hc
      have hd' : d ∈ rightExt x u := by simpa [rightExt] using hd
      rw [ha, Finset.mem_singleton] at hc'
      rw [hr_eq, Finset.mem_singleton] at hd'
      exact ⟨hc', hd'⟩
    · rintro ⟨hc, hd⟩
      rw [hc, hd]
      obtain ⟨i, hi⟩ := hau
      have hub_d : IsFactor x (u ++ [x (i + 1 + u.length)]) := by
        refine ⟨i + 1, fun j hj => ?_⟩
        by_cases hju : j < u.length
        · rw [List.getElem_append_left hju]
          have := hi (j + 1) (by simp; omega)
          rw [show i + (j + 1) = i + 1 + j by omega] at this
          simpa using this
        · have hjeq : j = u.length := by simp at hj; omega
          subst hjeq; simp
      have hdm : x (i + 1 + u.length) ∈ rightExt x u := by simpa [rightExt] using hub_d
      rw [hr_eq, Finset.mem_singleton] at hdm
      refine ⟨i, fun j hj => ?_⟩
      cases j with
      | zero =>
        have h0 := hi 0 (by simp)
        simpa [List.cons_append] using h0
      | succ j' =>
        by_cases hju : j' < u.length
        · have := hi (j' + 1) (by simp; omega)
          simpa [List.getElem_append_left hju] using this
        · have hjeq : j' = u.length := by simp at hj; omega
          subst hjeq
          have : (a :: u ++ [a])[u.length + 1]'hj = a := by simp
          rw [this, ← hdm]; congr 1; omega
  have hpal_sub : palExt x u = {a} := by
    ext c; simp only [palExt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hmem : (c, c) ∈ bilatExt x u ↔ IsFactor x (c :: u ++ [c]) := by
      simp [bilatExt]
    rw [← hmem, hbil_sub, Finset.mem_singleton, Prod.mk.injEq, and_self]
  simp [hbil_sub, hpal_sub]

/-- For every `u ∈ F(x)`, bilateral multiplicity `m(u) = |palExt u| - 1` (if pal) else `0`. -/
lemma bilat_mult_eq (x : ℕ → Fin 5)
    (hRev : ∀ w, IsFactor x w → IsFactor x w.reverse)
    (hRec : ∀ w, IsFactor x w → ∃ i, 1 ≤ i ∧ blockEq x i w)
    (hBilat : ∀ u : List (Fin 5), IsFactor x u →
      2 ≤ (leftExt x u).card → 2 ≤ (rightExt x u).card →
      ((bilatExt x u).card : ℤ) - (leftExt x u).card - (rightExt x u).card + 1 =
        if u.reverse = u then ((palExt x u).card : ℤ) - 1 else 0)
    {u : List (Fin 5)} (hu : IsFactor x u) :
    ((bilatExt x u).card : ℤ) - (leftExt x u).card - (rightExt x u).card + 1 =
      if u.reverse = u then ((palExt x u).card : ℤ) - 1 else 0 := by
  classical
  have hLpos : 1 ≤ (leftExt x u).card := Finset.card_pos.mpr (leftExt_nonempty x hRec hu)
  have hRpos : 1 ≤ (rightExt x u).card := Finset.card_pos.mpr (rightExt_nonempty x hu)
  by_cases hL2 : 2 ≤ (leftExt x u).card
  · by_cases hR2 : 2 ≤ (rightExt x u).card
    · exact hBilat u hu hL2 hR2
    · have hR1 : (rightExt x u).card = 1 := by omega
      have hnpal : u.reverse ≠ u := by
        intro hp
        have hEq : (leftExt x u).card = (rightExt x u).card := by
          apply Finset.card_bij (fun a _ => a)
          · intro a ha; simp only [leftExt, rightExt, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            have := hRev (a :: u) ha; simpa [hp] using this
          · intro _ _ _ _ h; exact h
          · intro b hb; refine ⟨b, ?_, rfl⟩
            simp only [leftExt, rightExt, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            have := hRev (u ++ [b]) hb; simpa [hp] using this
        omega
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hR1
      have hcard_eq : (bilatExt x u).card = (leftExt x u).card := by
        apply Finset.card_bij (fun p _ => p.1)
        · intro ⟨c, d⟩ hcd
          simp only [bilatExt, leftExt, Finset.mem_filter, Finset.mem_univ, true_and] at hcd ⊢
          exact isFactor_of_infix ⟨[], [d], by simp⟩ hcd
        · intro ⟨c1, d1⟩ h1 ⟨c2, d2⟩ h2 hc
          simp only [bilatExt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          have hd1 : d1 ∈ rightExt x u := by
            simp only [rightExt, Finset.mem_filter, Finset.mem_univ, true_and]
            exact isFactor_of_infix ⟨[c1], [], by simp⟩ h1
          have hd2 : d2 ∈ rightExt x u := by
            simp only [rightExt, Finset.mem_filter, Finset.mem_univ, true_and]
            exact isFactor_of_infix ⟨[c2], [], by simp⟩ h2
          rw [hb, Finset.mem_singleton] at hd1 hd2
          exact Prod.ext hc (hd1.trans hd2.symm)
        · intro c hc
          simp only [leftExt, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          obtain ⟨i, hi⟩ := hc
          have hdm : x (i + 1 + u.length) ∈ rightExt x u := by
            simp only [rightExt, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨i + 1, fun j hj => ?_⟩
            by_cases hju : j < u.length
            · rw [List.getElem_append_left hju]
              have := hi (j + 1) (by simp; omega)
              rw [show i + (j + 1) = i + 1 + j by omega] at this
              simpa using this
            · have hjeq : j = u.length := by simp at hj; omega
              subst hjeq; simp
          rw [hb, Finset.mem_singleton] at hdm
          refine ⟨(c, b), ?_, rfl⟩
          simp only [bilatExt, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨i, fun j hj => ?_⟩
          cases j with
          | zero =>
            have h0 := hi 0 (by simp)
            simpa [List.cons_append] using h0
          | succ j' =>
            by_cases hju : j' < u.length
            · have := hi (j' + 1) (by simp; omega)
              simpa [List.getElem_append_left hju] using this
            · have hjeq : j' = u.length := by simp at hj; omega
              subst hjeq
              have : (c :: u ++ [b])[u.length + 1]'hj = b := by simp
              rw [this, ← hdm]; congr 1; omega
      simp [hnpal, hcard_eq, hR1]
  · have hL1 : (leftExt x u).card = 1 := by omega
    by_cases hp : u.reverse = u
    · obtain ⟨hB1, hP1⟩ := palExt_eq_leftExt_of_card_one x hRev hRec hu hp hL1
      have hR1 : (rightExt x u).card = 1 := by
        have hEq : (leftExt x u).card = (rightExt x u).card := by
          apply Finset.card_bij (fun a _ => a)
          · intro a ha; simp only [leftExt, rightExt, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            have := hRev (a :: u) ha; simpa [hp] using this
          · intro _ _ _ _ h; exact h
          · intro b hb; refine ⟨b, ?_, rfl⟩
            simp only [leftExt, rightExt, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            have := hRev (u ++ [b]) hb; simpa [hp] using this
        omega
      simp [hp, hB1, hL1, hR1, hP1]
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hL1
      have hcard_eq : (bilatExt x u).card = (rightExt x u).card := by
        apply Finset.card_bij (fun p _ => p.2)
        · intro ⟨c, d⟩ hcd
          simp only [bilatExt, rightExt, Finset.mem_filter, Finset.mem_univ, true_and] at hcd ⊢
          exact isFactor_of_infix ⟨[c], [], by simp⟩ hcd
        · intro ⟨c1, d1⟩ h1 ⟨c2, d2⟩ h2 hd
          simp only [bilatExt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          have hc1 : c1 ∈ leftExt x u := by
            simp only [leftExt, Finset.mem_filter, Finset.mem_univ, true_and]
            exact isFactor_of_infix ⟨[], [d1], by simp⟩ h1
          have hc2 : c2 ∈ leftExt x u := by
            simp only [leftExt, Finset.mem_filter, Finset.mem_univ, true_and]
            exact isFactor_of_infix ⟨[], [d2], by simp⟩ h2
          rw [ha, Finset.mem_singleton] at hc1 hc2
          exact Prod.ext (hc1.trans hc2.symm) hd
        · intro d hd
          simp only [rightExt, Finset.mem_filter, Finset.mem_univ, true_and] at hd
          obtain ⟨i, hi1, hi⟩ := hRec (u ++ [d]) hd
          have hcm : x (i - 1) ∈ leftExt x u := by
            simp only [leftExt, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨i - 1, fun j hj => ?_⟩
            cases j with
            | zero => simp
            | succ j' =>
              have hju : j' < u.length := by simp at hj; omega
              have := hi j' (by simp; omega)
              rw [List.getElem_append_left hju] at this
              rw [show i - 1 + (j' + 1) = i + j' by omega]; simpa using this
          rw [ha, Finset.mem_singleton] at hcm
          refine ⟨(a, d), ?_, rfl⟩
          simp only [bilatExt, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨i - 1, fun j hj => ?_⟩
          cases j with
          | zero => simpa using hcm
          | succ j' =>
            have h := hi j' (by simp at hj ⊢; omega)
            rw [show i - 1 + (j' + 1) = i + j' by omega]
            simpa [List.cons_append] using h
      simp [hp, hcard_eq, hL1]

/-! ### Part 4a: Complete returns to palindromes ⇒ `IsRich` (DJP 2001) -/

def palFinset (w : List (Fin 5)) : Finset (List (Fin 5)) :=
  ((w.tails.flatMap List.inits).filter fun u => u ≠ [] ∧ u.reverse = u).toFinset

def palCount' (w : List (Fin 5)) : ℕ := (palFinset w).card

lemma mem_tails_flatMap_inits_iff (w u : List (Fin 5)) :
    u ∈ w.tails.flatMap List.inits ↔ u <:+: w := by
  simp only [List.mem_flatMap, List.mem_tails, List.mem_inits]
  constructor
  · rintro ⟨t, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨a, b, by rw [List.append_assoc]⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨u ++ b, ⟨a, by rw [List.append_assoc]⟩, ⟨b, rfl⟩⟩

lemma mem_palFinset_iff (w u : List (Fin 5)) :
    u ∈ palFinset w ↔ u <:+: w ∧ u ≠ [] ∧ u.reverse = u := by
  simp only [palFinset, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
    mem_tails_flatMap_inits_iff]

lemma infix_append_singleton_iff (w u : List (Fin 5)) (c : Fin 5) :
    u <:+: w ++ [c] ↔ u <:+: w ∨ u <:+ w ++ [c] := by
  constructor
  · rintro ⟨a, b, hab⟩
    cases b using List.reverseRecOn with
    | nil => right; exact ⟨a, by simpa using hab⟩
    | append_singleton b' d =>
      left
      have h1 : (a ++ u ++ b') ++ [d] = w ++ [c] := by simpa [List.append_assoc] using hab
      exact ⟨a, b', List.append_inj_left' h1 (by simp)⟩
  · rintro (h | h)
    · exact h.trans ⟨[], [c], by simp⟩
    · rcases h with ⟨a, ha⟩; exact ⟨a, [], by simpa using ha⟩

lemma isRich_of_complete_return_pal (x : ℕ → Fin 5)
    (hCR : ∀ p r : List (Fin 5), p ≠ [] → p.reverse = p →
      IsFactor x r → p <+: r → p <:+ r → p.length < r.length →
      (∀ a b : List (Fin 5), r = a ++ p ++ b → a = [] ∨ b = []) →
      r.reverse = r) :
    ∀ i m, palCount' (slice x i m) = m := by
  intro i m
  induction m with
  | zero =>
    simp [palCount', palFinset, slice]
  | succ m ih =>
    set w := slice x i m
    set c := x (i + m)
    have hstep : slice x i (m + 1) = w ++ [c] := by
      have := slice_add x i m 1
      have h1 : slice x (i + m) 1 = [c] := by simp [slice, c]
      rwa [h1] at this
    rw [hstep]
    have hsub : palFinset w ⊆ palFinset (w ++ [c]) := by
      intro u hu
      rw [mem_palFinset_iff] at hu ⊢
      exact ⟨hu.1.trans ⟨[], [c], by simp⟩, hu.2⟩
    let palsuf := (palFinset (w ++ [c])).filter (fun u => u <:+ w ++ [c])
    have hpalsuf_ne : palsuf.Nonempty := by
      refine ⟨[c], ?_⟩
      simp only [palsuf, Finset.mem_filter, mem_palFinset_iff]
      exact ⟨⟨⟨w, [], by simp⟩, by simp, by simp⟩, ⟨w, rfl⟩⟩
    obtain ⟨p, hp_mem, hp_max⟩ := palsuf.exists_max_image List.length hpalsuf_ne
    simp only [palsuf, Finset.mem_filter, mem_palFinset_iff] at hp_mem
    obtain ⟨⟨hp_in, hp_ne, hp_pal⟩, hp_suf⟩ := hp_mem
    have hp_not_in_w : p ∉ palFinset w := by
      intro hpw
      rw [mem_palFinset_iff] at hpw
      classical
      let occs := (Finset.range (w.length + 1)).filter fun j => p <+: w.drop j
      have hoccs_ne : occs.Nonempty := by
        rcases hpw.1 with ⟨a, b, hab⟩
        refine ⟨a.length, ?_⟩
        simp only [occs, Finset.mem_filter, Finset.mem_range]
        refine ⟨by have := congrArg List.length hab; simp at this; omega, ?_⟩
        have : w.drop a.length = p ++ b := by
          rw [← hab, List.append_assoc, List.drop_left]
        rw [this]; exact ⟨b, rfl⟩
      let j0 := occs.max' hoccs_ne
      have hj0_mem := Finset.max'_mem occs hoccs_ne
      simp only [occs, Finset.mem_filter, Finset.mem_range] at hj0_mem
      have hj0_le : j0 ≤ w.length := by
        have := hj0_mem.1; change j0 < w.length + 1 at this; omega
      have hr_pre : p <+: (w ++ [c]).drop j0 := by
        rcases hj0_mem.2 with ⟨b, hb⟩
        refine ⟨b ++ [c], ?_⟩
        rw [List.drop_append_of_le_length hj0_le, ← hb, List.append_assoc]
      set r := (w ++ [c]).drop j0
      have hr_fac : IsFactor x r := by
        have hwc : IsFactor x (w ++ [c]) := by rw [← hstep]; exact slice_isFactor x i (m + 1)
        exact isFactor_of_infix ⟨(w ++ [c]).take j0, [], by simp [r]⟩ hwc
      have hr_len_gt : p.length < r.length := by
        rcases hj0_mem.2 with ⟨b, hb⟩
        have hl : r.length = p.length + b.length + 1 := by
          have : r = w.drop j0 ++ [c] := List.drop_append_of_le_length hj0_le
          rw [this, ← hb]; simp [List.length_append]; omega
        omega
      have hr_suf : p <:+ r := by
        rcases hp_suf with ⟨a, ha⟩
        have hle_j : j0 ≤ a.length := by
          have hl1 := congrArg List.length ha; simp at hl1
          have hl2 : r.length = w.length + 1 - j0 := by simp [r]
          omega
        refine ⟨a.drop j0, ?_⟩
        have : (w ++ [c]).drop j0 = a.drop j0 ++ p := by
          rw [← ha, List.drop_append_of_le_length hle_j]
        exact this.symm
      have hr_no_int : ∀ a b : List (Fin 5), r = a ++ p ++ b → a = [] ∨ b = [] := by
        intro a b hab
        by_contra hne; push Not at hne
        have ha_pos : 1 ≤ a.length := List.length_pos_iff.mpr hne.1
        have hb_pos : 1 ≤ b.length := List.length_pos_iff.mpr hne.2
        have hlen_r := congrArg List.length hab
        have hj1_le : j0 + a.length < w.length + 1 := by
          have : r.length = w.length + 1 - j0 := by simp [r]
          simp at hlen_r; omega
        have hj1_pre : p <+: w.drop (j0 + a.length) := by
          refine ⟨b.dropLast, ?_⟩
          have hb_eq : b = b.dropLast ++ [b.getLast hne.2] := (List.dropLast_append_getLast hne.2).symm
          have h1 : (w ++ [c]).drop (j0 + a.length) = p ++ b := by
            rw [← List.drop_drop, show (w ++ [c]).drop j0 = r from rfl, hab,
              List.append_assoc, List.drop_left]
          rw [List.drop_append_of_le_length (by omega), hb_eq, ← List.append_assoc] at h1
          exact (List.append_inj_left' h1 (by simp)).symm
        have hj1_mem : j0 + a.length ∈ occs := by
          simp only [occs, Finset.mem_filter, Finset.mem_range]; exact ⟨hj1_le, hj1_pre⟩
        have := Finset.le_max' occs _ hj1_mem
        omega
      have hr_pal := hCR p r hp_ne hp_pal hr_fac hr_pre hr_suf hr_len_gt hr_no_int
      have hr_in_ps : r ∈ palsuf := by
        simp only [palsuf, Finset.mem_filter, mem_palFinset_iff]
        refine ⟨⟨⟨(w ++ [c]).take j0, [], by simp [r]⟩,
          fun hn => by simp [hn] at hr_len_gt, hr_pal⟩, ⟨(w ++ [c]).take j0, by simp [r]⟩⟩
      have := hp_max r hr_in_ps
      omega
    have heq : palFinset (w ++ [c]) = insert p (palFinset w) := by
      ext u
      simp only [Finset.mem_insert]
      constructor
      · intro hu
        rw [mem_palFinset_iff] at hu
        rcases (infix_append_singleton_iff w u c).mp hu.1 with huw | hus
        · right; rw [mem_palFinset_iff]; exact ⟨huw, hu.2⟩
        · have hu_ps : u ∈ palsuf := by
            simp only [palsuf, Finset.mem_filter, mem_palFinset_iff]; exact ⟨hu, hus⟩
          have hle := hp_max u hu_ps
          by_cases hlen : u.length = p.length
          · left
            rcases hus with ⟨a1, ha1⟩
            rcases hp_suf with ⟨a2, ha2⟩
            have ha_eq : a1.length = a2.length := by
              have h1 := congrArg List.length ha1; have h2 := congrArg List.length ha2
              simp at h1 h2; omega
            have := ha1.trans ha2.symm
            exact List.append_inj_right this ha_eq
          · right
            have hlt : u.length < p.length := by omega
            have hu_suf_p : u <:+ p := by
              rcases hus with ⟨a1, ha1⟩; rcases hp_suf with ⟨a2, ha2⟩
              have ha_lt : a2.length < a1.length := by
                have h1 := congrArg List.length ha1; have h2 := congrArg List.length ha2
                simp at h1 h2; omega
              have h1 : a2 ++ p = a1 ++ u := ha2.trans ha1.symm
              refine ⟨a1.drop a2.length, ?_⟩
              have := congrArg (List.drop a2.length) h1
              rw [List.drop_left, List.drop_append_of_le_length (by omega)] at this
              exact this.symm
            have hu_pre_p : u <+: p := by
              have := hu_suf_p.reverse; rwa [hu.2.2, hp_pal] at this
            rcases hu_pre_p with ⟨s, hs⟩
            have hs_ne : s ≠ [] := by intro hn; rw [hn, List.append_nil] at hs; subst hs; omega
            have hu_in_pd : u <:+: p.dropLast := by
              refine ⟨[], s.dropLast, ?_⟩
              have h1 : p.dropLast ++ [p.getLast hp_ne] = (u ++ s.dropLast) ++ [s.getLast hs_ne] := by
                calc p.dropLast ++ [p.getLast hp_ne] = p := List.dropLast_append_getLast hp_ne
                  _ = u ++ s := hs.symm
                  _ = u ++ (s.dropLast ++ [s.getLast hs_ne]) := by rw [List.dropLast_append_getLast hs_ne]
                  _ = (u ++ s.dropLast) ++ [s.getLast hs_ne] := by rw [List.append_assoc]
              simpa using (List.append_inj_left' h1 (by simp)).symm
            have hpd_w : p.dropLast <:+: w := by
              rcases hp_suf with ⟨a, ha⟩
              refine ⟨a, [], ?_⟩
              have h1 : (a ++ p.dropLast) ++ [p.getLast hp_ne] = w ++ [c] := by
                calc (a ++ p.dropLast) ++ [p.getLast hp_ne]
                    = a ++ (p.dropLast ++ [p.getLast hp_ne]) := by rw [List.append_assoc]
                  _ = a ++ p := by rw [List.dropLast_append_getLast hp_ne]
                  _ = w ++ [c] := ha
              simpa using List.append_inj_left' h1 (by simp)
            rw [mem_palFinset_iff]
            exact ⟨hu_in_pd.trans hpd_w, hu.2⟩
      · rintro (rfl | huw)
        · rw [mem_palFinset_iff]; exact ⟨hp_in, hp_ne, hp_pal⟩
        · exact hsub huw
    rw [palCount', heq, Finset.card_insert_of_notMem hp_not_in_w]
    exact congrArg (· + 1) ih

/-! ### Part 4b: Complexity equation `P(n) + P(n + 1) = C(n + 1) - C(n) + 2` -/

lemma card_factorSet_succ_sub (x : ℕ → Fin 5) (n : ℕ) :
    ((factorSet x (n + 1)).card : ℤ) - (factorSet x n).card =
      ∑ u ∈ factorSet x n, (((rightExt x u).card : ℤ) - 1) := by
  classical
  have hsum : (factorSet x (n + 1)).card = ∑ u ∈ factorSet x n, (rightExt x u).card := by
    have hbij : (factorSet x (n + 1)).card =
        ((factorSet x n).sigma fun u => rightExt x u).card := by
      apply Finset.card_bij (fun w hw =>
        ⟨w.dropLast, w.getLast (by
          rw [mem_factorSet_iff] at hw; intro hn; simp [hn] at hw)⟩)
      · intro w hw
        have hwf := (mem_factorSet_iff x (n + 1) w).mp hw
        have hne : w ≠ [] := by intro hn; simp [hn] at hwf
        have hwd := (List.dropLast_append_getLast hne).symm
        simp only [Finset.mem_sigma, mem_factorSet_iff, rightExt, Finset.mem_filter,
          Finset.mem_univ, true_and]
        refine ⟨⟨by simp [hwf.1], isFactor_of_infix ⟨[], [w.getLast hne], by simpa using hwd.symm⟩ hwf.2⟩, ?_⟩
        rw [← hwd]; exact hwf.2
      · intro w1 h1 w2 h2 heq
        have h1f := (mem_factorSet_iff x (n + 1) w1).mp h1
        have h2f := (mem_factorSet_iff x (n + 1) w2).mp h2
        have hne1 : w1 ≠ [] := by intro hn; simp [hn] at h1f
        have hne2 : w2 ≠ [] := by intro hn; simp [hn] at h2f
        have hfst : w1.dropLast = w2.dropLast := congrArg Sigma.fst heq
        have hsnd : w1.getLast hne1 = w2.getLast hne2 := by
          have := congrArg (fun p : (u : List (Fin 5)) × Fin 5 => p.2) heq; exact this
        rw [← List.dropLast_append_getLast hne1, ← List.dropLast_append_getLast hne2, hfst, hsnd]
      · intro ⟨u, b⟩ hub
        simp only [Finset.mem_sigma, mem_factorSet_iff, rightExt, Finset.mem_filter,
          Finset.mem_univ, true_and] at hub
        refine ⟨u ++ [b], (mem_factorSet_iff x (n + 1) _).mpr ⟨by simp [hub.1.1], hub.2⟩, ?_⟩
        apply Sigma.ext <;> simp
    rw [hbij, Finset.card_sigma]
  rw [hsum]; push_cast
  simp [Finset.sum_sub_distrib]

lemma card_factorSet_succ_sub_left (x : ℕ → Fin 5) (n : ℕ) :
    ((factorSet x (n + 1)).card : ℤ) - (factorSet x n).card =
      ∑ u ∈ factorSet x n, (((leftExt x u).card : ℤ) - 1) := by
  classical
  have hsum : (factorSet x (n + 1)).card = ∑ u ∈ factorSet x n, (leftExt x u).card := by
    have hbij : (factorSet x (n + 1)).card =
        ((factorSet x n).sigma fun u => leftExt x u).card := by
      apply Finset.card_bij (fun w hw =>
        ⟨w.tail, w.head (by
          rw [mem_factorSet_iff] at hw; intro hn; simp [hn] at hw)⟩)
      · intro w hw
        have hwf := (mem_factorSet_iff x (n + 1) w).mp hw
        have hne : w ≠ [] := by intro hn; simp [hn] at hwf
        have hwd := (List.cons_head_tail hne).symm
        simp only [Finset.mem_sigma, mem_factorSet_iff, leftExt, Finset.mem_filter,
          Finset.mem_univ, true_and]
        refine ⟨⟨by simp [hwf.1], isFactor_of_infix ⟨[w.head hne], [], by
          simpa using hwd⟩ hwf.2⟩, ?_⟩
        rw [← hwd]; exact hwf.2
      · intro w1 h1 w2 h2 heq
        have h1f := (mem_factorSet_iff x (n + 1) w1).mp h1
        have h2f := (mem_factorSet_iff x (n + 1) w2).mp h2
        have hne1 : w1 ≠ [] := by intro hn; simp [hn] at h1f
        have hne2 : w2 ≠ [] := by intro hn; simp [hn] at h2f
        have hfst : w1.tail = w2.tail := congrArg Sigma.fst heq
        have hsnd : w1.head hne1 = w2.head hne2 := by
          have := congrArg (fun p : (u : List (Fin 5)) × Fin 5 => p.2) heq; exact this
        rw [← List.cons_head_tail hne1, ← List.cons_head_tail hne2, hfst, hsnd]
      · intro ⟨u, a⟩ hua
        simp only [Finset.mem_sigma, mem_factorSet_iff, leftExt, Finset.mem_filter,
          Finset.mem_univ, true_and] at hua
        refine ⟨a :: u, (mem_factorSet_iff x (n + 1) _).mpr ⟨by simp [hua.1.1], hua.2⟩, ?_⟩
        apply Sigma.ext <;> simp
    rw [hbij, Finset.card_sigma]
  rw [hsum]; push_cast
  simp [Finset.sum_sub_distrib]

lemma card_factorSet_add_two_sum (x : ℕ → Fin 5) (n : ℕ) :
    (factorSet x (n + 2)).card = ∑ u ∈ factorSet x n, (bilatExt x u).card := by
  classical
  have hsp : ∀ w : List (Fin 5), ∀ hw : w.length = n + 2,
      w = w[0]'(by omega) :: w.tail.dropLast ++ [w[n + 1]'(by omega)] := by
    intro w hw
    have hne1 : w ≠ [] := by intro hn; simp [hn] at hw
    have hne2 : w.tail ≠ [] := by intro hn; have := congrArg List.length hn; simp [hw] at this
    calc w = w.head hne1 :: w.tail := (List.cons_head_tail hne1).symm
      _ = w.head hne1 :: (w.tail.dropLast ++ [w.tail.getLast hne2]) := by
            rw [List.dropLast_append_getLast hne2]
      _ = w.head hne1 :: w.tail.dropLast ++ [w.tail.getLast hne2] := rfl
      _ = w[0]'(by omega) :: w.tail.dropLast ++ [w[n + 1]'(by omega)] := by
            congr 1
            · exact congrArg (· :: w.tail.dropLast) (List.head_eq_getElem hne1)
            · congr 1; rw [List.getLast_eq_getElem, List.getElem_tail]; congr 1; simp [hw]
  have hbij : (factorSet x (n + 2)).card =
      ((factorSet x n).sigma fun u => bilatExt x u).card := by
    apply Finset.card_bij (fun (w : List (Fin 5)) hw =>
      have hlen : w.length = n + 2 := ((mem_factorSet_iff x (n + 2) w).mp hw).1
      ⟨w.tail.dropLast, (w[0]'(by omega), w[n + 1]'(by omega))⟩)
    · intro w hw
      have hwf := (mem_factorSet_iff x (n + 2) w).mp hw
      have hlen := hwf.1
      have hsplit := hsp w hlen
      simp only [Finset.mem_sigma, mem_factorSet_iff, bilatExt, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨⟨by simp [hlen], isFactor_of_infix ⟨[w[0]'(by omega)], [w[n + 1]'(by omega)], by simpa using hsplit.symm⟩ hwf.2⟩,
        by rw [← hsplit]; exact hwf.2⟩
    · intro w1 h1 w2 h2 heq
      have hlen1 := ((mem_factorSet_iff x (n + 2) w1).mp h1).1
      have hlen2 := ((mem_factorSet_iff x (n + 2) w2).mp h2).1
      have hfst : w1.tail.dropLast = w2.tail.dropLast := congrArg Sigma.fst heq
      have hsnd : (w1[0]'(by omega), w1[n + 1]'(by omega)) = (w2[0]'(by omega), w2[n + 1]'(by omega)) := by
        have := congrArg (fun p : (u : List (Fin 5)) × (Fin 5 × Fin 5) => p.2) heq; exact this
      have h0 : w1[0]'(by omega) = w2[0]'(by omega) := congrArg Prod.fst hsnd
      have hl : w1[n + 1]'(by omega) = w2[n + 1]'(by omega) := congrArg Prod.snd hsnd
      rw [hsp w1 hlen1, hsp w2 hlen2, hfst, h0, hl]
    · intro ⟨u, ⟨a, b⟩⟩ huab
      simp only [Finset.mem_sigma, mem_factorSet_iff, bilatExt, Finset.mem_filter,
        Finset.mem_univ, true_and] at huab
      refine ⟨a :: u ++ [b], (mem_factorSet_iff x (n + 2) _).mpr ⟨by simp [huab.1.1], huab.2⟩, ?_⟩
      apply Sigma.ext
      · simp
      · apply heq_of_eq; apply Prod.ext
        · simp
        · change (a :: (u ++ [b]))[n + 1]'_ = b
          rw [List.getElem_cons_succ, List.getElem_append_right (by omega)]; simp [huab.1.1]
  rw [hbij, Finset.card_sigma]

lemma card_palSet_add_two_sum (x : ℕ → Fin 5) (n : ℕ) :
    (palSet x (n + 2)).card = ∑ u ∈ palSet x n, (palExt x u).card := by
  classical
  have hsp : ∀ w : List (Fin 5), ∀ hw : w.length = n + 2, w.reverse = w →
      w = w[0]'(by omega) :: w.tail.dropLast ++ [w[0]'(by omega)] := by
    intro w hw hp
    have h0eq : w[n + 1]'(by omega) = w[0]'(by omega) := by
      have := congrArg (fun l => l[0]?) hp
      rw [List.getElem?_reverse (by omega), List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by omega)] at this
      simpa [hw] using Option.some.inj this
    have hne1 : w ≠ [] := by intro hn; simp [hn] at hw
    have hne2 : w.tail ≠ [] := by intro hn; have := congrArg List.length hn; simp [hw] at this
    calc w = w.head hne1 :: w.tail := (List.cons_head_tail hne1).symm
      _ = w.head hne1 :: (w.tail.dropLast ++ [w.tail.getLast hne2]) := by
            rw [List.dropLast_append_getLast hne2]
      _ = w.head hne1 :: w.tail.dropLast ++ [w.tail.getLast hne2] := rfl
      _ = w[0]'(by omega) :: w.tail.dropLast ++ [w[0]'(by omega)] := by
            congr 1
            · exact congrArg (· :: w.tail.dropLast) (List.head_eq_getElem hne1)
            · congr 1; rw [List.getLast_eq_getElem, List.getElem_tail]
              have hidx : w.tail.length - 1 + 1 = n + 1 := by simp [hw]
              exact (show w[w.tail.length - 1 + 1]'(by omega) = w[n + 1]'(by omega) by congr 1).trans h0eq
  have hbij : (palSet x (n + 2)).card =
      ((palSet x n).sigma fun u => palExt x u).card := by
    apply Finset.card_bij (fun (w : List (Fin 5)) hw =>
      have hlen : w.length = n + 2 := ((mem_palSet_iff x (n + 2) w).mp hw).1
      ⟨w.tail.dropLast, w[0]'(by omega)⟩)
    · intro w hw
      have hwf := (mem_palSet_iff x (n + 2) w).mp hw
      have hlen := hwf.1
      have hpal := hwf.2.2
      have hsplit := hsp w hlen hpal
      have hmid_pal : w.tail.dropLast.reverse = w.tail.dropLast := by
        have hr : (w[0]'(by omega) :: w.tail.dropLast ++ [w[0]'(by omega)]).reverse =
            w[0]'(by omega) :: w.tail.dropLast ++ [w[0]'(by omega)] := by
          rw [← hsplit]; exact hpal
        rw [List.cons_append, List.reverse_cons, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.cons_append, List.cons.injEq] at hr
        exact List.append_inj_left' hr.2 (by simp)
      simp only [Finset.mem_sigma, mem_palSet_iff, palExt, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨⟨by simp [hlen], isFactor_of_infix ⟨[w[0]'(by omega)], [w[0]'(by omega)], by simpa using hsplit.symm⟩ hwf.2.1, hmid_pal⟩,
        by rw [← hsplit]; exact hwf.2.1⟩
    · intro w1 h1 w2 h2 heq
      have hlen1 := ((mem_palSet_iff x (n + 2) w1).mp h1).1
      have hpal1 := ((mem_palSet_iff x (n + 2) w1).mp h1).2.2
      have hlen2 := ((mem_palSet_iff x (n + 2) w2).mp h2).1
      have hpal2 := ((mem_palSet_iff x (n + 2) w2).mp h2).2.2
      have hfst : w1.tail.dropLast = w2.tail.dropLast := congrArg Sigma.fst heq
      have hsnd : w1[0]'(by omega) = w2[0]'(by omega) := by
        have := congrArg (fun p : (u : List (Fin 5)) × Fin 5 => p.2) heq; exact this
      rw [hsp w1 hlen1 hpal1, hsp w2 hlen2 hpal2, hfst, hsnd]
    · intro ⟨u, a⟩ hua
      simp only [Finset.mem_sigma, mem_palSet_iff, palExt, Finset.mem_filter,
        Finset.mem_univ, true_and] at hua
      refine ⟨a :: u ++ [a], (mem_palSet_iff x (n + 2) _).mpr ⟨by simp [hua.1.1], hua.2, ?_⟩, ?_⟩
      · simp [List.reverse_append, List.reverse_cons, hua.1.2.2]
      · apply Sigma.ext <;> simp
  rw [hbij, Finset.card_sigma]

theorem complexity_eq_of_bilat (x : ℕ → Fin 5)
    (hRev : ∀ w, IsFactor x w → IsFactor x w.reverse)
    (hRec : ∀ w, IsFactor x w → ∃ i, 1 ≤ i ∧ blockEq x i w)
    (hAll : ∀ c : Fin 5, IsFactor x [c])
    (hBilat : ∀ u : List (Fin 5), IsFactor x u →
      2 ≤ (leftExt x u).card → 2 ≤ (rightExt x u).card →
      ((bilatExt x u).card : ℤ) - (leftExt x u).card - (rightExt x u).card + 1 =
        if u.reverse = u then ((palExt x u).card : ℤ) - 1 else 0) :
    ∀ n : ℕ, ((palSet x n).card : ℤ) + (palSet x (n + 1)).card =
      ((factorSet x (n + 1)).card : ℤ) - (factorSet x n).card + 2 := by
  have hC0 : (factorSet x 0).card = 1 := by
    have : factorSet x 0 = {[]} := by
      ext w; simp only [mem_factorSet_iff, Finset.mem_singleton, List.length_eq_zero_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ ⟨0, fun j hj => by simp at hj⟩⟩⟩
    simp [this]
  have hP0 : (palSet x 0).card = 1 := by
    have : palSet x 0 = {[]} := by
      ext w; simp only [mem_palSet_iff, Finset.mem_singleton, List.length_eq_zero_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ ⟨0, fun j hj => by simp at hj⟩, h ▸ rfl⟩⟩
    simp [this]
  have hC1 : (factorSet x 1).card = 5 := by
    have : factorSet x 1 = Finset.univ.image (fun c : Fin 5 => [c]) := by
      ext w; simp only [mem_factorSet_iff, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hl, _⟩; cases w with | nil => simp at hl | cons a t =>
        cases t with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hl
      · rintro ⟨a, rfl⟩; exact ⟨rfl, hAll a⟩
    rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]; simp
  have hP1 : (palSet x 1).card = 5 := by
    have : palSet x 1 = factorSet x 1 := by
      ext w; simp only [mem_palSet_iff, mem_factorSet_iff]
      constructor
      · exact fun h => ⟨h.1, h.2.1⟩
      · rintro ⟨hl, hf⟩; refine ⟨hl, hf, ?_⟩
        cases w with | nil => simp at hl | cons a t =>
        cases t with | nil => rfl | cons _ _ => simp at hl
    rw [this, hC1]
  have hstep : ∀ n : ℕ,
      (((palSet x (n + 2)).card : ℤ) - (palSet x n).card) =
      (((factorSet x (n + 2)).card : ℤ) - (factorSet x (n + 1)).card) -
      (((factorSet x (n + 1)).card : ℤ) - (factorSet x n).card) := by
    intro n
    have hL := card_factorSet_succ_sub_left x n
    have hR := card_factorSet_succ_sub x n
    have hB := card_factorSet_add_two_sum x n
    have hP2 := card_palSet_add_two_sum x n
    have hsum : ∑ u ∈ factorSet x n,
        (((bilatExt x u).card : ℤ) - (leftExt x u).card - (rightExt x u).card + 1) =
        ∑ u ∈ palSet x n, (((palExt x u).card : ℤ) - 1) := by
      have h1 : ∀ u ∈ factorSet x n,
          ((bilatExt x u).card : ℤ) - (leftExt x u).card - (rightExt x u).card + 1 =
            if u.reverse = u then ((palExt x u).card : ℤ) - 1 else 0 :=
        fun u hu => bilat_mult_eq x hRev hRec hBilat ((mem_factorSet_iff x n u).mp hu).2
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      rfl
    have hLHS : ∑ u ∈ factorSet x n,
        (((bilatExt x u).card : ℤ) - (leftExt x u).card - (rightExt x u).card + 1) =
        (((factorSet x (n + 2)).card : ℤ) - (factorSet x (n + 1)).card) -
        (((factorSet x (n + 1)).card : ℤ) - (factorSet x n).card) := by
      have h1 : ∑ u ∈ factorSet x n,
          (((bilatExt x u).card : ℤ) - (leftExt x u).card - (rightExt x u).card + 1) =
          (∑ u ∈ factorSet x n, ((bilatExt x u).card : ℤ)) -
          (∑ u ∈ factorSet x n, (((leftExt x u).card : ℤ) - 1)) -
          (∑ u ∈ factorSet x n, (((rightExt x u).card : ℤ) - 1)) -
          (factorSet x n).card := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        ring
      have hB' : ∑ u ∈ factorSet x n, ((bilatExt x u).card : ℤ) = (factorSet x (n + 2)).card := by
        rw [hB]; push_cast; rfl
      rw [h1, hB', ← hL, ← hR]; ring
    have hRHS : ∑ u ∈ palSet x n, (((palExt x u).card : ℤ) - 1) =
        ((palSet x (n + 2)).card : ℤ) - (palSet x n).card := by
      rw [hP2]; simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; push_cast; ring
    omega
  intro n
  induction n with
  | zero => simp [hC0, hC1, hP0, hP1]
  | succ n ih =>
    have hs := hstep n
    have he1 : n + 1 + 1 = n + 2 := by omega
    rw [he1]; omega

/-!
### Part 4c: BDLGZ (2009) Theorem 1.1 `(II) ⇒ (I)` via reduced Rauzy graph `Γ'_n`

Appended inside `namespace RichWordsFiveBDLGZ` after `complexity_eq_of_bilat`.
Proves that for an aperiodic, uniformly recurrent, reversal-closed infinite word `x : ℕ → Fin 5`
satisfying `P(n) + P(n+1) = C(n+1) - C(n) + 2` for all `n`, every complete return to a nonempty
palindrome is a palindrome, hence `∀ i m, palCount' (slice x i m) = m`.
-/

/-- Finite connected multigraph edge bound: `|V| ≤ |E| + 1`. -/
lemma connected_card_edges_ge {V E : Type*} [DecidableEq V] [DecidableEq E]
    (Vs : Finset V) (Es : Finset E) (ends : E → V × V)
    (hVne : Vs.Nonempty)
    (hEnds : ∀ e ∈ Es, (ends e).1 ∈ Vs ∧ (ends e).2 ∈ Vs)
    (hConn : ∀ u ∈ Vs, ∀ v ∈ Vs,
      Relation.ReflTransGen (fun a b => ∃ e ∈ Es, ends e = (a, b) ∨ ends e = (b, a)) u v) :
    Vs.card ≤ Es.card + 1 := by
  obtain ⟨v0, hv0⟩ := hVne
  have hbuild : ∀ k : ℕ, 1 ≤ k → k ≤ Vs.card →
      ∃ S : Finset V, ∃ T : Finset E,
        S ⊆ Vs ∧ T ⊆ Es ∧ v0 ∈ S ∧ S.card = k ∧ T.card + 1 = k ∧
        ∀ e ∈ T, (ends e).1 ∈ S ∧ (ends e).2 ∈ S := by
    intro k hk1 hkle
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨{v0}, ∅, Finset.singleton_subset_iff.mpr hv0, Finset.empty_subset _,
          Finset.mem_singleton_self v0, Finset.card_singleton v0, by simp, by simp⟩
      · obtain ⟨S, T, hSV, hTE, hv0S, hSc, hTc, hTends⟩ := ih (by omega) (by omega)
        have hdiff : (Vs \ S).Nonempty := by
          have : S.card < Vs.card := by omega
          exact Finset.nonempty_of_ne_empty fun he => by
            have := Finset.sdiff_eq_empty_iff_subset.mp he
            have := Finset.card_le_card this; omega
        obtain ⟨v, hv⟩ := hdiff
        simp only [Finset.mem_sdiff] at hv
        have hreach := hConn v0 hv0 v hv.1
        have hcross : ∃ a b : V, a ∈ S ∧ b ∉ S ∧
            ∃ e ∈ Es, ends e = (a, b) ∨ ends e = (b, a) := by
          have : ∀ x, Relation.ReflTransGen
              (fun a b => ∃ e ∈ Es, ends e = (a, b) ∨ ends e = (b, a)) v0 x →
              x ∉ S → ∃ a b : V, a ∈ S ∧ b ∉ S ∧
                ∃ e ∈ Es, ends e = (a, b) ∨ ends e = (b, a) := by
            intro x hr
            induction hr with
            | refl => intro h; exact absurd hv0S h
            | @tail b c _ hstep ih' =>
              intro hcS
              by_cases hbS : b ∈ S
              · exact ⟨b, c, hbS, hcS, hstep⟩
              · exact ih' hbS
          exact this v hreach hv.2
        obtain ⟨a, b, haS, hbS, e, heE, hstep⟩ := hcross
        have hbV : b ∈ Vs := by
          have := hEnds e heE
          rcases hstep with h | h <;> simp [h] at this <;> tauto
        have heT : e ∉ T := by
          intro hm
          have := hTends e hm
          rcases hstep with h | h <;> simp [h] at this <;> exact hbS (by tauto)
        refine ⟨insert b S, insert e T,
          Finset.insert_subset hbV hSV, Finset.insert_subset heE hTE,
          Finset.mem_insert_of_mem hv0S,
          by rw [Finset.card_insert_of_notMem hbS, hSc],
          by rw [Finset.card_insert_of_notMem heT]; omega, ?_⟩
        intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | hmem
        · rcases hstep with h | h
          · rw [h]; exact ⟨Finset.mem_insert_of_mem haS, Finset.mem_insert_self b S⟩
          · rw [h]; exact ⟨Finset.mem_insert_self b S, Finset.mem_insert_of_mem haS⟩
        · have := hTends e' hmem
          exact ⟨Finset.mem_insert_of_mem this.1, Finset.mem_insert_of_mem this.2⟩
  obtain ⟨S, T, _, hTE, _, _, hTc, _⟩ := hbuild Vs.card (Finset.card_pos.mpr ⟨v0, hv0⟩) le_rfl
  have := Finset.card_le_card hTE
  omega

/-- If removing `e1` keeps its endpoints connected, then `|V| ≤ |E|`. -/
lemma connected_remove_edge_card_ge {V E : Type*} [DecidableEq V] [DecidableEq E]
    (Vs : Finset V) (Es : Finset E) (ends : E → V × V)
    (e1 : E) (he1 : e1 ∈ Es)
    (hVne : Vs.Nonempty)
    (hEnds : ∀ e ∈ Es, (ends e).1 ∈ Vs ∧ (ends e).2 ∈ Vs)
    (hConn : ∀ u ∈ Vs, ∀ v ∈ Vs,
      Relation.ReflTransGen (fun a b => ∃ e ∈ Es, ends e = (a, b) ∨ ends e = (b, a)) u v)
    (hAlt : Relation.ReflTransGen
      (fun a b => ∃ e ∈ Es.erase e1, ends e = (a, b) ∨ ends e = (b, a))
      (ends e1).1 (ends e1).2) :
    Vs.card ≤ Es.card := by
  have hAltSym : Relation.ReflTransGen
      (fun a b => ∃ e ∈ Es.erase e1, ends e = (a, b) ∨ ends e = (b, a))
      (ends e1).2 (ends e1).1 := by
    have hsym_aux : ∀ x y, Relation.ReflTransGen
        (fun a b => ∃ e ∈ Es.erase e1, ends e = (a, b) ∨ ends e = (b, a)) x y →
        Relation.ReflTransGen
        (fun a b => ∃ e ∈ Es.erase e1, ends e = (a, b) ∨ ends e = (b, a)) y x := by
      intro x y h; induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hstep ih =>
        obtain ⟨e, he, h'⟩ := hstep
        exact Relation.ReflTransGen.head ⟨e, he, h'.symm⟩ ih
    exact hsym_aux _ _ hAlt
  have hConn' : ∀ u ∈ Vs, ∀ v ∈ Vs,
      Relation.ReflTransGen
        (fun a b => ∃ e ∈ Es.erase e1, ends e = (a, b) ∨ ends e = (b, a)) u v := by
    intro u hu v hv
    have hr := hConn u hu v hv
    have hstep_lift : ∀ z, Relation.ReflTransGen
        (fun a b => ∃ e ∈ Es, ends e = (a, b) ∨ ends e = (b, a)) u z →
        Relation.ReflTransGen
        (fun a b => ∃ e ∈ Es.erase e1, ends e = (a, b) ∨ ends e = (b, a)) u z := by
      intro z hz; induction hz with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hstep ih =>
        obtain ⟨e, he, h⟩ := hstep
        by_cases heq : e = e1
        · subst heq
          rcases h with h | h
          · have hb : b = (ends e).1 := by rw [h]
            have hc : c = (ends e).2 := by rw [h]
            rw [hc]; exact ih.trans (hb ▸ hAlt)
          · have hb : b = (ends e).2 := by rw [h]
            have hc : c = (ends e).1 := by rw [h]
            rw [hc]; exact ih.trans (hb ▸ hAltSym)
        · exact ih.tail ⟨e, Finset.mem_erase.mpr ⟨heq, he⟩, h⟩
    exact hstep_lift v hr
  have hle := connected_card_edges_ge Vs (Es.erase e1) ends hVne
    (fun e he => hEnds e (Finset.mem_of_mem_erase he)) hConn'
  have hc := Finset.card_erase_of_mem he1
  have hpos := Finset.card_pos.mpr ⟨e1, he1⟩
  omega

/-- Reversal orbit `{w, w.reverse}` of a list (avoids quotient types!). -/
def revOrbit (w : List (Fin 5)) : Finset (List (Fin 5)) := {w, w.reverse}

lemma revOrbit_reverse (w : List (Fin 5)) : revOrbit w.reverse = revOrbit w := by
  simp [revOrbit, Finset.pair_comm]

lemma revOrbit_eq_iff (u v : List (Fin 5)) :
    revOrbit u = revOrbit v ↔ u = v ∨ u = v.reverse := by
  constructor
  · intro h
    have : u ∈ revOrbit v := by rw [← h]; simp [revOrbit]
    simpa [revOrbit] using this
  · rintro (rfl | rfl)
    · rfl
    · exact revOrbit_reverse v

lemma card_orbits_np {S : Finset (List (Fin 5))}
    (hclosed : ∀ w ∈ S, w.reverse ∈ S)
    (hnp : ∀ w ∈ S, w.reverse ≠ w) :
    2 * (S.image revOrbit).card = S.card := by
  have hfib : ∀ o ∈ S.image revOrbit, (S.filter fun w => revOrbit w = o).card = 2 := by
    intro o ho
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ho
    have hset : S.filter (fun u => revOrbit u = revOrbit w) = {w, w.reverse} := by
      ext u; simp only [Finset.mem_filter, revOrbit_eq_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl; exact hw; exact hclosed w hw, h⟩⟩
    rw [hset, Finset.card_pair (Ne.symm (hnp w hw))]
  have hsum := Finset.card_eq_sum_card_image revOrbit S
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

lemma card_orbits_pal {S : Finset (List (Fin 5))}
    (hpal : ∀ w ∈ S, w.reverse = w) :
    (S.image revOrbit).card = S.card := by
  apply Finset.card_image_of_injOn
  intro u hu v hv heq
  rw [revOrbit_eq_iff] at heq
  rcases heq with h | h
  · exact h
  · rwa [hpal v hv] at h

/-- `leftExt` and `rightExt` swap under reversal when `x` is reversal-closed. -/
lemma leftExt_reverse_eq_rightExt (x : ℕ → Fin 5)
    (hRev : ∀ w, IsFactor x w → IsFactor x w.reverse) (u : List (Fin 5)) :
    leftExt x u.reverse = rightExt x u := by
  ext a
  simp only [leftExt, rightExt, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; simpa using hRev (a :: u.reverse) h
  · intro h; simpa using hRev (u ++ [a]) h

lemma rightExt_reverse_eq_leftExt (x : ℕ → Fin 5)
    (hRev : ∀ w, IsFactor x w → IsFactor x w.reverse) (u : List (Fin 5)) :
    rightExt x u.reverse = leftExt x u := by
  simpa using (leftExt_reverse_eq_rightExt x hRev u.reverse).symm

/-- Special factors of length `n` in `x`. -/
noncomputable def specSet (x : ℕ → Fin 5) (n : ℕ) : Finset (List (Fin 5)) := by
  classical
  exact (factorSet x n).filter fun u => 2 ≤ (leftExt x u).card ∨ 2 ≤ (rightExt x u).card

lemma mem_specSet_iff (x : ℕ → Fin 5) (n : ℕ) (u : List (Fin 5)) :
    u ∈ specSet x n ↔ u.length = n ∧ IsFactor x u ∧
      (2 ≤ (leftExt x u).card ∨ 2 ≤ (rightExt x u).card) := by
  classical
  simp [specSet, mem_factorSet_iff, and_assoc]

lemma specSet_rev_closed (x : ℕ → Fin 5)
    (hRev : ∀ w, IsFactor x w → IsFactor x w.reverse) (n : ℕ)
    {u : List (Fin 5)} (hu : u ∈ specSet x n) : u.reverse ∈ specSet x n := by
  rw [mem_specSet_iff] at hu ⊢
  refine ⟨by simp [hu.1], hRev u hu.2.1, ?_⟩
  rw [leftExt_reverse_eq_rightExt x hRev, rightExt_reverse_eq_leftExt x hRev]
  exact hu.2.2.symm

def UniformlyRecurrent' (x : ℕ → Fin 5) : Prop :=
  ∀ w : List (Fin 5), IsFactor x w →
    ∃ R : ℕ, ∀ i : ℕ, ∃ j : ℕ, i ≤ j ∧ j + w.length ≤ i + R ∧ blockEq x j w

/-- Aperiodicity + uniform recurrence gives at least one right-special factor of every length `n`. -/
lemma specSet_nonempty (x : ℕ → Fin 5)
    (hUR : UniformlyRecurrent' x)
    (hAp : ∀ p : ℕ, 1 ≤ p → ∃ i : ℕ, x (i + p) ≠ x i)
    (n : ℕ) : (specSet x n).Nonempty := by
  classical
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hdeg1 : ∀ u ∈ factorSet x n, (rightExt x u).card = 1 := by
    intro u hu
    have hnot : u ∉ specSet x n := by simp [hemp]
    have hf := ((mem_factorSet_iff x n u).mp hu).2
    have hpos := Finset.card_pos.mpr (rightExt_nonempty x hf)
    have hlt : (rightExt x u).card < 2 := by
      by_contra h2; push Not at h2
      exact hnot ((mem_specSet_iff x n u).mpr ⟨((mem_factorSet_iff x n u).mp hu).1, hf, Or.inr h2⟩)
    omega
  have hdet : ∀ i j : ℕ, slice x i n = slice x j n → x (i + n) = x (j + n) := by
    intro i j hij
    have hm : slice x i n ∈ factorSet x n :=
      (mem_factorSet_iff x n _).mpr ⟨slice_length x i n, slice_isFactor x i n⟩
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (hdeg1 _ hm)
    have hmem : ∀ k, slice x k n = slice x i n → x (k + n) ∈ rightExt x (slice x i n) := by
      intro k hk
      simp only [rightExt, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨k, fun t ht => ?_⟩
      by_cases htn : t < n
      · rw [List.getElem_append_left (by simp [slice]; omega)]
        have := congrArg (fun l => l[t]?) hk
        rw [List.getElem?_eq_getElem (by simp [slice]; omega),
          List.getElem?_eq_getElem (by simp [slice]; omega)] at this
        simpa [slice] using Option.some.inj this
      · have hteq : t = n := by simp [slice] at ht; omega
        subst hteq; rw [List.getElem_append_right (by simp [slice])]; simp [slice]
    have h1 := hmem i rfl; rw [hb, Finset.mem_singleton] at h1
    have h2 := hmem j hij.symm; rw [hb, Finset.mem_singleton] at h2
    exact h1.trans h2.symm
  have hK := (factorSet x n).card
  let f : Fin ((factorSet x n).card + 1) → List (Fin 5) := fun k => slice x k.val n
  have hmaps : ∀ k, f k ∈ factorSet x n := fun k =>
    (mem_factorSet_iff x n _).mpr ⟨slice_length x k.val n, slice_isFactor x k.val n⟩
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hle := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin ((factorSet x n).card + 1))))
      f (fun k _ => hmaps k) (fun a _ b _ h => hinj h)
    simp at hle
  rw [Function.not_injective_iff] at hnotinj
  obtain ⟨k1, k2, hfeq, hne⟩ := hnotinj
  wlog hlt : k1.val < k2.val generalizing k1 k2
  · exact this k2 k1 hfeq.symm hne.symm (by omega)
  set p := k2.val - k1.val
  have hp : 1 ≤ p := by omega
  have hper_all : ∀ t : ℕ, x (k1.val + t) = x (k1.val + p + t) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases ht : t < n
      · have := congrArg (fun l => l[t]?) hfeq
        rw [List.getElem?_eq_getElem (by simp [f, slice]; omega),
          List.getElem?_eq_getElem (by simp [f, slice]; omega)] at this
        have h := Option.some.inj this
        simp only [f, slice, List.getElem_ofFn] at h
        rwa [show k1.val + p = k2.val by omega]
      · have hsl : slice x (k1.val + (t - n)) n = slice x (k1.val + p + (t - n)) n := by
          apply List.ext_getElem (by simp [slice])
          intro j h1 h2; simp only [slice, List.getElem_ofFn]
          have := ih (t - n + j) (by simp [slice] at h1; omega)
          rwa [show k1.val + (t - n + j) = k1.val + (t - n) + j by omega,
            show k1.val + p + (t - n + j) = k1.val + p + (t - n) + j by omega] at this
        have := hdet _ _ hsl
        rwa [show k1.val + (t - n) + n = k1.val + t by omega,
          show k1.val + p + (t - n) + n = k1.val + p + t by omega] at this
  obtain ⟨i0, hi0⟩ := hAp p hp
  obtain ⟨R, hR⟩ := hUR (slice x i0 (p + 1)) (slice_isFactor x i0 (p + 1))
  obtain ⟨j, hj1, _, hbj⟩ := hR k1.val
  have h0 : x j = x i0 := by simpa [slice] using hbj 0 (by simp [slice])
  have hp' : x (j + p) = x (i0 + p) := by
    have := hbj p (by simp [slice]); simp only [slice, List.getElem_ofFn] at this; exact this
  have hpeq : x j = x (j + p) := by
    have := hper_all (j - k1.val)
    rwa [show k1.val + (j - k1.val) = j by omega,
      show k1.val + p + (j - k1.val) = j + p by omega] at this
  exact hi0 (hp'.symm.trans (hpeq.symm.trans h0))

/-- A simple path in the reduced Rauzy graph `Γ'_n`. -/
def isSimplePath (x : ℕ → Fin 5) (n : ℕ) (w : List (Fin 5)) : Prop :=
  IsFactor x w ∧ n + 1 ≤ w.length ∧
  w.take n ∈ specSet x n ∧
  w.drop (w.length - n) ∈ specSet x n ∧
  ∀ k : ℕ, 1 ≤ k → k + n < w.length → (w.drop k).take n ∉ specSet x n

lemma isSimplePath_reverse (x : ℕ → Fin 5)
    (hRev : ∀ w, IsFactor x w → IsFactor x w.reverse) {n : ℕ} {w : List (Fin 5)}
    (hw : isSimplePath x n w) : isSimplePath x n w.reverse := by
  obtain ⟨hf, hlen, hpre, hsuf, hmid⟩ := hw
  refine ⟨hRev w hf, by simp [hlen], ?_, ?_, ?_⟩
  · have : w.reverse.take n = (w.drop (w.length - n)).reverse := by
      rw [List.take_reverse]
    rw [this]; exact specSet_rev_closed x hRev n hsuf
  · have : w.reverse.drop (w.reverse.length - n) = (w.take n).reverse := by
      rw [List.length_reverse, List.drop_reverse]; simp [Nat.sub_sub_self (by omega : n ≤ w.length)]
    rw [this]; exact specSet_rev_closed x hRev n hpre
  · intro k hk1 hk2 hmem
    simp only [List.length_reverse] at hk2
    have heq : (w.reverse.drop k).take n = ((w.drop (w.length - k - n)).take n).reverse := by
      rw [List.drop_reverse, List.take_reverse]
      congr 1; rw [List.length_take, Nat.min_eq_left (by omega)]
      apply List.ext_getElem (by simp; omega)
      intro t h1 h2; simp only [List.getElem_take, List.getElem_drop]
    rw [heq] at hmem
    have hmem' := specSet_rev_closed x hRev n hmem
    rw [List.reverse_reverse] at hmem'
    exact hmid (w.length - k - n) (by omega) (by omega) hmem'

/-- Length bound on simple paths: `|w| ≤ |factorSet x n| + n + 1`. -/
lemma isSimplePath_len_le (x : ℕ → Fin 5)
    (hUR : UniformlyRecurrent' x)
    (hAp : ∀ p : ℕ, 1 ≤ p → ∃ i : ℕ, x (i + p) ≠ x i)
    {n : ℕ} {w : List (Fin 5)} (hw : isSimplePath x n w) :
    w.length ≤ (factorSet x n).card + n + 1 := by
  classical
  by_contra hgt; push Not at hgt
  obtain ⟨pos, hpos⟩ := hw.1
  let f : Fin ((factorSet x n).card + 1) → List (Fin 5) := fun k =>
    (w.drop (k.val + 1)).take n
  have hmaps : ∀ k, f k ∈ factorSet x n := by
    intro k
    have hlen_f : (f k).length = n := by simp [f]; omega
    have hinf : f k <:+: w := by
      refine ⟨w.take (k.val + 1), w.drop (k.val + 1 + n), ?_⟩
      simp [f, List.drop_drop, List.take_append_drop]
    exact (mem_factorSet_iff x n _).mpr ⟨hlen_f, isFactor_of_infix hinf hw.1⟩
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hle := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin ((factorSet x n).card + 1))))
      f (fun k _ => hmaps k) (fun a _ b _ h => hinj h)
    simp at hle
  rw [Function.not_injective_iff] at hnotinj
  obtain ⟨k1, k2, hfeq, hne⟩ := hnotinj
  wlog hlt : k1.val < k2.val generalizing k1 k2
  · exact this k2 k1 hfeq.symm hne.symm (by omega)
  set i := k1.val + 1
  set p := k2.val - k1.val
  have hp : 1 ≤ p := by omega
  have hdet_int : ∀ u ∈ factorSet x n, u ∉ specSet x n →
      ∀ a b : ℕ, slice x a n = u → slice x b n = u → x (a + n) = x (b + n) := by
    intro u hu hns a b ha hb
    have hpos_r := Finset.card_pos.mpr (rightExt_nonempty x ((mem_factorSet_iff x n u).mp hu).2)
    have hlt2 : (rightExt x u).card < 2 := by
      by_contra h2; push Not at h2
      exact hns ((mem_specSet_iff x n u).mpr ⟨((mem_factorSet_iff x n u).mp hu).1,
        ((mem_factorSet_iff x n u).mp hu).2, Or.inr h2⟩)
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (show (rightExt x u).card = 1 by omega)
    have hmem : ∀ s, slice x s n = u → x (s + n) ∈ rightExt x u := by
      intro s hs
      simp only [rightExt, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨s, fun t ht => ?_⟩
      have hulen : u.length = n := ((mem_factorSet_iff x n u).mp hu).1
      by_cases htn : t < n
      · rw [List.getElem_append_left (by omega)]
        have := congrArg (fun l => l[t]?) hs
        rw [List.getElem?_eq_getElem (by simp [slice]; omega),
          List.getElem?_eq_getElem (by omega)] at this
        simpa [slice] using Option.some.inj this
      · have hteq : t = n := by simp [hulen] at ht; omega
        subst hteq; rw [List.getElem_append_right (by omega)]; simp [hulen]
    have h1 := hmem a ha; rw [hc, Finset.mem_singleton] at h1
    have h2 := hmem b hb; rw [hc, Finset.mem_singleton] at h2
    exact h1.trans h2.symm
  have hshift : ∀ t : ℕ, i + p + t + n ≤ w.length →
      (w.drop (i + t)).take n = (w.drop (i + p + t)).take n := by
    intro t
    induction t with
    | zero => intro _; rw [show i + p + 0 = k2.val + 1 by omega, show i + 0 = k1.val + 1 by omega]; exact hfeq
    | succ t ih =>
      intro hbd
      have hprev := ih (by omega)
      have hlen_u : ((w.drop (i + t)).take n).length = n := by simp; omega
      have hns : (w.drop (i + t)).take n ∉ specSet x n := hw.2.2.2.2 (i + t) (by omega) (by omega)
      have hu_fac : (w.drop (i + t)).take n ∈ factorSet x n := by
        refine (mem_factorSet_iff x n _).mpr ⟨hlen_u, isFactor_of_infix ?_ hw.1⟩
        exact ⟨w.take (i + t), w.drop (i + t + n), by
          have := List.take_append_drop n (w.drop (i + t))
          rw [List.drop_drop] at this
          calc w.take (i + t) ++ (w.drop (i + t)).take n ++ w.drop (i + t + n)
              = w.take (i + t) ++ ((w.drop (i + t)).take n ++ w.drop (i + t + n)) := by rw [List.append_assoc]
            _ = w.take (i + t) ++ w.drop (i + t) := by rw [this]
            _ = w := List.take_append_drop _ _⟩
      have hsa : slice x (pos + (i + t)) n = (w.drop (i + t)).take n := by
        apply List.ext_getElem (by simp [slice, hlen_u])
        intro j h1 h2; simp only [slice, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
        rw [Nat.add_assoc]; exact hpos (i + t + j) (by simp [slice] at h1; omega)
      have hsb : slice x (pos + (i + p + t)) n = (w.drop (i + t)).take n := by
        rw [hprev]; apply List.ext_getElem (by simp [slice]; omega)
        intro j h1 h2; simp only [slice, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
        have hj' : j < n := by simp [slice] at h1; omega
        rw [Nat.add_assoc]; exact hpos (i + p + t + j) (by omega)
      have heq_next := hdet_int _ hu_fac hns _ _ hsa hsb
      apply List.ext_getElem (by simp; omega)
      intro j h1 h2
      have hjn_lt : j < n := by simp at h1; omega
      simp only [List.getElem_take, List.getElem_drop]
      by_cases hjn : j + 1 < n
      · have := congrArg (fun l => l[j + 1]?) hprev
        rw [List.getElem?_eq_getElem (by simp; omega),
          List.getElem?_eq_getElem (by simp; omega)] at this
        have h := Option.some.inj this
        simp only [List.getElem_take, List.getElem_drop] at h
        convert h using 2 <;> omega
      · have hjeq : j + 1 = n := by omega
        have h1' := hpos (i + t + n) (by omega)
        have h2' := hpos (i + p + t + n) (by omega)
        have hidx1 : pos + (i + t + n) = pos + i + t + n := by omega
        have hidx2 : pos + (i + p + t + n) = pos + (i + p + t) + n := by omega
        have he1 : x (pos + i + t + n) = w[i + (t + 1) + j]'(by omega) := by
          rw [← hidx1, h1']; congr 1; omega
        have he2 : x (pos + (i + p + t) + n) = w[i + p + (t + 1) + j]'(by omega) := by
          rw [← hidx2, h2']; congr 1; omega
        rw [← Nat.add_assoc] at heq_next
        exact he1.symm.trans (heq_next.trans he2)
  have hlast := hshift (w.length - n - (i + p)) (by omega)
  have hspec : (w.drop (w.length - n)).take n ∈ specSet x n := by
    rw [List.take_of_length_le (by simp; omega)]; exact hw.2.2.2.1
  rw [show i + p + (w.length - n - (i + p)) = w.length - n by omega] at hlast
  rw [← hlast] at hspec
  exact hw.2.2.2.2 (i + (w.length - n - (i + p))) (by omega) (by omega) hspec

/-- Finite set of all simple paths in `Γ'_n`. -/
noncomputable def simplePaths (x : ℕ → Fin 5) (n : ℕ) : Finset (List (Fin 5)) := by
  classical
  exact ((Finset.range ((factorSet x n).card + n + 2)).biUnion fun m =>
    factorSet x m).filter (isSimplePath x n)

lemma mem_simplePaths_iff (x : ℕ → Fin 5)
    (hUR : UniformlyRecurrent' x)
    (hAp : ∀ p : ℕ, 1 ≤ p → ∃ i : ℕ, x (i + p) ≠ x i)
    (n : ℕ) (w : List (Fin 5)) :
    w ∈ simplePaths x n ↔ isSimplePath x n w := by
  classical
  unfold simplePaths
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_factorSet_iff]
  constructor
  · exact fun h => h.2
  · intro hw
    have hle := isSimplePath_len_le x hUR hAp hw
    exact ⟨⟨w.length, by omega, rfl, hw.1⟩, hw⟩

/-- Extension to the right from any factor `u ++ [b]` hits `specSet x n` uniquely. -/
lemma exists_unique_right_ext_spec (x : ℕ → Fin 5)
    (hUR : UniformlyRecurrent' x)
    (hAp : ∀ p : ℕ, 1 ≤ p → ∃ i : ℕ, x (i + p) ≠ x i)
    {n : ℕ} {i : ℕ} (hi : slice x i n ∈ specSet x n) :
    ∃ e ∈ simplePaths x n, e.take (n + 1) = slice x i (n + 1) := by
  obtain ⟨s, hs⟩ := specSet_nonempty x hUR hAp n
  have hsf : IsFactor x s := ((mem_specSet_iff x n s).mp hs).2.1
  have hslen : s.length = n := ((mem_specSet_iff x n s).mp hs).1
  obtain ⟨R, hR⟩ := hUR s hsf
  obtain ⟨j, hj1, _, hbj⟩ := hR (i + 1)
  have hex : ∃ m : ℕ, 1 ≤ m ∧ slice x (i + m) n ∈ specSet x n := by
    refine ⟨j - i, by omega, ?_⟩
    have : slice x (i + (j - i)) n = s := by
      rw [show i + (j - i) = j by omega]
      simpa [hslen] using slice_eq_of_blockEq hbj
    rwa [this]
  classical
  let m0 := Nat.find hex
  have hm0 := Nat.find_spec hex
  have hmin : ∀ k, 1 ≤ k → k < m0 → slice x (i + k) n ∉ specSet x n := by
    intro k hk1 hk2 hmem; exact Nat.find_min hex hk2 ⟨hk1, hmem⟩
  refine ⟨slice x i (m0 + n), ?_, ?_⟩
  · rw [mem_simplePaths_iff x hUR hAp]
    have hm0_pos : 1 ≤ m0 := hm0.1
    refine ⟨slice_isFactor x i (m0 + n), by simp [slice]; omega, ?_, ?_, ?_⟩
    · have : (slice x i (m0 + n)).take n = slice x i n := by
        apply List.ext_getElem (by simp [slice])
        intro t h1 h2; simp [slice]
      rwa [this]
    · have : (slice x i (m0 + n)).drop ((slice x i (m0 + n)).length - n) = slice x (i + m0) n := by
        apply List.ext_getElem (by simp [slice])
        intro t h1 h2; simp only [slice, List.getElem_drop, List.getElem_ofFn, List.length_ofFn]
        congr 1; omega
      rw [this]; exact hm0.2
    · intro k hk1 hk2
      have hk_lt : k < m0 := by simp [slice] at hk2; omega
      have : ((slice x i (m0 + n)).drop k).take n = slice x (i + k) n := by
        apply List.ext_getElem (by simp [slice]; omega)
        intro t h1 h2; simp only [slice, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
        congr 1; omega
      rw [this]; exact hmin k hk1 hk_lt
  · apply List.ext_getElem (by simp [slice]; omega)
    intro t h1 h2; simp only [List.getElem_take, slice, List.getElem_ofFn]

/-- Two simple paths sharing the same starting edge `e.take (n + 1)` are equal. -/
lemma simplePath_unique_of_take (x : ℕ → Fin 5) {n : ℕ} {e1 e2 : List (Fin 5)}
    (h1 : isSimplePath x n e1) (h2 : isSimplePath x n e2)
    (htake : e1.take (n + 1) = e2.take (n + 1)) : e1 = e2 := by
  have hdet : ∀ u ∈ factorSet x n, u ∉ specSet x n →
      ∀ a b : ℕ, slice x a n = u → slice x b n = u → x (a + n) = x (b + n) := by
    intro u hu hns a b ha hb
    have hpos_r := Finset.card_pos.mpr (rightExt_nonempty x ((mem_factorSet_iff x n u).mp hu).2)
    have hlt2 : (rightExt x u).card < 2 := by
      by_contra h2'; push Not at h2'
      exact hns ((mem_specSet_iff x n u).mpr ⟨((mem_factorSet_iff x n u).mp hu).1,
        ((mem_factorSet_iff x n u).mp hu).2, Or.inr h2'⟩)
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (show (rightExt x u).card = 1 by omega)
    have hmem : ∀ s, slice x s n = u → x (s + n) ∈ rightExt x u := by
      intro s hs
      simp only [rightExt, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨s, fun t ht => ?_⟩
      have hulen : u.length = n := ((mem_factorSet_iff x n u).mp hu).1
      by_cases htn : t < n
      · rw [List.getElem_append_left (by omega)]
        have := congrArg (fun l => l[t]?) hs
        rw [List.getElem?_eq_getElem (by simp [slice]; omega),
          List.getElem?_eq_getElem (by omega)] at this
        simpa [slice] using Option.some.inj this
      · have hteq : t = n := by simp [hulen] at ht; omega
        subst hteq; rw [List.getElem_append_right (by omega)]; simp [hulen]
    have ha' := hmem a ha; rw [hc, Finset.mem_singleton] at ha'
    have hb' := hmem b hb; rw [hc, Finset.mem_singleton] at hb'
    exact ha'.trans hb'.symm
  obtain ⟨p1, hp1⟩ := h1.1
  obtain ⟨p2, hp2⟩ := h2.1
  have hprefix : ∀ k : ℕ, k ≤ min e1.length e2.length → e1.take k = e2.take k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hkle
      by_cases hkn : k < n + 1
      · have := congrArg (List.take (k + 1)) htake
        simp only [List.take_take, Nat.min_eq_left (by omega : k + 1 ≤ n + 1)] at this
        exact this
      · have hprev := ih (by omega)
        have hlen_u : ((e1.drop (k - n)).take n).length = n := by simp; omega
        have heq_u : (e1.drop (k - n)).take n = (e2.drop (k - n)).take n := by
          apply List.ext_getElem (by simp; omega)
          intro t ht1 ht2
          have ht_lt : t < n := by simp at ht1; omega
          simp only [List.getElem_take, List.getElem_drop]
          have := congrArg (fun l => l[k - n + t]?) hprev
          rw [List.getElem?_eq_getElem (by simp; omega),
            List.getElem?_eq_getElem (by simp; omega)] at this
          simpa using Option.some.inj this
        have hns : (e1.drop (k - n)).take n ∉ specSet x n :=
          h1.2.2.2.2 (k - n) (by omega) (by omega)
        have hu_fac : (e1.drop (k - n)).take n ∈ factorSet x n := by
          refine (mem_factorSet_iff x n _).mpr ⟨hlen_u, isFactor_of_infix ?_ h1.1⟩
          exact ⟨e1.take (k - n), e1.drop k, by
            have := List.take_append_drop n (e1.drop (k - n))
            rw [List.drop_drop, show k - n + n = k by omega] at this
            calc e1.take (k - n) ++ (e1.drop (k - n)).take n ++ e1.drop k
                = e1.take (k - n) ++ ((e1.drop (k - n)).take n ++ e1.drop k) := by rw [List.append_assoc]
              _ = e1.take (k - n) ++ e1.drop (k - n) := by rw [this]
              _ = e1 := List.take_append_drop _ _⟩
        have hsa : slice x (p1 + (k - n)) n = (e1.drop (k - n)).take n := by
          apply List.ext_getElem (by simp [slice, hlen_u])
          intro t ht1 ht2; simp only [slice, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
          rw [Nat.add_assoc]; exact hp1 (k - n + t) (by simp [slice] at ht1; omega)
        have hsb : slice x (p2 + (k - n)) n = (e1.drop (k - n)).take n := by
          rw [heq_u]; apply List.ext_getElem (by simp [slice]; omega)
          intro t ht1 ht2; simp only [slice, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
          have ht_lt : t < n := by simp [slice] at ht1; omega
          rw [Nat.add_assoc]; exact hp2 (k - n + t) (by omega)
        have hnext := hdet _ hu_fac hns _ _ hsa hsb
        have h1' := hp1 k (by omega)
        have h2' := hp2 k (by omega)
        have hkval : e1[k]'(by omega) = e2[k]'(by omega) := by
          rw [show p1 + (k - n) + n = p1 + k by omega,
            show p2 + (k - n) + n = p2 + k by omega] at hnext
          exact h1'.symm.trans (hnext.trans h2')
        apply List.ext_getElem (by simp; omega)
        intro t ht1 ht2
        by_cases htk : t < k
        · have := congrArg (fun l => l[t]?) hprev
          rw [List.getElem?_eq_getElem (by simp; omega),
            List.getElem?_eq_getElem (by simp; omega)] at this
          simpa using Option.some.inj this
        · have hteq : t = k := by simp at ht1; omega
          subst hteq; simpa using hkval
  have hlen_eq : e1.length = e2.length := by
    by_contra hne
    have hlt_or : e1.length < e2.length ∨ e2.length < e1.length := by omega
    have hcontra : ∀ a b : List (Fin 5), isSimplePath x n a → isSimplePath x n b →
        a.take (n + 1) = b.take (n + 1) → a.length < b.length → False := by
      intro a b ha hb ht hlt
      have hp : a.take a.length = b.take a.length := by
        have := (show a = b → True from fun _ => trivial)
        exact by
          clear this
          have hpre : ∀ k : ℕ, k ≤ min a.length b.length → a.take k = b.take k := by
            intro k; induction k with
            | zero => intro _; simp
            | succ k ih =>
              intro hkle
              by_cases hkn : k < n + 1
              · have := congrArg (List.take (k + 1)) ht
                simp only [List.take_take, Nat.min_eq_left (by omega : k + 1 ≤ n + 1)] at this
                exact this
              · have hprev' := ih (by omega)
                obtain ⟨pa', hpa'⟩ := ha.1; obtain ⟨pb', hpb'⟩ := hb.1
                have hlen_u' : ((a.drop (k - n)).take n).length = n := by simp; omega
                have heq_u' : (a.drop (k - n)).take n = (b.drop (k - n)).take n := by
                  apply List.ext_getElem (by simp; omega)
                  intro t ht1 ht2; have ht_lt : t < n := by simp at ht1; omega
                  simp only [List.getElem_take, List.getElem_drop]
                  have := congrArg (fun l => l[k - n + t]?) hprev'
                  rw [List.getElem?_eq_getElem (by simp; omega),
                    List.getElem?_eq_getElem (by simp; omega)] at this
                  simpa using Option.some.inj this
                have hns' : (a.drop (k - n)).take n ∉ specSet x n := ha.2.2.2.2 (k - n) (by omega) (by omega)
                have hu_fac' : (a.drop (k - n)).take n ∈ factorSet x n := by
                  refine (mem_factorSet_iff x n _).mpr ⟨hlen_u', isFactor_of_infix ?_ ha.1⟩
                  exact ⟨a.take (k - n), a.drop k, by
                    have := List.take_append_drop n (a.drop (k - n))
                    rw [List.drop_drop, show k - n + n = k by omega] at this
                    calc a.take (k - n) ++ (a.drop (k - n)).take n ++ a.drop k
                        = a.take (k - n) ++ ((a.drop (k - n)).take n ++ a.drop k) := by rw [List.append_assoc]
                      _ = a.take (k - n) ++ a.drop (k - n) := by rw [this]
                      _ = a := List.take_append_drop _ _⟩
                have hsa' : slice x (pa' + (k - n)) n = (a.drop (k - n)).take n := by
                  apply List.ext_getElem (by simp [slice, hlen_u'])
                  intro t ht1 ht2; simp only [slice, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
                  rw [Nat.add_assoc]; exact hpa' (k - n + t) (by simp [slice] at ht1; omega)
                have hsb' : slice x (pb' + (k - n)) n = (a.drop (k - n)).take n := by
                  rw [heq_u']; apply List.ext_getElem (by simp [slice]; omega)
                  intro t ht1 ht2; simp only [slice, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
                  have ht_lt : t < n := by simp [slice] at ht1; omega
                  rw [Nat.add_assoc]; exact hpb' (k - n + t) (by omega)
                have hnext' := hdet _ hu_fac' hns' _ _ hsa' hsb'
                have ha' := hpa' k (by omega); have hb' := hpb' k (by omega)
                rw [show pa' + (k - n) + n = pa' + k by omega, show pb' + (k - n) + n = pb' + k by omega] at hnext'
                have hkval' : a[k]'(by omega) = b[k]'(by omega) := ha'.symm.trans (hnext'.trans hb')
                apply List.ext_getElem (by simp; omega)
                intro t ht1 ht2
                by_cases htk : t < k
                · have := congrArg (fun l => l[t]?) hprev'
                  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at this
                  simpa using Option.some.inj this
                · have hteq : t = k := by simp at ht1; omega
                  subst hteq; simpa using hkval'
          exact hpre a.length (by omega)
      have heq_s : a.drop (a.length - n) = (b.drop (a.length - n)).take n := by
        have ha_len : n ≤ a.length := by have := ha.2.1; omega
        have hb_len : n ≤ b.length := by have := hb.2.1; omega
        apply List.ext_getElem (by simp only [List.length_drop, List.length_take]; omega)
        intro t ht1 ht2
        have ht_lt : t < n := by simp only [List.length_drop] at ht1; omega
        simp only [List.getElem_drop, List.getElem_take]
        have := congrArg (fun l => l[a.length - n + t]?) hp
        rw [List.getElem?_eq_getElem (by simp only [List.length_take]; omega),
          List.getElem?_eq_getElem (by simp only [List.length_take]; omega)] at this
        simpa only [List.getElem_take, Option.some.injEq] using this
      have ha_suf := ha.2.2.2.1
      rw [heq_s] at ha_suf
      exact hb.2.2.2.2 (a.length - n) (by have := ha.2.1; omega) (by have := ha.2.1; omega) ha_suf
    rcases hlt_or with hlt | hlt
    · exact hcontra e1 e2 h1 h2 htake hlt
    · exact hcontra e2 e1 h2 h1 htake.symm hlt
  have := hprefix e1.length (by omega)
  rwa [List.take_length, show e1.length = e2.length from hlen_eq, List.take_length] at this

/-- Euler identity for the reduced Rauzy graph `Γ'_n`. -/
lemma card_simplePaths_sub_specSet (x : ℕ → Fin 5)
    (hUR : UniformlyRecurrent' x)
    (hAp : ∀ p : ℕ, 1 ≤ p → ∃ i : ℕ, x (i + p) ≠ x i)
    (n : ℕ) :
    ((simplePaths x n).card : ℤ) - (specSet x n).card =
      ((factorSet x (n + 1)).card : ℤ) - (factorSet x n).card := by
  classical
  have hbij : (simplePaths x n).card = ∑ u ∈ specSet x n, (rightExt x u).card := by
    have : (simplePaths x n).card = ((specSet x n).sigma fun u => rightExt x u).card := by
      apply Finset.card_bij (fun e he =>
        have hsp := (mem_simplePaths_iff x hUR hAp n e).mp he
        ⟨e.take n, e[n]'(by have := hsp.2.1; omega)⟩)
      · intro e he
        have hsp := (mem_simplePaths_iff x hUR hAp n e).mp he
        simp only [Finset.mem_sigma, rightExt, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hsp.2.2.1, ?_⟩
        have hpre : e.take n ++ [e[n]'(by have := hsp.2.1; omega)] = e.take (n + 1) := by
          apply List.ext_getElem (by simp only [List.length_append, List.length_take, List.length_singleton]; have := hsp.2.1; omega)
          intro t ht1 ht2
          by_cases htn : t < n
          · rw [List.getElem_append_left (by simp only [List.length_take]; have := hsp.2.1; omega)]; simp
          · have hteq : t = n := by simp only [List.length_append, List.length_take, List.length_singleton] at ht1; have := hsp.2.1; omega
            subst hteq; rw [List.getElem_append_right (by simp only [List.length_take]; have := hsp.2.1; omega)]; simp
        rw [hpre]
        exact isFactor_of_infix ⟨[], e.drop (n + 1), by simp [List.take_append_drop]⟩ hsp.1
      · intro e1 he1 e2 he2 heq
        have h1 := (mem_simplePaths_iff x hUR hAp n e1).mp he1
        have h2 := (mem_simplePaths_iff x hUR hAp n e2).mp he2
        have hfst : e1.take n = e2.take n := congrArg Sigma.fst heq
        have hsnd : e1[n]'(by have := h1.2.1; omega) = e2[n]'(by have := h2.2.1; omega) := by
          have := congrArg (fun p : (u : List (Fin 5)) × Fin 5 => p.2) heq; exact this
        apply simplePath_unique_of_take x h1 h2
        apply List.ext_getElem (by simp only [List.length_take]; have := h1.2.1; have := h2.2.1; omega)
        intro t ht1 ht2
        by_cases htn : t < n
        · have := congrArg (fun l => l[t]?) hfst
          rw [List.getElem?_eq_getElem (by simp only [List.length_take]; have := h1.2.1; omega),
            List.getElem?_eq_getElem (by simp only [List.length_take]; have := h2.2.1; omega)] at this
          simpa only [List.getElem_take, Option.some.injEq] using this
        · have hteq : t = n := by simp only [List.length_take] at ht1; omega
          subst hteq; simpa only [List.getElem_take] using hsnd
      · intro ⟨u, b⟩ hub
        simp only [Finset.mem_sigma, rightExt, Finset.mem_filter, Finset.mem_univ, true_and] at hub
        obtain ⟨i, hi⟩ := hub.2
        have hulen : u.length = n := ((mem_specSet_iff x n u).mp hub.1).1
        have hsi : slice x i n = u := by
          apply List.ext_getElem (by simp [slice, hulen])
          intro t h1 h2; simp only [slice, List.getElem_ofFn]
          have := hi t (by simp only [List.length_append, List.length_singleton]; omega)
          rwa [List.getElem_append_left h2] at this
        have hsi1 : slice x i (n + 1) = u ++ [b] := by
          apply List.ext_getElem (by simp [slice, hulen])
          intro t h1 h2; simp only [slice, List.getElem_ofFn]; exact hi t (by omega)
        obtain ⟨e, he, htake⟩ := exists_unique_right_ext_spec x hUR hAp (by rw [hsi]; exact hub.1)
        refine ⟨e, he, ?_⟩
        rw [hsi1] at htake
        apply Sigma.ext
        · have := congrArg (List.take n) htake
          simpa [List.take_take, hulen] using this
        · apply heq_of_eq
          have := congrArg (fun l => l[n]?) htake
          have hsp := (mem_simplePaths_iff x hUR hAp n e).mp he
          rw [List.getElem?_eq_getElem (by simp; have := hsp.2.1; omega),
            List.getElem?_eq_getElem (by simp [hulen])] at this
          have h := Option.some.inj this
          simpa [List.getElem_append_right (show u.length ≤ n by omega), hulen] using h
    rw [this, Finset.card_sigma]
  rw [card_factorSet_succ_sub x n, hbij]
  have hzero : ∀ u ∈ factorSet x n, u ∉ specSet x n → ((rightExt x u).card : ℤ) - 1 = 0 := by
    intro u hu hns
    have hpos := Finset.card_pos.mpr (rightExt_nonempty x ((mem_factorSet_iff x n u).mp hu).2)
    have hlt : (rightExt x u).card < 2 := by
      by_contra h2; push Not at h2
      exact hns ((mem_specSet_iff x n u).mpr ⟨((mem_factorSet_iff x n u).mp hu).1,
        ((mem_factorSet_iff x n u).mp hu).2, Or.inr h2⟩)
    omega
  have hsub_s : specSet x n ⊆ factorSet x n := Finset.filter_subset _ _
  rw [← Finset.sum_subset hsub_s hzero]
  simp [Finset.sum_sub_distrib]

/-- Palindromic simple path bijection: `|palSP(n)| + |palSpec(n)| = P(n) + P(n+1)`. -/
lemma card_pal_simplePaths_add_spec (x : ℕ → Fin 5)
    (hRev : ∀ w, IsFactor x w → IsFactor x w.reverse)
    (hUR : UniformlyRecurrent' x)
    (hAp : ∀ p : ℕ, 1 ≤ p → ∃ i : ℕ, x (i + p) ≠ x i)
    (n : ℕ) :
    ((simplePaths x n).filter (fun e => e.reverse = e)).card +
      ((specSet x n).filter (fun u => u.reverse = u)).card =
      (palSet x n).card + (palSet x (n + 1)).card := by
  classical
  set palSP := (simplePaths x n).filter (fun e => e.reverse = e)
  set palSP_ev := palSP.filter (fun e => (e.length - n) % 2 = 0)
  set palSP_od := palSP.filter (fun e => (e.length - n) % 2 = 1)
  have hsplit_sp : palSP.card = palSP_ev.card + palSP_od.card := by
    have := Finset.card_filter_add_card_filter_not (s := palSP) (p := fun e => (e.length - n) % 2 = 0)
    have hneg : palSP.filter (fun e => ¬ (e.length - n) % 2 = 0) = palSP_od := by
      ext e; simp only [palSP_od, Finset.mem_filter]; constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    rw [hneg] at this; exact this.symm
  have hcenter_ext : ∀ q : List (Fin 5), IsFactor x q → q.reverse = q →
      (q.length = n ∨ q.length = n + 1) →
      (q.length = n → q ∉ specSet x n) →
      ∃ e ∈ palSP, e.length % 2 = q.length % 2 ∧
        (e.drop ((e.length - q.length) / 2)).take q.length = q := by
    intro q hqf hqpal hqlen hqns
    obtain ⟨i, hi⟩ := hqf
    obtain ⟨s, hs⟩ := specSet_nonempty x hUR hAp n
    have hsf := ((mem_specSet_iff x n s).mp hs).2.1
    have hslen := ((mem_specSet_iff x n s).mp hs).1
    obtain ⟨R, hR⟩ := hUR s hsf
    obtain ⟨j2, hj2, _, hbj2⟩ := hR (i + q.length - n)
    have hex2 : ∃ k : ℕ, slice x (i + q.length - n + k) n ∈ specSet x n := by
      refine ⟨j2 - (i + q.length - n), ?_⟩
      have : slice x (i + q.length - n + (j2 - (i + q.length - n))) n = s := by
        rw [show i + q.length - n + (j2 - (i + q.length - n)) = j2 by omega]
        simpa [hslen] using slice_eq_of_blockEq hbj2
      rwa [this]
    let k0 := Nat.find hex2
    have hk0 : slice x (i + q.length - n + k0) n ∈ specSet x n := Nat.find_spec hex2
    have hmin2 : ∀ k, k < k0 → slice x (i + q.length - n + k) n ∉ specSet x n := by
      intro k hk hm; exact Nat.find_min hex2 hk hm
    have hpos_len : q.length + k0 ≥ n + 1 := by
      rcases hqlen with hq0 | hq1
      · by_cases hk0z : k0 = 0
        · exfalso
          have heq0 : slice x (i + q.length - n + k0) n = q := by
            rw [hk0z, show i + q.length - n + 0 = i by omega]
            simpa [hq0] using slice_eq_of_blockEq hi
          rw [heq0] at hk0; exact hqns hq0 hk0
        · omega
      · omega
    obtain ⟨R2, hR2⟩ := hUR (slice x i (q.length + k0)) (slice_isFactor x i (q.length + k0))
    obtain ⟨pos, hpos1, _, hbpos⟩ := hR2 k0
    have hright_ext : slice x pos (q.length + k0) = slice x i (q.length + k0) := by
      simpa [slice] using slice_eq_of_blockEq hbpos
    have hq_pos : slice x pos q.length = q := by
      apply List.ext_getElem (by simp [slice])
      intro t h1 h2
      have h1' := congrArg (fun l => l[t]?) hright_ext
      rw [List.getElem?_eq_getElem (by simp only [slice_length]; omega),
        List.getElem?_eq_getElem (by simp only [slice_length]; omega)] at h1'
      have := Option.some.inj h1'
      simp only [slice, List.getElem_ofFn] at this ⊢
      exact this.trans (hi t h2)
    have hns_pos : ∀ k, k < k0 → slice x (pos + (q.length - n) + k) n ∉ specSet x n := by
      intro k hk
      have heq_sl : slice x (pos + (q.length - n) + k) n = slice x (i + q.length - n + k) n := by
        apply List.ext_getElem (by simp [slice])
        intro t h1 h2
        have ht_lt : t < n := by simp only [slice_length] at h1; exact h1
        have hqge : n ≤ q.length := by rcases hqlen with h | h <;> omega
        have h1' := congrArg (fun l => l[q.length - n + k + t]?) hright_ext
        rw [List.getElem?_eq_getElem (by simp only [slice_length]; omega),
          List.getElem?_eq_getElem (by simp only [slice_length]; omega)] at h1'
        have := Option.some.inj h1'
        simp only [slice, List.getElem_ofFn] at this ⊢
        rwa [show pos + (q.length - n) + k + t = pos + (q.length - n + k + t) by omega,
          show i + q.length - n + k + t = i + (q.length - n + k + t) by omega]
      rw [heq_sl]; exact hmin2 k hk
    have hsp_end : slice x (pos + (q.length - n) + k0) n ∈ specSet x n := by
      have heq_sl : slice x (pos + (q.length - n) + k0) n = slice x (i + q.length - n + k0) n := by
        apply List.ext_getElem (by simp [slice])
        intro t h1 h2
        have ht_lt : t < n := by simp only [slice_length] at h1; exact h1
        have hqge : n ≤ q.length := by rcases hqlen with h | h <;> omega
        have h1' := congrArg (fun l => l[q.length - n + k0 + t]?) hright_ext
        rw [List.getElem?_eq_getElem (by simp only [slice_length]; omega),
          List.getElem?_eq_getElem (by simp only [slice_length]; omega)] at h1'
        have := Option.some.inj h1'
        simp only [slice, List.getElem_ofFn] at this ⊢
        rwa [show pos + (q.length - n) + k0 + t = pos + (q.length - n + k0 + t) by omega,
          show i + q.length - n + k0 + t = i + (q.length - n + k0 + t) by omega]
      rwa [heq_sl]
    have hsym_eq : ∀ k : ℕ, 1 ≤ k → k ≤ k0 →
        x (pos - k) = x (pos + q.length + k - 1) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk1 hk_le
        have hstep_det : ∀ u ∈ factorSet x n, u ∉ specSet x n →
            ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → slice x a n = u → slice x b n = u →
            x (a - 1) = x (b - 1) := by
          intro u hu hns a b ha1 hb1 ha hb
          have hpos_l := Finset.card_pos.mpr (leftExt_nonempty x (fun w hw => by
            obtain ⟨Rw, hRw⟩ := hUR w hw
            obtain ⟨jw, hjw, _, hbjw⟩ := hRw 1
            exact ⟨jw, hjw, hbjw⟩) ((mem_factorSet_iff x n u).mp hu).2)
          have hlt2 : (leftExt x u).card < 2 := by
            by_contra h2; push Not at h2
            exact hns ((mem_specSet_iff x n u).mpr ⟨((mem_factorSet_iff x n u).mp hu).1,
              ((mem_factorSet_iff x n u).mp hu).2, Or.inl h2⟩)
          obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (show (leftExt x u).card = 1 by omega)
          have hmem : ∀ s, 1 ≤ s → slice x s n = u → x (s - 1) ∈ leftExt x u := by
            intro s hs1 hs
            simp only [leftExt, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨s - 1, fun t ht => ?_⟩
            cases t with
            | zero => simp
            | succ t' =>
              have hulen : u.length = n := ((mem_factorSet_iff x n u).mp hu).1
              have ht' : t' < n := by simp [hulen] at ht; omega
              have := congrArg (fun l => l[t']?) hs
              rw [List.getElem?_eq_getElem (by simp [slice]; omega),
                List.getElem?_eq_getElem (by omega)] at this
              have := Option.some.inj this
              simp only [slice, List.getElem_ofFn] at this
              rw [show s - 1 + (t' + 1) = s + t' by omega]; simpa using this
          have h1 := hmem a ha1 ha; rw [hc, Finset.mem_singleton] at h1
          have h2 := hmem b hb1 hb; rw [hc, Finset.mem_singleton] at h2
          exact h1.trans h2.symm
        have hns_r := hns_pos (k - 1) (by omega)
        obtain ⟨rev_p, hrev_p⟩ := hRev (slice x pos (q.length + (k - 1) + 1)) (slice_isFactor x pos (q.length + (k - 1) + 1))
        have hu_eq : slice x (rev_p + 1) n = (slice x (pos + (q.length - n) + (k - 1)) n).reverse := by
          have hqge : n ≤ q.length := by rcases hqlen with h | h <;> omega
          apply List.ext_getElem (by simp [slice])
          intro t h1 h2
          have ht_lt : t < n := by simp only [slice_length] at h1; exact h1
          simp only [slice, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
          have := hrev_p (1 + t) (by simp only [List.length_reverse, slice_length]; omega)
          simp only [slice, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn] at this
          rw [show rev_p + (1 + t) = rev_p + 1 + t by omega] at this
          rw [this]; congr 1; omega
        have hl_eq : slice x (pos - (k - 1)) n = (slice x (pos + (q.length - n) + (k - 1)) n).reverse := by
          have hqge : n ≤ q.length := by rcases hqlen with h | h <;> omega
          apply List.ext_getElem (by simp [slice])
          intro t h1 h2
          have ht_lt : t < n := by simp only [slice_length] at h1; exact h1
          simp only [slice, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
          by_cases htk : t < k - 1
          · have hkt := ih (k - 1 - t) (by omega) (by omega) (by omega)
            rw [show pos - (k - 1) + t = pos - (k - 1 - t) by omega, hkt]; congr 1; omega
          · have hqt : t - (k - 1) < q.length := by omega
            have hq1 := congrArg (fun l => l[t - (k - 1)]?) hqpal
            rw [List.getElem?_reverse hqt, List.getElem?_eq_getElem (by omega),
              List.getElem?_eq_getElem hqt] at hq1
            have hq2 := Option.some.inj hq1
            have hqget1 := congrArg (fun l => l[t - (k - 1)]?) hq_pos
            rw [List.getElem?_eq_getElem (by simp only [slice_length]; omega),
              List.getElem?_eq_getElem hqt] at hqget1
            have hpa : x (pos - (k - 1) + t) = q[t - (k - 1)]'hqt := by
              have hidx : pos - (k - 1) + t = pos + (t - (k - 1)) := by omega
              simpa [slice, hidx] using Option.some.inj hqget1
            have hpb : x (pos + (q.length - n) + (k - 1) + (n - 1 - t)) = q[q.length - 1 - (t - (k - 1))]'(by omega) := by
              have hidx : pos + (q.length - n) + (k - 1) + (n - 1 - t) = pos + (q.length - 1 - (t - (k - 1))) := by omega
              have hqget := congrArg (fun l => l[q.length - 1 - (t - (k - 1))]?) hq_pos
              rw [List.getElem?_eq_getElem (by simp only [slice_length]; omega),
                List.getElem?_eq_getElem (by omega)] at hqget
              simpa [slice, hidx] using Option.some.inj hqget
            exact hpa.trans (hq2.symm.trans hpb.symm)
        have hns_rev : (slice x (pos + (q.length - n) + (k - 1)) n).reverse ∉ specSet x n := by
          intro hm; have := specSet_rev_closed x hRev n hm; rw [List.reverse_reverse] at this
          exact hns_r this
        have hfac_rev : (slice x (pos + (q.length - n) + (k - 1)) n).reverse ∈ factorSet x n :=
          (mem_factorSet_iff x n _).mpr ⟨by simp [slice], hRev _ (slice_isFactor x _ _)⟩
        have hpred := hstep_det _ hfac_rev hns_rev (pos - (k - 1)) (rev_p + 1) (by omega) (by omega) hl_eq hu_eq
        have hrev0 := hrev_p 0 (by simp only [List.length_reverse, slice_length]; omega)
        simp only [slice, Nat.add_zero, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn] at hrev0
        rw [show pos - k = pos - (k - 1) - 1 by omega, hpred, Nat.add_sub_cancel, hrev0]
        congr 1; omega
    set e := slice x (pos - k0) (q.length + 2 * k0)
    have hqge : n ≤ q.length := by rcases hqlen with h | h <;> omega
    have he_pal : e.reverse = e := by
      apply List.ext_getElem (by simp [e, slice])
      intro t h1 h2
      have ht_lt : t < q.length + 2 * k0 := by simp only [e, List.length_reverse, slice_length] at h1; omega
      simp only [e, slice, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
      by_cases ht1 : t < k0
      · rw [show pos - k0 + t = pos - (k0 - t) by omega, hsym_eq (k0 - t) (by omega) (by omega)]
        congr 1; omega
      · by_cases ht2 : t < k0 + q.length
        · have hq1 := congrArg (fun l => l[t - k0]?) hqpal
          rw [List.getElem?_reverse (by omega), List.getElem?_eq_getElem (by omega),
            List.getElem?_eq_getElem (by omega)] at hq1
          have hq2 := Option.some.inj hq1
          have hg1 := congrArg (fun l => l[t - k0]?) hq_pos
          have hg2 := congrArg (fun l => l[q.length - 1 - (t - k0)]?) hq_pos
          rw [List.getElem?_eq_getElem (by simp only [slice_length]; omega),
            List.getElem?_eq_getElem (by omega)] at hg1
          rw [List.getElem?_eq_getElem (by simp only [slice_length]; omega),
            List.getElem?_eq_getElem (by omega)] at hg2
          have h1' : x (pos + (t - k0)) = q[t - k0]'(by omega) := by simpa [slice] using Option.some.inj hg1
          have h2' : x (pos + (q.length - 1 - (t - k0))) = q[q.length - 1 - (t - k0)]'(by omega) := by
            simpa [slice] using Option.some.inj hg2
          rw [show pos - k0 + (q.length + 2 * k0 - 1 - t) = pos + (q.length - 1 - (t - k0)) by omega,
            show pos - k0 + t = pos + (t - k0) by omega, h1', h2', hq2]
        · have := hsym_eq (t - k0 - q.length + 1) (by omega) (by omega)
          rw [show pos - k0 + (q.length + 2 * k0 - 1 - t) = pos - (t - k0 - q.length + 1) by omega, this]
          congr 1; omega
    have he_suf_eq : e.drop (e.length - n) = slice x (pos + (q.length - n) + k0) n := by
      apply List.ext_getElem (by simp [e, slice]; omega)
      intro t h1 h2; simp only [e, slice, List.getElem_drop, List.getElem_ofFn, List.length_ofFn]
      congr 1; omega
    have he_pre_eq : e.take n = (slice x (pos + (q.length - n) + k0) n).reverse := by
      rw [← he_suf_eq]
      have := congrArg (List.take n) he_pal
      rw [List.take_reverse] at this
      exact this.symm
    have he_mid : ∀ m : ℕ, 1 ≤ m → m + n < e.length → (e.drop m).take n ∉ specSet x n := by
      intro m hm1 hm2
      have he_len : e.length = q.length + 2 * k0 := slice_length x _ _
      by_cases hm_right : k0 + (q.length - n) ≤ m
      · have heq_sl : (e.drop m).take n = slice x (pos + (q.length - n) + (m - (k0 + (q.length - n)))) n := by
          apply List.ext_getElem (by simp [e, slice]; omega)
          intro t h1 h2; simp only [e, slice, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
          congr 1; omega
        rw [heq_sl]; exact hns_pos (m - (k0 + (q.length - n))) (by omega)
      · have heq_sl : (e.drop m).take n = (slice x (pos + (q.length - n) + (k0 - m)) n).reverse := by
          have := congrArg (fun l => (l.drop m).take n) he_pal
          rw [← this, List.drop_reverse, List.take_reverse]
          congr 1
          have he_len' : e.length = q.length + 2 * k0 := slice_length x _ _
          apply List.ext_getElem (by simp only [List.length_take, List.length_drop, slice_length, he_len']; omega)
          intro t h1 h2
          have ht_lt : t < n := by simp only [List.length_drop, List.length_take, he_len'] at h1; omega
          have hmin_e : min (q.length + 2 * k0 - m) (q.length + 2 * k0) = q.length + 2 * k0 - m :=
            Nat.min_eq_left (by omega)
          have htl : (e.take (e.length - m)).length = q.length + 2 * k0 - m := by
            rw [List.length_take, he_len']; omega
          rw [List.getElem_drop, List.getElem_take]
          change (slice x (pos - k0) (q.length + 2 * k0))[(e.take (e.length - m)).length - n + t]'_ =
            (slice x (pos + (q.length - n) + (k0 - m)) n)[t]'h2
          rw [slice_getElem _ _ _ _ (by rw [htl]; omega), slice_getElem _ _ _ _ ht_lt]
          exact congrArg x (by rw [htl]; omega)
        rw [heq_sl]
        intro hmem; have := specSet_rev_closed x hRev n hmem; rw [List.reverse_reverse] at this
        exact hns_pos (k0 - m) (by omega) this
    refine ⟨e, ?_, by simp only [e, slice_length]; omega, ?_⟩
    · simp only [palSP, Finset.mem_filter]
      refine ⟨(mem_simplePaths_iff x hUR hAp n e).mpr
        ⟨slice_isFactor x _ _, by simp only [e, slice_length]; omega,
          by rw [he_pre_eq]; exact specSet_rev_closed x hRev n hsp_end,
          by rw [he_suf_eq]; exact hsp_end, he_mid⟩, he_pal⟩
    · apply List.ext_getElem (by simp only [e, List.length_take, List.length_drop, slice_length]; omega)
      intro t h1 h2
      have ht_lt : t < q.length := h2
      have hqt := congrArg (fun l => l[t]?) hq_pos
      rw [List.getElem?_eq_getElem (by simp only [slice_length]; omega), List.getElem?_eq_getElem ht_lt] at hqt
      have hres : x (pos + t) = q[t]'ht_lt := by simpa [slice] using Option.some.inj hqt
      have hidx : pos - k0 + ((e.length - q.length) / 2 + t) = pos + t := by simp only [e, slice_length]; omega
      rw [List.getElem_take, List.getElem_drop]
      have hres' : (slice x (pos - k0) (q.length + 2 * k0))[(e.length - q.length) / 2 + t]'(by
          simp only [e, slice_length]; omega) = x (pos + t) := by
        rw [slice_getElem]; congr 1; simp only [e, slice_length]; omega
      exact hres'.trans hres
  have hbij_ev : palSP_ev.card = ((palSet x n).filter fun q => q ∉ specSet x n).card := by
    apply Finset.card_bij (fun e _ => (e.drop ((e.length - n) / 2)).take n)
    · intro e he
      simp only [palSP_ev, palSP, Finset.mem_filter, mem_simplePaths_iff x hUR hAp, mem_palSet_iff] at he ⊢
      obtain ⟨⟨hsp, hpal⟩, hev⟩ := he
      have hlen : e.length ≥ n + 2 := by have := hsp.2.1; omega
      have hqlen : ((e.drop ((e.length - n) / 2)).take n).length = n := by simp; omega
      have hqpal : ((e.drop ((e.length - n) / 2)).take n).reverse = (e.drop ((e.length - n) / 2)).take n := by
        apply List.ext_getElem (by simp [hqlen])
        intro t h1 h2; simp only [List.getElem_reverse, hqlen, List.getElem_take, List.getElem_drop]
        have := congrArg (fun l => l[(e.length - n) / 2 + t]?) hpal
        rw [List.getElem?_reverse (by omega), List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega)] at this
        have h := Option.some.inj this
        rw [← h]; congr 1; omega
      have hqfac : IsFactor x ((e.drop ((e.length - n) / 2)).take n) :=
        isFactor_of_infix ⟨e.take ((e.length - n) / 2), e.drop ((e.length - n) / 2 + n),
          by simp [List.drop_drop, List.take_append_drop]⟩ hsp.1
      have hqns : (e.drop ((e.length - n) / 2)).take n ∉ specSet x n :=
        hsp.2.2.2.2 ((e.length - n) / 2) (by omega) (by omega)
      exact ⟨⟨hqlen, hqfac, hqpal⟩, hqns⟩
    · intro e1 h1 e2 h2 heq
      simp only [palSP_ev, palSP, Finset.mem_filter, mem_simplePaths_iff x hUR hAp] at h1 h2
      have hqlen : ((e1.drop ((e1.length - n) / 2)).take n).length = n := by simp; have := h1.1.1.2.1; omega
      have hq_ns : (e1.drop ((e1.length - n) / 2)).take n ∉ specSet x n :=
        h1.1.1.2.2.2.2 ((e1.length - n) / 2) (by have := h1.1.1.2.1; omega) (by have := h1.1.1.2.1; omega)
      have hext_eq : ∀ e ∈ palSP_ev, (e.drop ((e.length - n) / 2)).take n = (e1.drop ((e1.length - n) / 2)).take n →
          e = e1 := by
        intro e he hmid
        simp only [palSP_ev, palSP, Finset.mem_filter, mem_simplePaths_iff x hUR hAp] at he
        have hlen_le : ∀ a b : List (Fin 5), isSimplePath x n a → isSimplePath x n b →
            a.reverse = a → b.reverse = b → (a.length - n) % 2 = 0 → (b.length - n) % 2 = 0 →
            (a.drop ((a.length - n) / 2)).take n = (b.drop ((b.length - n) / 2)).take n →
            a = b := by
          intro a b ha hb hpa hpb hea heb hm
          obtain ⟨pa, hpa'⟩ := ha.1; obtain ⟨pb, hpb'⟩ := hb.1
          set ka := (a.length - n) / 2; set kb := (b.length - n) / 2
          have hdet : ∀ u ∈ factorSet x n, u ∉ specSet x n →
              ∀ s t : ℕ, slice x s n = u → slice x t n = u → x (s + n) = x (t + n) := by
            intro u hu hns s t hs ht
            have hpos_r := Finset.card_pos.mpr (rightExt_nonempty x ((mem_factorSet_iff x n u).mp hu).2)
            have hlt2 : (rightExt x u).card < 2 := by
              by_contra h2'; push Not at h2'
              exact hns ((mem_specSet_iff x n u).mpr ⟨((mem_factorSet_iff x n u).mp hu).1,
                ((mem_factorSet_iff x n u).mp hu).2, Or.inr h2'⟩)
            obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (show (rightExt x u).card = 1 by omega)
            have hmem : ∀ s', slice x s' n = u → x (s' + n) ∈ rightExt x u := by
              intro s' hs'
              simp only [rightExt, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨s', fun t' ht' => ?_⟩
              have hulen : u.length = n := ((mem_factorSet_iff x n u).mp hu).1
              by_cases htn : t' < n
              · rw [List.getElem_append_left (by omega)]
                have := congrArg (fun l => l[t']?) hs'
                rw [List.getElem?_eq_getElem (by simp [slice]; omega),
                  List.getElem?_eq_getElem (by omega)] at this
                simpa [slice] using Option.some.inj this
              · have hteq : t' = n := by simp [hulen] at ht'; omega
                subst hteq; rw [List.getElem_append_right (by omega)]; simp [hulen]
            have h1' := hmem s hs; rw [hc, Finset.mem_singleton] at h1'
            have h2' := hmem t ht; rw [hc, Finset.mem_singleton] at h2'
            exact h1'.trans h2'.symm
          have hright : ∀ t : ℕ, t ≤ min ka kb →
              (a.drop (ka + t)).take n = (b.drop (kb + t)).take n := by
            intro t
            induction t with
            | zero => intro _; simpa [ka, kb] using hm
            | succ t ih =>
              intro ht
              have hprev := ih (by omega)
              have hlen_u : ((a.drop (ka + t)).take n).length = n := by
                simp only [List.length_take, List.length_drop]; have := ha.2.1; omega
              have hns : (a.drop (ka + t)).take n ∉ specSet x n :=
                ha.2.2.2.2 (ka + t) (by have := ha.2.1; omega) (by have := ha.2.1; omega)
              have hu_fac : (a.drop (ka + t)).take n ∈ factorSet x n :=
                (mem_factorSet_iff x n _).mpr ⟨hlen_u, isFactor_of_infix
                  ⟨a.take (ka + t), a.drop (ka + t + n), by simp [List.drop_drop, List.take_append_drop]⟩ ha.1⟩
              have hsa : slice x (pa + (ka + t)) n = (a.drop (ka + t)).take n := by
                apply List.ext_getElem (by simp [slice, hlen_u])
                intro j h1' h2'; simp only [slice, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
                rw [Nat.add_assoc]; exact hpa' (ka + t + j) (by simp only [slice_length] at h1'; have := ha.2.1; omega)
              have hsb : slice x (pb + (kb + t)) n = (a.drop (ka + t)).take n := by
                rw [hprev]; apply List.ext_getElem (by simp [slice]; have := hb.2.1; omega)
                intro j h1' h2'; simp only [slice, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
                rw [Nat.add_assoc]; exact hpb' (kb + t + j) (by simp only [slice_length] at h1'; have := hb.2.1; omega)
              have hnext := hdet _ hu_fac hns _ _ hsa hsb
              have hla_s : ((a.drop (ka + (t + 1))).take n).length = n := by
                simp only [List.length_take, List.length_drop]; have := ha.2.1; omega
              have hlb_s : ((b.drop (kb + (t + 1))).take n).length = n := by
                simp only [List.length_take, List.length_drop]; have := hb.2.1; omega
              apply List.ext_getElem (hla_s.trans hlb_s.symm)
              intro j h1' h2'
              have hj_lt : j < n := by rw [hla_s] at h1'; exact h1'
              simp only [List.getElem_take, List.getElem_drop]
              by_cases hjn : j + 1 < n
              · have := congrArg (fun l => l[j + 1]?) hprev
                rw [List.getElem?_eq_getElem (by rw [hlen_u]; omega),
                  List.getElem?_eq_getElem (by simp only [List.length_take, List.length_drop]; have := hb.2.1; omega)] at this
                have h := Option.some.inj this
                simp only [List.getElem_take, List.getElem_drop] at h
                have hi1 : ka + (t + 1) + j = ka + t + (j + 1) := by omega
                have hi2 : kb + (t + 1) + j = kb + t + (j + 1) := by omega
                simpa only [hi1, hi2] using h
              · have hjeq : j + 1 = n := by omega
                have ha' := hpa' (ka + t + n) (by have := ha.2.1; omega)
                have hb' := hpb' (kb + t + n) (by have := hb.2.1; omega)
                have hi1 : ka + (t + 1) + j = ka + t + n := by omega
                have hi2 : kb + (t + 1) + j = kb + t + n := by omega
                rw [← Nat.add_assoc] at hnext
                rw [show pa + ka + t + n = pa + (ka + t + n) by omega,
                  show pb + (kb + t) + n = pb + (kb + t + n) by omega] at hnext
                have := ha'.symm.trans (hnext.trans hb')
                simpa only [hi1, hi2] using this
          have hkeq : ka = kb := by
            by_contra hne
            have hlt_or : ka < kb ∨ kb < ka := by omega
            rcases hlt_or with hlt | hlt
            · have hr := hright ka (by omega)
              have hsp : (a.drop (ka + ka)).take n ∈ specSet x n := by
                rw [show ka + ka = a.length - n by have := ha.2.1; omega,
                  List.take_of_length_le (by simp only [List.length_drop]; have := ha.2.1; omega)]
                exact ha.2.2.2.1
              rw [hr] at hsp
              exact hb.2.2.2.2 (kb + ka) (by have := ha.2.1; omega) (by have := ha.2.1; have := hb.2.1; omega) hsp
            · have hr := hright kb (by omega)
              have hsp : (b.drop (kb + kb)).take n ∈ specSet x n := by
                rw [show kb + kb = b.length - n by have := hb.2.1; omega,
                  List.take_of_length_le (by simp only [List.length_drop]; have := hb.2.1; omega)]
                exact hb.2.2.2.1
              rw [← hr] at hsp
              exact ha.2.2.2.2 (ka + kb) (by have := hb.2.1; omega) (by have := ha.2.1; have := hb.2.1; omega) hsp
          have hlen_ab : a.length = b.length := by have := ha.2.1; have := hb.2.1; omega
          have hka_pos : n + 2 * ka = a.length := by have := ha.2.1; omega
          have hkb_pos : n + 2 * kb = b.length := by have := hb.2.1; omega
          have hn_pos : 0 < n := by
            by_contra h0; push Not at h0
            have hn0 : n = 0 := by omega
            subst hn0
            have ha1_len : 1 + 0 < a.length := by have := ha.2.1; omega
            have hns0 := ha.2.2.2.2 1 le_rfl ha1_len
            have hs0 := ha.2.2.2.1
            simp only [Nat.sub_zero, List.drop_length, List.take_zero] at hns0 hs0
            exact hns0 hs0
          apply List.ext_getElem hlen_ab
          intro j h1' h2'
          by_cases hj : ka ≤ j
          · by_cases hjm : j - ka < ka
            · have := congrArg (fun l => l[0]?) (hright (j - ka) (by omega))
              rw [List.getElem?_eq_getElem (by simp only [List.length_take, List.length_drop]; omega),
                List.getElem?_eq_getElem (by simp only [List.length_take, List.length_drop]; omega)] at this
              have h := Option.some.inj this
              simp only [List.getElem_take, List.getElem_drop] at h
              have hia : ka + (j - ka) = j := by omega
              have hib : kb + (j - ka) = j := by omega
              simpa only [hia, hib, Nat.add_zero] using h
            · have := congrArg (fun l => l[j - (ka + ka)]?) (hright ka (by omega))
              rw [List.getElem?_eq_getElem (by simp only [List.length_take, List.length_drop]; omega),
                List.getElem?_eq_getElem (by simp only [List.length_take, List.length_drop]; omega)] at this
              have h := Option.some.inj this
              simp only [List.getElem_take, List.getElem_drop] at h
              have hia : ka + ka + (j - (ka + ka)) = j := by omega
              have hib : kb + ka + (j - (ka + ka)) = j := by omega
              simpa only [hia, hib] using h
          · have h1r := congrArg (fun l => l[j]?) hpa
            have h2r := congrArg (fun l => l[j]?) hpb
            rw [List.getElem?_reverse h1', List.getElem?_eq_getElem h1',
              List.getElem?_eq_getElem (by omega)] at h1r
            rw [List.getElem?_reverse h2', List.getElem?_eq_getElem h2',
              List.getElem?_eq_getElem (by omega)] at h2r
            rw [← Option.some.inj h1r, ← Option.some.inj h2r]
            set j' := a.length - 1 - j
            have hja : ka ≤ j' := by omega
            have hidx : b.length - 1 - j = j' := by omega
            by_cases hjm : j' - ka < ka
            · have := congrArg (fun l => l[0]?) (hright (j' - ka) (by omega))
              rw [List.getElem?_eq_getElem (by simp only [List.length_take, List.length_drop]; omega),
                List.getElem?_eq_getElem (by simp only [List.length_take, List.length_drop]; omega)] at this
              have h := Option.some.inj this
              simp only [List.getElem_take, List.getElem_drop] at h
              have hia : ka + (j' - ka) = j' := by omega
              have hib : kb + (j' - ka) = j' := by omega
              simpa only [hia, hib, hidx, Nat.add_zero] using h
            · have := congrArg (fun l => l[j' - (ka + ka)]?) (hright ka (by omega))
              rw [List.getElem?_eq_getElem (by simp only [List.length_take, List.length_drop]; omega),
                List.getElem?_eq_getElem (by simp only [List.length_take, List.length_drop]; omega)] at this
              have h := Option.some.inj this
              simp only [List.getElem_take, List.getElem_drop] at h
              have hia : ka + ka + (j' - (ka + ka)) = j' := by omega
              have hib : kb + ka + (j' - (ka + ka)) = j' := by omega
              simpa only [hia, hib, hidx] using h
        exact hlen_le e e1 he.1.1 h1.1.1 he.1.2 h1.1.2 he.2 h1.2 hmid
      have he1_m : e1 ∈ palSP_ev := by simp only [palSP_ev, palSP, Finset.mem_filter, mem_simplePaths_iff x hUR hAp]; exact h1
      have he2_m : e2 ∈ palSP_ev := by simp only [palSP_ev, palSP, Finset.mem_filter, mem_simplePaths_iff x hUR hAp]; exact h2
      exact (hext_eq e2 he2_m heq.symm).trans (hext_eq e1 he1_m rfl).symm |>.symm
    · intro q hq
      simp only [Finset.mem_filter, mem_palSet_iff] at hq
      obtain ⟨e, he, hpar, hmid⟩ := hcenter_ext q hq.1.2.1 hq.1.2.2 (Or.inl hq.1.1) (fun _ => hq.2)
      refine ⟨e, ?_, by simpa [hq.1.1] using hmid⟩
      simp only [palSP_ev, Finset.mem_filter]
      refine ⟨he, by
        have hsp := (mem_simplePaths_iff x hUR hAp n e).mp (Finset.mem_filter.mp he).1
        have := hsp.2.1; omega⟩
  have hbij_od : palSP_od.card = (palSet x (n + 1)).card := by
    apply Finset.card_bij (fun e _ => (e.drop ((e.length - (n + 1)) / 2)).take (n + 1))
    · intro e he
      simp only [palSP_od, palSP, Finset.mem_filter, mem_simplePaths_iff x hUR hAp, mem_palSet_iff] at he ⊢
      obtain ⟨⟨hsp, hpal⟩, hod⟩ := he
      have hlen : e.length ≥ n + 1 := hsp.2.1
      have hqlen : ((e.drop ((e.length - (n + 1)) / 2)).take (n + 1)).length = n + 1 := by simp; omega
      have hqpal : ((e.drop ((e.length - (n + 1)) / 2)).take (n + 1)).reverse =
          (e.drop ((e.length - (n + 1)) / 2)).take (n + 1) := by
        apply List.ext_getElem (by simp [hqlen])
        intro t h1 h2; simp only [List.getElem_reverse, hqlen, List.getElem_take, List.getElem_drop]
        have := congrArg (fun l => l[(e.length - (n + 1)) / 2 + t]?) hpal
        rw [List.getElem?_reverse (by omega), List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega)] at this
        have h := Option.some.inj this
        rw [← h]; congr 1; omega
      have hqfac : IsFactor x ((e.drop ((e.length - (n + 1)) / 2)).take (n + 1)) :=
        isFactor_of_infix ⟨e.take ((e.length - (n + 1)) / 2), e.drop ((e.length - (n + 1)) / 2 + (n + 1)),
          by simp [List.drop_drop, List.take_append_drop]⟩ hsp.1
      exact ⟨hqlen, hqfac, hqpal⟩
    · intro e1 h1 e2 h2 heq
      simp only [palSP_od, palSP, Finset.mem_filter, mem_simplePaths_iff x hUR hAp] at h1 h2
      obtain ⟨pa, hpa'⟩ := h1.1.1.1; obtain ⟨pb, hpb'⟩ := h2.1.1.1
      set ka := (e1.length - (n + 1)) / 2; set kb := (e2.length - (n + 1)) / 2
      have hdet : ∀ u ∈ factorSet x n, u ∉ specSet x n →
          ∀ s t : ℕ, slice x s n = u → slice x t n = u → x (s + n) = x (t + n) := by
        intro u hu hns s t hs ht
        have hpos_r := Finset.card_pos.mpr (rightExt_nonempty x ((mem_factorSet_iff x n u).mp hu).2)
        have hlt2 : (rightExt x u).card < 2 := by
          by_contra h2'; push Not at h2'
          exact hns ((mem_specSet_iff x n u).mpr ⟨((mem_factorSet_iff x n u).mp hu).1,
            ((mem_factorSet_iff x n u).mp hu).2, Or.inr h2'⟩)
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (show (rightExt x u).card = 1 by omega)
        have hmem : ∀ s', slice x s' n = u → x (s' + n) ∈ rightExt x u := by
          intro s' hs'
          simp only [rightExt, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨s', fun t' ht' => ?_⟩
          have hulen : u.length = n := ((mem_factorSet_iff x n u).mp hu).1
          by_cases htn : t' < n
          · rw [List.getElem_append_left (by omega)]
            have := congrArg (fun l => l[t']?) hs'
            rw [List.getElem?_eq_getElem (by simp [slice]; omega),
              List.getElem?_eq_getElem (by omega)] at this
            simpa [slice] using Option.some.inj this
          · have hteq : t' = n := by simp [hulen] at ht'; omega
            subst hteq; rw [List.getElem_append_right (by omega)]; simp [hulen]
        have h1' := hmem s hs; rw [hc, Finset.mem_singleton] at h1'
        have h2' := hmem t ht; rw [hc, Finset.mem_singleton] at h2'
        exact h1'.trans h2'.symm
      have hright : ∀ t : ℕ, t ≤ min ka kb →
          (e1.drop (ka + 1 + t)).take n = (e2.drop (kb + 1 + t)).take n := by
        intro t
        induction t with
        | zero =>
          intro _
          apply List.ext_getElem (by simp; have := h1.1.1.2.1; have := h2.1.1.2.1; omega)
          intro j h1' h2'; simp only [List.getElem_take, List.getElem_drop]
          have h1_ge : n + 1 ≤ e1.length := h1.1.1.2.1
          have h2_ge : n + 1 ≤ e2.length := h2.1.1.2.1
          have hj_lt : j < n := by simp only [List.length_take, List.length_drop] at h1'; omega
          have := congrArg (fun l => l[1 + j]?) heq
          rw [List.getElem?_eq_getElem (by simp only [List.length_take, List.length_drop]; omega),
            List.getElem?_eq_getElem (by simp only [List.length_take, List.length_drop]; omega)] at this
          have h := Option.some.inj this
          simp only [List.getElem_take, List.getElem_drop] at h
          simpa [Nat.add_assoc] using h
        | succ t ih =>
          intro ht
          have hprev := ih (by omega)
          have hlen_u : ((e1.drop (ka + 1 + t)).take n).length = n := by
            simp only [List.length_take, List.length_drop]; have := h1.1.1.2.1; omega
          have hns : (e1.drop (ka + 1 + t)).take n ∉ specSet x n :=
            h1.1.1.2.2.2.2 (ka + 1 + t) (by omega) (by have := h1.1.1.2.1; omega)
          have hu_fac : (e1.drop (ka + 1 + t)).take n ∈ factorSet x n :=
            (mem_factorSet_iff x n _).mpr ⟨hlen_u, isFactor_of_infix
              ⟨e1.take (ka + 1 + t), e1.drop (ka + 1 + t + n), by simp [List.drop_drop, List.take_append_drop]⟩ h1.1.1.1⟩
          have hsa : slice x (pa + (ka + 1 + t)) n = (e1.drop (ka + 1 + t)).take n := by
            apply List.ext_getElem (by simp [slice, hlen_u])
            intro j h1' h2'; simp only [slice, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
            rw [Nat.add_assoc]; exact hpa' (ka + 1 + t + j) (by simp only [slice_length] at h1'; have := h1.1.1.2.1; omega)
          have hsb : slice x (pb + (kb + 1 + t)) n = (e1.drop (ka + 1 + t)).take n := by
            rw [hprev]; apply List.ext_getElem (by simp [slice]; have := h2.1.1.2.1; omega)
            intro j h1' h2'; simp only [slice, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
            rw [Nat.add_assoc]; exact hpb' (kb + 1 + t + j) (by simp only [slice_length] at h1'; have := h2.1.1.2.1; omega)
          have hnext := hdet _ hu_fac hns _ _ hsa hsb
          have hl1_s : ((e1.drop (ka + 1 + (t + 1))).take n).length = n := by
            simp only [List.length_take, List.length_drop]; have := h1.1.1.2.1; omega
          have hl2_s : ((e2.drop (kb + 1 + (t + 1))).take n).length = n := by
            simp only [List.length_take, List.length_drop]; have := h2.1.1.2.1; omega
          apply List.ext_getElem (hl1_s.trans hl2_s.symm)
          intro j h1' h2'
          have hj_lt : j < n := by rw [hl1_s] at h1'; exact h1'
          simp only [List.getElem_take, List.getElem_drop]
          by_cases hjn : j + 1 < n
          · have := congrArg (fun l => l[j + 1]?) hprev
            rw [List.getElem?_eq_getElem (by rw [hlen_u]; omega),
              List.getElem?_eq_getElem (by simp only [List.length_take, List.length_drop]; have := h2.1.1.2.1; omega)] at this
            have h := Option.some.inj this
            simp only [List.getElem_take, List.getElem_drop] at h
            have hi1 : ka + 1 + (t + 1) + j = ka + 1 + t + (j + 1) := by omega
            have hi2 : kb + 1 + (t + 1) + j = kb + 1 + t + (j + 1) := by omega
            simpa only [hi1, hi2] using h
          · have hjeq : j + 1 = n := by omega
            have ha' := hpa' (ka + 1 + t + n) (by have := h1.1.1.2.1; omega)
            have hb' := hpb' (kb + 1 + t + n) (by have := h2.1.1.2.1; omega)
            have hi1 : ka + 1 + (t + 1) + j = ka + 1 + t + n := by omega
            have hi2 : kb + 1 + (t + 1) + j = kb + 1 + t + n := by omega
            rw [show pa + (ka + 1 + t) + n = pa + (ka + 1 + t + n) by omega,
              show pb + (kb + 1 + t) + n = pb + (kb + 1 + t + n) by omega] at hnext
            have := ha'.symm.trans (hnext.trans hb')
            simpa only [hi1, hi2] using this
      have hkeq : ka = kb := by
        by_contra hne
        have hlt_or : ka < kb ∨ kb < ka := by omega
        rcases hlt_or with hlt | hlt
        · have hr := hright ka (by omega)
          have hsp : (e1.drop (ka + 1 + ka)).take n ∈ specSet x n := by
            rw [show ka + 1 + ka = e1.length - n by have := h1.1.1.2.1; omega,
              List.take_of_length_le (by simp only [List.length_drop]; have := h1.1.1.2.1; omega)]
            exact h1.1.1.2.2.2.1
          rw [hr] at hsp
          exact h2.1.1.2.2.2.2 (kb + 1 + ka) (by omega) (by have := h2.1.1.2.1; omega) hsp
        · have hr := hright kb (by omega)
          have hsp : (e2.drop (kb + 1 + kb)).take n ∈ specSet x n := by
            rw [show kb + 1 + kb = e2.length - n by have := h2.1.1.2.1; omega,
              List.take_of_length_le (by simp only [List.length_drop]; have := h2.1.1.2.1; omega)]
            exact h2.1.1.2.2.2.1
          rw [← hr] at hsp
          exact h1.1.1.2.2.2.2 (ka + 1 + kb) (by omega) (by have := h1.1.1.2.1; omega) hsp
      have hlen_ab : e1.length = e2.length := by have := h1.1.1.2.1; have := h2.1.1.2.1; omega
      have hka_pos : n + 1 + 2 * ka = e1.length := by have := h1.1.1.2.1; omega
      have hkb_pos : n + 1 + 2 * kb = e2.length := by have := h2.1.1.2.1; omega
      have hget_ge : ∀ j, ka ≤ j → (hj1 : j < e1.length) → e1[j]'hj1 = e2[j]'(by omega) := by
        intro j hj hj1
        by_cases hj0 : j = ka
        · subst hj0
          have := congrArg (fun l => l[0]?) heq
          rw [List.getElem?_eq_getElem (by simp only [List.length_take, List.length_drop]; omega),
            List.getElem?_eq_getElem (by simp only [List.length_take, List.length_drop]; omega)] at this
          have h := Option.some.inj this
          simp only [List.getElem_take, List.getElem_drop] at h
          simpa [hkeq] using h
        · by_cases hjm : j - (ka + 1) < ka
          · have hn_pos : 0 < n := by
              by_contra h0; push Not at h0
              have hn0 : n = 0 := by omega
              subst hn0
              have hns := h1.1.1.2.2.2.2 1 le_rfl (by omega)
              have hs := h1.1.1.2.2.2.1
              simp only [Nat.sub_zero, List.drop_length, List.take_zero] at hns hs
              exact hns hs
            have := congrArg (fun l => l[0]?) (hright (j - (ka + 1)) (by omega))
            rw [List.getElem?_eq_getElem (by simp only [List.length_take, List.length_drop]; omega),
              List.getElem?_eq_getElem (by simp only [List.length_take, List.length_drop]; omega)] at this
            have h := Option.some.inj this
            simp only [List.getElem_take, List.getElem_drop] at h
            simpa [show ka + 1 + (j - (ka + 1)) = j by omega,
              show kb + 1 + (j - (ka + 1)) = j by omega] using h
          · have := congrArg (fun l => l[j - (ka + 1 + ka)]?) (hright ka (by omega))
            rw [List.getElem?_eq_getElem (by simp only [List.length_take, List.length_drop]; omega),
              List.getElem?_eq_getElem (by simp only [List.length_take, List.length_drop]; omega)] at this
            have h := Option.some.inj this
            simp only [List.getElem_take, List.getElem_drop] at h
            simpa [show ka + 1 + ka + (j - (ka + 1 + ka)) = j by omega,
              show kb + 1 + ka + (j - (ka + 1 + ka)) = j by omega] using h
      apply List.ext_getElem hlen_ab
      intro j hj1 hj2
      by_cases hj : ka ≤ j
      · exact hget_ge j hj hj1
      · have h1r := congrArg (fun l => l[j]?) h1.1.2
        have h2r := congrArg (fun l => l[j]?) h2.1.2
        rw [List.getElem?_reverse hj1, List.getElem?_eq_getElem hj1,
          List.getElem?_eq_getElem (by omega)] at h1r
        rw [List.getElem?_reverse hj2, List.getElem?_eq_getElem hj2,
          List.getElem?_eq_getElem (by omega)] at h2r
        rw [← Option.some.inj h1r, ← Option.some.inj h2r]
        have := hget_ge (e1.length - 1 - j) (by have := h1.1.1.2.1; omega) (by omega)
        simpa [hlen_ab] using this
    · intro q hq
      simp only [mem_palSet_iff] at hq
      obtain ⟨e, he, hpar, hmid⟩ := hcenter_ext q hq.2.1 hq.2.2 (Or.inr hq.1) (fun h => by omega)
      refine ⟨e, ?_, by simpa [hq.1] using hmid⟩
      simp only [palSP_od, Finset.mem_filter]
      refine ⟨he, by
        have hsp := (mem_simplePaths_iff x hUR hAp n e).mp (Finset.mem_filter.mp he).1
        have := hsp.2.1; omega⟩
  rw [hsplit_sp, hbij_ev, hbij_od]
  have hsub_pal : ((palSet x n).filter fun q => q ∉ specSet x n).card +
      ((specSet x n).filter fun u => u.reverse = u).card = (palSet x n).card := by
    have h1 : (palSet x n).filter (fun q => q ∈ specSet x n) =
        (specSet x n).filter (fun u => u.reverse = u) := by
      ext w; simp only [Finset.mem_filter, mem_palSet_iff, mem_specSet_iff]; tauto
    have := Finset.card_filter_add_card_filter_not (s := palSet x n) (p := fun q => q ∈ specSet x n)
    rw [h1] at this; omega
  omega

/-- **BDLGZ (2009) Theorem 1.1 `(II) ⇒ (I)`**:
    An aperiodic, uniformly recurrent, reversal-closed infinite word satisfying
    `P(n) + P(n+1) = C(n+1) - C(n) + 2` for all `n` is palindrome-rich. -/
theorem isRich_of_complexity_eq (x : ℕ → Fin 5)
    (hRev : ∀ w, IsFactor x w → IsFactor x w.reverse)
    (hUR : UniformlyRecurrent' x)
    (hAp : ∀ p : ℕ, 1 ≤ p → ∃ i : ℕ, x (i + p) ≠ x i)
    (hComp : ∀ n : ℕ, ((palSet x n).card : ℤ) + (palSet x (n + 1)).card =
      ((factorSet x (n + 1)).card : ℤ) - (factorSet x n).card + 2) :
    ∀ i m, palCount' (slice x i m) = m := by
  classical
  apply isRich_of_complete_return_pal x
  intro p u hp_ne hp_pal hu_fac hpre hsuf hlen_gt hno_int
  by_contra hnp
  have hex_mm : ∃ d : ℕ, d < u.length ∧ u[d]? ≠ u[u.length - 1 - d]? := by
    by_contra hall; push Not at hall
    apply hnp
    apply List.ext_getElem (by simp)
    intro t h1 h2; simp only [List.getElem_reverse]
    have := hall t (by simp at h1; omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    exact (Option.some.inj this).symm
  let d := Nat.find hex_mm
  have hd_spec := Nat.find_spec hex_mm
  have hd_min : ∀ t < d, u[t]? = u[u.length - 1 - t]? := fun t ht => by
    by_contra hne; exact Nat.find_min hex_mm ht ⟨by omega, hne⟩
  have hpd : p.length ≤ d := by
    by_contra hlt; push Not at hlt
    apply hd_spec.2
    have h1 : u[d]? = p[d]? := by
      rcases hpre with ⟨s, hs⟩; rw [← hs, List.getElem?_append_left hlt]
    have h2 : u[u.length - 1 - d]? = p[p.length - 1 - d]? := by
      rcases hsuf with ⟨s, hs⟩
      have hsl := congrArg List.length hs; simp only [List.length_append] at hsl
      have hs_len : s.length ≤ u.length - 1 - d := by omega
      have hsub : u[u.length - 1 - d]? = (s ++ p)[u.length - 1 - d]? := by rw [hs]
      rw [hsub, List.getElem?_append_right hs_len]
      have hidx : u.length - 1 - d - s.length = p.length - 1 - d := by omega
      rw [hidx]
    have h3 := congrArg (fun l => l[d]?) hp_pal
    rw [List.getElem?_reverse hlt] at h3
    rw [h1, h2, h3]
  have hd_half : 2 * d + 1 < u.length := by
    by_contra hge; push Not at hge
    by_cases heq : d = u.length - 1 - d
    · apply hd_spec.2; change u[d]? = u[u.length - 1 - d]?
      exact congrArg (fun k => u[k]?) heq
    · have := hd_min (u.length - 1 - d) (by omega)
      rw [show u.length - 1 - (u.length - 1 - d) = d by omega] at this
      exact hd_spec.2 this.symm
  let n := d
  let pq := u.take n
  let a := u[n]'(by omega)
  let b := u[u.length - 1 - n]'(by omega)
  have hab : a ≠ b := by
    intro heq; apply hd_spec.2
    change u[d]? = u[u.length - 1 - d]?
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    exact congrArg some heq
  have hpq_len : pq.length = n := by simp [pq]; omega
  have hp_pre_pq : p <+: pq := by
    rcases hpre with ⟨s, hs⟩
    refine ⟨s.take (n - p.length), ?_⟩
    have h1 := congrArg (List.take n) hs
    rw [List.take_append, List.take_of_length_le hpd] at h1
    exact h1
  have hrev_pq : pq.reverse = u.drop (u.length - n) := by
    apply List.ext_getElem (by simp only [pq, List.length_reverse, List.length_take, List.length_drop]; omega)
    intro t h1 h2
    have ht_lt : t < n := by simp only [pq, List.length_reverse, List.length_take] at h1; omega
    simp only [pq, List.getElem_reverse, List.length_take, List.getElem_take, List.getElem_drop]
    have := hd_min (n - 1 - t) (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    have h := Option.some.inj this
    have hmin : min n u.length = n := Nat.min_eq_left (by omega)
    have hidx : u.length - 1 - (n - 1 - t) = u.length - n + t := by omega
    convert h using 2 <;> omega
  have hpqa : IsFactor x (pq ++ [a]) := by
    refine isFactor_of_infix ⟨[], u.drop (n + 1), ?_⟩ hu_fac
    rw [List.nil_append, show pq ++ [a] = u.take (n + 1) by
      apply List.ext_getElem (by simp only [pq, List.length_append, List.length_take, List.length_singleton]; omega)
      intro t h1 h2
      by_cases htn : t < n
      · rw [List.getElem_append_left (by simp only [pq, List.length_take]; omega)]; simp [pq]
      · have hteq : t = n := by simp only [pq, List.length_append, List.length_take, List.length_singleton] at h1; omega
        subst hteq; rw [List.getElem_append_right (by simp only [pq, List.length_take]; omega)]
        simp [pq, a]]
    exact List.take_append_drop (n + 1) u
  have hbqp : IsFactor x (b :: pq.reverse) := by
    refine isFactor_of_infix ⟨u.take (u.length - n - 1), [], ?_⟩ hu_fac
    rw [List.append_nil, hrev_pq]
    have hdrop_eq : b :: u.drop (u.length - n) = u.drop (u.length - n - 1) := by
      have hidx : u.length - n - 1 < u.length := by omega
      rw [List.drop_eq_getElem_cons hidx]
      have h1 : u.length - n - 1 + 1 = u.length - n := by omega
      have h2 : u[u.length - n - 1]'hidx = b := by
        dsimp only [b]; congr 1; omega
      rw [h1, h2]
    rw [hdrop_eq]; exact List.take_append_drop (u.length - n - 1) u
  have hpqb : IsFactor x (pq ++ [b]) := by
    have := hRev (b :: pq.reverse) hbqp
    simpa [List.reverse_cons, List.reverse_reverse] using this
  have hpq_spec : pq ∈ specSet x n := by
    rw [mem_specSet_iff]
    refine ⟨hpq_len, isFactor_of_infix ⟨[], [a], by simp⟩ hpqa, Or.inr ?_⟩
    have ha_m : a ∈ rightExt x pq := by simpa [rightExt] using hpqa
    have hb_m : b ∈ rightExt x pq := by simpa [rightExt] using hpqb
    exact Finset.one_lt_card.mpr ⟨a, ha_m, b, hb_m, hab⟩
  have hno_int_pq : ∀ k : ℕ, 1 ≤ k → k + n < u.length →
      (u.drop k).take n ≠ pq ∧ (u.drop k).take n ≠ pq.reverse := by
    intro k hk1 hk2
    constructor
    · intro heq
      rcases hp_pre_pq with ⟨r, hr⟩
      have hspl : u = u.take k ++ p ++ (r ++ u.drop (k + n)) := by
        have h1 : (u.drop k).take n = p ++ r := by rw [heq, ← hr]
        have h2 : (u.drop k).take n ++ (u.drop k).drop n = u.drop k := List.take_append_drop n (u.drop k)
        rw [h1, List.drop_drop] at h2
        calc u = u.take k ++ u.drop k := (List.take_append_drop k u).symm
          _ = u.take k ++ ((p ++ r) ++ u.drop (k + n)) := by rw [← h2]
          _ = u.take k ++ p ++ (r ++ u.drop (k + n)) := by simp only [List.append_assoc]
      rcases hno_int _ _ hspl with ha0 | hb0
      · have := congrArg List.length ha0; simp only [List.length_take, List.length_nil] at this; omega
      · have := congrArg List.length hb0; simp only [List.length_append, List.length_drop, List.length_nil] at this
        have hrl : r.length = n - p.length := by have := congrArg List.length hr; simp only [List.length_append, hpq_len] at this; omega
        omega
    · intro heq
      have hp_suf_pq : p <:+ pq.reverse := by
        have := hp_pre_pq.reverse; rwa [hp_pal] at this
      rcases hp_suf_pq with ⟨r, hr⟩
      have hspl : u = (u.take k ++ r) ++ p ++ u.drop (k + n) := by
        have h1 : (u.drop k).take n = r ++ p := by rw [heq, ← hr]
        have h2 : (u.drop k).take n ++ (u.drop k).drop n = u.drop k := List.take_append_drop n (u.drop k)
        rw [h1, List.drop_drop] at h2
        calc u = u.take k ++ u.drop k := (List.take_append_drop k u).symm
          _ = u.take k ++ ((r ++ p) ++ u.drop (k + n)) := by rw [← h2]
          _ = (u.take k ++ r) ++ p ++ u.drop (k + n) := by simp only [List.append_assoc]
      rcases hno_int _ _ hspl with ha0 | hb0
      · have := congrArg List.length ha0; simp only [List.length_append, List.length_take, List.length_nil] at this; omega
      · have := congrArg List.length hb0; simp only [List.length_drop, List.length_nil] at this; omega
  set Vs := (specSet x n).image revOrbit
  set npSP := (simplePaths x n).filter fun e => e.reverse ≠ e
  set Es := npSP.image revOrbit
  let rep : Finset (List (Fin 5)) → List (Fin 5) := fun o =>
    if h : o.Nonempty then h.choose else []
  let ends : Finset (List (Fin 5)) → Finset (List (Fin 5)) × Finset (List (Fin 5)) := fun o =>
    let w := rep o
    (revOrbit (w.take n), revOrbit (w.drop (w.length - n)))
  have hends_of_ge : ∀ w : List (Fin 5), n ≤ w.length →
      ends (revOrbit w) = (revOrbit (w.take n), revOrbit (w.drop (w.length - n))) ∨
      ends (revOrbit w) = (revOrbit (w.drop (w.length - n)), revOrbit (w.take n)) := by
    intro w hge
    have hne : (revOrbit w).Nonempty := ⟨w, by simp [revOrbit]⟩
    have hmem : rep (revOrbit w) ∈ revOrbit w := by
      simp only [rep, dif_pos hne]; exact hne.choose_spec
    simp only [revOrbit, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · left; change (revOrbit ((rep (revOrbit w)).take n),
        revOrbit ((rep (revOrbit w)).drop ((rep (revOrbit w)).length - n))) = _
      rw [show rep (revOrbit w) = w from h]
    · right
      change (revOrbit ((rep (revOrbit w)).take n),
        revOrbit ((rep (revOrbit w)).drop ((rep (revOrbit w)).length - n))) = _
      rw [show rep (revOrbit w) = w.reverse from h, List.length_reverse]
      rw [show w.reverse.take n = (w.drop (w.length - n)).reverse from List.take_reverse,
        show w.reverse.drop (w.length - n) = (w.take n).reverse by
          rw [List.drop_reverse]; simp [Nat.sub_sub_self hge],
        revOrbit_reverse, revOrbit_reverse]
  have hEnds_mem : ∀ e ∈ Es, (ends e).1 ∈ Vs ∧ (ends e).2 ∈ Vs := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
    have hsp := (mem_simplePaths_iff x hUR hAp n w).mp (Finset.mem_filter.mp hw).1
    have hp1 : revOrbit (w.take n) ∈ Vs := Finset.mem_image_of_mem _ hsp.2.2.1
    have hp2 : revOrbit (w.drop (w.length - n)) ∈ Vs := Finset.mem_image_of_mem _ hsp.2.2.2.1
    rcases hends_of_ge w (by have := hsp.2.1; omega) with h | h
    · rw [h]; exact ⟨hp1, hp2⟩
    · rw [h]; exact ⟨hp2, hp1⟩
  have htree : Es.card + 1 = Vs.card := by
    set Vpal := (specSet x n).filter fun w => w.reverse = w
    set Vnp := (specSet x n).filter fun w => w.reverse ≠ w
    have hVsplit : Vs = Vpal.image revOrbit ∪ Vnp.image revOrbit := by
      ext o; simp only [Vs, Vpal, Vnp, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨w, hw, rfl⟩; by_cases hp : w.reverse = w
        · exact Or.inl ⟨w, ⟨hw, hp⟩, rfl⟩
        · exact Or.inr ⟨w, ⟨hw, hp⟩, rfl⟩
      · rintro (⟨w, ⟨hw, _⟩, rfl⟩ | ⟨w, ⟨hw, _⟩, rfl⟩) <;> exact ⟨w, hw, rfl⟩
    have hVdisj : Disjoint (Vpal.image revOrbit) (Vnp.image revOrbit) := by
      rw [Finset.disjoint_left]; intro o h1 h2
      obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨w2, hw2, heq⟩ := Finset.mem_image.mp h2
      rw [revOrbit_eq_iff] at heq
      have hp1 := (Finset.mem_filter.mp hw1).2
      have hnp2 := (Finset.mem_filter.mp hw2).2
      rcases heq with rfl | rfl
      · exact hnp2 hp1
      · apply hnp2; rw [List.reverse_reverse]; exact hp1.symm
    have hVcard : 2 * Vs.card = (specSet x n).card + Vpal.card := by
      rw [hVsplit, Finset.card_union_of_disjoint hVdisj]
      have h1 : (Vpal.image revOrbit).card = Vpal.card :=
        card_orbits_pal (fun w hw => (Finset.mem_filter.mp hw).2)
      have h2 : 2 * (Vnp.image revOrbit).card = Vnp.card :=
        card_orbits_np (fun w hw => by
          simp only [Vnp, Finset.mem_filter] at hw ⊢
          exact ⟨specSet_rev_closed x hRev n hw.1, fun he => hw.2 (by simpa [List.reverse_reverse] using congrArg List.reverse he)⟩)
          (fun w hw => (Finset.mem_filter.mp hw).2)
      have h3 : Vpal.card + Vnp.card = (specSet x n).card :=
        Finset.card_filter_add_card_filter_not (s := specSet x n) (p := fun w => w.reverse = w)
      have h4 : (Vpal.image revOrbit ∪ Vnp.image revOrbit).card = (Vpal.image revOrbit).card + (Vnp.image revOrbit).card :=
        Finset.card_union_of_disjoint hVdisj
      omega
    have hEcard : 2 * Es.card = npSP.card :=
      card_orbits_np (fun w hw => by
        simp only [npSP, Finset.mem_filter, mem_simplePaths_iff x hUR hAp] at hw ⊢
        exact ⟨isSimplePath_reverse x hRev hw.1, fun he => hw.2 (by simpa [List.reverse_reverse] using congrArg List.reverse he)⟩)
        (fun w hw => (Finset.mem_filter.mp hw).2)
    have hSsplit : ((simplePaths x n).filter fun w => w.reverse = w).card + npSP.card =
        (simplePaths x n).card :=
      Finset.card_filter_add_card_filter_not (s := simplePaths x n) (p := fun w => w.reverse = w)
    have hEuler := card_simplePaths_sub_specSet x hUR hAp n
    have hPal := card_pal_simplePaths_add_spec x hRev hUR hAp n
    have hC := hComp n
    have hPal_int : (((simplePaths x n).filter fun w => w.reverse = w).card : ℤ) + Vpal.card =
        (palSet x n).card + (palSet x (n + 1)).card := by exact_mod_cast hPal
    have hSsplit_int : (((simplePaths x n).filter fun w => w.reverse = w).card : ℤ) + npSP.card =
        (simplePaths x n).card := by exact_mod_cast hSsplit
    have hEcard_int : (2 : ℤ) * Es.card = npSP.card := by exact_mod_cast hEcard
    have hVcard_int : (2 : ℤ) * Vs.card = (specSet x n).card + Vpal.card := by exact_mod_cast hVcard
    have htree_int : (Es.card : ℤ) + 1 = Vs.card := by linarith
    exact_mod_cast htree_int
  have hwalk_of_factor : ∀ (f : Finset (Finset (List (Fin 5)))) (v : List (Fin 5)),
      IsFactor x v → n ≤ v.length →
      v.take n ∈ specSet x n → v.drop (v.length - n) ∈ specSet x n →
      (∀ w, isSimplePath x n w → w <:+: v → w.reverse ≠ w → revOrbit w ∉ f) →
      Relation.ReflTransGen
        (fun x1 x2 => ∃ e ∈ Es \ f, ends e = (x1, x2) ∨ ends e = (x2, x1))
        (revOrbit (v.take n)) (revOrbit (v.drop (v.length - n))) := by
    intro f v
    have haux : ∀ (m : ℕ) (v : List (Fin 5)), v.length = m →
        IsFactor x v → n ≤ v.length →
        v.take n ∈ specSet x n → v.drop (v.length - n) ∈ specSet x n →
        (∀ w, isSimplePath x n w → w <:+: v → w.reverse ≠ w → revOrbit w ∉ f) →
        Relation.ReflTransGen
          (fun x1 x2 => ∃ e ∈ Es \ f, ends e = (x1, x2) ∨ ends e = (x2, x1))
          (revOrbit (v.take n)) (revOrbit (v.drop (v.length - n))) := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro v hm hvf hvn hpre hsuf havoid
        by_cases hlen : v.length = n
        · have h1 : v.take n = v := List.take_of_length_le (by omega)
          have h2 : v.drop (v.length - n) = v := by simp [hlen]
          rw [h1, h2]
        · have hex_k : ∃ k : ℕ, 1 ≤ k ∧ k + n ≤ v.length ∧ (v.drop k).take n ∈ specSet x n := by
            refine ⟨v.length - n, by omega, by omega, ?_⟩
            rw [List.take_of_length_le (by simp only [List.length_drop]; omega)]; exact hsuf
          let k0 := Nat.find hex_k
          have hk0 := Nat.find_spec hex_k
          have hmin : ∀ k, 1 ≤ k → k < k0 → (v.drop k).take n ∉ specSet x n := by
            intro k hk1 hk2 hm'; exact Nat.find_min hex_k hk2 ⟨hk1, by omega, hm'⟩
          set w := v.take (k0 + n)
          have hw_len : w.length = k0 + n := by simp only [w, List.length_take]; omega
          have hw_sp : isSimplePath x n w := by
            refine ⟨isFactor_of_infix ⟨[], v.drop (k0 + n), by simp [w, List.take_append_drop]⟩ hvf,
              by rw [hw_len]; omega,
              by rwa [show w.take n = v.take n by simp [w, List.take_take]],
              ?_, ?_⟩
            · have heq : w.drop (w.length - n) = (v.drop k0).take n := by
                apply List.ext_getElem (by simp only [w, List.length_drop, List.length_take]; omega)
                intro t h1 h2; simp only [w, List.getElem_drop, List.getElem_take, List.length_take]
                congr 1; omega
              rw [heq]; exact hk0.2.2
            · intro k hk1 hk2
              have heq : (w.drop k).take n = (v.drop k).take n := by
                apply List.ext_getElem (by simp only [w, List.length_take, List.length_drop]; omega)
                intro t h1 h2; simp only [w, List.getElem_take, List.getElem_drop]
              rw [heq]; exact hmin k hk1 (by rw [hw_len] at hk2; omega)
          have hstep1 : Relation.ReflTransGen
              (fun x1 x2 => ∃ e ∈ Es \ f, ends e = (x1, x2) ∨ ends e = (x2, x1))
              (revOrbit (v.take n)) (revOrbit ((v.drop k0).take n)) := by
            by_cases hwp : w.reverse = w
            · have heq : (v.drop k0).take n = (v.take n).reverse := by
                have h1 := congrArg (List.take n) hwp
                rw [List.take_reverse] at h1
                have h2 : w.drop (w.length - n) = (v.drop k0).take n := by
                  apply List.ext_getElem (by simp only [w, List.length_drop, List.length_take]; omega)
                  intro t h1' h2'; simp only [w, List.getElem_drop, List.getElem_take, List.length_take]
                  congr 1; omega
                have h3 : w.take n = v.take n := by simp [w, List.take_take]
                rw [h2, h3] at h1
                have h1' := congrArg List.reverse h1
                simpa only [List.reverse_reverse] using h1'
              rw [heq, revOrbit_reverse]
            · have hmemE : revOrbit w ∈ Es \ f := by
                rw [Finset.mem_sdiff]
                refine ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
                  ⟨(mem_simplePaths_iff x hUR hAp n w).mpr hw_sp, hwp⟩), ?_⟩
                exact havoid w hw_sp ⟨[], v.drop (k0 + n), by simp [w, List.take_append_drop]⟩ hwp
              have hends := hends_of_ge w (by rw [hw_len]; omega)
              have ht : w.take n = v.take n := by simp [w, List.take_take]
              have hd : w.drop (w.length - n) = (v.drop k0).take n := by
                apply List.ext_getElem (by simp only [w, List.length_drop, List.length_take]; omega)
                intro t h1' h2'; simp only [w, List.getElem_drop, List.getElem_take, List.length_take]
                congr 1; omega
              rw [ht, hd] at hends
              exact Relation.ReflTransGen.single ⟨revOrbit w, hmemE, hends⟩
          have htail := ih (v.drop k0).length (by simp only [List.length_drop]; omega) (v.drop k0) rfl
            (isFactor_of_infix ⟨v.take k0, [], by simp [List.take_append_drop]⟩ hvf)
            (by simp only [List.length_drop]; omega) hk0.2.2
            (by rw [List.drop_drop, List.length_drop, show k0 + (v.length - k0 - n) = v.length - n by omega]; exact hsuf)
            (fun w' hw' hinf' hnp' => havoid w' hw'
              (hinf'.trans ⟨v.take k0, [], by simp [List.take_append_drop]⟩) hnp')
          have hlast_eq : (v.drop k0).drop ((v.drop k0).length - n) = v.drop (v.length - n) := by
            rw [List.drop_drop, List.length_drop, show k0 + (v.length - k0 - n) = v.length - n by omega]
          rw [hlast_eq] at htail
          exact hstep1.trans htail
    exact haux v.length v rfl
  have hConn : ∀ o1 ∈ Vs, ∀ o2 ∈ Vs,
      Relation.ReflTransGen (fun x1 x2 => ∃ e ∈ Es, ends e = (x1, x2) ∨ ends e = (x2, x1)) o1 o2 := by
    intro o1 ho1 o2 ho2
    obtain ⟨s1, hs1, rfl⟩ := Finset.mem_image.mp ho1
    obtain ⟨s2, hs2, rfl⟩ := Finset.mem_image.mp ho2
    obtain ⟨i1, hi1⟩ := ((mem_specSet_iff x n s1).mp hs1).2.1
    obtain ⟨R2, hR2⟩ := hUR s2 ((mem_specSet_iff x n s2).mp hs2).2.1
    obtain ⟨i2, hi2, _, hbi2⟩ := hR2 (i1 + n)
    have hs1l : s1.length = n := ((mem_specSet_iff x n s1).mp hs1).1
    have hs2l : s2.length = n := ((mem_specSet_iff x n s2).mp hs2).1
    set v := slice x i1 (i2 + n - i1)
    have hv_pre : v.take n = s1 := by
      apply List.ext_getElem (by simp [v, slice, hs1l]; omega)
      intro t h1 h2; simp only [v, slice, List.getElem_take, List.getElem_ofFn]
      exact hi1 t (by omega)
    have hv_suf : v.drop (v.length - n) = s2 := by
      apply List.ext_getElem (by simp [v, slice, hs2l]; omega)
      intro t h1 h2; simp only [v, slice, List.getElem_drop, List.getElem_ofFn, List.length_ofFn]
      rw [show i1 + (i2 + n - i1 - n + t) = i2 + t by omega]; exact hbi2 t (by omega)
    have hw := hwalk_of_factor ∅ v (slice_isFactor x _ _) (by simp [v, slice]; omega)
      (by rwa [hv_pre]) (by rwa [hv_suf]) (by simp)
    rw [hv_pre, hv_suf] at hw; simpa using hw
  have hex_k1 : ∃ k : ℕ, 1 ≤ k ∧ k + n ≤ u.length ∧ (u.drop k).take n ∈ specSet x n := by
    refine ⟨u.length - n, by omega, by omega, ?_⟩
    rw [List.take_of_length_le (by simp; omega), ← hrev_pq]
    exact specSet_rev_closed x hRev n hpq_spec
  let k1 := Nat.find hex_k1
  have hk1 := Nat.find_spec hex_k1
  have hk1_min : ∀ k, 1 ≤ k → k < k1 → (u.drop k).take n ∉ specSet x n := fun k h1 h2 hm =>
    Nat.find_min hex_k1 h2 ⟨h1, by omega, hm⟩
  set P1 := u.take (k1 + n)
  have hP1_sp : isSimplePath x n P1 := by
    refine ⟨isFactor_of_infix ⟨[], u.drop (k1 + n), by simp [P1, List.take_append_drop]⟩ hu_fac,
      by simp only [P1, List.length_take]; omega,
      by rwa [show P1.take n = pq by simp only [P1, pq, List.take_take, Nat.min_eq_left (by omega : n ≤ k1 + n)]],
      ?_, ?_⟩
    · have heq : P1.drop (P1.length - n) = (u.drop k1).take n := by
        apply List.ext_getElem (by simp only [P1, List.length_drop, List.length_take]; omega)
        intro t h1 h2; simp only [P1, List.getElem_drop, List.getElem_take, List.length_take]
        have : min (k1 + n) u.length - n + t = k1 + t := by omega
        congr 1
      rw [heq]; exact hk1.2.2
    · intro k h1 h2
      have hP1l : P1.length = k1 + n := by simp only [P1, List.length_take]; have := hk1.2.1; omega
      have heq : (P1.drop k).take n = (u.drop k).take n := by
        apply List.ext_getElem (by simp only [P1, List.length_take, List.length_drop]; have := hk1.2.1; omega)
        intro t h1' h2'; simp only [P1, List.getElem_take, List.getElem_drop]
      rw [heq]; exact hk1_min k h1 (by omega)
  have hP1_np : P1.reverse ≠ P1 := by
    intro hpal
    by_cases hk1_end : k1 + n = u.length
    · apply hnp; simpa [P1, hk1_end] using hpal
    · have h1 := congrArg (List.take n) hpal
      rw [List.take_reverse] at h1
      have h2 : P1.drop (P1.length - n) = (u.drop k1).take n := by
        apply List.ext_getElem (by simp [P1]; omega)
        intro t h1' h2'; simp only [P1, List.getElem_drop, List.getElem_take, List.length_take]; congr 1; omega
      have h3 : P1.take n = pq := by simp [P1, pq, List.take_take]
      rw [h2, h3] at h1
      have := (hno_int_pq k1 hk1.1 (by omega)).2
      exact this (by rw [← h1, List.reverse_reverse])
  set e1 := revOrbit P1
  have he1_mem : e1 ∈ Es :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨(mem_simplePaths_iff x hUR hAp n P1).mpr hP1_sp, hP1_np⟩)
  have hAlt : Relation.ReflTransGen
      (fun x1 x2 => ∃ e ∈ Es.erase e1, ends e = (x1, x2) ∨ ends e = (x2, x1))
      (ends e1).1 (ends e1).2 := by
    have hP1_ends := hends_of_ge P1 (by have := hP1_sp.2.1; omega)
    have hP1_pre : P1.take n = pq := by simp [P1, pq, List.take_take]
    have hP1_suf : P1.drop (P1.length - n) = (u.drop k1).take n := by
      apply List.ext_getElem (by simp [P1]; omega)
      intro t h1' h2'; simp only [P1, List.getElem_drop, List.getElem_take, List.length_take]; congr 1; omega
    rw [hP1_pre, hP1_suf] at hP1_ends
    have hwalk_mid : Relation.ReflTransGen
        (fun x1 x2 => ∃ e ∈ Es.erase e1, ends e = (x1, x2) ∨ ends e = (x2, x1))
        (revOrbit ((u.drop k1).take n)) (revOrbit pq) := by
      have hw := hwalk_of_factor {e1} (u.drop k1)
        (isFactor_of_infix ⟨u.take k1, [], by simp [List.take_append_drop]⟩ hu_fac)
        (by simp; omega) hk1.2.2
        (by simp only [List.drop_drop, List.length_drop]
            rw [show k1 + (u.length - k1 - n) = u.length - n by omega, ← hrev_pq]
            exact specSet_rev_closed x hRev n hpq_spec)
        (by
          intro w hw_sp hinf hw_np
          intro hmem_sing
          have heq := (revOrbit_eq_iff w P1).mp (Finset.mem_singleton.mp hmem_sing)
          rcases heq with heq | heq
          · subst heq
            rcases hinf with ⟨l, r, hlr⟩
            have hidx : k1 + l.length + n < u.length ∨ k1 + l.length + n = u.length := by
              have hlen_lr := congrArg List.length hlr
              simp only [List.length_drop, List.length_append] at hlen_lr
              have := hw_sp.2.1; omega
            rcases hidx with hlt | heq_end
            · have hocc : (u.drop (k1 + l.length)).take n = pq := by
                have := congrArg (fun s => (s.drop l.length).take n) hlr
                simp only [List.drop_drop, List.append_assoc, List.drop_left] at this
                rw [← this, List.take_append_of_le_length (by have := hw_sp.2.1; omega), hP1_pre]
              exact (hno_int_pq (k1 + l.length) (by omega) hlt).1 hocc
            · have hlen_lr := congrArg List.length hlr
              simp only [List.length_drop, List.length_append] at hlen_lr
              have := hw_sp.2.1; omega
          · rcases hinf with ⟨l, r, hlr⟩
            have hw_end : w.drop (w.length - n) = pq.reverse := by
              rw [heq, List.length_reverse, List.drop_reverse,
                Nat.sub_sub_self (by have := hP1_sp.2.1; omega), hP1_pre]
            have hl_end : k1 + l.length + w.length = u.length := by
              by_contra hne
              have hlen_lr := congrArg List.length hlr
              simp only [List.length_drop, List.length_append] at hlen_lr
              have hlt : k1 + l.length + w.length < u.length := by omega
              have hocc : (u.drop (k1 + l.length + w.length - n)).take n = pq.reverse := by
                have := congrArg (fun s => (s.drop (l.length + w.length - n)).take n) hlr
                simp only [List.drop_drop] at this
                have hwl : n ≤ w.length := by have := hw_sp.2.1; omega
                have hadd : k1 + (l.length + w.length - n) = k1 + l.length + w.length - n := by omega
                have hr_eq : (l ++ w ++ r).drop (l.length + w.length - n) =
                    w.drop (w.length - n) ++ r := by
                  rw [List.append_assoc, List.drop_append,
                    List.drop_of_length_le (by omega : l.length ≤ l.length + w.length - n),
                    List.drop_append, List.nil_append,
                    show l.length + w.length - n - l.length = w.length - n by omega,
                    Nat.sub_eq_zero_of_le (Nat.sub_le w.length n), List.drop_zero]
                rw [hadd] at this
                rw [← this, hr_eq, List.take_append, hw_end]
                simp [hpq_len]
              exact (hno_int_pq (k1 + l.length + w.length - n)
                (by have := hk1.1; have := hw_sp.2.1; omega)
                (by have := hw_sp.2.1; omega)).2 hocc
            have hP1n : P1[n]'(by have := hP1_sp.2.1; omega) = a := by
              simp only [P1, List.getElem_take, a]
            have hwn : w[w.length - 1 - n]'(by have := hw_sp.2.1; omega) = a := by
              have hwl : n + 1 ≤ w.length := hw_sp.2.1
              have hP1l : n + 1 ≤ P1.length := hP1_sp.2.1
              have hw_len_eq : w.length = P1.length := by rw [heq, List.length_reverse]
              have hget := congrArg (fun s => s[w.length - 1 - n]?) heq
              rw [List.getElem?_eq_getElem (by omega), List.getElem?_reverse (by omega),
                List.getElem?_eq_getElem (by omega)] at hget
              have h := Option.some.inj hget
              have hidx : P1.length - 1 - (w.length - 1 - n) = n := by rw [heq, List.length_reverse]; omega
              simpa only [hidx, hP1n] using h
            have hub : u[u.length - 1 - n]'(by omega) = w[w.length - 1 - n]'(by have := hw_sp.2.1; omega) := by
              have hwl : n + 1 ≤ w.length := hw_sp.2.1
              have hlen_lr := congrArg List.length hlr
              simp only [List.length_drop, List.length_append] at hlen_lr
              have h1' : (u.drop k1)[l.length + (w.length - 1 - n)]'(by
                  simp only [List.length_drop]; omega) =
                  u[u.length - 1 - n]'(by omega) := by
                rw [List.getElem_drop]; congr 1; omega
              have h2' : (l ++ w ++ r)[l.length + (w.length - 1 - n)]'(by
                  simp only [List.length_append]; omega) =
                  w[w.length - 1 - n]'(by omega) := by
                rw [List.getElem_append_left (by simp only [List.length_append]; omega),
                  List.getElem_append_right (by omega)]
                congr 1; omega
              rw [← h1', ← h2']
              exact List.getElem_of_eq hlr.symm _
            exact hab (hwn.symm.trans hub.symm))
      have hsdiff : Es \ {e1} = Es.erase e1 := Finset.sdiff_singleton_eq_erase e1 Es
      have hlast : (u.drop k1).drop ((u.drop k1).length - n) = pq.reverse := by
        rw [List.drop_drop, List.length_drop, show k1 + (u.length - k1 - n) = u.length - n by omega, ← hrev_pq]
      rw [hsdiff, hlast, revOrbit_reverse] at hw; exact hw
    have hsym : ∀ {x1 x2}, Relation.ReflTransGen
        (fun a b => ∃ e ∈ Es.erase e1, ends e = (a, b) ∨ ends e = (b, a)) x1 x2 →
        Relation.ReflTransGen
        (fun a b => ∃ e ∈ Es.erase e1, ends e = (a, b) ∨ ends e = (b, a)) x2 x1 := by
      intro x1 x2 h; induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => obtain ⟨e, he, h'⟩ := hstep; exact Relation.ReflTransGen.head ⟨e, he, h'.symm⟩ ih
    rcases hP1_ends with h | h
    · rw [h]; exact hsym hwalk_mid
    · rw [h]; exact hwalk_mid
  have hge := connected_remove_edge_card_ge Vs Es ends e1 he1_mem
    ⟨revOrbit pq, Finset.mem_image_of_mem _ hpq_spec⟩ hEnds_mem hConn hAlt
  omega

end RichWordsFiveBDLGZ

namespace RichWordsFivePart5

def blockEq (x : ℕ → Fin 5) (i : ℕ) (w : List (Fin 5)) : Prop :=
  ∀ j (hj : j < w.length), x (i + j) = w[j]

def IsFactor (x : ℕ → Fin 5) (w : List (Fin 5)) : Prop :=
  ∃ i : ℕ, blockEq x i w

def slice (x : ℕ → Fin 5) (i m : ℕ) : List (Fin 5) :=
  List.ofFn fun k : Fin m => x (i + k)

def UniformlyRecurrent (x : ℕ → Fin 5) : Prop :=
  ∀ w : List (Fin 5), IsFactor x w → ∃ R : ℕ, ∀ i : ℕ, ∃ j : ℕ, i ≤ j ∧ j + w.length ≤ i + R ∧ blockEq x j w

noncomputable def leftExt (x : ℕ → Fin 5) (u : List (Fin 5)) : Finset (Fin 5) := by
  classical
  exact Finset.univ.filter fun a => IsFactor x (a :: u)

noncomputable def rightExt (x : ℕ → Fin 5) (u : List (Fin 5)) : Finset (Fin 5) := by
  classical
  exact Finset.univ.filter fun b => IsFactor x (u ++ [b])

lemma period_bound_of_bispecial (x : ℕ → Fin 5)
    (hUR : UniformlyRecurrent x)
    (hAp : ∀ p : ℕ, 1 ≤ p → ∃ i : ℕ, x (i + p) ≠ x i)
    (hBis : ∀ w : List (Fin 5), ∀ p : ℕ,
      IsFactor x w →
      2 ≤ (leftExt x w).card → 2 ≤ (rightExt x w).card →
      1 ≤ p → p < w.length →
      (∀ (j : ℕ) (hj : j + p < w.length), w[j]'(by omega) = w[j + p]'hj) →
      (∃ j : ℕ, blockEq x j w ∧ blockEq x (j + p) w) →
      17 * w.length ≤ 18 * p)
    (i L p : ℕ) (hp : 1 ≤ p) (hper : ∀ j, j + p < L → x (i + j) = x (i + j + p)) :
    17 * L ≤ 35 * p := by
  classical
  by_cases hle : L ≤ 2 * p
  · omega
  · have hgt : 2 * p < L := by omega
    obtain ⟨i0, hi0⟩ := hAp p hp
    obtain ⟨R, hR⟩ := hUR (slice x i0 (p + 1)) ⟨i0, fun j hj => by simp only [slice, List.getElem_ofFn]⟩
    have hbound : ∀ v : List (Fin 5),
        (∃ j : ℕ, 1 ≤ j ∧ blockEq x j v ∧ blockEq x (j + p) v) → v.length ≤ R + p := by
      rintro v ⟨j, _, hv1, hv2⟩
      by_contra hvgt; push Not at hvgt
      obtain ⟨k, hk1, hk2, hbk⟩ := hR j
      have hkp : k + p < j + v.length := by simp [slice] at hk2; omega
      have h0 : x k = x i0 := by simpa [slice] using hbk 0 (by simp [slice])
      have hp' : x (k + p) = x (i0 + p) := by
        have := hbk p (by simp [slice]); simp only [slice, List.getElem_ofFn] at this; exact this
      have h1 : x k = v[k - j]'(by omega) := by
        have := hv1 (k - j) (by omega); rwa [show j + (k - j) = k by omega] at this
      have h2 : x (k + p) = v[k - j]'(by omega) := by
        have := hv2 (k - j) (by omega); rwa [show j + p + (k - j) = k + p by omega] at this
      exact hi0 (hp'.symm.trans (h2.trans (h1.symm.trans h0)))
    let S : Finset ℕ := (Finset.range (R + p + 1)).filter fun m =>
      ∃ v : List (Fin 5), v.length = m ∧ ∃ j : ℕ, 1 ≤ j ∧ blockEq x j v ∧ blockEq x (j + p) v
    have hmem_u : L - p ∈ S := by
      obtain ⟨Ru, hRu⟩ := hUR (slice x i L) ⟨i, fun j hj => by simp only [slice, List.getElem_ofFn]⟩
      obtain ⟨j, hj1, _, hbj⟩ := hRu 1
      have h1 : blockEq x j (slice x i (L - p)) := fun t ht => by
        have := hbj t (by simp [slice] at ht ⊢; omega)
        simp only [slice, List.getElem_ofFn] at this ⊢; exact this
      have h2 : blockEq x (j + p) (slice x i (L - p)) := fun t ht => by
        have := hbj (p + t) (by simp [slice] at ht ⊢; omega)
        simp only [slice, List.getElem_ofFn] at this ⊢
        rw [show j + p + t = j + (p + t) by omega, this]
        have := hper t (by simp [slice] at ht; omega)
        rw [show i + (p + t) = i + t + p by omega]; exact this.symm
      have hulen : (slice x i (L - p)).length = L - p := by simp [slice]
      have hle_b := hbound (slice x i (L - p)) ⟨j, hj1, h1, h2⟩
      rw [hulen] at hle_b
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, slice x i (L - p), hulen, j, hj1, h1, h2⟩
    let mmax := S.max' ⟨L - p, hmem_u⟩
    have hmmax_le : L - p ≤ mmax := Finset.le_max' S _ hmem_u
    have hmmax_mem := Finset.max'_mem S ⟨L - p, hmem_u⟩
    simp only [S, Finset.mem_filter, Finset.mem_range] at hmmax_mem
    obtain ⟨_, w, hwlen, j, hj1, hw1, hw2⟩ := hmmax_mem
    have hle_w : L - p ≤ w.length := by rw [hwlen]; exact hmmax_le
    have hw_gt_p : p < w.length := by omega
    have hw_fac : IsFactor x w := ⟨j, hw1⟩
    have hw_per : ∀ (t : ℕ) (ht : t + p < w.length), w[t]'(by omega) = w[t + p]'ht := by
      intro t ht
      have h1 := hw2 t (by omega)
      have h2 := hw1 (t + p) ht
      rw [show j + p + t = j + (t + p) by omega] at h1
      exact h1.symm.trans h2
    have hL2 : 2 ≤ (leftExt x w).card := by
      by_contra hlt
      have hne : (leftExt x w).Nonempty := ⟨x (j - 1), by
        simp only [leftExt, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨j - 1, fun t ht => ?_⟩
        cases t with
        | zero => simp
        | succ t' =>
          have := hw1 t' (by simp at ht; omega)
          rw [show j - 1 + (t' + 1) = j + t' by omega]; exact this⟩
      have h1 : (leftExt x w).card = 1 := by
        have := Finset.card_pos.mpr hne; omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have hpred : ∀ k, 1 ≤ k → blockEq x k w → x (k - 1) = a := by
        intro k hk1 hbk
        have hm : x (k - 1) ∈ leftExt x w := by
          simp only [leftExt, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨k - 1, fun t ht => ?_⟩
          cases t with
          | zero => simp
          | succ t' =>
            have := hbk t' (by simp at ht; omega)
            rw [show k - 1 + (t' + 1) = k + t' by omega]; exact this
        rwa [ha, Finset.mem_singleton] at hm
      obtain ⟨Ra, hRa⟩ := hUR (slice x (j - 1) (p + w.length + 1)) ⟨j - 1, fun t ht => by simp only [slice, List.getElem_ofFn]⟩
      obtain ⟨k, hk1, _, hbk⟩ := hRa 1
      have hkw1 : blockEq x (k + 1) w := fun t ht => by
        have h1 := hbk (1 + t) (by simp [slice]; omega)
        simp only [slice, List.getElem_ofFn] at h1
        rw [show k + (1 + t) = (k + 1) + t by omega, show j - 1 + (1 + t) = j + t by omega] at h1
        exact h1.trans (hw1 t ht)
      have hkw2 : blockEq x (k + 1 + p) w := fun t ht => by
        have h1 := hbk (1 + p + t) (by simp [slice]; omega)
        simp only [slice, List.getElem_ofFn] at h1
        rw [show k + (1 + p + t) = (k + 1 + p) + t by omega,
          show j - 1 + (1 + p + t) = j + p + t by omega] at h1
        exact h1.trans (hw2 t ht)
      have ha1 : x k = a := by simpa using hpred (k + 1) (by omega) hkw1
      have ha2 : x (k + p) = a := by simpa [Nat.add_sub_cancel] using hpred (k + 1 + p) (by omega) hkw2
      have haw1 : blockEq x k (a :: w) := fun t ht => by
        cases t with
        | zero => simpa using ha1
        | succ t' => simpa [show k + (t' + 1) = (k + 1) + t' by omega] using hkw1 t' (by simp at ht; omega)
      have haw2 : blockEq x (k + p) (a :: w) := fun t ht => by
        cases t with
        | zero => simpa using ha2
        | succ t' => simpa [show k + p + (t' + 1) = (k + 1 + p) + t' by omega] using hkw2 t' (by simp at ht; omega)
      have hmem_s : (a :: w).length ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨by have := hbound (a :: w) ⟨k, hk1, haw1, haw2⟩; omega, a :: w, rfl, k, hk1, haw1, haw2⟩
      have hle_s := Finset.le_max' S _ hmem_s
      rw [← hwlen] at hle_s
      simp at hle_s
    have hR2 : 2 ≤ (rightExt x w).card := by
      by_contra hlt
      have hne : (rightExt x w).Nonempty := ⟨x (j + w.length), by
        simp only [rightExt, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨j, fun t ht => ?_⟩
        by_cases htw : t < w.length
        · rw [List.getElem_append_left htw]; exact hw1 t htw
        · have : t = w.length := by simp at ht; omega
          subst this; simp⟩
      have h1 : (rightExt x w).card = 1 := by
        have := Finset.card_pos.mpr hne; omega
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
      have hsucc : ∀ k, blockEq x k w → x (k + w.length) = b := by
        intro k hbk
        have hm : x (k + w.length) ∈ rightExt x w := by
          simp only [rightExt, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨k, fun t ht => ?_⟩
          by_cases htw : t < w.length
          · rw [List.getElem_append_left htw]; exact hbk t htw
          · have : t = w.length := by simp at ht; omega
            subst this; simp
        rwa [hb, Finset.mem_singleton] at hm
      have hb1 : x (j + w.length) = b := hsucc j hw1
      have hb2 : x (j + p + w.length) = b := hsucc (j + p) hw2
      have hwb1 : blockEq x j (w ++ [b]) := fun t ht => by
        by_cases htw : t < w.length
        · rw [List.getElem_append_left htw]; exact hw1 t htw
        · have : t = w.length := by simp at ht; omega
          subst this; simp [hb1]
      have hwb2 : blockEq x (j + p) (w ++ [b]) := fun t ht => by
        by_cases htw : t < w.length
        · rw [List.getElem_append_left htw]; exact hw2 t htw
        · have : t = w.length := by simp at ht; omega
          subst this; simp [hb2]
      have hmem_s : (w ++ [b]).length ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨by have := hbound (w ++ [b]) ⟨j, hj1, hwb1, hwb2⟩; omega, w ++ [b], rfl, j, hj1, hwb1, hwb2⟩
      have hle_s := Finset.le_max' S _ hmem_s
      rw [← hwlen] at hle_s
      simp at hle_s
    have h17 := hBis w p hw_fac hL2 hR2 hp hw_gt_p hw_per ⟨j, hw1, hw2⟩
    omega

end RichWordsFivePart5

namespace RichWordsFiveDisproof

open OMA.S_rich_words_threshold_five

lemma z_isRich : IsRich z := by
  have hRec : ∀ w, RichWordsFiveBDLGZ.IsFactor z w →
      ∃ i, 1 ≤ i ∧ RichWordsFiveBDLGZ.blockEq z i w := by
    intro w hw
    obtain ⟨R, hR⟩ := z_uniformly_recurrent w hw
    obtain ⟨j, hj1, _, hbj⟩ := hR 1
    exact ⟨j, hj1, hbj⟩
  have hBilat : ∀ u : List (Fin 5), RichWordsFiveBDLGZ.IsFactor z u →
      2 ≤ (RichWordsFiveBDLGZ.leftExt z u).card →
      2 ≤ (RichWordsFiveBDLGZ.rightExt z u).card →
      ((RichWordsFiveBDLGZ.bilatExt z u).card : ℤ) -
        (RichWordsFiveBDLGZ.leftExt z u).card -
        (RichWordsFiveBDLGZ.rightExt z u).card + 1 =
        if u.reverse = u then ((RichWordsFiveBDLGZ.palExt z u).card : ℤ) - 1 else 0 := by
    intro u hu hL hR
    exact (z_bispecial_both u hu hL hR).1
  have hComp := RichWordsFiveBDLGZ.complexity_eq_of_bilat z z_rev_closed hRec z_all_letters hBilat
  exact RichWordsFiveBDLGZ.isRich_of_complexity_eq z z_rev_closed z_uniformly_recurrent z_not_periodic hComp

lemma z_period_bound (i L p : ℕ) (hp : 1 ≤ p)
    (hper : ∀ j, j + p < L → z (i + j) = z (i + j + p)) :
    17 * L ≤ 35 * p := by
  have hBis : ∀ w : List (Fin 5), ∀ p : ℕ,
      RichWordsFivePart5.IsFactor z w →
      2 ≤ (RichWordsFivePart5.leftExt z w).card →
      2 ≤ (RichWordsFivePart5.rightExt z w).card →
      1 ≤ p → p < w.length →
      (∀ (j : ℕ) (hj : j + p < w.length), w[j]'(by omega) = w[j + p]'hj) →
      (∃ j : ℕ, RichWordsFivePart5.blockEq z j w ∧ RichWordsFivePart5.blockEq z (j + p) w) →
      17 * w.length ≤ 18 * p := by
    intro w p hw hL hR hp hplt _ hex
    exact (z_bispecial_both w hw hL hR).2 p hp hplt hex
  exact RichWordsFivePart5.period_bound_of_bispecial z z_uniformly_recurrent z_not_periodic hBis i L p hp hper

lemma critExp_le_35_div_17 (x : ℕ → Fin 5)
    (hper_bound : ∀ i L p : ℕ, 1 ≤ p →
      (∀ j, j + p < L → x (i + j) = x (i + j + p)) → 17 * L ≤ 35 * p) :
    critExp x ≤ ((35 / 17 : ℝ) : EReal) := by
  unfold critExp
  apply iSup_le; intro i
  apply iSup_le; intro L
  apply iSup_le; intro p
  apply iSup_le; intro ⟨_hL, hp, hper⟩
  have h17 := hper_bound i L p hp hper
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hreal : (L : ℝ) / (p : ℝ) ≤ (35 / 17 : ℝ) := by
    rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 17)]
    have hcast : (17 : ℝ) * (L : ℝ) ≤ 35 * (p : ℝ) := by exact_mod_cast h17
    linarith
  exact_mod_cast hreal

lemma disproof_of_rich_and_bound (x : ℕ → Fin 5)
    (hRich : IsRich x)
    (hCrit : critExp x ≤ ((35 / 17 : ℝ) : EReal)) :
    ¬ (∀ r : ℝ, 2 < r → r < 3 → r ^ 5 - 2 * r ^ 4 - 1 = 0 →
      (⨅ (y : ℕ → Fin 5) (_ : IsRich y), critExp y) = ((1 + 1 / (3 - r) : ℝ) : EReal)) := by
  intro hmain
  obtain ⟨r, hr2, hr3, hroot, hgt⟩ := exists_root_gt_37_div_18
  have heq := hmain r hr2 hr3 hroot
  have hle : (⨅ (y : ℕ → Fin 5) (_ : IsRich y), critExp y) ≤ critExp x :=
    iInf₂_le x hRich
  have hle' : ((1 + 1 / (3 - r) : ℝ) : EReal) ≤ ((35 / 17 : ℝ) : EReal) := by
    rw [← heq]; exact le_trans hle hCrit
  have hreal : (1 + 1 / (3 - r) : ℝ) ≤ (35 / 17 : ℝ) := by exact_mod_cast hle'
  linarith

end RichWordsFiveDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_rich_words_threshold_five.main) :=
  RichWordsFiveDisproof.disproof_of_rich_and_bound
    RichWordsFiveDisproof.z
    RichWordsFiveDisproof.z_isRich
    (RichWordsFiveDisproof.critExp_le_35_div_17
      RichWordsFiveDisproof.z
      RichWordsFiveDisproof.z_period_bound)
