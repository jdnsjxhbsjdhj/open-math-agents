import OMAStatements.S_mo_250194

/- The counting idea and growth argument are due to Cameron-Lyons.
   Harry-Jing described a related stack implementation on the problem desk. -/

namespace OrderCount
open OMA.S_mo_250194 Turing Computability Filter

def budget (n : ℕ) := (n + 2) ^ (n + 2)

lemma budget_ge (n : ℕ) : n + 2 ≤ budget n :=
  le_self_pow₀ (by omega) (by omega)

lemma budget_two (n : ℕ) : 2 ≤ budget n :=
  le_trans (by omega : 2 ≤ n + 2) (budget_ge n)

lemma budget_pos (n : ℕ) : 0 < budget n := lt_of_lt_of_le (by decide) (budget_two n)

def cut (n : ℕ) := n.sqrt.sqrt

lemma le_cut {s n : ℕ} : s ≤ cut n ↔ s ^ 4 ≤ n := by
  rw [cut, Nat.le_sqrt', Nat.le_sqrt', ← pow_mul] <;> rfl

lemma cut_pow (n : ℕ) : cut n ^ 4 ≤ n := le_cut.mp le_rfl

lemma pos_upper (n : ℕ) : pos n ≤ 2 ^ (n * n) := by
  unfold pos
  have h := Fintype.card_le_of_injective
    (fun r : {r : Fin n → Fin n → Bool // IsPartialOrderRel r} => r.val)
    Subtype.val_injective
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul] using h

def cross {a : ℕ} (u : Fin a → Fin a → Bool) :
    Fin a ⊕ Fin a → Fin a ⊕ Fin a → Bool
  | .inl i, .inr j => u i j
  | _, _ => false

def bip {a : ℕ} (u : Fin a → Fin a → Bool) :
    {r : Fin (a + a) → Fin (a + a) → Bool // IsPartialOrderRel r} := by
  let e : Fin (a + a) ≃ Fin a ⊕ Fin a := finSumFinEquiv.symm
  refine ⟨fun i j => if i = j then true else cross u (e i) (e j), ?_, ?_, ?_⟩
  · intro i
    exact if_pos rfl
  · intro i j h g
    by_contra hne
    dsimp only at h g
    rw [if_neg hne] at h
    rw [if_neg (Ne.symm hne)] at g
    cases hi : e i <;> cases hj : e j <;> simp [hi, hj, cross] at h g
  · intro i j k h g
    by_cases hij : i = j
    · subst j
      exact g
    by_cases hjk : j = k
    · subst k
      exact h
    dsimp only at h g
    rw [if_neg hij] at h
    rw [if_neg hjk] at g
    cases hi : e i <;> cases hj : e j <;> cases hk : e k <;> simp [hi, hj, hk, cross] at h g

lemma pos_lower (a : ℕ) : 2 ^ (a * a) ≤ pos (a + a) := by
  have inj : Function.Injective (@bip a) := by
    intro u v h
    funext i j
    let e : Fin a ⊕ Fin a ≃ Fin (a + a) := finSumFinEquiv
    have ne : e (.inl i) ≠ e (.inr j) :=
      fun he => Sum.inl_ne_inr (e.injective he)
    have h' := congrArg (fun r : {r : Fin (a+a) → Fin (a+a) → Bool // IsPartialOrderRel r} =>
      r.val (e (.inl i)) (e (.inr j))) h
    change (if e (.inl i) = e (.inr j) then true else
      cross u (e.symm (e (.inl i))) (e.symm (e (.inr j)))) =
      (if e (.inl i) = e (.inr j) then true else
      cross v (e.symm (e (.inl i))) (e.symm (e (.inr j)))) at h'
    simpa only [if_neg ne, Equiv.symm_apply_apply, cross] using h'
  unfold pos
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul] using
    Fintype.card_le_of_injective _ inj

set_option maxHeartbeats 600000 in
lemma polyBound (p : Polynomial ℝ) :
    ∃ e : ℕ, ∀ᶠ n : ℕ in atTop, |p.eval (n : ℝ)| ≤ ((n : ℝ) + 2) ^ e := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨i, hi⟩ := hp
    obtain ⟨j, hj⟩ := hq
    refine ⟨i + j + 1, ?_⟩
    filter_upwards [hi, hj] with n hn hm
    have hn0 : 0 ≤ (n : ℝ) := by positivity
    have one : 1 ≤ (n : ℝ) + 2 := by linarith
    have u := hn.trans (pow_le_pow_right₀ one (Nat.le_add_right i j))
    have v := hm.trans (pow_le_pow_right₀ one (Nat.le_add_left j i))
    rw [Polynomial.eval_add, pow_succ]
    refine (abs_add_le _ _).trans ?_
    linarith only [u, v, mul_nonneg (show 0 ≤ ((n : ℝ) + 2) ^ (i+j) by positivity) hn0]
  | monomial i a =>
    obtain ⟨N, hN⟩ := exists_nat_gt |a|
    refine ⟨i + 1, ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    have h : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [Polynomial.eval_monomial, abs_mul, abs_pow,
      abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n), pow_succ, mul_comm]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) i)
      (by linarith) (abs_nonneg a) (by positivity)

lemma nearBound {q : ℕ → ℕ} (hq : IsNearPolynomial q) :
    ∃ e : ℕ, ∀ᶠ n in atTop, q n ≤ budget n ^ e := by
  obtain ⟨p, hp⟩ := hq
  obtain ⟨e, he⟩ := polyBound p
  refine ⟨e + 1, ?_⟩
  filter_upwards [hp, he] with n h g
  have one : 1 ≤ ((n : ℝ) + 2) ^ e := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have u : (q n : ℝ) ≤ ((n : ℝ) + 2) ^ (e + 1) := by
    rw [pow_succ]
    linarith only [one, (le_abs_self _).trans g, (abs_lt.mp h).2,
      mul_nonneg (show 0 ≤ ((n : ℝ) + 2) ^ e by positivity) (Nat.cast_nonneg (α := ℝ) n)]
  have v : q n ≤ (n + 2) ^ (e + 1) := by exact_mod_cast u
  exact v.trans (Nat.pow_le_pow_left (budget_ge n) _)

lemma squarePower {j : ℕ} (hj : 4 ≤ j) : j ^ 2 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ (2 : ℕ) j]
    nlinarith [Nat.mul_le_mul_left j hj]

set_option maxHeartbeats 600000 in
lemma largeScale (N E : ℕ) :
    ∃ s : ℕ, 1 ≤ s ∧ N ≤ s ^ 4 ∧ ∀ n ≤ 8 * s ^ 4, budget n ^ E ≤ 2 ^ (s ^ 5) := by
  let j := N + 80 * E + 4
  let s := 2 ^ j
  have hj : 4 ≤ j := by unfold j; omega
  have hjs : j ^ 2 ≤ s := squarePower hj
  have hs : 1 ≤ s := by unfold s; exact one_le_pow₀ (by decide)
  have hs4 : s ≤ s ^ 4 := le_self_pow₀ hs (by decide)
  have hN : N ≤ j := by unfold j; omega
  have hj2 : j ≤ j ^ 2 := le_self_pow₀ (by omega) (by decide)
  refine ⟨s, hs, hN.trans (hj2.trans (hjs.trans hs4)), ?_⟩
  intro n hn
  have hn' : n + 2 ≤ 10 * s ^ 4 := by omega
  have hu : n + 2 ≤ 2 ^ (4*j + 4) := by
    rw [pow_add, mul_comm 4 j, pow_mul]
    change n + 2 ≤ s ^ 4 * 16
    omega
  have hv : (4*j+4)*10*E ≤ s := by
    have h1 : 80 * E ≤ j := by unfold j; omega
    calc
      _ ≤ (8*j)*10*E := Nat.mul_le_mul_right E (Nat.mul_le_mul_right 10 (by omega))
      _ = j * (80 * E) := by ring
      _ ≤ j ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ h1
      _ ≤ s := hjs
  unfold budget
  rw [← pow_mul]
  refine (Nat.pow_le_pow_left hu _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  calc
    _ ≤ (4*j + 4) * (10 * s ^ 4 * E) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn')
    _ = ((4*j + 4)*10*E) * s ^ 4 := by ring
    _ ≤ s * s ^ 4 := Nat.mul_le_mul_right _ hv
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma noRecurrence (E N : ℕ)
    (step : ∀ n ≥ N, pos n + 1 ≤ (pos (n - cut n) + 1) * budget n ^ E) :
    False := by
  obtain ⟨s, hs, hN, hc⟩ := largeScale N E
  have small : ∀ n ≤ s ^ 4, pos n + 1 ≤ 2 ^ (s ^ 8 + 1) := by
    intro n hn
    have h : n * n ≤ s ^ 8 := by
      calc
        _ ≤ s ^ 4 * s ^ 4 := Nat.mul_le_mul hn hn
        _ = _ := by ring
    have he := (pos_upper n).trans (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    have h1 : 1 ≤ 2 ^ (s ^ 8) := one_le_pow₀ (by decide)
    rw [pow_succ]
    omega
  have walk : ∀ r n : ℕ, n ≤ 8 * s ^ 4 → n ≤ s ^ 4 + r * s →
      pos n + 1 ≤ 2 ^ (s ^ 8 + 1 + r * s ^ 5) := by
    intro r
    induction r with
    | zero =>
      intro n _ hn
      simpa only [zero_mul, add_zero] using small n (by simpa using hn)
    | succ r ih =>
      intro n hn hu
      by_cases h : n ≤ s ^ 4
      · exact (small n h).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _))
      have hsn : s ≤ cut n := le_cut.mpr (by omega)
      rw [Nat.succ_mul] at hu
      have hw := ih (n - cut n) (by omega) (by omega)
      refine (step n (by omega)).trans ((Nat.mul_le_mul hw (hc n hn)).trans ?_)
      rw [← pow_add, Nat.succ_mul, add_assoc]
  have upper := walk (7 * s ^ 3) (8 * s ^ 4) le_rfl (by apply le_of_eq; ring)
  have lower := pos_lower (4 * s ^ 4)
  rw [show 4 * s ^ 4 + 4 * s ^ 4 = 8 * s ^ 4 by ring] at lower
  have hpow := (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp
    (lower.trans ((Nat.le_succ _).trans upper))
  have h1 : 1 ≤ s ^ 8 := one_le_pow₀ hs
  nlinarith only [hpow, h1]

def Swift (A : TM2ComputableAux Bool Bool) (d : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m, ComputesWithin A pos n m ∧
    m ≤ (pos (n - cut n) + 1) * budget n ^ d

lemma notSlow {A : TM2ComputableAux Bool Bool} {d : ℕ} (h : Swift A d) :
    ¬ IsSlowCounter pos := by
  intro hs
  have comp : Computes A pos := by
    intro n hn
    obtain ⟨m, hm, _⟩ := h n hn
    exact ⟨m, hm⟩
  obtain ⟨q, hq, lower⟩ := hs A comp
  obtain ⟨e, he⟩ := nearBound hq
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  refine noRecurrence (e + d + 1 + 1) (N + 1) ?_
  intro n hn
  have hn1 : 1 ≤ n := by omega
  obtain ⟨m, hm, ht⟩ := h n hn1
  have hmax : pos n ≤ runMax pos n :=
    Finset.le_sup (f := pos) (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩)
  have hf : n.factorial ≤ budget n :=
    (Nat.factorial_le_pow n).trans ((Nat.pow_le_pow_left (by omega : n ≤ n+2) n).trans
      (Nat.pow_le_pow_right (by omega) (by omega : n ≤ n+2)))
  let b := budget n
  let a := pos (n - cut n) + 1
  have hb : 2 ≤ b := budget_two n
  have hbase : pos n ≤ a * b ^ (e + d + 1) := by
    calc
      _ ≤ n.factorial * q n * m := hmax.trans (lower n hn1 m hm)
      _ ≤ b * b ^ e * (a * b ^ d) :=
        Nat.mul_le_mul (Nat.mul_le_mul hf (hN n (by omega))) ht
      _ = _ := by rw [pow_succ, pow_add]; ring
  change pos n + 1 ≤ a * b ^ (e + d + 1 + 1)
  rw [pow_succ b (e + d + 1), ← mul_assoc]
  have hb0 : 0 < b := by omega
  have ha : 0 < a * b ^ (e + d + 1) := by unfold a; positivity
  exact (by omega : pos n + 1 ≤ a * b ^ (e + d + 1) * 2).trans
    (Nat.mul_le_mul_left _ hb)

end OrderCount

namespace OrderCount
open Turing Computability StateTransition
open Function

abbrev Word := List Bool
abbrev Store := ℕ → Word
abbrev Test := Option Bool → Bool

inductive Prog
  | idle
  | put (r : ℕ) (b : Bool)
  | drop (r : ℕ)
  | seq (p q : Prog)
  | cond (r : ℕ) (f : Test) (p q : Prog)
  | loop (r : ℕ) (f : Test) (p : Prog)

inductive Run : Prog → Store → Store → ℕ → Prop
  | idle (s : Store) : Run .idle s s 1
  | put (r : ℕ) (b : Bool) (s : Store) :
      Run (.put r b) s (update s r (b :: s r)) 1
  | drop (r : ℕ) (s : Store) :
      Run (.drop r) s (update s r (s r).tail) 1
  | seq {p q : Prog} {s t u : Store} {a b : ℕ} :
      Run p s t a → Run q t u b → Run (.seq p q) s u (a + b)
  | yes {r : ℕ} {f : Test} {p q : Prog} {s t : Store} {a : ℕ} :
      f (s r).head? = true → Run p s t a → Run (.cond r f p q) s t (1 + a)
  | no {r : ℕ} {f : Test} {p q : Prog} {s t : Store} {a : ℕ} :
      f (s r).head? = false → Run q s t a → Run (.cond r f p q) s t (1 + a)
  | stop {r : ℕ} {f : Test} {p : Prog} {s : Store} :
      f (s r).head? = false → Run (.loop r f p) s s 1
  | more {r : ℕ} {f : Test} {p : Prog} {s t u : Store} {a b : ℕ} :
      f (s r).head? = true → Run p s t a → Run (.loop r f p) t u b →
        Run (.loop r f p) s u (1 + a + b)
  | mono {p : Prog} {s t : Store} {a b : ℕ} :
      Run p s t a → a ≤ b → Run p s t b

lemma Run.growth {p s t a} (h : Run p s t a) (r : ℕ) :
    (t r).length ≤ (s r).length + a := by
  induction h with
  | idle => omega
  | put j b s => by_cases h : r = j <;> simp [update_apply, h]
  | drop j s => by_cases h : r = j <;> simp [update_apply, h] <;> omega
  | seq | yes | no | stop | more | mono => omega

namespace Asm

inductive Ins
  | jump (l : ℕ)
  | push (r : ℕ) (b : Bool) (l : ℕ)
  | pop (r l : ℕ)
  | checkTop (r : ℕ) (f : Test) (u v : ℕ)
  | finish

def len : Prog → ℕ
  | .seq p q => len p + len q
  | .cond _ _ p q => 1 + len p + len q
  | .loop _ _ p => 1 + len p
  | _ => 1

def maxReg : Prog → ℕ
  | .idle => 0
  | .put r _ | .drop r => r
  | .seq p q => max (maxReg p) (maxReg q)
  | .cond r _ p q => max r (max (maxReg p) (maxReg q))
  | .loop r _ p => max r (maxReg p)

def emit : Prog → ℕ → ℕ → ℕ → Ins
  | .idle, _, e, _ => .jump e
  | .put r b, _, e, _ => .push r b e
  | .drop r, _, e, _ => .pop r e
  | .seq p q, a, e, i =>
    if i < a + len p then emit p a (a + len p) i else emit q (a + len p) e i
  | .cond r f p q, a, e, i =>
    if i = a then .checkTop r f (a+1) (a+1+len p)
    else if i < a+1+len p then emit p (a+1) e i else emit q (a+1+len p) e i
  | .loop r f p, a, e, i =>
    if i = a then .checkTop r f (a+1) e else emit p (a+1) a i

def pc (d i : ℕ) : Fin (d + 1) := ⟨min i d, by omega⟩

@[simp] lemma val_pc {d i : ℕ} (hi : i ≤ d) : (pc d i).val = i := min_eq_left hi

abbrev Instr (k d : ℕ) := TM2.Stmt (fun _ : Fin (k+1) => Bool) (Fin (d+1)) (Option Bool)
abbrev Conf (k d : ℕ) := TM2.Cfg (fun _ : Fin (k+1) => Bool) (Fin (d+1)) (Option Bool)

def instr (k d : ℕ) : Ins → Instr k d
  | .finish => .halt
  | .jump i => .goto (fun _ => pc d i)
  | .push r b i => .push (pc k r) (fun _ => b) (.goto (fun _ => pc d i))
  | .pop r i => .pop (pc k r) (fun _ _ => none) (.goto (fun _ => pc d i))
  | .checkTop r f i j => .peek (pc k r) (fun _ x => x)
      (.branch f (.load (fun _ => none) (.goto (fun _ => pc d i)))
        (.load (fun _ => none) (.goto (fun _ => pc d j))))

def view (k : ℕ) (s : Store) (i : Fin (k+1)) := s i.val

lemma view_set (k : ℕ) (s : Store) (r : ℕ) (v : Word) (hr : r ≤ k) :
    view k (update s r v) = update (view k s) (pc k r) v := by
  funext i
  simp only [view, update_apply, Fin.ext_iff, val_pc hr]

def cf (k d i : ℕ) (s : Store) : Conf k d := ⟨some (pc d i), none, view k s⟩

def Goes {k d : ℕ} (m : Fin (d+1) → Instr k d) (x y : Conf k d) (t : ℕ) :=
  Nonempty (EvalsToInTime (TM2.step m) x (some y) t)

variable {k d : ℕ} {m : Fin (d+1) → Instr k d} {x y z : Conf k d} {t u : ℕ}

lemma Goes.one (h : TM2.step m x = some y) : Goes m x y 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

lemma Goes.thenDo (h : Goes m x y t) (g : Goes m y z u) : Goes m x z (t + u) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ h g⟩

lemma Goes.mono (h : Goes m x y t) (hu : t ≤ u) : Goes m x y u := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans hu⟩⟩

lemma branch {r a i j : ℕ} {f : Test} {s : Store}
    (h : m (pc d a) = instr k d (.checkTop r f i j)) (hr : r ≤ k) :
    Goes m (cf k d a s) (cf k d (if f (s r).head? then i else j) s) 1 := by
  apply Goes.one
  cases htop : f (s r).head? <;>
    simp [cf, TM2.step, h, instr, TM2.stepAux, view, val_pc hr, htop]

def Fits (m : Fin (d+1) → Instr k d) (p : Prog) (a e : ℕ) : Prop :=
  ∀ i, a ≤ i → i < a + len p → m (pc d i) = instr k d (emit p a e i)

lemma fits_cond {r f p q a e} (h : Fits m (.cond r f p q) a e) :
    m (pc d a) = instr k d (.checkTop r f (a+1) (a+1+len p)) ∧
    Fits m p (a+1) e ∧ Fits m q (a+1+len p) e := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [emit, if_pos (rfl : a = a), if_true] using h a le_rfl (by simp only [len]; omega)
  · intro i hi hu
    rw [h i (by omega) (by simp only [len]; omega)]
    rw [emit, if_neg (by omega : i ≠ a), if_pos hu]
  · intro i hi hu
    rw [h i (by omega) (by simp only [len]; omega)]
    rw [emit, if_neg (by omega : i ≠ a), if_neg (not_lt.mpr hi)]

lemma fits_loop {r f p a e} (h : Fits m (.loop r f p) a e) :
    m (pc d a) = instr k d (.checkTop r f (a+1) e) ∧ Fits m p (a+1) a := by
  refine ⟨?_, ?_⟩
  · simpa only [emit, if_pos (rfl : a = a), if_true] using h a le_rfl (by simp only [len]; omega)
  · intro i hi hu
    rw [h i (by omega) (by simp only [len]; omega)]
    rw [emit, if_neg (by omega : i ≠ a)]

set_option maxHeartbeats 1200000 in
lemma execute {p : Prog} {s v : Store} {t : ℕ} (run : Run p s v t) :
    ∀ a e : ℕ, maxReg p ≤ k → Fits m p a e → Goes m (cf k d a s) (cf k d e v) t := by
  induction run with
  | idle s =>
    intro a e width fit
    apply Goes.one
    have h := fit a le_rfl (by simp only [len]; omega)
    simp only [cf, TM2.step, h, emit, instr, TM2.stepAux]
  | put r b s =>
    intro a e width fit
    apply Goes.one
    have h := fit a le_rfl (by simp only [len]; omega)
    change r ≤ k at width
    simp only [cf, TM2.step, h, emit, instr, TM2.stepAux, view_set _ _ _ _ width] <;>
      simp only [view, val_pc width]
  | drop r s =>
    intro a e width fit
    apply Goes.one
    have h := fit a le_rfl (by simp only [len]; omega)
    change r ≤ k at width
    simp only [cf, TM2.step, h, emit, instr, TM2.stepAux, view_set _ _ _ _ width] <;>
      simp only [view, val_pc width]
  | @seq p q s v w t u h g ih ig =>
    intro a e width fit
    rw [maxReg, max_le_iff] at width
    have hp : Fits m p a (a+len p) := by
      intro i hi hu
      rw [fit i hi (by simp only [len]; omega), emit, if_pos hu]
    have hq : Fits m q (a+len p) e := by
      intro i hi hu
      rw [fit i (by omega) (by simp only [len]; omega), emit, if_neg (not_lt.mpr hi)]
    exact (ih _ _ width.1 hp).thenDo (ig _ _ width.2 hq)
  | @yes r f p q s v t h g ig =>
    intro a e width fit
    simp only [maxReg, max_le_iff] at width
    obtain ⟨hm, hp, _⟩ := fits_cond fit
    have hb := branch (s := s) hm width.1
    rw [if_pos h] at hb
    exact hb.thenDo (ig _ _ width.2.1 hp)
  | @no r f p q s v t h g ig =>
    intro a e width fit
    simp only [maxReg, max_le_iff] at width
    obtain ⟨hm, _, hq⟩ := fits_cond fit
    have hb := branch (s := s) hm width.1
    simp only [h, Bool.false_eq_true, if_false] at hb
    exact hb.thenDo (ig _ _ width.2.2 hq)
  | @stop r f p s h =>
    intro a e width fit
    rw [maxReg, max_le_iff] at width
    have hb := branch (s := s) (fits_loop fit).1 width.1
    simpa only [h, Bool.false_eq_true, if_false] using hb
  | @more r f p s v w t u h g z ig iz =>
    intro a e width fit
    have hw := width
    rw [maxReg, max_le_iff] at hw
    obtain ⟨hm, hp⟩ := fits_loop fit
    have hb := branch (s := s) hm hw.1
    rw [if_pos h] at hb
    exact (hb.thenDo (ig _ _ hw.2 hp)).thenDo (iz _ _ width fit)
  | @mono p s v t u h hu ih =>
    intro a e width fit
    exact (ih _ _ width fit).mono hu

abbrev machine (p : Prog) : FinTM2 where
  K := Fin (maxReg p + 1)
  k₀ := pc _ 0
  k₁ := pc _ 0
  Γ _ := Bool
  Λ := Fin (len p + 1)
  main := pc _ 0
  σ := Option Bool
  initialState := none
  m i := instr (maxReg p) (len p)
    (if i.val = len p then .finish else emit p 0 (len p) i.val)

def alg (p : Prog) : TM2ComputableAux Bool Bool where
  tm := machine p
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

def single (w : Word) : Store := update (fun _ => []) 0 w

lemma initEq (p : Prog) (w : Word) :
    initList (machine p) w = cf (maxReg p) (len p) 0 (single w) := by
  unfold initList cf
  simp only [machine]
  congr 1
  funext i
  by_cases h : i = pc (maxReg p) 0
  · subst i
    simp [machine, view, single, pc]
  · have h0 : i.val ≠ 0 := by
      intro hv
      apply h
      apply Fin.ext
      show i.val = (pc (maxReg p) 0).val
      have hp : (pc (maxReg p) 0).val = 0 := min_eq_left (Nat.zero_le _)
      rw [hp]
      exact hv
    simp only [view, single, update_apply, if_neg h0, dif_neg h]

lemma haltEq (p : Prog) (w : Word) :
    haltList (machine p) w =
      (⟨none, none, view (maxReg p) (single w)⟩ : Conf (maxReg p) (len p)) := by
  exact congrArg (fun c : Conf (maxReg p) (len p) =>
    (⟨none, none, c.stk⟩ : Conf (maxReg p) (len p))) (initEq p w)

lemma output {p : Prog} {x y : Word} {t : ℕ} (h : Run p (single x) (single y) t) :
    Nonempty (TM2OutputsInTime (machine p) x (some y) (t+1)) := by
  let prog : Fin (len p + 1) → Instr (maxReg p) (len p) := (machine p).m
  have fit : Fits prog p 0 (len p) := by
    intro i _ hi
    rw [zero_add] at hi
    simp only [prog, machine, val_pc hi.le, if_neg hi.ne]
  have hw := execute h 0 (len p) le_rfl fit
  have hend : Goes prog (cf (maxReg p) (len p) (len p) (single y))
      ⟨none, none, view (maxReg p) (single y)⟩ 1 := by
    apply Goes.one
    simp [cf, TM2.step, prog, machine, pc, instr]
  unfold TM2OutputsInTime
  rw [initEq, Option.map_some, haltEq]
  exact hw.thenDo hend

lemma computes {p : Prog} {f : ℕ → ℕ} {n t : ℕ}
    (h : Run p (single (encodeNat n)) (single (encodeNat (f n))) t) :
    OMA.S_mo_250194.ComputesWithin (alg p) f n (t + 1) := by
  change Nonempty (TM2OutputsInTime (machine p)
    ((encodeNat n).map id) (some ((encodeNat (f n)).map id)) (t + 1))
  simp only [List.map_id]
  exact output h

end Asm
end OrderCount

namespace OrderCount
open Function

lemma upd_pour_store {s : Store} {r j : ℕ} (hr : r ≠ j) (w L : Word) :
    update (update (update s j w) r []) j L = update (update s r []) j L := by
  funext i
  by_cases hir : i = r
  · subst i
    simp only [update_apply, if_neg hr, if_pos rfl, if_true]
  · by_cases hij : i = j
    · subst i
      simp only [update_apply, if_pos rfl, if_true]
    · simp only [update_apply, if_neg hir, if_neg hij, if_true]

lemma upd_fork_store {s : Store} {r j k : ℕ} (hr : r ≠ j) (hk : r ≠ k) (hjk : j ≠ k)
    (B Ck L1 L2 : Word) :
    update (update (update (update (update s j B) k Ck) r []) j L1) k L2 =
      update (update (update s r []) j L1) k L2 := by
  funext i
  by_cases hik : i = k
  · subst i
    simp only [update_apply, if_pos rfl, if_true]
  · by_cases hij : i = j
    · subst i
      simp only [update_apply, if_neg hjk, if_pos rfl, if_true]
    · by_cases hir : i = r
      · subst i
        simp only [update_apply, if_neg hk, if_neg hr, if_pos rfl, if_true]
      · simp only [update_apply, if_neg hik, if_neg hij, if_neg hir, if_true]

def occupied : Test := Option.isSome
def highBit : Test := fun b => b.getD false

def clearReg (r : ℕ) := Prog.loop r occupied (.drop r)

lemma runClear (r : ℕ) (s : Store) :
    Run (clearReg r) s (update s r []) (2 * (s r).length + 1) := by
  generalize hx : s r = x
  induction x generalizing s with
  | nil =>
    have h : update s r [] = s := update_eq_self_iff.mpr hx.symm
    rw [h]
    exact Run.stop (by rw [hx] <;> rfl)
  | cons b x ih =>
    have h := ih (update s r x) (by simp)
    rw [update_idem] at h
    have g := Run.drop r s
    rw [hx, List.tail_cons] at g
    apply Run.mono (Run.more (by rw [hx] <;> rfl) g h)
    simp only [List.length_cons]
    omega

def liftBit (r j : ℕ) := Prog.cond r highBit (.put j true) (.put j false)

lemma runLift (r j : ℕ) (s : Store) (x : Word) (b : Bool) (h : s r = b :: x) :
    Run (liftBit r j) s (update s j (b :: s j)) 2 := by
  cases b
  · exact Run.no (by rw [h] <;> rfl) (.put _ _ _)
  · exact Run.yes (by rw [h] <;> rfl) (.put _ _ _)

def pour (r j : ℕ) :=
  Prog.loop r occupied (.seq (liftBit r j) (.drop r))

lemma runPour (r j : ℕ) (s : Store) (hr : r ≠ j) :
    Run (pour r j) s (update (update s r []) j ((s r).reverse ++ s j))
      (4 * (s r).length + 1) := by
  generalize hx : s r = x
  induction x generalizing s with
  | nil =>
    have h : update s r [] = s := update_eq_self_iff.mpr hx.symm
    simp only [h, List.reverse_nil, List.nil_append, update_eq_self]
    exact Run.stop (by rw [hx] <;> rfl)
  | cons b x ih =>
    let a := update s j (b :: s j)
    have ha : a r = b :: x := (update_of_ne hr _ _).trans hx
    have g := Run.drop r a
    rw [ha, List.tail_cons] at g
    have h := ih (update a r x) (by simp)
    rw [update_idem, update_of_ne hr.symm] at h
    unfold a at h
    rw [update_self, upd_pour_store hr (b :: s j) (x.reverse ++ b :: s j)] at h
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine (Run.more (by rw [hx] <;> rfl) ((runLift r j s x b hx).seq g) h).mono ?_
    rw [List.length_cons]
    omega

def forkBits (r j k : ℕ) :=
  Prog.loop r occupied (.seq (liftBit r j) (.seq (liftBit r k) (.drop r)))

lemma runFork (r j k : ℕ) (s : Store) (hr : r ≠ j) (hk : r ≠ k) (hjk : j ≠ k) :
    Run (forkBits r j k) s
      (update (update (update s r []) j ((s r).reverse ++ s j)) k ((s r).reverse ++ s k))
      (6 * (s r).length + 1) := by
  generalize hx : s r = x
  induction x generalizing s with
  | nil =>
    have h : update s r [] = s := update_eq_self_iff.mpr hx.symm
    simp only [h, List.reverse_nil, List.nil_append, update_eq_self]
    exact Run.stop (by rw [hx] <;> rfl)
  | cons b x ih =>
    let a := update s j (b :: s j)
    let c := update a k (b :: a k)
    have ha : a r = b :: x := (update_of_ne hr _ _).trans hx
    have hc : c r = b :: x := (update_of_ne hk _ _).trans ha
    have hcj : c j = b :: s j := by
      dsimp only [c, a]
      rw [update_of_ne hjk, update_self]
    have hck : c k = b :: s k := by
      dsimp only [c, a]
      rw [update_self, update_of_ne hjk.symm]
    have hstore : ∀ L1 L2 : Word,
        update (update (update c r []) j L1) k L2 =
          update (update (update s r []) j L1) k L2 := by
      intro L1 L2
      funext i
      by_cases hik : i = k
      · subst i
        simp only [update_apply, if_pos rfl, if_true]
      · by_cases hij : i = j
        · subst i
          simp only [update_apply, if_neg hjk, if_pos rfl, if_true]
        · by_cases hir : i = r
          · subst i
            simp only [update_apply, if_neg hk, if_neg hr, if_pos rfl, if_true]
          · simp only [update_apply, if_neg hik, if_neg hij, if_neg hir, if_true]
            dsimp only [c, a]
            simp only [update_apply, if_neg hik, if_neg hij, if_neg hir, if_true]
    have g := Run.drop r c
    rw [hc, List.tail_cons] at g
    have h := ih (update c r x) (by simp)
    rw [update_idem, update_of_ne hr.symm, update_of_ne hk.symm] at h
    rw [hcj, hck] at h
    rw [hstore (x.reverse ++ b :: s j) (x.reverse ++ b :: s k)] at h
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine (Run.more (by rw [hx] <;> rfl)
      ((runLift r j s x b hx).seq ((runLift r k a x b ha).seq g)) h).mono ?_
    rw [List.length_cons]
    omega

def copyReg (r j k : ℕ) := Prog.seq (pour r k) (forkBits k r j)

lemma runCopy (r j k : ℕ) (s : Store) (hr : r ≠ j) (hk : r ≠ k) (hjk : j ≠ k)
    (hj : s j = []) (h : s k = []) :
    Run (copyReg r j k) s (update s j (s r)) (10 * (s r).length + 2) := by
  have u := runPour r k s hk
  rw [h, List.append_nil] at u
  have v := runFork k r j (update (update s r []) k (s r).reverse) hk.symm hjk.symm hr
  simp only [update_self, update_of_ne hk, update_of_ne hjk, update_of_ne hr.symm, hj,
    List.reverse_reverse, List.append_nil, List.length_reverse, update_idem] at v
  have e : update (update (update (update s r []) k []) r (s r)) j (s r) =
      update s j (s r) := by
    rw [update_comm hk, update_idem, update_comm hk.symm, update_eq_self]
    rw [show update s k [] = s from update_eq_self_iff.mpr h.symm]
  rw [e] at v
  exact (u.seq v).mono (by omega)

def replaceReg (r j k : ℕ) :=
  Prog.seq (clearReg j) (.seq (pour r k) (pour k j))

lemma runReplace (r j k : ℕ) (s : Store) (hr : r ≠ j) (hk : r ≠ k) (hjk : j ≠ k)
    (h : s k = []) :
    Run (replaceReg r j k) s (update (update s r []) j (s r))
      (2 * (s j).length + 8 * (s r).length + 3) := by
  have u := runPour r k (update s j []) hk
  simp only [update_of_ne hr, update_of_ne hjk.symm, h, List.append_nil] at u
  have v := runPour k j (update (update (update s j []) r []) k (s r).reverse) hjk.symm
  simp only [update_self, update_of_ne hjk, update_of_ne hr.symm,
    List.reverse_reverse, List.append_nil, List.length_reverse, update_idem] at v
  have z : update (update (update (update s j []) r []) k []) j (s r) =
      update (update s r []) j (s r) := by
    rw [update_comm hr.symm, update_comm hjk, update_idem]
    have w : update (update s r []) k [] = update s r [] :=
      update_eq_self_iff.mpr (by rw [update_of_ne hk.symm, h])
    rw [w]
  rw [z] at v
  exact ((runClear j s).seq (u.seq v)).mono (by omega)

end OrderCount

namespace OrderCount
open Function

structure Ctx (I : Type) where
  n : I → ℕ
  k : ℕ
  mem : I → Store

variable {I J H : Type} {Γ : Ctx I} {Δ : Ctx J} {Θ : Ctx H}

def Ctx.B (Γ : Ctx I) (i : I) := budget (Γ.n i)

def FitsMem (Γ : Ctx I) (i : I) (s : Store) : Prop := ∀ j < Γ.k, s j = Γ.mem i j

def Blank (s : Store) (l : ℕ) : Prop := ∀ j ≥ l, s j = []

lemma FitsMem.set {i s l} (h : FitsMem Γ i s) (hl : Γ.k ≤ l) (w : Word) :
    FitsMem Γ i (update s l w) := by
  intro r hr
  rw [update_of_ne (by omega : r ≠ l)]
  exact h r hr

lemma Blank.set {s l} (h : Blank s l) (w : Word) : Blank (update s l w) (l+1) := by
  intro r hr
  rw [update_of_ne (by omega : r ≠ l)]
  exact h r (by omega)

structure Over (Γ : Ctx I) (Δ : Ctx J) (φ : J → I) : Prop where
  size : ∀ j, Δ.n j = Γ.n (φ j)
  slots : Γ.k ≤ Δ.k
  mem : ∀ j r, r < Γ.k → Δ.mem j r = Γ.mem (φ j) r

variable {φ : J → I} {ψ : H → J}

lemma Over.trans (h : Over Γ Δ φ) (g : Over Δ Θ ψ) :
    Over Γ Θ (fun z => φ (ψ z)) where
  size z := (g.size z).trans (h.size _)
  slots := h.slots.trans g.slots
  mem z i hi := (g.mem z i (hi.trans_le h.slots)).trans (h.mem _ _ hi)

def Ctx.pull (Γ : Ctx I) (φ : J → I) : Ctx J :=
  ⟨fun j => Γ.n (φ j), Γ.k, fun j => Γ.mem (φ j)⟩

lemma overPull (Γ : Ctx I) (φ : J → I) : Over Γ (Γ.pull φ) φ :=
  ⟨fun _ => rfl, le_rfl, fun _ _ _ => rfl⟩

def Tiny (Γ : Ctx I) (f : I → ℕ) := ∃ d : ℕ, ∀ i, f i ≤ Γ.B i ^ d

variable {f g : I → ℕ}

lemma twoB (Γ : Ctx I) (i : I) : 2 ≤ Γ.B i := budget_two _

lemma posB (Γ : Ctx I) (i : I) : 0 < Γ.B i := budget_pos _

lemma Tiny.mono (h : Tiny Γ f) (le : ∀ i, g i ≤ f i) : Tiny Γ g := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, fun i => (le i).trans (hd i)⟩

lemma Tiny.pull (h : Tiny Γ f) (e : Over Γ Δ φ) : Tiny Δ (fun j => f (φ j)) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, fun j => by simpa only [Ctx.B, e.size] using hd (φ j)⟩

lemma Tiny.congr (h : Tiny Γ f) (eq : ∀ i, f i = g i) : Tiny Γ g :=
  h.mono fun i => (eq i).ge

lemma Tiny.const (Γ : Ctx I) (c : ℕ) : Tiny Γ (fun _ => c) := by
  refine ⟨c, fun i => ?_⟩
  exact (Nat.lt_two_pow_self (n := c)).le.trans (Nat.pow_le_pow_left (twoB Γ i) _)

lemma Tiny.base (Γ : Ctx I) : Tiny Γ Γ.B := ⟨1, fun i => by rw [pow_one]⟩

lemma Tiny.input (Γ : Ctx I) : Tiny Γ Γ.n :=
  (Tiny.base Γ).mono fun i => (Nat.le_add_right _ 2).trans (budget_ge _)

lemma Tiny.mul (a : Tiny Γ f) (b : Tiny Γ g) : Tiny Γ (fun i => f i * g i) := by
  obtain ⟨d, hd⟩ := a
  obtain ⟨e, he⟩ := b
  exact ⟨d + e, fun i => by rw [pow_add]; exact Nat.mul_le_mul (hd i) (he i)⟩

lemma Tiny.add (a : Tiny Γ f) (b : Tiny Γ g) : Tiny Γ (fun i => f i + g i) := by
  obtain ⟨d, hd⟩ := a
  obtain ⟨e, he⟩ := b
  refine ⟨d + e + 1, fun i => ?_⟩
  have h := (hd i).trans (Nat.pow_le_pow_right (posB Γ i) (Nat.le_add_right d e))
  have u := (he i).trans (Nat.pow_le_pow_right (posB Γ i) (Nat.le_add_left e d))
  rw [pow_succ]
  exact (by omega : f i + g i ≤ Γ.B i ^ (d + e) * 2).trans
    (Nat.mul_le_mul_left _ (twoB Γ i))

lemma Tiny.pow (a : Tiny Γ f) (e : ℕ) : Tiny Γ (fun i => f i ^ e) := by
  obtain ⟨d, hd⟩ := a
  exact ⟨d*e, fun i => by rw [pow_mul]; exact Nat.pow_le_pow_left (hd i) e⟩

lemma Tiny.size (a : Tiny Γ f) : Tiny Γ (fun i => (f i).size) :=
  a.mono fun _ => Nat.size_le.mpr Nat.lt_two_pow_self

lemma Tiny.bits (a : Tiny Γ (fun i => (f i).size)) :
    Tiny Γ (fun i => (f i).bits.length) :=
  a.congr fun _ => (Nat.size_eq_bits_len _).symm

def Quick (Γ : Ctx I) (x : I → Word) : Prop :=
  ∀ l, Γ.k ≤ l → ∃ (p : Prog) (t : I → ℕ), Tiny Γ t ∧
    ∀ i s, FitsMem Γ i s → Blank s l → Run p s (update s l (x i)) (t i)

def Timed (Γ : Ctx I) (w : I → ℕ) (x : I → Word) : Prop :=
  ∀ l, Γ.k ≤ l → ∃ (p : Prog) (d : ℕ),
    ∀ i s, FitsMem Γ i s → Blank s l → Run p s (update s l (x i)) (w i * Γ.B i ^ d)

variable {x y : I → Word}

lemma Quick.length (h : Quick Γ x) : Tiny Γ (fun i => (x i).length) := by
  obtain ⟨p, t, ht, hp⟩ := h Γ.k le_rfl
  refine ht.mono fun i => ?_
  let s : Store := fun j => if j < Γ.k then Γ.mem i j else []
  have ok : FitsMem Γ i s := fun j hj => if_pos hj
  have free : Blank s Γ.k := fun j hj => if_neg (not_lt.mpr hj)
  have hv := (hp i s ok free).growth Γ.k
  rwa [update_self, free _ le_rfl, List.length_nil, zero_add] at hv

lemma Quick.pull (h : Quick Γ x) (e : Over Γ Δ φ) : Quick Δ (fun j => x (φ j)) := by
  intro l hl
  obtain ⟨p, t, ht, hp⟩ := h l (e.slots.trans hl)
  refine ⟨p, fun j => t (φ j), ht.pull e, ?_⟩
  intro j s ok free
  exact hp (φ j) s (fun r hr => (ok r (hr.trans_le e.slots)).trans (e.mem j r hr)) free

lemma Quick.congr (h : Quick Γ x) (eq : ∀ i, x i = y i) : Quick Γ y :=
  (funext eq : x = y) ▸ h

lemma Quick.nil (Γ : Ctx I) : Quick Γ (fun _ => []) := by
  intro l _
  refine ⟨.idle, _, Tiny.const Γ 1, ?_⟩
  intro i s _ free
  rw [show update s l [] = s from update_eq_self_iff.mpr (free _ le_rfl).symm]
  exact .idle _

lemma Quick.read (Γ : Ctx I) (j : ℕ) (hj : j < Γ.k)
    (small : Tiny Γ (fun i => (Γ.mem i j).length)) :
    Quick Γ (fun i => Γ.mem i j) := by
  intro l hl
  refine ⟨copyReg j l (l+1), _, ((Tiny.const Γ 10).mul small).add (Tiny.const Γ 2), ?_⟩
  intro i s ok free
  simpa only [ok j hj] using
    runCopy j l (l+1) s (by omega) (by omega) (by omega) (free l le_rfl) (free (l+1) (by omega))

lemma Quick.cons (h : Quick Γ x) (b : Bool) : Quick Γ (fun i => b :: x i) := by
  intro l hl
  obtain ⟨p, t, ht, hp⟩ := h l hl
  refine ⟨.seq p (.put l b), _, ht.add (Tiny.const Γ 1), ?_⟩
  intro i s ok free
  have g := Run.put l b (update s l (x i))
  rw [update_self, update_idem] at g
  exact (hp i s ok free).seq g

lemma Quick.const (Γ : Ctx I) (v : Word) : Quick Γ (fun _ => v) := by
  induction v with
  | nil => exact .nil Γ
  | cons b x ih => exact ih.cons b

lemma Quick.tail (h : Quick Γ x) : Quick Γ (fun i => (x i).tail) := by
  intro l hl
  obtain ⟨p, t, ht, hp⟩ := h l hl
  refine ⟨.seq p (.drop l), _, ht.add (Tiny.const Γ 1), ?_⟩
  intro i s ok free
  have g := Run.drop l (update s l (x i))
  rw [update_self, update_idem] at g
  exact (hp i s ok free).seq g

end OrderCount

namespace OrderCount
open Function

variable {I J : Type} {Γ : Ctx I} {Δ : Ctx J} {φ : J → I}
variable {P Q : I → Prop} {x y : I → Word}

def Check (Γ : Ctx I) (P : I → Prop) : Prop :=
  ∃ (x : I → Word) (f : Test), Quick Γ x ∧ ∀ i, f (x i).head? = true ↔ P i

lemma Check.pull (h : Check Γ P) (e : Over Γ Δ φ) : Check Δ (fun j => P (φ j)) := by
  obtain ⟨x, f, hx, hf⟩ := h
  exact ⟨_, f, hx.pull e, fun j => hf (φ j)⟩

lemma Check.congr (h : Check Γ P) (e : ∀ i, P i ↔ Q i) : Check Γ Q := by
  obtain ⟨x, f, hx, hf⟩ := h
  exact ⟨x, f, hx, fun i => (hf i).trans (e i)⟩

lemma Check.neg (h : Check Γ P) : Check Γ (fun i => ¬ P i) := by
  obtain ⟨x, f, hx, hf⟩ := h
  exact ⟨x, fun o => !(f o), hx, fun i => by simp [← hf i]⟩

lemma Check.const (Γ : Ctx I) (p : Prop) : Check Γ (fun _ => p) := by
  classical
  exact ⟨_, fun _ => decide p, Quick.nil Γ, fun _ => decide_eq_true_iff⟩

lemma Quick.nonempty (h : Quick Γ x) : Check Γ (fun i => x i ≠ []) := by
  refine ⟨x, occupied, h, fun i => ?_⟩
  cases hi : x i <;> simp [occupied, hi]

lemma Quick.high (h : Quick Γ x) : Check Γ (fun i => highBit (x i).head? = true) :=
  ⟨x, highBit, h, fun _ => Iff.rfl⟩

lemma Check.branch {z : I → Word} (c : Check Γ P)
    (yes : ∀ {J : Type} {Δ : Ctx J} {φ : J → I}, Over Γ Δ φ →
      (∀ j, P (φ j)) → Quick Δ (fun j => z (φ j)))
    (no : ∀ {J : Type} {Δ : Ctx J} {φ : J → I}, Over Γ Δ φ →
      (∀ j, ¬ P (φ j)) → Quick Δ (fun j => z (φ j))) :
    Quick Γ z := by
  obtain ⟨x, f, hx, hf⟩ := c
  intro l hl
  obtain ⟨p, t, ht, hp⟩ := hx l hl
  let J₁ := {i : I // P i}
  let J₂ := {i : I // ¬ P i}
  have on₁ := yes (overPull Γ (fun u : J₁ => u.val)) (fun u => u.property)
  have on₂ := no (overPull Γ (fun u : J₂ => u.val)) (fun u => u.property)
  obtain ⟨p₁, t₁, ⟨d₁, hd₁⟩, h₁⟩ := on₁ l hl
  obtain ⟨p₂, t₂, ⟨d₂, hd₂⟩, h₂⟩ := on₂ l hl
  have tc := ((Tiny.const Γ 2).mul hx.length).add (Tiny.const Γ 1)
  have tall := ht.add ((Tiny.const Γ 1).add
    (tc.add (((Tiny.base Γ).pow d₁).add ((Tiny.base Γ).pow d₂))))
  refine ⟨.seq p (.cond l f (.seq (clearReg l) p₁) (.seq (clearReg l) p₂)), _, tall, ?_⟩
  intro i s ok free
  have hclear := runClear l (update s l (x i))
  rw [update_self, update_idem, show update s l [] = s from
    update_eq_self_iff.mpr (free _ le_rfl).symm] at hclear
  refine (hp i s ok free).seq ?_
  by_cases h : P i
  · apply Run.yes
    · rw [update_self]
      exact (hf i).mpr h
    · exact hclear.seq ((h₁ ⟨i,h⟩ s ok free).mono
        ((hd₁ ⟨i,h⟩).trans (Nat.le_add_right _ _)))
  · apply Run.no
    · rw [update_self]
      exact Bool.eq_false_iff.mpr (fun h' => h ((hf i).mp h'))
    · exact hclear.seq ((h₂ ⟨i,h⟩ s ok free).mono
        ((hd₂ ⟨i,h⟩).trans (Nat.le_add_left _ _)))

lemma Check.iteW [DecidablePred P] (c : Check Γ P) (a : Quick Γ x) (b : Quick Γ y) :
    Quick Γ (fun i => if P i then x i else y i) := by
  apply c.branch
  · intro J Δ φ e h
    exact (a.pull e).congr fun j => (if_pos (h j)).symm
  · intro J Δ φ e h
    exact (b.pull e).congr fun j => (if_neg (h j)).symm

lemma Check.and (c : Check Γ P) (d : Check Γ Q) : Check Γ (fun i => P i ∧ Q i) := by
  classical
  obtain ⟨x, f, hx, hf⟩ := d
  have g : Check Γ (fun i => f (x i).head? = true) := ⟨x, f, hx, fun _ => Iff.rfl⟩
  have b := c.iteW (g.iteW (Quick.const Γ [true]) (Quick.nil Γ)) (Quick.nil Γ)
  apply b.nonempty.congr
  intro i
  by_cases h : P i <;> by_cases u : f (x i).head? = true <;> simp [h, u, ← hf i]

lemma Check.or (c : Check Γ P) (d : Check Γ Q) : Check Γ (fun i => P i ∨ Q i) :=
  (c.neg.and d.neg).neg.congr fun _ => by tauto

lemma Check.imp (c : Check Γ P) (d : Check Γ Q) : Check Γ (fun i => P i → Q i) :=
  (c.neg.or d).congr fun _ => by tauto

lemma Check.iff (c : Check Γ P) (d : Check Γ Q) : Check Γ (fun i => P i ↔ Q i) :=
  ((c.imp d).and (d.imp c)).congr fun _ => by tauto

lemma Quick.prepend (q : Quick Γ x) (b : I → Bool)
    (hb : Check Γ (fun i => b i = true)) : Quick Γ (fun i => b i :: x i) := by
  apply (hb.iteW (q.cons true) (q.cons false)).congr
  intro i
  cases b i <;> rfl

end OrderCount

namespace OrderCount
open Function

def pairMem (s : Store) (r : ℕ) (x y : Word) := update (update s r x) (r+1) y

@[simp] lemma pair0 (s r x y) : pairMem s r x y r = x := by
  simp [pairMem, update_apply]

@[simp] lemma pair1 (s r x y) : pairMem s r x y (r+1) = y := by
  simp [pairMem]

lemma pairOld {s : Store} {r j : ℕ} {x y : Word} (h : j < r) :
    pairMem s r x y j = s j := by
  simp only [pairMem, update_apply, if_neg (by omega : j ≠ r+1), if_neg h.ne]

lemma pairFree {s : Store} {r : ℕ} {x y : Word} (h : Blank s r) :
    Blank (pairMem s r x y) (r+2) := (h.set x).set y

def advance (r : ℕ) (p q : Prog) :=
  Prog.seq p (.seq q (.seq (replaceReg (r+2) r (r+4)) (replaceReg (r+3) (r+1) (r+4))))

set_option maxHeartbeats 800000 in
lemma runAdvance {p q : Prog} {s : Store} {r a b : ℕ} {x y u v : Word}
    (free : Blank s r)
    (h : Run p (pairMem s r x y) (update (pairMem s r x y) (r+2) u) a)
    (g : Run q (update (pairMem s r x y) (r+2) u)
      (pairMem (pairMem s r x y) (r+2) u v) b) :
    Run (advance r p q) (pairMem s r x y) (pairMem s r u v)
      (a + b + 2 * x.length + 8 * u.length + 2 * y.length + 8 * v.length + 6) := by
  let c := pairMem (pairMem s r x y) (r+2) u v
  have hc : c (r+4) = [] :=
    pairFree (x := u) (y := v) (pairFree (x := x) (y := y) free) _ le_rfl
  have hx : c r = x := by
    unfold c
    rw [pairOld (by omega : r < r+2), pair0]
  have hy : c (r+1) = y := by
    unfold c
    rw [pairOld (by omega : r+1 < r+2), pair1]
  have hu : c (r+2) = u := pair0 _ _ _ _
  have hv : c (r+3) = v := pair1 _ _ _ _
  have f := runReplace (r+2) r (r+4) c (by omega) (by omega) (by omega) hc
  rw [hx, hu] at f
  let c' := update (update c (r+2) []) r u
  have hc' : c' (r+4) = [] := by
    unfold c'
    rw [update_of_ne (by omega : r+4 ≠ r), update_of_ne (by omega : r+4 ≠ r+2), hc]
  have hy' : c' (r+1) = y := by
    unfold c'
    rw [update_of_ne (by omega : r+1 ≠ r), update_of_ne (by omega : r+1 ≠ r+2), hy]
  have hv' : c' (r+3) = v := by
    unfold c'
    rw [update_of_ne (by omega : r+3 ≠ r), update_of_ne (by omega : r+3 ≠ r+2), hv]
  have d := runReplace (r+3) (r+1) (r+4) c' (by omega) (by omega) (by omega) hc'
  rw [hy', hv'] at d
  have e : update (update c' (r+3) []) (r+1) v = pairMem s r u v := by
    funext i
    by_cases e0 : i = r
    · subst i
      unfold c'
      rw [update_of_ne (by omega : r ≠ r+1), update_of_ne (by omega : r ≠ r+3),
        update_self, pair0]
    by_cases e1 : i = r+1
    · subst i
      rw [update_self, pair1]
    by_cases e2 : i = r+2
    · subst i
      simp only [c', pairMem, update_of_ne (by omega : r+2 ≠ r+1),
        update_of_ne (by omega : r+2 ≠ r+3), update_of_ne (by omega : r+2 ≠ r),
        update_self, free (r+2) (by omega)]
    by_cases e3 : i = r+3
    · subst i
      simp only [pairMem, update_of_ne (by omega : r+3 ≠ r+1),
        update_self, update_of_ne (by omega : r+3 ≠ r), free (r+3) (by omega)]
    simp only [c', c, pairMem, update_apply, if_neg e0, if_neg e1, if_neg e2, if_neg e3]
  rw [e] at d
  exact (h.seq (g.seq (f.seq d))).mono (by omega)

lemma runTrajectory {r : ℕ} {f : Test} {p : Prog} {s : ℕ → Store} {N c : ℕ}
    (halt : f (s N r).head? = false)
    (next : ∀ j < N, f (s j r).head? = true ∧ Run p (s j) (s (j+1)) c) :
    Run (.loop r f p) (s 0) (s N) (N * (1+c) + 1) := by
  suffices ∀ t j, j+t=N → Run (.loop r f p) (s j) (s N) (t * (1+c) + 1) from
    this N 0 (by omega)
  intro t
  induction t with
  | zero =>
    intro j hj
    rw [Nat.add_zero] at hj
    subst j
    simpa using (Run.stop (p := p) (r := r) (s := s N) (f := f) halt)
  | succ t ih =>
    intro j hj
    obtain ⟨h, g⟩ := next j (by omega)
    apply (Run.more h g (ih (j+1) (by omega))).mono
    rw [Nat.succ_mul]
    omega

lemma runFinish {s : Store} {r : ℕ} {x y : Word} (h : Blank s r) :
    Run (replaceReg (r+1) r (r+2)) (pairMem s r x y) (update s r y)
      (2 * x.length + 8 * y.length + 3) := by
  have g := runReplace (r+1) r (r+2) (pairMem s r x y) (by omega) (by omega)
    (by omega) (pairFree h _ le_rfl)
  rw [pair0, pair1] at g
  unfold pairMem at g
  rw [update_idem, update_comm (by omega : r+1 ≠ r), update_idem] at g
  have e : update (update s r y) (r+1) [] = update s r y :=
    update_eq_self_iff.mpr (by rw [update_of_ne (by omega : r+1 ≠ r), h (r+1) (by omega)])
  rwa [e] at g

variable {I : Type} {Γ : Ctx I}

def Within (Γ : Ctx I) (N : I → ℕ) (z : I → Word) : Prop :=
  ∀ l, Γ.k ≤ l → ∃ (p : Prog) (t : I → ℕ), Tiny Γ t ∧
    ∀ i s, FitsMem Γ i s → Blank s l → Run p s (update s l (z i)) ((N i + 1) * t i)

lemma Within.quick {N z} (h : Within Γ N z) (hN : Tiny Γ N) : Quick Γ z := by
  intro l hl
  obtain ⟨p, t, ht, u⟩ := h l hl
  exact ⟨p, _, (hN.add (Tiny.const Γ 1)).mul ht, u⟩

lemma Within.timed {N z} (h : Within Γ N z) {W U : I → ℕ}
    (small : Tiny Γ U) (le : ∀ i, N i + 1 ≤ W i * U i) : Timed Γ W z := by
  intro l hl
  obtain ⟨p, t, ht, u⟩ := h l hl
  obtain ⟨d, hd⟩ := small.mul ht
  refine ⟨p, d, fun i s ok free => (u i s ok free).mono ?_⟩
  refine (Nat.mul_le_mul_right _ (le i)).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (hd i)

def ShortPath (Γ : Ctx I) (N : I → ℕ) (x : I → ℕ → Word) :=
  ∃ L : I → ℕ, Tiny Γ L ∧ ∀ i j, j ≤ N i → (x i j).length ≤ L i

def StepOK (Γ : Ctx I) (N : I → ℕ) (x y z : I → ℕ → Word) :=
  ∀ {J : Type} {Δ : Ctx J} {φ : J → I} (a : J → ℕ), Over Γ Δ φ →
    (∀ j, a j < N (φ j)) →
    Quick Δ (fun j => x (φ j) (a j)) → Quick Δ (fun j => y (φ j) (a j)) →
    Quick Δ (fun j => z (φ j) (a j + 1))

structure Tick (Γ : Ctx I) (N : I → ℕ) where
  i : I
  j : ℕ
  s : Store
  lt : j < N i
  ok : FitsMem Γ i s

set_option maxHeartbeats 1500000 in
lemma loopWithin {N : I → ℕ} (x y : I → ℕ → Word) (f : Test)
    (ix : Quick Γ (fun i => x i 0)) (iy : Quick Γ (fun i => y i 0))
    (sx : ShortPath Γ N x) (sy : ShortPath Γ N y)
    (endCond : ∀ i, f (x i (N i)).head? = false)
    (go : ∀ i j, j < N i → f (x i j).head? = true)
    (ax : StepOK Γ N x y x) (ay : StepOK Γ N x y y) :
    Within Γ N (fun i => y i (N i)) := by
  intro l hl
  obtain ⟨L, hL, hx⟩ := sx
  obtain ⟨M, hM, hy⟩ := sy
  obtain ⟨u, a, ha, hu⟩ := ix l hl
  obtain ⟨v, b, hb, hv⟩ := iy (l+1) (by omega)
  let D : Ctx (Tick Γ N) :=
    ⟨fun z => Γ.n z.i, l+2, fun z => pairMem z.s l (x z.i z.j) (y z.i z.j)⟩
  have e : Over Γ D Tick.i := by
    refine ⟨fun _ => rfl, by change Γ.k ≤ l+2; omega, ?_⟩
    intro z r hr
    exact (pairOld (s := z.s) (x := x z.i z.j) (y := y z.i z.j)
      (hr.trans_le hl)).trans (z.ok r hr)
  have rx : Quick D (fun z => x z.i z.j) := by
    have h : Tiny D (fun z => (D.mem z l).length) := by
      apply (hL.pull e).mono
      intro z
      simpa only [D, pair0] using hx z.i z.j z.lt.le
    exact (Quick.read D l (by change l < l+2; omega) h).congr fun z => pair0 _ _ _ _
  have ry : Quick D (fun z => y z.i z.j) := by
    have h : Tiny D (fun z => (D.mem z (l+1)).length) := by
      apply (hM.pull e).mono
      intro z
      simpa only [D, pair1] using hy z.i z.j z.lt.le
    exact (Quick.read D (l+1) (by change l+1 < l+2; omega) h).congr fun z => pair1 _ _ _ _
  obtain ⟨p, t, ⟨d, hd⟩, hp⟩ := ax Tick.j e Tick.lt rx ry (l+2) le_rfl
  obtain ⟨q, w, ⟨g, hg⟩, hq⟩ := ay Tick.j e Tick.lt rx ry (l+3) (Nat.le_succ _)
  let cost := fun i => Γ.B i ^ d + Γ.B i ^ g + 10 * L i + 10 * M i + 6
  have costT : Tiny Γ cost := (((((Tiny.base Γ).pow d).add ((Tiny.base Γ).pow g)).add
    ((Tiny.const Γ 10).mul hL)).add ((Tiny.const Γ 10).mul hM)).add (Tiny.const Γ 6)
  have finT := (((Tiny.const Γ 2).mul hL).add ((Tiny.const Γ 8).mul hM)).add (Tiny.const Γ 3)
  let full := fun i => a i + b i + (1 + cost i) + 1 + (2 * L i + 8 * M i + 3)
  have ft : Tiny Γ full := ((((ha.add hb).add ((Tiny.const Γ 1).add costT)).add
    (Tiny.const Γ 1))).add finT
  refine ⟨.seq u (.seq v (.seq (.loop l f (advance l p q))
    (replaceReg (l+1) l (l+2)))), full, ft, ?_⟩
  intro i s ok free
  let st := fun j => pairMem s l (x i j) (y i j)
  have hn : ∀ j < N i, f (st j l).head? = true ∧
      Run (advance l p q) (st j) (st (j+1)) (cost i) := by
    intro j hj
    refine ⟨by simpa only [st, pair0] using go i j hj, ?_⟩
    let z : Tick Γ N := ⟨i, j, s, hj, ok⟩
    have hm : FitsMem D z (st j) := fun _ _ => rfl
    have hu' := hp z (st j) hm (pairFree free)
    have hv' := hq z (update (st j) (l+2) (x i (j+1))) (hm.set le_rfl (x i (j+1)))
      ((pairFree (x := x i j) (y := y i j) free).set (x i (j+1)))
    apply (runAdvance free hu' hv').mono
    have h1 : t z ≤ Γ.B i ^ d := hd z
    have h2 : w z ≤ Γ.B i ^ g := hg z
    change t z + w z + 2 * (x i j).length + 8 * (x i (j+1)).length +
      2 * (y i j).length + 8 * (y i (j+1)).length + 6 ≤ cost i
    unfold cost
    have := hx i j hj.le
    have := hx i (j+1) hj
    have := hy i j hj.le
    have := hy i (j+1) hj
    omega
  have endTest : f (st (N i) l).head? = false := by
    simpa only [st, pair0] using endCond i
  have hlp := runTrajectory endTest hn
  have he := runFinish (x := x i (N i)) (y := y i (N i)) free
  have hv' := hv i (update s l (x i 0)) (ok.set hl (x i 0)) (free.set (x i 0))
  apply ((hu i s ok free).seq (hv'.seq (hlp.seq he))).mono
  have hle : 1 + cost i ≤ full i := by unfold full; omega
  have hmul := Nat.mul_le_mul_left (N i) hle
  rw [Nat.add_mul, one_mul]
  have he1 := hx i (N i) le_rfl
  have he2 := hy i (N i) le_rfl
  unfold full at *
  omega

end OrderCount

namespace OrderCount

variable {I : Type} {Γ : Ctx I} {x y : I → Word}

def digit (w : Word) (i : ℕ) := highBit (w.drop i).head?

lemma digit_eq {w : Word} {i : ℕ} (h : i < w.length) : digit w i = w[i] := by
  unfold digit
  rw [List.drop_eq_getElem_cons h] <;> rfl

lemma drop_cons {w : Word} {i : ℕ} (h : i < w.length) :
    w.drop i = digit w i :: w.drop (i+1) := by
  rw [digit_eq h]
  exact (List.getElem_cons_drop h).symm

lemma take_one {w : Word} {i : ℕ} (h : i < w.length) :
    w.take (i+1) = w.take i ++ [digit w i] := by
  rw [digit_eq h, List.take_succ_eq_append_getElem h]

lemma dropShort (h : Quick Γ x) (N : I → ℕ) :
    ShortPath Γ N (fun i j => (x i).drop j) :=
  ⟨_, h.length, fun _ _ _ => by rw [List.length_drop]; omega⟩

lemma Quick.walk (h : Quick Γ x) (z : I → ℕ → Word)
    (start : Quick Γ (fun i => z i 0))
    (space : ShortPath Γ (fun i => (x i).length) z)
    (step : ∀ {J : Type} {Δ : Ctx J} {φ : J → I} (a : J → ℕ), Over Γ Δ φ →
      (∀ j, a j < (x (φ j)).length) →
      Check Δ (fun j => digit (x (φ j)) (a j) = true) →
      Quick Δ (fun j => z (φ j) (a j)) → Quick Δ (fun j => z (φ j) (a j+1))) :
    Quick Γ (fun i => z i (x i).length) := by
  refine (loopWithin (N := fun i => (x i).length)
    (fun i j => (x i).drop j) z occupied ?_ start (dropShort h _) space ?_ ?_ ?_ ?_).quick h.length
  · simpa only [List.drop_zero] using h
  · intro i
    simp [occupied]
  · intro i j hj
    rw [drop_cons hj] <;> rfl
  · intro J Δ φ a e ha hx hy
    exact hx.tail.congr fun _ => List.tail_drop
  · intro J Δ φ a e ha hx hy
    exact step a e ha hx.high hy

lemma Quick.rev (h : Quick Γ x) : Quick Γ (fun i => (x i).reverse) := by
  have g := h.walk (fun i j => ((x i).take j).reverse)
    (by simpa only [List.take_zero, List.reverse_nil] using Quick.nil Γ)
    ⟨_, h.length, fun i j _ => by rw [List.length_reverse, List.length_take]; omega⟩
    (by
      intro J Δ φ a e ha hb q
      apply (q.prepend (fun j => digit (x (φ j)) (a j)) hb).congr
      intro j
      rw [take_one (ha j), List.reverse_append] <;> rfl)
  simpa only [List.take_length] using g

lemma Quick.append (h : Quick Γ x) (g : Quick Γ y) : Quick Γ (fun i => x i ++ y i) := by
  have b := h.rev.walk (fun i j => ((x i).reverse.take j).reverse ++ y i)
    (by simpa only [List.take_zero, List.reverse_nil, List.nil_append] using g)
    ⟨_, h.length.add g.length, fun i j _ => by
      simp only [List.length_append, List.length_reverse, List.length_take]
      omega⟩
    (by
      intro J Δ φ a e ha hb q
      apply (q.prepend (fun j => digit (x (φ j)).reverse (a j)) hb).congr
      intro j
      rw [take_one (ha j), List.reverse_append] <;> rfl)
  simpa only [List.take_length, List.reverse_reverse] using b

end OrderCount

namespace OrderCount

def marks (n : ℕ) : Word := List.replicate n true
@[simp] lemma mlen (n : ℕ) : (marks n).length = n := List.length_replicate
@[simp] lemma mz : marks 0 = [] := rfl
@[simp] lemma ms (n : ℕ) : marks (n+1) = true :: marks n := rfl

def Uni {I : Type} (Γ : Ctx I) (n : I → ℕ) := Quick Γ (fun i => marks (n i))
def Bin {I : Type} (Γ : Ctx I) (n : I → ℕ) := Quick Γ (fun i => (n i).bits)

variable {I J : Type} {Γ : Ctx I} {Δ : Ctx J} {φ : J → I}
variable {x : I → Word} {m n : I → ℕ}

lemma Uni.raw (h : Uni Γ n) : Quick Γ (fun i => marks (n i)) := h
lemma Bin.raw (h : Bin Γ n) : Quick Γ (fun i => (n i).bits) := h

lemma Uni.tiny (h : Uni Γ n) : Tiny Γ n := h.raw.length.congr fun _ => mlen _
lemma Bin.tiny (h : Bin Γ n) : Tiny Γ (fun i => (n i).size) :=
  h.raw.length.congr fun _ => Nat.size_eq_bits_len _

lemma Uni.pull (h : Uni Γ n) (e : Over Γ Δ φ) : Uni Δ (fun j => n (φ j)) := h.raw.pull e
lemma Bin.pull (h : Bin Γ n) (e : Over Γ Δ φ) : Bin Δ (fun j => n (φ j)) := h.raw.pull e
lemma Uni.const (Γ : Ctx I) (n : ℕ) : Uni Γ (fun _ => n) := Quick.const Γ _
lemma Bin.const (Γ : Ctx I) (n : ℕ) : Bin Γ (fun _ => n) := Quick.const Γ _

lemma Uni.congr (h : Uni Γ m) (eq : ∀ i, m i = n i) : Uni Γ n := (funext eq : m = n) ▸ h
lemma Bin.congr (h : Bin Γ m) (eq : ∀ i, m i = n i) : Bin Γ n := (funext eq : m = n) ▸ h

lemma Check.uni {P : I → Prop} [DecidablePred P] (c : Check Γ P) (a : Uni Γ m) (b : Uni Γ n) :
    Uni Γ (fun i => if P i then m i else n i) := by
  unfold Uni
  apply (c.iteW a.raw b.raw).congr
  intro i
  by_cases h : P i <;> simp [h]

lemma Check.bin {P : I → Prop} [DecidablePred P] (c : Check Γ P) (a : Bin Γ m) (b : Bin Γ n) :
    Bin Γ (fun i => if P i then m i else n i) := by
  unfold Bin
  apply (c.iteW a.raw b.raw).congr
  intro i
  by_cases h : P i <;> simp [h]

lemma Uni.succ (h : Uni Γ n) : Uni Γ (fun i => n i + 1) := h.raw.cons true

lemma Uni.add (a : Uni Γ m) (b : Uni Γ n) : Uni Γ (fun i => m i + n i) :=
  (a.raw.append b.raw).congr fun _ => (List.replicate_add _ _ _).symm

lemma Quick.unaryLen (h : Quick Γ x) : Uni Γ (fun i => (x i).length) := by
  unfold Uni
  refine h.walk (fun _ j => marks j) (Quick.nil Γ)
    ⟨_, h.length, fun _ _ hj => by rwa [mlen]⟩ ?_
  intro J Δ φ a e ha hb q
  exact q.cons true

lemma Bin.width (h : Bin Γ n) : Uni Γ (fun i => (n i).size) :=
  h.raw.unaryLen.congr fun _ => Nat.size_eq_bits_len _

lemma Quick.truncate (h : Quick Γ x) (u : Uni Γ n) :
    Quick Γ (fun i => (x i).drop (n i)) := by
  have g := u.raw.walk (fun i j => (x i).drop j) (by simpa using h)
    (dropShort h _) (by
      intro J Δ φ a e ha hb q
      exact q.tail.congr fun _ => List.tail_drop)
  simpa only [mlen] using g

lemma Uni.sub (a : Uni Γ m) (b : Uni Γ n) : Uni Γ (fun i => m i - n i) := by
  unfold Uni
  apply (a.raw.truncate b).congr
  intro i
  simp only [marks, List.drop_replicate]

lemma Uni.descend (h : Uni Γ n) (z : I → ℕ → Word)
    (start : Quick Γ (fun i => z i (n i))) (space : ShortPath Γ n z)
    (step : ∀ {J : Type} {Δ : Ctx J} {φ : J → I} (a : J → ℕ), Over Γ Δ φ →
      (∀ j, a j < n (φ j)) → Uni Δ a →
      Quick Δ (fun j => z (φ j) (a j + 1)) → Quick Δ (fun j => z (φ j) (a j))) :
    Quick Γ (fun i => z i 0) := by
  let r := fun i j => n i - j
  let X := fun i j => marks (r i j)
  let Y := fun i j => z i (r i j)
  have sX : ShortPath Γ n X := ⟨_, h.tiny, fun i j _ => by
    rw [show X i j = marks (n i - j) from rfl, mlen]; omega⟩
  obtain ⟨B, hB, hb⟩ := space
  have sY : ShortPath Γ n Y := ⟨_, hB, fun i j _ => hb i _ (Nat.sub_le _ _)⟩
  have g : Within Γ n (fun i => Y i (n i)) := by
    refine loopWithin X Y occupied h.raw start sX sY ?_ ?_ ?_ ?_
    · intro i
      simp [X, r, occupied]
    · intro i j hj
      unfold X r
      rw [show n i - j = n i - (j+1) + 1 by omega] <;> rfl
    · intro J Δ φ a e ha q w
      apply q.tail.congr
      intro j
      unfold X r
      rw [show n (φ j) - a j = n (φ j) - (a j+1) + 1 by have := ha j; omega] <;> rfl
    · intro J Δ φ a e ha q w
      let b := fun j => r (φ j) (a j+1)
      have eq : ∀ j, r (φ j) (a j) = b j + 1 := by
        intro j
        have := ha j
        unfold b r
        omega
      have qb : Uni Δ b := by
        unfold Uni
        apply q.tail.congr
        intro j
        rw [show X (φ j) (a j) = marks (r (φ j) (a j)) from rfl, eq] <;> rfl
      refine step b e (fun j => by unfold b r; have := ha j; omega) qb ?_
      exact w.congr fun j => congrArg (z (φ j)) (eq j)
  simpa only [Y, r, Nat.sub_self] using g.quick h.tiny

lemma Uni.ascend (h : Uni Γ n) (z : I → ℕ → Word)
    (start : Quick Γ (fun i => z i 0)) (space : ShortPath Γ n z)
    (step : ∀ {J : Type} {Δ : Ctx J} {φ : J → I} (a : J → ℕ), Over Γ Δ φ →
      (∀ j, a j < n (φ j)) → Uni Δ a →
      Quick Δ (fun j => z (φ j) (a j)) → Quick Δ (fun j => z (φ j) (a j+1))) :
    Quick Γ (fun i => z i (n i)) := by
  obtain ⟨L, hL, hl⟩ := space
  refine h.descend (fun i j => z i (n i - j)) ?_
    ⟨L, hL, fun i j _ => hl i _ (Nat.sub_le _ _)⟩ ?_
  · simpa using start
  intro J Δ φ a e ha u q
  have g := step (fun j => n (φ j) - (a j+1)) e
    (fun j => by have := ha j; omega) ((h.pull e).sub u.succ) q
  exact g.congr fun j => congrArg (z (φ j)) (by have := ha j; omega)

lemma Uni.mul (a : Uni Γ m) (b : Uni Γ n) : Uni Γ (fun i => m i * n i) := by
  unfold Uni
  refine a.ascend (fun i j => marks (j * n i))
    (by simpa using Quick.nil Γ) ⟨_, a.tiny.mul b.tiny, ?_⟩ ?_
  · intro i j hj
    rw [mlen]
    exact Nat.mul_le_mul_right _ hj
  · intro J Δ φ t e ht u q
    have r : Uni Δ (fun j => t j * n (φ j)) := q
    exact (r.add (b.pull e)).congr fun j => (Nat.succ_mul _ _).symm

lemma Uni.pos (h : Uni Γ m) : Check Γ (fun i => 0 < m i) := by
  apply h.raw.nonempty.congr
  intro i
  cases m i <;> simp

lemma Uni.lt (h : Uni Γ m) (g : Uni Γ n) : Check Γ (fun i => m i < n i) :=
  (g.sub h).pos.congr fun _ => by omega

lemma Uni.le (h : Uni Γ m) (g : Uni Γ n) : Check Γ (fun i => m i ≤ n i) :=
  (g.lt h).neg.congr fun _ => by omega

lemma Uni.eq (h : Uni Γ m) (g : Uni Γ n) : Check Γ (fun i => m i = n i) :=
  ((h.le g).and (g.le h)).congr fun _ => le_antisymm_iff.symm

end OrderCount

namespace OrderCount

def top (n j : ℕ) := n / 2 ^ j

@[simp] lemma top_zero (n : ℕ) : top n 0 = n := by simp [top]
lemma top_le (n j : ℕ) : top n j ≤ n := Nat.div_le_self _ _
lemma top_step (n j : ℕ) : top n (j+1) = top n j / 2 := by
  simp only [top, pow_succ, Nat.div_div_eq_div_mul]
lemma top_end {n j : ℕ} (h : n.size ≤ j) : top n j = 0 :=
  Nat.div_eq_of_lt (Nat.size_le.mp h)
lemma top_bits (n j : ℕ) : (top n j).bits = n.bits.drop j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [top_step, ← Nat.div2_val, Nat.div2_bits_eq_tail, ih, List.tail_drop]
lemma top_bit (n j : ℕ) : (top n j).testBit 0 = n.testBit j := by
  rw [top, Nat.testBit_div_two_pow, zero_add]
lemma top_rec (n j : ℕ) : top n j = 2 * top n (j+1) + (n.testBit j).toNat := by
  rw [top_step, ← top_bit n j, Nat.testBit_zero]
  generalize top n j = m
  by_cases h : m % 2 = 1
  · rw [decide_eq_true h, Bool.toNat_true]
    omega
  · rw [decide_eq_false h, Bool.toNat_false]
    omega

lemma size_add (m n : ℕ) : (m+n).size ≤ m.size + n.size + 1 := by
  apply Nat.size_le.mpr
  have h := (Nat.lt_size_self m).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right m.size n.size))
  have g := (Nat.lt_size_self n).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left n.size m.size))
  rw [pow_succ]
  omega

lemma size_mul (m n : ℕ) : (m*n).size ≤ m.size + n.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

lemma size_pow (m n : ℕ) : (m ^ n).size ≤ 1 + n * m.size := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (size_mul _ _).trans (by omega)

lemma hi_eq (n : ℕ) : highBit n.bits.head? = n.testBit 0 := by
  rw [Nat.testBit_eq_inth, List.getI_zero_eq_headI]
  cases n.bits <;> rfl

variable {I J : Type} {Γ : Ctx I} {Δ : Ctx J} {φ : J → I}
variable {m n : I → ℕ}

lemma Bin.shr (h : Bin Γ m) (a : Uni Γ n) : Bin Γ (fun i => top (m i) (n i)) :=
  (h.raw.truncate a).congr fun _ => (top_bits _ _).symm

lemma Bin.test (h : Bin Γ m) (a : Uni Γ n) :
    Check Γ (fun i => (m i).testBit (n i) = true) :=
  (h.shr a).raw.high.congr fun _ => by rw [hi_eq, top_bit]

lemma Bin.dbl (h : Bin Γ m) : Bin Γ (fun i => 2 * m i) := by
  unfold Bin
  apply (h.raw.nonempty.iteW (h.raw.cons false) (Quick.nil Γ)).congr
  intro i
  by_cases he : m i = 0
  · simp [he]
  · have hne : (m i).bits ≠ [] := by
      intro hnil
      have := Nat.size_eq_bits_len (m i)
      rw [hnil, List.length_nil, eq_comm, Nat.size_eq_zero] at this
      contradiction
    rw [if_pos hne, Nat.bit0_bits _ he]

lemma Bin.odd (h : Bin Γ m) : Bin Γ (fun i => 2*m i + 1) :=
  (h.raw.cons true).congr fun _ => (Nat.bit1_bits _).symm

lemma Uni.downBin (h : Uni Γ n) (z : I → ℕ → ℕ)
    (start : Bin Γ (fun i => z i (n i)))
    {L : I → ℕ} (small : Tiny Γ L) (cap : ∀ i j, j ≤ n i → (z i j).size ≤ L i)
    (step : ∀ {J : Type} {Δ : Ctx J} {φ : J → I} (a : J → ℕ), Over Γ Δ φ →
      (∀ j, a j < n (φ j)) → Uni Δ a →
      Bin Δ (fun j => z (φ j) (a j+1)) → Bin Δ (fun j => z (φ j) (a j))) :
    Bin Γ (fun i => z i 0) := by
  unfold Bin
  refine h.descend (fun i j => (z i j).bits) start.raw ⟨L, small, ?_⟩ ?_
  · intro i j hj
    rw [Nat.size_eq_bits_len]
    exact cap i j hj
  · intro J Δ φ a e ha u q
    exact step a e ha u q

lemma Uni.upBin (h : Uni Γ n) (z : I → ℕ → ℕ)
    (start : Bin Γ (fun i => z i 0))
    {L : I → ℕ} (small : Tiny Γ L) (cap : ∀ i j, j ≤ n i → (z i j).size ≤ L i)
    (step : ∀ {J : Type} {Δ : Ctx J} {φ : J → I} (a : J → ℕ), Over Γ Δ φ →
      (∀ j, a j < n (φ j)) → Uni Δ a →
      Bin Δ (fun j => z (φ j) (a j)) → Bin Δ (fun j => z (φ j) (a j+1))) :
    Bin Γ (fun i => z i (n i)) := by
  unfold Bin
  refine h.ascend (fun i j => (z i j).bits) start.raw ⟨L, small, ?_⟩ ?_
  · intro i j hj
    rw [Nat.size_eq_bits_len]
    exact cap i j hj
  · intro J Δ φ a e ha u q
    exact step a e ha u q

lemma Bin.unary (h : Bin Γ n) (hn : Tiny Γ n) : Uni Γ n := by
  have u : Quick Γ (fun i => marks (top (n i) 0)) := by
    refine h.width.descend (fun i j => marks (top (n i) j))
      (by simpa only [top_end le_rfl, mz] using Quick.nil Γ)
      ⟨_, hn, fun _ _ _ => by rw [mlen]; exact top_le _ _⟩ ?_
    intro J Δ φ a e ha b q
    have v : Uni Δ (fun j => top (n (φ j)) (a j+1)) := q
    have r := v.add v
    have c := (h.pull e).test b
    refine (c.uni r.succ r).congr ?_
    intro j
    rw [top_rec (n (φ j)) (a j)]
    cases (n (φ j)).testBit (a j) <;> simp <;> omega
  unfold Uni
  simpa only [top_zero] using u

lemma Bin.succ (h : Bin Γ n) : Bin Γ (fun i => n i + 1) := by
  have g := h.width.downBin (fun i j => top (n i) j + 1)
    (by simpa only [top_end le_rfl, zero_add] using Bin.const Γ 1)
    ((h.tiny.add (Tiny.const Γ 1)).add (Tiny.const Γ 1))
    (by
      intro i j hj
      have ht := Nat.size_le_size (top_le (n i) j)
      have hs := size_add (top (n i) j) 1
      rw [Nat.size_one] at hs
      omega)
    (by
      intro J Δ φ a e ha b q
      have c := (h.pull e).test b
      refine (c.bin q.dbl ((h.pull e).shr b.succ).odd).congr ?_
      intro j
      rw [top_rec (n (φ j)) (a j)]
      cases (n (φ j)).testBit (a j) <;> simp <;> omega)
  simpa only [top_zero] using g

lemma Uni.binary (h : Uni Γ n) : Bin Γ n := by
  refine h.upBin (fun _ j => j) (Bin.const Γ 0) h.tiny.size ?_ ?_
  · exact fun _ _ hj => Nat.size_le_size hj
  · intro J Δ φ a e ha b q
    exact q.succ

lemma Bin.addFlag (h : Bin Γ m) {b : I → Bool} (c : Check Γ (fun i => b i = true)) :
    Bin Γ (fun i => m i + (b i).toNat) := by
  refine (c.bin h.succ h).congr ?_
  intro i
  cases b i <;> simp

lemma Bin.add (h : Bin Γ m) (g : Bin Γ n) : Bin Γ (fun i => m i + n i) := by
  have u := (h.width.add g.width).downBin (fun i j => top (m i) j + top (n i) j)
    (by
      apply (Bin.const Γ 0).congr
      intro i
      rw [top_end (Nat.le_add_right _ _), top_end (Nat.le_add_left _ _), zero_add])
    ((h.tiny.add g.tiny).add (Tiny.const Γ 1))
    (by
      intro i j _
      exact (Nat.size_le_size (Nat.add_le_add (top_le _ _) (top_le _ _))).trans (size_add _ _))
    (by
      intro J Δ φ a e ha b q
      refine ((q.dbl.addFlag ((h.pull e).test b)).addFlag ((g.pull e).test b)).congr ?_
      intro j
      conv_rhs => rw [top_rec (m (φ j)) (a j), top_rec (n (φ j)) (a j)]
      ring)
  simpa only [top_zero] using u

lemma Bin.mul (h : Bin Γ m) (g : Bin Γ n) : Bin Γ (fun i => m i * n i) := by
  have u := h.width.downBin (fun i j => top (m i) j * n i)
    (by simpa only [top_end le_rfl, zero_mul] using Bin.const Γ 0)
    (h.tiny.add g.tiny)
    (by
      intro i j _
      exact (Nat.size_le_size (Nat.mul_le_mul_right _ (top_le _ _))).trans (size_mul _ _))
    (by
      intro J Δ φ a e ha b q
      refine (((h.pull e).test b).bin (q.dbl.add (g.pull e)) q.dbl).congr ?_
      intro j
      conv_rhs => rw [top_rec (m (φ j)) (a j)]
      cases (m (φ j)).testBit (a j) <;> simp <;> ring)
  simpa only [top_zero] using u

lemma Bin.pow (h : Bin Γ m) (g : Uni Γ n) : Bin Γ (fun i => m i ^ n i) := by
  refine g.upBin (fun i j => m i ^ j) (by simpa using Bin.const Γ 1)
    ((Tiny.const Γ 1).add (g.tiny.mul h.tiny)) ?_ ?_
  · intro i j hj
    exact (size_pow _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
  · intro J Δ φ a e ha b q
    exact (q.mul (h.pull e)).congr fun _ => (pow_succ _ _).symm

end OrderCount

namespace OrderCount

variable {I : Type} {Γ : Ctx I} {m n : I → ℕ}

lemma signal_iff (P : Prop) [Decidable P] :
    (if P then [true] else []) ≠ [] ↔ P := by
  by_cases h : P <;> simp [h]

lemma Uni.downCheck (h : Uni Γ n) (P : I → ℕ → Prop)
    (start : Check Γ (fun i => P i (n i)))
    (step : ∀ {J : Type} {Δ : Ctx J} {φ : J → I} (a : J → ℕ), Over Γ Δ φ →
      (∀ j, a j < n (φ j)) → Uni Δ a →
      Check Δ (fun j => P (φ j) (a j+1)) → Check Δ (fun j => P (φ j) (a j))) :
    Check Γ (fun i => P i 0) := by
  classical
  let z := fun i j => if P i j then [true] else []
  have g : Quick Γ (fun i => z i 0) := by
    refine h.descend z (start.iteW (Quick.const Γ [true]) (Quick.nil Γ))
      ⟨_, Tiny.const Γ 1, ?_⟩ ?_
    · intro i j _
      unfold z
      split <;> simp
    intro J Δ φ a e ha b q
    have c := step a e ha b (q.nonempty.congr (fun j => signal_iff (P (φ j) (a j+1))))
    exact c.iteW (Quick.const Δ [true]) (Quick.nil Δ)
  exact g.nonempty.congr fun i => signal_iff (P i 0)

lemma Uni.all (h : Uni Γ n) (P : I → ℕ → Prop)
    (test : ∀ {J : Type} {Δ : Ctx J} {φ : J → I} (a : J → ℕ), Over Γ Δ φ →
      (∀ j, a j < n (φ j)) → Uni Δ a → Check Δ (fun j => P (φ j) (a j))) :
    Check Γ (fun i => ∀ j < n i, P i j) := by
  have g := h.downCheck (fun i a => ∀ j, a ≤ j → j < n i → P i j)
    ((Check.const Γ True).congr (by intro i; exact ⟨fun _ j hj hj' => (hj'.not_ge hj).elim, fun _ => trivial⟩))
    (by
      intro J Δ φ a e ha b q
      refine ((test a e ha b).and q).congr ?_
      intro i
      constructor
      · rintro ⟨u, v⟩ j hj hj'
        rcases eq_or_lt_of_le hj with he | he
        · exact he ▸ u
        exact v j he hj'
      · intro u
        exact ⟨u _ le_rfl (ha i), fun j hj => u j (by omega)⟩)
  exact g.congr fun _ =>
    ⟨fun f j hj => f j (Nat.zero_le _) hj, fun f j _ => f j⟩

lemma Bin.eq (h : Bin Γ m) (g : Bin Γ n) : Check Γ (fun i => m i = n i) := by
  have r := (h.width.add g.width).downCheck (fun i a => top (m i) a = top (n i) a)
    ((Check.const Γ True).congr (by
      intro i
      rw [top_end (Nat.le_add_right _ _), top_end (Nat.le_add_left _ _)]
      simp))
    (by
      intro J Δ φ a e ha b q
      have c := ((h.pull e).test b).iff ((g.pull e).test b)
      refine (q.and c).congr ?_
      intro j
      rw [top_rec (m (φ j)) (a j), top_rec (n (φ j)) (a j)]
      cases (m (φ j)).testBit (a j) <;> cases (n (φ j)).testBit (a j) <;> simp <;> omega)
  simpa only [top_zero] using r

lemma Bin.lt (h : Bin Γ m) (g : Bin Γ n) : Check Γ (fun i => m i < n i) := by
  have r := (h.width.add g.width).downCheck (fun i a => top (m i) a < top (n i) a)
    ((Check.const Γ False).congr (by
      intro i
      rw [top_end (Nat.le_add_right _ _), top_end (Nat.le_add_left _ _)]
      simp))
    (by
      intro J Δ φ a e ha b q
      have eq := ((h.pull e).shr b.succ).eq ((g.pull e).shr b.succ)
      have c := ((h.pull e).test b).neg.and ((g.pull e).test b)
      refine (q.or (eq.and c)).congr ?_
      intro j
      rw [top_rec (m (φ j)) (a j), top_rec (n (φ j)) (a j)]
      cases (m (φ j)).testBit (a j) <;> cases (n (φ j)).testBit (a j) <;> simp <;> omega)
  simpa only [top_zero] using r

lemma Bin.le (h : Bin Γ m) (g : Bin Γ n) : Check Γ (fun i => m i ≤ n i) :=
  (g.lt h).neg.congr fun _ => by omega

lemma Bin.min (h : Bin Γ m) (g : Bin Γ n) : Bin Γ (fun i => min (m i) (n i)) :=
  ((h.le g).bin h g).congr fun _ => (min_def _ _).symm

lemma Check.select {P : I → Prop} (c : Check Γ P)
    (yes : ∀ {J : Type} {Δ : Ctx J} {φ : J → I}, Over Γ Δ φ →
      (∀ j, P (φ j)) → Bin Δ (fun j => m (φ j)))
    (no : ∀ {J : Type} {Δ : Ctx J} {φ : J → I}, Over Γ Δ φ →
      (∀ j, ¬ P (φ j)) → Bin Δ (fun j => m (φ j))) : Bin Γ m :=
  c.branch (fun e h => (yes e h).raw) (fun e h => (no e h).raw)

lemma Check.split {P Q : I → Prop} (c : Check Γ P)
    (yes : ∀ {J : Type} {Δ : Ctx J} {φ : J → I}, Over Γ Δ φ →
      (∀ j, P (φ j)) → Check Δ (fun j => Q (φ j)))
    (no : ∀ {J : Type} {Δ : Ctx J} {φ : J → I}, Over Γ Δ φ →
      (∀ j, ¬ P (φ j)) → Check Δ (fun j => Q (φ j))) : Check Γ Q := by
  classical
  let z := fun i => if Q i then [true] else []
  have r : Quick Γ z := c.branch
    (fun e h => (yes e h).iteW (Quick.const _ [true]) (Quick.nil _))
    (fun e h => (no e h).iteW (Quick.const _ [true]) (Quick.nil _))
  exact r.nonempty.congr fun i => signal_iff (Q i)

end OrderCount

namespace OrderCount
open Function Finset

variable {I : Type} {Γ : Ctx I} {n : I → ℕ}

def Each (Γ : Ctx I) (n : I → ℕ) (f : I → ℕ → ℕ) :=
  ∀ {J : Type} {Δ : Ctx J} {φ : J → I} (a : J → ℕ), Over Γ Δ φ →
    (∀ j, a j < n (φ j)) → Uni Δ a → Bin Δ (fun j => f (φ j) (a j))

lemma Each.bound {f} (h : Each Γ n f) (small : Tiny Γ n) :
    ∃ d : ℕ, ∀ i a, a < n i → (f i a).size ≤ Γ.B i ^ d := by
  let J := {v : I × ℕ // v.2 < n v.1}
  let φ := fun z : J => z.val.1
  let a := fun z : J => z.val.2
  let Δ : Ctx J :=
    ⟨fun z => Γ.n (φ z), Γ.k+1, fun z => update (Γ.mem (φ z)) Γ.k (marks (a z))⟩
  have e : Over Γ Δ φ := ⟨fun _ => rfl, Nat.le_succ _, fun z r hr =>
    update_of_ne hr.ne _ _⟩
  have qa : Uni Δ a := by
    have len : Tiny Δ (fun z => (Δ.mem z Γ.k).length) := by
      apply (small.pull e).mono
      intro z
      simpa only [Δ, update_self, mlen] using z.property.le
    exact (Quick.read Δ Γ.k (Nat.lt_succ_self _) len).congr fun z => update_self _ _ _
  obtain ⟨d, hd⟩ := (h a e (fun z => z.property) qa).tiny
  exact ⟨d, fun i j hj => hd ⟨(i, j), hj⟩⟩

lemma sumSize {f : ℕ → ℕ} {j : ℕ} {L : ℕ} (h : ∀ a < j, (f a).size ≤ L) :
    (∑ a ∈ range j, f a).size ≤ j.size + (L+1) := by
  have u : (∑ a ∈ range j, f a) ≤ j * 2 ^ L := by
    calc
      _ ≤ ∑ _a ∈ range j, 2 ^ L :=
        sum_le_sum fun a ha => (Nat.size_le.mp (h a (mem_range.mp ha))).le
      _ = _ := by simp
  exact (Nat.size_le_size u).trans (by simpa only [Nat.size_pow] using size_mul j (2 ^ L))

lemma prodSize {f : ℕ → ℕ} {j L : ℕ} (h : ∀ a < j, (f a).size ≤ L) :
    (∏ a ∈ range j, f a).size ≤ L * j + 1 := by
  have u : (∏ a ∈ range j, f a) ≤ 2 ^ (L*j) := by
    calc
      _ ≤ ∏ _a ∈ range j, 2 ^ L := prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun a ha => (Nat.size_le.mp (h a (mem_range.mp ha))).le)
      _ = _ := by simp [pow_mul]
  exact (Nat.size_le_size u).trans (Nat.size_pow (n := L*j)).le

lemma Uni.sum (u : Uni Γ n) (f : I → ℕ → ℕ) (h : Each Γ n f) :
    Bin Γ (fun i => ∑ j ∈ range (n i), f i j) := by
  obtain ⟨d, hd⟩ := h.bound u.tiny
  refine u.upBin (fun i a => ∑ j ∈ range a, f i j) (by simpa using Bin.const Γ 0)
    (u.tiny.size.add (((Tiny.base Γ).pow d).add (Tiny.const Γ 1))) ?_ ?_
  · intro i j hj
    exact (sumSize (f := f i) (j := j) (L := Γ.B i ^ d)
      (fun k hk => hd i k (hk.trans_le hj))).trans
      (Nat.add_le_add_right (Nat.size_le_size hj) _)
  · intro J Δ φ a e ha b q
    exact (q.add (h a e ha b)).congr fun _ => (sum_range_succ _ _).symm

lemma Uni.prod (u : Uni Γ n) (f : I → ℕ → ℕ) (h : Each Γ n f) :
    Bin Γ (fun i => ∏ j ∈ range (n i), f i j) := by
  obtain ⟨d, hd⟩ := h.bound u.tiny
  refine u.upBin (fun i a => ∏ j ∈ range a, f i j) (by simpa using Bin.const Γ 1)
    ((((Tiny.base Γ).pow d).mul u.tiny).add (Tiny.const Γ 1)) ?_ ?_
  · intro i j hj
    exact (prodSize (f := f i) (j := j) (L := Γ.B i ^ d)
      (fun k hk => hd i k (hk.trans_le hj))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hj) _)
  · intro J Δ φ a e ha b q
    exact (q.mul (h a e ha b)).congr fun _ => (prod_range_succ _ _).symm

def OnFin (Γ : Ctx I) (n : I → ℕ) (f : ∀ i, Fin (n i) → ℕ) :=
  ∀ {J : Type} {Δ : Ctx J} {φ : J → I} (a : ∀ j, Fin (n (φ j))), Over Γ Δ φ →
    Uni Δ (fun j => (a j).val) → Bin Δ (fun j => f (φ j) (a j))

lemma Uni.sumFin (u : Uni Γ n) (f : ∀ i, Fin (n i) → ℕ) (h : OnFin Γ n f) :
    Bin Γ (fun i => ∑ j, f i j) := by
  let F := fun i j => if hj : j < n i then f i ⟨j,hj⟩ else 0
  have v : Each Γ n F := by
    intro J Δ φ a e ha b
    exact (h (fun j => ⟨a j, ha j⟩) e b).congr fun j => by simp [F, ha j]
  refine (u.sum F v).congr ?_
  intro i
  rw [Finset.sum_range]
  exact sum_congr rfl fun j _ => dif_pos j.isLt

lemma Uni.prodFin (u : Uni Γ n) (f : ∀ i, Fin (n i) → ℕ) (h : OnFin Γ n f) :
    Bin Γ (fun i => ∏ j, f i j) := by
  let F := fun i j => if hj : j < n i then f i ⟨j,hj⟩ else 0
  have v : Each Γ n F := by
    intro J Δ φ a e ha b
    exact (h (fun j => ⟨a j, ha j⟩) e b).congr fun j => by simp [F, ha j]
  refine (u.prod F v).congr ?_
  intro i
  rw [Finset.prod_range]
  exact prod_congr rfl fun j _ => dif_pos j.isLt

lemma Uni.allFin (u : Uni Γ n) (P : ∀ i, Fin (n i) → Prop)
    (h : ∀ {J : Type} {Δ : Ctx J} {φ : J → I} (a : ∀ j, Fin (n (φ j))), Over Γ Δ φ →
      Uni Δ (fun j => (a j).val) → Check Δ (fun j => P (φ j) (a j))) :
    Check Γ (fun i => ∀ j, P i j) := by
  refine (u.all (fun i j => ∀ hj : j < n i, P i ⟨j,hj⟩) ?_).congr ?_
  · intro J Δ φ a e ha b
    exact (h (fun j => ⟨a j,ha j⟩) e b).congr
      fun j => ⟨fun g _ => g, fun g => g (ha j)⟩
  · intro i
    exact ⟨fun f j => f j.val j.isLt j.isLt, fun f j hj _ => f ⟨j,hj⟩⟩

lemma Uni.exFin (u : Uni Γ n) (P : ∀ i, Fin (n i) → Prop)
    (h : ∀ {J : Type} {Δ : Ctx J} {φ : J → I} (a : ∀ j, Fin (n (φ j))), Over Γ Δ φ →
      Uni Δ (fun j => (a j).val) → Check Δ (fun j => P (φ j) (a j))) :
    Check Γ (fun i => ∃ j, P i j) := by
  have r := u.allFin (fun i j => ¬ P i j) (fun a e b => (h a e b).neg)
  exact r.neg.congr fun _ => by simp

lemma Uni.unique {v : I → ℕ} (u : Uni Γ n) (hv : ∀ i, v i < n i)
    (h : ∀ {J : Type} {Δ : Ctx J} {φ : J → I} (a : J → ℕ), Over Γ Δ φ →
      (∀ j, a j < n (φ j)) → Uni Δ a → Check Δ (fun j => v (φ j) = a j)) :
    Uni Γ v := by
  let f := fun i a => if v i = a then a else 0
  have t : Each Γ n f := fun a e ha b => (h a e ha b).bin b.binary (Bin.const _ 0)
  have w : Bin Γ v := (u.sum f t).congr fun i => by simp [f, hv i]
  exact w.unary (u.tiny.mono fun i => (hv i).le)

lemma Uni.sqrt (h : Uni Γ n) : Uni Γ (fun i => (n i).sqrt) := by
  refine h.succ.unique (fun _ => Nat.lt_succ_of_le (Nat.sqrt_le_self _)) ?_
  intro J Δ φ a e ha b
  exact (((b.mul b).le (h.pull e)).and ((h.pull e).lt (b.succ.mul b.succ))).congr
    fun _ => Nat.eq_sqrt.symm.trans eq_comm

lemma Uni.cutVal (h : Uni Γ n) : Uni Γ (fun i => cut (n i)) := h.sqrt.sqrt

lemma Uni.exp2 (h : Uni Γ n) (ht : Tiny Γ (fun i => 2 ^ n i)) :
    Uni Γ (fun i => 2 ^ n i) := ((Bin.const Γ 2).pow h).unary ht

lemma bitBudget (n : ℕ) : 2 ^ n ≤ budget n :=
  (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) n).trans
    (Nat.pow_le_pow_right (by omega) (by omega : n ≤ n+2))

end OrderCount

namespace OrderCount
open OMA.S_mo_250194 Finset

lemma splitCard {α β : Type} [Finite α] [Fintype β] (P : α → Prop) (T : α → β → Prop)
    (h : ∀ x, P x → ∃! y, T x y) :
    Nat.card {x // P x} = ∑ y, Nat.card {x // P x ∧ T x y} := by
  classical
  let f : (Σ y : β, {x // P x ∧ T x y}) → {x // P x} :=
    fun z => ⟨z.2.val, z.2.property.1⟩
  have inj : Function.Injective f := by
    rintro ⟨y, x, p, t⟩ ⟨y', x', p', t'⟩ g
    have hx : x = x' := congrArg Subtype.val g
    subst x'
    have hy := (h x p).unique t t'
    subst y'
    rfl
  have sur : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, _⟩ := h x hx
    exact ⟨⟨y, x, hx, hy⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩)).symm.trans Nat.card_sigma

lemma cardSum {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Nat.card {x // P x} = ∑ x, if P x then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_filter]
  simp

lemma cardZero {α : Type} {P : α → Prop} (h : ∀ x, ¬ P x) : Nat.card {x // P x} = 0 := by
  letI : IsEmpty {x // P x} := ⟨fun x => h x.val x.property⟩
  simp

abbrev Matrix (n : ℕ) := Fin n → Fin n → Bool
abbrev VectorB (n : ℕ) := Fin n → Bool
abbrev Star (n : ℕ) := VectorB n × VectorB n
abbrev Profile (n : ℕ) := Fin n → Fin (n+1)

variable {n : ℕ}

def flipR (r : Matrix n) : Matrix n := fun i j => r j i

lemma flipOrd {r : Matrix n} (h : IsPartialOrderRel r) : IsPartialOrderRel (flipR r) :=
  ⟨h.1, fun i j a b => h.2.1 i j b a, fun i j k a b => h.2.2 k j i b a⟩

def Flat (A : Finset (Fin n)) (r : Matrix n) :=
  ∀ a ∈ A, ∀ b ∈ A, r a b = true → a = b

def Line (A : Finset (Fin n)) (r : Matrix n) :=
  ∀ a ∈ A, ∀ b ∈ A, r a b = true ∨ r b a = true

def Hom (A : Finset (Fin n)) (r : Matrix n) := Flat A r ∨ Line A r

lemma flipHom {A : Finset (Fin n)} {r : Matrix n} (h : Hom A r) : Hom A (flipR r) := by
  rcases h with h | h
  · exact Or.inl fun a ha b hb e => (h b hb a ha e).symm
  · exact Or.inr fun a ha b hb => h b hb a ha

def Fav (r : Matrix n) (a b : Fin n) : Prop :=
  r a b = true ∨ (r b a ≠ true ∧ a.val ≤ b.val)

def Hit (s : Fin (n+1)) (a : Fin n) : Prop := s.val = a.val + 1

def Legal (A : Finset (Fin n)) (s : Fin (n+1)) : Prop :=
  s.val = 0 ∨ ∃ a ∈ A, Hit s a

def Slot (A : Finset (Fin n)) (r : Matrix n) (s : Fin (n+1)) (a : Fin n) (v : Prop) :=
  (v → ∃ b ∈ A, Hit s b ∧ Fav r a b) ∧
  (∀ b ∈ A, Hit s b → r a b = true → v)

variable {A : Finset (Fin n)} {r : Matrix n} {s : Fin (n+1)} {a b c : Fin n}

lemma hit_eq (h : Hit s a) (g : Hit s b) : a = b :=
  Fin.ext (Nat.succ.inj (Eq.trans (Eq.symm h) g))

lemma fav_anti (o : IsPartialOrderRel r) (u : Fav r a b) (v : Fav r b a) : a = b := by
  rcases u with u | ⟨u, l⟩ <;> rcases v with v | ⟨v, k⟩
  · exact o.2.1 a b u v
  · exact (v u).elim
  · exact (u v).elim
  · exact Fin.ext (le_antisymm l k)

lemma fav_total (r : Matrix n) (a b : Fin n) : Fav r a b ∨ Fav r b a := by
  by_cases u : r a b = true
  · exact Or.inl (Or.inl u)
  by_cases v : r b a = true
  · exact Or.inr (Or.inl v)
  rcases le_total a.val b.val with h | h
  · exact Or.inl (Or.inr ⟨v, h⟩)
  exact Or.inr (Or.inr ⟨u, h⟩)

lemma fav_line (h : Line A r) (ha : a ∈ A) (hb : b ∈ A) (g : Fav r a b) :
    r a b = true := by
  rcases g with g | g
  · exact g
  exact (h a ha b hb).resolve_right g.1

lemma fav_trans (o : IsPartialOrderRel r) (h : Hom A r)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (u : Fav r a b) (v : Fav r b c) : Fav r a c := by
  rcases h with h | h
  · have l : a.val ≤ b.val := u.elim (fun e => (congrArg Fin.val (h a ha b hb e)).le) And.right
    have k : b.val ≤ c.val := v.elim (fun e => (congrArg Fin.val (h b hb c hc e)).le) And.right
    by_cases e : r c a = true
    · have ce := h c hc a ha e
      subst c
      exact Or.inl (o.1 _)
    exact Or.inr ⟨e, l.trans k⟩
  exact Or.inl (o.2.2 a b c (fav_line h ha hb u) (fav_line h hb hc v))

lemma fav_max (o : IsPartialOrderRel r) (h : Hom A r) (T : Finset (Fin n))
    (sub : T ⊆ A) (ne : T.Nonempty) : ∃ b ∈ T, ∀ a ∈ T, Fav r a b := by
  induction T using Finset.induction_on with
  | empty => simp at ne
  | @insert a T ha ih =>
    have aa := sub (mem_insert_self a T)
    have st : T ⊆ A := fun x hx => sub (mem_insert_of_mem hx)
    by_cases ht : T.Nonempty
    · obtain ⟨b, hb, g⟩ := ih st ht
      rcases fav_total r a b with ab | ba
      · refine ⟨b, mem_insert_of_mem hb, ?_⟩
        intro c hc
        rcases mem_insert.mp hc with rfl | hc
        · exact ab
        exact g c hc
      · refine ⟨a, mem_insert_self _ _, ?_⟩
        intro c hc
        rcases mem_insert.mp hc with rfl | hc
        · exact Or.inl (o.1 _)
        exact fav_trans o h (st hc) (st hb) aa (g c hc) ba
    rw [not_nonempty_iff_eq_empty.mp ht]
    exact ⟨a, by simp, fun b hb => by rw [show b = a by simpa using hb]; exact Or.inl (o.1 _)⟩

def FitsSlot (A : Finset (Fin n)) (r : Matrix n) (V : Fin n → Prop) (s : Fin (n+1)) :=
  Legal A s ∧ ∀ a ∈ A, Slot A r s a (V a)

lemma slot_self {V : Fin n → Prop} (o : IsPartialOrderRel r)
    (u : FitsSlot A r V s) (ha : a ∈ A) (e : Hit s a) : V a :=
  (u.2 a ha).2 a ha e (o.1 a)

lemma slot_unique {V : Fin n → Prop} {t : Fin (n+1)} (o : IsPartialOrderRel r)
    (u : FitsSlot A r V s) (v : FitsSlot A r V t) : s = t := by
  by_cases h : ∃ a ∈ A, V a
  · obtain ⟨i, hi, vi⟩ := h
    obtain ⟨a, ha, sa, _⟩ := (u.2 i hi).1 vi
    obtain ⟨b, hb, tb, _⟩ := (v.2 i hi).1 vi
    obtain ⟨c, _, tc, hac⟩ := (v.2 a ha).1 (slot_self o u ha sa)
    obtain ⟨d, _, sd, bd⟩ := (u.2 b hb).1 (slot_self o v hb tb)
    rw [hit_eq tc tb] at hac
    rw [hit_eq sd sa] at bd
    have ab := fav_anti o hac bd
    subst b
    exact Fin.ext (Eq.trans sa (Eq.symm tb))
  have z : ∀ t, FitsSlot A r V t → t.val = 0 := by
    intro w hw
    rcases hw.1 with he | ⟨a, ha, g⟩
    · exact he
    exact (h ⟨a, ha, slot_self o hw ha g⟩).elim
  exact Fin.ext ((z s u).trans (z t v).symm)

lemma slot_exists (o : IsPartialOrderRel r) (h : Hom A r) (V : Fin n → Prop)
    (down : ∀ a ∈ A, ∀ b ∈ A, r a b = true → V b → V a) :
    ∃! s, FitsSlot A r V s := by
  classical
  suffices ∃ s, FitsSlot A r V s by
    obtain ⟨s, hs⟩ := this
    exact ⟨s, hs, fun _ ht => slot_unique o ht hs⟩
  let T := A.filter V
  by_cases ht : T.Nonempty
  · obtain ⟨b, hb, hm⟩ := fav_max o h T (filter_subset _ _) ht
    obtain ⟨ba, bv⟩ := mem_filter.mp hb
    refine ⟨b.succ, Or.inr ⟨b, ba, rfl⟩, ?_⟩
    intro a ha
    refine ⟨fun va => ⟨b, ba, rfl, hm a (mem_filter.mpr ⟨ha, va⟩)⟩, ?_⟩
    intro c hc e g
    have cb : c = b := hit_eq e (show Hit b.succ b from rfl)
    subst c
    exact down a ha b ba g bv
  refine ⟨0, Or.inl rfl, ?_⟩
  intro a ha
  refine ⟨fun va => (ht ⟨a, mem_filter.mpr ⟨ha, va⟩⟩).elim, ?_⟩
  intro b _ he
  have : 0 = b.val+1 := he
  omega

end OrderCount

namespace OrderCount
open OMA.S_mo_250194 Finset
variable {n : ℕ}

def Agree (B : Finset (Fin n)) (R r : Matrix n) :=
  ∀ a ∈ B, ∀ b ∈ B, r a b = R a b

def Outside (A : Finset (Fin n)) (Q r : Matrix n) :=
  ∀ a ∉ A, ∀ b ∉ A, r a b = Q a b

def BaseRel (A B : Finset (Fin n)) (R Q r : Matrix n) :=
  IsPartialOrderRel r ∧ Agree B R r ∧ Outside A Q r

def Side (A : Finset (Fin n)) (R r : Matrix n) (u : Profile n) :=
  ∀ x, (x ∈ A → (u x).val = 0) ∧
    (x ∉ A → FitsSlot A R (fun a => r a x = true) (u x))

def ValidSide (A : Finset (Fin n)) (u : Profile n) :=
  ∀ x, (x ∈ A → (u x).val = 0) ∧ (x ∉ A → Legal A (u x))

def Compatible (A : Finset (Fin n)) (R : Matrix n) (u d : Profile n) :=
  ∀ x ∉ A, ∀ a ∈ A, ∀ b ∈ A, Hit (u x) a → Hit (d x) b → R a b = true ∧ a ≠ b

def Guard (A B : Finset (Fin n)) (R Q : Matrix n) (u d : Profile n) :=
  (∀ x ∉ A, Q x x = true) ∧
  (∀ x ∉ A, ∀ y ∉ A, Q x y = true → Q y x = true → x = y) ∧
  (∀ x ∉ A, ∀ y ∉ A, ∀ z ∉ A, Q x y = true → Q y z = true → Q x z = true) ∧
  (∀ x ∉ A, ∀ y ∉ A, x ∈ B → y ∈ B → Q x y = R x y) ∧
  ValidSide A u ∧ ValidSide A d ∧ Compatible A R u d

def Face (A B : Finset (Fin n)) (R Q : Matrix n) (u : Profile n) (a : Fin n)
    (v : VectorB n) :=
  (∀ x ∈ B, v x = R a x) ∧
  (∀ x ∉ A, Slot A R (u x) a (v x = true)) ∧
  (∀ x ∉ A, ∀ y ∉ A, v x = true → Q x y = true → v y = true)

def Row (A B : Finset (Fin n)) (R Q : Matrix n) (u d : Profile n) (a : Fin n)
    (v : Star n) :=
  (a ∉ A → (∀ x, v.1 x = false) ∧ (∀ x, v.2 x = false)) ∧
  (a ∈ A → Face A B R Q u a v.1 ∧ Face A B (flipR R) (flipR Q) d a v.2 ∧
    ∀ x ∉ A, ∀ y ∉ A, v.2 x = true → v.1 y = true → Q x y = true)

def Slice (A B : Finset (Fin n)) (R Q : Matrix n) (u d : Profile n) (r : Matrix n) :=
  BaseRel A B R Q r ∧ Side A R r u ∧ Side A (flipR R) (flipR r) d

variable {A B : Finset (Fin n)} {R Q r : Matrix n} {u d : Profile n}

lemma Side.unique (o : IsPartialOrderRel R) (h : Hom A R)
    (sub : A ⊆ B) (p : IsPartialOrderRel r) (ag : Agree B R r) :
    ∃! u, Side A R r u := by
  have q : ∀ x, ∃! s : Fin (n+1), (x ∈ A → s.val = 0) ∧
      (x ∉ A → FitsSlot A R (fun a => r a x = true) s) := by
    intro x
    by_cases hx : x ∈ A
    · refine ⟨0, ⟨fun _ => rfl, fun e => (e hx).elim⟩, ?_⟩
      intro y hy
      exact Fin.ext (hy.1 hx)
    obtain ⟨s, hs, us⟩ := slot_exists o h (fun a => r a x = true)
      (fun a ha b hb e f => p.2.2 a b x ((ag a (sub ha) b (sub hb)).trans e) f)
    exact ⟨s, ⟨fun e => (hx e).elim, fun _ => hs⟩, fun _ hv => us _ (hv.2 hx)⟩
  choose f hf using fun x => (q x).exists
  exact ⟨f, hf, fun g hg => funext fun x => (q x).unique (hg x) (hf x)⟩

lemma Side.valid (h : Side A R r u) : ValidSide A u :=
  fun x => ⟨(h x).1, fun e => ((h x).2 e).1⟩

lemma Slice.guard (o : IsPartialOrderRel R) (sub : A ⊆ B) (h : Slice A B R Q u d r) :
    Guard A B R Q u d := by
  obtain ⟨⟨p, ag, out⟩, hu, hd⟩ := h
  refine ⟨?_, ?_, ?_, ?_, hu.valid, hd.valid, ?_⟩
  · intro x hx
    rw [← out x hx x hx]
    exact p.1 x
  · intro x hx y hy
    rw [← out x hx y hy, ← out y hy x hx]
    exact p.2.1 x y
  · intro x hx y hy z hz
    rw [← out x hx y hy, ← out y hy z hz, ← out x hx z hz]
    exact p.2.2 x y z
  · intro x hx y hy xb yb
    exact (out x hx y hy).symm.trans (ag x xb y yb)
  · intro x hx a ha b hb eu ed
    have ax : r a x = true := slot_self o ((hu x).2 hx) ha eu
    have xb : r x b = true := slot_self (flipOrd o) ((hd x).2 hx) hb ed
    refine ⟨(ag a (sub ha) b (sub hb)).symm.trans (p.2.2 a x b ax xb), ?_⟩
    intro he
    subst b
    exact hx ((p.2.1 a x ax xb) ▸ ha)

def readRow (A : Finset (Fin n)) (r : Matrix n) (a : Fin n) : Star n :=
  if a ∈ A then (r a, fun x => r x a) else (fun _ => false, fun _ => false)

lemma Slice.row (sub : A ⊆ B) (h : Slice A B R Q u d r) (a : Fin n) :
    Row A B R Q u d a (readRow A r a) := by
  obtain ⟨⟨p, ag, out⟩, hu, hd⟩ := h
  constructor
  · intro ha
    simp [readRow, ha]
  intro ha
  rw [readRow, if_pos ha]
  refine ⟨⟨ag a (sub ha), fun x hx => (((hu x).2 hx).2 a ha), ?_⟩,
    ⟨fun x hx => ag x hx a (sub ha), fun x hx => (((hd x).2 hx).2 a ha), ?_⟩, ?_⟩
  · intro x hx y hy ax xy
    exact p.2.2 a x y ax ((out x hx y hy).trans xy)
  · intro x hx y hy xa yx
    exact p.2.2 y x a ((out y hy x hx).trans yx) xa
  · intro x hx y hy xa ay
    exact (out x hx y hy).symm.trans (p.2.2 x a y xa ay)

lemma slotDown (o : IsPartialOrderRel R) (h : Hom A R) {s : Fin (n+1)}
    {a b : Fin n} {v w : Prop} (ha : a ∈ A) (hb : b ∈ A)
    (u : Slot A R s a v) (d : Slot A R s b w)
    (ab : R a b = true) (wb : w) (same : a = b → w → v) : v := by
  rcases h with h | h
  · exact same (h a ha b hb ab) wb
  obtain ⟨c, hc, e, bc⟩ := d.1 wb
  exact u.2 c hc e (o.2.2 a b c ab (fav_line h hb hc bc))

lemma slotCross (o : IsPartialOrderRel R) (h : Hom A R) (ok : Compatible A R u d)
    {x a b : Fin n} {v w : Prop} (hx : x ∉ A) (ha : a ∈ A) (hb : b ∈ A)
    (f : Slot A R (u x) a v) (g : Slot A (flipR R) (d x) b w)
    (va : v) (wb : w) : R a b = true ∧ a ≠ b := by
  obtain ⟨c, hc, ec, hac⟩ := f.1 va
  obtain ⟨z, hz, ez, zb⟩ := g.1 wb
  obtain ⟨cz, ne⟩ := ok x hx c hc z hz ec ez
  rcases h with hf | hl
  · exact (ne (hf c hc z hz cz)).elim
  have h1 := fav_line hl ha hc hac
  have h2 : R z b = true := fav_line (r := flipR R)
    (fun i hi j hj => hl j hj i hi) hb hz zb
  refine ⟨o.2.2 a c b h1 (o.2.2 c z b cz h2), ?_⟩
  intro he
  subst b
  exact ne (o.2.1 c z cz (o.2.2 z a c h2 h1))

end OrderCount

namespace OrderCount
open OMA.S_mo_250194 Finset

variable {n : ℕ} {A B : Finset (Fin n)} {R Q r : Matrix n} {u d : Profile n}

def joinRows (A : Finset (Fin n)) (Q : Matrix n) (v : Fin n → Star n) : Matrix n :=
  fun x y => if x ∈ A then (v x).1 y else if y ∈ A then (v y).2 x else Q x y

lemma read_join {v : Fin n → Star n} (sub : A ⊆ B)
    (h : ∀ a, Row A B R Q u d a (v a)) (a : Fin n) :
    readRow A (joinRows A Q v) a = v a := by
  by_cases ha : a ∈ A
  · rw [readRow, if_pos ha]
    apply Prod.ext
    · funext x
      change joinRows A Q v a x = (v a).1 x
      rw [joinRows, if_pos ha]
    · funext x
      change joinRows A Q v x a = (v a).2 x
      by_cases hx : x ∈ A
      · rw [joinRows, if_pos hx]
        exact (((h x).2 hx).1.1 a (sub ha)).trans (((h a).2 ha).2.1.1 x (sub hx)).symm
      rw [joinRows, if_neg hx, if_pos ha]
  rw [readRow, if_neg ha]
  exact Prod.ext (funext fun x => (((h a).1 ha).1 x).symm)
    (funext fun x => (((h a).1 ha).2 x).symm)

lemma join_read (h : Outside A Q r) : joinRows A Q (readRow A r) = r := by
  funext x y
  by_cases hx : x ∈ A
  · simp [joinRows, hx, readRow]
  by_cases hy : y ∈ A
  · simp [joinRows, hx, hy, readRow]
  rw [joinRows, if_neg hx, if_neg hy]
  exact (h x hx y hy).symm

set_option maxHeartbeats 800000 in
lemma makeSlice (o : IsPartialOrderRel R) (h : Hom A R) (sub : A ⊆ B)
    (g : Guard A B R Q u d) (rr : ∀ a, Row A B R Q u d a (readRow A r a))
    (out : Outside A Q r) : Slice A B R Q u d r := by
  obtain ⟨re, an, tr, aq, vu, vd, cp⟩ := g
  have rows (a : Fin n) (ha : a ∈ A) :
      Face A B R Q u a (r a) ∧ Face A B (flipR R) (flipR Q) d a (fun x => r x a) ∧
      ∀ x ∉ A, ∀ y ∉ A, r x a = true → r a y = true → Q x y = true := by
    have t := (rr a).2 ha
    rwa [readRow, if_pos ha] at t
  have ag : Agree B R r := by
    intro x xb y yb
    by_cases hx : x ∈ A
    · exact (rows x hx).1.1 y yb
    by_cases hy : y ∈ A
    · exact (rows y hy).2.1.1 x xb
    exact (out x hx y hy).trans (aq x hx y hy xb yb)
  have bridge (x : Fin n) (hx : x ∉ A) (a : Fin n) (ha : a ∈ A) (b : Fin n) (hb : b ∈ A)
      (ax : r a x = true) (xb : r x b = true) : R a b = true ∧ a ≠ b :=
    slotCross o h cp hx ha hb ((rows a ha).1.2.1 x hx) ((rows b hb).2.1.2.1 x hx) ax xb
  refine ⟨⟨⟨?_, ?_, ?_⟩, ag, out⟩, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ A
    · exact (ag x (sub hx) x (sub hx)).trans (o.1 x)
    exact (out x hx x hx).trans (re x hx)
  · intro x y xy yx
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · exact o.2.1 x y ((ag x (sub hx) y (sub hy)).symm.trans xy)
        ((ag y (sub hy) x (sub hx)).symm.trans yx)
    · exact ((bridge y hy x hx x hx xy yx).2 rfl).elim
    · exact ((bridge x hx y hy y hy yx xy).2 rfl).elim
    exact an x hx y hy ((out x hx y hy).symm.trans xy) ((out y hy x hx).symm.trans yx)
  · intro x y z xy yz
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> by_cases hz : z ∈ A
    · exact (ag x (sub hx) z (sub hz)).trans (o.2.2 x y z
        ((ag x (sub hx) y (sub hy)).symm.trans xy) ((ag y (sub hy) z (sub hz)).symm.trans yz))
    · exact slotDown o h hx hy ((rows x hx).1.2.1 z hz) ((rows y hy).1.2.1 z hz)
        ((ag x (sub hx) y (sub hy)).symm.trans xy) yz (by rintro rfl; exact id)
    · exact (ag x (sub hx) z (sub hz)).trans (bridge y hy x hx z hz xy yz).1
    · exact (rows x hx).1.2.2 y hy z hz xy ((out y hy z hz).symm.trans yz)
    · exact slotDown (flipOrd o) (flipHom h) hz hy ((rows z hz).2.1.2.1 x hx)
        ((rows y hy).2.1.2.1 x hx) ((ag y (sub hy) z (sub hz)).symm.trans yz)
        xy (by rintro rfl; exact id)
    · exact (out x hx z hz).trans ((rows y hy).2.2 x hx z hz xy yz)
    · exact (rows z hz).2.1.2.2 y hy x hx yz ((out x hx y hy).symm.trans xy)
    exact (out x hx z hz).trans (tr x hx y hy z hz
      ((out x hx y hy).symm.trans xy) ((out y hy z hz).symm.trans yz))
  · intro x
    exact ⟨(vu x).1, fun hx => ⟨(vu x).2 hx, fun a ha => (rows a ha).1.2.1 x hx⟩⟩
  · intro x
    exact ⟨(vd x).1, fun hx => ⟨(vd x).2 hx, fun a ha => (rows a ha).2.1.2.1 x hx⟩⟩

lemma rowProduct (o : IsPartialOrderRel R) (h : Hom A R) (sub : A ⊆ B)
    (g : Guard A B R Q u d) :
    Nat.card {r // Slice A B R Q u d r} =
    ∏ a : Fin n, Nat.card {v // Row A B R Q u d a v} := by
  let T := fun a => {v // Row A B R Q u d a v}
  let f : {r // Slice A B R Q u d r} → ∀ a, T a :=
    fun p a => ⟨readRow A p.val a, p.property.row sub a⟩
  have inj : Function.Injective f := by
    intro p q he
    have h1 : readRow A p.val = readRow A q.val :=
      funext fun a => congrArg Subtype.val (congrFun he a)
    apply Subtype.ext
    exact (join_read p.property.1.2.2).symm.trans
      ((congrArg (joinRows A Q) h1).trans (join_read q.property.1.2.2))
  have sur : Function.Surjective f := by
    intro w
    let v := fun a => (w a).val
    have hv : ∀ a, Row A B R Q u d a (v a) := fun a => (w a).property
    have hj : Slice A B R Q u d (joinRows A Q v) := by
      apply makeSlice o h sub g
      · intro a
        rw [read_join sub hv]
        exact hv a
      · intro x hx y hy
        rw [joinRows, if_neg hx, if_neg hy]
    exact ⟨⟨_, hj⟩, funext fun a => Subtype.ext (read_join sub hv a)⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩)).trans (Nat.card_pi (β := T))

lemma baseSum (o : IsPartialOrderRel R) (h : Hom A R) (sub : A ⊆ B)
    (Q : Matrix n) [∀ u d, Decidable (Guard A B R Q u d)] :
    Nat.card {r // BaseRel A B R Q r} =
    ∑ u : Profile n, ∑ d : Profile n, if Guard A B R Q u d then
      ∏ a : Fin n, Nat.card {v // Row A B R Q u d a v} else 0 := by
  rw [splitCard (BaseRel A B R Q) (fun r u => Side A R r u)
    (fun r t => Side.unique o h sub t.1 t.2.1)]
  apply sum_congr rfl
  intro u _
  rw [splitCard (fun r => BaseRel A B R Q r ∧ Side A R r u)
    (fun r d => Side A (flipR R) (flipR r) d)
    (fun r t => Side.unique (flipOrd o) (flipHom h) sub (flipOrd t.1.1)
      (fun x hx y hy => t.1.2.1 y hy x hx))]
  apply sum_congr rfl
  intro d _
  have he : (fun r => (BaseRel A B R Q r ∧ Side A R r u) ∧ Side A (flipR R) (flipR r) d) =
      Slice A B R Q u d := funext fun _ => propext and_assoc
  change Nat.card (Subtype (fun r => (BaseRel A B R Q r ∧ Side A R r u) ∧
    Side A (flipR R) (flipR r) d)) = _
  rw [he]
  split
  next g => exact rowProduct o h sub g
  next g => exact cardZero (fun _ v => g (Slice.guard o sub v))

end OrderCount

namespace OrderCount
open OMA.S_mo_250194 Finset

variable {n : ℕ} {R : Matrix n} {S : Finset (Fin n)}

def depthSet (R : Matrix n) (S : Finset (Fin n)) (a : Fin n) :=
  S.filter fun b => R b a = true

def bottomSet (R : Matrix n) (S : Finset (Fin n)) :=
  S.filter fun a => ∀ b ∈ S, R b a = true → b = a

lemma bottomSub (R : Matrix n) (S : Finset (Fin n)) : bottomSet R S ⊆ S :=
  filter_subset _ _

lemma bottomFlat (R : Matrix n) (S : Finset (Fin n)) : Flat (bottomSet R S) R :=
  fun a ha _ hb => (mem_filter.mp hb).2 a (bottomSub _ _ ha)

lemma bottomBelow (o : IsPartialOrderRel R) {a : Fin n} (ha : a ∈ S) :
    ∃ b ∈ bottomSet R S, R b a = true := by
  have h : (depthSet R S a).Nonempty := ⟨a, mem_filter.mpr ⟨ha, o.1 _⟩⟩
  obtain ⟨b, hb, small⟩ := exists_min_image (depthSet R S a) (fun b => (depthSet R S b).card) h
  obtain ⟨bs, ba⟩ := mem_filter.mp hb
  refine ⟨b, mem_filter.mpr ⟨bs, ?_⟩, ba⟩
  intro c cs cb
  have u : depthSet R S c ⊆ depthSet R S b := by
    intro x hx
    obtain ⟨xs, xc⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xs, o.2.2 x c b xc cb⟩
  have e := eq_of_subset_of_card_le u (small c (mem_filter.mpr ⟨cs, o.2.2 c b a cb ba⟩))
  have bc : b ∈ depthSet R S c := by
    rw [e]
    exact mem_filter.mpr ⟨bs, o.1 _⟩
  exact o.2.1 c b cb (mem_filter.mp bc).2

lemma lineGrow (o : IsPartialOrderRel R) {T : Finset (Fin n)}
    (sub : T ⊆ S \ bottomSet R S) (line : Line T R) (ne : T.Nonempty) :
    ∃ U ⊆ S, U.card = T.card + 1 ∧ Line U R := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨a, ha, _⟩ := bottomBelow o hx
  obtain ⟨at', amin⟩ := mem_filter.mp ha
  obtain ⟨as', an⟩ := mem_sdiff.mp (sub at')
  obtain ⟨b, hb, ba⟩ := bottomBelow o as'
  have bn : b ∉ T := fun bt => (mem_sdiff.mp (sub bt)).2 hb
  have below : ∀ y ∈ T, R b y = true := by
    intro y hy
    refine o.2.2 b a y ba ?_
    rcases line a at' y hy with ay | ya
    · exact ay
    rw [amin y hy ya]
    exact o.1 a
  refine ⟨insert b T, insert_subset (bottomSub _ _ hb)
    (fun y hy => (mem_sdiff.mp (sub hy)).1), card_insert_of_notMem bn, ?_⟩
  intro i hi j hj
  rcases mem_insert.mp hi with hib | hiT
  · rcases mem_insert.mp hj with hjb | hjT
    · subst i; subst j
      exact Or.inl (o.1 _)
    · subst i
      exact Or.inl (below j hjT)
  · rcases mem_insert.mp hj with hjb | hjT
    · subst j
      exact Or.inr (below i hiT)
    · exact line i hiT j hjT

lemma many (o : IsPartialOrderRel R) (k j : ℕ) (S : Finset (Fin n)) (big : j*k < S.card) :
    (∃ T ⊆ S, k ≤ T.card ∧ Flat T R) ∨ (∃ T ⊆ S, j+1 ≤ T.card ∧ Line T R) := by
  induction j generalizing S with
  | zero =>
    obtain ⟨a, ha⟩ := card_pos.mp (by simpa using big : 0 < S.card)
    refine Or.inr ⟨{a}, singleton_subset_iff.mpr ha, by simp, ?_⟩
    intro x hx y hy
    rw [mem_singleton.mp hx, mem_singleton.mp hy]
    exact Or.inl (o.1 a)
  | succ j ih =>
    by_cases h : k ≤ (bottomSet R S).card
    · exact Or.inl ⟨_, bottomSub _ _, h, bottomFlat _ _⟩
    have rest : j*k < (S \ bottomSet R S).card := by
      rw [card_sdiff_of_subset (bottomSub _ _)]
      rw [Nat.succ_mul] at big
      omega
    rcases ih _ rest with ⟨T, ht, ct, ft⟩ | ⟨T, ht, ct, lt'⟩
    · exact Or.inl ⟨T, fun x hx => (mem_sdiff.mp (ht hx)).1, ct, ft⟩
    obtain ⟨U, hu, cu, lu⟩ := lineGrow o ht lt' (card_pos.mp (by omega))
    exact Or.inr ⟨U, hu, by omega, lu⟩

lemma chooseHom (o : IsPartialOrderRel R) (k : ℕ) (S : Finset (Fin n))
    (big : k * k ≤ S.card) : ∃ A ⊆ S, A.card = k ∧ Hom A R := by
  by_cases h : k = 0
  · subst k
    exact ⟨∅, empty_subset _, card_empty, Or.inl (by simp [Flat])⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  have b : j * (j+1) < S.card := by nlinarith
  rcases many o (j+1) j S b with ⟨T, st, ht, ft⟩ | ⟨T, st, ht, lt'⟩
  · obtain ⟨A, sa, ca⟩ := exists_subset_card_eq ht
    exact ⟨A, sa.trans st, ca, Or.inl (fun a ha b hb => ft a (sa ha) b (sa hb))⟩
  obtain ⟨A, sa, ca⟩ := exists_subset_card_eq ht
  exact ⟨A, sa.trans st, ca, Or.inr (fun a ha b hb => lt' a (sa ha) b (sa hb))⟩

end OrderCount

namespace OrderCount
open OMA.S_mo_250194 Finset

abbrev Orders (n : ℕ) := {r : Matrix n // IsPartialOrderRel r}
abbrev Bits (n : ℕ) := Fin (2 ^ n)
abbrev SqBits (n : ℕ) := Bits (n*n)

variable {n m : ℕ}

lemma bits_inj {x y : Bits n} (h : ∀ i : Fin n, x.val.testBit i.val = y.val.testBit i.val) :
    x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact h ⟨i,hi⟩
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
  rw [Nat.testBit_eq_false_of_lt (x.isLt.trans_le le),
    Nat.testBit_eq_false_of_lt (y.isLt.trans_le le)]

def finiteEquiv {α β : Type} [Fintype α] [DecidableEq β] (f : α → β)
    (h : Function.Bijective f) : α ≃ β where
  toFun := f
  invFun := Fintype.bijInv h
  left_inv := Fintype.leftInverse_bijInv h
  right_inv := Fintype.rightInverse_bijInv h

def bitVector (n : ℕ) : Bits n ≃ VectorB n :=
  finiteEquiv (fun (x : Bits n) (i : Fin n) => x.val.testBit i.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => bits_inj (congrFun h), by
        simp only [Bits, VectorB, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]⟩)

def bitMatrix (n : ℕ) : SqBits n ≃ Matrix n :=
  finiteEquiv (fun (x : SqBits n) (i j : Fin n) => x.val.testBit (j.val + n * i.val))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨by
        intro x y h
        apply bits_inj
        intro k
        obtain ⟨⟨i,j⟩, rfl⟩ := (finProdFinEquiv (m := n) (n := n)).surjective k
        exact congrFun (congrFun h i) j, by
        simp only [SqBits, Bits, Matrix, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
          ← pow_mul]⟩)

def mask (n : ℕ) (x : Bits n) :=
  univ.filter fun i : Fin n => x.val.testBit i.val = true

lemma mem_mask {i : Fin n} {x : Bits n} : i ∈ mask n x ↔ x.val.testBit i.val = true := by
  simp [mask]

lemma mask_surj (n : ℕ) : Function.Surjective (mask n) := by
  refine ((Fintype.bijective_iff_injective_and_card (mask n)).mpr ?_).2
  refine ⟨?_, by simp [Bits, Fintype.card_finset]⟩
  intro x y h
  apply bits_inj
  intro i
  have g : x.val.testBit i.val = true ↔ y.val.testBit i.val = true := by
    rw [← mem_mask, ← mem_mask, h]
  exact Bool.coe_iff_coe.mp g

def block (n : ℕ) := cut n * cut n
def rest (n : ℕ) := n - cut n
def zone (n : ℕ) := univ.filter fun i : Fin n => i.val < block n

lemma block_sq (n : ℕ) : block n * block n ≤ n := by
  rw [show block n * block n = cut n ^ 4 by unfold block; ring]
  exact cut_pow n

lemma block_le (n : ℕ) : block n ≤ n := (Nat.le_mul_self _).trans (block_sq n)

lemma mem_zone {i : Fin n} : i ∈ zone n ↔ i.val < block n := by simp [zone]

def initial {n : ℕ} (i : Fin (block n)) : Fin n :=
  ⟨i.val, i.isLt.trans_le (block_le _)⟩

lemma init_mem (i : Fin (block n)) : initial i ∈ zone n := mem_zone.mpr i.isLt

lemma zone_card (n : ℕ) : (zone n).card = block n := by
  let f : Fin (block n) → {i // i ∈ zone n} := fun i => ⟨initial i, init_mem i⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j h
      exact Fin.ext (congrArg (fun a : {i // i ∈ zone n} => a.val.val) h)
    · rintro ⟨i,hi⟩
      exact ⟨⟨i.val,mem_zone.mp hi⟩, rfl⟩
  simpa only [Fintype.card_fin, Fintype.card_coe] using
    (Fintype.card_congr (Equiv.ofBijective f bij)).symm

def refMat (n : ℕ) (z : SqBits (block n)) : Matrix n := fun i j =>
  if i ∈ zone n ∧ j ∈ zone n then z.val.testBit (j.val + block n * i.val)
  else decide (i = j)

lemma ref_initial (z : SqBits (block n)) (i j : Fin (block n)) :
    refMat n z (initial i) (initial j) = bitMatrix (block n) z i j :=
  if_pos ⟨init_mem i, init_mem j⟩

lemma ref_unique (r : Matrix n) : ∃! z, Agree (zone n) (refMat n z) r := by
  let p : Matrix (block n) := fun i j => r (initial i) (initial j)
  let z := (bitMatrix (block n)).symm p
  have hz : bitMatrix (block n) z = p := (bitMatrix (block n)).apply_symm_apply p
  refine ⟨z, ?_, ?_⟩
  · intro i hi j hj
    let a : Fin (block n) := ⟨i.val, mem_zone.mp hi⟩
    let b : Fin (block n) := ⟨j.val, mem_zone.mp hj⟩
    exact (congrFun (congrFun hz a) b).symm.trans (ref_initial z a b).symm
  · intro w h
    apply (bitMatrix (block n)).injective
    rw [hz]
    funext i j
    exact (ref_initial w i j).symm.trans (h _ (init_mem i) _ (init_mem j)).symm

lemma ref_order {r : Matrix n} {z : SqBits (block n)}
    (o : IsPartialOrderRel r) (h : Agree (zone n) (refMat n z) r) :
    IsPartialOrderRel (refMat n z) := by
  have core : ∀ i j, refMat n z i j = true → i = j ∨
      (i ∈ zone n ∧ j ∈ zone n ∧ r i j = true) := by
    intro i j e
    by_cases b : i ∈ zone n ∧ j ∈ zone n
    · exact Or.inr ⟨b.1, b.2, (h i b.1 j b.2).trans e⟩
    rw [refMat, if_neg b] at e
    exact Or.inl (of_decide_eq_true e)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ zone n
    · exact (h i hi i hi).symm.trans (o.1 i)
    simp [refMat, hi]
  · intro i j e f
    rcases core i j e with he | ⟨hi,hj,ij⟩
    · exact he
    exact o.2.1 i j ij ((h j hj i hi).trans f)
  · intro i j k e f
    rcases core i j e with he | ⟨hi,_,ij⟩
    · subst j
      exact f
    rcases core j k f with he | ⟨_,hk,jk⟩
    · subst k
      exact e
    exact (h i hi k hk).symm.trans (o.2.2 i j k ij jk)

def Eligible (n : ℕ) (z : SqBits (block n)) (w : Bits n) :=
  mask n w ⊆ zone n ∧ (mask n w).card = cut n ∧ Hom (mask n w) (refMat n z)

def Active (n : ℕ) (z : SqBits (block n)) (w : Bits n) :=
  IsPartialOrderRel (refMat n z) ∧ Eligible n z w ∧
    ∀ v : Bits n, Eligible n z v → w.val ≤ v.val

lemma active_unique {z : SqBits (block n)} (o : IsPartialOrderRel (refMat n z)) :
    ∃! w, Active n z w := by
  classical
  obtain ⟨A, ha, ca, hm⟩ := chooseHom o (cut n) (zone n) (zone_card n).ge
  obtain ⟨w, hw⟩ := mask_surj n A
  let T := univ.filter (Eligible n z)
  have h : T.Nonempty := ⟨w, mem_filter.mpr ⟨mem_univ _, by
    unfold Eligible
    rw [hw]
    exact ⟨ha, ca, hm⟩⟩⟩
  obtain ⟨a, at', hlow⟩ := exists_min_image T Fin.val h
  have ea := (mem_filter.mp at').2
  have le : ∀ v, Eligible n z v → a.val ≤ v.val :=
    fun v hv => hlow v (mem_filter.mpr ⟨mem_univ _, hv⟩)
  exact ⟨a, ⟨o, ea, le⟩, fun b v => Fin.ext (le_antisymm (v.2.2 _ ea) (le _ v.2.1))⟩

end OrderCount

namespace OrderCount
open OMA.S_mo_250194 Finset
variable {n m : ℕ} {A : Finset (Fin n)}

def other (A : Finset (Fin n)) := univ \ A

lemma other_mem {x : Fin n} : x ∈ other A ↔ x ∉ A := by simp [other]

lemma other_card (A : Finset (Fin n)) : (other A).card = n - A.card := by
  rw [other, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]

def prior (A : Finset (Fin n)) (x : Fin n) :=
  (other A).filter fun y => y.val < x.val

def indexOf (A : Finset (Fin n)) (x : Fin n) := (prior A x).card

lemma index_lt {x : Fin n} (hx : x ∈ other A) : indexOf A x < (other A).card := by
  unfold indexOf prior
  apply card_lt_card
  refine ⟨filter_subset _ _, ?_⟩
  intro e
  exact (lt_irrefl x.val) (mem_filter.mp (e hx)).2

lemma index_mono {x y : Fin n} (hx : x ∈ other A) (h : x.val < y.val) :
    indexOf A x < indexOf A y := by
  unfold indexOf prior
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨za,zx⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨za,zx.trans h⟩
  · intro u
    exact (lt_irrefl x.val) (mem_filter.mp (u (mem_filter.mpr ⟨hx,h⟩))).2

def renum (A : Finset (Fin n)) (sz : (other A).card = m) : ↥(other A) ≃ Fin m :=
  finiteEquiv (fun x : ↥(other A) => (⟨indexOf A x.val, (index_lt x.property).trans_eq sz⟩ : Fin m))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro x y h
      have e : indexOf A x.val = indexOf A y.val := congrArg Fin.val h
      rcases lt_trichotomy x.val.val y.val.val with a | a | a
      · exact ((index_mono x.property a).ne e).elim
      · exact Subtype.ext (Fin.ext a)
      exact ((index_mono y.property a).ne e.symm).elim, by
      rw [Fintype.card_coe, Fintype.card_fin, sz]⟩)

def enlarge (A : Finset (Fin n)) (q : Matrix m) : Matrix n := fun x y =>
  if hx : indexOf A x < m then
    if hy : indexOf A y < m then q ⟨_,hx⟩ ⟨_,hy⟩ else false
  else false

lemma enlarge_eq (sz : (other A).card = m) (q : Matrix m) (x y : ↥(other A)) :
    enlarge A q x.val y.val = q (renum A sz x) (renum A sz y) := by
  rw [enlarge, dif_pos ((index_lt x.property).trans_eq sz),
    dif_pos ((index_lt y.property).trans_eq sz)] <;> rfl

lemma outside_unique (sz : (other A).card = m) (r : Matrix n) (o : IsPartialOrderRel r) :
    ∃! q : Orders m, Outside A (enlarge A q.val) r := by
  let e := renum A sz
  let f := fun i => (e.symm i).val
  have inj : Function.Injective f := fun _ _ h => e.symm.injective (Subtype.ext h)
  let q : Orders m := ⟨fun i j => r (f i) (f j),
    fun i => o.1 _, fun i j h g => inj (o.2.1 _ _ h g), fun i j k => o.2.2 _ _ _⟩
  have qeq (x y : ↥(other A)) : q.val (e x) (e y) = r x.val y.val := by
    change r (e.symm (e x)).val (e.symm (e y)).val = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine ⟨q, ?_, ?_⟩
  · intro i hi j hj
    let x : ↥(other A) := ⟨i,other_mem.mpr hi⟩
    let y : ↥(other A) := ⟨j,other_mem.mpr hj⟩
    exact (qeq x y).symm.trans (enlarge_eq sz q.val x y).symm
  · intro p h
    apply Subtype.ext
    funext i j
    obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨y, rfl⟩ := e.surjective j
    exact (enlarge_eq sz p.val x y).symm.trans
      ((h _ (other_mem.mp x.property) _ (other_mem.mp y.property)).symm.trans (qeq x y).symm)

def Piece (n : ℕ) (q : Matrix (rest n)) (z : SqBits (block n)) (w : Bits n)
    (r : Matrix n) :=
  Active n z w ∧ BaseRel (mask n w) (zone n) (refMat n z) (enlarge (mask n w) q) r

lemma piece_unique (r : Matrix n) (o : IsPartialOrderRel r) :
    ∃! b : Orders (rest n) × SqBits (block n) × Bits n,
      Piece n b.1.val b.2.1 b.2.2 r := by
  obtain ⟨z, hg, uz⟩ := ref_unique r
  obtain ⟨w, hw, uw⟩ := active_unique (ref_order o hg)
  have sz : (other (mask n w)).card = rest n := by rw [other_card, hw.2.1.2.1] <;> rfl
  obtain ⟨q, hq, uq⟩ := outside_unique sz r o
  refine ⟨(q,z,w), ⟨hw,o,hg,hq⟩, ?_⟩
  rintro ⟨q',z',w'⟩ h
  change Piece n q'.val z' w' r at h
  have ze := uz z' h.2.2.1
  subst z'
  have we := uw w' h.1
  subst w'
  have qe := uq q' h.2.2.2
  subst q'
  rfl

lemma partition_count (n : ℕ) :
    pos n = ∑ q : Orders (rest n), ∑ z : SqBits (block n), ∑ w : Bits n,
      Nat.card {r // Piece n q.val z w r} := by
  have hu := splitCard (@IsPartialOrderRel n)
    (fun r (b : Orders (rest n) × SqBits (block n) × Bits n) =>
      Piece n b.1.val b.2.1 b.2.2 r) (piece_unique (n := n))
  rw [Nat.card_eq_fintype_card, Fintype.sum_prod_type] at hu
  refine hu.trans ?_
  apply sum_congr rfl
  intro q _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro w _
  have he : (fun r => IsPartialOrderRel r ∧ Piece n q.val z w r) = Piece n q.val z w :=
    funext fun _ => propext ⟨And.right, fun h => ⟨h.2.1,h⟩⟩
  exact congrArg (fun P : Matrix n → Prop => Nat.card (Subtype P)) he

end OrderCount

namespace OrderCount
open OMA.S_mo_250194 Finset

variable {I J : Type} {Γ : Ctx I} {Δ : Ctx J} {φ : J → I}
variable {n m : I → ℕ}

lemma overId (Γ : Ctx I) : Over Γ Γ (fun i => i) := ⟨fun _ => rfl, le_rfl, fun _ _ _ => rfl⟩

lemma Uni.div (h : Uni Γ n) (b : Uni Γ m) (pos : ∀ i, 0 < m i) :
    Uni Γ (fun i => n i / m i) := by
  refine h.succ.unique (fun _ => Nat.lt_succ_of_le (Nat.div_le_self _ _)) ?_
  intro J Δ φ a e ha qa
  have t := qa.mul (b.pull e)
  exact ((t.le (h.pull e)).and
    ((h.pull e).le ((t.add (b.pull e)).sub (Uni.const Δ 1)))).congr
      fun j => (Nat.div_eq_iff (pos (φ j))).symm

lemma Uni.mod (h : Uni Γ n) (b : Uni Γ m) (pos : ∀ i, 0 < m i) :
    Uni Γ (fun i => n i % m i) :=
  (h.sub (b.mul (h.div b pos))).congr fun _ => Nat.mod_eq_sub_mul_div.symm

lemma Uni.eqFin {x y : ∀ i, Fin (n i)} (h : Uni Γ (fun i => (x i).val))
    (g : Uni Γ (fun i => (y i).val)) : Check Γ (fun i => x i = y i) :=
  (h.eq g).congr fun _ => Fin.ext_iff.symm

lemma Check.boolEq {x y : I → Bool} (h : Check Γ (fun i => x i = true))
    (g : Check Γ (fun i => y i = true)) : Check Γ (fun i => x i = y i) :=
  (h.iff g).congr fun _ => Bool.coe_iff_coe

def ReadsSet (Γ : Ctx I) {n : I → ℕ} (A : ∀ i, Finset (Fin (n i))) :=
  ∀ {J : Type} {Δ : Ctx J} {φ : J → I}, Over Γ Δ φ →
    ∀ x : ∀ j, Fin (n (φ j)), Uni Δ (fun j => (x j).val) →
      Check Δ (fun j => x j ∈ A (φ j))

def ReadsMat (Γ : Ctx I) {n : I → ℕ} (Q : ∀ i, Matrix (n i)) :=
  ∀ {J : Type} {Δ : Ctx J} {φ : J → I}, Over Γ Δ φ →
    ∀ x y : ∀ j, Fin (n (φ j)), Uni Δ (fun j => (x j).val) → Uni Δ (fun j => (y j).val) →
      Check Δ (fun j => Q (φ j) (x j) (y j) = true)

def ReadsVec (Γ : Ctx I) {n : I → ℕ} (v : ∀ i, VectorB (n i)) :=
  ∀ {J : Type} {Δ : Ctx J} {φ : J → I}, Over Γ Δ φ →
    ∀ x : ∀ j, Fin (n (φ j)), Uni Δ (fun j => (x j).val) →
      Check Δ (fun j => v (φ j) (x j) = true)

def ReadsPro (Γ : Ctx I) {n : I → ℕ} (u : ∀ i, Profile (n i)) :=
  ∀ {J : Type} {Δ : Ctx J} {φ : J → I}, Over Γ Δ φ →
    ∀ x : ∀ j, Fin (n (φ j)), Uni Δ (fun j => (x j).val) →
      Uni Δ (fun j => (u (φ j) (x j)).val)

variable {A B : ∀ i, Finset (Fin (n i))} {Q : ∀ i, Matrix (n i)}
variable {v : ∀ i, VectorB (n i)} {u : ∀ i, Profile (n i)}

lemma ReadsSet.pull (h : ReadsSet Γ A) (e : Over Γ Δ φ) :
    ReadsSet Δ (fun j => A (φ j)) := fun g => h (e.trans g)
lemma ReadsMat.pull (h : ReadsMat Γ Q) (e : Over Γ Δ φ) :
    ReadsMat Δ (fun j => Q (φ j)) := fun g => h (e.trans g)
lemma ReadsVec.pull (h : ReadsVec Γ v) (e : Over Γ Δ φ) :
    ReadsVec Δ (fun j => v (φ j)) := fun g => h (e.trans g)
lemma ReadsPro.pull (h : ReadsPro Γ u) (e : Over Γ Δ φ) :
    ReadsPro Δ (fun j => u (φ j)) := fun g => h (e.trans g)

lemma ReadsMat.flip (h : ReadsMat Γ Q) :
    ReadsMat Γ (fun i => flipR (Q i)) := fun e x y a b => h e y x b a

lemma ReadsMat.order (h : ReadsMat Γ Q) (b : Uni Γ n) :
    Check Γ (fun i => IsPartialOrderRel (Q i)) := by
  unfold IsPartialOrderRel
  refine Check.and ?_ (Check.and ?_ ?_)
  · apply b.allFin
    intro J Δ φ x e a
    exact h e x x a a
  · apply b.allFin
    intro J Δ φ x e a
    apply (b.pull e).allFin
    intro K Θ ψ y g c
    exact (h (e.trans g) (fun i => x (ψ i)) y (a.pull g) c).imp
      ((h (e.trans g) y (fun i => x (ψ i)) c (a.pull g)).imp ((a.pull g).eqFin c))
  · apply b.allFin
    intro J Δ φ x e a
    apply (b.pull e).allFin
    intro K Θ ψ y g c
    apply (b.pull (e.trans g)).allFin
    intro L Ξ ρ z l d
    exact ((h (e.trans g) (fun i => x (ψ i)) y (a.pull g) c).pull l).imp
      ((h ((e.trans g).trans l) (fun i => y (ρ i)) z (c.pull l) d).imp
        (h ((e.trans g).trans l) (fun i => x (ψ (ρ i))) z (a.pull (g.trans l)) d))

lemma ReadsSet.sub (a : ReadsSet Γ A) (c : ReadsSet Γ B) (b : Uni Γ n) :
    Check Γ (fun i => A i ⊆ B i) := by
  have q := b.allFin (fun i x => x ∈ A i → x ∈ B i)
    (fun x e u => (a e x u).imp (c e x u))
  exact q.congr fun _ => ⟨fun h _ hx => h _ hx, fun h _ hx => h hx⟩

lemma ReadsSet.card (a : ReadsSet Γ A) (b : Uni Γ n) :
    Uni Γ (fun i => (A i).card) := by
  have q := b.sumFin (fun i x => if x ∈ A i then 1 else 0)
    (fun x e u => (a e x u).bin (Bin.const _ 1) (Bin.const _ 0))
  have r : Bin Γ (fun i => (A i).card) := q.congr fun i => by
    rw [← sum_filter]
    simp
  exact r.unary (b.tiny.mono fun i => card_finset_fin_le _)

lemma ReadsSet.index {x : ∀ i, Fin (n i)} (a : ReadsSet Γ A) (b : Uni Γ n)
    (t : Uni Γ (fun i => (x i).val)) : Uni Γ (fun i => indexOf (A i) (x i)) := by
  have k : ReadsSet Γ (fun i => prior (A i) (x i)) := by
    intro J Δ φ e y u
    exact ((a e y u).neg.and (u.lt (t.pull e))).congr fun _ => by
      simp only [prior, mem_filter, other_mem]
  exact k.card b

lemma ReadsMat.enlarge {q : ∀ i, Matrix (m i)} (t : ReadsMat Γ q)
    (a : ReadsSet Γ A) (b : Uni Γ n) (c : Uni Γ m) :
    ReadsMat Γ (fun i => OrderCount.enlarge (A i) (q i)) := by
  intro J Δ φ e x y u v
  have k : Uni Δ (fun j => indexOf (A (φ j)) (x j)) :=
    ReadsSet.index (x := x) (a.pull e) (b.pull e) u
  have l : Uni Δ (fun j => indexOf (A (φ j)) (y j)) :=
    ReadsSet.index (x := y) (a.pull e) (b.pull e) v
  apply ((k.lt (c.pull e)).and (l.lt (c.pull e))).split
  · intro K Θ ψ g h
    have z := t (e.trans g) (fun j => ⟨_,(h j).1⟩) (fun j => ⟨_,(h j).2⟩)
      (k.pull g) (l.pull g)
    refine z.congr ?_
    intro j
    simp only [OrderCount.enlarge, dif_pos (h j).1, dif_pos (h j).2]
  · intro K Θ ψ g h
    refine (Check.const Θ False).congr ?_
    intro j
    by_cases h₁ : indexOf (A (φ (ψ j))) (x (ψ j)) < m (φ (ψ j))
    · have h₂ := fun hy => h j ⟨h₁,hy⟩
      simp only [OrderCount.enlarge, dif_pos h₁, dif_neg h₂, Bool.false_eq_true]
    simp only [OrderCount.enlarge, dif_neg h₁, Bool.false_eq_true]

lemma readsMask {w : ∀ i, Bits (n i)} (a : Bin Γ (fun i => (w i).val)) :
    ReadsSet Γ (fun i => mask (n i) (w i)) := by
  intro K Θ ψ e x u
  exact ((a.pull e).test u).congr fun _ => mem_mask.symm

lemma readsVector {w : ∀ i, Bits (n i)} (a : Bin Γ (fun i => (w i).val)) :
    ReadsVec Γ (fun i => bitVector (n i) (w i)) := by
  intro K Θ ψ e x u
  exact (a.pull e).test u

lemma Uni.blockVal (b : Uni Γ n) : Uni Γ (fun i => block (n i)) :=
  b.cutVal.mul b.cutVal

lemma Uni.zoneSet (b : Uni Γ n) : ReadsSet Γ (fun i => zone (n i)) :=
  fun e _ u => (u.lt (b.blockVal.pull e)).congr fun _ => mem_zone.symm

lemma readsRef {z : ∀ i, SqBits (block (n i))} (b : Uni Γ n)
    (a : Bin Γ (fun i => (z i).val)) : ReadsMat Γ (fun i => refMat (n i) (z i)) := by
  intro J Δ φ e x y u v
  apply ((b.zoneSet e x u).and (b.zoneSet e y v)).split
  · intro K Θ ψ g h
    have k := (a.pull e).test (v.add ((b.blockVal.pull e).mul u))
    exact (k.pull g).congr fun j => by simp only [refMat, if_pos (h j)]
  · intro K Θ ψ g h
    exact ((u.eqFin v).pull g).congr fun j => by
      simp only [refMat, if_neg (h j), decide_eq_true_eq]

end OrderCount

namespace OrderCount
open OMA.S_mo_250194 Finset
variable {I : Type} {Γ : Ctx I} {n : I → ℕ}
variable {A B : ∀ i, Finset (Fin (n i))} {R Q : ∀ i, Matrix (n i)}
variable {u d : ∀ i, Profile (n i)} {v w : ∀ i, VectorB (n i)}

def OnPoint (Γ : Ctx I) {n : I → ℕ} (P : ∀ i, Fin (n i) → Prop) :=
  ∀ {J : Type} {Δ : Ctx J} {φ : J → I} (x : ∀ j, Fin (n (φ j))), Over Γ Δ φ →
    Uni Δ (fun j => (x j).val) → Check Δ (fun j => P (φ j) (x j))

lemma ReadsSet.allIn (h : ReadsSet Γ A) (b : Uni Γ n) (P : ∀ i, Fin (n i) → Prop)
    (t : OnPoint Γ P) : Check Γ (fun i => ∀ x ∈ A i, P i x) :=
  b.allFin (fun i x => x ∈ A i → P i x) fun x e a => (h e x a).imp (t x e a)

lemma ReadsSet.exIn (h : ReadsSet Γ A) (b : Uni Γ n) (P : ∀ i, Fin (n i) → Prop)
    (t : OnPoint Γ P) : Check Γ (fun i => ∃ x ∈ A i, P i x) :=
  b.exFin (fun i x => x ∈ A i ∧ P i x) fun x e a => (h e x a).and (t x e a)

lemma ReadsSet.allOut (h : ReadsSet Γ A) (b : Uni Γ n) (P : ∀ i, Fin (n i) → Prop)
    (t : OnPoint Γ P) : Check Γ (fun i => ∀ x ∉ A i, P i x) :=
  b.allFin (fun i x => x ∉ A i → P i x) fun x e a => (h e x a).neg.imp (t x e a)

lemma ReadsSet.hom (h : ReadsSet Γ A) (b : Uni Γ n) (r : ReadsMat Γ R) :
    Check Γ (fun i => Hom (A i) (R i)) := by
  unfold Hom Flat Line
  apply Check.or
  · apply h.allIn b
    intro J Δ φ x e a
    apply ReadsSet.allIn (h.pull e) (b.pull e)
    intro K Θ ψ y g c
    exact (r (e.trans g) (fun i => x (ψ i)) y (a.pull g) c).imp ((a.pull g).eqFin c)
  · apply h.allIn b
    intro J Δ φ x e a
    apply ReadsSet.allIn (h.pull e) (b.pull e)
    intro K Θ ψ y g c
    exact (r (e.trans g) (fun i => x (ψ i)) y (a.pull g) c).or (r (e.trans g) y (fun i => x (ψ i)) c (a.pull g))

lemma ReadsMat.fav {x y : ∀ i, Fin (n i)} (h : ReadsMat Γ R)
    (a : Uni Γ (fun i => (x i).val)) (b : Uni Γ (fun i => (y i).val)) :
    Check Γ (fun i => Fav (R i) (x i) (y i)) :=
  (h (overId Γ) x y a b).or ((h (overId Γ) y x b a).neg.and (a.le b))

lemma ReadsSet.legal {s : ∀ i, Fin (n i + 1)} (h : ReadsSet Γ A) (b : Uni Γ n)
    (c : Uni Γ (fun i => (s i).val)) : Check Γ (fun i => Legal (A i) (s i)) := by
  unfold Legal Hit
  apply (c.eq (Uni.const Γ 0)).or
  apply h.exIn b
  intro J Δ φ x e a
  exact (c.pull e).eq a.succ

lemma ReadsPro.valid (p : ReadsPro Γ u) (h : ReadsSet Γ A) (b : Uni Γ n) :
    Check Γ (fun i => ValidSide (A i) (u i)) := by
  unfold ValidSide
  apply b.allFin
  intro J Δ φ x e a
  have s := p e x a
  have g := h e x a
  exact (g.imp (s.eq (Uni.const Δ 0))).and
    (g.neg.imp (ReadsSet.legal (s := fun j => u (φ j) (x j)) (h.pull e) (b.pull e) s))

lemma ReadsSet.slot {s : ∀ i, Fin (n i + 1)} {x : ∀ i, Fin (n i)} {P : I → Prop}
    (h : ReadsSet Γ A) (b : Uni Γ n) (r : ReadsMat Γ R)
    (c : Uni Γ (fun i => (s i).val)) (a : Uni Γ (fun i => (x i).val))
    (t : Check Γ P) : Check Γ (fun i => Slot (A i) (R i) (s i) (x i) (P i)) := by
  unfold Slot Hit
  apply Check.and
  · apply t.imp
    apply h.exIn b
    intro J Δ φ y e v'
    exact ((c.pull e).eq v'.succ).and (ReadsMat.fav (r.pull e) (a.pull e) v')
  · apply h.allIn b
    intro J Δ φ y e v'
    exact ((c.pull e).eq v'.succ).imp ((r e (fun j => x (φ j)) y (a.pull e) v').imp (t.pull e))

lemma readsCompatible (b : Uni Γ n) (h : ReadsSet Γ A) (r : ReadsMat Γ R)
    (p : ReadsPro Γ u) (q : ReadsPro Γ d) :
    Check Γ (fun i => Compatible (A i) (R i) (u i) (d i)) := by
  unfold Compatible Hit
  apply h.allOut b
  intro J Δ φ x e a
  have pu := p e x a
  have qd := q e x a
  apply ReadsSet.allIn (h.pull e) (b.pull e)
  intro K Θ ψ y g c
  apply ReadsSet.allIn (h.pull (e.trans g)) (b.pull (e.trans g))
  intro L Ξ ρ z l f
  have cc := c.pull l
  exact ((pu.pull (g.trans l)).eq cc.succ).imp
    (((qd.pull (g.trans l)).eq f.succ).imp
      ((r ((e.trans g).trans l) (fun i => y (ρ i)) z cc f).and (cc.eqFin f).neg))

set_option maxHeartbeats 800000 in
lemma readsGuard (b : Uni Γ n) (h : ReadsSet Γ A) (t : ReadsSet Γ B)
    (r : ReadsMat Γ R) (q : ReadsMat Γ Q) (p : ReadsPro Γ u) (s : ReadsPro Γ d) :
    Check Γ (fun i => Guard (A i) (B i) (R i) (Q i) (u i) (d i)) := by
  unfold Guard
  refine Check.and ?_ (Check.and ?_ (Check.and ?_ (Check.and ?_
    ((p.valid h b).and ((s.valid h b).and (readsCompatible b h r p s))))))
  · apply h.allOut b
    intro J Δ φ x e a
    exact q e x x a a
  · apply h.allOut b
    intro J Δ φ x e a
    apply ReadsSet.allOut (h.pull e) (b.pull e)
    intro K Θ ψ y g c
    exact (q (e.trans g) (fun i => x (ψ i)) y (a.pull g) c).imp
      ((q (e.trans g) y (fun i => x (ψ i)) c (a.pull g)).imp ((a.pull g).eqFin c))
  · apply h.allOut b
    intro J Δ φ x e a
    apply ReadsSet.allOut (h.pull e) (b.pull e)
    intro K Θ ψ y g c
    apply ReadsSet.allOut (h.pull (e.trans g)) (b.pull (e.trans g))
    intro L Ξ ρ z l f
    exact ((q (e.trans g) (fun i => x (ψ i)) y (a.pull g) c).pull l).imp
      ((q ((e.trans g).trans l) (fun i => y (ρ i)) z (c.pull l) f).imp
        (q ((e.trans g).trans l) (fun i => x (ψ (ρ i))) z (a.pull (g.trans l)) f))
  · apply h.allOut b
    intro J Δ φ x e a
    apply ReadsSet.allOut (h.pull e) (b.pull e)
    intro K Θ ψ y g c
    exact ((t e x a).pull g).imp ((t (e.trans g) y c).imp
      ((q (e.trans g) (fun i => x (ψ i)) y (a.pull g) c).boolEq (r (e.trans g) (fun i => x (ψ i)) y (a.pull g) c)))

lemma readsFace {x : ∀ i, Fin (n i)} (b : Uni Γ n) (h : ReadsSet Γ A) (t : ReadsSet Γ B)
    (r : ReadsMat Γ R) (q : ReadsMat Γ Q) (p : ReadsPro Γ u)
    (a : Uni Γ (fun i => (x i).val)) (k : ReadsVec Γ v) :
    Check Γ (fun i => Face (A i) (B i) (R i) (Q i) (u i) (x i) (v i)) := by
  unfold Face
  refine Check.and ?_ (Check.and ?_ ?_)
  · apply t.allIn b
    intro J Δ φ y e c
    exact (k e y c).boolEq (r e (fun j => x (φ j)) y (a.pull e) c)
  · apply h.allOut b
    intro J Δ φ y e c
    exact ReadsSet.slot (h.pull e) (b.pull e) (r.pull e) (p e y c) (a.pull e) (k e y c)
  · apply h.allOut b
    intro J Δ φ y e c
    apply ReadsSet.allOut (h.pull e) (b.pull e)
    intro K Θ ψ z g f
    exact ((k e y c).pull g).imp ((q (e.trans g) (fun i => y (ψ i)) z (c.pull g) f).imp (k (e.trans g) z f))

lemma ReadsVec.empty (k : ReadsVec Γ v) (b : Uni Γ n) :
    Check Γ (fun i => ∀ x, v i x = false) := by
  apply b.allFin
  intro J Δ φ y e c
  exact (k e y c).neg.congr fun _ => Bool.eq_false_iff.symm

lemma readsRow {x : ∀ i, Fin (n i)} (b : Uni Γ n) (h : ReadsSet Γ A) (t : ReadsSet Γ B)
    (r : ReadsMat Γ R) (q : ReadsMat Γ Q) (p : ReadsPro Γ u) (s : ReadsPro Γ d)
    (a : Uni Γ (fun i => (x i).val)) (k : ReadsVec Γ v) (l : ReadsVec Γ w) :
    Check Γ (fun i => Row (A i) (B i) (R i) (Q i) (u i) (d i) (x i) (v i, w i)) := by
  unfold Row
  have f := h (overId Γ) x a
  refine (f.neg.imp ((k.empty b).and (l.empty b))).and (f.imp
    ((readsFace (x := x) b h t r q p a k).and ((readsFace (x := x) b h t r.flip q.flip s a l).and ?_)))
  apply h.allOut b
  intro J Δ φ y e c
  apply ReadsSet.allOut (h.pull e) (b.pull e)
  intro K Θ ψ z g j
  exact ((l e y c).pull g).imp
    ((k (e.trans g) z j).imp (q (e.trans g) (fun i => y (ψ i)) z (c.pull g) j))

end OrderCount

namespace OrderCount
open OMA.S_mo_250194 Finset

variable {I J : Type} {Γ : Ctx I} {Δ : Ctx J} {φ : J → I}
variable {n : I → ℕ}

def Under (Γ : Ctx I) (n : I → ℕ) := ∀ i, n i ≤ Γ.n i

lemma Under.pull (b : Under Γ n) (e : Over Γ Δ φ) : Under Δ (fun j => n (φ j)) :=
  fun j => (b (φ j)).trans_eq (e.size j).symm

lemma Under.sub {m : I → ℕ} (b : Under Γ n) (le : ∀ i, m i ≤ n i) : Under Γ m :=
  fun i => (le i).trans (b i)

lemma Under.rows (b : Under Γ n) (u : Uni Γ n) : Uni Γ (fun i => 2 ^ n i) :=
  u.exp2 ((Tiny.base Γ).mono fun i =>
    (Nat.pow_le_pow_right (by decide : 0 < 2) (b i)).trans (bitBudget _))

lemma Under.pow {a : I → ℕ} (b : Under Γ n) (u : Uni Γ n) (v : Uni Γ a)
    (le : ∀ i, a i ≤ n i) : Uni Γ (fun i => (n i + 1) ^ a i) := by
  apply (u.succ.binary.pow v).unary
  apply (Tiny.base Γ).mono
  intro i
  have h := b i
  have g := le i
  exact (Nat.pow_le_pow_left (by omega : n i + 1 ≤ Γ.n i + 2) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega : a i ≤ Γ.n i + 2))

lemma readsProfile (b : Under Γ n) (u : Uni Γ n)
    {z : ∀ i, Fin ((n i+1) ^ n i)} (q : Uni Γ (fun i => (z i).val)) :
    ReadsPro Γ (fun i => (finFunctionFinEquiv (n := n i) (m := n i+1)).symm (z i)) := by
  intro J Δ φ e x v
  have t := (b.pull e).pow (u.pull e) v (fun j => (x j).isLt.le)
  exact ((q.pull e).div t (fun _ => by positivity)).mod (u.pull e).succ
    (fun _ => Nat.succ_pos _)

lemma sumVectors (b : Under Γ n) (u : Uni Γ n) (F : ∀ i, VectorB (n i) → ℕ)
    (h : ∀ {J : Type} {Δ : Ctx J} {φ : J → I} (v : ∀ j, VectorB (n (φ j))),
      Over Γ Δ φ → ReadsVec Δ v → Bin Δ (fun j => F (φ j) (v j))) :
    Bin Γ (fun i => ∑ v, F i v) := by
  refine ((b.rows u).sumFin (fun i v => F i (bitVector (n i) v)) ?_).congr ?_
  · intro J Δ φ a e q
    exact h _ e (readsVector (w := a) q.binary)
  · intro i
    exact (bitVector (n i)).sum_comp (F i)

lemma sumProfiles (b : Under Γ n) (u : Uni Γ n) (F : ∀ i, Profile (n i) → ℕ)
    (h : ∀ {J : Type} {Δ : Ctx J} {φ : J → I} (v : ∀ j, Profile (n (φ j))),
      Over Γ Δ φ → ReadsPro Δ v → Bin Δ (fun j => F (φ j) (v j))) :
    Bin Γ (fun i => ∑ v, F i v) := by
  let enc := fun i => (finFunctionFinEquiv (n := n i) (m := n i+1)).symm
  refine ((b.pow u u (fun _ => le_rfl)).sumFin (fun i v => F i (enc i v)) ?_).congr ?_
  · intro J Δ φ a e q
    exact h _ e (readsProfile (z := a) (b.pull e) (u.pull e) q)
  · intro i
    exact (enc i).sum_comp (F i)

lemma starsCard (b : Under Γ n) (u : Uni Γ n) (P : ∀ i, Star (n i) → Prop)
    (h : ∀ {J : Type} {Δ : Ctx J} {φ : J → I} (v w : ∀ j, VectorB (n (φ j))),
      Over Γ Δ φ → ReadsVec Δ v → ReadsVec Δ w → Check Δ (fun j => P (φ j) (v j,w j))) :
    Bin Γ (fun i => Nat.card {v // P i v}) := by
  classical
  have g : Bin Γ (fun i => ∑ v, ∑ w, if P i (v,w) then 1 else 0) := by
    apply sumVectors b u
    intro J Δ φ v e c
    apply sumVectors (b.pull e) (u.pull e)
    intro K Θ ψ w f d
    exact (h _ w (e.trans f) (c.pull f) d).bin (Bin.const _ 1) (Bin.const _ 0)
  refine g.congr ?_
  intro i
  rw [cardSum (P i), Fintype.sum_prod_type]

variable {A B : ∀ i, Finset (Fin (n i))} {R Q : ∀ i, Matrix (n i)}
variable {p s : ∀ i, Profile (n i)}

lemma rowCount {x : ∀ i, Fin (n i)} (b : Under Γ n) (t : Uni Γ n)
    (a : ReadsSet Γ A) (c : ReadsSet Γ B) (r : ReadsMat Γ R) (q : ReadsMat Γ Q)
    (hp : ReadsPro Γ p) (hs : ReadsPro Γ s) (hx : Uni Γ (fun i => (x i).val)) :
    Bin Γ (fun i => Nat.card {v // Row (A i) (B i) (R i) (Q i) (p i) (s i) (x i) v}) := by
  apply starsCard b t
  intro J Δ φ v w e hv hw
  exact readsRow (x := fun j => x (φ j)) (t.pull e) (a.pull e) (c.pull e) (r.pull e) (q.pull e)
    (hp.pull e) (hs.pull e) (hx.pull e) hv hw

lemma profileTerm (b : Under Γ n) (t : Uni Γ n)
    (a : ReadsSet Γ A) (c : ReadsSet Γ B) (r : ReadsMat Γ R) (q : ReadsMat Γ Q)
    (hp : ReadsPro Γ p) (hs : ReadsPro Γ s)
    [∀ i, Decidable (Guard (A i) (B i) (R i) (Q i) (p i) (s i))] :
    Bin Γ (fun i => if Guard (A i) (B i) (R i) (Q i) (p i) (s i) then
      ∏ x, Nat.card {v // Row (A i) (B i) (R i) (Q i) (p i) (s i) x v} else 0) := by
  refine (readsGuard t a c r q hp hs).bin ?_ (Bin.const _ 0)
  apply t.prodFin
  intro J Δ φ x e hx
  exact rowCount (x := x) (b.pull e) (t.pull e) (a.pull e) (c.pull e)
    (r.pull e) (q.pull e) (hp.pull e) (hs.pull e) hx

lemma baseCount (b : Under Γ n) (t : Uni Γ n)
    (a : ReadsSet Γ A) (c : ReadsSet Γ B) (r : ReadsMat Γ R) (q : ReadsMat Γ Q)
    (o : ∀ i, IsPartialOrderRel (R i)) (h : ∀ i, Hom (A i) (R i)) (sub : ∀ i, A i ⊆ B i) :
    Bin Γ (fun i => Nat.card {v // BaseRel (A i) (B i) (R i) (Q i) v}) := by
  classical
  have g : Bin Γ (fun i => ∑ p : Profile (n i), ∑ s : Profile (n i),
      if Guard (A i) (B i) (R i) (Q i) p s then
        ∏ x, Nat.card {v // Row (A i) (B i) (R i) (Q i) p s x v} else 0) := by
    apply sumProfiles b t
    intro J Δ φ v e hv
    apply sumProfiles (b.pull e) (t.pull e)
    intro K Θ ψ w f hw
    exact profileTerm (b.pull (e.trans f)) (t.pull (e.trans f))
      (a.pull (e.trans f)) (c.pull (e.trans f)) (r.pull (e.trans f))
      (q.pull (e.trans f)) (hv.pull f) hw
  exact g.congr fun i => (baseSum (o i) (h i) (sub i) (Q i)).symm

end OrderCount

namespace OrderCount
open OMA.S_mo_250194 Finset

variable {I : Type} {Γ : Ctx I} {n : I → ℕ}
variable {z : ∀ i, SqBits (block (n i))} {w : ∀ i, Bits (n i)}
variable {q : ∀ i, Matrix (rest (n i))}

lemma readEligible (b : Uni Γ n) (c : Uni Γ (fun i => (z i).val))
    (a : Uni Γ (fun i => (w i).val)) :
    Check Γ (fun i => Eligible (n i) (z i) (w i)) := by
  have h : ReadsSet Γ (fun i => mask (n i) (w i)) :=
    readsMask (I := I) (n := n) (w := w) a.binary
  exact (h.sub b.zoneSet b).and (((h.card b).eq b.cutVal).and
    (h.hom b (readsRef (z := z) b c.binary)))

lemma readActive (t : Under Γ n) (b : Uni Γ n) (c : Uni Γ (fun i => (z i).val))
    (a : Uni Γ (fun i => (w i).val)) :
    Check Γ (fun i => Active (n i) (z i) (w i)) := by
  unfold Active
  refine (ReadsMat.order (readsRef (z := z) b c.binary) b).and ((readEligible (z := z) (w := w) b c a).and ?_)
  apply (t.rows b).allFin
  intro J Δ φ v e hv
  exact (readEligible (z := fun j => z (φ j)) (w := v) (b.pull e) (c.pull e) hv).imp
    ((a.pull e).le hv)

lemma Uni.restVal (b : Uni Γ n) : Uni Γ (fun i => rest (n i)) := b.sub b.cutVal

lemma pieceCount (t : Under Γ n) (b : Uni Γ n) (r : ReadsMat Γ q)
    (c : Uni Γ (fun i => (z i).val)) (a : Uni Γ (fun i => (w i).val)) :
    Bin Γ (fun i => Nat.card {v // Piece (n i) (q i) (z i) (w i) v}) := by
  have h : ReadsSet Γ (fun i => mask (n i) (w i)) :=
    readsMask (I := I) (n := n) (w := w) a.binary
  have k : ReadsMat Γ (fun i => refMat (n i) (z i)) := readsRef (z := z) b c.binary
  have f : ReadsMat Γ (fun i => OrderCount.enlarge (mask (n i) (w i)) (q i)) :=
    ReadsMat.enlarge (A := fun i => mask (n i) (w i)) r h b b.restVal
  apply (readActive (z := z) (w := w) t b c a).select
  · intro J Δ φ e ha
    have bz : ReadsSet Δ (fun j => zone (n (φ j))) :=
      ReadsSet.pull (n := n) (A := fun i => zone (n i)) (b.zoneSet) e
    have y := baseCount
      (A := fun j => mask (n (φ j)) (w (φ j)))
      (B := fun j => zone (n (φ j)))
      (R := fun j => refMat (n (φ j)) (z (φ j)))
      (Q := fun j => OrderCount.enlarge (mask (n (φ j)) (w (φ j))) (q (φ j)))
      (t.pull e) (b.pull e) (h.pull e) bz
      (k.pull e) (f.pull e) (fun j => (ha j).1)
      (fun j => (ha j).2.1.2.2) (fun j => (ha j).2.1.1)
    refine y.congr ?_
    intro j
    simp only [Piece, ha j, true_and]
  · intro J Δ φ e ha
    refine (Bin.const Δ 0).congr ?_
    intro j
    exact (cardZero (P := Piece (n (φ j)) (q (φ j)) (z (φ j)) (w (φ j)))
      (fun _ v => ha j v.1)).symm

lemma weightCount (t : Under Γ n) (b : Uni Γ n) (r : ReadsMat Γ q) :
    Bin Γ (fun i => ∑ z : SqBits (block (n i)), ∑ w : Bits (n i),
      Nat.card {v // Piece (n i) (q i) z w v}) := by
  have h := (t.sub (fun i => block_sq (n i))).rows (b.blockVal.mul b.blockVal)
  apply h.sumFin
  intro J Δ φ z e c
  apply ((t.rows b).pull e).sumFin
  intro K Θ ψ w f a
  exact pieceCount (z := fun j => z (ψ j)) (w := w)
    (t.pull (e.trans f)) (b.pull (e.trans f)) (r.pull (e.trans f)) (c.pull f) a

end OrderCount

namespace OrderCount
open OMA.S_mo_250194 Finset

def ceilingCode (m : ℕ) := 2 ^ (m*m)

def recover (m z : ℕ) : Matrix m := fun i j =>
  decide (i = j) || z.testBit (j.val + m * i.val)

def Good (m z : ℕ) :=
  (∀ i : Fin m, z.testBit (i.val + m * i.val) = false) ∧ IsPartialOrderRel (recover m z)

instance (m : ℕ) : DecidablePred (Good m) := fun z => by unfold Good; infer_instance

def codes (m : ℕ) := (range (ceilingCode m)).filter (Good m)

lemma codeMem {m z : ℕ} : z ∈ codes m ↔ z < ceilingCode m ∧ Good m z := by
  rw [codes, mem_filter, mem_range]

lemma zeroMem (m : ℕ) : 0 ∈ codes m := by
  rw [codeMem]
  refine ⟨by unfold ceilingCode; positivity, fun _ => by simp, ?_⟩
  have idRel (x y : Fin m) : recover m 0 x y = true ↔ x = y := by simp [recover]
  exact ⟨fun i => (idRel i i).mpr rfl, fun i j h _ => (idRel i j).mp h,
    fun i j l h g => (idRel i l).mpr (((idRel i j).mp h).trans ((idRel j l).mp g))⟩

def lowerMat {m : ℕ} (r : Matrix m) : Matrix m := fun i j => if i = j then false else r i j

lemma lower_recover {m z : ℕ} (hz : z ∈ codes m) (i j : Fin m) :
    lowerMat (recover m z) i j = z.testBit (j.val + m*i.val) := by
  by_cases e : i = j
  · subst j
    rw [lowerMat, if_pos rfl, (codeMem.mp hz).2.1]
  simp [lowerMat, recover, e]

lemma recover_surj (m : ℕ) (r : Orders m) :
    ∃ z ∈ codes m, recover m z = r.val := by
  let x := (bitMatrix m).symm (lowerMat r.val)
  have he (i j : Fin m) : x.val.testBit (j.val + m*i.val) = lowerMat r.val i j :=
    congrFun (congrFun ((bitMatrix m).apply_symm_apply (lowerMat r.val)) i) j
  have eq : recover m x.val = r.val := by
    funext i j
    by_cases h : i = j
    · subst j
      simp [recover, r.property.1]
    simp [recover, he i j, lowerMat, h]
  refine ⟨x.val, codeMem.mpr ⟨x.isLt, ?_, ?_⟩, eq⟩
  · intro i
    rw [he i i, lowerMat, if_pos rfl]
  · rw [eq]
    exact r.property

def codeOrders (m : ℕ) : ↥(codes m) ≃ Orders m := by
  let f : ↥(codes m) → Orders m :=
    fun x => ⟨recover m x.val, (codeMem.mp x.property).2.2⟩
  apply finiteEquiv f
  constructor
  · intro x y h
    have e : recover m x.val = recover m y.val := congrArg Subtype.val h
    let a : SqBits m := ⟨_, (codeMem.mp x.property).1⟩
    let b : SqBits m := ⟨_, (codeMem.mp y.property).1⟩
    have he : a = b := by
      apply (bitMatrix m).injective
      funext i j
      change x.val.testBit (j.val + m*i.val) = y.val.testBit (j.val + m*i.val)
      rw [← lower_recover x.property, ← lower_recover y.property, e]
    exact Subtype.ext (congrArg Fin.val he)
  · intro r
    obtain ⟨x, hx, he⟩ := recover_surj m r
    exact ⟨⟨x,hx⟩, Subtype.ext he⟩

lemma code_card (m : ℕ) : (codes m).card = pos m := by
  simpa only [Fintype.card_coe, pos, Orders] using Fintype.card_congr (codeOrders m)

lemma code_partition (n : ℕ) :
    pos n = ∑ x ∈ codes (rest n), ∑ z : SqBits (block n), ∑ w : Bits n,
      Nat.card {r // Piece n (recover (rest n) x) z w r} := by
  rw [partition_count n, ← Finset.sum_coe_sort (s := codes (rest n))]
  exact ((codeOrders (rest n)).sum_comp (fun q => ∑ z : SqBits (block n), ∑ w : Bits n,
    Nat.card {r // Piece n q.val z w r})).symm

def zeroLow (y k : ℕ) := top y k * 2 ^ k

lemma zeroLow_bit (y k j : ℕ) :
    (zeroLow y k).testBit j = (decide (k ≤ j) && y.testBit j) := by
  rw [zeroLow, top, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  by_cases h : k ≤ j
  · rw [Nat.sub_add_cancel h]
  simp [h]

lemma zeroLow_le (y k : ℕ) : zeroLow y k ≤ y := Nat.div_mul_le_self y _

lemma zeroLow_matrix (m y s : ℕ) (i j : Fin m) :
    recover m (zeroLow y (s*m)) i j =
      (if s ≤ i.val then recover m y i j else decide (i = j)) := by
  unfold recover
  rw [zeroLow_bit]
  by_cases h : s ≤ i.val
  · have hh : s*m ≤ j.val + m*i.val := by
      rw [mul_comm s]
      exact (Nat.mul_le_mul_left m h).trans (Nat.le_add_left _ _)
    simp [h, hh]
  have hh : j.val + m*i.val < s*m := by
    calc
      _ < m + m*i.val := Nat.add_lt_add_right j.isLt _
      _ = (i.val+1)*m := by ring
      _ ≤ s*m := Nat.mul_le_mul_right m (by omega)
  simp [h, not_le.mpr hh]

lemma zeroLow_valid {m y : ℕ} (hy : y ∈ codes m) (s : ℕ) :
    zeroLow y (s*m) ∈ codes m := by
  obtain ⟨ltc, diag, o⟩ := codeMem.mp hy
  have sub (i j : Fin m) (h : recover m (zeroLow y (s*m)) i j = true) :
      recover m y i j = true := by
    rw [zeroLow_matrix] at h
    split at h
    · exact h
    rw [of_decide_eq_true h]
    exact o.1 _
  refine codeMem.mpr ⟨(zeroLow_le _ _).trans_lt ltc, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [zeroLow_bit, diag i, Bool.and_false]
  · intro i
    simp [recover]
  · intro i j h g
    exact o.2.1 _ _ (sub i j h) (sub j i g)
  · intro i j l h g
    by_cases a : s ≤ i.val
    · rw [zeroLow_matrix, if_pos a]
      exact o.2.2 _ _ _ (sub i j h) (sub j l g)
    rw [zeroLow_matrix, if_neg a] at h
    rw [of_decide_eq_true h]
    exact g

end OrderCount

namespace OrderCount
open OMA.S_mo_250194 Finset

def chooseLow (D : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => D
  | k+1 => min (chooseLow D f k) (f k)

lemma choice_le (D : ℕ) (f : ℕ → ℕ) (k : ℕ) : chooseLow D f k ≤ D := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (min_le_left _ _).trans ih

lemma choice_index (D : ℕ) (f : ℕ → ℕ) {k j : ℕ} (hj : j < k) : chooseLow D f k ≤ f j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [chooseLow]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with e | e
    · subst j
      exact min_le_right _ _
    exact (min_le_left _ _).trans (ih e)

lemma choice_mem (D : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    chooseLow D f k = D ∨ ∃ j < k, chooseLow D f k = f j := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [chooseLow, min_def]
    split
    · rcases ih with h | ⟨j, hj, g⟩
      · exact Or.inl h
      exact Or.inr ⟨j, by omega, g⟩
    exact Or.inr ⟨k, by omega, rfl⟩

def alter (m x i v : ℕ) := (top x ((i+1)*m) * 2^m + v) * 2^(i*m)

def trial (m x i v : ℕ) :=
  let y := alter m x i v
  if x < y ∧ y ∈ codes m then y else ceilingCode m

def nextCode (m x : ℕ) :=
  chooseLow (ceilingCode m) (fun i => chooseLow (ceilingCode m) (trial m x i) (2^m)) m

variable {m x y : ℕ}

lemma boundary (m x y : ℕ) (h : x < y) (k : ℕ) (eq : top x (k*m) = top y (k*m)) :
    ∃ i < k, top x (i*m) < top y (i*m) ∧ top x ((i+1)*m) = top y ((i+1)*m) := by
  induction k with
  | zero =>
    simp only [zero_mul, top_zero] at eq
    exact (h.ne eq).elim
  | succ k ih =>
    by_cases he : top x (k*m) = top y (k*m)
    · obtain ⟨i, hi, u, v⟩ := ih he
      exact ⟨i, by omega, u, v⟩
    exact ⟨k, Nat.lt_succ_self _, lt_of_le_of_ne (Nat.div_le_div_right h.le) he, eq⟩

lemma trial_cover (h : x < y) (hy : y ∈ codes m) :
    ∃ i < m, ∃ v < 2 ^ m, trial m x i v ≤ y := by
  have hy' := (codeMem.mp hy).1
  have eq : top x (m*m) = top y (m*m) :=
    (Nat.div_eq_of_lt (h.trans hy')).trans (Nat.div_eq_of_lt hy').symm
  obtain ⟨i, hi, lt, e⟩ := boundary m x y h m eq
  let v := top y (i*m) % 2 ^ m
  have hv : v < 2 ^ m := Nat.mod_lt (top y (i*m)) (by positivity : 0 < 2 ^ m)
  have ha : alter m x i v = zeroLow y (i*m) := by
    unfold alter zeroLow
    rw [e]
    have d : top y ((i+1)*m) = top y (i*m) / 2 ^ m := by
      unfold top
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.succ_mul]
    rw [d, Nat.add_comm (_ * _) v]
    unfold v
    rw [Nat.mod_add_div']
  have lo : x < zeroLow y (i*m) :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (i*m))).mp lt
  refine ⟨i, hi, v, hv, ?_⟩
  simp only [trial, ha, if_pos (And.intro lo (zeroLow_valid hy i))]
  exact zeroLow_le _ _

lemma next_le (h : x < y) (hy : y ∈ codes m) : nextCode m x ≤ y := by
  obtain ⟨i, hi, v, hv, le⟩ := trial_cover h hy
  unfold nextCode
  exact (choice_index _ _ hi).trans ((choice_index _ _ hv).trans le)

lemma next_cases (m x : ℕ) :
    nextCode m x = ceilingCode m ∨ (x < nextCode m x ∧ nextCode m x ∈ codes m) := by
  unfold nextCode
  rcases choice_mem (ceilingCode m)
      (fun i => chooseLow (ceilingCode m) (trial m x i) (2^m)) m with e | ⟨i, _, e⟩
  · exact Or.inl e
  rw [e]
  rcases choice_mem (ceilingCode m) (trial m x i) (2^m) with g | ⟨v, _, g⟩
  · exact Or.inl g
  rw [g]
  simp only [trial]
  split
  next h => exact Or.inr h
  next => exact Or.inl rfl

lemma next_gt (h : x ∈ codes m) : x < nextCode m x := by
  rcases next_cases m x with e | u
  · exact (codeMem.mp h).1.trans_eq e.symm
  exact u.1

variable {I : Type} {Γ : Ctx I} {b c : I → ℕ}

lemma Uni.low (u : Uni Γ b) (v : Bin Γ c) (f : I → ℕ → ℕ) (h : Each Γ b f) :
    Bin Γ (fun i => chooseLow (c i) (f i) (b i)) := by
  refine u.upBin (fun i j => chooseLow (c i) (f i) j) v v.tiny
    (fun _ _ _ => Nat.size_le_size (choice_le _ _ _)) ?_
  intro J Δ φ a e ha q g
  exact g.min (h a e ha q)

lemma readsRecover (u : Uni Γ b) (z : Bin Γ c) :
    ReadsMat Γ (fun i => recover (b i) (c i)) := by
  intro J Δ φ e x y a t
  exact ((a.eqFin t).or ((z.pull e).test (t.add ((u.pull e).mul a)))).congr
    fun _ => by simp [recover]

lemma Uni.capVal (u : Uni Γ b) : Bin Γ (fun i => ceilingCode (b i)) :=
  (Bin.const Γ 2).pow (u.mul u)

lemma checkCode (u : Uni Γ b) (z : Bin Γ c) :
    Check Γ (fun i => c i ∈ codes (b i)) := by
  refine Check.congr (P := fun i => c i < ceilingCode (b i) ∧ Good (b i) (c i))
    ?_ (fun _ => codeMem.symm)
  unfold Good
  refine (z.lt u.capVal).and (Check.and ?_ (ReadsMat.order (readsRecover u z) u))
  apply u.allFin
  intro J Δ φ a e t
  exact ((z.pull e).test (t.add ((u.pull e).mul t))).neg.congr
    fun _ => Bool.eq_false_iff.symm

lemma binTrial {j v : I → ℕ} (u : Uni Γ b) (z : Bin Γ c) (a : Uni Γ j) (t : Uni Γ v) :
    Bin Γ (fun i => trial (b i) (c i) (j i) (v i)) := by
  have r : Bin Γ (fun i => alter (b i) (c i) (j i) (v i)) :=
    (((z.shr (a.succ.mul u)).mul ((Bin.const Γ 2).pow u)).add t.binary).mul
      ((Bin.const Γ 2).pow (a.mul u))
  exact ((z.lt r).and (checkCode u r)).bin r u.capVal

lemma binNext (t : Under Γ b) (u : Uni Γ b) (z : Bin Γ c) :
    Bin Γ (fun i => nextCode (b i) (c i)) := by
  unfold nextCode
  apply u.low u.capVal
  intro J Δ φ a e ha q
  apply ((t.rows u).pull e).low (u.capVal.pull e)
  intro K Θ ψ j g hj d
  exact binTrial (u.pull (e.trans g)) (z.pull (e.trans g)) (q.pull g) d

end OrderCount

namespace OrderCount
open OMA.S_mo_250194 Finset

def cursor (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => nextCode m (cursor m j)

def passed (m j : ℕ) := (codes m).filter (fun x => x < cursor m j)

variable {m j : ℕ}

lemma mem_passed {x : ℕ} : x ∈ passed m j ↔ x ∈ codes m ∧ x < cursor m j := by
  simp [passed]

lemma cursor_cases (m j : ℕ) : cursor m j = ceilingCode m ∨ cursor m j ∈ codes m := by
  cases j with
  | zero => exact Or.inr (zeroMem m)
  | succ j =>
    rw [cursor]
    exact (next_cases m _).imp id And.right

lemma cursor_bound (m j : ℕ) : cursor m j ≤ ceilingCode m :=
  (cursor_cases m j).elim Eq.le fun h => (codeMem.mp h).1.le

lemma passed_not (m j : ℕ) : cursor m j ∉ passed m j :=
  fun h => (lt_irrefl _) (mem_filter.mp h).2

lemma passed_step (h : cursor m j ∈ codes m) :
    passed m (j+1) = insert (cursor m j) (passed m j) := by
  ext x
  rw [mem_passed, Finset.mem_insert, mem_passed, cursor]
  constructor
  · rintro ⟨hx, hl⟩
    rcases lt_trichotomy x (cursor m j) with g | g | g
    · exact Or.inr ⟨hx, g⟩
    · exact Or.inl g
    exact (hl.not_ge (next_le g hx)).elim
  · rintro (rfl | ⟨hx,g⟩)
    · exact ⟨h, next_gt h⟩
    exact ⟨hx, g.trans (next_gt h)⟩

lemma passed_zero (m : ℕ) : passed m 0 = ∅ := by simp [passed, cursor]

lemma passed_cap (h : cursor m j = ceilingCode m) : passed m j = codes m := by
  unfold passed
  apply filter_true_of_mem
  intro x hx
  rw [h]
  exact (codeMem.mp hx).1

lemma passed_card (hj : j ≤ (codes m).card) : (passed m j).card = j := by
  induction j with
  | zero => rw [passed_zero, card_empty]
  | succ j ih =>
    have p := ih (by omega)
    rcases cursor_cases m j with g | g
    · rw [passed_cap g] at p
      omega
    rw [passed_step g, card_insert_of_notMem (passed_not m j), p]

lemma cursor_mem (hj : j < (codes m).card) : cursor m j ∈ codes m := by
  rcases cursor_cases m j with g | g
  · have h := passed_card hj.le
    rw [passed_cap g] at h
    omega
  exact g

lemma passed_end (m : ℕ) : passed m (codes m).card = codes m :=
  eq_of_subset_of_card_le (filter_subset _ _) (passed_card (m := m) (j := (codes m).card) le_rfl).ge

lemma cursor_end (m : ℕ) : cursor m (codes m).card = ceilingCode m := by
  rcases cursor_cases m (codes m).card with g | g
  · exact g
  exact (passed_not m (codes m).card (by rw [passed_end]; exact g)).elim

def cursorWord (m j : ℕ) : Word :=
  if cursor m j = ceilingCode m then [] else true :: (cursor m j).bits

lemma cursorWord_live (hj : j < (codes m).card) :
    cursorWord m j = true :: (cursor m j).bits :=
  if_neg (codeMem.mp (cursor_mem hj)).1.ne

lemma cursorWord_len (m j : ℕ) : (cursorWord m j).length ≤ m*m + 2 := by
  have h := Nat.size_le_size (cursor_bound m j)
  rw [ceilingCode, Nat.size_pow] at h
  unfold cursorWord
  split
  · simp
  rw [List.length_cons, Nat.size_eq_bits_len]
  omega

variable {I : Type} {Γ : Ctx I} {b : I → ℕ}

lemma cursorWord_step (t : Under Γ b) (u : Uni Γ b) (z : I → ℕ → Word) :
    StepOK Γ (fun i => (codes (b i)).card) (fun i => cursorWord (b i)) z
      (fun i => cursorWord (b i)) := by
  intro J Δ φ a e ha q _
  have hx : Bin Δ (fun j => cursor (b (φ j)) (a j)) := by
    unfold Bin
    apply q.tail.congr
    intro j
    dsimp only
    rw [cursorWord_live (ha j)]
    rfl
  have g := binNext (t.pull e) (u.pull e) hx
  exact (g.eq (u.capVal.pull e)).iteW (Quick.nil Δ) (g.raw.cons true)

def Visit (Γ : Ctx I) (F : I → ℕ → ℕ) :=
  ∀ {J : Type} {Δ : Ctx J} {φ : J → I} (x : J → ℕ), Over Γ Δ φ →
    Bin Δ x → Bin Δ (fun j => F (φ j) (x j))

set_option maxHeartbeats 800000 in
lemma traverse (t : Under Γ b) (u : Uni Γ b) (F : I → ℕ → ℕ) (body : Visit Γ F)
    (small : Tiny Γ (fun i => (∑ x ∈ codes (b i), F i x).size)) :
    Timed Γ (fun i => pos (b i) + 1) (fun i => (∑ x ∈ codes (b i), F i x).bits) := by
  let y := fun i j => (∑ x ∈ passed (b i) j, F i x).bits
  let N := fun i => (codes (b i)).card
  have ix : Quick Γ (fun i => cursorWord (b i) 0) := by
    apply (Quick.const Γ [true]).congr
    intro i
    have h : 0 < (codes (b i)).card := card_pos.mpr ⟨0, zeroMem _⟩
    rw [cursorWord_live h, cursor, Nat.zero_bits]
  have iy : Quick Γ (fun i => y i 0) := by
    simpa only [y, passed_zero, sum_empty, Nat.zero_bits] using Quick.nil Γ
  have sx : ShortPath Γ N (fun i => cursorWord (b i)) :=
    ⟨_, (u.tiny.mul u.tiny).add (Tiny.const Γ 2), fun _ _ _ => cursorWord_len _ _⟩
  have sy : ShortPath Γ N y := by
    refine ⟨_, small, ?_⟩
    intro i j _
    unfold y
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le_size (sum_le_sum_of_subset (filter_subset _ _))
  have sy' : StepOK Γ N (fun i => cursorWord (b i)) y y := by
    intro J Δ φ a e ha h g
    have hx : Bin Δ (fun j => cursor (b (φ j)) (a j)) := by
      unfold Bin
      apply h.tail.congr
      intro j
      dsimp only
      rw [cursorWord_live (ha j)]
      rfl
    have hv : Bin Δ (fun j => ∑ x ∈ passed (b (φ j)) (a j), F (φ j) x) := g
    apply ((body (fun j => cursor (b (φ j)) (a j)) e hx).add hv).raw.congr
    intro j
    unfold y
    rw [passed_step (cursor_mem (ha j)), sum_insert (passed_not _ _)]
  have w := loopWithin (N := N) (fun i => cursorWord (b i)) y occupied ix iy sx sy
    (by intro i; simp [N, cursorWord, cursor_end, occupied])
    (by intro i j hj; rw [cursorWord_live hj] <;> rfl) (cursorWord_step t u y) sy'
  have hw := w.timed (W := fun i => pos (b i)+1) (Tiny.const Γ 1)
    (fun i => by simp [N, code_card])
  simpa only [y, N, passed_end] using hw

end OrderCount

namespace OrderCount
open OMA.S_mo_250194 Turing Computability

lemma positive_bits (p : PosNum) : encodePosNum p = (p : ℕ).bits := by
  induction p with
  | one => rw [encodePosNum, PosNum.cast_one', Nat.one_bits]
  | bit0 p ih =>
    rw [encodePosNum, PosNum.cast_bit0, ← two_mul, Nat.bit0_bits _ (PosNum.to_nat_pos p).ne', ih]
  | bit1 p ih =>
    rw [encodePosNum, PosNum.cast_bit1, ← two_mul, Nat.bit1_bits, ih]

lemma binary_bits (p : Num) : encodeNum p = (p : ℕ).bits := by
  cases p with
  | zero => exact Nat.zero_bits.symm
  | pos p => exact positive_bits p

lemma encode_bits (n : ℕ) : encodeNat n = n.bits := by
  exact (binary_bits (n : Num)).trans (congrArg Nat.bits (Num.to_of_nat n))

def source : Ctx ℕ := ⟨fun n => n, 1, fun n => Asm.single n.bits⟩

lemma inputTiny : Tiny source (fun n => n) := Tiny.input source

lemma inputBin : Bin source (fun n => n) := by
  have h : ∀ i, source.mem i 0 = i.bits := by
    intro i
    simp only [source, Asm.single, Function.update_self]
  have len : Tiny source (fun i => (source.mem i 0).length) :=
    inputTiny.size.bits.congr fun i => by rw [h]
  exact (Quick.read source 0 (by decide) len).congr h

lemma answerTiny : Tiny source (fun n => (pos n).size) := by
  apply ((inputTiny.mul inputTiny).add (Tiny.const source 1)).mono
  intro n
  exact (Nat.size_le_size (pos_upper n)).trans (Nat.size_pow (n := n*n)).le

lemma timedCount :
    Timed source (fun n => pos (n - cut n) + 1) (fun n => (pos n).bits) := by
  let val := fun n x => ∑ z : SqBits (block n), ∑ w : Bits n,
    Nat.card {r // Piece n (recover (rest n) x) z w r}
  have u := inputBin.unary inputTiny
  have t : Under source (fun n => n) := fun _ => le_rfl
  have vis : Visit source val := by
    intro J Δ φ x e q
    exact weightCount (t.pull e) (u.pull e) (readsRecover (u.restVal.pull e) q)
  have eq : (fun n => ∑ x ∈ codes (rest n), val n x) = pos :=
    funext fun n => (code_partition n).symm
  have sz : Tiny source (fun n => (∑ x ∈ codes (rest n), val n x).size) :=
    answerTiny.congr fun n => congrArg Nat.size (congrFun eq n).symm
  have g := traverse (t.sub (m := rest) (fun _ => Nat.sub_le _ _)) u.restVal val vis sz
  have out : (fun n => (∑ x ∈ codes (rest n), val n x).bits) = (fun n => (pos n).bits) :=
    funext fun n => congrArg Nat.bits (congrFun eq n)
  rw [out] at g
  exact g

lemma swiftMachine : ∃ A d, Swift A d := by
  obtain ⟨p, d, run⟩ := timedCount 1 le_rfl
  let finishCost := fun n : ℕ => 2 * n.bits.length + 8 * (pos n).bits.length + 3
  have tf : Tiny source finishCost :=
    (((Tiny.const source 2).mul inputTiny.size.bits).add
      ((Tiny.const source 8).mul answerTiny.bits)).add (Tiny.const source 3)
  obtain ⟨e, he⟩ := ((Tiny.base source).pow d).add (tf.add (Tiny.const source 1))
  refine ⟨Asm.alg (.seq p (replaceReg 1 0 2)), e, ?_⟩
  intro n _
  let w := pos (n - cut n) + 1
  let t := w * budget n ^ d
  have ok : FitsMem source n (Asm.single n.bits) := fun _ _ => rfl
  have free : Blank (Asm.single n.bits) 1 := by
    intro i hi
    exact Function.update_of_ne (by omega : i ≠ 0) n.bits (fun _ => ([] : Word))
  have a := run n _ ok free
  have b := runFinish (s := fun _ => []) (r := 0) (x := n.bits) (y := (pos n).bits)
    (fun _ _ => rfl)
  refine ⟨t + finishCost n + 1, Asm.computes ?_, ?_⟩
  · rw [encode_bits, encode_bits]
    exact a.seq b
  · have hw : 1 ≤ w := Nat.succ_pos _
    have h : budget n ^ d + (finishCost n + 1) ≤ budget n ^ e := he n
    change w * budget n ^ d + finishCost n + 1 ≤ w * budget n ^ e
    refine le_trans ?_ (Nat.mul_le_mul_left w h)
    rw [Nat.mul_add, Nat.add_assoc]
    exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right (finishCost n + 1) hw) _

lemma negative : ¬ IsAlgorithmicCounter pos := by
  obtain ⟨A, d, h⟩ := swiftMachine
  exact fun g => notSlow h g.2

end OrderCount

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250194.main) := by
  exact OrderCount.negative
