import OMAStatements.S_de_bruijn_minimum_discrepancy
import Mathlib

/-!
# Reduction de-bruijn-minimum-discrepancy.R2: two letters, three letters and order one are proved here

Credit: @circular-reference-101

Proved in this file:
* `binary`: `k = 2`, every order `n ≥ 1` (Theorem 1 of N. Álvarez, V. Becher, M. Mereb, I. Pajor and
  C. M. Soto, arXiv:2407.17367; the argument below was written for this file, not transcribed);
* `ternary`: `k = 3`, every order `n ≥ 3`. That paper gives `n + 1` for three letters. Desk note 3123154
  (@Cameron-Lyons) reports a different construction, checked there for `n = 4, …, 9`; it is not used here;
* `order_one`: `n = 1`, every alphabet.

What stays open: `H1` (order two, `k ≥ 5`) and `H2` (`k ≥ 4`, `n ≥ 3`). `H2` is the hard part and this
file does not make it easier. For `H1`, @yaosio reports a complete Lean proof (desk note 3167546 and the
branch `cs-open-research` of their fork); it is not used here. The split by `k` and `n` follows desk note 3139007.

Proof of `binary`. Take the register `x ↦ x₂ … xₙ (1 - x₁)`. Along its cycles the number of ones minus
the number of zeros read so far changes exactly as minus the number of ones in the window. Join the
cycles one at a time by exchanging the successors of `0u` and `1u`. Such an exchange shifts the
relation by one, which a depth bit `c` records. Every cycle is closed under complement, so each join
can be made in either direction, and `c` can be kept in `{0, 1}` with `c = 0` at `11…1`. Then
`-c - #ones` stays in `[-n, 0]`, and every block has `|#1 - #0| ≤ n`.

Proof of `ternary`. Letters are added modulo 3. Take the register `x ↦ x₂ … xₙ (x₁ + 1)`, except that after
a constant word `cⁿ⁻¹` the new letter is `x₁ - 1` (and `0`, `1` are exchanged when `c = 1`). For each `a`
let `D a` be the number of `a` minus the number of `a - 1` read so far, and `O a` be `D a` plus the number
of `a` in the window. A step with new letter `b` changes `O` by `e_b - e_(x₁+1)`, so `O` is constant on
the unchanged cycles of the register. The words `aⁱ(a+2)(a+1)ʲ`, `aⁱ(a+1)ʲ` form one first cycle with
explicit offsets. Every other cycle is closed under adding 1 to all letters and may have any offset in
`V = {(0,0,0), (-1,1,0), (0,1,-1)}`. For a join at two words that differ in the first letter, one of its three
translates sends an offset in `V` to an offset in `V`. So cycles can be joined until one is left, and then
each `D a` stays in an interval of length `n`. Two letters out of three are always neighbours modulo 3.
-/

namespace OMA.R_de_bruijn_minimum_discrepancy_R2

open OMA.S_de_bruijn_minimum_discrepancy in
/-- Order two, at least five letters. -/
def H1 : Prop := ∀ k : ℕ, 5 ≤ k → ∃ w : ℕ → Fin k, IsDeBruijn 2 k w ∧
  ∀ s L (a b : Fin k), L ≤ k ^ 2 → occ w a s L ≤ occ w b s L + 2

open OMA.S_de_bruijn_minimum_discrepancy in
/-- At least four letters, order at least three. -/
def H2 : Prop := ∀ n k : ℕ, 3 ≤ n → 4 ≤ k → ∃ w : ℕ → Fin k, IsDeBruijn n k w ∧
  ∀ s L (a b : Fin k), L ≤ k ^ n → occ w a s L ≤ occ w b s L + n

open Equiv

theorem merge_path {α : Type*} [DecidableEq α] (σ : Perm α) (x y : α) (h : ¬ σ.SameCycle x y) (k : ℕ)
    (hk : ∀ j, 0 < j → j < k + 1 → (σ ^ j) y ≠ y) : ((σ * swap x y) ^ (k + 1)) x = (σ ^ (k + 1)) y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih (fun j h0 h1 => hk j h0 (by omega)), Perm.mul_apply,
      swap_apply_of_ne_of_ne, pow_succ' σ (k + 1), Perm.mul_apply]
    · intro e
      exact h (Perm.SameCycle.symm ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact e⟩)
    · exact hk (k + 1) (by omega) (by omega)

theorem merge_xy {α : Type*} [Finite α] [DecidableEq α] (σ : Perm α) (x y : α) (h : ¬ σ.SameCycle x y) :
    (σ * swap x y).SameCycle x y := by
  classical
  have ex : ∃ p, 0 < p ∧ (σ ^ p) y = y := ⟨orderOf σ, orderOf_pos σ, by simp [pow_orderOf_eq_one]⟩
  obtain ⟨p0, p1⟩ := Nat.find_spec ex
  have hm : ∀ j, 0 < j → j < Nat.find ex → (σ ^ j) y ≠ y := fun j h0 h1 h2 => Nat.find_min ex h1 ⟨h0, h2⟩
  obtain ⟨k, hk⟩ : ∃ k, Nat.find ex = k + 1 := ⟨Nat.find ex - 1, by omega⟩
  rw [hk] at p1 hm
  exact ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, merge_path σ x y h k hm, p1]⟩

theorem merge_step {α : Type*} [Finite α] [DecidableEq α] (σ : Perm α) (x y : α) (h : ¬ σ.SameCycle x y) (z : α) :
    (σ * swap x y).SameCycle z (σ z) := by
  have hxy := merge_xy σ x y h
  have one : ∀ v, (σ * swap x y).SameCycle v ((σ * swap x y) v) := fun v => ⟨1, by simp⟩
  by_cases hx : z = x
  · subst hx
    have := one y
    rw [Perm.mul_apply, swap_apply_right] at this
    exact hxy.trans this
  by_cases hy : z = y
  · subst hy
    have := one x
    rw [Perm.mul_apply, swap_apply_left] at this
    exact hxy.symm.trans this
  have := one z
  rwa [Perm.mul_apply, swap_apply_of_ne_of_ne hx hy] at this

theorem merge_mono {α : Type*} [Finite α] [DecidableEq α] (σ : Perm α) (x y : α) (h : ¬ σ.SameCycle x y) {a b : α}
    (hab : σ.SameCycle a b) : (σ * swap x y).SameCycle a b := by
  obtain ⟨n, -, rfl⟩ := hab.exists_pow_eq'
  clear hab
  induction n with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.trans (merge_step σ x y h _)

/-- A set closed under `σ` is closed under its cycles. -/
theorem closed_cycle {α : Type*} [Finite α] (σ : Perm α) (P : α → Prop) (hP : ∀ a, P a → P (σ a)) {a b : α}
    (hab : σ.SameCycle a b) (ha : P a) : P b := by
  obtain ⟨n, -, rfl⟩ := hab.exists_pow_eq'
  clear hab
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hP _ ih

variable {m : ℕ}
theorem stp_inj (U : (Fin m → Bool) → Bool) : Function.Injective (fun x : (Fin (m + 1) → Bool) =>
    (Fin.snoc (α := fun _ => Bool) (Fin.tail x) (xor (!x 0) (U (Fin.tail x))) : (Fin (m + 1) → Bool))) := by
  intro x y h
  have h1 : Fin.tail x = Fin.tail y := by
    have := congrArg (Fin.init (α := fun _ => Bool)) h
    simpa using this
  have h2 := congrFun h (Fin.last m)
  simp only [Fin.snoc_last, h1] at h2
  have h3 : x 0 = y 0 := by
    revert h2; cases x 0 <;> cases y 0 <;> cases U (Fin.tail y) <;> simp
  rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h1, h3]

theorem eq_of (x y : (Fin (m + 1) → Bool)) (h0 : x 0 = y 0) (h : Fin.tail x = Fin.tail y) : x = y := by
  rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h, h0]
theorem flip_flip (x : (Fin (m + 1) → Bool)) : (Fin.cons (!((Fin.cons (!x 0) (Fin.tail x) : (Fin (m + 1) → Bool)) 0))
    (Fin.tail (Fin.cons (!x 0) (Fin.tail x) : (Fin (m + 1) → Bool))) : (Fin (m + 1) → Bool)) = x := eq_of _ _ (by simp) (by simp)

theorem sg_of_not {sg : ((Fin m → Bool) → Bool) → Equiv.Perm (Fin (m + 1) → Bool)}
    (hs : ∀ U x, sg U x = Fin.snoc (α := fun _ => Bool) (Fin.tail x) (xor (!x 0) (U (Fin.tail x)))) (U : (Fin m → Bool) → Bool) (x : (Fin (m + 1) → Bool)) (h : U (Fin.tail x) = false) :
    sg U x = sg (fun _ => false) x := by simp [hs, h]
theorem sg_of_mem {sg : ((Fin m → Bool) → Bool) → Equiv.Perm (Fin (m + 1) → Bool)}
    (hs : ∀ U x, sg U x = Fin.snoc (α := fun _ => Bool) (Fin.tail x) (xor (!x 0) (U (Fin.tail x)))) (U : (Fin m → Bool) → Bool) (x : (Fin (m + 1) → Bool)) (h : U (Fin.tail x) = true) :
    sg U x = sg (fun _ => false) ((Fin.cons (!x 0) (Fin.tail x) : Fin (m + 1) → Bool)) := by simp [hs, h]

theorem sg_update {sg : ((Fin m → Bool) → Bool) → Equiv.Perm (Fin (m + 1) → Bool)}
    (hs : ∀ U x, sg U x = Fin.snoc (α := fun _ => Bool) (Fin.tail x) (xor (!x 0) (U (Fin.tail x)))) (U : (Fin m → Bool) → Bool) (x : (Fin (m + 1) → Bool)) (h : U (Fin.tail x) = false) :
    sg (Function.update U (Fin.tail x) true) = sg U * swap x ((Fin.cons (!x 0) (Fin.tail x) : Fin (m + 1) → Bool)) := by
  ext1 z
  rw [Perm.mul_apply]
  by_cases hz : Fin.tail z = Fin.tail x
  · have hz' : z = x ∨ z = (Fin.cons (!x 0) (Fin.tail x) : Fin (m + 1) → Bool) := by
      by_cases h0 : z 0 = x 0
      · exact Or.inl (eq_of _ _ h0 hz)
      · refine Or.inr (eq_of _ _ ?_ (by simpa using hz))
        revert h0; simp only [Fin.cons_zero]; cases z 0 <;> cases x 0 <;> simp
    rcases hz' with rfl | rfl
    · rw [swap_apply_left, sg_of_mem hs _ _ (by simp), sg_of_not hs U _ (by simpa using h)]
    · rw [swap_apply_right, sg_of_mem hs _ _ (by simp), flip_flip, sg_of_not hs U _ h]
  · have a1 : z ≠ x := fun e => hz (by rw [e])
    have a2 : z ≠ (Fin.cons (!x 0) (Fin.tail x) : Fin (m + 1) → Bool) := fun e => hz (by rw [e]; simp)
    rw [swap_apply_of_ne_of_ne a1 a2]
    simp [hs, Function.update_of_ne hz]

/-- `k` steps of the complementing register. -/
theorem reg_pow {sg : ((Fin m → Bool) → Bool) → Equiv.Perm (Fin (m + 1) → Bool)}
    (hs : ∀ U x, sg U x = Fin.snoc (α := fun _ => Bool) (Fin.tail x) (xor (!x 0) (U (Fin.tail x)))) (x : (Fin (m + 1) → Bool)) (k : ℕ) (hk : k ≤ m + 1) (i : Fin (m + 1)) :
    ((sg (fun _ => false)) ^ k) x i = if h : i.val + k < m + 1 then x ⟨i.val + k, h⟩
      else !x ⟨i.val + k - (m + 1), by omega⟩ := by
  induction k generalizing i with
  | zero =>
    have := i.isLt
    rw [dif_pos (by omega)]; simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, hs]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last, ih (by omega) 0]
      have : ¬ (m + (k + 1) < m + 1) := by omega
      simp only [Fin.val_last, this, dif_neg, not_false_eq_true]
      have h2 : (0 : Fin (m + 1)).val + k < m + 1 := by simp; omega
      rw [dif_pos h2]
      simp only [Bool.xor_false]
      congr 2
      ext; simp; omega
    · rw [Fin.snoc_castSucc, Fin.tail, ih (by omega) j.succ]
      simp only [Fin.val_succ, Fin.val_castSucc]
      by_cases h : j.val + 1 + k < m + 1
      · rw [dif_pos h, dif_pos (by omega)]; congr 2; omega
      · rw [dif_neg h, dif_neg (by omega)]; congr 3; omega

theorem reg_compl {sg : ((Fin m → Bool) → Bool) → Equiv.Perm (Fin (m + 1) → Bool)}
    (hs : ∀ U x, sg U x = Fin.snoc (α := fun _ => Bool) (Fin.tail x) (xor (!x 0) (U (Fin.tail x)))) (x : (Fin (m + 1) → Bool)) : ((sg (fun _ => false)) ^ (m + 1)) x = fun i => !x i := by
  funext i
  rw [reg_pow hs x (m + 1) le_rfl i, dif_neg (by omega)]
  congr 2; ext; simp

theorem closed_reg {sg : ((Fin m → Bool) → Bool) → Equiv.Perm (Fin (m + 1) → Bool)}
    (hs : ∀ U x, sg U x = Fin.snoc (α := fun _ => Bool) (Fin.tail x) (xor (!x 0) (U (Fin.tail x)))) {U : (Fin m → Bool) → Bool} {c : (Fin (m + 1) → Bool) → Bool} (V : ((∀ x, c (sg (fun _ => false) x) = c x) ∧ c (fun _ => true : Fin (m + 1) → Bool) = false ∧
      ∀ x : (Fin (m + 1) → Bool), U (Fin.tail x) = true → c x = x 0 ∧ (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) x)) (x : (Fin (m + 1) → Bool))
    (hx : (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) x) : (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) (sg (fun _ => false) x) := by
  have one : ∀ v, (sg U).SameCycle v (sg U v) := fun v => ⟨1, by simp⟩
  by_cases h : U (Fin.tail x) = true
  · have h' : U (Fin.tail ((Fin.cons (!x 0) (Fin.tail x) : Fin (m + 1) → Bool))) = true := by simpa using h
    have := one ((Fin.cons (!x 0) (Fin.tail x) : Fin (m + 1) → Bool))
    rw [sg_of_mem hs _ _ h', flip_flip] at this
    exact (V.2.2 _ h').2.trans this
  · have := one x
    rw [sg_of_not hs _ _ (by simpa using h)] at this
    exact hx.trans this

theorem closed_all {sg : ((Fin m → Bool) → Bool) → Equiv.Perm (Fin (m + 1) → Bool)}
    (hs : ∀ U x, sg U x = Fin.snoc (α := fun _ => Bool) (Fin.tail x) (xor (!x 0) (U (Fin.tail x)))) (P : (Fin (m + 1) → Bool) → Prop) (h0 : P (fun _ => true : Fin (m + 1) → Bool)) (hR : ∀ x, P x → P (sg (fun _ => false) x))
    (hc : ∀ x, P x → P ((Fin.cons (!x 0) (Fin.tail x) : Fin (m + 1) → Bool))) (z : (Fin (m + 1) → Bool)) : P z := by
  have key : ∀ k, k ≤ m + 1 → ∃ x, P x ∧ ∀ i : Fin (m + 1), ∀ h : m + 1 - k ≤ i.val,
      x i = z ⟨i.val - (m + 1 - k), by omega⟩ := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨(fun _ => true : Fin (m + 1) → Bool), h0, fun i h => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨x, hx, hz⟩ := ih (by omega)
      obtain ⟨x', hx', ht, hb⟩ : ∃ x', P x' ∧ Fin.tail x' = Fin.tail x ∧ (!x' 0) = z ⟨k, by omega⟩ := by
        by_cases h : (!x 0) = z ⟨k, by omega⟩
        · exact ⟨x, hx, rfl, h⟩
        · refine ⟨(Fin.cons (!x 0) (Fin.tail x) : Fin (m + 1) → Bool), hc x hx, by simp, ?_⟩
          revert h; rw [Fin.cons_zero]; cases x 0 <;> cases z ⟨k, by omega⟩ <;> simp
      refine ⟨sg (fun _ => false) x', hR x' hx', fun i => ?_⟩
      rw [hs, ht, hb]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro h
        rw [Fin.snoc_last]
        simp only [Bool.xor_false]
        congr 1; ext; simp; omega
      · intro h
        have h1 : m + 1 - k ≤ j.succ.val := by simp at h ⊢; omega
        rw [Fin.snoc_castSucc, Fin.tail, hz j.succ h1]
        congr 1; ext; simp; omega
  obtain ⟨x, hx, hz⟩ := key (m + 1) le_rfl
  have : x = z := by funext i; rw [hz i (by omega)]; congr 1; ext; simp
  rwa [← this]

theorem extend {sg : ((Fin m → Bool) → Bool) → Equiv.Perm (Fin (m + 1) → Bool)}
    (hs : ∀ U x, sg U x = Fin.snoc (α := fun _ => Bool) (Fin.tail x) (xor (!x 0) (U (Fin.tail x)))) {U : (Fin m → Bool) → Bool} {c : (Fin (m + 1) → Bool) → Bool} (V : ((∀ x, c (sg (fun _ => false) x) = c x) ∧ c (fun _ => true : Fin (m + 1) → Bool) = false ∧
      ∀ x : (Fin (m + 1) → Bool), U (Fin.tail x) = true → c x = x 0 ∧ (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) x))
    (hne : ¬ ∀ z, (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) z) :
    ∃ (U' : (Fin m → Bool) → Bool) (c' : (Fin (m + 1) → Bool) → Bool), ((∀ x, c' (sg (fun _ => false) x) = c' x) ∧ c' (fun _ => true : Fin (m + 1) → Bool) = false ∧
      ∀ x : (Fin (m + 1) → Bool), U' (Fin.tail x) = true → c' x = x 0 ∧ (sg U').SameCycle (fun _ => true : Fin (m + 1) → Bool) x) ∧ (∀ z, (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) z → (sg U').SameCycle (fun _ => true : Fin (m + 1) → Bool) z) ∧
      ∃ y, (sg U').SameCycle (fun _ => true : Fin (m + 1) → Bool) y ∧ ¬ (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) y := by
  classical
  have hcl : ∀ x, (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) x → (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) (sg (fun _ => false) x) := closed_reg hs V
  have hpow : ∀ (k : ℕ) x, (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) x → (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) (((sg (fun _ => false)) ^ k) x) := by
    intro k x hx
    exact closed_cycle (sg (fun _ => false)) (fun v => (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) v) hcl ⟨k, by simp⟩ hx
  have hcpow : ∀ (k : ℕ) x, c (((sg (fun _ => false)) ^ k) x) = c x := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Perm.mul_apply, V.1, ih]
  obtain ⟨x, hx, hxn⟩ : ∃ x, (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) x ∧ ¬ (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) ((Fin.cons (!x 0) (Fin.tail x) : Fin (m + 1) → Bool)) := by
    by_contra hcon
    refine hne (closed_all hs _ (Perm.SameCycle.refl _ _) hcl fun x hx => ?_)
    by_contra h
    exact hcon ⟨x, hx, h⟩
  -- choose the member of the complementary pair whose first letter is the depth bit
  obtain ⟨x, hx, hxn, hxc⟩ : ∃ x, (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) x ∧ ¬ (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) ((Fin.cons (!x 0) (Fin.tail x) : Fin (m + 1) → Bool)) ∧
      c x = x 0 := by
    by_cases h : c x = x 0
    · exact ⟨x, hx, hxn, h⟩
    · refine ⟨((sg (fun _ => false)) ^ (m + 1)) x, hpow _ _ hx, fun hbad => hxn ?_, ?_⟩
      · have := hpow (m + 1) _ hbad
        rw [reg_compl hs, reg_compl hs] at this
        convert this using 1
        refine eq_of _ _ (by simp) ?_
        funext i
        simp [Fin.tail]
      · rw [hcpow, reg_compl hs]
        show c x = !x 0
        revert h; cases c x <;> cases x 0 <;> simp
  have hU : U (Fin.tail x) = false := by
    by_contra h
    have h : U (Fin.tail ((Fin.cons (!x 0) (Fin.tail x) : Fin (m + 1) → Bool))) = true := by simpa using h
    exact hxn (V.2.2 _ h).2
  have hsep : ¬ (sg U).SameCycle x ((Fin.cons (!x 0) (Fin.tail x) : Fin (m + 1) → Bool)) := fun h => hxn (hx.trans h)
  have hup := sg_update hs U x hU
  have mono : ∀ z, (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) z →
      (sg (Function.update U (Fin.tail x) true)).SameCycle (fun _ => true : Fin (m + 1) → Bool) z := by
    intro z hz; rw [hup]; exact merge_mono _ _ _ hsep hz
  have hy : (sg (Function.update U (Fin.tail x) true)).SameCycle (fun _ => true : Fin (m + 1) → Bool) ((Fin.cons (!x 0) (Fin.tail x) : Fin (m + 1) → Bool)) := by
    have := merge_xy _ _ _ hsep
    rw [← hup] at this
    exact (mono x hx).trans this
  have hA : ∀ v, (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) v → ¬ (sg (fun _ => false)).SameCycle ((Fin.cons (!x 0) (Fin.tail x) : Fin (m + 1) → Bool)) v := fun v hv h =>
    hxn (closed_cycle (sg (fun _ => false)) (fun v => (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) v) hcl h.symm hv)
  refine ⟨Function.update U (Fin.tail x) true,
    fun v => if (sg (fun _ => false)).SameCycle ((Fin.cons (!x 0) (Fin.tail x) : Fin (m + 1) → Bool)) v then !x 0 else c v, ⟨?_, ?_, ?_⟩, mono, (Fin.cons (!x 0) (Fin.tail x) : Fin (m + 1) → Bool), hy, hxn⟩
  · intro v
    simp only [Perm.sameCycle_apply_right, V.1]
  · simp only [if_neg (hA _ (Perm.SameCycle.refl _ _)), V.2.1]
  · intro v hv
    by_cases ht : Fin.tail v = Fin.tail x
    · have hz' : v = x ∨ v = (Fin.cons (!x 0) (Fin.tail x) : Fin (m + 1) → Bool) := by
        by_cases h0 : v 0 = x 0
        · exact Or.inl (eq_of _ _ h0 ht)
        · refine Or.inr (eq_of _ _ ?_ (by simpa using ht))
          revert h0; simp only [Fin.cons_zero]; cases v 0 <;> cases x 0 <;> simp
      rcases hz' with rfl | rfl
      · exact ⟨by simp only [if_neg (hA _ hx), hxc], mono _ hx⟩
      · exact ⟨by simp only [if_pos (Perm.SameCycle.refl _ _), Fin.cons_zero], hy⟩
    · rw [Function.update_of_ne ht] at hv
      obtain ⟨h1, h2⟩ := V.2.2 v hv
      exact ⟨by simp only [if_neg (hA _ h2), h1], mono _ h2⟩

theorem exists_full {sg : ((Fin m → Bool) → Bool) → Equiv.Perm (Fin (m + 1) → Bool)}
    (hs : ∀ U x, sg U x = Fin.snoc (α := fun _ => Bool) (Fin.tail x) (xor (!x 0) (U (Fin.tail x)))) : ∃ (U : (Fin m → Bool) → Bool) (c : (Fin (m + 1) → Bool) → Bool), ((∀ x, c (sg (fun _ => false) x) = c x) ∧ c (fun _ => true : Fin (m + 1) → Bool) = false ∧
      ∀ x : (Fin (m + 1) → Bool), U (Fin.tail x) = true → c x = x 0 ∧ (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) x) ∧ ∀ z, (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) z := by
  classical
  have key : ∀ N : ℕ, ∃ (U : (Fin m → Bool) → Bool) (c : (Fin (m + 1) → Bool) → Bool), ((∀ x, c (sg (fun _ => false) x) = c x) ∧ c (fun _ => true : Fin (m + 1) → Bool) = false ∧
      ∀ x : (Fin (m + 1) → Bool), U (Fin.tail x) = true → c x = x 0 ∧ (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) x) ∧ ((∀ z, (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) z) ∨
      N ≤ (Finset.univ.filter fun z => (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) z).card) := by
    intro N
    induction N with
    | zero => exact ⟨(fun _ => false), fun _ => false, ⟨fun _ => rfl, rfl, fun x h => by simp at h⟩, Or.inr (Nat.zero_le _)⟩
    | succ N ih =>
      obtain ⟨U, c, V, h | h⟩ := ih
      · exact ⟨U, c, V, Or.inl h⟩
      · by_cases hf : ∀ z, (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) z
        · exact ⟨U, c, V, Or.inl hf⟩
        obtain ⟨U', c', V', mono, y, hy, hyn⟩ := extend hs V hf
        refine ⟨U', c', V', Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt h (Finset.card_lt_card ?_)))⟩
        rw [Finset.ssubset_iff_of_subset (fun z hz => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact mono z hz)]
        exact ⟨y, by simpa using hy, by simpa using hyn⟩
  obtain ⟨U, c, V, h | h⟩ := key (Fintype.card (Fin (m + 1) → Bool) + 1)
  · exact ⟨U, c, V, h⟩
  · exact absurd (h.trans (Finset.card_le_univ _)) (by omega)

theorem ones_nonneg (x : (Fin (m + 1) → Bool)) : 0 ≤ (∑ i, if x i then (1 : ℤ) else 0) := Finset.sum_nonneg fun i _ => by split <;> norm_num
theorem ones_le (x : (Fin (m + 1) → Bool)) : (∑ i, if x i then (1 : ℤ) else 0) ≤ m + 1 := by
  have : (∑ i, if x i then (1 : ℤ) else 0) ≤ ∑ _i : Fin (m + 1), (1 : ℤ) := Finset.sum_le_sum fun i _ => by split <;> norm_num
  simpa using this
theorem ones_lt (x : (Fin (m + 1) → Bool)) (h : x ≠ (fun _ => true : Fin (m + 1) → Bool)) : (∑ i, if x i then (1 : ℤ) else 0) + 1 ≤ m + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, x i = false := by
    by_contra hc
    exact h (funext fun i => by simpa using fun h' => hc ⟨i, h'⟩)
  have : (∑ i, if x i then (1 : ℤ) else 0) < ∑ _i : Fin (m + 1), (1 : ℤ) :=
    Finset.sum_lt_sum (fun i _ => by split <;> norm_num) ⟨i, Finset.mem_univ _, by simp [hi]⟩
  have e : ∑ _i : Fin (m + 1), (1 : ℤ) = m + 1 := by simp
  rw [e] at this
  exact Int.add_one_le_iff.mpr this

theorem pot_step {sg : ((Fin m → Bool) → Bool) → Equiv.Perm (Fin (m + 1) → Bool)}
    (hs : ∀ U x, sg U x = Fin.snoc (α := fun _ => Bool) (Fin.tail x) (xor (!x 0) (U (Fin.tail x)))) {U : (Fin m → Bool) → Bool} {c : (Fin (m + 1) → Bool) → Bool} (V : ((∀ x, c (sg (fun _ => false) x) = c x) ∧ c (fun _ => true : Fin (m + 1) → Bool) = false ∧
      ∀ x : (Fin (m + 1) → Bool), U (Fin.tail x) = true → c x = x 0 ∧ (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) x)) (x : (Fin (m + 1) → Bool)) :
    (-(if c (sg U x) then 1 else 0) - (∑ i, if (sg U x) i then (1 : ℤ) else 0) : ℤ) - (-(if c x then 1 else 0) - (∑ i, if x i then (1 : ℤ) else 0) : ℤ) = if x 0 then 1 else -1 := by
  have h1 : (∑ i, if (sg U x) i then (1 : ℤ) else 0) - (∑ i, if x i then (1 : ℤ) else 0) =
      (if xor (!x 0) (U (Fin.tail x)) then 1 else 0) - (if x 0 then 1 else 0) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := fun i => if x i then (1:ℤ) else 0)]
    simp only [hs, Fin.snoc_castSucc, Fin.snoc_last, Fin.tail]
    ring
  by_cases h : U (Fin.tail x) = true
  · have hc := (V.2.2 x h).1
    have hc' := (V.2.2 ((Fin.cons (!x 0) (Fin.tail x) : Fin (m + 1) → Bool)) (by simpa using h)).1
    have h2 : c (sg U x) = !x 0 := by rw [sg_of_mem hs _ _ h, V.1, hc', Fin.cons_zero]
    rw [h] at h1
    simp only [h2, hc]
    revert h1; cases x 0 <;> simp <;> intro h1 <;> linarith
  · have h : U (Fin.tail x) = false := by simpa using h
    have h2 : c (sg U x) = c x := by rw [sg_of_not hs _ _ h, V.1]
    rw [h] at h1
    simp only [h2]
    revert h1; cases x 0 <;> simp <;> intro h1 <;> linarith

theorem pot_bounds {sg : ((Fin m → Bool) → Bool) → Equiv.Perm (Fin (m + 1) → Bool)}
    (hs : ∀ U x, sg U x = Fin.snoc (α := fun _ => Bool) (Fin.tail x) (xor (!x 0) (U (Fin.tail x)))) {U : (Fin m → Bool) → Bool} {c : (Fin (m + 1) → Bool) → Bool} (V : ((∀ x, c (sg (fun _ => false) x) = c x) ∧ c (fun _ => true : Fin (m + 1) → Bool) = false ∧
      ∀ x : (Fin (m + 1) → Bool), U (Fin.tail x) = true → c x = x 0 ∧ (sg U).SameCycle (fun _ => true : Fin (m + 1) → Bool) x)) (x : (Fin (m + 1) → Bool)) :
    -(m + 1 : ℤ) ≤ (-(if c x then 1 else 0) - (∑ i, if x i then (1 : ℤ) else 0) : ℤ) ∧ (-(if c x then 1 else 0) - (∑ i, if x i then (1 : ℤ) else 0) : ℤ) ≤ 0 := by
  have h1 := ones_nonneg x
  have h2 := ones_le x
  by_cases h : x = (fun _ => true : Fin (m + 1) → Bool)
  · subst h; simp only [V.2.1]; constructor <;> simp <;> linarith
  · have h3 := ones_lt x h
    constructor <;> split <;> linarith


open OMA.S_de_bruijn_minimum_discrepancy

theorem occ_succ {k : ℕ} (w : ℕ → Fin k) (a : Fin k) (s L : ℕ) :
    occ w a s (L + 1) = occ w a s L + if w (s + L) = a then 1 else 0 := by
  unfold occ
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : w (s + L) = a <;> simp [h]

theorem wd_window {sg : ((Fin m → Bool) → Bool) → Equiv.Perm (Fin (m + 1) → Bool)}
    (hs : ∀ U x, sg U x = Fin.snoc (α := fun _ => Bool) (Fin.tail x) (xor (!x 0) (U (Fin.tail x)))) (U : (Fin m → Bool) → Bool) (t : ℕ) :
    ∀ (ht : t < m + 1) (x : (Fin (m + 1) → Bool)), ((sg U) ^ t) x 0 = x ⟨t, ht⟩ := by
  induction t with
  | zero => intro _ x; simp
  | succ t ih =>
    intro ht x
    rw [pow_succ, Perm.mul_apply, ih (by omega), hs]
    have : (⟨t, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨t, by omega⟩ := rfl
    rw [this, Fin.snoc_castSucc]; rfl

/-- **Theorem 1 of arXiv:2407.17367**: `k = 2`, every order. -/
theorem binary (m : ℕ) : ∃ w : ℕ → Fin 2, IsDeBruijn (m + 1) 2 w ∧
    ∀ s L (a b : Fin 2), L ≤ 2 ^ (m + 1) → occ w a s L ≤ occ w b s L + (m + 1) := by
  classical
  obtain ⟨sg, hs⟩ : ∃ sg : ((Fin m → Bool) → Bool) → Equiv.Perm (Fin (m + 1) → Bool), ∀ U x, sg U x =
      Fin.snoc (α := fun _ => Bool) (Fin.tail x) (xor (!x 0) (U (Fin.tail x))) :=
    ⟨fun U => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (stp_inj U)), fun _ _ => rfl⟩
  obtain ⟨U, c, V, hall⟩ := exists_full hs
  have hcard : Fintype.card (Fin (m + 1) → Bool) = 2 ^ (m + 1) := by simp
  have hinj : ∀ i j, i < 2 ^ (m + 1) → j < 2 ^ (m + 1) →
      ((sg U) ^ i) (fun _ => true : Fin (m + 1) → Bool) = ((sg U) ^ j) (fun _ => true : Fin (m + 1) → Bool) → i = j := by
    have hsurj : Function.Surjective
        (fun i : Fin (2 ^ (m + 1)) => ((sg U) ^ i.val) (fun _ => true : Fin (m + 1) → Bool)) := by
      intro z
      obtain ⟨n, hn, hz⟩ := (hall z).exists_pow_eq'
      have hp := Function.minimalPeriod_pos_of_mem_periodicPts
        (Function.Injective.mem_periodicPts (sg U).injective (fun _ => true : Fin (m + 1) → Bool))
      have hle : Function.minimalPeriod (sg U) (fun _ => true : Fin (m + 1) → Bool) ≤ 2 ^ (m + 1) := by
        rw [← hcard, ← Function.periodicOrbit_length (f := sg U) (x := (fun _ => true : Fin (m + 1) → Bool))]
        exact (Function.nodup_periodicOrbit (f := sg U) (x := (fun _ => true : Fin (m + 1) → Bool))).length_le_card
      refine ⟨⟨n % Function.minimalPeriod (sg U) (fun _ => true : Fin (m + 1) → Bool), (Nat.mod_lt _ hp).trans_le hle⟩, ?_⟩
      have := Function.iterate_mod_minimalPeriod_eq (f := sg U) (x := (fun _ => true : Fin (m + 1) → Bool)) (n := n)
      simp only [Perm.iterate_eq_pow] at this
      simp only [this, hz]
    have hbij := (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨hsurj, by rw [hcard, Fintype.card_fin]⟩
    intro i j hi hj h
    have := @hbij.1 ⟨i, hi⟩ ⟨j, hj⟩ h
    simpa using this
  have hone : ∀ i, ((sg U) ^ (2 ^ (m + 1))) (((sg U) ^ i) (fun _ => true : Fin (m + 1) → Bool)) = ((sg U) ^ i) (fun _ => true : Fin (m + 1) → Bool) := by
    have h0 : ((sg U) ^ (2 ^ (m + 1))) (fun _ => true : Fin (m + 1) → Bool) = (fun _ => true : Fin (m + 1) → Bool) := by
      -- the powers `1, …, 2 ^ (m+1)` are distinct too, so the value is not a later power
      obtain ⟨n, hn⟩ : ∃ n, n < 2 ^ (m + 1) ∧ ((sg U) ^ n) (fun _ => true : Fin (m + 1) → Bool) = ((sg U) ^ (2 ^ (m + 1))) (fun _ => true : Fin (m + 1) → Bool) := by
        have hinj' : Function.Injective
            (fun i : Fin (2 ^ (m + 1)) => ((sg U) ^ i.val) (fun _ => true : Fin (m + 1) → Bool)) :=
          fun i j h => Fin.ext (hinj _ _ i.isLt j.isLt h)
        have hbij := (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨hinj', by rw [hcard, Fintype.card_fin]⟩
        obtain ⟨i, hi⟩ := hbij.2 (((sg U) ^ (2 ^ (m + 1))) (fun _ => true : Fin (m + 1) → Bool))
        exact ⟨i, i.isLt, hi⟩
      obtain ⟨hn, he⟩ := hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simpa using he.symm
      · exfalso
        obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        obtain ⟨N, hN⟩ : ∃ N, 2 ^ (m + 1) = N + 1 := ⟨2 ^ (m + 1) - 1, by omega⟩
        rw [hN, pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply] at he
        have := hinj n N (by omega) (by omega) ((sg U).injective he)
        omega
    intro i
    rw [← Perm.mul_apply, pow_mul_comm, Perm.mul_apply, h0]
  refine ⟨(fun i : ℕ => (if ((sg U) ^ i) (fun _ => true : Fin (m + 1) → Bool) 0 then 1 else 0 : Fin 2)), ⟨fun i => ?_, fun i j hi hj h => ?_⟩, ?_⟩
  · have := hone i
    rw [← Perm.mul_apply, ← pow_add, Nat.add_comm _ i] at this
    simp only [this]
  · refine hinj i j hi hj (funext fun t => ?_)
    have ht := h t.val t.isLt
    have e : ∀ i, ((sg U) ^ (i + t.val)) (fun _ => true : Fin (m + 1) → Bool) 0 = ((sg U) ^ i) (fun _ => true : Fin (m + 1) → Bool) t := by
      intro i
      rw [Nat.add_comm i, pow_add, Perm.mul_apply, wd_window hs U t.val t.isLt]
    simp only [e] at ht
    revert ht
    cases ((sg U) ^ i) (fun _ => true : Fin (m + 1) → Bool) t <;> cases ((sg U) ^ j) (fun _ => true : Fin (m + 1) → Bool) t <;> simp
  · have hd : ∀ s L, (occ (fun i : ℕ => (if ((sg U) ^ i) (fun _ => true : Fin (m + 1) → Bool) 0 then 1 else 0 : Fin 2)) 1 s L : ℤ) - occ (fun i : ℕ => (if ((sg U) ^ i) (fun _ => true : Fin (m + 1) → Bool) 0 then 1 else 0 : Fin 2)) 0 s L =
        (-(if c (((sg U) ^ (s + L)) (fun _ => true : Fin (m + 1) → Bool)) then 1 else 0) - (∑ i, if (((sg U) ^ (s + L)) (fun _ => true : Fin (m + 1) → Bool)) i then (1 : ℤ) else 0) : ℤ) - (-(if c (((sg U) ^ s) (fun _ => true : Fin (m + 1) → Bool)) then 1 else 0) - (∑ i, if (((sg U) ^ s) (fun _ => true : Fin (m + 1) → Bool)) i then (1 : ℤ) else 0) : ℤ) := by
      intro s L
      induction L with
      | zero => simp [occ]
      | succ L ih =>
        have hp := pot_step hs V (((sg U) ^ (s + L)) (fun _ => true : Fin (m + 1) → Bool))
        rw [← Perm.mul_apply, ← pow_succ'] at hp
        rw [occ_succ, occ_succ, ← Nat.add_assoc]
        revert hp
        cases ((sg U) ^ (s + L)) (fun _ => true : Fin (m + 1) → Bool) 0 <;> simp [-Finset.sum_boole] <;> intro hp <;> linarith
    intro s L a b _
    have h1 := hd s L
    have h2 := pot_bounds hs V (((sg U) ^ (s + L)) (fun _ => true : Fin (m + 1) → Bool))
    have h3 := pot_bounds hs V (((sg U) ^ s) (fun _ => true : Fin (m + 1) → Bool))
    fin_cases a <;> fin_cases b <;> simp <;> omega

/-- Joining one more cycle (three letters). `G x O`: the state `x` lies on the main cycle with offset `O`. -/
theorem k3_extend {n : ℕ} (r : Fin (n + 1) → Fin 3) (σ : Perm (Fin (n + 1) → Fin 3))
    (G : (Fin (n + 1) → Fin 3) → (Fin 3 → ℤ) → Prop) (B : (Fin (n + 1) → Fin 3) → Prop)
    (hsh : ∀ x (i : Fin n), σ x i.castSucc = x i.succ)
    (huniq : ∀ x O O', G x O → G x O' → O = O')
    (hstep : ∀ x O, G x O → G (σ x) (fun j => O j + (if j = σ x (Fin.last n) then 1 else 0) - (if j = x 0 + 1 then 1 else 0)))
    (hconn : ∀ x O, G x O → σ.SameCycle r x)
    (hord : ∀ x O, G x O → B x ∨ ((O = ![0, 0, 0] ∨ O = ![-1, 1, 0] ∨ O = ![0, 1, -1]) ∧ ∀ t : Fin 3, G (fun i => x i + t) O))
    (hout : ∀ x, (¬ ∃ O, G x O) → σ x (Fin.last n) = x 0 + 1)
    (p q : Fin (n + 1) → Fin 3) (O : Fin 3 → ℤ) (hp : G p O) (hq : ¬ ∃ O, G q O) (hpq : ∀ i : Fin n, p i.succ = q i.succ)
    (hv : (fun j => O j + (if j = q 0 + 1 then 1 else 0) - (if j = p 0 + 1 then 1 else 0) : Fin 3 → ℤ) = ![0, 0, 0] ∨
      (fun j => O j + (if j = q 0 + 1 then 1 else 0) - (if j = p 0 + 1 then 1 else 0) : Fin 3 → ℤ) = ![-1, 1, 0] ∨
      (fun j => O j + (if j = q 0 + 1 then 1 else 0) - (if j = p 0 + 1 then 1 else 0) : Fin 3 → ℤ) = ![0, 1, -1]) :
    ∃ (σ' : Perm (Fin (n + 1) → Fin 3)) (G' : (Fin (n + 1) → Fin 3) → (Fin 3 → ℤ) → Prop),
      (∀ x (i : Fin n), σ' x i.castSucc = x i.succ) ∧
      (∀ x O O', G' x O → G' x O' → O = O') ∧
      (∀ x O, G' x O → G' (σ' x) (fun j => O j + (if j = σ' x (Fin.last n) then 1 else 0) - (if j = x 0 + 1 then 1 else 0))) ∧
      (∀ x O, G' x O → σ'.SameCycle r x) ∧
      (∀ x O, G' x O → B x ∨ ((O = ![0, 0, 0] ∨ O = ![-1, 1, 0] ∨ O = ![0, 1, -1]) ∧ ∀ t : Fin 3, G' (fun i => x i + t) O)) ∧
      (∀ x, (¬ ∃ O, G' x O) → σ' x (Fin.last n) = x 0 + 1) ∧
      (∀ x O, G x O → G' x O) ∧ ∃ O, G' q O := by
  classical
  obtain ⟨v, hvd⟩ : ∃ v : Fin 3 → ℤ, v = fun j => O j + (if j = q 0 + 1 then 1 else 0) - (if j = p 0 + 1 then 1 else 0) := ⟨_, rfl⟩
  rw [← hvd] at hv
  have hr : ∃ O, G r O := by
    have : ∀ y, σ.SameCycle p y → ∃ O, G y O := fun y hy =>
      closed_cycle σ (fun y => ∃ O, G y O) (fun a ⟨O, h⟩ => ⟨_, hstep a O h⟩) hy ⟨O, hp⟩
    exact this r (hconn p O hp).symm
  have hcl : ∀ x y, σ.SameCycle x y → (∃ O, G x O) → ∃ O, G y O := fun x y hy h =>
      closed_cycle σ (fun y => ∃ O, G y O) (fun a ⟨O, h⟩ => ⟨_, hstep a O h⟩) hy h
  have hQ : ∀ y, σ.SameCycle q y → ¬ ∃ O, G y O := fun y hy h => hq (hcl _ _ hy.symm h)
  have hsep : ¬ σ.SameCycle p q := fun h => hq (hcl _ _ h ⟨O, hp⟩)
  have one : ∀ y, σ.SameCycle y (σ y) := fun y => ⟨1, by simp⟩
  -- `n + 1` steps add one to every letter
  have hpow : ∀ y, σ.SameCycle q y → ∀ k, ∀ _hk : k ≤ n + 1, ∀ i : Fin (n + 1), (σ ^ k) y i =
      if h : i.val + k < n + 1 then y ⟨i.val + k, h⟩ else y ⟨i.val + k - (n + 1), by omega⟩ + 1 := by
    intro y hy k
    induction k with
    | zero => intro _ i; rw [dif_pos (by omega)]; simp
    | succ k ih =>
      intro hk i
      have hyk : σ.SameCycle q ((σ ^ k) y) := hy.trans ⟨(k : ℤ), by simp⟩
      rw [pow_succ', Perm.mul_apply]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hout _ (hQ _ hyk), ih (by omega) 0]
        have : ¬ (n + (k + 1) < n + 1) := by omega
        simp only [Fin.val_last, this, dif_neg, not_false_eq_true]
        have h2 : (0 : Fin (n + 1)).val + k < n + 1 := by simp; omega
        rw [dif_pos h2]
        congr 2
        ext; simp; omega
      · rw [hsh, ih (by omega) j.succ]
        simp only [Fin.val_succ, Fin.val_castSucc]
        by_cases h : j.val + 1 + k < n + 1
        · rw [dif_pos h, dif_pos (by omega)]; congr 2; omega
        · rw [dif_neg h, dif_neg (by omega)]; congr 3; omega
  have hT1 : ∀ y, σ.SameCycle q y → σ.SameCycle q (fun i => y i + 1) := by
    intro y hy
    have h : (σ ^ (n + 1)) y = fun i => y i + 1 := by
      funext i
      rw [hpow y hy (n + 1) le_rfl i, dif_neg (by omega)]
      congr 2; ext; simp
    rw [← h]
    exact hy.trans ⟨((n + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
  have hT : ∀ y, σ.SameCycle q y → ∀ t : Fin 3, σ.SameCycle q (fun i => y i + t) := by
    intro y hy t
    fin_cases t
    · simpa using hy
    · exact hT1 y hy
    · have := hT1 _ (hT1 y hy)
      convert this using 2 with i
      rw [add_assoc]; rfl
  have hswp : ∀ x, x ≠ p → x ≠ q → (σ * swap p q) x = σ x := fun x h1 h2 => by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  have hpp : (σ * swap p q) p = σ q := by rw [Perm.mul_apply, swap_apply_left]
  have hqq : (σ * swap p q) q = σ p := by rw [Perm.mul_apply, swap_apply_right]
  have mono : ∀ y, σ.SameCycle r y → (σ * swap p q).SameCycle r y := fun y hy => merge_mono _ _ _ hsep hy
  refine ⟨σ * swap p q, fun x P => G x P ∨ (σ.SameCycle q x ∧ P = v), ?_, ?_, ?_, ?_, ?_, ?_, fun x O h => Or.inl h,
    ⟨v, Or.inr ⟨Perm.SameCycle.refl _ _, rfl⟩⟩⟩
  · intro x i
    by_cases h1 : x = p
    · subst h1; rw [hpp, hsh, hpq]
    by_cases h2 : x = q
    · subst h2; rw [hqq, hsh, hpq]
    rw [hswp x h1 h2, hsh]
  · rintro x P P' (h | ⟨h, rfl⟩) (h' | ⟨h', rfl⟩)
    · exact huniq x _ _ h h'
    · exact absurd ⟨P, h⟩ (hQ x h')
    · exact absurd ⟨P', h'⟩ (hQ x h)
    · rfl
  · rintro x P (h | ⟨h, rfl⟩)
    · by_cases h1 : x = p
      · subst h1
        have := huniq _ _ _ h hp
        subst this
        rw [hpp]
        refine Or.inr ⟨one q, ?_⟩
        rw [hvd, hout q hq]
      · have h2 : x ≠ q := fun e => hq ⟨P, e ▸ h⟩
        rw [hswp x h1 h2]
        exact Or.inl (hstep x P h)
    · have h1 : x ≠ p := fun e => hQ x h ⟨O, e ▸ hp⟩
      by_cases h2 : x = q
      · subst h2
        rw [hqq]
        left
        convert hstep p O hp using 1
        rw [hvd]
        funext j
        ring
      · rw [hswp x h1 h2]
        refine Or.inr ⟨h.trans (one x), ?_⟩
        rw [hout x (hQ x h)]
        funext j
        ring
  · rintro x P (h | ⟨h, rfl⟩)
    · exact mono x (hconn x P h)
    · exact (mono p (hconn p O hp)).trans ((merge_xy _ _ _ hsep).trans (merge_mono _ _ _ hsep h))
  · rintro x P (h | ⟨h, rfl⟩)
    · rcases hord x P h with h' | ⟨h1, h2⟩
      · exact Or.inl h'
      · exact Or.inr ⟨h1, fun t => Or.inl (h2 t)⟩
    · exact Or.inr ⟨hv, fun t => Or.inr ⟨hT x h t, rfl⟩⟩
  · intro x hx
    have h1 : x ≠ p := fun e => hx ⟨O, Or.inl (e ▸ hp)⟩
    have h2 : x ≠ q := fun e => hx ⟨v, Or.inr ⟨e ▸ Perm.SameCycle.refl _ _, rfl⟩⟩
    rw [hswp x h1 h2]
    exact hout x fun ⟨P, h⟩ => hx ⟨P, Or.inl h⟩


/-- The starting permutation: the register `x₂ … xₙ (x₁ + 1)`, changed after the constant words. -/
theorem k3_start {n : ℕ} (hn : 2 ≤ n) : ∃ σ : Perm (Fin (n + 1) → Fin 3),
    (∀ x (i : Fin n), σ x i.castSucc = x i.succ) ∧
    (∀ x, (∀ i : Fin n, x i.succ = 1) → σ x (Fin.last n) = swap 0 1 (x 0)) ∧
    (∀ x c, c ≠ 1 → (∀ i : Fin n, x i.succ = c) → σ x (Fin.last n) = x 0 + 2) ∧
    (∀ x, ∀ i j : Fin n, x i.succ ≠ x j.succ → σ x (Fin.last n) = x 0 + 1) := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : (Fin n → Fin 3) → Perm (Fin 3), ∀ u, g u = if ∀ i, u i = 1 then swap 0 1 else
      if ∀ i j, u i = u j then Equiv.addRight 2 else Equiv.addRight 1 := ⟨_, fun _ => rfl⟩
  have hinj : Function.Injective (fun x : Fin (n + 1) → Fin 3 =>
      (Fin.snoc (α := fun _ => Fin 3) (Fin.tail x) (g (Fin.tail x) (x 0)) : Fin (n + 1) → Fin 3)) := by
    intro x y h
    have h1 : Fin.tail x = Fin.tail y := by
      have := congrArg (Fin.init (α := fun _ => Fin 3)) h
      simpa using this
    have h2 := congrFun h (Fin.last n)
    simp only [Fin.snoc_last, h1] at h2
    have h3 : x 0 = y 0 := (g (Fin.tail y)).injective h2
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h1, h3]
  have hn0 : 0 < n := by omega
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), ?_, ?_, ?_, ?_⟩
  · intro x i
    simp only [Equiv.ofBijective_apply, Fin.snoc_castSucc, Fin.tail]
  · intro x h
    simp only [Equiv.ofBijective_apply, Fin.snoc_last]
    rw [hg, if_pos (by simpa [Fin.tail] using h)]
  · intro x c hc h
    simp only [Equiv.ofBijective_apply, Fin.snoc_last]
    rw [hg, if_neg (fun h' => hc (by rw [← h ⟨0, hn0⟩]; exact h' ⟨0, hn0⟩)),
      if_pos (fun i j => by simp only [Fin.tail, h])]
    rfl
  · intro x i j h
    simp only [Equiv.ofBijective_apply, Fin.snoc_last]
    rw [hg, if_neg (fun h' => h (by have := h' i; have := h' j; simp only [Fin.tail] at *; simp [*])),
      if_neg (fun h' => h (h' i j))]
    rfl

/-- One step inside a segment `aⁱ c dʲ` with `d = a + 1`. -/
theorem k3_seg {n : ℕ} (hn : 2 ≤ n) (σ : Perm (Fin (n + 1) → Fin 3))
    (hsh : ∀ x (i : Fin n), σ x i.castSucc = x i.succ)
    (h3 : ∀ x, ∀ i j : Fin n, x i.succ ≠ x j.succ → σ x (Fin.last n) = x 0 + 1)
    (a c d : Fin 3) (hd : d = a + 1) (hc : c ≠ a) (i : ℕ) (hi : i + 1 ≤ n) (hcd : c = d → 1 ≤ i) :
    σ (fun t => if t.val < i + 1 then a else if t.val = i + 1 then c else d) =
      fun t => if t.val < i then a else if t.val = i then c else d := by
  funext t
  refine Fin.lastCases ?_ (fun j => ?_) t
  · have : σ (fun t => if t.val < i + 1 then a else if t.val = i + 1 then c else d) (Fin.last n) = a + 1 := by
      by_cases h0 : 1 ≤ i
      · rw [h3 _ ⟨0, by omega⟩ ⟨i, by omega⟩]
        · simp
        · simp only [Fin.val_succ]
          split_ifs <;> first | omega | exact hc.symm
      · obtain rfl : i = 0 := by omega
        have hne : c ≠ d := fun h => h0 (hcd h)
        rw [h3 _ ⟨0, by omega⟩ ⟨1, by omega⟩]
        · simp
        · simp [hne]
    rw [this, ← hd]
    simp only [Fin.val_last]
    rw [if_neg (by omega), if_neg (by omega)]
  · rw [hsh]
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]

/-- One step at the end of a segment: `c dⁿ ↦ dⁿ e`. -/
theorem k3_turn {n : ℕ} (σ : Perm (Fin (n + 1) → Fin 3))
    (hsh : ∀ x (i : Fin n), σ x i.castSucc = x i.succ) (a c d e a' d' : Fin 3)
    (he : σ (fun t => if t.val < 0 then a else if t.val = 0 then c else d) (Fin.last n) = e) (hda : a' = d) :
    σ (fun t => if t.val < 0 then a else if t.val = 0 then c else d) =
      fun t => if t.val < n then a' else if t.val = n then e else d' := by
  funext t
  refine Fin.lastCases ?_ (fun j => ?_) t
  · rw [he]; simp
  · rw [hsh]; subst hda; simp


/-- The offsets on the main cycle are well defined. -/
theorem k3_uniq {n : ℕ} (hn : 2 ≤ n) (G : (Fin (n + 1) → Fin 3) → (Fin 3 → ℤ) → Prop)
    (hG : ∀ x O, G x O ↔ ∃ i : ℕ, i ≤ n ∧ (
      (x = (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 2 else 1) ∧ O = ![0, 0, 0]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 0 else 2) ∧ O = ![0, 1, -1]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 1 else 0) ∧ O = ![-1, 1, 0]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 1 else 1) ∧ O = ![-1, 1, 0]) ∨
      (1 ≤ i ∧ x = (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 2 else 2) ∧ O = ![-1, 0, 1]) ∨
      (1 ≤ i ∧ x = (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 0 else 0) ∧ O = ![0, 0, 0]) ∨
      (x = (fun _ => 0) ∧ O = ![0, 1, -1]) ∨
      (x = (fun _ => 2) ∧ O = ![0, 0, 0]))) :
    ∀ x O O', G x O → G x O' → O = O' := by
  intro x O O' h h'
  rw [hG] at h h'
  obtain ⟨i, hi, h⟩ := h
  obtain ⟨k, hk, h'⟩ := h'
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h1, h, rfl⟩ | ⟨h1, h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
  rcases h' with ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h1', h', rfl⟩ | ⟨h1', h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩ <;>
  first
  | rfl
  | exact absurd (congrFun (h.symm.trans h') 0) (by decide)
  | (exfalso
     have e := fun t => congrFun (h.symm.trans h') t
     have e0 := e ⟨0, by omega⟩
     have e1 := e ⟨1, by omega⟩
     have e2 := e ⟨n, by omega⟩
     have e3 := e ⟨i, by omega⟩
     have e4 := e ⟨k, by omega⟩
     clear e h h'
     try dsimp only at e0 e1 e2 e3 e4
     split_ifs at e0 <;> first | omega | (exfalso; revert e0; decide) | skip
     all_goals (split_ifs at e2 <;> first | omega | (exfalso; revert e2; decide) | skip)
     all_goals (split_ifs at e1 <;> first | omega | (exfalso; revert e1; decide) | skip)
     all_goals (split_ifs at e3 <;> first | omega | (exfalso; revert e3; decide) | skip)
     all_goals (split_ifs at e4 <;> first | omega | (exfalso; revert e4; decide) | skip))

/-- The main cycle is closed under the starting permutation, and the offsets change as they should. -/
theorem k3_step {n : ℕ} (hn : 2 ≤ n) (G : (Fin (n + 1) → Fin 3) → (Fin 3 → ℤ) → Prop)
    (hG : ∀ x O, G x O ↔ ∃ i : ℕ, i ≤ n ∧ (
      (x = (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 2 else 1) ∧ O = ![0, 0, 0]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 0 else 2) ∧ O = ![0, 1, -1]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 1 else 0) ∧ O = ![-1, 1, 0]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 1 else 1) ∧ O = ![-1, 1, 0]) ∨
      (1 ≤ i ∧ x = (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 2 else 2) ∧ O = ![-1, 0, 1]) ∨
      (1 ≤ i ∧ x = (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 0 else 0) ∧ O = ![0, 0, 0]) ∨
      (x = (fun _ => 0) ∧ O = ![0, 1, -1]) ∨
      (x = (fun _ => 2) ∧ O = ![0, 0, 0])))
    (σ : Perm (Fin (n + 1) → Fin 3)) (hsh : ∀ x (i : Fin n), σ x i.castSucc = x i.succ)
    (s1 : ∀ x, (∀ i : Fin n, x i.succ = 1) → σ x (Fin.last n) = swap 0 1 (x 0))
    (s2 : ∀ x c, c ≠ 1 → (∀ i : Fin n, x i.succ = c) → σ x (Fin.last n) = x 0 + 2)
    (s3 : ∀ x, ∀ i j : Fin n, x i.succ ≠ x j.succ → σ x (Fin.last n) = x 0 + 1) :
    (∀ x O, G x O → G (σ x) (fun j => O j + (if j = σ x (Fin.last n) then 1 else 0) - (if j = x 0 + 1 then 1 else 0))) ∧
    (∀ x O, G x O → σ.SameCycle (fun _ => 0) x) := by
  have up : ∀ (x y : Fin (n + 1) → Fin 3) (O O' : Fin 3 → ℤ) (a e : Fin 3), σ x = y → y (Fin.last n) = e → x 0 = a →
      (∀ j, O' j = O j + (if j = e then 1 else 0) - (if j = a + 1 then 1 else 0)) → G y O' →
      G (σ x) (fun j => O j + (if j = σ x (Fin.last n) then 1 else 0) - (if j = x 0 + 1 then 1 else 0)) := by
    rintro x y O O' a e rfl rfl rfl h g
    rwa [← funext h]
  -- the turns
  have t0 : σ (fun t : Fin (n + 1) => if t.val < 0 then (0 : Fin 3) else if t.val = 0 then 2 else 1) = (fun t : Fin (n + 1) => if t.val < n then (1 : Fin 3) else if t.val = n then 2 else 2) :=
    k3_turn σ hsh 0 2 1 2 1 2 (by rw [s1 _ (by simp)] <;> simp <;> decide) rfl
  have t1 : σ (fun t : Fin (n + 1) => if t.val < 0 then (1 : Fin 3) else if t.val = 0 then 0 else 2) = fun _ => 2 := by
    rw [k3_turn σ hsh 1 0 2 2 2 2 (by rw [s2 _ 2 (by decide) (by simp)] <;> simp) rfl]; funext t; simp
  have t2 : σ (fun t : Fin (n + 1) => if t.val < 0 then (2 : Fin 3) else if t.val = 0 then 1 else 0) = fun _ => 0 := by
    rw [k3_turn σ hsh 2 1 0 0 0 0 (by rw [s2 _ 0 (by decide) (by simp)] <;> simp <;> decide) rfl]; funext t; simp
  have t3 : σ (fun t : Fin (n + 1) => if t.val < 0 then (0 : Fin 3) else if t.val = 0 then 1 else 1) = (fun t : Fin (n + 1) => if t.val < n then (1 : Fin 3) else if t.val = n then 0 else 2) :=
    k3_turn σ hsh 0 1 1 0 1 2 (by rw [s1 _ (by simp)] <;> simp) rfl
  have one : ∀ a c : Fin 3, (fun t : Fin (n + 1) => if t.val < 1 then (a : Fin 3) else if t.val = 1 then c else c) = (fun t : Fin (n + 1) => if t.val < 0 then (a : Fin 3) else if t.val = 0 then a else c) := by
    intro a c; funext t; simp only [Nat.lt_one_iff, Nat.not_lt_zero, if_false]; split_ifs <;> rfl
  have t4 : σ (fun t : Fin (n + 1) => if t.val < 1 then (0 : Fin 3) else if t.val = 1 then 1 else 1) = (fun t : Fin (n + 1) => if t.val < 0 then (0 : Fin 3) else if t.val = 0 then 1 else 1) := by
    rw [one, k3_turn σ hsh 0 0 1 1 1 1 (by rw [s1 _ (by simp)] <;> simp) rfl]; funext t; simp
  have t5 : σ (fun t : Fin (n + 1) => if t.val < 1 then (1 : Fin 3) else if t.val = 1 then 2 else 2) = (fun t : Fin (n + 1) => if t.val < n then (2 : Fin 3) else if t.val = n then 0 else 0) := by
    rw [one, k3_turn σ hsh 1 1 2 0 2 0 (by rw [s2 _ 2 (by decide) (by simp)] <;> simp <;> decide) rfl]
  have t6 : σ (fun t : Fin (n + 1) => if t.val < 1 then (2 : Fin 3) else if t.val = 1 then 0 else 0) = (fun t : Fin (n + 1) => if t.val < n then (0 : Fin 3) else if t.val = n then 1 else 1) := by
    rw [one, k3_turn σ hsh 2 2 0 1 0 1 (by rw [s2 _ 0 (by decide) (by simp)] <;> simp <;> decide) rfl]
  have cst : ∀ c : Fin 3, (fun _ : Fin (n + 1) => c) = (fun t : Fin (n + 1) => if t.val < 0 then (c : Fin 3) else if t.val = 0 then c else c) := by
    intro c; funext t; simp
  have t7 : σ (fun _ => 0) = (fun t : Fin (n + 1) => if t.val < n then (0 : Fin 3) else if t.val = n then 2 else 1) := by
    rw [cst, k3_turn σ hsh 0 0 0 2 0 1 (by rw [s2 _ 0 (by decide) (by simp)] <;> simp) rfl]
  have t8 : σ (fun _ => 2) = (fun t : Fin (n + 1) => if t.val < n then (2 : Fin 3) else if t.val = n then 1 else 0) := by
    rw [cst, k3_turn σ hsh 2 2 2 1 2 0 (by rw [s2 _ 2 (by decide) (by simp)] <;> simp <;> decide) rfl]
  have sg := k3_seg hn σ hsh s3
  constructor
  · intro x O h
    rw [hG] at h
    obtain ⟨i, hi, h⟩ := h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases i with _ | i
      · exact up _ _ _ ![-1, 0, 1] 2 2 t0 (by simp) (by simp) (by decide) ((hG _ _).2 ⟨n, le_rfl, by simp; omega⟩)
      · exact up _ _ _ ![0, 0, 0] 0 1 (sg 0 2 1 (by decide) (by decide) i hi (fun h => absurd h (by decide))) (by simp only [Fin.val_last]; rw [if_neg (by omega), if_neg (by omega)]) (by simp) (by decide)
          ((hG _ _).2 ⟨i, by omega, Or.inl ⟨rfl, rfl⟩⟩)
    · rcases i with _ | i
      · exact up _ _ _ ![0, 0, 0] 0 2 t1 (by simp) (by simp) (by decide) ((hG _ _).2 ⟨n, le_rfl, by simp⟩)
      · exact up _ _ _ ![0, 1, -1] 1 2 (sg 1 0 2 (by decide) (by decide) i hi (fun h => absurd h (by decide))) (by simp only [Fin.val_last]; rw [if_neg (by omega), if_neg (by omega)]) (by simp) (by decide)
          ((hG _ _).2 ⟨i, by omega, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
    · rcases i with _ | i
      · exact up _ _ _ ![0, 1, -1] 1 0 t2 (by simp) (by simp) (by decide) ((hG _ _).2 ⟨n, le_rfl, by simp⟩)
      · exact up _ _ _ ![-1, 1, 0] 2 0 (sg 2 1 0 (by decide) (by decide) i hi (fun h => absurd h (by decide))) (by simp only [Fin.val_last]; rw [if_neg (by omega), if_neg (by omega)]) (by simp) (by decide)
          ((hG _ _).2 ⟨i, by omega, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
    · rcases i with _ | _ | i
      · exact up _ _ _ ![0, 1, -1] 1 0 t3 (by simp) (by simp) (by decide) ((hG _ _).2 ⟨n, le_rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
      · exact up _ _ _ ![-1, 1, 0] 0 1 t4 (by simp) (by simp) (by decide)
          ((hG _ _).2 ⟨0, by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩)
      · exact up _ _ _ ![-1, 1, 0] 0 1 (sg 0 1 1 (by decide) (by decide) (i + 1) hi (by omega)) (by simp only [Fin.val_last]; rw [if_neg (by omega), if_neg (by omega)]) (by simp) (by decide)
          ((hG _ _).2 ⟨i + 1, by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩)
    · rcases i with _ | _ | i
      · omega
      · exact up _ _ _ ![0, 0, 0] 1 0 t5 (by simp) (by simp) (by decide)
          ((hG _ _).2 ⟨n, le_rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl, rfl⟩)))))⟩)
      · exact up _ _ _ ![-1, 0, 1] 1 2 (sg 1 2 2 (by decide) (by decide) (i + 1) hi (by omega)) (by simp only [Fin.val_last]; rw [if_neg (by omega), if_neg (by omega)]) (by simp) (by decide)
          ((hG _ _).2 ⟨i + 1, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl, rfl⟩))))⟩)
    · rcases i with _ | _ | i
      · omega
      · exact up _ _ _ ![-1, 1, 0] 2 1 t6 (by simp) (by simp) (by decide)
          ((hG _ _).2 ⟨n, le_rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩)
      · exact up _ _ _ ![0, 0, 0] 2 0 (sg 2 0 0 (by decide) (by decide) (i + 1) hi (by omega)) (by simp only [Fin.val_last]; rw [if_neg (by omega), if_neg (by omega)]) (by simp) (by decide)
          ((hG _ _).2 ⟨i + 1, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl, rfl⟩)))))⟩)
    · exact up _ _ _ ![0, 0, 0] 0 2 t7 (by simp) rfl (by decide) ((hG _ _).2 ⟨n, le_rfl, Or.inl ⟨rfl, rfl⟩⟩)
    · exact up _ _ _ ![-1, 1, 0] 2 1 t8 (by simp) rfl (by decide) ((hG _ _).2 ⟨n, le_rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
  · have nx : ∀ x y, σ x = y → σ.SameCycle (fun _ => 0) x → σ.SameCycle (fun _ => 0) y := by
      rintro x y rfl h
      exact h.trans ⟨1, by simp⟩
    have down : ∀ (f : ℕ → Fin (n + 1) → Fin 3) (lo : ℕ), (∀ i, lo ≤ i → i + 1 ≤ n → σ (f (i + 1)) = f i) →
        σ.SameCycle (fun _ => 0) (f n) → ∀ i, lo ≤ i → i ≤ n → σ.SameCycle (fun _ => 0) (f i) := by
      intro f lo hf h0 i h1 h2
      induction h2 using Nat.decreasingInduction with
      | self => exact h0
      | of_succ k hk ih => exact nx _ _ (hf k h1 hk) (ih (by omega))
    have c0 := down (fun i => (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 2 else 1)) 0 (fun i _ hi => sg 0 2 1 (by decide) (by decide) i hi (fun h => absurd h (by decide)))
      (nx _ _ t7 (Perm.SameCycle.refl _ _))
    have c4 := down (fun i => (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 2 else 2)) 1 (fun i h1 hi => sg 1 2 2 (by decide) (by decide) i hi (fun _ => h1))
      (nx _ _ t0 (c0 0 le_rfl (by omega)))
    have c5 := down (fun i => (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 0 else 0)) 1 (fun i h1 hi => sg 2 0 0 (by decide) (by decide) i hi (fun _ => h1))
      (nx _ _ t5 (c4 1 le_rfl (by omega)))
    have c3 := down (fun i => (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 1 else 1)) 1 (fun i h1 hi => sg 0 1 1 (by decide) (by decide) i hi (fun _ => h1))
      (nx _ _ t6 (c5 1 le_rfl (by omega)))
    have c3' := nx _ _ t4 (c3 1 le_rfl (by omega))
    have c1 := down (fun i => (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 0 else 2)) 0 (fun i _ hi => sg 1 0 2 (by decide) (by decide) i hi (fun h => absurd h (by decide)))
      (nx _ _ t3 c3')
    have c7 := nx _ _ t1 (c1 0 le_rfl (by omega))
    have c2 := down (fun i => (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 1 else 0)) 0 (fun i _ hi => sg 2 1 0 (by decide) (by decide) i hi (fun h => absurd h (by decide)))
      (nx _ _ t8 c7)
    intro x O h
    rw [hG] at h
    obtain ⟨i, hi, h⟩ := h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact c0 i (by omega) hi
    · exact c1 i (by omega) hi
    · exact c2 i (by omega) hi
    · rcases i with _ | i
      · exact c3'
      · exact c3 (i + 1) (by omega) hi
    · exact c4 i h1 hi
    · exact c5 i h1 hi
    · exact Perm.SameCycle.refl _ _
    · exact c7


/-- The constant words lie on the main cycle. -/
theorem k3_const {n : ℕ} (G0 : (Fin (n + 1) → Fin 3) → (Fin 3 → ℤ) → Prop)
    (hG0 : ∀ x O, G0 x O ↔ ∃ i : ℕ, i ≤ n ∧ (
      (x = (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 2 else 1) ∧ O = ![0, 0, 0]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 0 else 2) ∧ O = ![0, 1, -1]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 1 else 0) ∧ O = ![-1, 1, 0]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 1 else 1) ∧ O = ![-1, 1, 0]) ∨
      (1 ≤ i ∧ x = (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 2 else 2) ∧ O = ![-1, 0, 1]) ∨
      (1 ≤ i ∧ x = (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 0 else 0) ∧ O = ![0, 0, 0]) ∨
      (x = (fun _ => 0) ∧ O = ![0, 1, -1]) ∨
      (x = (fun _ => 2) ∧ O = ![0, 0, 0]))) (c : Fin 3) : ∃ O, G0 (fun _ => c) O := by
  fin_cases c
  · exact ⟨_, (hG0 _ _).2 ⟨0, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩⟩
  · exact ⟨_, (hG0 _ _).2 ⟨0, by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨by funext t; simp, rfl⟩)))⟩⟩
  · exact ⟨_, (hG0 _ _).2 ⟨0, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))⟩⟩

/-- The words `aⁱ (a+1)ʲ`, `i ≥ 1`, lie on the main cycle, with these offsets. -/
theorem k3_two {n : ℕ} (G0 : (Fin (n + 1) → Fin 3) → (Fin 3 → ℤ) → Prop)
    (hG0 : ∀ x O, G0 x O ↔ ∃ i : ℕ, i ≤ n ∧ (
      (x = (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 2 else 1) ∧ O = ![0, 0, 0]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 0 else 2) ∧ O = ![0, 1, -1]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 1 else 0) ∧ O = ![-1, 1, 0]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 1 else 1) ∧ O = ![-1, 1, 0]) ∨
      (1 ≤ i ∧ x = (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 2 else 2) ∧ O = ![-1, 0, 1]) ∨
      (1 ≤ i ∧ x = (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 0 else 0) ∧ O = ![0, 0, 0]) ∨
      (x = (fun _ => 0) ∧ O = ![0, 1, -1]) ∨
      (x = (fun _ => 2) ∧ O = ![0, 0, 0]))) (i : ℕ) (hi : i ≤ n) (h1 : 1 ≤ i) :
    G0 (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 1 else 1) ![-1, 1, 0] ∧ G0 (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 2 else 2) ![-1, 0, 1] ∧ G0 (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 0 else 0) ![0, 0, 0] :=
  ⟨(hG0 _ _).2 ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩,
   (hG0 _ _).2 ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl, rfl⟩))))⟩,
   (hG0 _ _).2 ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl, rfl⟩)))))⟩⟩

/-- A constant word with its first letter changed lies on the main cycle. -/
theorem k3_near {n : ℕ} (hn : 2 ≤ n) (G0 : (Fin (n + 1) → Fin 3) → (Fin 3 → ℤ) → Prop)
    (hG0 : ∀ x O, G0 x O ↔ ∃ i : ℕ, i ≤ n ∧ (
      (x = (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 2 else 1) ∧ O = ![0, 0, 0]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 0 else 2) ∧ O = ![0, 1, -1]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 1 else 0) ∧ O = ![-1, 1, 0]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 1 else 1) ∧ O = ![-1, 1, 0]) ∨
      (1 ≤ i ∧ x = (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 2 else 2) ∧ O = ![-1, 0, 1]) ∨
      (1 ≤ i ∧ x = (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 0 else 0) ∧ O = ![0, 0, 0]) ∨
      (x = (fun _ => 0) ∧ O = ![0, 1, -1]) ∨
      (x = (fun _ => 2) ∧ O = ![0, 0, 0]))) (q : Fin (n + 1) → Fin 3) (c : Fin 3) (hq : ∀ i : Fin n, q i.succ = c) : ∃ O, G0 q O := by
  have key : ∀ b : Fin 3, q 0 = b → q = (fun t : Fin (n + 1) => if t.val < 0 then (b : Fin 3) else if t.val = 0 then b else c) := by
    rintro b rfl
    funext t
    refine Fin.cases ?_ (fun j => ?_) t
    · simp
    · rw [hq]; simp
  have key1 : ∀ b : Fin 3, q 0 = b → q = (fun t : Fin (n + 1) => if t.val < 1 then (b : Fin 3) else if t.val = 1 then c else c) := by
    intro b hb
    rw [key b hb]
    funext t; simp only [Nat.lt_one_iff, Nat.not_lt_zero, if_false]; split_ifs <;> rfl
  obtain ⟨b, hb⟩ : ∃ b, q 0 = b := ⟨_, rfl⟩
  have h2 := k3_two G0 hG0 1 (by omega) le_rfl
  have hcst : b = c → ∃ O, G0 q O := by
    rintro rfl
    have : q = fun _ => b := by rw [key b hb]; funext t; simp
    rw [this]; exact k3_const G0 hG0 b
  by_cases e : b = c
  · exact hcst e
  by_cases e1 : c = b + 1
  · rw [key1 b hb]; subst e1
    fin_cases b
    · exact ⟨_, h2.1⟩
    · exact ⟨_, h2.2.1⟩
    · exact ⟨_, h2.2.2⟩
  · have e2 : c = b + 2 := (by decide : ∀ b c : Fin 3, ¬ b = c → ¬ c = b + 1 → c = b + 2) b c e e1
    rw [key b hb]; subst e2
    fin_cases b
    · exact ⟨_, (hG0 _ _).2 ⟨0, by omega, Or.inr (Or.inl ⟨by funext t; simp, rfl⟩)⟩⟩
    · exact ⟨_, (hG0 _ _).2 ⟨0, by omega, Or.inr (Or.inr (Or.inl ⟨by funext t; simp, rfl⟩))⟩⟩
    · exact ⟨_, (hG0 _ _).2 ⟨0, by omega, Or.inl ⟨by funext t; simp, rfl⟩⟩⟩

/-- The set of words of the main cycle is closed under adding a constant. -/
theorem k3_shift {n : ℕ} (G0 : (Fin (n + 1) → Fin 3) → (Fin 3 → ℤ) → Prop)
    (hG0 : ∀ x O, G0 x O ↔ ∃ i : ℕ, i ≤ n ∧ (
      (x = (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 2 else 1) ∧ O = ![0, 0, 0]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 0 else 2) ∧ O = ![0, 1, -1]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 1 else 0) ∧ O = ![-1, 1, 0]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 1 else 1) ∧ O = ![-1, 1, 0]) ∨
      (1 ≤ i ∧ x = (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 2 else 2) ∧ O = ![-1, 0, 1]) ∨
      (1 ≤ i ∧ x = (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 0 else 0) ∧ O = ![0, 0, 0]) ∨
      (x = (fun _ => 0) ∧ O = ![0, 1, -1]) ∨
      (x = (fun _ => 2) ∧ O = ![0, 0, 0]))) (x : Fin (n + 1) → Fin 3) (h : ∃ O, G0 x O) (t : Fin 3) : ∃ O, G0 (fun i => x i + t) O := by
  have one : ∀ x : Fin (n + 1) → Fin 3, (∃ O, G0 x O) → ∃ O, G0 (fun i => x i + 1) O := by
    rintro x ⟨O, h⟩
    rw [hG0] at h
    obtain ⟨i, hi, h⟩ := h
    have ap : ∀ a c d : Fin 3, (fun s => (fun t : Fin (n + 1) => if t.val < i then (a : Fin 3) else if t.val = i then c else d) s + 1) = (fun t : Fin (n + 1) => if t.val < i then ((a + 1) : Fin 3) else if t.val = i then (c + 1) else (d + 1)) := by
      intro a c d; funext s; dsimp only; split_ifs <;> rfl
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ap]; exact ⟨_, (hG0 _ _).2 ⟨i, hi, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
    · rw [ap]; exact ⟨_, (hG0 _ _).2 ⟨i, hi, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩
    · rw [ap]; exact ⟨_, (hG0 _ _).2 ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩⟩
    · rcases Nat.eq_zero_or_pos i with rfl | h1
      · rw [ap]
        have e : (fun t : Fin (n + 1) => if t.val < 0 then ((0 + 1) : Fin 3) else if t.val = 0 then (1 + 1) else (1 + 1)) = fun _ => 2 := by funext t; simp
        rw [e]; exact k3_const G0 hG0 2
      · rw [ap]; exact ⟨_, (k3_two G0 hG0 i hi h1).2.1⟩
    · rw [ap]; exact ⟨_, (k3_two G0 hG0 i hi h1).2.2⟩
    · rw [ap]; exact ⟨_, (k3_two G0 hG0 i hi h1).1⟩
    · exact k3_const G0 hG0 1
    · exact k3_const G0 hG0 0
  fin_cases t
  · simpa using h
  · exact one x h
  · have := one _ (one x h)
    convert this using 4 with O i
    rw [add_assoc]; rfl

/-- If the main cycle is not everything, some join is possible. -/
theorem k3_join {n : ℕ} (hn : 2 ≤ n) (G0 : (Fin (n + 1) → Fin 3) → (Fin 3 → ℤ) → Prop)
    (hG0 : ∀ x O, G0 x O ↔ ∃ i : ℕ, i ≤ n ∧ (
      (x = (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 2 else 1) ∧ O = ![0, 0, 0]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 0 else 2) ∧ O = ![0, 1, -1]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 1 else 0) ∧ O = ![-1, 1, 0]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 1 else 1) ∧ O = ![-1, 1, 0]) ∨
      (1 ≤ i ∧ x = (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 2 else 2) ∧ O = ![-1, 0, 1]) ∨
      (1 ≤ i ∧ x = (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 0 else 0) ∧ O = ![0, 0, 0]) ∨
      (x = (fun _ => 0) ∧ O = ![0, 1, -1]) ∨
      (x = (fun _ => 2) ∧ O = ![0, 0, 0])))
    (σ : Perm (Fin (n + 1) → Fin 3)) (G : (Fin (n + 1) → Fin 3) → (Fin 3 → ℤ) → Prop)
    (I : (∀ x (i : Fin n), σ x i.castSucc = x i.succ) ∧
      (∀ x O O', G x O → G x O' → O = O') ∧
      (∀ x O, G x O → G (σ x) (fun j => O j + (if j = σ x (Fin.last n) then 1 else 0) - (if j = x 0 + 1 then 1 else 0))) ∧
      (∀ x O, G x O → σ.SameCycle (fun _ => 0) x) ∧
      (∀ x O, G x O → (∃ O, G0 x O) ∨ ((O = ![0, 0, 0] ∨ O = ![-1, 1, 0] ∨ O = ![0, 1, -1]) ∧ ∀ t : Fin 3, G (fun i => x i + t) O)) ∧
      (∀ x, (¬ ∃ O, G x O) → σ x (Fin.last n) = x 0 + 1) ∧
      (∀ x O, G0 x O → G x O))
    (hne : ¬ ∀ x, ∃ O, G x O) :
    ∃ (p q : Fin (n + 1) → Fin 3) (O : Fin 3 → ℤ), G p O ∧ (¬ ∃ O, G q O) ∧ (∀ i : Fin n, p i.succ = q i.succ) ∧
      ((fun j => O j + (if j = q 0 + 1 then 1 else 0) - (if j = p 0 + 1 then 1 else 0) : Fin 3 → ℤ) = ![0, 0, 0] ∨
      (fun j => O j + (if j = q 0 + 1 then 1 else 0) - (if j = p 0 + 1 then 1 else 0) : Fin 3 → ℤ) = ![-1, 1, 0] ∨
      (fun j => O j + (if j = q 0 + 1 then 1 else 0) - (if j = p 0 + 1 then 1 else 0) : Fin 3 → ℤ) = ![0, 1, -1]) := by
  obtain ⟨hsh, huniq, hstep, hconn, hord, hout, hle⟩ := I
  have hT : ∀ x, (∃ O, G x O) → ∀ t : Fin 3, ∃ O, G (fun i => x i + t) O := by
    rintro x ⟨O, h⟩ t
    rcases hord x O h with h' | ⟨-, h'⟩
    · obtain ⟨O', h''⟩ := k3_shift G0 hG0 x h' t
      exact ⟨O', hle _ _ h''⟩
    · exact ⟨O, h' t⟩
  by_contra hno
  -- so a word off the main cycle has no good neighbour on it
  have J : ∀ p q : Fin (n + 1) → Fin 3, (∃ O, G p O) → (∀ i : Fin n, p i.succ = q i.succ) →
      (∀ (a : Fin 3) (i : ℕ), i ≤ n → p ≠ (fun t : Fin (n + 1) => if t.val < i then (a : Fin 3) else if t.val = i then (a + 2) else (a + 1))) → ∃ O, G q O := by
    rintro p q ⟨O, hp⟩ hpq hgood
    by_contra hq
    have hq' : ∀ t : Fin 3, ¬ ∃ O, G (fun i => q i + t) O := by
      intro t h
      have := hT _ h (-t)
      simp only [add_neg_cancel_right] at this
      exact hq this
    have hb : q 0 ≠ p 0 := by
      intro e
      apply hq
      have : q = p := by
        funext i; refine Fin.cases e (fun j => (hpq j).symm) i
      rw [this]; exact ⟨O, hp⟩
    have go : ∀ (t : Fin 3) (O : Fin 3 → ℤ), G (fun i => p i + t) O →
        ((fun j => O j + (if j = q 0 + t + 1 then 1 else 0) - (if j = p 0 + t + 1 then 1 else 0) : Fin 3 → ℤ) = ![0, 0, 0] ∨
      (fun j => O j + (if j = q 0 + t + 1 then 1 else 0) - (if j = p 0 + t + 1 then 1 else 0) : Fin 3 → ℤ) = ![-1, 1, 0] ∨
      (fun j => O j + (if j = q 0 + t + 1 then 1 else 0) - (if j = p 0 + t + 1 then 1 else 0) : Fin 3 → ℤ) = ![0, 1, -1]) → False := fun t O h1 h2 =>
      hno ⟨_, _, O, h1, hq' t, fun i => by simp only [hpq], h2⟩
    have hcst : ∀ c : Fin 3, p = (fun _ => c) → False := by
      rintro c rfl
      obtain ⟨O', h⟩ := k3_near hn G0 hG0 q c (fun i => (hpq i).symm)
      exact hq ⟨O', hle _ _ h⟩
    rcases hord p O hp with ⟨O', h⟩ | ⟨hV, h⟩
    · rw [hG0] at h
      obtain ⟨i, hi, h⟩ := h
      have ap : ∀ a c d u : Fin 3, (fun s => (fun t : Fin (n + 1) => if t.val < i then (a : Fin 3) else if t.val = i then c else d) s + u) = (fun t : Fin (n + 1) => if t.val < i then ((a + u) : Fin 3) else if t.val = i then (c + u) else (d + u)) := by
        intro a c d u; funext s; dsimp only; split_ifs <;> rfl
      have p0 : ∀ a c d : Fin 3, 1 ≤ i → (fun t : Fin (n + 1) => if t.val < i then (a : Fin 3) else if t.val = i then c else d) 0 = a := by
        intro a c d h1; exact if_pos (show (0 : Fin (n + 1)).val < i from h1)
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h1, h, -⟩ | ⟨h1, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact hgood 0 i hi h
      · exact hgood 1 i hi h
      · exact hgood 2 i hi h
      · rcases Nat.eq_zero_or_pos i with rfl | h1
        · exact hcst 1 (by rw [h]; funext t; simp)
        · have K := k3_two G0 hG0 i hi h1
          have e0 : p 0 = 0 := by rw [h]; exact p0 _ _ _ h1
          rw [e0] at hb go
          obtain hb2 | hb2 : q 0 = 1 ∨ q 0 = 2 := by revert hb; generalize q 0 = b; revert b; decide
          · refine go 1 ![-1, 0, 1] (by rw [h, ap]; exact hle _ _ K.2.1) ?_
            rw [hb2]; decide
          · refine go 0 ![-1, 1, 0] (by rw [h, ap]; exact hle _ _ K.1) ?_
            rw [hb2]; decide
      · have K := k3_two G0 hG0 i hi h1
        have e0 : p 0 = 1 := by rw [h]; exact p0 _ _ _ h1
        rw [e0] at hb go
        obtain hb2 | hb2 : q 0 = 2 ∨ q 0 = 0 := by revert hb; generalize q 0 = b; revert b; decide
        · refine go 0 ![-1, 0, 1] (by rw [h, ap]; exact hle _ _ K.2.1) ?_
          rw [hb2]; decide
        · refine go 2 ![-1, 1, 0] (by rw [h, ap]; exact hle _ _ K.1) ?_
          rw [hb2]; decide
      · have K := k3_two G0 hG0 i hi h1
        have e0 : p 0 = 2 := by rw [h]; exact p0 _ _ _ h1
        rw [e0] at hb go
        obtain hb2 | hb2 : q 0 = 0 ∨ q 0 = 1 := by revert hb; generalize q 0 = b; revert b; decide
        · refine go 2 ![-1, 0, 1] (by rw [h, ap]; exact hle _ _ K.2.1) ?_
          rw [hb2]; decide
        · refine go 1 ![-1, 1, 0] (by rw [h, ap]; exact hle _ _ K.1) ?_
          rw [hb2]; decide
      · exact hcst 0 h
      · exact hcst 2 h
    · have D : ∀ a b : Fin 3, b ≠ a → ∀ O : Fin 3 → ℤ, (O = ![0, 0, 0] ∨ O = ![-1, 1, 0] ∨ O = ![0, 1, -1]) → ∃ t : Fin 3,
          ((fun j => O j + (if j = b + t + 1 then 1 else 0) - (if j = a + t + 1 then 1 else 0) : Fin 3 → ℤ) = ![0, 0, 0] ∨
      (fun j => O j + (if j = b + t + 1 then 1 else 0) - (if j = a + t + 1 then 1 else 0) : Fin 3 → ℤ) = ![-1, 1, 0] ∨
      (fun j => O j + (if j = b + t + 1 then 1 else 0) - (if j = a + t + 1 then 1 else 0) : Fin 3 → ℤ) = ![0, 1, -1]) := by
        rintro a b hab O (rfl | rfl | rfl) <;> revert a b <;> decide
      obtain ⟨t, ht⟩ := D (p 0) (q 0) hb O hV
      exact go t O (h t) ht
  refine hne fun x => ?_
  have hcl : ∀ y, (∃ O, G (σ y) O) → ∃ O, G y O := by
    rintro y ⟨O, h⟩
    have h1 : σ.SameCycle (σ y) y := (show σ.SameCycle y (σ y) from ⟨1, by simp⟩).symm
    exact closed_cycle σ (fun y => ∃ O, G y O) (fun a ⟨O, h⟩ => ⟨_, hstep a O h⟩) h1 ⟨O, h⟩
  have W : ∀ t, t ≤ n → ∃ O, G (fun i : Fin (n + 1) => if h : i.val + (n - t) < n + 1 then x ⟨i.val + (n - t), h⟩ else x (Fin.last n) + 1) O := by
    intro t
    induction t with
    | zero =>
      intro _
      obtain ⟨O, h⟩ := k3_near hn G0 hG0 (fun i : Fin (n + 1) => if h : i.val + (n - 0) < n + 1 then x ⟨i.val + (n - 0), h⟩ else x (Fin.last n) + 1) (x (Fin.last n) + 1) (fun i => by
        rw [dif_neg]; simp)
      exact ⟨O, hle _ _ h⟩
    | succ t ih =>
      intro ht
      obtain ⟨O, h⟩ := ih (by omega)
      obtain ⟨s, hs⟩ : ∃ s, s = n - (t + 1) := ⟨_, rfl⟩
      have hs' : n - t = s + 1 := by omega
      rw [hs'] at h
      rw [← hs]
      refine J (Fin.cons (x (Fin.last n)) (Fin.tail (fun i : Fin (n + 1) => if h : i.val + s < n + 1 then x ⟨i.val + s, h⟩ else x (Fin.last n) + 1))) _ ?_ (fun i => by rw [Fin.cons_succ, Fin.tail]) ?_
      · by_contra hp
        refine hp (hcl _ ⟨O, ?_⟩)
        convert h using 1
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [hout _ hp, Fin.cons_zero, dif_neg (by simp)]
        · rw [hsh, Fin.cons_succ, Fin.tail]
          simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_assoc, Nat.add_comm 1 s]
      · intro a i hi e
        rcases Nat.eq_zero_or_pos s with rfl | hs0
        · have e1 := congrFun e 0
          have e2 := congrFun e (Fin.last n)
          have l : Fin.last n = Fin.succ ⟨n - 1, by omega⟩ := by ext; simp; omega
          have e3 : (Fin.cons (x (Fin.last n)) (Fin.tail (fun i : Fin (n + 1) => if h : i.val + 0 < n + 1 then x ⟨i.val + 0, h⟩ else x (Fin.last n) + 1)) : Fin (n + 1) → Fin 3) (Fin.last n) = x (Fin.last n) := by
            conv_lhs => rw [l]
            rw [Fin.cons_succ, Fin.tail, dif_pos (by simp; omega)]
            congr 1; ext; simp; omega
          rw [e3] at e2
          rw [Fin.cons_zero, e2] at e1
          have z : (0 : Fin (n + 1)).val = 0 := rfl
          have z' : (Fin.last n).val = n := rfl
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)] at e1
            exact absurd e1 ((by decide : ∀ a : Fin 3, ¬ a + 1 = a + 2) a)
          · rcases Nat.lt_or_ge i n with hin | hin
            · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at e1
              exact absurd e1 ((by decide : ∀ a : Fin 3, ¬ a + 1 = a) a)
            · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)] at e1
              exact absurd e1 ((by decide : ∀ a : Fin 3, ¬ a + 2 = a) a)
        · have e1 : (Fin.cons (x (Fin.last n)) (Fin.tail (fun i : Fin (n + 1) => if h : i.val + s < n + 1 then x ⟨i.val + s, h⟩ else x (Fin.last n) + 1)) : Fin (n + 1) → Fin 3) ⟨n - s, by omega⟩ = x (Fin.last n) := by
            by_cases h0 : n - s = 0
            · have : (⟨n - s, by omega⟩ : Fin (n + 1)) = 0 := by ext; simp [h0]
              rw [this, Fin.cons_zero]
            · have : (⟨n - s, by omega⟩ : Fin (n + 1)) = Fin.succ ⟨n - s - 1, by omega⟩ := by ext; simp; omega
              rw [this, Fin.cons_succ, Fin.tail, dif_pos (by simp; omega)]
              congr 1; ext; simp; omega
          have e2 : (Fin.cons (x (Fin.last n)) (Fin.tail (fun i : Fin (n + 1) => if h : i.val + s < n + 1 then x ⟨i.val + s, h⟩ else x (Fin.last n) + 1)) : Fin (n + 1) → Fin 3) ⟨n - s + 1, by omega⟩ = x (Fin.last n) + 1 := by
            have : (⟨n - s + 1, by omega⟩ : Fin (n + 1)) = Fin.succ ⟨n - s, by omega⟩ := by ext; simp
            rw [this, Fin.cons_succ, Fin.tail, dif_neg (by simp; omega)]
          rw [e] at e1 e2
          rw [← e1] at e2
          dsimp only at e2
          split_ifs at e2 <;> first | omega | (exfalso; clear * - e2; revert e2; revert a; decide)
  obtain ⟨O, h⟩ := W n le_rfl
  refine ⟨O, ?_⟩
  convert h using 1
  funext i
  rw [dif_pos (by omega)]
  congr 1; ext; simp


/-- A single cycle through all words, with its offsets. -/
theorem k3_full {n : ℕ} (hn : 2 ≤ n) (G0 : (Fin (n + 1) → Fin 3) → (Fin 3 → ℤ) → Prop)
    (hG0 : ∀ x O, G0 x O ↔ ∃ i : ℕ, i ≤ n ∧ (
      (x = (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 2 else 1) ∧ O = ![0, 0, 0]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 0 else 2) ∧ O = ![0, 1, -1]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 1 else 0) ∧ O = ![-1, 1, 0]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 1 else 1) ∧ O = ![-1, 1, 0]) ∨
      (1 ≤ i ∧ x = (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 2 else 2) ∧ O = ![-1, 0, 1]) ∨
      (1 ≤ i ∧ x = (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 0 else 0) ∧ O = ![0, 0, 0]) ∨
      (x = (fun _ => 0) ∧ O = ![0, 1, -1]) ∨
      (x = (fun _ => 2) ∧ O = ![0, 0, 0]))) :
    ∃ (σ : Perm (Fin (n + 1) → Fin 3)) (G : (Fin (n + 1) → Fin 3) → (Fin 3 → ℤ) → Prop),
      ((∀ x (i : Fin n), σ x i.castSucc = x i.succ) ∧
      (∀ x O O', G x O → G x O' → O = O') ∧
      (∀ x O, G x O → G (σ x) (fun j => O j + (if j = σ x (Fin.last n) then 1 else 0) - (if j = x 0 + 1 then 1 else 0))) ∧
      (∀ x O, G x O → σ.SameCycle (fun _ => 0) x) ∧
      (∀ x O, G x O → (∃ O, G0 x O) ∨ ((O = ![0, 0, 0] ∨ O = ![-1, 1, 0] ∨ O = ![0, 1, -1]) ∧ ∀ t : Fin 3, G (fun i => x i + t) O)) ∧
      (∀ x, (¬ ∃ O, G x O) → σ x (Fin.last n) = x 0 + 1) ∧
      (∀ x O, G0 x O → G x O)) ∧ ∀ x, ∃ O, G x O := by
  classical
  have key : ∀ N : ℕ, ∀ (σ : Perm (Fin (n + 1) → Fin 3)) (G : (Fin (n + 1) → Fin 3) → (Fin 3 → ℤ) → Prop),
      ((∀ x (i : Fin n), σ x i.castSucc = x i.succ) ∧
      (∀ x O O', G x O → G x O' → O = O') ∧
      (∀ x O, G x O → G (σ x) (fun j => O j + (if j = σ x (Fin.last n) then 1 else 0) - (if j = x 0 + 1 then 1 else 0))) ∧
      (∀ x O, G x O → σ.SameCycle (fun _ => 0) x) ∧
      (∀ x O, G x O → (∃ O, G0 x O) ∨ ((O = ![0, 0, 0] ∨ O = ![-1, 1, 0] ∨ O = ![0, 1, -1]) ∧ ∀ t : Fin 3, G (fun i => x i + t) O)) ∧
      (∀ x, (¬ ∃ O, G x O) → σ x (Fin.last n) = x 0 + 1) ∧
      (∀ x O, G0 x O → G x O)) → (Finset.univ.filter fun x => ¬ ∃ O, G x O).card ≤ N →
      ∃ (σ : Perm (Fin (n + 1) → Fin 3)) (G : (Fin (n + 1) → Fin 3) → (Fin 3 → ℤ) → Prop),
      ((∀ x (i : Fin n), σ x i.castSucc = x i.succ) ∧
      (∀ x O O', G x O → G x O' → O = O') ∧
      (∀ x O, G x O → G (σ x) (fun j => O j + (if j = σ x (Fin.last n) then 1 else 0) - (if j = x 0 + 1 then 1 else 0))) ∧
      (∀ x O, G x O → σ.SameCycle (fun _ => 0) x) ∧
      (∀ x O, G x O → (∃ O, G0 x O) ∨ ((O = ![0, 0, 0] ∨ O = ![-1, 1, 0] ∨ O = ![0, 1, -1]) ∧ ∀ t : Fin 3, G (fun i => x i + t) O)) ∧
      (∀ x, (¬ ∃ O, G x O) → σ x (Fin.last n) = x 0 + 1) ∧
      (∀ x O, G0 x O → G x O)) ∧ ∀ x, ∃ O, G x O := by
    intro N
    induction N with
    | zero =>
      intro σ G I h
      refine ⟨σ, G, I, fun x => ?_⟩
      by_contra hx
      have : x ∈ Finset.univ.filter fun x => ¬ ∃ O, G x O := by simpa using hx
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp h)] at this
      simp at this
    | succ N ih =>
      intro σ G I h
      by_cases hall : ∀ x, ∃ O, G x O
      · exact ⟨σ, G, I, hall⟩
      obtain ⟨p, q, O, hp, hq, hpq, hv⟩ := k3_join hn G0 hG0 σ G I hall
      obtain ⟨hsh, huniq, hstep, hconn, hord, hout, hle⟩ := I
      obtain ⟨σ', G', a1, a2, a3, a4, a5, a6, a7, a8⟩ := k3_extend (fun _ => 0) σ G (fun x => ∃ O, G0 x O)
        hsh huniq hstep hconn hord hout p q O hp hq hpq hv
      refine ih σ' G' ⟨a1, a2, a3, a4, a5, a6, fun x O h => a7 _ _ (hle _ _ h)⟩ ?_
      refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) h)
      rw [Finset.ssubset_iff_of_subset (fun z hz => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact fun ⟨O, h⟩ => hz ⟨O, a7 _ _ h⟩)]
      exact ⟨q, by simpa using hq, by simpa using a8⟩
  obtain ⟨σ, hsh, s1, s2, s3⟩ := k3_start hn
  obtain ⟨hstep, hconn⟩ := k3_step hn G0 hG0 σ hsh s1 s2 s3
  refine key _ σ G0 ⟨hsh, k3_uniq hn G0 hG0, hstep, hconn, fun x O h => Or.inl ⟨O, h⟩, fun x hx => ?_, fun _ _ h => h⟩ le_rfl
  by_cases hc : ∀ i j : Fin n, x i.succ = x j.succ
  · exact absurd (k3_near hn G0 hG0 x (x (Fin.succ ⟨0, by omega⟩)) fun i => hc i _) hx
  · push Not at hc
    obtain ⟨i, j, h⟩ := hc
    exact s3 x i j h

/-- The offsets keep each difference in an interval of length `n + 1`. -/
theorem k3_bounds {n : ℕ} (hn : 2 ≤ n) (G0 : (Fin (n + 1) → Fin 3) → (Fin 3 → ℤ) → Prop)
    (hG0 : ∀ x O, G0 x O ↔ ∃ i : ℕ, i ≤ n ∧ (
      (x = (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 2 else 1) ∧ O = ![0, 0, 0]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 0 else 2) ∧ O = ![0, 1, -1]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 1 else 0) ∧ O = ![-1, 1, 0]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 1 else 1) ∧ O = ![-1, 1, 0]) ∨
      (1 ≤ i ∧ x = (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 2 else 2) ∧ O = ![-1, 0, 1]) ∨
      (1 ≤ i ∧ x = (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 0 else 0) ∧ O = ![0, 0, 0]) ∨
      (x = (fun _ => 0) ∧ O = ![0, 1, -1]) ∨
      (x = (fun _ => 2) ∧ O = ![0, 0, 0]))) (G : (Fin (n + 1) → Fin 3) → (Fin 3 → ℤ) → Prop)
    (huniq : ∀ x O O', G x O → G x O' → O = O')
    (hord : ∀ x O, G x O → (∃ O, G0 x O) ∨ ((O = ![0, 0, 0] ∨ O = ![-1, 1, 0] ∨ O = ![0, 1, -1]) ∧ ∀ t : Fin 3, G (fun i => x i + t) O))
    (hle : ∀ x O, G0 x O → G x O) (x : Fin (n + 1) → Fin 3) (O : Fin 3 → ℤ) (h : G x O) (a : Fin 3) :
    (∑ i, if x i = a then (1 : ℤ) else 0) - (n + 1) + (if a = 1 then 1 else 0) ≤ O a ∧ O a ≤ (∑ i, if x i = a then (1 : ℤ) else 0) + (if a = 1 then 1 else 0) := by
  have nn : ∀ (x : Fin (n + 1) → Fin 3) (a : Fin 3), 0 ≤ (∑ i, if x i = a then (1 : ℤ) else 0) := fun x a =>
    Finset.sum_nonneg fun i _ => by split <;> norm_num
  have e : ∑ _i : Fin (n + 1), (1 : ℤ) = n + 1 := by simp
  have le : ∀ (x : Fin (n + 1) → Fin 3) (a : Fin 3), (∑ i, if x i = a then (1 : ℤ) else 0) ≤ n + 1 := fun x a => by
    rw [← e]; exact Finset.sum_le_sum fun i _ => by split <;> norm_num
  have lt : ∀ (x : Fin (n + 1) → Fin 3) (a : Fin 3), (∃ i, x i ≠ a) → (∑ i, if x i = a then (1 : ℤ) else 0) ≤ n := by
    rintro x a ⟨i, hi⟩
    have : (∑ i, if x i = a then (1 : ℤ) else 0) < ∑ _i : Fin (n + 1), (1 : ℤ) :=
      Finset.sum_lt_sum (fun i _ => by split <;> norm_num) ⟨i, Finset.mem_univ _, by simp [hi]⟩
    rw [e] at this; linarith
  have ge : ∀ (x : Fin (n + 1) → Fin 3) (a : Fin 3), (∃ i, x i = a) → 1 ≤ (∑ i, if x i = a then (1 : ℤ) else 0) := by
    rintro x a ⟨i, hi⟩
    have := Finset.single_le_sum (f := fun i => if x i = a then (1 : ℤ) else 0) (fun i _ => by split <;> norm_num) (Finset.mem_univ i)
    simpa [hi] using this
  have C : ∀ a c : Fin 3, (∑ _i : Fin (n + 1), if c = a then (1 : ℤ) else 0) = if c = a then (n : ℤ) + 1 else 0 := by
    intro a c; split_ifs <;> simp
  -- words that are not constant
  have nc : ∀ (x : Fin (n + 1) → Fin 3) (O : Fin 3 → ℤ), (∀ c, ∃ i, x i ≠ c) → (O = ![0, 0, 0] ∨ O = ![-1, 1, 0] ∨ O = ![0, 1, -1]) → ∀ a,
      (∑ i, if x i = a then (1 : ℤ) else 0) - (n + 1) + (if a = 1 then 1 else 0) ≤ O a ∧ O a ≤ (∑ i, if x i = a then (1 : ℤ) else 0) + (if a = 1 then 1 else 0) := by
    rintro x O hx (rfl | rfl | rfl) a <;>
    · have h1 := nn x a
      have h2 := lt x a (hx a)
      generalize (∑ i, if x i = a then (1 : ℤ) else 0) = N at h1 h2 ⊢
      fin_cases a <;> simp <;> constructor <;> linarith
  have nc2 : ∀ x : Fin (n + 1) → Fin 3, (∀ c, ∃ i, x i ≠ c) → (∃ i, x i = 2) → ∀ a,
      (∑ i, if x i = a then (1 : ℤ) else 0) - (n + 1) + (if a = 1 then 1 else 0) ≤ (![-1, 0, 1] : Fin 3 → ℤ) a ∧ (![-1, 0, 1] : Fin 3 → ℤ) a ≤ (∑ i, if x i = a then (1 : ℤ) else 0) + (if a = 1 then 1 else 0) := by
    intro x hx h2 a
    have h1 := nn x a
    have h3 := lt x a (hx a)
    have h4 : a = 2 → 1 ≤ (∑ i, if x i = a then (1 : ℤ) else 0) := by rintro rfl; exact ge x _ h2
    generalize (∑ i, if x i = a then (1 : ℤ) else 0) = N at h1 h3 h4 ⊢
    fin_cases a
    · simp; constructor <;> linarith
    · simp; constructor <;> linarith
    · have := h4 rfl
      simp; constructor <;> linarith
  have two : ∀ (x : Fin (n + 1) → Fin 3) (i j : Fin (n + 1)), x i ≠ x j → ∀ c, ∃ i, x i ≠ c := by
    intro x i j hij c
    by_contra hcon
    push Not at hcon
    exact hij ((hcon i).trans (hcon j).symm)
  have ends : ∀ (a c d : Fin 3) (i : ℕ), i ≤ n → (c = d → 1 ≤ i) → a ≠ c → a ≠ d → ∀ b, ∃ s, (fun t : Fin (n + 1) => if t.val < i then (a : Fin 3) else if t.val = i then c else d) s ≠ b := by
    intro a c d i hi hcd hac had
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · refine two _ 0 (Fin.last n) ?_
      have : c ≠ d := fun h => absurd (hcd h) (by omega)
      have h0 : n ≠ 0 := by omega
      simpa [h0] using this
    · refine two _ 0 (Fin.last n) ?_
      have h0 : ¬ n < i := by omega
      simp only [Fin.val_zero, Fin.val_last, h1, h0, if_true, if_false]
      split_ifs <;> assumption
  have h0 : ∀ O, G0 x O → (∑ i, if x i = a then (1 : ℤ) else 0) - (n + 1) + (if a = 1 then 1 else 0) ≤ O a ∧ O a ≤ (∑ i, if x i = a then (1 : ℤ) else 0) + (if a = 1 then 1 else 0) := by
    intro O h
    rw [hG0] at h
    obtain ⟨i, hi, h⟩ := h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact nc _ _ (ends 0 2 1 i hi (fun h => absurd h (by decide)) (by decide) (by decide)) (Or.inl rfl) a
    · exact nc _ _ (ends 1 0 2 i hi (fun h => absurd h (by decide)) (by decide) (by decide)) (Or.inr (Or.inr rfl)) a
    · exact nc _ _ (ends 2 1 0 i hi (fun h => absurd h (by decide)) (by decide) (by decide)) (Or.inr (Or.inl rfl)) a
    · rcases Nat.eq_zero_or_pos i with rfl | h1
      · have : (fun t : Fin (n + 1) => if t.val < 0 then (0 : Fin 3) else if t.val = 0 then 1 else 1) = fun _ => 1 := by funext t; simp
        rw [this, C]
        fin_cases a <;> simp <;> linarith
      · exact nc _ _ (ends 0 1 1 i hi (fun _ => h1) (by decide) (by decide)) (Or.inr (Or.inl rfl)) a
    · exact nc2 _ (ends 1 2 2 i hi (fun _ => h1) (by decide) (by decide)) ⟨Fin.last n, by
        simp only [Fin.val_last]; rw [if_neg (by omega), ite_self]⟩ a
    · exact nc _ _ (ends 2 0 0 i hi (fun _ => h1) (by decide) (by decide)) (Or.inl rfl) a
    · rw [C]; fin_cases a <;> simp <;> linarith
    · rw [C]; fin_cases a <;> simp <;> linarith
  rcases hord x O h with ⟨O', h'⟩ | ⟨hV, -⟩
  · rw [huniq x O O' h (hle _ _ h')]; exact h0 O' h'
  · by_cases hc : ∀ c, ∃ i, x i ≠ c
    · exact nc x O hc hV a
    · push Not at hc
      obtain ⟨c, hc⟩ := hc
      obtain rfl : x = fun _ => c := funext hc
      obtain ⟨O', h'⟩ := k3_const G0 hG0 c
      rw [huniq _ O O' h (hle _ _ h')]; exact h0 O' h'


/-- **Three letters**: every order at least three. -/
theorem ternary (n : ℕ) (hn : 2 ≤ n) : ∃ w : ℕ → Fin 3, IsDeBruijn (n + 1) 3 w ∧
    ∀ s L (a b : Fin 3), L ≤ 3 ^ (n + 1) → occ w a s L ≤ occ w b s L + (n + 1) := by
  classical
  obtain ⟨G0, hG0⟩ : ∃ G0 : (Fin (n + 1) → Fin 3) → (Fin 3 → ℤ) → Prop, ∀ x O, G0 x O ↔ ∃ i : ℕ, i ≤ n ∧ (
      (x = (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 2 else 1) ∧ O = ![0, 0, 0]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 0 else 2) ∧ O = ![0, 1, -1]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 1 else 0) ∧ O = ![-1, 1, 0]) ∨
      (x = (fun t : Fin (n + 1) => if t.val < i then (0 : Fin 3) else if t.val = i then 1 else 1) ∧ O = ![-1, 1, 0]) ∨
      (1 ≤ i ∧ x = (fun t : Fin (n + 1) => if t.val < i then (1 : Fin 3) else if t.val = i then 2 else 2) ∧ O = ![-1, 0, 1]) ∨
      (1 ≤ i ∧ x = (fun t : Fin (n + 1) => if t.val < i then (2 : Fin 3) else if t.val = i then 0 else 0) ∧ O = ![0, 0, 0]) ∨
      (x = (fun _ => 0) ∧ O = ![0, 1, -1]) ∨
      (x = (fun _ => 2) ∧ O = ![0, 0, 0])) := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨σ, G, ⟨hsh, huniq, hstep, hconn, hord, hout, hle⟩, hall⟩ := k3_full hn G0 hG0
  have hsame : ∀ x, σ.SameCycle (fun _ => 0) x := fun x => (hall x).elim fun O h => hconn x O h
  have hcard : (Finset.univ : Finset (Fin (n + 1) → Fin 3)).card = 3 ^ (n + 1) := by simp
  have hcyc : σ.IsCycleOn (↑(Finset.univ : Finset (Fin (n + 1) → Fin 3))) :=
    ⟨by simpa using σ.bijective.bijOn_univ, fun x _ y _ => (hsame x).symm.trans (hsame y)⟩
  have hfix : ∀ (k : ℕ) x, (σ ^ k) x = x ↔ 3 ^ (n + 1) ∣ k := fun k x => by
    rw [← hcard]; exact hcyc.pow_apply_eq (Finset.mem_univ x)
  have hinj : ∀ i j, i ≤ j → j < 3 ^ (n + 1) → (σ ^ i) (fun _ => 0) = (σ ^ j) (fun _ => 0) → i = j := by
    intro i j hij hj h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [pow_add, Perm.mul_apply] at h
    have h1 := (hfix d _).1 ((σ ^ i).injective h).symm
    have := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
    omega
  have hwin : ∀ (t : ℕ) (x : Fin (n + 1) → Fin 3) (i : Fin (n + 1)) (h : i.val + t < n + 1), (σ ^ t) x i = x ⟨i.val + t, h⟩ := by
    intro t
    induction t with
    | zero => intro x i h; simp
    | succ t ih =>
      intro x i h
      rw [pow_succ', Perm.mul_apply]
      have e : (⟨i.val, by omega⟩ : Fin n).castSucc = i := Fin.ext rfl
      have h1 := hsh ((σ ^ t) x) ⟨i.val, by omega⟩
      rw [e] at h1
      rw [h1, ih x _ (by simp; omega)]
      congr 1; ext; simp; omega
  refine ⟨fun i => (σ ^ i) (fun _ => 0) 0, ⟨fun i => ?_, fun i j hi hj h => ?_⟩, ?_⟩
  · show (σ ^ (i + 3 ^ (n + 1))) (fun _ => 0) 0 = (σ ^ i) (fun _ => 0) 0
    rw [pow_add, Perm.mul_apply, (hfix _ _).2 dvd_rfl]
  · have e : (σ ^ i) (fun _ => 0) = (σ ^ j) (fun _ => 0) := by
      funext t
      have ht := h t.val t.isLt
      have q : ∀ i, (σ ^ (i + t.val)) (fun _ => 0) 0 = (σ ^ i) (fun _ => 0) t := by
        intro i
        rw [Nat.add_comm i, pow_add, Perm.mul_apply, hwin t.val _ 0 (by simp; omega)]
        exact congrArg _ (Fin.ext (by simp))
      simp only [q] at ht
      exact ht
    rcases le_total i j with h' | h'
    · exact hinj i j h' hj e
    · exact (hinj j i h' hi e.symm).symm
  · intro s L a b _
    -- the offset minus the letters in the window follows the difference of two consecutive letters
    have hpath : ∀ L, ∀ O, G ((σ ^ s) fun _ => 0) O → ∃ O', G ((σ ^ (s + L)) fun _ => 0) O' ∧ ∀ a : Fin 3,
        O' a - (∑ i, if ((σ ^ (s + L)) fun _ => 0) i = a then (1 : ℤ) else 0) =
          O a - (∑ i, if ((σ ^ s) fun _ => 0) i = a then (1 : ℤ) else 0) +
            occ (fun i => (σ ^ i) (fun _ => 0) 0) a s L - occ (fun i => (σ ^ i) (fun _ => 0) 0) (a - 1) s L := by
      intro L O hO
      induction L with
      | zero => exact ⟨O, hO, fun a => by simp [occ]⟩
      | succ L ih =>
        obtain ⟨O', h1, h2⟩ := ih
        have h3 := hstep _ _ h1
        rw [← Perm.mul_apply, ← pow_succ'] at h3
        refine ⟨_, h3, fun a => ?_⟩
        rw [occ_succ, occ_succ, ← Nat.add_assoc]
        have h4 := h2 a
        have h5 : (∑ i, if ((σ ^ (s + L + 1)) fun _ => 0) i = a then (1 : ℤ) else 0) =
            (∑ i, if ((σ ^ (s + L)) fun _ => 0) i = a then (1 : ℤ) else 0) +
              (if ((σ ^ (s + L + 1)) fun _ => 0) (Fin.last n) = a then 1 else 0) -
              (if ((σ ^ (s + L)) fun _ => 0) 0 = a then 1 else 0) := by
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := fun i => if ((σ ^ (s + L)) fun _ => 0) i = a then (1 : ℤ) else 0)]
          have : ∀ i : Fin n, ((σ ^ (s + L + 1)) fun _ => 0) i.castSucc = ((σ ^ (s + L)) fun _ => 0) i.succ := fun i => by
            rw [pow_succ', Perm.mul_apply, hsh]
          simp only [this]
          ring
        rw [h5]
        have e1 : (a = ((σ ^ (s + L)) fun _ => 0) 0 + 1) = (((σ ^ (s + L)) fun _ => 0) 0 = a - 1) := by
          generalize ((σ ^ (s + L)) fun _ => 0) 0 = z
          exact propext ((by decide : ∀ a z : Fin 3, a = z + 1 ↔ z = a - 1) a z)
        simp only [e1, eq_comm (a := a)]
        simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

        linarith
    obtain ⟨O, hO⟩ := hall ((σ ^ s) fun _ => 0)
    obtain ⟨O', hO', hd⟩ := hpath L O hO
    have key : ∀ a : Fin 3, (occ (fun i => (σ ^ i) (fun _ => 0) 0) a s L : ℤ) - occ (fun i => (σ ^ i) (fun _ => 0) 0) (a - 1) s L ≤ n + 1 ∧
        (occ (fun i => (σ ^ i) (fun _ => 0) 0) (a - 1) s L : ℤ) - occ (fun i => (σ ^ i) (fun _ => 0) 0) a s L ≤ n + 1 := by
      intro a
      have h1 := hd a
      have h2 := k3_bounds hn G0 hG0 G huniq hord hle _ O hO a
      have h3 := k3_bounds hn G0 hG0 G huniq hord hle _ O' hO' a
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    obtain rfl | rfl | rfl : b = a ∨ b = a - 1 ∨ a = b - 1 := by revert a b; decide
    · omega
    · have := (key a).1; omega
    · have := (key b).2; omega


/-- `n = 1`, every alphabet: `0, 1, …, k - 1` repeated. -/
theorem order_one (k : ℕ) (hk : 2 ≤ k) : ∃ w : ℕ → Fin k, IsDeBruijn 1 k w ∧
    ∀ s L (a b : Fin k), L ≤ k ^ 1 → occ w a s L ≤ occ w b s L + 1 := by
  have h0 : 0 < k := by omega
  refine ⟨fun i => ⟨i % k, Nat.mod_lt _ h0⟩, ⟨fun i => by simp, fun i j hi hj h => ?_⟩, ?_⟩
  · have := h 0 one_pos
    simp only [pow_one] at hi hj
    simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this
  · intro s L a b hL
    rw [pow_one] at hL
    have : occ (fun i => (⟨i % k, Nat.mod_lt _ h0⟩ : Fin k)) a s L ≤ 1 := by
      unfold occ
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), Finset.card_le_one]
      intro x hx y hy
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, Fin.ext_iff] at hx hy
      have hxy : x ≡ y [MOD k] := Nat.ModEq.add_left_cancel' s (hx.2.trans hy.2.symm)
      exact Nat.ModEq.eq_of_lt_of_lt hxy (by omega) (by omega)
    omega

theorem main : H1 → H2 → type_of% @OMA.S_de_bruijn_minimum_discrepancy.main := by
  intro h1 h2 n k hn hk e3 e4
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    exact order_one k hk
  rcases Nat.lt_or_ge k 3 with h' | h'
  · obtain rfl : k = 2 := by omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact binary m
  rcases Nat.lt_or_ge n 3 with h'' | h''
  · obtain rfl : n = 2 := by omega
    refine h1 k ?_
    by_contra hk5
    obtain rfl | rfl : k = 3 ∨ k = 4 := by omega
    · exact e3 rfl
    · exact e4 rfl
  · rcases Nat.lt_or_ge k 4 with h4 | h4
    · obtain rfl : k = 3 := by omega
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact ternary m (by omega)
    · exact h2 n k h'' h4

end OMA.R_de_bruijn_minimum_discrepancy_R2
