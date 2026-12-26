import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Natural-number table and word-power reduction for (2,3,7;10) witnesses.

Reduces `OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1.H3` to three modular statements:
- `H1`: Any `List Bool` word whose `m`-th iterate moves `x` and whose `(m * p)`-th iterate
  fixes `x` yields an explicit repeated word moving `x` with `p`-th iterate fixing `x`.
- `H2`: Any bounded `Nat -> Nat` functions `ta, tb, td, tpar` satisfying the `(2,3,7;10)`
  identities and BFS descent on `0 .. n - 1` lift to `Fin n -> Fin n` functions preserving
  evaluation values.
- `H3`: Existence of a `Nat`-indexed `(2,3,7;10)` witness `(n, p, m, ta, tb, td, tpar, word, x)`
  whose word has a cycle length dividing `m * p` and not dividing `m`.
-/

namespace OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (n p m : ℕ) (fa fb : Fin n → Fin n) (word : List Bool) (x : Fin n),
    (fun y => word.foldr (fun bit acc => if bit then fb acc else fa acc) y)^[m] x ≠ x →
    (fun y => word.foldr (fun bit acc => if bit then fb acc else fa acc) y)^[m * p] x = x →
    ∃ word' : List Bool,
      word'.foldr (fun bit acc => if bit then fb acc else fa acc) x ≠ x ∧
      (fun y => word'.foldr (fun bit acc => if bit then fb acc else fa acc) y)^[p] x = x

def H2 : Prop :=
  ∀ (n : ℕ) (hn : 5 ≤ n) (ta tb td tpar : ℕ → ℕ),
    (∀ i < n, ta i < n) →
    (∀ i < n, tb i < n) →
    (∀ i < n, tpar i < n) →
    (∀ i < n, ta (ta i) = i) →
    (∀ i < n, tb (tb (tb i)) = i) →
    (∀ i < n, (fun y => ta (tb y))^[7] i = i) →
    (∀ i < n, (fun y => ta (tb (tb (ta (tb y)))))^[10] i = i) →
    td 0 = 0 →
    (∀ i < n, i ≠ 0 → td (tpar i) < td i ∧ (ta (tpar i) = i ∨ tb (tpar i) = i)) →
    ∃ (fa fb : Fin n → Fin n),
      (∀ i : Fin n, (fa i).val = ta i.val) ∧
      (∀ i : Fin n, (fb i).val = tb i.val) ∧
      (∀ i : Fin n, fa (fa i) = i) ∧
      (∀ i : Fin n, fb (fb (fb i)) = i) ∧
      (∀ i : Fin n, (fun y => fa (fb y))^[7] i = i) ∧
      (∀ i : Fin n, (fun y => fa (fb (fb (fa (fb y)))))^[10] i = i) ∧
      ∃ (d : Fin n → ℕ) (par : Fin n → Fin n),
        d ⟨0, by omega⟩ = 0 ∧
        ∀ i : Fin n, i.val ≠ 0 →
          d (par i) < d i ∧ (fa (par i) = i ∨ fb (par i) = i)

def H3 : Prop :=
  ∃ (n p m : ℕ), 5 ≤ n ∧ Nat.Prime p ∧ n / 2 < p ∧ p + 3 ≤ n ∧
    ∃ (ta tb td tpar : ℕ → ℕ),
      (∀ i < n, ta i < n) ∧
      (∀ i < n, tb i < n) ∧
      (∀ i < n, tpar i < n) ∧
      (∀ i < n, ta (ta i) = i) ∧
      (∀ i < n, tb (tb (tb i)) = i) ∧
      (∀ i < n, (fun y => ta (tb y))^[7] i = i) ∧
      (∀ i < n, (fun y => ta (tb (tb (ta (tb y)))))^[10] i = i) ∧
      td 0 = 0 ∧
      (∀ i < n, i ≠ 0 → td (tpar i) < td i ∧ (ta (tpar i) = i ∨ tb (tpar i) = i)) ∧
      ∃ (word : List Bool) (x : ℕ), x < n ∧
        (fun y => word.foldr (fun bit acc => if bit then tb acc else ta acc) y)^[m] x ≠ x ∧
        (fun y => word.foldr (fun bit acc => if bit then tb acc else ta acc) y)^[m * p] x = x

private lemma foldr_val_eq {n : ℕ} {fa fb : Fin n → Fin n} {ta tb : ℕ → ℕ}
    (ha : ∀ i : Fin n, (fa i).val = ta i.val)
    (hb : ∀ i : Fin n, (fb i).val = tb i.val)
    (word : List Bool) :
    ∀ x : Fin n,
      (word.foldr (fun bit acc => if bit then fb acc else fa acc) x).val =
      word.foldr (fun bit acc => if bit then tb acc else ta acc) x.val := by
  induction word with
  | nil => intro x; rfl
  | cons hd tl ih =>
    intro x
    cases hd with
    | false =>
      simp only [List.foldr, Bool.false_eq_true, ↓reduceIte]
      rw [ha, ih x]
    | true =>
      simp only [List.foldr, ↓reduceIte]
      rw [hb, ih x]

private lemma iterate_val_eq {n : ℕ} (f : Fin n → Fin n) (g : ℕ → ℕ)
    (hfg : ∀ i : Fin n, (f i).val = g i.val) (k : ℕ) :
    ∀ x : Fin n, (f^[k] x).val = g^[k] x.val := by
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hfg, ih x]

theorem main : H1 → H2 → H3 → OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro hPow hLift hWit
  rcases hWit with
    ⟨n, p, m, hn, hp, hhalf, hpn, ta, tb, td, tpar, hta, htb, htpar, hta2, htb3, htab7, hcomm10,
      htd0, htpar_step, word, x, hx_lt, hwm_ne, hwmp_eq⟩
  obtain ⟨fa, fb, hfa_val, hfb_val, hfa2, hfb3, hfab7, hcomm10', d, par, hd0, hpar⟩ :=
    hLift n hn ta tb td tpar hta htb htpar hta2 htb3 htab7 hcomm10 htd0 htpar_step
  let xFin : Fin n := ⟨x, hx_lt⟩
  let fFin : Fin n → Fin n := fun y => word.foldr (fun bit acc => if bit then fb acc else fa acc) y
  let fNat : ℕ → ℕ := fun y => word.foldr (fun bit acc => if bit then tb acc else ta acc) y
  have hstep_val : ∀ i : Fin n, (fFin i).val = fNat i.val :=
    foldr_val_eq hfa_val hfb_val word
  have hwm_ne' : fFin^[m] xFin ≠ xFin := by
    intro heq
    have hval := congrArg Fin.val heq
    rw [iterate_val_eq fFin fNat hstep_val m xFin] at hval
    exact hwm_ne hval
  have hwmp_eq' : fFin^[m * p] xFin = xFin := by
    apply Fin.ext
    rw [iterate_val_eq fFin fNat hstep_val (m * p) xFin]
    exact hwmp_eq
  obtain ⟨word', hwx', hwp'⟩ := hPow n p m fa fb word xFin hwm_ne' hwmp_eq'
  exact ⟨n, p, hn, hp, hhalf, hpn, fa, fb, hfa2, hfb3, hfab7, hcomm10', ⟨d, par, hd0, hpar⟩,
    word', xFin, hwx', hwp'⟩

end OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1
