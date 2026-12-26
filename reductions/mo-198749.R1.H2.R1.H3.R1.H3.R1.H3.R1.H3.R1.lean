import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Generator-change and reachability reduction for (2,3,7;10) witnesses.

Reduces `OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3` to three modular statements:
- `H1`: Algebraic `(ta, tc)` to `(ta, tb)` bridge on `Nat -> Nat` (converting `c^7 = 1`,
  `(a c)^3 = 1`, `(a c^3)^10 = 1` into `b^3 = 1`, `(a b)^7 = 1`, `(a b^2 a b)^10 = 1`
  together with exact `List Bool` word translation).
- `H2`: Reachability-to-descent bridge (deriving strict BFS descent tables `td, tpar` for
  `(ta, tb)` from finite `List Bool` reachability from `0` under `(ta, tc)`).
- `H3`: Existence of a purely `(ta, tc)` witness `(n, p, m, ta, tc, word, x)` satisfying the
  simpler `(2, 7, 3; 10)` identities, reachability from `0`, and a prime `p`-cycle word.
-/

namespace OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (n : ℕ) (ta tc : ℕ → ℕ),
    (∀ i < n, ta i < n) →
    (∀ i < n, tc i < n) →
    (∀ i < n, ta (ta i) = i) →
    (∀ i < n, tc^[7] i = i) →
    (∀ i < n, (fun y => ta (tc y))^[3] i = i) →
    (∀ i < n, (fun y => ta (tc (tc (tc y))))^[10] i = i) →
    let tb : ℕ → ℕ := fun y => ta (tc y)
    (∀ i < n, tb i < n) ∧
    (∀ i < n, tb (tb (tb i)) = i) ∧
    (∀ i < n, (fun y => ta (tb y))^[7] i = i) ∧
    (∀ i < n, (fun y => ta (tb (tb (ta (tb y)))))^[10] i = i) ∧
    (∀ (word : List Bool), ∃ word' : List Bool,
      ∀ i < n,
        word'.foldr (fun bit acc => if bit then tb acc else ta acc) i =
        word.foldr (fun bit acc => if bit then tc acc else ta acc) i)

def H2 : Prop :=
  ∀ (n : ℕ) (ta tc : ℕ → ℕ),
    0 < n →
    (∀ i < n, ta i < n) →
    (∀ i < n, tc i < n) →
    (∀ i < n, ta (ta i) = i) →
    (∀ i < n, ∃ w : List Bool,
      w.foldr (fun bit acc => if bit then tc acc else ta acc) 0 = i) →
    let tb : ℕ → ℕ := fun y => ta (tc y)
    ∃ (td tpar : ℕ → ℕ),
      (∀ i < n, tpar i < n) ∧
      td 0 = 0 ∧
      ∀ i < n, i ≠ 0 → td (tpar i) < td i ∧ (ta (tpar i) = i ∨ tb (tpar i) = i)

def H3 : Prop :=
  ∃ (n p m : ℕ), 5 ≤ n ∧ Nat.Prime p ∧ n / 2 < p ∧ p + 3 ≤ n ∧
    ∃ (ta tc : ℕ → ℕ),
      (∀ i < n, ta i < n) ∧
      (∀ i < n, tc i < n) ∧
      (∀ i < n, ta (ta i) = i) ∧
      (∀ i < n, tc^[7] i = i) ∧
      (∀ i < n, (fun y => ta (tc y))^[3] i = i) ∧
      (∀ i < n, (fun y => ta (tc (tc (tc y))))^[10] i = i) ∧
      (∀ i < n, ∃ w : List Bool,
        w.foldr (fun bit acc => if bit then tc acc else ta acc) 0 = i) ∧
      ∃ (word : List Bool) (x : ℕ), x < n ∧
        (fun y => word.foldr (fun bit acc => if bit then tc acc else ta acc) y)^[m] x ≠ x ∧
        (fun y => word.foldr (fun bit acc => if bit then tc acc else ta acc) y)^[m * p] x = x

private lemma foldr_lt {n : ℕ} {f0 f1 : ℕ → ℕ}
    (h0 : ∀ i < n, f0 i < n) (h1 : ∀ i < n, f1 i < n) (word : List Bool) :
    ∀ x < n, word.foldr (fun bit acc => if bit then f1 acc else f0 acc) x < n := by
  induction word with
  | nil => intro x hx; exact hx
  | cons hd tl ih =>
    intro x hx
    cases hd with
    | false =>
      simp only [List.foldr, Bool.false_eq_true, ↓reduceIte]
      exact h0 _ (ih x hx)
    | true =>
      simp only [List.foldr, ↓reduceIte]
      exact h1 _ (ih x hx)

private lemma iterate_congr_lt {n : ℕ} {f g : ℕ → ℕ}
    (hg_lt : ∀ i < n, g i < n) (hfg : ∀ i < n, f i = g i) (k : ℕ) :
    ∀ x < n, f^[k] x = g^[k] x ∧ g^[k] x < n := by
  induction k with
  | zero => intro x hx; exact ⟨rfl, hx⟩
  | succ k ih =>
    intro x hx
    obtain ⟨heq, hlt⟩ := ih x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq, hfg _ hlt]
    exact ⟨rfl, hg_lt _ hlt⟩

theorem main : H1 → H2 → H3 → OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro hAlg hReach hWit
  rcases hWit with
    ⟨n, p, m, hn, hp, hhalf, hpn, ta, tc, hta, htc, hta2, htc7, htac3, htac3_10, hconn,
      word, x, hx_lt, hwm_ne, hwmp_eq⟩
  obtain ⟨htb, htb3, htab7, hcomm10, hword_tr⟩ :=
    hAlg n ta tc hta htc hta2 htc7 htac3 htac3_10
  obtain ⟨td, tpar, htpar, htd0, htpar_step⟩ :=
    hReach n ta tc (by omega) hta htc hta2 hconn
  obtain ⟨word', hword_eq⟩ := hword_tr word
  let tb : ℕ → ℕ := fun y => ta (tc y)
  let f_ab : ℕ → ℕ := fun y => word'.foldr (fun bit acc => if bit then tb acc else ta acc) y
  let f_ac : ℕ → ℕ := fun y => word.foldr (fun bit acc => if bit then tc acc else ta acc) y
  have hf_ac_lt : ∀ i < n, f_ac i < n := foldr_lt hta htc word
  have hm_eq : f_ab^[m] x = f_ac^[m] x := (iterate_congr_lt hf_ac_lt hword_eq m x hx_lt).1
  have hmp_eq : f_ab^[m * p] x = f_ac^[m * p] x :=
    (iterate_congr_lt hf_ac_lt hword_eq (m * p) x hx_lt).1
  refine ⟨n, p, m, hn, hp, hhalf, hpn, ta, tb, td, tpar, hta, htb, htpar, hta2, htb3, htab7,
    hcomm10, htd0, htpar_step, word', x, hx_lt, ?_, ?_⟩
  · rw [hm_eq]; exact hwm_ne
  · rw [hmp_eq]; exact hwmp_eq

end OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
