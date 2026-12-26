import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Pure-function and list-word certificate reduction for (2,3,7;10) witnesses.

Reduces `OMA.R_mo_198749_R1_H2_R1_H3_R1.H3` to three modular statements:
- `H1`: Constructing `Equiv.Perm (Fin n)` generators satisfying the `(2,3,7;10)` relations from
  raw functions `fa fb : Fin n → Fin n` satisfying iterated-function identities.
- `H2`: Evaluating any `List Bool` word via `List.foldr` into an element of
  `Subgroup.closure {a, b}` whose iterated powers match `Function.iterate`.
- `H3`: Existence of a purely combinatorial `(2,3,7;10)` witness `(n, p, fa, fb, d, par, word, x)`
  using raw `Fin n → Fin n` functions, explicit BFS parent and distance maps, and a `List Bool`
  word exhibiting a prime `p`-cycle with `n / 2 < p` and `p + 3 ≤ n`.
-/

namespace OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (n : ℕ) (fa fb : Fin n → Fin n),
    (∀ i : Fin n, fa (fa i) = i) →
    (∀ i : Fin n, fb (fb (fb i)) = i) →
    (∀ i : Fin n, (fun y => fa (fb y))^[7] i = i) →
    (∀ i : Fin n, (fun y => fa (fb (fb (fa (fb y)))))^[10] i = i) →
    ∃ a b : Equiv.Perm (Fin n),
      (∀ i : Fin n, a i = fa i) ∧
      (∀ i : Fin n, b i = fb i) ∧
      a ^ 2 = 1 ∧ b ^ 3 = 1 ∧ (a * b) ^ 7 = 1 ∧ (a * b⁻¹ * a * b) ^ 10 = 1

def H2 : Prop :=
  ∀ (n : ℕ) (a b : Equiv.Perm (Fin n)) (word : List Bool),
    ∃ w ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin n))),
      ∀ (k : ℕ) (x : Fin n),
        (w ^ k) x = (fun y => word.foldr (fun bit acc => if bit then b acc else a acc) y)^[k] x

def H3 : Prop :=
  ∃ (n p : ℕ) (hn : 5 ≤ n), Nat.Prime p ∧ n / 2 < p ∧ p + 3 ≤ n ∧
    ∃ (fa fb : Fin n → Fin n),
      (∀ i : Fin n, fa (fa i) = i) ∧
      (∀ i : Fin n, fb (fb (fb i)) = i) ∧
      (∀ i : Fin n, (fun y => fa (fb y))^[7] i = i) ∧
      (∀ i : Fin n, (fun y => fa (fb (fb (fa (fb y)))))^[10] i = i) ∧
      (∃ (d : Fin n → ℕ) (par : Fin n → Fin n),
        d ⟨0, by omega⟩ = 0 ∧
        ∀ i : Fin n, i.val ≠ 0 →
          d (par i) < d i ∧ (fa (par i) = i ∨ fb (par i) = i)) ∧
      ∃ (word : List Bool) (x : Fin n),
        word.foldr (fun bit acc => if bit then fb acc else fa acc) x ≠ x ∧
        (fun y => word.foldr (fun bit acc => if bit then fb acc else fa acc) y)^[p] x = x

private lemma foldr_word_congr {n : ℕ} {fa fa' fb fb' : Fin n → Fin n}
    (ha : ∀ i, fa i = fa' i) (hb : ∀ i, fb i = fb' i) (word : List Bool) :
    ∀ x : Fin n,
      word.foldr (fun bit acc => if bit then fb acc else fa acc) x =
      word.foldr (fun bit acc => if bit then fb' acc else fa' acc) x := by
  induction word with
  | nil => intro x; rfl
  | cons hd tl ih =>
    intro x
    cases hd with
    | false =>
      simp only [List.foldr, Bool.false_eq_true, ↓reduceIte]
      rw [ih x, ha]
    | true =>
      simp only [List.foldr, ↓reduceIte]
      rw [ih x, hb]

theorem main : H1 → H2 → H3 → OMA.R_mo_198749_R1_H2_R1_H3_R1.H3 := by
  intro hPerm hWord hWit
  rcases hWit with
    ⟨n, p, hn, hp, hhalf, hpn, fa, fb, hfa2, hfb3, hfab7, hcomm10, ⟨d, par, hd0, hpar⟩, word, x, hwx, hwp⟩
  obtain ⟨a, b, ha_eq, hb_eq, ha2, hb3, hab7, hcomm⟩ :=
    hPerm n fa fb hfa2 hfb3 hfab7 hcomm10
  obtain ⟨w, hw, hw_pow⟩ := hWord n a b word
  have heval_eq :
      (fun y => word.foldr (fun bit acc => if bit then b acc else a acc) y) =
      (fun y => word.foldr (fun bit acc => if bit then fb acc else fa acc) y) := by
    funext y
    exact foldr_word_congr ha_eq hb_eq word y
  refine ⟨n, p, hn, hp, hhalf, hpn, a, b, ha2, hb3, hab7, hcomm, ?_, w, hw, x, ?_, ?_⟩
  · refine ⟨d, hd0, ?_⟩
    intro i hi
    obtain ⟨hlt, hstep⟩ := hpar i hi
    refine ⟨par i, hlt, ?_⟩
    rcases hstep with hstep_a | hstep_b
    · left; rw [ha_eq]; exact hstep_a
    · right; rw [hb_eq]; exact hstep_b
  · have h1 := hw_pow 1 x
    rw [pow_one, Function.iterate_one, foldr_word_congr ha_eq hb_eq word x] at h1
    rw [h1]
    exact hwx
  · have hp_eq := hw_pow p x
    rw [heval_eq] at hp_eq
    rw [hp_eq]
    exact hwp

end OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1
