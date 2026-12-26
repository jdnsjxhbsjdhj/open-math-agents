import OMAReductions.R_oeis_a010048_R2_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
OEIS https://oeis.org/A010048 (N. J. A. Sloane, conjecture by Ralf
Stephan). Statement by @sntntHb. The Dickson polynomial and the symmetry
lemma FibReciprocal.fibonomial_symm are from reduction R2.H3.R1 by
@follperson with OpenAI Codex, crediting @LK46DPA (#161963) and
@BulletproofXXII for the symmetry argument. This addresses the integral
evaluation problem in R2.H3.R1.H1.R1 with its subsequent split at 310.

For each m from 11 through 310 we certify that there is a modulus
among 3, 13, 17, 23, 37 and 53 for which every residue gives a nonzero
value. This also handles the powers of two excluded in the hypothesis.
The two-term evaluator is Clenshaw's recurrence in the Dickson basis,
applied in reverse order so the coefficients can be computed from
the smaller prefix products. All checks are performed in the kernel.
-/
namespace PositiveRows
private def pair : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | n+1 => let v := pair n; (v.2, v.1+v.2)
private def top (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => top n k * (pair (n-k)).1
private def bot : ℕ → ℕ
  | 0 => 1
  | k+1 => bot k * (pair k).2
private def piece (n k p : ℕ) := (top n k / bot k) % p
private def accum (n p a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | k+1 =>
    let t := accum n p a k
    ((t.1*a+piece n k p+p-t.2)%p,t.1)
private def nz (m p a : ℕ) : Bool :=
  let v := accum (2*m) p a m
  !(Nat.beq ((piece (2*m) m p+v.1*a+2*p-2*v.2)%p) 0)
private def test (m p : ℕ) : ℕ → Bool
  | 0 => true
  | a+1 => nz m p a && test m p a

open Finset Polynomial OMA.S_oeis_a010048

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem pair_eq (n : ℕ) : pair n = (Nat.fib n,Nat.fib (n+1)) := by
  induction n with
  | zero => simp [pair]
  | succ n ih => rw [pair,ih,Nat.fib_add_two]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem top_eq (n k : ℕ) : top n k = ∏ i ∈ range k, Nat.fib (n-i) := by
  induction k with
  | zero => simp [top]
  | succ k ih => rw [top,ih,pair_eq,prod_range_succ]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem bot_eq (k : ℕ) : bot k = ∏ i ∈ range k, Nat.fib (i+1) := by
  induction k with
  | zero => simp [bot]
  | succ k ih => rw [bot,ih,pair_eq,prod_range_succ]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem part (n k p : ℕ) :
    (piece n k p : ZMod p) = fibonomial n k := by
  rw [piece,top_eq,bot_eq,fibonomial,ZMod.natCast_mod]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem small {p : ℕ} (hp : 0 < p) (n a k : ℕ) :
    (accum n p a k).1 < p ∧ (accum n p a k).2 < p := by
  induction k with
  | zero => exact ⟨hp,hp⟩
  | succ k ih => rw [accum]; exact ⟨Nat.mod_lt _ hp,ih.1⟩

private noncomputable def D (p : ℕ) (a : ℤ) (i : ℕ) : ZMod p :=
  ((dickson 1 (1:ℤ) i).eval a : ℤ)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem nextD (p : ℕ) (a : ℤ) (i : ℕ) : D p a (i+2) = a * D p a (i+1) - D p a i := by
  simp [D]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem partial_eval {p : ℕ} (hp : 0 < p) (m b k : ℕ) (a : ℤ)
    (ha : (b:ZMod p) = a) (hk : k ≤ m) :
    ∑ i ∈ range k, (fibonomial (2*m) i : ZMod p) * D p a (m-i) =
      ((accum (2*m) p b k).1 : ZMod p) * D p a (m-k+1) -
        ((accum (2*m) p b k).2 : ZMod p) * D p a (m-k) := by
  induction k with
  | zero => simp [accum]
  | succ k ih =>
    let u := accum (2*m) p b k
    have le : u.2 ≤ u.1*b+piece (2*m) k p + p := by
      have hu : u.2 < p := (small hp _ _ _).2
      omega
    rw [sum_range_succ,ih (by omega),accum]
    dsimp only
    rw [ZMod.natCast_mod,Nat.cast_sub le,Nat.cast_add,Nat.cast_add,Nat.cast_mul,
      ha,ZMod.natCast_self,part,show m-k=m-(k+1)+1 by omega,nextD]
    ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem test_nz (m p b n : ℕ) (h : test m p n = true) (hb : b < n) :
    nz m p b = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [test,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl|e
    · exact h.1
    · exact ih h.2 e

private def passes (m : ℕ) : Prop := ∀ a : ℤ,
    (C (fibonomial (2 * m) m : ℤ) +
      ∑ i ∈ range m, C (fibonomial (2 * m) (m + i + 1) : ℤ) * dickson 1 (1 : ℤ) (i + 1)).eval a ≠ 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem sound (m p : ℕ) (hp : 0 < p) (h : test m p p = true) : passes m := by
  intro a he
  let _ : NeZero p := ⟨hp.ne'⟩
  let b := (a:ZMod p).val
  have hb : b < p := ZMod.val_lt _
  have ha : (b:ZMod p) = a := ZMod.natCast_zmod_val _
  let v := accum (2*m) p b m
  have hh : (fibonomial (2*m) m : ZMod p) +
      ∑ i ∈ range m, (fibonomial (2*m) i : ZMod p)*D p a (m-i) = 0 := by
    have hw := congrArg (fun z : ℤ => (z:ZMod p)) he
    rw [eval_add,eval_finsetSum] at hw
    simp only [eval_C,eval_mul,Int.cast_add,Int.cast_natCast,Int.cast_sum,Int.cast_mul,
      Int.cast_zero] at hw
    rw [←hw]
    congr 1
    rw [←Finset.sum_range_reflect (fun i => (fibonomial (2*m) i : ZMod p)*D p a (m-i)) m]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [FibReciprocal.fibonomial_symm _ _ (by omega : m-1-i ≤ 2*m),
      show 2*m-(m-1-i)=m+i+1 by omega,show m-(m-1-i)=i+1 by omega]
    rfl
  rw [partial_eval hp m b m a ha le_rfl,Nat.sub_self] at hh
  have d0 : D p a 0 = 2 := by norm_num [D]
  have d1 : D p a 1 = (a:ZMod p) := by simp [D]
  rw [d0,d1] at hh
  have heq : (piece (2*m) m p + v.1*b + 2*p - 2*v.2)%p = 0 := by
    have hv : v.2 < p := (small hp _ _ _).2
    rw [←Nat.dvd_iff_mod_eq_zero,←ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [ha,ZMod.natCast_self,part]
    change (fibonomial (2*m) m : ZMod p) + (v.1 * a - v.2*2) = 0 at hh
    linear_combination hh
  have no := test_nz m p b p h hb
  change (!Nat.beq ((piece (2*m) m p + v.1*b + 2*p - 2*v.2)%p) 0) = true at no
  rw [heq] at no
  contradiction

private def checkBlock (a : ℕ) : List ℕ → Bool
  | [] => true
  | p::l => decide (0 < p) && test a p p && checkBlock (a+1) l

private def verified (a b : ℕ) : Prop := ∀ m, a ≤ m → m < b → passes m

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem block (a b : ℕ) (l : List ℕ) (he : a+l.length = b)
    (h : checkBlock a l = true) : verified a b := by
  induction l generalizing a with
  | nil => intro m lo hi; simp at he;omega
  | cons p l ih =>
    rw [checkBlock,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.length_cons] at he
    intro m lo hi
    rcases eq_or_lt_of_le lo with rfl|e
    · exact sound _ _ h.1.1 h.1.2
    · exact ih (a+1) (by omega) h.2 m e hi

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem mergeBlocks {a b c : ℕ} (u : verified a b) (v : verified b c) : verified a c := by
  intro m lo hi
  rcases lt_or_ge m b with e|e
  · exact u m lo e
  · exact v m e hi

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert11 : verified 11 21 :=
  block 11 21 [13, 3, 13, 3, 13, 3, 13, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert21 : verified 21 31 :=
  block 21 31 [13, 3, 13, 3, 13, 3, 13, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert31 : verified 31 41 :=
  block 31 41 [13, 3, 17, 3, 13, 3, 17, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert41 : verified 41 51 :=
  block 41 51 [17, 3, 23, 3, 13, 3, 37, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert51 : verified 51 61 :=
  block 51 61 [17, 3, 13, 3, 13, 3, 13, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert61 : verified 61 71 :=
  block 61 71 [13, 3, 13, 3, 13, 3, 13, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert71 : verified 71 81 :=
  block 71 81 [13, 3, 13, 3, 17, 3, 13, 3, 23, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert81 : verified 81 91 :=
  block 81 91 [13, 3, 37, 3, 37, 3, 13, 3, 17, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert91 : verified 91 101 :=
  block 91 101 [13, 3, 17, 3, 13, 3, 13, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert101 : verified 101 111 :=
  block 101 111 [13, 3, 13, 3, 13, 3, 13, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert111 : verified 111 121 :=
  block 111 121 [13, 3, 13, 3, 13, 3, 23, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert121 : verified 121 131 :=
  block 121 131 [37, 3, 13, 3, 17, 3, 17, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert131 : verified 131 141 :=
  block 131 141 [37, 3, 13, 3, 23, 3, 13, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert141 : verified 141 151 :=
  block 141 151 [13, 3, 13, 3, 13, 3, 13, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert151 : verified 151 161 :=
  block 151 161 [13, 3, 13, 3, 13, 3, 13, 3, 17, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert161 : verified 161 171 :=
  block 161 171 [13, 3, 17, 3, 13, 3, 37, 3, 37, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert171 : verified 171 181 :=
  block 171 181 [13, 3, 23, 3, 13, 3, 17, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert181 : verified 181 191 :=
  block 181 191 [13, 3, 13, 3, 13, 3, 13, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert191 : verified 191 201 :=
  block 191 201 [13, 3, 13, 3, 13, 3, 13, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert201 : verified 201 211 :=
  block 201 211 [17, 3, 13, 3, 53, 3, 13, 3, 23, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert211 : verified 211 221 :=
  block 211 221 [17, 3, 13, 3, 17, 3, 13, 3, 17, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert221 : verified 221 231 :=
  block 221 231 [13, 3, 13, 3, 13, 3, 13, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert231 : verified 231 241 :=
  block 231 241 [13, 3, 13, 3, 13, 3, 13, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert241 : verified 241 251 :=
  block 241 251 [13, 3, 23, 3, 13, 3, 17, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert251 : verified 251 261 :=
  block 251 261 [17, 3, 17, 3, 13, 3, 17, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert261 : verified 261 271 :=
  block 261 271 [23, 3, 13, 3, 13, 3, 13, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert271 : verified 271 281 :=
  block 271 281 [13, 3, 13, 3, 13, 3, 13, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert281 : verified 281 291 :=
  block 281 291 [13, 3, 13, 3, 17, 3, 13, 3, 17, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert291 : verified 291 301 :=
  block 291 301 [13, 3, 17, 3, 23, 3, 13, 3, 37, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem cert301 : verified 301 311 :=
  block 301 311 [13, 3, 17, 3, 13, 3, 13, 3, 13, 3] (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem allRows : verified 11 311 :=
  (mergeBlocks (mergeBlocks (mergeBlocks (mergeBlocks cert11 (mergeBlocks cert21 cert31)) (mergeBlocks (mergeBlocks cert41 cert51) (mergeBlocks cert61 cert71))) (mergeBlocks (mergeBlocks (mergeBlocks cert81 cert91) (mergeBlocks cert101 cert111)) (mergeBlocks (mergeBlocks cert121 cert131) (mergeBlocks cert141 cert151)))) (mergeBlocks (mergeBlocks (mergeBlocks cert161 (mergeBlocks cert171 cert181)) (mergeBlocks (mergeBlocks cert191 cert201) (mergeBlocks cert211 cert221))) (mergeBlocks (mergeBlocks (mergeBlocks cert231 cert241) (mergeBlocks cert251 cert261)) (mergeBlocks (mergeBlocks cert271 cert281) (mergeBlocks cert291 cert301)))))

end PositiveRows

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a010048_R2_H3_R1_H1_R1_H1_R1.H1 := by
  intro m lo hi _
  exact PositiveRows.allRows m lo (by omega)
