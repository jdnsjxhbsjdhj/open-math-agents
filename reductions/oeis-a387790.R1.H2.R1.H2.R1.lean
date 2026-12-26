import OMAReductions.R_oeis_a387790_R1_H2_R1
import Mathlib

/-!
# Averaging over moduli near twice the target
Credit: @Zihanbubu. Source: Zhi-Wei Sun, https://oeis.org/A387790.

Cut off each of the three contributions at n. For q between
2n - floor(n/16) and 2n, a nonexact congruence has to wrap just
once. Thus a false positive lies in a tiny corner of the box and
can be charged to only one modulus. In contrast, a genuine solution
contributes at every modulus. The numerical split leaves room for a
corner fraction of about (1/16)^3, with endpoint discretization.
H3 asks only for total mass, not for uniformity at individual moduli.
-/

namespace OMA.R_oeis_a387790_R1_H2_R1_H2_R1
open Filter Finset OMA.S_oeis_a387790
open scoped Topology

def H1 : Prop :=
  ∀ n t q : ℕ, 0 < n → t ≤ 3*n → t ≠ n → 2*n - n/16 ≤ q → q ≤ 2*n →
    t % q = n % q → t = n+q

def H2 : Prop :=
  ∀ n : ℕ, 8300 < n →
  let I := (Icc 1 n).filter (fun i => S i ≤ n)
  let K := (Icc 1 n).filter (fun k => 2 * S k ≤ n)
  let B := I ×ˢ (I ×ˢ K)
  let hot := fun x : ℕ × ℕ × ℕ =>
    n - n/16 ≤ S x.1 ∧ n - n/16 ≤ S x.2.1 ∧ n - n/16 ≤ 2 * S x.2.2
  1024 * (B.filter hot).card < B.card

def H3 : Prop :=
  ∀ n : ℕ, 8300 < n →
  let I := (Icc 1 n).filter (fun i => S i ≤ n)
  let K := (Icc 1 n).filter (fun k => 2 * S k ≤ n)
  let B := I ×ˢ (I ×ˢ K)
  let f := fun x : ℕ × ℕ × ℕ => S x.1 + S x.2.1 + 2 * S x.2.2
  let Q := Icc (2*n - n/16) (2*n)
  B.card ≤ 1024 * ∑ x ∈ B, (Q.filter (fun q => f x % q = n % q)).card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a387790_R1_H2_R1.H2 := by
  intro wrap sparse mass n hn
  let I := (Icc 1 n).filter (fun i => S i ≤ n)
  let K := (Icc 1 n).filter (fun k => 2 * S k ≤ n)
  let B := I ×ˢ (I ×ˢ K)
  let f := fun x : ℕ × ℕ × ℕ => S x.1 + S x.2.1 + 2 * S x.2.2
  let Q := Icc (2*n - n/16) (2*n)
  let hot := fun x : ℕ × ℕ × ℕ =>
    n - n/16 ≤ S x.1 ∧ n - n/16 ≤ S x.2.1 ∧ n - n/16 ≤ 2 * S x.2.2
  by_contra no
  have h : (∑ x ∈ B, (Q.filter (fun q => f x % q = n % q)).card) ≤
      (B.filter hot).card := by
    have one (x : ℕ × ℕ × ℕ) (hx : x ∈ B) :
        (Q.filter (fun q => f x % q = n % q)).card ≤ (if hot x then 1 else 0) := by
      rcases mem_product.mp hx with ⟨hi,hjk⟩
      rcases mem_product.mp hjk with ⟨hj,hk⟩
      obtain ⟨ai,bi⟩ := mem_filter.mp hi
      obtain ⟨aj,bj⟩ := mem_filter.mp hj
      obtain ⟨ak,bk⟩ := mem_filter.mp hk
      have ne : f x ≠ n := fun e => no ⟨x.1,x.2.1,x.2.2,(mem_Icc.mp ai).1,
        (mem_Icc.mp aj).1,(mem_Icc.mp ak).1,e⟩
      have le : f x ≤ 3*n := by unfold f; omega
      have key (q : ℕ) (h : q ∈ Q.filter (fun q => f x % q = n % q)) :
          f x = n+q ∧ hot x := by
        obtain ⟨hq,he⟩ := mem_filter.mp h
        obtain ⟨a,b⟩ := mem_Icc.mp hq
        have r := wrap n (f x) q (by omega) le ne a b he
        refine ⟨r,?_⟩
        unfold hot
        unfold f at r
        omega
      split
      · apply card_le_one.mpr
        intro a ha b hb
        exact Nat.add_left_cancel ((key a ha).1.symm.trans (key b hb).1)
      · rename_i bad
        exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
          (fun q hq => bad (key q hq).2)))
    simpa only [sum_boole, Nat.cast_id] using sum_le_sum one
  exact (sparse n hn).not_ge ((mass n hn).trans (Nat.mul_le_mul_left _ h))

end OMA.R_oeis_a387790_R1_H2_R1_H2_R1
