import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R2

-- Reduction CollatzConjecture.collatz_conjecture.R3.H1.R3.H2.R2.H2.R3 of step CollatzConjecture.collatz_conjecture.R3.H1.R3.H2.R2.H2
-- Credit: @openai1226

/-!
Let b mark the basin of one and write v(k) for b(2k+1). We need only
one direction of the comparison b(6k+3) versus b(6k+5). Dissecting
harmonic sums of v into three and four residue classes bounds the
signed difference uniformly by 29. This gives the other direction.

Six finite chains of affine identities then compare v(2k) and v(k).
They use only Collatz invariance and the comparison on the two odd
classes. Every mixed triple gives such a discrepancy. The argument
works before restricting the triples to the nine specified residues.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R2_H2_R3

open CollatzConjecture Classical Finset

/-- Even indices of the one-sided comparison between 6k+3 and 6k+5. -/
def H1 : Prop :=
  Summable (fun k : ℕ =>
    if (∃ t : ℕ, collatzStep^[t] (12*k+3) = 1) ∧
       ¬ (∃ t : ℕ, collatzStep^[t] (12*k+5) = 1)
    then 1 / (k + 1 : ℝ) else 0)

/-- Odd indices of the same comparison. -/
def H2 : Prop :=
  Summable (fun k : ℕ =>
    if (∃ t : ℕ, collatzStep^[t] (12*k+9) = 1) ∧
       ¬ (∃ t : ℕ, collatzStep^[t] (12*k+11) = 1)
    then 1 / (k + 1 : ℝ) else 0)

lemma harmonic_rules (M : (ℕ → Prop) → Prop)
    (hm : ∀ p, M p ↔ Summable (fun n : ℕ => if p n then 1 / (n + 1 : ℝ) else 0)) :
    (∀ p q : ℕ → Prop, (∀ n, p n → q n) → M q → M p) ∧
    (∀ p q : ℕ → Prop, M p → M q → M (fun n => p n ∨ q n)) ∧
    (∀ p : ℕ → Prop, M p → ∀ a b : ℕ, 0 < a → M (fun n => p (a*n+b))) ∧
    (∀ (m : ℕ) (p : ℕ → Prop), 0 < m → (∀ r < m, M (fun n => p (m*n+r))) → M p) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p q h hq
    apply (hm p).2
    apply ((hm q).1 hq).of_nonneg_of_le
    · intro n
      split <;> positivity
    · intro n
      by_cases hn : p n
      · simp only [if_pos hn, if_pos (h n hn), le_refl]
      · rw [if_neg hn]
        split <;> positivity
  · intro p q hp hq
    apply (hm _).2
    apply (((hm p).1 hp).add ((hm q).1 hq)).of_nonneg_of_le
    · intro n
      split <;> positivity
    · intro n
      by_cases h : p n
      · simp only [if_pos h, if_pos (Or.inl h : p n ∨ q n), le_add_iff_nonneg_right]
        split <;> positivity
      · simp [h]
  · intro p hp a b ha
    have hi : Function.Injective (fun k : ℕ => a*k+b) := by
      intro x y h
      exact Nat.mul_left_cancel ha (Nat.add_right_cancel h)
    have h := ((hm p).1 hp).comp_injective hi
    apply (hm _).2
    apply (h.mul_left ((a : ℝ)+b+1)).of_nonneg_of_le
    · intro n
      split <;> positivity
    · intro n
      simp only [Function.comp_apply]
      split
      · push_cast
        rw [← mul_div_assoc, mul_one]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (Nat.cast_nonneg (α := ℝ) n)]
      · simp
  · intro m p hpos pieces
    let f := fun n : ℕ => if p n then 1 / (n + 1 : ℝ) else 0
    let _ : NeZero m := ⟨hpos.ne'⟩
    have sub (r : ℕ) (hr : r < m) : Summable (fun n => f (m*n+r)) := by
      apply ((hm _).1 (pieces r hr)).of_nonneg_of_le
      · intro n
        unfold f
        split <;> positivity
      · intro n
        unfold f
        split
        · apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          exact add_le_add (by exact_mod_cast (Nat.le_mul_of_pos_left n hpos).trans (Nat.le_add_right (m*n) r)) le_rfl
        · exact le_rfl
    apply (hm p).2
    change Summable f
    rw [Finset.sum_indicator_mod m f]
    have parts (a : ZMod m) : Summable ({n : ℕ | (n : ZMod m) = a}.indicator f) := by
      simpa only [ZMod.natCast_zmod_val] using
        (summable_indicator_mod_iff_summable m a.val f).2 (sub a.val a.val_lt)
    have sumParts := summable_sum (s := Finset.univ) (fun a _ => parts a)
    apply sumParts.congr
    intro n
    simp only [Finset.sum_apply]

/- A uniform bound for the error in dissection of a harmonic sum.
   All errors here are independent of the set, and of the cutoff. -/
lemma harmonic_split (W : (ℕ → Prop) → ℕ → ℝ)
    (hw : ∀ p N, W p N = ∑ k ∈ range N, if p k then 1 / (k + 1 : ℝ) else 0)
    (p : ℕ → Prop) (m N : ℕ) (hm : 0 < m) :
    |(∑ r ∈ range m, W (fun k => p (m*k+r)) N) - (m : ℝ) * W p N| ≤ (m : ℝ)^2 := by
  have block (f : ℕ → ℝ) (K : ℕ) :
      (∑ i ∈ range (m*K), f i) = ∑ k ∈ range K, ∑ r ∈ range m, f (m*k+r) := by
    induction K with
    | zero => simp
    | succ K ih => rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]
  have nn : N ≤ m*N := Nat.le_mul_of_pos_left N hm
  have tails (q : ℕ → Prop) : W q N ≤ W q (m*N) ∧ W q (m*N) ≤ W q N + m := by
    let F := fun k : ℕ => if q k then 1 / (k + 1 : ℝ) else 0
    have aux : W q (m*N) = W q N + ∑ i ∈ range (m*N-N), F (N+i) := by
      rw [hw, hw, show m*N = N + (m*N-N) by omega, sum_range_add, Nat.add_sub_cancel_left]
    rw [aux]
    constructor
    · apply le_add_of_nonneg_right
      exact sum_nonneg fun i _ => by unfold F; split <;> positivity
    · apply add_le_add_right
      calc
        _ ≤ ∑ _i ∈ range (m*N-N), (1 : ℝ) / (N+1) := by
          apply sum_le_sum
          intro i _
          unfold F
          split
          · apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            push_cast
            linarith [Nat.cast_nonneg (α := ℝ) i]
          · positivity
        _ = (↑(m*N-N) : ℝ) / (N+1) := by simp [div_eq_mul_inv]
        _ ≤ m := by
          apply (div_le_iff₀ (by positivity)).2
          exact le_trans (show (↑(m*N-N) : ℝ) ≤ ↑m * ↑N by exact_mod_cast Nat.sub_le (m*N) N)
            (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  have upper (q : ℕ → Prop) :
      (∑ r ∈ range m, W (fun k => q (m*k+r)) N) ≤ (m : ℝ) * W q (m*N) := by
    simp only [hw]
    rw [block, sum_comm, mul_sum]
    apply sum_le_sum
    intro k _
    rw [mul_sum]
    apply sum_le_sum
    intro r hr
    split
    · rw [← mul_div_assoc, mul_one]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have hr' : (r : ℝ) + 1 ≤ m := by exact_mod_cast (mem_range.mp hr)
      push_cast
      linarith
    · simp
  have comp (q : ℕ → Prop) (K : ℕ) : W q K + W (fun i => ¬q i) K = W (fun _ => True) K := by
    rw [hw, hw, hw, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    by_cases h : q k <;> simp [h]
  have all : (∑ r ∈ range m, W (fun k => p (m*k+r)) N) +
      (∑ r ∈ range m, W (fun k => ¬p (m*k+r)) N) = (m : ℝ) * W (fun _ => True) N := by
    rw [← sum_add_distrib]
    simp only [comp, sum_const, card_range, nsmul_eq_mul]
  have estimate (q : ℕ → Prop) :
      (∑ r ∈ range m, W (fun k => q (m*k+r)) N) ≤ (m : ℝ) * (W q N + m) :=
    (upper q).trans (mul_le_mul_of_nonneg_left (tails q).2 (by positivity))
  rw [abs_le]
  constructor
  · have h := estimate (fun i => ¬p i)
    rw [← comp p N, mul_add] at all
    linarith only [h, all]
  · linarith only [estimate p]

/- The residue classes 1 and 2 modulo 3 among odd labels have bounded
   harmonic imbalance. This is stronger than equality of log densities. -/
lemma v_balance (W : (ℕ → Prop) → ℕ → ℝ)
    (hw : ∀ p N, W p N = ∑ k ∈ range N, if p k then 1 / (k + 1 : ℝ) else 0)
    (v : ℕ → Prop)
    (A : ∀ k, v (4*k+2) ↔ v k)
    (B : ∀ k, v (4*k) ↔ v (3*k))
    (C : ∀ k, v (2*k+1) ↔ v (3*k+2))
    (N : ℕ) :
    |W (fun k => v (3*k+1)) N - W (fun k => v (3*k+2)) N| ≤ 29 := by
  have G₃ := abs_le.mp (harmonic_split W hw v 3 N (by decide))
  have G₄ := abs_le.mp (harmonic_split W hw v 4 N (by decide))
  have G₂ := abs_le.mp (harmonic_split W hw (fun k => v (3*k+2)) 2 N (by decide))
  have e₀ : (fun k => v (4*k)) = (fun k => v (3*k)) := funext fun k => propext (B k)
  have e₁ : (fun k => v (4*k+1)) = (fun k => v (3*(2*k)+2)) := by
    funext k
    apply propext
    rw [show 4*k+1 = 2*(2*k)+1 by omega, C]
  have e₂ : (fun k => v (4*k+2)) = v := funext fun k => propext (A k)
  have e₃ : (fun k => v (4*k+3)) = (fun k => v (3*(2*k+1)+2)) := by
    funext k
    apply propext
    rw [show 4*k+3 = 2*(2*k+1)+1 by omega, C]
  norm_num [sum_range_succ] at G₂ G₃ G₄
  rw [e₀,e₁,e₂,e₃] at G₄
  apply abs_le.mpr
  constructor <;> linarith

lemma one_direction (u v : ℕ → Prop)
    (bound : ∀ N : ℕ,
      |(∑ k ∈ range N, if u k then 1 / (k + 1 : ℝ) else 0) -
       (∑ k ∈ range N, if v k then 1 / (k + 1 : ℝ) else 0)| ≤ 29)
    (h : Summable (fun k : ℕ => if u k ∧ ¬v k then 1 / (k + 1 : ℝ) else 0)) :
    Summable (fun k : ℕ => if ¬ (u k ↔ v k) then 1 / (k + 1 : ℝ) else 0) := by
  let F := fun k : ℕ => if u k ∧ ¬v k then 1 / (k + 1 : ℝ) else 0
  apply summable_of_sum_range_le (c := 2 * (∑' k, F k) + 29)
  · intro k
    split <;> positivity
  intro N
  have hle : ∑ k ∈ range N, F k ≤ ∑' k, F k :=
    h.sum_le_tsum _ (fun k _ => by unfold F; split <;> positivity)
  have eq :
      (∑ k ∈ range N, if ¬ (u k ↔ v k) then 1 / (k + 1 : ℝ) else 0) =
      2 * (∑ k ∈ range N, F k) -
      ((∑ k ∈ range N, if u k then 1 / (k + 1 : ℝ) else 0) -
       (∑ k ∈ range N, if v k then 1 / (k + 1 : ℝ) else 0)) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    by_cases a : u k <;> by_cases b : v k <;> simp [F, a, b]
    ring
  rw [eq]
  linarith [(abs_le.mp (bound N)).1]

/- Edges A, B, C are exact odd-label identities. Edge Q is the proposed
   comparison. Each case below is a path between two affine functions
   of the same free natural number. Both the intermediate coefficients
   and the direction of every edge are checked by the kernel. -/
set_option maxHeartbeats 1600000 in
lemma qpaths6 (R : ℕ → ℕ → ℕ → ℕ → Prop)
    (T : ∀ {a b c d e f}, R a b c d → R c d e f → R a b e f)
    (S : ∀ {a b c d}, R a b c d → R c d a b)
    (A : ∀ a b, 0 < a → R (4*a) (4*b+2) a b)
    (B : ∀ a b, 0 < a → R (4*a) (4*b) (3*a) (3*b))
    (C : ∀ a b, 0 < a → R (2*a) (2*b+1) (3*a) (3*b+2))
    (Q : ∀ a b, 0 < a → R (3*a) (3*b+1) (3*a) (3*b+2)) :
    ∀ i : ℕ, i < 6 → R 12 (2*i) 6 i := by
  intro i hi
  interval_cases i
  · exact (T (T (B 3 0 (by decide)) (S (A 9 0 (by decide))))
             (T (S (C 12 0 (by decide)))
                (T (Q 8 0 (by decide)) (A 6 0 (by decide)))))
  · exact (T (T (T (S (Q 4 0 (by decide))) (C 6 0 (by decide)))
                (T (S (A 18 2 (by decide)))
                   (T (Q 24 3 (by decide)) (S (C 24 3 (by decide))))))
             (T (T (Q 16 2 (by decide)) (B 12 2 (by decide)))
                (T (A 9 1 (by decide))
                   (T (Q 3 0 (by decide)) (S (C 3 0 (by decide)))))))
  · exact (T (T (T (T (B 3 1 (by decide)) (S (A 9 3 (by decide))))
                   (T (S (Q 12 4 (by decide)))
                      (T (C 18 6 (by decide)) (S (Q 18 6 (by decide))))))
                (T (T (C 27 9 (by decide)) (S (A 81 29 (by decide))))
                   (T (Q 108 39 (by decide))
                      (T (S (C 108 39 (by decide))) (Q 72 26 (by decide))))))
             (T (T (T (S (C 72 26 (by decide))) (S (C 48 17 (by decide))))
                   (T (S (Q 32 11 (by decide)))
                      (T (A 24 8 (by decide)) (S (Q 8 2 (by decide))))))
                (T (T (C 12 3 (by decide)) (S (Q 12 3 (by decide))))
                   (T (A 9 2 (by decide))
                      (T (S (C 3 0 (by decide))) (Q 2 0 (by decide)))))))
  · exact (T (T (T (S (A 12 6 (by decide)))
                   (T (S (Q 16 8 (by decide))) (C 24 12 (by decide))))
                (T (A 18 9 (by decide))
                   (T (S (B 6 3 (by decide))) (S (A 24 12 (by decide))))))
             (T (T (S (Q 32 16 (by decide)))
                   (T (C 48 24 (by decide)) (A 36 18 (by decide))))
                (T (A 9 4 (by decide))
                   (T (Q 3 1 (by decide)) (S (C 3 1 (by decide)))))))
  · exact (T (T (T (T (B 3 2 (by decide)) (S (A 9 6 (by decide))))
                   (T (S (Q 12 8 (by decide)))
                      (T (C 18 12 (by decide)) (S (A 54 38 (by decide))))))
                (T (T (Q 72 51 (by decide))
                      (T (S (C 72 51 (by decide))) (Q 48 34 (by decide))))
                   (T (B 36 26 (by decide))
                      (T (A 27 19 (by decide)) (Q 9 6 (by decide))))))
             (T (T (T (S (C 9 6 (by decide)))
                      (T (S (A 18 13 (by decide))) (S (A 72 54 (by decide)))))
                   (T (S (C 96 72 (by decide)))
                      (T (Q 64 48 (by decide)) (A 48 36 (by decide)))))
                (T (T (B 12 9 (by decide))
                      (T (S (A 36 27 (by decide))) (S (C 48 36 (by decide)))))
                   (T (Q 32 24 (by decide))
                      (T (A 24 18 (by decide)) (A 6 4 (by decide)))))))
  · exact (T (T (T (T (S (A 12 10 (by decide))) (S (A 48 42 (by decide))))
                   (T (S (Q 64 56 (by decide))) (C 96 84 (by decide))))
                (T (T (A 72 63 (by decide)) (C 36 31 (by decide)))
                   (T (S (Q 36 31 (by decide))) (A 27 23 (by decide)))))
             (T (T (T (S (C 9 7 (by decide))) (S (A 18 15 (by decide))))
                   (T (S (C 24 20 (by decide))) (S (Q 16 13 (by decide)))))
                (T (T (B 12 10 (by decide)) (A 9 7 (by decide)))
                   (T (Q 3 2 (by decide)) (S (C 3 2 (by decide)))))))

/- The only facts needed about the negligible sets are heredity, finite
   unions, pullback by affine maps and finite assembly by residue classes. -/
set_option maxHeartbeats 1800000 in
lemma qpass6 (M : (ℕ → Prop) → Prop)
    (weak : ∀ p q : ℕ → Prop, (∀ n, p n → q n) → M q → M p)
    (join : ∀ p q : ℕ → Prop, M p → M q → M (fun n => p n ∨ q n))
    (pull : ∀ p : ℕ → Prop, M p → ∀ a b : ℕ, 0 < a → M (fun n => p (a*n+b)))
    (assemble : ∀ (m : ℕ) (p : ℕ → Prop), 0 < m →
      (∀ r < m, M (fun n => p (m*n+r))) → M p)
    (v : ℕ → Prop)
    (a0 : ∀ k, v (4*k+2) ↔ v k)
    (b0 : ∀ k, v (4*k) ↔ v (3*k))
    (c0 : ∀ k, v (2*k+1) ↔ v (3*k+2))
    (q0 : M (fun k => ¬ (v (3*k+1) ↔ v (3*k+2)))) :
    M (fun k => ¬ (v (2*k) ↔ v k)) := by
  let R := fun a b c d : ℕ => M (fun k => ¬ (v (a*k+b) ↔ v (c*k+d)))
  have T : ∀ {a b c d e f}, R a b c d → R c d e f → R a b e f := by
    intro a b c d e f hab hcd
    refine weak _ _ ?_ (join _ _ hab hcd)
    intro n h
    tauto
  have S : ∀ {a b c d}, R a b c d → R c d a b := by
    intro a b c d h
    refine weak _ _ ?_ h
    intro n h' e
    exact h' (Iff.symm e)
  have always (a b c d) (e : ∀ k, v (a*k+b) ↔ v (c*k+d)) : R a b c d :=
    weak _ _ (fun n h => False.elim (h (e n))) q0
  have A (a b : ℕ) (_ : 0 < a) : R (4*a) (4*b+2) a b := by
    apply always
    intro k
    rw [show 4*a*k+(4*b+2) = 4*(a*k+b)+2 by ring]
    exact a0 _
  have B (a b : ℕ) (_ : 0 < a) : R (4*a) (4*b) (3*a) (3*b) := by
    apply always
    intro k
    rw [show 4*a*k+4*b = 4*(a*k+b) by ring, show 3*a*k+3*b = 3*(a*k+b) by ring]
    exact b0 _
  have C (a b : ℕ) (_ : 0 < a) : R (2*a) (2*b+1) (3*a) (3*b+2) := by
    apply always
    intro k
    rw [show 2*a*k+(2*b+1) = 2*(a*k+b)+1 by ring, show 3*a*k+(3*b+2) = 3*(a*k+b)+2 by ring]
    exact c0 _
  have Q (a b : ℕ) (ha : 0 < a) : R (3*a) (3*b+1) (3*a) (3*b+2) := by
    refine weak _ _ ?_ (pull _ q0 a b ha)
    intro k
    rw [show 3*a*k+(3*b+1) = 3*(a*k+b)+1 by ring, show 3*a*k+(3*b+2) = 3*(a*k+b)+2 by ring]
    exact id
  apply assemble 6 _ (by decide)
  intro i hi
  refine weak _ _ ?_ (qpaths6 R T S A B C Q i hi)
  intro k
  rw [show 2*(6*k+i) = 12*k+2*i by ring]
  exact id

/- For any label which is preserved by both Collatz branches, control
   of just one progression of odd pairs implies control of every
   mixed triple. No convergence of orbits is assumed. -/
lemma q_mixed_follows (M : (ℕ → Prop) → Prop)
    (weak : ∀ p q : ℕ → Prop, (∀ n, p n → q n) → M q → M p)
    (join : ∀ p q : ℕ → Prop, M p → M q → M (fun n => p n ∨ q n))
    (pull : ∀ p : ℕ → Prop, M p → ∀ a b : ℕ, 0 < a → M (fun n => p (a*n+b)))
    (assemble : ∀ (m : ℕ) (p : ℕ → Prop), 0 < m →
      (∀ r < m, M (fun n => p (m*n+r))) → M p)
    (b : ℕ → Prop)
    (e : ∀ n, b (2*n) ↔ b n)
    (o : ∀ n, b (2*n+1) ↔ b (3*n+2))
    (test : M (fun k => ¬ (b (6*k+3) ↔ b (6*k+5)))) :
    M (fun n => (b n ↔ b (n+1)) ∧ ¬ (b n ↔ b (3*n+2))) := by
  let v := fun n => b (2*n+1)
  have ve (n) : v n ↔ b (3*n+2) := o n
  have A (k) : v (4*k+2) ↔ v k := by
    rw [ve, ve k, show 3*(4*k+2)+2 = 2*(2*(3*k+2)) by omega, e, e]
  have B (k) : v (4*k) ↔ v (3*k) := by
    rw [ve, show 3*(4*k)+2 = 2*(2*(3*k)+1) by omega, e]
  have C (k) : v (2*k+1) ↔ v (3*k+2) := by
    rw [ve, show 3*(2*k+1)+2 = 2*(3*k+2)+1 by omega]
  have Q : M (fun k => ¬ (v (3*k+1) ↔ v (3*k+2))) := by
    refine weak _ _ ?_ test
    intro k h
    rw [show 6*k+3 = 2*(3*k+1)+1 by omega, show 6*k+5 = 2*(3*k+2)+1 by omega]
    exact h
  have D := qpass6 M weak join pull assemble v A B C Q
  apply assemble 2 _ (by decide)
  intro i hi
  interval_cases i
  · refine weak _ _ ?_ D
    intro k h heq
    exact h.2 ((h.1.trans heq.symm).trans (ve (2*k)))
  · refine weak _ _ ?_ (pull _ D 2 1 (by decide))
    intro k h heq
    have h2 : v (2*(2*k+1)) ↔ v k := by
      rw [show 2*(2*k+1) = 4*k+2 by omega]
      exact A k
    exact h.2 ((h2.symm.trans heq).trans (ve (2*k+1)))

lemma balance_on_odd (b : ℕ → Prop)
    (e : ∀ n, b (2*n) ↔ b n)
    (o : ∀ n, b (2*n+1) ↔ b (3*n+2))
    (N : ℕ) :
    |(∑ k ∈ range N, if b (6*k+3) then 1 / (k + 1 : ℝ) else 0) -
     (∑ k ∈ range N, if b (6*k+5) then 1 / (k + 1 : ℝ) else 0)| ≤ 29 := by
  let v := fun n => b (2*n+1)
  have ve (n) : v n ↔ b (3*n+2) := o n
  have A (k) : v (4*k+2) ↔ v k := by
    rw [ve, ve k, show 3*(4*k+2)+2 = 2*(2*(3*k+2)) by omega, e, e]
  have B (k) : v (4*k) ↔ v (3*k) := by
    rw [ve, show 3*(4*k)+2 = 2*(2*(3*k)+1) by omega, e]
  have C (k) : v (2*k+1) ↔ v (3*k+2) := by
    rw [ve, show 3*(2*k+1)+2 = 2*(3*k+2)+1 by omega]
  let W := fun (p : ℕ → Prop) (L : ℕ) => ∑ k ∈ range L, if p k then 1 / (k+1 : ℝ) else 0
  have l : (fun k => v (3*k+1)) = (fun k => b (6*k+3)) := by
    funext k
    rw [show 6*k+3 = 2*(3*k+1)+1 by omega]
  have r : (fun k => v (3*k+2)) = (fun k => b (6*k+5)) := by
    funext k
    rw [show 6*k+5 = 2*(3*k+2)+1 by omega]
  have H := v_balance W (fun _ _ => rfl) v A B C N
  rw [l,r] at H
  exact H

lemma same_term {p : Prop} {d e : Decidable p} {x y : ℝ} :
    @ite ℝ p d x y = @ite ℝ p e x y := by rw [Subsingleton.elim d e]

lemma q_full_mass (b : ℕ → Prop)
    (e : ∀ n, b (2*n) ↔ b n)
    (o : ∀ n, b (2*n+1) ↔ b (3*n+2))
    (h : Summable (fun k : ℕ =>
      if b (6*k+3) ∧ ¬b (6*k+5) then 1 / (k + 1 : ℝ) else 0)) :
    ∃ C : ℝ, ∀ N : ℕ,
      (∑ n ∈ range N, if (b n ↔ b (n+1)) ∧ ¬ (b n ↔ b (3*n+2))
       then 1 / (n+1 : ℝ) else 0) ≤ C := by
  let M := fun p : ℕ → Prop => Summable (fun n : ℕ => if p n then 1 / (n+1 : ℝ) else 0)
  obtain ⟨weak, join, pull, assemble⟩ := harmonic_rules M (fun _ => Iff.rfl)
  have both := one_direction (fun k => b (6*k+3)) (fun k => b (6*k+5))
    (balance_on_odd b e o) h
  have test : M (fun k => ¬ (b (6*k+3) ↔ b (6*k+5))) :=
    both.congr (fun _ => same_term)
  have all := q_mixed_follows M weak join pull assemble b e o test
  unfold M at all
  refine ⟨_, fun N => le_trans (le_of_eq ?_) (all.sum_le_tsum (range N) ?_)⟩
  · apply sum_congr rfl
    intro i _
    exact same_term
  · intro i _
    split <;> positivity

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R2.H2 := by
  intro h₁ h₂
  let b := fun n : ℕ => ∃ t : ℕ, collatzStep^[t] n = 1
  let M := fun p : ℕ → Prop => Summable (fun n : ℕ => if p n then 1 / (n+1 : ℝ) else 0)
  have assemble := (harmonic_rules M (fun _ => Iff.rfl)).2.2.2
  have hs : M (fun k => b (6*k+3) ∧ ¬b (6*k+5)) := by
    apply assemble 2 _ (by decide)
    intro i hi
    interval_cases i
    · unfold H1 at h₁
      have hg : (fun k => b (6*(2*k+0)+3) ∧ ¬b (6*(2*k+0)+5)) =
          (fun k => b (12*k+3) ∧ ¬b (12*k+5)) := by
        funext k
        rw [show 6*(2*k+0)+3 = 12*k+3 by omega, show 6*(2*k+0)+5 = 12*k+5 by omega]
      rw [hg]
      exact h₁.congr (fun _ => same_term)
    · unfold H2 at h₂
      have hg : (fun k => b (6*(2*k+1)+3) ∧ ¬b (6*(2*k+1)+5)) =
          (fun k => b (12*k+9) ∧ ¬b (12*k+11)) := by
        funext k
        rw [show 6*(2*k+1)+3 = 12*k+9 by omega, show 6*(2*k+1)+5 = 12*k+11 by omega]
      rw [hg]
      exact h₂.congr (fun _ => same_term)
  unfold M at hs
  have full : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.H2 :=
    q_full_mass b OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.basin_double_iff
      OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.basin_odd_iff (hs.congr (fun _ => same_term))
  obtain ⟨C, hC⟩ := full
  refine ⟨C, fun N => le_trans ?_ (hC N)⟩
  apply Finset.sum_le_sum
  intro n _
  split
  · next h => rw [if_pos h.2.2]
  · split <;> positivity

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R2_H2_R3
