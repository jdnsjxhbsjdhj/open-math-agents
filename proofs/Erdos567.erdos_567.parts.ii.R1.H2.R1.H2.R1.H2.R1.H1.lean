import OMAReductions.R_Erdos567_erdos_567_parts_ii_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos567.erdos_567.parts.ii.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos567.erdos_567.parts.ii.R1.H2.R1.H2.R1.H2.R1
-- Credit: @istamenkovic

open Finset
open scoped Classical

/- We use a degree cutoff just above N/(3d) and discard at most one
eighth of the whole host. This suffices even when S is prescribed. -/
namespace TripleHost

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d121cc435d00ac32ed9552bb42ab6a43039007c3/proofs/Erdos567.erdos_567.parts.ii.R1.H2.R1.H2.R1.H1.lean#L51-L87
-- Credit: @bennybuoy for the ordered-triple double count in PR #287157.
lemma bound {N : ℕ} (C : SimpleGraph (Fin N))
    (no : ¬ ∃ a b : Fin 3 → Fin N, Function.Injective a ∧ Function.Injective b ∧
      (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) (k : ℕ) :
    (univ.filter (fun x => k+1 < (univ.filter (C.Adj x)).card)).card * k^3 ≤ N^3 * 2 := by
  classical
  let U := fun x : Fin N => univ.filter (C.Adj x)
  let B := univ.filter (fun x => (k+1) < (U x).card)
  let T : Finset (Fin 3 ↪ Fin N) := univ
  let r := fun (x : Fin N) (a : Fin 3 ↪ Fin N) => ∀ i, C.Adj x (a i)
  have count : B.card * k^3 ≤ T.card * 2 := by
    apply card_mul_le_card_mul r
    · intro x hx
      have high : k+1 < (U x).card := (mem_filter.mp hx).2
      let f : (Fin 3 ↪ ↥(U x)) → (Fin 3 ↪ Fin N) :=
        fun a => a.trans (Function.Embedding.subtype _)
      calc
        _ ≤ ((U x).card + 1 - 3)^3 := Nat.pow_le_pow_left (by omega) _
        _ ≤ (U x).card.descFactorial 3 := Nat.pow_sub_le_descFactorial _ _
        _ = (univ : Finset (Fin 3 ↪ ↥(U x))).card := by simp
        _ ≤ _ := by
          apply card_le_card_of_injOn f
          · intro a _
            exact mem_filter.mpr ⟨mem_univ _, fun i => (mem_filter.mp (a i).property).2⟩
          · intro a _ b _ e
            exact Function.Embedding.ext fun i => Subtype.ext
              (congrArg (fun g : Fin 3 ↪ Fin N => g i) e)
    · intro a _
      by_contra! h
      let V := B.bipartiteBelow r a
      obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (Fin 3) ≤ Fintype.card ↥V by
          rw [Fintype.card_fin, Fintype.card_coe]; exact h)
      have adj (i j : Fin 3) : C.Adj (b i).val (a j) :=
        (mem_filter.mp (b i).property).2 j
      exact no ⟨fun i => (b i).val, a, fun _ _ e => b.injective (Subtype.ext e),
        a.injective, fun i j => (adj i j).ne, adj⟩
  have upper : T.card ≤ N^3 := by
    simp only [T, card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
    exact Nat.descFactorial_le_pow _ _
  exact count.trans (Nat.mul_le_mul_right _ upper)

lemma scale {N d : ℕ} (hd : 0 < d) (h : 8192*d ≤ N) :
    N ≤ 4*d*(N/(3*d)) ∧ 3*(d*(N/(3*d))) ≤ N := by
  let k := N/(3*d)
  have lo : 3*d*k ≤ N := Nat.mul_div_le _ _
  have hi : N < (k+1)*(3*d) :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3*d)).mp (Nat.lt_succ_self k)
  rw [show (k+1)*(3*d) = 3*(d*k)+3*d by ring] at hi
  rw [mul_assoc] at lo
  change N ≤ 4*d*k ∧ 3*(d*k) ≤ N
  rw [mul_assoc]
  omega

end TripleHost

theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_ii_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro N n m d hm hn hN hl hu hdm C no S hS
  have pos : 0 < N := by omega
  have hd : 0 < d := by
    by_contra! e
    simp [show d = 0 by omega] at hl
    omega
  let k := N/(3*d)
  let B := univ.filter (fun x => k+1 < (univ.filter (C.Adj x)).card)
  have count : B.card * k^3 ≤ N^3 * 2 := TripleHost.bound C no k
  obtain ⟨sc, room⟩ := TripleHost.scale (N := N) hd (by omega)
  have small : 8*B.card ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < N^3 by positivity)
    calc
      8*B.card*N^3 ≤ 8*B.card*(4*d*k)^3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sc _)
      _ = (B.card*k^3) * (512*d^3) := by ring
      _ ≤ (N^3*2) * (512*d^3) := Nat.mul_le_mul_right _ count
      _ = (1024*d^3) * N^3 := by ring
      _ ≤ N*N^3 := Nat.mul_le_mul_right _ (by omega)
  have rem : S.card - B.card ≤ (S \ B).card := le_card_sdiff B S
  have spare : 3*(d*(k+1)) ≤ N+3*d := by
    rw [Nat.mul_add, mul_one, Nat.mul_add]
    exact Nat.add_le_add_right room _
  refine ⟨k+1, S \ B, sdiff_subset, by omega, by omega, ?_⟩
  intro x hx
  exact le_of_not_gt fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
