import OMAReductions.R_Erdos20_erdos_20_R1

/-!
# Removing polynomial losses from constant-composition bounds

Concatenating k independently chosen words preserves sunflower freeness.
There are at most (kn+1)^m possible vectors of letter counts, so even a
polynomial loss of arbitrary alphabet-dependent degree on each type class
disappears upon taking exponential growth rates.
-/

namespace OMA.R_Erdos20_erdos_20_R1_H2_R3

/-- Exponential growth dominates a polynomial in the block length. -/
def H1 : Prop :=
  ∀ a b n d : ℕ, a < b → ∃ k : ℕ, (k * n + 1) ^ d * a ^ k < b ^ k

/-- Only families of a single composition at fixed alphabet size need be
controlled. The degree of the polynomial overhead can depend on r and m. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ D : ℕ, 1 ≤ D ∧ ∀ m : ℕ, ∃ t : ℕ,
    ∀ (n : ℕ) (W : Finset (Fin n → Fin m)),
      (∀ x ∈ W, ∀ y ∈ W, ∀ a : Fin m, (Finset.univ.filter fun j => x j = a).card =
        (Finset.univ.filter fun j => y j = a).card) →
      (∀ w : Fin r → Fin n → Fin m, (∀ i, w i ∈ W) →
    (∀ j : Fin n, (∀ a b, w a j = w b j) ∨ Function.Injective (fun i => w i j)) →
    ∀ a b, w a = w b) → W.card ≤ (n + 1) ^ t * D ^ n

lemma concatenate {n m r : ℕ} (W : Finset (Fin n → Fin m)) (hf : (∀ w : Fin r → Fin n → Fin m, (∀ i, w i ∈ W) →
    (∀ j : Fin n, (∀ a b, w a j = w b j) ∨ Function.Injective (fun i => w i j)) →
    ∀ a b, w a = w b)) (k : ℕ) :
    ∃ V : Finset (Fin (k * n) → Fin m), V.card = W.card ^ k ∧ (∀ w : Fin r → Fin (k * n) → Fin m, (∀ i, w i ∈ V) →
    (∀ j : Fin (k * n), (∀ a b, w a j = w b j) ∨ Function.Injective (fun i => w i j)) →
    ∀ a b, w a = w b) := by
  classical
  let pack (x : Fin k → W) (j : Fin (k * n)) : Fin m :=
    (x (finProdFinEquiv.symm j).1).val (finProdFinEquiv.symm j).2
  have block (x : Fin k → W) (i : Fin k) (j : Fin n) :
      pack x (finProdFinEquiv (i,j)) = (x i).val j := by
    unfold pack
    rw [Equiv.symm_apply_apply]
  have inj : Function.Injective pack := by
    intro x y h
    funext i
    apply Subtype.ext
    funext j
    rw [← block, ← block, h]
  refine ⟨Finset.univ.image pack, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj]
    simp [Fintype.card_fun]
  · intro w hw hc a b
    have ex : ∀ i, ∃ x, pack x = w i := fun i => by
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (hw i)
      exact ⟨x, hx⟩
    choose x hx using ex
    rw [← hx a, ← hx b]
    apply congrArg pack
    funext i
    apply Subtype.ext
    apply hf (fun l => (x l i).val) (fun l => (x l i).property) _ a b
    intro j
    simpa only [← hx, block] using hc (finProdFinEquiv (i,j))

theorem main : H1 → H2 → OMA.R_Erdos20_erdos_20_R1.H2 := by
  classical
  intro growth bound r hr
  obtain ⟨D, hD, h⟩ := bound r hr
  refine ⟨D, hD, ?_⟩
  intro n m W hf
  obtain ⟨t, ht⟩ := h m
  by_contra! big
  obtain ⟨k, hk⟩ := growth (D ^ n) W.card n (m + t) big
  obtain ⟨V, hv, free⟩ := concatenate W hf k
  let counts (x : Fin (k * n) → Fin m) (a : Fin m) : Fin (k * n + 1) :=
    ⟨(Finset.univ.filter fun j => x j = a).card, Nat.lt_succ_of_le (by
    simpa using (Finset.card_filter_le (s := Finset.univ) (fun j => x j = a)))⟩
  let T := (Finset.univ : Finset (Fin m → Fin (k * n + 1)))
  apply (not_le_of_gt hk)
  calc
    W.card ^ k = V.card := hv.symm
    _ = ∑ c ∈ T, (V.filter fun x => counts x = c).card :=
      Finset.card_eq_sum_card_fiberwise (f := counts) (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _c ∈ T, (k * n + 1) ^ t * D ^ (k * n) := by
      apply Finset.sum_le_sum
      intro c _
      apply ht
      · intro x hx y hy a
        exact congrArg (fun z => (z a).val) (show counts x = counts y from
          (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
      · intro w hw
        exact free w (fun i => (Finset.mem_filter.mp (hw i)).1)
    _ = (k * n + 1) ^ (m + t) * (D ^ n) ^ k := by
      simp [T, Fintype.card_fun, pow_add, ← pow_mul, Nat.mul_comm n k, mul_assoc]

end OMA.R_Erdos20_erdos_20_R1_H2_R3
