import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1

/-!
# Sparse covers of difference collisions

At each finite horizon we may mark pairs in each block. Every collision
must involve a marked pair, but one mark can cover many collisions.
A polynomial bound on average degree suffices. Thin each block separately
by the independent set bound, then take an ultrafilter limit of the rows.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1_H1_R1

open Filter Finset

/-- Finite arrays with a sparse cover of the difference collisions.
The arrays at different horizons need not agree. -/
def H1 : Prop :=
  ∃ r s J : ℕ, ∀ n : ℕ, ∃ A : ℕ → Finset ℕ, ∃ E : ℕ → Finset (ℕ × ℕ),
    (∀ j ≤ n, A j ⊆ Ico (2^j) (2^(j+1))) ∧
    (∀ j ≤ n, J ≤ j → 2^j ≤ (A j).card^2 * (j+1)^(2*r)) ∧
    (∀ j ≤ n, (E j).card ≤ (A j).card * (j+1)^s) ∧
    ∀ i j, i ≤ j → j ≤ n →
      ∀ a ∈ A i, ∀ b ∈ A i, ∀ u ∈ A j, ∀ v ∈ A j,
      b < a → v < u → a - b = u - v →
      (i = j ∧ a = u ∧ b = v) ∨ (a,b) ∈ E i ∨ (u,v) ∈ E j

/-- A weak Turán bound for a list of forbidden ordered pairs.
Loops and pairs outside the vertex set can be ignored. -/
def H2 : Prop :=
  ∀ (V : Finset ℕ) (E : Finset (ℕ × ℕ)) (K : ℕ), 1 ≤ K →
    E.card ≤ V.card * K →
    ∃ W ⊆ V, V.card ≤ W.card * (4*K) ∧
      ∀ a ∈ W, ∀ b ∈ W, b < a → (a,b) ∉ E

lemma size_bound (r s j x y : ℕ) (hj : 1 ≤ j)
    (hx : 2^j ≤ x^2 * (j+1)^(2*r)) (hy : x ≤ y * (4*(j+1)^s)) :
    2^j ≤ y^2 * (j+1)^(2*(r+s+1+1)) := by
  have hc : 4 ≤ (j+1)^2 := by nlinarith
  calc
    _ ≤ _ := hx
    _ ≤ (y * ((j+1)^2 * (j+1)^s))^2 * (j+1)^(2*r) := by
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (hy.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc))) _)
    _ = _ := by ring

/-- A sequence eventually confined to a finite set has a constant value
on a large set of indices for the fixed hyperfilter. -/
lemma stabilize (f : ℕ → Finset ℕ) (V : Finset ℕ) (j : ℕ)
    (h : ∀ n, j ≤ n → f n ⊆ V) :
    ∃ W ⊆ V, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n = W := by
  have he : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ∃ W ∈ (V.powerset : Set (Finset ℕ)), f n = W := by
    have hl : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), j ≤ n :=
      Nat.hyperfilter_le_atTop (eventually_ge_atTop j)
    exact hl.mono fun n hn => ⟨f n, mem_powerset.mpr (h n hn), rfl⟩
  obtain ⟨W, hw, heq⟩ := (Ultrafilter.eventually_exists_mem_iff
    (f := hyperfilter ℕ) (P := fun W n => f n = W) V.powerset.finite_toSet).mp he
  exact ⟨W, mem_powerset.mp hw, heq⟩

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1.H1 := by
  intro hpack ht
  obtain ⟨r,s,J,h⟩ := hpack
  choose A E loc dens sparse cover using h
  have thin (n j : ℕ) : ∃ W ⊆ A n j, j ≤ n →
      (A n j).card ≤ W.card * (4*(j+1)^s) ∧
      ∀ a ∈ W, ∀ b ∈ W, b < a → (a,b) ∉ E n j := by
    by_cases hj : j ≤ n
    · obtain ⟨W, hw, hp⟩ := ht _ _ ((j+1)^s) (Nat.succ_le_of_lt (by positivity)) (sparse n j hj)
      exact ⟨W, hw, fun _ => hp⟩
    · exact ⟨A n j, Subset.rfl, fun hn => (hj hn).elim⟩
  choose W sub good using thin
  choose B inside stable using fun j => stabilize (fun n => W n j)
    (Ico (2^j) (2^(j+1))) j (fun n hn => (sub n j).trans (loc n j hn))
  have large (j : ℕ) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), j ≤ n :=
    Nat.hyperfilter_le_atTop (eventually_ge_atTop j)
  have unique (i j : ℕ) (hij : i ≤ j) :
      ∀ a ∈ B i, ∀ b ∈ B i, ∀ u ∈ B j, ∀ v ∈ B j,
      b < a → v < u → a - b = u - v → i = j ∧ a = u ∧ b = v := by
    obtain ⟨n, hn, hi, hj⟩ := ((large j).and ((stable i).and (stable j))).exists
    rw [← hi, ← hj]
    intro a ha b hb u hu v hv hab huv he
    exact (cover n i j hij hn a (sub n i ha) b (sub n i hb)
      u (sub n j hu) v (sub n j hv) hab huv he).resolve_right
        (not_or.mpr ⟨(good n i (hij.trans hn)).2 a ha b hb hab,
          (good n j hn).2 u hu v hv huv⟩)
  refine ⟨r+s+1, max J 1, B, inside, ?_, ?_, ?_⟩
  · intro j a ha b hb u hu v hv hab huv he
    exact (unique j j le_rfl a ha b hb u hu v hv hab huv he).2
  · intro i j hij a ha b hb u hu v hv hab huv he
    exact hij.ne (unique i j hij.le a ha b hb u hu v hv hab huv he).1
  · intro j hj
    obtain ⟨n, hn, he⟩ := ((large j).and (stable j)).exists
    rw [← he]
    exact size_bound r s j _ _ (le_of_max_le_right hj)
      (dens n j hn (le_of_max_le_left hj)) (good n j hn).1

end OMA.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1_H1_R1
