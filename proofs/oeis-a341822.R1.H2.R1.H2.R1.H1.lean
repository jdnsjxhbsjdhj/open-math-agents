import OMAReductions.R_oeis_a341822_R1_H2_R1_H2_R1

-- Step oeis-a341822.R1.H2.R1.H2.R1.H1
-- Credit: @qwe75983

/-!
For each vertex take the first impossible length of a walk starting there.
This is one more than the longest possible length. Prepending an edge shows
that these cutoffs strictly decrease along edges, so subtract them from n.
-/

theorem OMA.solution : OMA.R_oeis_a341822_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n m hn E h
  let walk (i : Fin m) (k : ℕ) : Prop :=
    ∃ f : ℕ → Fin m, f 0 = i ∧ ∀ j < k, E (f j) (f (j+1))
  have stop (i : Fin m) : ¬walk i n := by
    rintro ⟨f, _, hf⟩
    exact h ⟨f, hf⟩
  have bounded (i : Fin m) : ∃ k, ¬walk i k := ⟨n, stop i⟩
  let d (i : Fin m) := Nat.find (bounded i)
  have pos (i : Fin m) : 0 < d i := by
    apply Nat.pos_of_ne_zero
    intro hz
    have h0 : ¬walk i (d i) := Nat.find_spec (bounded i)
    rw [hz] at h0
    exact h0 ⟨fun _ => i, rfl, by simp⟩
  have le (i : Fin m) : d i ≤ n := Nat.find_min' (bounded i) (stop i)
  refine ⟨fun i => ⟨n - d i, by have := pos i; omega⟩, ?_⟩
  intro i j hij
  change n - d i < n - d j
  have lt : d j < d i := by
    by_contra! hle
    have hlt : d i - 1 < d j := by have := pos i; omega
    have hw : walk j (d i - 1) := not_not.mp (Nat.find_min (bounded j) hlt)
    obtain ⟨f, hf, hedges⟩ := hw
    let g : ℕ → Fin m
      | 0 => i
      | k+1 => f k
    have bad : ¬walk i (d i) := Nat.find_spec (bounded i)
    refine bad ⟨g, rfl, ?_⟩
    rintro (_ | k) hk
    · change E i (f 0)
      rwa [hf]
    · exact hedges k (by omega)
  have := le i
  omega
