import OMAReductions.R_Erdos342_erdos_342_parts_ii_R1

namespace OMA.R_Erdos342_erdos_342_parts_ii_R1_H2_R1

/-- One-sided Morse-Hedlund. If two representatives have the same
shortened word, discard one and induct. Otherwise the shortened word
determines the next symbol, so a collision propagates forever. -/
private theorem repeatWord (d : ℕ → ℕ) (n : ℕ) (s : Finset ℕ)
    (size : s.card ≤ n)
    (cover : ∀ i : ℕ, ∃ j ∈ s, ∀ k : ℕ, k < n → d (i+k) = d (j+k)) :
    ∃ x y : ℕ, x < y ∧ ∀ k : ℕ, d (x+k) = d (y+k) := by
  induction n generalizing s with
  | zero =>
    obtain ⟨j, hj, _⟩ := cover 0
    exact False.elim ((Nat.not_lt_of_ge size) (Finset.card_pos.mpr ⟨j, hj⟩))
  | succ n ih =>
    by_cases dup : ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧
        ∀ k : ℕ, k < n → d (u+k) = d (v+k)
    · obtain ⟨u, hu, v, hv, hne, he⟩ := dup
      apply ih (s.erase u)
      · rw [Finset.card_erase_of_mem hu]
        omega
      intro i
      obtain ⟨j, hj, h⟩ := cover i
      by_cases e : j = u
      · subst j
        exact ⟨v, Finset.mem_erase.mpr ⟨hne.symm, hv⟩,
          fun k hk => (h k (by omega)).trans (he k hk)⟩
      exact ⟨j, Finset.mem_erase.mpr ⟨e, hj⟩, fun k hk => h k (by omega)⟩
    choose f hf hw using cover
    obtain ⟨x, _, y, _, hne, hxy⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := Finset.range (n+2)) (t := s) (f := f)
        (by rw [Finset.card_range]; omega) (fun i _ => hf i)
    have allEq : ∀ k : ℕ, d (x+k) = d (y+k) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k prev =>
        by_cases small : k < n
        · rw [hw x k (by omega), hw y k (by omega), hxy]
        let t := k - n
        have same : f (x+t) = f (y+t) := by
          by_contra ne
          refine dup ⟨_, hf (x+t), _, hf (y+t), ne, ?_⟩
          intro r hr
          rw [← hw (x+t) r (by omega), ← hw (y+t) r (by omega),
            Nat.add_assoc, Nat.add_assoc]
          exact prev (t+r) (by unfold t; omega)
        have e : k = t+n := by unfold t; omega
        rw [e, ← Nat.add_assoc, ← Nat.add_assoc, hw (x+t) n (by omega),
          hw (y+t) n (by omega), same]
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x, y, h, allEq⟩
    exact ⟨y, x, h, fun k => (allEq k).symm⟩

/-- Existence alone, without any asymptotic requirement. The two largest
previous terms always give a uniquely represented candidate. -/
def H1 : Prop := ∃ a : ℕ → ℕ, Erdos342.IsUlamSequence a

/-- Some tail has at most n distinct length-n gap words. Each word is
specified by a representative starting offset in s. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Erdos342.IsUlamSequence a →
    ∃ M n : ℕ, ∃ s : Finset ℕ, s.card ≤ n ∧
      ∀ i : ℕ, ∃ j ∈ s, ∀ k : ℕ, k < n →
        a (M + (i + k) + 1) - a (M + (i + k)) =
        a (M + (j + k) + 1) - a (M + (j + k))

theorem main : H1 → H2 → OMA.R_Erdos342_erdos_342_parts_ii_R1.H2 := by
  rintro ⟨a, ha⟩ low
  obtain ⟨M, n, s, size, cover⟩ := low a ha
  obtain ⟨x, y, lt, eq⟩ := repeatWord
    (fun i => a (M+i+1) - a (M+i)) n s size cover
  have mono : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    intro i
    cases i with
    | zero => rw [ha.1, ha.2.1]; omega
    | succ i => exact (ha.2.2 (i+2) (by omega)).1
  let B := M+x
  let p := y-x
  let D := a (B+p) - a B
  have hp : 0 < p := by unfold p; omega
  have inc := mono (show B < B+p by omega)
  have step : ∀ r : ℕ, a (B+p+r) = a (B+r) + D := by
    intro r
    induction r with
    | zero => simp only [Nat.add_zero]; unfold D; omega
    | succ r ih =>
      have h : a (B+r+1) - a (B+r) = a (B+p+r+1) - a (B+p+r) := by
        rw [show B+r = M+(x+r) by unfold B; omega,
            show B+p+r = M+(y+r) by unfold B p; omega]
        exact eq r
      have h₁ := mono (Nat.lt_succ_self (B+r))
      have h₂ := mono (Nat.lt_succ_self (B+p+r))
      change a (B+p+r+1) = a (B+r+1) + D
      calc
        a (B+p+r+1) = (a (B+p+r+1) - a (B+p+r)) + a (B+p+r) :=
          (Nat.sub_add_cancel h₂.le).symm
        _ = a (B+r+1) + D := by
          rw [← h, ih, ← Nat.add_assoc, Nat.sub_add_cancel h₁.le]
  refine ⟨a, ha, p, B, D, hp, by unfold D; omega, ?_⟩
  intro q r
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul, show B+(q*p+p)+r = B+p+(q*p+r) by omega,
      step, ← Nat.add_assoc B (q*p) r, ih, Nat.add_assoc]

end OMA.R_Erdos342_erdos_342_parts_ii_R1_H2_R1
