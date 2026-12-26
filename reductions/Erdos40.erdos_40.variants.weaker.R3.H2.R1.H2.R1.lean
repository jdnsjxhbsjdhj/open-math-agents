import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R3_H2_R1

/-!
# Sparse random completion on finite intervals

Independently sample i with probability comparable to (i+1)^(-5/8).
At scale N there are order N² balanced triples for a fixed sum, giving
expected count of order N^(1/8). For distinct unordered pairs the events
at a fixed sum are independent and the expected count is of order N^(-1/4).
These suggest a lower tail estimate for triples and a factorial moment
bound for pairs. The third question allows discarding part of the dense
set to control mixed representations, retaining half of each prefix.

The three exceptional families need no mutual independence. We combine
their cardinal bounds and compactify only the resulting unions.
-/

open AdditiveCombinatorics Filter Real Set
open scoped Pointwise

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R3_H2_R1_H2_R1

open scoped Classical

/-- Simultaneous coverage beyond a fixed initial interval. -/
def H1 : Prop :=
  let Trials (N : ℕ) := (i : Fin (N+1)) → Fin (Nat.sqrt (Nat.sqrt (Nat.sqrt ((i.val+1)^5))) + 1)
  let sample (N : ℕ) (w : Trials N) : Set ℕ := {i | ∃ h : i < N+1, w ⟨i,h⟩ = 0}
  let fails (N : ℕ) (P : Set ℕ → Prop) :=
    (Finset.univ.filter (fun w : Trials N ↦ ¬ P (sample N w))).card
  ∃ d : ℕ, ∀ N : ℕ, 3 * fails N (fun C ↦ ∀ n ≤ N, d ≤ n → (∃ x ∈ C, ∃ y ∈ C, ∃ z ∈ C, x+y+z=n)) <
    Fintype.card (Trials N)

/-- Uniform pair bound for the sparse sample alone. -/
def H2 : Prop :=
  let Trials (N : ℕ) := (i : Fin (N+1)) → Fin (Nat.sqrt (Nat.sqrt (Nat.sqrt ((i.val+1)^5))) + 1)
  let sample (N : ℕ) (w : Trials N) : Set ℕ := {i | ∃ h : i < N+1, w ⟨i,h⟩ = 0}
  let fails (N : ℕ) (P : Set ℕ → Prop) :=
    (Finset.univ.filter (fun w : Trials N ↦ ¬ P (sample N w))).card
  ∃ L : ℕ, ∀ N : ℕ, 3 * fails N (fun C ↦ ∀ n ≤ N, sumRep C n ≤ L) <
    Fintype.card (Trials N)

/-- Bound the additional pairs contributed by a thinning of A. -/
def H3 : Prop :=
  let Trials (N : ℕ) := (i : Fin (N+1)) → Fin (Nat.sqrt (Nat.sqrt (Nat.sqrt ((i.val+1)^5))) + 1)
  let sample (N : ℕ) (w : Trials N) : Set ℕ := {i | ∃ h : i < N+1, w ⟨i,h⟩ = 0}
  let fails (N : ℕ) (P : Set ℕ → Prop) :=
    (Finset.univ.filter (fun w : Trials N ↦ ¬ P (sample N w))).card
  ∀ (A : Set ℕ) (K : ℕ), 0 ∈ A → (∀ n, sumRep A n ≤ K) →
    ((fun n : ℕ ↦ Real.sqrt (n:ℝ)) =O[atTop] (fun n ↦ ((A ∩ Icc 1 n).ncard : ℝ))) →
    ∃ M : ℕ, ∀ N : ℕ, 3 * fails N (fun C ↦ ∃ D ⊆ A, 0 ∈ D ∧
      ∀ n ≤ N, (A ∩ Icc 1 n).ncard ≤ 2 * (D ∩ Icc 1 n).ncard ∧
        sumRep (D ∪ C) n ≤ sumRep C n + M) < Fintype.card (Trials N)

theorem combine :
  let Trials (N : ℕ) := (i : Fin (N+1)) → Fin (Nat.sqrt (Nat.sqrt (Nat.sqrt ((i.val+1)^5))) + 1)
  let sample (N : ℕ) (w : Trials N) : Set ℕ := {i | ∃ h : i < N+1, w ⟨i,h⟩ = 0}
  let fails (N : ℕ) (P : Set ℕ → Prop) :=
    (Finset.univ.filter (fun w : Trials N ↦ ¬ P (sample N w))).card
  ∀ (N : ℕ) (P Q R : Set ℕ → Prop),
    3 * fails N P < Fintype.card (Trials N) →
    3 * fails N Q < Fintype.card (Trials N) →
    3 * fails N R < Fintype.card (Trials N) →
    ∃ C : Set ℕ, P C ∧ Q C ∧ R C := by
  intro Trials sample fails N P Q R p q r
  classical
  let bad (T : Set ℕ → Prop) := Finset.univ.filter (fun w : Trials N ↦ ¬ T (sample N w))
  by_contra h
  have sub : (Finset.univ : Finset (Trials N)) ⊆ bad P ∪ bad Q ∪ bad R := by
    intro w _
    simp only [bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra! hw
    exact h ⟨sample N w, hw.1.1, hw.1.2, hw.2⟩
  have hh := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ] at hh
  have ht := Finset.card_union_le (bad P) (bad Q)
  change 3 * (bad P).card < _ at p
  change 3 * (bad Q).card < _ at q
  change 3 * (bad R).card < _ at r
  omega

open OMA.R_Erdos40_erdos_40_variants_weaker_R3 in
theorem compact (P : Set ℕ → ℕ → Prop)
    (locality : ∀ (n : ℕ) (B C : Set ℕ), (∀ i ≤ n, i ∈ B ↔ i ∈ C) → P B n → P C n)
    (finite : ∀ N : ℕ, ∃ B : Set ℕ, ∀ n ≤ N, P B n) :
    ∃ B : Set ℕ, ∀ n, P B n := by
  classical
  let S (f : ℕ → Bool) := {i | f i = true}
  let V (n : ℕ) : Set (ℕ → Bool) := {f | ¬ P (S f) n}
  have op (n : ℕ) : IsOpen (V n) := by
    apply isOpen_prefix n
    intro f g h
    have he (i : ℕ) (hi : i ≤ n) : i ∈ S f ↔ i ∈ S g := by simp [S, h i hi]
    exact not_congr ⟨locality n _ _ he, locality n _ _ (fun i hi ↦ (he i hi).symm)⟩
  by_contra! h
  have cov : Set.univ ⊆ ⋃ n, V n := by
    intro f _
    obtain ⟨n, hn⟩ := h (S f)
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V op cov
  obtain ⟨B,hB⟩ := finite (s.sup id)
  let f : ℕ → Bool := fun i ↦ decide (i ∈ B)
  have eq : S f = B := by ext i; simp [S,f]
  obtain ⟨n,hn,hf⟩ := mem_iUnion₂.mp (hs (mem_univ f))
  change ¬ P (S f) n at hf
  rw [eq] at hf
  exact hf (hB n (Finset.le_sup (f := id) hn))

theorem main : H1 → H2 → H3 → OMA.R_Erdos40_erdos_40_variants_weaker_R3_H2_R1.H2 := by
  classical
  rintro ⟨d,hd⟩ ⟨L,hL⟩ thin j A h0 dense ⟨K,cap⟩ _
  obtain ⟨M,hM⟩ := thin A K h0 cap dense
  let P (B : Set ℕ) (n : ℕ) := 0 ∈ B ∧ sumRep B n ≤ L+M ∧
    (A ∩ Icc 1 n).ncard ≤ 2 * (B ∩ Icc 1 n).ncard ∧ (d ≤ n → (∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, x+y+z=n))
  have loc (n : ℕ) (B C : Set ℕ) (e : ∀ i ≤ n, i ∈ B ↔ i ∈ C) (hb : P B n) :
      P C n := by
    have eq : B ∩ Icc 1 n = C ∩ Icc 1 n := by
      ext i
      by_cases hi : i ≤ n
      · simp [e i hi]
      · simp [hi]
    have rep : sumRep B n = sumRep C n := by
      simp only [sumRep_def]
      congr 1
      ext p
      simp only [Finset.mem_filter]
      by_cases hp : p ∈ Finset.HasAntidiagonal.antidiagonal n
      · have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [e p.1 (by omega), e p.2 (by omega)]
      · simp [hp]
    refine ⟨(e 0 (Nat.zero_le _)).mp hb.1, rep ▸ hb.2.1, ?_, ?_⟩
    · rw [← eq]
      exact hb.2.2.1
    · intro hn
      obtain ⟨x,hx,y,hy,z,hz,hs⟩ := hb.2.2.2 hn
      exact ⟨x,(e x (by omega)).mp hx,y,(e y (by omega)).mp hy,z,(e z (by omega)).mp hz,hs⟩
  have fin (N : ℕ) : ∃ B : Set ℕ, ∀ n ≤ N, P B n := by
    obtain ⟨C,hc,hl,D,_,hz,hm⟩ := combine N
      (fun C ↦ ∀ n ≤ N, d ≤ n → (∃ x ∈ C, ∃ y ∈ C, ∃ z ∈ C, x+y+z=n))
      (fun C ↦ ∀ n ≤ N, sumRep C n ≤ L)
      (fun C ↦ ∃ D ⊆ A, 0 ∈ D ∧
      ∀ n ≤ N, (A ∩ Icc 1 n).ncard ≤ 2 * (D ∩ Icc 1 n).ncard ∧
        sumRep (D ∪ C) n ≤ sumRep C n + M)
      (hd N) (hL N) (hM N)
    refine ⟨D ∪ C, fun n hn ↦ ⟨Or.inl hz, (hm n hn).2.trans (Nat.add_le_add (hl n hn) (le_refl M)), ?_, ?_⟩⟩
    · apply (hm n hn).1.trans
      apply Nat.mul_le_mul_left
      exact Set.ncard_le_ncard (fun _ h ↦ ⟨Or.inl h.1,h.2⟩)
        ((Set.finite_Icc 1 n).subset Set.inter_subset_right)
    · intro h
      obtain ⟨x,hx,y,hy,z,hz',hs⟩ := hc n hn h
      exact ⟨x,Or.inr hx,y,Or.inr hy,z,Or.inr hz',hs⟩
  obtain ⟨B,hB⟩ := compact P loc fin
  have bz := (hB 0).1
  refine ⟨B,L+M,d,bz,fun n ↦ (hB n).2.1,dense.trans ?_,?_⟩
  · apply Asymptotics.IsBigO.of_bound 2
    filter_upwards with n
    simp only [Real.norm_natCast]
    exact_mod_cast (hB n).2.2.1
  · intro n
    have triple (x y z : ℕ) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) :
        x+y+z ∈ 3 • B := by
      rw [show (3 : ℕ) = 2+1 by rfl, succ_nsmul, two_nsmul]
      exact ⟨x+y,⟨x,hx,y,hy,rfl⟩,z,hz,rfl⟩
    by_cases hn : d ≤ n
    · obtain ⟨x,hx,y,hy,z,hz,hs⟩ := (hB n).2.2.2 hn
      exact ⟨x+y+z,hs.le,triple x y z hx hy hz,by omega⟩
    · exact ⟨0,Nat.zero_le _,triple 0 0 0 bz bz bz,by omega⟩

end OMA.R_Erdos40_erdos_40_variants_weaker_R3_H2_R1_H2_R1
