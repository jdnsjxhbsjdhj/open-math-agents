import OMAReductions.R_Erdos340_erdos_340_variants__33_mem_sub_R2

namespace OMA.R_Erdos340_erdos_340_variants__33_mem_sub_R2_H2_R1
open Finset

private theorem latest_mem (n : ℕ) : greedySidon n ∈ (greedySidon.aux n).1.1 := by
  cases n with
  | zero => decide
  | succ n =>
    change greedySidon (n+1) ∈ (greedySidon.aux n).1.1 ∪ {greedySidon (n+1)}
    simp

private theorem grow {i j : ℕ} (h : i ≤ j) : (greedySidon.aux i).1.1 ⊆ (greedySidon.aux j).1.1 := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih =>
    intro x hx
    apply Finset.mem_union_left
    exact ih hx

private theorem strict : StrictMono greedySidon := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hn : ((greedySidon.aux n).1.1).Nonempty := ⟨_, latest_mem n⟩
  have hle := Finset.le_max' _ _ (latest_mem n)
  change greedySidon n < (greedySidon.go _ _ (if h : ((greedySidon.aux n).1.1).Nonempty then
    ((greedySidon.aux n).1.1).max' h + 1 else _)).1
  rw [dif_pos hn]
  exact lt_of_lt_of_le (Nat.lt_succ_of_le hle) (greedySidon.go _ _ _).2.1

private theorem prefix_bound {x n : ℕ} (hx : x ∈ (greedySidon.aux n).1.1) : x ≤ greedySidon n := by
  induction n with
  | zero => have hx' : x = 1 := Finset.mem_singleton.mp hx
            exact hx'.le
  | succ n ih =>
    change x ∈ (greedySidon.aux n).1.1 ∪ {greedySidon (n+1)} at hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (ih h).trans (strict (Nat.lt_succ_self n)).le
    · exact le_of_eq (Finset.mem_singleton.mp h)


/-- Finite certificate that the difference 33 is still unused at index 87. -/
def H1 : Prop :=
  ∀ a ∈ (greedySidon.aux 87).1.1, ∀ b ∈ (greedySidon.aux 87).1.1, b ≠ a + 33

/-- At some stage the translate by 33 escapes the triple sums of strictly
earlier terms. Only triples with the subtracted term strictly smallest matter. -/
def H2 : Prop :=
  ∃ n : ℕ, 87 ≤ n ∧
    ∀ a ∈ (greedySidon.aux n).1.1, ∀ b ∈ (greedySidon.aux n).1.1,
    ∀ c ∈ (greedySidon.aux n).1.1, a < b → b ≤ c → c < greedySidon n →
      b + c ≠ a + (greedySidon n + 33)

theorem main : H1 → H2 → OMA.R_Erdos340_erdos_340_variants__33_mem_sub_R2.H2 := by
  rintro h₀ ⟨n, hn, escape⟩
  by_contra missing
  have far (i j : ℕ) (hij : i < j) (hj : 87 < j) :
      greedySidon i + 45 < greedySidon j := by
    by_contra! h
    exact missing ⟨i,j,hij,hj,by omega⟩
  have unused (k : ℕ) (hk : 87 ≤ k) :
      ∀ a ∈ (greedySidon.aux k).1.1, ∀ b ∈ (greedySidon.aux k).1.1, b ≠ a + 33 := by
    induction hk with
    | refl => exact h₀
    | @step k hk ih =>
      intro a ha b hb
      have gap := far k (k+1) (by omega) (Nat.lt_succ_of_le hk)
      have bound := prefix_bound hb
      change a ∈ (greedySidon.aux k).1.1 ∪ {greedySidon (k+1)} at ha
      change b ∈ (greedySidon.aux k).1.1 ∪ {greedySidon (k+1)} at hb
      simp only [mem_union, mem_singleton] at ha hb
      rcases ha with ha | ha
      · rcases hb with hb | hb
        · exact ih a ha b hb
        · have := prefix_bound ha
          omega
      · rw [ha]
        exact ne_of_lt (lt_of_le_of_lt bound (Nat.lt_add_of_pos_right (by decide))) 
  have ne : ((greedySidon.aux n).1.1).Nonempty := ⟨_, latest_mem n⟩
  have mx : ((greedySidon.aux n).1.1).max' ne = greedySidon n :=
    le_antisymm (prefix_bound (Finset.max'_mem _ ne)) (Finset.le_max' _ _ (latest_mem n))
  have search : greedySidon (n+1) = (greedySidon.go ((greedySidon.aux n).1.1)
      (greedySidon.aux n).1.2 (greedySidon n + 1)).1 := by
    change (greedySidon.go _ _ (if h : ((greedySidon.aux n).1.1).Nonempty then
      ((greedySidon.aux n).1.1).max' h + 1 else _)).1 = _
    rw [dif_pos ne, mx]
  have gap := far n (n+1) (by omega) (by omega)
  replace search := search.symm
  simp only [greedySidon.go, dif_pos ne, Nat.find_eq_iff] at search
  apply search.2 (greedySidon n + 33) (by omega)
  refine ⟨by omega, fun h => ?_, ?_⟩
  · have := prefix_bound h
    omega
  rw [Finset.coe_union, Finset.coe_singleton, Set.IsSidon.insert (greedySidon.aux n).1.2]
  refine Or.inr fun a ha b hb => ⟨by have := prefix_bound ha; have := prefix_bound hb; omega,
    fun c hc => ?_⟩
  intro eq
  have ub := prefix_bound hb
  have uc := prefix_bound hc
  have ab := unused n hn a ha b hb
  have ac := unused n hn a ha c hc
  rcases le_total b c with h | h
  · exact escape a ha b hb c hc (by omega) h (by omega) (by omega)
  · exact escape a ha c hc b hb (by omega) h (by omega) (by omega)

end OMA.R_Erdos340_erdos_340_variants__33_mem_sub_R2_H2_R1
