import OMAReductions.R_Erdos78_erdos_78_variants_li_R3

/-!
A one-bit two-source disperser hits both bits on any product of two flat
sources. Split a candidate clique into a lower and an upper source, and
suppress descending queries so that graph symmetrization preserves the bit.
-/

namespace OMA.R_Erdos78_erdos_78_variants_li_R3_H2_R1

open Filter ComplexityTheory

/-- Take the first and last k elements of a sorted set. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (s : Finset (Fin n)), 2 * k ≤ s.card →
    ∃ x y : Fin k → Fin n, Function.Injective x ∧ Function.Injective y ∧
      (∀ i, x i ∈ s) ∧ (∀ j, y j ∈ s) ∧ ∀ i j, x i < y j

/-- Flat sources are specified by injective enumerations of their supports. -/
def H2 : Prop :=
  ∃ (d : ℕ) (f : List Bool × ℕ × ℕ → Bool), IsPolyTime f ∧
    ∀ᶠ n in atTop, ∀ x y : Fin (Nat.log 3 n ^ d) → Fin n,
      Function.Injective x → Function.Injective y → ∀ b : Bool,
        ∃ i j, f (List.replicate n true, (x i).val, (y j).val) = b

/-- Polynomial time is closed under guarding a query by a strict comparison. -/
def H3 : Prop :=
  ∀ f : List Bool × ℕ × ℕ → Bool, IsPolyTime f →
    IsPolyTime (fun p : List Bool × ℕ × ℕ =>
      if p.2.1 < p.2.2 then f p else false)

theorem main : H1 → H2 → H3 → OMA.R_Erdos78_erdos_78_variants_li_R3.H2 := by
  rintro splitSets ⟨d, f, hf, hd⟩ guardTime
  let adj := fun p : List Bool × ℕ × ℕ =>
    if p.2.1 < p.2.2 then f p else false
  refine ⟨d + 1, Nat.succ_pos _, adj, guardTime f hf, ?_⟩
  filter_upwards [hd, eventually_ge_atTop 9] with n hits hn
  have hl : 2 ≤ Nat.log 3 n := (Nat.le_log_of_pow_le (by decide : 1 < 3)) hn
  have both (s : Finset (Fin n)) (hs : s.card = Nat.log 3 n ^ (d + 1)) (b : Bool) :
      ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧
        ((Erdos78.explicitGraph adj n).Adj u v ↔ b = true) := by
    have bound : 2 * Nat.log 3 n ^ d ≤ s.card := by
      rw [hs, pow_succ, mul_comm 2]
      exact Nat.mul_le_mul_left _ hl
    obtain ⟨x, y, hx, hy, sx, sy, lt⟩ := splitSets n _ s bound
    obtain ⟨i, j, hij⟩ := hits x y hx hy b
    have h : (x i).val < (y j).val := lt i j
    have ne := (lt i j).ne
    refine ⟨x i, sx i, y j, sy j, ne, ?_⟩
    rw [Erdos78.explicitGraph, SimpleGraph.fromRel_adj]
    change (x i ≠ y j ∧ (((if (x i).val < (y j).val then
      f (List.replicate n true, (x i).val, (y j).val) else false) = true) ∨
      ((if (y j).val < (x i).val then
      f (List.replicate n true, (y j).val, (x i).val) else false) = true))) ↔ b = true
    rw [if_pos h, if_neg (Nat.not_lt_of_ge h.le), hij]
    exact ⟨fun a => a.2.resolve_right Bool.false_ne_true, fun a => ⟨ne, Or.inl a⟩⟩
  constructor
  · intro s hs
    obtain ⟨u, hu, v, hv, ne, he⟩ := both s hs.card_eq false
    exact Bool.false_ne_true (he.mp (hs.isClique hu hv ne))
  · intro s hs
    obtain ⟨u, hu, v, hv, ne, he⟩ := both s hs.card_eq true
    exact (SimpleGraph.compl_adj _ _ _ |>.mp (hs.isClique hu hv ne)).2 (he.mpr rfl)

end OMA.R_Erdos78_erdos_78_variants_li_R3_H2_R1
