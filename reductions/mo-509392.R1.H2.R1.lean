import OMAReductions.R_mo_509392_R1

-- Credit: @bigdegenenergy
open OMA.S_mo_509392
open scoped Classical

namespace OMA.R_mo_509392_R1_H2_R1

def H1 : Prop :=
  ∃ K C : ℕ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ m : Cell → Cell, packing n m →
      (∀ p q, onBoard n p → onBoard n q → m p = p → m q = q → ¬ adjacent p q) →
      (K < ((Finset.range n ×ˢ Finset.range n).filter fun p => m p = p).card) →
      ¬ (∃ b : Bool,
      let t : Cell → Cell := if b then (fun p => (m p.swap).swap) else m
      ∃ r c h w : ℕ, r + h ≤ n ∧ c + w ≤ n ∧ n^2 ≤ 16 * (h * w) ∧
        ∀ p : Cell, r ≤ p.1 → p.1 < r + h → c ≤ p.2 → p.2 < c + w →
          (t p).1 = p.1 ∧ c ≤ (t p).2 ∧ (t p).2 < c + w) →
      ¬ (∃ (r c : ℕ) (bs : List Cell), bs.Nodup ∧ bs.IsChain adjacent ∧
      n^2 ≤ 16 * (2 * bs.length) ∧
      ∀ b ∈ bs, r + 2*b.1 + 2 ≤ n ∧ c + 2*b.2 + 2 ≤ n ∧
        ∀ a d : ℕ, a < 2 → d < 2 →
          ∃ a' d' : ℕ, a' < 2 ∧ d' < 2 ∧
            m (r + 2*b.1 + a, c + 2*b.2 + d) =
              (r + 2*b.1 + a', c + 2*b.2 + d')) →
      ∃ l : List Cell, respectingPath n m l ∧ n^2 ≤ C * l.length

def H2 : Prop :=
  ∀ n : ℕ, ∀ m : Cell → Cell, packing n m → (∃ b : Bool,
      let t : Cell → Cell := if b then (fun p => (m p.swap).swap) else m
      ∃ r c h w : ℕ, r + h ≤ n ∧ c + w ≤ n ∧ n^2 ≤ 16 * (h * w) ∧
        ∀ p : Cell, r ≤ p.1 → p.1 < r + h → c ≤ p.2 → p.2 < c + w →
          (t p).1 = p.1 ∧ c ≤ (t p).2 ∧ (t p).2 < c + w) →
    ∃ l : List Cell, respectingPath n m l ∧ n^2 ≤ 16 * l.length

def H3 : Prop :=
  ∀ n : ℕ, ∀ m : Cell → Cell, packing n m → (∃ (r c : ℕ) (bs : List Cell), bs.Nodup ∧ bs.IsChain adjacent ∧
      n^2 ≤ 16 * (2 * bs.length) ∧
      ∀ b ∈ bs, r + 2*b.1 + 2 ≤ n ∧ c + 2*b.2 + 2 ≤ n ∧
        ∀ a d : ℕ, a < 2 → d < 2 →
          ∃ a' d' : ℕ, a' < 2 ∧ d' < 2 ∧
            m (r + 2*b.1 + a, c + 2*b.2 + d) =
              (r + 2*b.1 + a', c + 2*b.2 + d')) →
    ∃ l : List Cell, respectingPath n m l ∧ n^2 ≤ 16 * l.length

theorem main : H1 → H2 → H3 → OMA.R_mo_509392_R1.H2 := by
  rintro ⟨K, C, hC, N, h⟩ hrect hblocks
  refine ⟨K, max C 16, hC.trans_le (le_max_left _ _), N, ?_⟩
  intro n hn m hm hmax hholes
  by_cases hx : (∃ b : Bool,
      let t : Cell → Cell := if b then (fun p => (m p.swap).swap) else m
      ∃ r c h w : ℕ, r + h ≤ n ∧ c + w ≤ n ∧ n^2 ≤ 16 * (h * w) ∧
        ∀ p : Cell, r ≤ p.1 → p.1 < r + h → c ≤ p.2 → p.2 < c + w →
          (t p).1 = p.1 ∧ c ≤ (t p).2 ∧ (t p).2 < c + w)
  · obtain ⟨l, hl, hb⟩ := hrect n m hm hx
    exact ⟨l, hl, hb.trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩
  · by_cases hy : (∃ (r c : ℕ) (bs : List Cell), bs.Nodup ∧ bs.IsChain adjacent ∧
      n^2 ≤ 16 * (2 * bs.length) ∧
      ∀ b ∈ bs, r + 2*b.1 + 2 ≤ n ∧ c + 2*b.2 + 2 ≤ n ∧
        ∀ a d : ℕ, a < 2 → d < 2 →
          ∃ a' d' : ℕ, a' < 2 ∧ d' < 2 ∧
            m (r + 2*b.1 + a, c + 2*b.2 + d) =
              (r + 2*b.1 + a', c + 2*b.2 + d'))
    · obtain ⟨l, hl, hb⟩ := hblocks n m hm hy
      exact ⟨l, hl, hb.trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩
    · obtain ⟨l, hl, hb⟩ := h n hn m hm hmax hholes hx hy
      exact ⟨l, hl, hb.trans (Nat.mul_le_mul_right _ (le_max_left _ _))⟩

end OMA.R_mo_509392_R1_H2_R1
