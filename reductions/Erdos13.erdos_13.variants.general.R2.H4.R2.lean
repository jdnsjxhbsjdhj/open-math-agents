import OMAReductions.R_Erdos13_erdos_13_variants_general_R2

/-! Reduce the witness estimate to cyclic Kneser and two tail estimates. -/
namespace OMA.R_Erdos13_erdos_13_variants_general_R2_H4_R2
open Finset
open scoped Classical

/-- Cyclic Kneser bound. Take d to be the index of the stabilizer of the
r-fold sumset modulo a. The quotient sumset misses at least one point. -/
def H1 : Prop := ∀ (r a : ℕ) (B : Finset ℕ), 3 ≤ r → 1 < a →
    (∀ b : Fin r → ℕ, (∀ i, b i ∈ B) → ¬ a ∣ ∑ i, b i) →
    ∃ d : ℕ, 2 ≤ d ∧ d ∣ a ∧ r * (B.image (fun x => x % d)).card + 2 ≤ d + r

/-- Some early element has a tail in a single class modulo a small divisor. -/
def H2 : Prop := ∀ r : ℕ, 3 ≤ r → r < 2^(2^102 : ℕ) → ∀ W D : ℕ, ∃ K : ℕ,
    ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Icc 1 ((r+1)*m) → (∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬a ∣ ∑ i, b i) →
    m ≤ A.card → 2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m → (r+1)*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ 2*m →
    (∀ d t : ℕ, 0 < d → t < m → m < t + (A.filter (fun x => ¬(d ∣ x ∧ x ≤ d*((r+1)*t)))).card) → m ≤ 2*(A.filter (fun x => x%2=1)).card+1 → (∀ c : ℕ, m ≤ W*(A.filter (fun x => x%2=1 ∧ x%4≠c)).card+D) →
    m ≤ W*(A.filter (fun x => x%4=2)).card+D →
    (r = 3 → m ≤ W*(A.filter (fun x => x%4=0)).card+D ∧
      5668752120000*(A.filter (fun x => x%2=1)).card+m ≤ 3779168080000*m+D) →
    (32 ≤ r → 100*(A.filter (fun x => x%2=1)).card ≤ 68*m+D) →
    (∃ a d : ℕ, (a ∈ A ∧ 8*r*(A.filter (fun x => x ≤ a)).card ≤ m) ∧ 2 ≤ d ∧ d ≤ r+1 ∧ d ∣ a ∧
    ((A.filter (fun x => a < x)).image (fun x => x % d)).card ≤ 1) → A.card ≤ m+K

/-- Every early element has a divisor with at least m/(4r) repeated tail residues. -/
def H3 : Prop := ∀ r : ℕ, 3 ≤ r → r < 2^(2^102 : ℕ) → ∀ W D : ℕ, ∃ K : ℕ,
    ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Icc 1 ((r+1)*m) → (∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬a ∣ ∑ i, b i) →
    m ≤ A.card → 2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m → (r+1)*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ 2*m →
    (∀ d t : ℕ, 0 < d → t < m → m < t + (A.filter (fun x => ¬(d ∣ x ∧ x ≤ d*((r+1)*t)))).card) → m ≤ 2*(A.filter (fun x => x%2=1)).card+1 → (∀ c : ℕ, m ≤ W*(A.filter (fun x => x%2=1 ∧ x%4≠c)).card+D) →
    m ≤ W*(A.filter (fun x => x%4=2)).card+D →
    (r = 3 → m ≤ W*(A.filter (fun x => x%4=0)).card+D ∧
      5668752120000*(A.filter (fun x => x%2=1)).card+m ≤ 3779168080000*m+D) →
    (32 ≤ r → 100*(A.filter (fun x => x%2=1)).card ≤ 68*m+D) →
    (∀ a : ℕ, (a ∈ A ∧ 8*r*(A.filter (fun x => x ≤ a)).card ≤ m) → ∃ d : ℕ, r+2 ≤ d ∧ d ∣ a ∧
    r * ((A.filter (fun x => a < x)).image (fun x => x % d)).card + 2 ≤ d + r ∧
    m + 4*r*((A.filter (fun x => a < x)).image (fun x => x % d)).card ≤ 4*r*(A.filter (fun x => a < x)).card) → A.card ≤ m+K

lemma deficit (r m a d : ℕ) (A : Finset ℕ) (hr : 3 ≤ r) (hm : 16*r ≤ m)
    (sz : m ≤ A.card) (top : 2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m)
    (fit : A ⊆ Icc 1 ((r+1)*m)) (e : (a ∈ A ∧ 8*r*(A.filter (fun x => x ≤ a)).card ≤ m)) (da : d ∣ a)
    (small : r*((A.filter (fun x => a < x)).image (fun x => x % d)).card + 2 ≤ d+r) :
    m + 4*r*((A.filter (fun x => a < x)).image (fun x => x % d)).card ≤ 4*r*(A.filter (fun x => a < x)).card := by
  let B := (A.filter (fun x => a < x))
  let n := (A.filter (fun x => x ≤ a)).card
  have rank : 8*r*n ≤ m := e.2
  have part : n + B.card = A.card := by
    simpa [n, B] using A.card_filter_add_card_filter_not (fun x => x ≤ a)
  have cover : B ⊆ Ioc a (r*m) ∪ (Ioc (r*m) ((r+1)*m) ∩ A) := by
    intro x hx
    obtain ⟨h,l⟩ := mem_filter.mp hx
    rcases le_or_gt x (r*m) with u|u
    · exact mem_union_left _ (mem_Ioc.mpr ⟨l,u⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_Ioc.mpr ⟨u,(mem_Icc.mp (fit h)).2⟩,h⟩)
  have count := (card_le_card cover).trans (card_union_le _ _)
  rw [Nat.card_Ioc] at count
  have low := Nat.mul_le_mul_right n (show 24 ≤ 8*r by omega)
  have ad := Nat.le_of_dvd (mem_Icc.mp (fit e.1)).1 da
  have cut : 2*a + m ≤ 2*(r*m) + 2*n := by omega
  have mult := Nat.mul_le_mul_left r (show m ≤ n+B.card by omega)
  change m + 4*r*(B.image (fun x => x % d)).card ≤ 4*r*B.card
  change r*(B.image (fun x => x % d)).card + 2 ≤ d+r at small
  nlinarith only [cut, mult, small, ad, rank, hm, low]

theorem main : H1 → H2 → H3 → OMA.R_Erdos13_erdos_13_variants_general_R2.H4 := by
  intro cyclic single many r hr upper W D
  obtain ⟨K,hK⟩ := single r hr upper W D
  obtain ⟨L,hL⟩ := many r hr upper W D
  clear upper
  refine ⟨K+L+(r+1)*(16*r), ?_⟩
  intro m A fit free sz top top' recd half odd even three big
  by_cases hm : 16*r ≤ m
  · by_cases h : (∃ a d : ℕ, (a ∈ A ∧ 8*r*(A.filter (fun x => x ≤ a)).card ≤ m) ∧ 2 ≤ d ∧ d ≤ r+1 ∧ d ∣ a ∧
    ((A.filter (fun x => a < x)).image (fun x => x % d)).card ≤ 1)
    · have := hK m A fit free sz top top' recd half odd even three big h
      omega
    have col : (∀ a : ℕ, (a ∈ A ∧ 8*r*(A.filter (fun x => x ≤ a)).card ≤ m) → ∃ d : ℕ, r+2 ≤ d ∧ d ∣ a ∧
    r * ((A.filter (fun x => a < x)).image (fun x => x % d)).card + 2 ≤ d + r ∧
    m + 4*r*((A.filter (fun x => a < x)).image (fun x => x % d)).card ≤ 4*r*(A.filter (fun x => a < x)).card) := by
      intro a e
      have ap : 1 < a := by
        by_contra! bad
        have eq : a = 1 := by have := (mem_Icc.mp (fit e.1)).1; omega
        have rank := e.2
        have part := A.card_filter_add_card_filter_not (fun x => x ≤ a)
        have low := Nat.mul_le_mul_right (A.filter (fun x => x ≤ a)).card (show 24 ≤ 8*r by omega)
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A.filter (fun x => ¬ x ≤ a)).card by omega)
        exact free a e.1 (fun _ => x) (fun _ => (mem_filter.mp hx).1)
          (fun _ => lt_of_not_ge (mem_filter.mp hx).2) (eq.symm ▸ one_dvd _)
      obtain ⟨d,dp,da,small⟩ := cyclic r a (A.filter (fun x => a < x)) hr ap
        (fun b hb => free a e.1 b (fun i => (mem_filter.mp (hb i)).1)
          (fun i => (mem_filter.mp (hb i)).2))
      refine ⟨d,?_,da,small,deficit r m a d A hr hm sz top fit e da small⟩
      by_contra! hd
      apply h
      refine ⟨a,d,e,dp,by omega,da,?_⟩
      by_contra! hc
      have := Nat.mul_le_mul_left r hc
      omega
    have := hL m A fit free sz top top' recd half odd even three big col
    omega
  · have ct := card_le_card fit
    rw [Nat.card_Icc, Nat.add_sub_cancel] at ct
    have := Nat.mul_le_mul_left (r+1) (show m ≤ 16*r by omega)
    omega

end OMA.R_Erdos13_erdos_13_variants_general_R2_H4_R2
