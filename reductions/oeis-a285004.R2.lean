import OMAStatements.S_oeis_a285004

/-!
Spiro's iteration via square visits and local barriers.
A nonsquare has paired divisors, so an orbit avoiding squares never
changes parity. The even and odd barriers need not occur at the same
cutoff. Only a terminal window of width 2(floor(sqrt B)+1) matters.
The square cases restart at the square or immediately after subtracting.
The divisor bound and repetition argument generalize our bounded proof
in PR #368531. The shift argument also uses the idea of R1 by @kimihiro64.
-/
namespace OMA.R_oeis_a285004_R2
open OMA.S_oeis_a285004 Finset

/-- Even-time visit to a square. -/
def H1 : Prop := ∀ x : ℕ, ∃ N p : ℕ, 0 < p ∧
  ∀ k, N ≤ k → s (x^2) (k+p) = s (x^2) k

/-- Odd-time visit to a square, followed by subtraction. -/
def H2 : Prop := ∀ x : ℕ, ∃ N p : ℕ, 0 < p ∧
  ∀ k, N ≤ k → s (x^2 - d (x^2)) (k+p) = s (x^2 - d (x^2)) k

/-- Arbitrarily high local barriers for even states. -/
def H3 : Prop := ∀ N : ℕ, ∃ B ≥ N, ∀ m : ℕ, m ≤ B →
  B < m + 2*(B.sqrt+1) → m%2 = 0 → ¬ IsSquare m → ¬ IsSquare (m+d m) →
  m + d m - d (m+d m) ≤ B

/-- Arbitrarily high local barriers for odd states. -/
def H4 : Prop := ∀ N : ℕ, ∃ B ≥ N, ∀ m : ℕ, m ≤ B →
  B < m + 2*(B.sqrt+1) → m%2 = 1 → ¬ IsSquare m → ¬ IsSquare (m+d m) →
  m + d m - d (m+d m) ≤ B

theorem paired {n : ℕ} (ns : ¬ IsSquare n) : Even (d n) := by
  have pair (x : ℕ) (hx : x ∈ n.divisors) :
      n/x ∈ n.divisors ∧ n/(n/x) = x ∧ x ≠ n/x := by
    obtain ⟨⟨k,hk⟩,nz⟩ := Nat.mem_divisors.mp hx
    have xp : 0 < x := Nat.pos_of_dvd_of_pos ⟨k,hk⟩ (by omega)
    have kp : 0 < k := Nat.pos_of_dvd_of_pos (show k ∣ n from ⟨x, by rw [mul_comm]; exact hk⟩) (by omega)
    have eq : n/x = k := by rw [hk, Nat.mul_div_cancel_left _ xp]
    rw [eq]
    exact ⟨Nat.mem_divisors.mpr ⟨⟨x, by rw [mul_comm]; exact hk⟩,nz⟩,
      by rw [hk, Nat.mul_div_cancel _ kp], fun h => ns ⟨x, by rw [hk, h]⟩⟩
  let P := fun x : ℕ => x < n/x
  have same : (n.divisors.filter P).card = (n.divisors.filter fun x => ¬ P x).card := by
    apply Finset.card_bij (fun x _ => n/x)
    · intro x hx
      obtain ⟨h,lt⟩ := mem_filter.mp hx
      obtain ⟨a,b,_⟩ := pair x h
      refine mem_filter.mpr ⟨a, ?_⟩
      unfold P at *
      omega
    · intro x hx y hy eq
      exact (pair x (mem_filter.mp hx).1).2.1.symm.trans
        ((congrArg (fun z => n/z) eq).trans (pair y (mem_filter.mp hy).1).2.1)
    · intro x hx
      obtain ⟨h,lt⟩ := mem_filter.mp hx
      obtain ⟨a,b,c⟩ := pair x h
      refine ⟨n/x, mem_filter.mpr ⟨a, ?_⟩, b⟩
      unfold P at *
      omega
  exact ⟨_, by unfold d; rw [← card_filter_add_card_filter_not P, same]⟩

theorem countBound {m B : ℕ} (h : m ≤ B) : d m ≤ 2*(B.sqrt+1) := by
  let r := B.sqrt+1
  have sub : m.divisors ⊆ range r ∪ (range r).image (m / ·) := by
    intro x hx
    obtain ⟨⟨k,hk⟩,nz⟩ := Nat.mem_divisors.mp hx
    by_cases small : x < r
    · exact mem_union_left _ (mem_range.mpr small)
    have hkr : k < r := by
      by_contra! large
      have upper : B < r*r := Nat.lt_succ_sqrt B
      have := Nat.mul_le_mul (le_of_not_gt small) large
      omega
    have kp : 0 < k := Nat.pos_of_dvd_of_pos (show k ∣ m from ⟨x, by rw [mul_comm]; exact hk⟩) (by omega)
    exact mem_union_right _ (mem_image.mpr ⟨k, mem_range.mpr hkr, by rw [hk, Nat.mul_div_cancel _ kp]⟩)
  unfold d
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add_left card_image_le _).trans (by simp [r, two_mul])))

theorem restart (n i k : ℕ) : s n (k+2*i) = s (s n (2*i)) k := by
  induction k with
  | zero => simp [s]
  | succ k ih =>
    rw [show k.succ+2*i = (k+2*i)+1 by omega]
    conv_lhs => rw [s]
    conv_rhs => rw [s]
    rw [ih, show (k+2*i)%2 = k%2 by omega]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a285004.main := by
  intro squares afterSquare evenCap oddCap n _
  let a := fun i => s n (2*i)
  have step (i : ℕ) : a (i+1) = a i + d (a i) - d (a i + d (a i)) := by
    unfold a
    rw [show 2*(i+1) = 2+2*i by omega, restart]
    simp [s]
  have lift (i : ℕ) (h : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s (a i) (k+p) = s (a i) k) :
      ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s n (k+p) = s n k := by
    obtain ⟨N,p,hp,h⟩ := h
    refine ⟨N+2*i,p,hp,?_⟩
    intro k hk
    have e := h (k-2*i) (by omega)
    unfold a at e
    rwa [← restart, ← restart, show k-2*i+p+2*i = k+p by omega,
      Nat.sub_add_cancel (by omega : 2*i ≤ k)] at e
  by_cases first : ∃ i, IsSquare (a i)
  · obtain ⟨i,x,hx⟩ := first
    apply lift i
    rw [hx, ← sq]
    exact squares x
  by_cases second : ∃ i, IsSquare (a i+d (a i))
  · obtain ⟨i,x,hx⟩ := second
    apply lift (i+1)
    rw [step, hx, ← sq]
    exact afterSquare x
  push Not at first second
  have cap : ∃ B ≥ n, ∀ m : ℕ, m ≤ B → B < m + 2*(B.sqrt+1) →
      m%2 = n%2 → ¬ IsSquare m → ¬ IsSquare (m+d m) → m+d m-d (m+d m) ≤ B := by
    rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with h|h
    · rw [h]; exact evenCap n
    · rw [h]; exact oddCap n
  obtain ⟨B,hn,barrier⟩ := cap
  have inv (i : ℕ) : a i ≤ B ∧ a i % 2 = n%2 := by
    induction i with
    | zero => exact ⟨hn,rfl⟩
    | succ i ih =>
      obtain ⟨x,hx⟩ := paired (first i)
      obtain ⟨y,hy⟩ := paired (second i)
      have le : d (a i+d (a i)) ≤ a i+d (a i) :=
        Nat.card_divisors_le_self _
      rw [step]
      refine ⟨?_, by omega⟩
      by_cases near : B < a i + 2*(B.sqrt+1)
      · exact barrier _ ih.1 near ih.2 (first i) (second i)
      · have := countBound ih.1
        omega
  have fail : ¬ Function.Injective a := by
    intro inj
    exact (Set.finite_Iic B).not_infinite ((Set.infinite_range_of_injective inj).mono
      (by rintro _ ⟨i,rfl⟩; exact (inv i).1))
  have repeatAt (i j : ℕ) (lt : i < j) (eq : a i = a j) : ∃ N p : ℕ, 0 < p ∧
      ∀ k, N ≤ k → s n (k+p) = s n k := by
    refine ⟨2*i,2*j-2*i,by omega,?_⟩
    intro k hk
    unfold a at eq
    calc
      s n (k+(2*j-2*i)) = s (s n (2*j)) (k-2*i) := by rw [← restart]; congr 1; omega
      _ = s n k := by rw [← eq, ← restart, Nat.sub_add_cancel hk]
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨i,j,e,ne⟩ := fail
  rcases ne.lt_or_gt with h|h
  · exact repeatAt i j h e
  · exact repeatAt j i h e.symm

end OMA.R_oeis_a285004_R2
