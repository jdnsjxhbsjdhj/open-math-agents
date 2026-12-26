import OMAStatements.S_oeis_a113703

/-!
# A113703. Transpose the greedy matching

Instead of scanning triangular indices and finding unused divisors as in
@max-otc's statement, scan the divisors d in increasing order. Match each d
to the least unused positive row j below 2d for which d divides T(j).
The row bound uses the deadline observed by @saphitv (desk note 961020).
To prove minimality, a smaller eligible row would have had d available,
so its actual choice must have been smaller and already occupies that row.

H2 uses only finite matching and cut certificates. Its witnesses at N need
at most the first N divisors and 2N-1 rows. There is no unbounded minimum
or orbit in the remaining question.
-/

namespace OMA.R_oeis_a113703_R1
open OMA.S_oeis_a113703

/-- The inverse of the original assignment is itself a greedy matching. -/
def H1 : Prop :=
  let pos := fun d : ℕ => sInf {j : ℕ | 0 < j ∧ A j = d}
  ∀ d : ℕ, 0 < d → IsLeast
    {j : ℕ | 0 < j ∧ j < 2*d ∧ d ∣ j*(j+1)/2 ∧ ∀ e, 0 < e → e < d → pos e ≠ j}
    (pos d)

/-- Arbitrarily large finite tables have a cut containing 10, closed under
the matching while in range, with no internal edge back to 10. -/
def H2 : Prop := ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧ ∃ g : ℕ → ℕ,
  (∀ d : ℕ, 0 < d → d ≤ N → IsLeast
    {j : ℕ | 0 < j ∧ j < 2*d ∧ d ∣ j*(j+1)/2 ∧ ∀ e, 0 < e → e < d → g e ≠ j}
    (g d)) ∧
  ∃ C : Finset ℕ, 10 ∈ C ∧ ∀ d ∈ C, d ≤ N → g d ∈ C ∧ g d ≠ 10

theorem agree (h : H1) {N : ℕ} {g : ℕ → ℕ}
    (hg : ∀ d : ℕ, 0 < d → d ≤ N → IsLeast
    {j : ℕ | 0 < j ∧ j < 2*d ∧ d ∣ j*(j+1)/2 ∧ ∀ e, 0 < e → e < d → g e ≠ j}
    (g d))
    (d : ℕ) (hd : 0 < d) (hn : d ≤ N) : g d = sInf {j : ℕ | 0 < j ∧ A j = d} := by
  let pos := fun d : ℕ => sInf {j : ℕ | 0 < j ∧ A j = d}
  let rows := fun (g : ℕ → ℕ) (d : ℕ) =>
    {j : ℕ | 0 < j ∧ j < 2*d ∧ d ∣ j*(j+1)/2 ∧ ∀ e, 0 < e → e < d → g e ≠ j}
  change ∀ d, 0 < d → IsLeast (rows pos d) (pos d) at h
  change ∀ d, 0 < d → d ≤ N → IsLeast (rows g d) (g d) at hg
  change g d = pos d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have eq : rows g d = rows pos d := by
      ext j
      simp only [rows, Set.mem_ofPred_eq]
      apply and_congr_right
      intro _
      apply and_congr_right
      intro _
      apply and_congr_right
      intro _
      exact forall_congr' fun e => forall_congr' fun he => forall_congr' fun lt =>
        by rw [ih e lt he (by omega)]
    have least := hg d hd hn
    rw [eq] at least
    exact least.unique (h d hd)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a113703.main := by
  rintro dual cuts ⟨p, hp, periodic⟩
  obtain ⟨N, hn, g, hg, C, start, edge⟩ := cuts ((Finset.range (p+1)).sup t)
  have bound (k : ℕ) (hk : k ≤ p) : t k ≤ N :=
    le_trans (Finset.le_sup (f := t) (Finset.mem_range.mpr (by omega : k < p+1))) hn
  have walk (k : ℕ) (hk : k ≤ p) :
      0 < t k ∧ t k ∈ C ∧ (0 < k → t k ≠ 10) := by
    induction k with
    | zero => exact ⟨by rw [t]; decide, start, by omega⟩
    | succ k ih =>
      obtain ⟨positive, mem, _⟩ := ih (by omega)
      have b := bound k (by omega)
      obtain ⟨inside,avoid⟩ := edge _ mem b
      rw [agree dual hg _ positive b] at inside avoid
      rw [t]
      exact ⟨(dual _ positive).1.1, inside, fun _ => avoid⟩
  apply (walk p le_rfl).2.2 hp
  simpa only [zero_add, show t 0 = 10 from rfl] using periodic 0

end OMA.R_oeis_a113703_R1
