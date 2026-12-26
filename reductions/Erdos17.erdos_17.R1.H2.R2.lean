import OMAReductions.R_Erdos17_erdos_17_R1

/-!
# Packing delayed differences by the lengths of the gaps they support

At scale n⁴, use primes passing just the tests for deficits up to n² + 8.
If the chain has no early witness, each such prime lies in the part of a
shifted gap left after removing its first n² positions. The starts of gaps
of length at least t are t-separated. Thus even a bound on the packing
number of delayed differences suffices, regardless of how many of them
are concentrated in short intervals.
-/

namespace OMA.R_Erdos17_erdos_17_R1_H2_R2

/-- A finite tail estimate for the total excess over a threshold. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (w : ℕ → ℕ) (B L C : ℕ), (∀ i ∈ S, w i ≤ L) →
    (∀ t : ℕ, B < t → t ≤ L → t ^ 2 * (S.filter fun i => t ≤ w i).card ≤ C) →
    B * (∑ i ∈ S, (w i - B)) ≤ C

/-- At each length t above the cutoff, bound the number of disjoint
length-t intervals starting at representable even differences whose
witnesses all require a smaller prime at least t + 9. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t : ℕ, n ^ 2 < t → t ≤ 2 * n ^ 4 →
    ∀ D : Finset ℕ,
      (∀ d ∈ D, Even d ∧ d + t ≤ 2 * n ^ 4 ∧
        (∃ r : ℕ, r.Prime ∧ (d + r).Prime) ∧
        ∀ r : ℕ, r.Prime → (d + r).Prime → t + 9 ≤ r) →
      (∀ d ∈ D, ∀ e ∈ D, d < e → d + t ≤ e) →
      t ^ 2 * D.card ≤ n ^ 5

/-- Many primes pass a local additive test. Each small odd composite
deficit must be a prime plus a shift back to another prime. -/
def H3 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ P : Finset ℕ, n ^ 3 < P.card ∧
    ∀ p ∈ P, n ^ 4 ≤ p ∧ p ≤ 2 * n ^ 4 ∧ p.Prime ∧
      ∀ m : ℕ, 9 ≤ m → m ≤ n ^ 2 + 8 → m ≤ p → Odd m → ¬ m.Prime →
        ∃ s r : ℕ, (p - s).Prime ∧ r.Prime ∧ s + r = m

/-- Descending one level adds one unit for each width reaching that level.
Multiplying through by B + 1 keeps the telescoping estimate integral. -/
theorem tail_sum : H1 := by
  intro S w B L C hw ht
  induction h : L - B generalizing B with
  | zero =>
    have hz : (∑ i ∈ S, (w i - B)) = 0 :=
      Finset.sum_eq_zero fun i hi => Nat.sub_eq_zero_of_le (by have := hw i hi; omega)
    simp [hz]
  | succ k ih =>
    have hnext := ih (B + 1) (fun t hbt htl => ht t (by omega) htl) (by omega)
    let A := S.filter fun i => B + 1 ≤ w i
    have hcount : (B + 1) ^ 2 * A.card ≤ C := ht (B + 1) (by omega) (by omega)
    have hsplit : (∑ i ∈ S, (w i - B)) =
        (∑ i ∈ S, (w i - (B + 1))) + A.card := by
      rw [show A.card = ∑ i ∈ S, (if B + 1 ≤ w i then 1 else 0) by
        simp [A, ← Finset.sum_filter], ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by split <;> omega
    rw [hsplit]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < B + 1 by omega)
    calc
      _ = B * ((B + 1) * (∑ i ∈ S, (w i - (B + 1)))) + B * (B + 1) * A.card := by ring
      _ ≤ B * C + (B + 1) ^ 2 * A.card := by
        exact Nat.add_le_add (Nat.mul_le_mul_left B hnext)
          (Nat.mul_le_mul_right _ (by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)))
      _ ≤ B * C + C := Nat.add_le_add_left hcount _
      _ = _ := by ring

/-- The last shifted start at or below p determines a gap. A local test at
p forces its deficit above the cutoff, even if the supplied witness for
the chain is very far away. -/
theorem locate (a : ℕ → ℕ) (ha : StrictMono a) (he : ∀ k : ℕ, Even (a k))
    (hno : ∀ k r : ℕ, r.Prime → (a k + r).Prime → a (k + 1) + 9 ≤ a k + r)
    (B L p : ℕ) (hstart : a 0 + 9 ≤ p) (hmax : p ≤ L) (hp : p.Prime)
    (hloc : ∀ m : ℕ, 9 ≤ m → m ≤ B + 8 → m ≤ p → Odd m → ¬ m.Prime →
      ∃ s r : ℕ, (p - s).Prime ∧ r.Prime ∧ s + r = m) :
    ∃ k : ℕ, k < L ∧ a k + 9 + B ≤ p ∧
      p < a k + 9 + min (a (k + 1) - a k) (L - a k) := by
  classical
  have hex : ∃ j : ℕ, p < a j + 9 := ⟨p, by have : p ≤ a p := ha.id_le p; omega⟩
  have hright := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by intro hz; rw [hz] at hright; omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  rw [hk, Nat.succ_eq_add_one] at hright
  have hleft : a k + 9 ≤ p := le_of_not_gt (Nat.find_min hex (show k < Nat.find hex by omega))
  have hmiss : ¬ ∃ r : ℕ, r.Prime ∧ (a k + r).Prime ∧ a k + r ≤ p := by
    rintro ⟨r, hr, hpr, hle⟩
    have := hno k r hr hpr
    omega
  obtain ⟨h9, ho, hc⟩ := OMA.R_Erdos17_erdos_17_R1.composite_deficit hp (he k) (by omega) hmiss
  have hkbound : k ≤ a k := ha.id_le k
  refine ⟨k, by omega, ?_, by omega⟩
  by_contra! hsmall
  obtain ⟨s, r, hs, hr, hsr⟩ := hloc (p - a k) h9 (by omega) (by omega) ho hc
  have heq : a k + r = p - s := by omega
  exact hmiss ⟨r, hr, heq.symm ▸ hs, by omega⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos17_erdos_17_R1.H2 := by
  rintro hsum ⟨N, hpack⟩ hlocal a ha he hw
  by_contra! hno
  obtain ⟨n, hn, P, hmany, hP⟩ := hlocal (N + a 0 + 9)
  have hn4 : n ≤ n ^ 4 := Nat.le_self_pow (by decide) n
  let L := 2 * n ^ 4
  let w (i : ℕ) := min (a (i + 1) - a i) (L - a i)
  let I (i : ℕ) := Finset.Ico (a i + 9 + n ^ 2) (a i + 9 + w i)
  have hcover : P ⊆ (Finset.range L).biUnion I := by
    intro p hp
    obtain ⟨hlo, hhi, hprime, htest⟩ := hP p hp
    obtain ⟨i, hi, hl, hr⟩ := locate a ha he hno (n ^ 2) L p (by omega) hhi hprime htest
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, Finset.mem_Ico.mpr ⟨hl, hr⟩⟩
  have hcard : P.card ≤ ∑ i ∈ Finset.range L, (w i - n ^ 2) := by
    refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
    apply Finset.sum_le_sum
    intro i _
    dsimp [I]
    rw [Nat.card_Ico]
    omega
  have htail (t : ℕ) (ht : n ^ 2 < t) (htL : t ≤ L) :
      t ^ 2 * ((Finset.range L).filter fun i => t ≤ w i).card ≤ n ^ 5 := by
    let S := (Finset.range L).filter fun i => t ≤ w i
    have hgap (i : ℕ) (hi : i ∈ S) : a i + t ≤ a (i + 1) ∧ a i + t ≤ L := by
      have h : t ≤ w i := (Finset.mem_filter.mp hi).2
      dsimp [w] at h
      omega
    change t ^ 2 * S.card ≤ n ^ 5
    rw [← Finset.card_image_of_injective S ha.injective]
    apply hpack n (by omega) t ht htL
    · intro d hd
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨r, hr, hpr, _⟩ := hw i
      refine ⟨he i, (hgap i hi).2, ⟨r, hr, hpr⟩, ?_⟩
      intro s hs hps
      have := hno i s hs hps
      have := (hgap i hi).1
      omega
    · intro d hd e he' hde
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he'
      exact (hgap i hi).1.trans (ha.monotone (Nat.succ_le_of_lt (ha.lt_iff_lt.mp hde)))
  have hbound := hsum (Finset.range L) w (n ^ 2) L (n ^ 5)
    (fun i _ => (min_le_right _ _).trans (Nat.sub_le _ _)) htail
  have hlt : n ^ 5 < n ^ 2 * P.card := by
    rw [show n ^ 5 = n ^ 2 * n ^ 3 by ring]
    exact Nat.mul_lt_mul_of_pos_left hmany (pow_pos (by omega) _)
  exact hlt.not_ge ((Nat.mul_le_mul_left _ hcard).trans hbound)

end OMA.R_Erdos17_erdos_17_R1_H2_R2
