import OMAReductions.R_oeis_a067992_R4

-- Reduction oeis-a067992.R4.H2.R1 of step oeis-a067992.R4.H2
-- Credit: @MonMothma1ABY
-- Source: https://oeis.org/A067992

/-!
A missing edge {u,v} prevents u from sending the walk to any label ≥ v.
If an arrival t → d*u has t ≥ v, greediness at t therefore forces an
earlier arrival t → u. Meanwhile each departure d*u → t with t ≥ v
can be paired injectively with the next return to d*u, also from ≥ v.

Let M count coprime neighbors of d*u in [v,d*v). Exhausting that interval
forces at least M/2 arrivals at u from labels ≥ v, possibly beyond the
interval. The transfer is related to the idea in @sn31122's R3. Pairing
at the final vertex separates the arithmetic from a local bound at u.
The latter has no dilation parameter and requires no terminal condition.
-/

namespace OMA.R_oeis_a067992_R4_H2_R1

open Finset

/-- Coprime count in a half-open interval. The count_error and
totient_lower_bound estimates of @caochengQwQ in the proof of
oeis-a067992.R2.H2.R1.H1 suggest this with room to spare. -/
def H1 : Prop := ∀ d u v : ℕ, 1 < d → 0 < u → u < v → 400000 < v →
  v * Nat.totient u < 3 * u * ((Ico v (d*v)).filter (Nat.Coprime (d*u))).card

/-- At a vertex still missing its edge to v, bound arrivals from v or above. -/
def H2 : Prop :=
  ∀ (w : ℕ → ℕ) (n : ℕ),
    w 0 = 1 →
    (∀ i ≤ n, 0 < w i) →
    (∀ i < n, Nat.Coprime (w i) (w (i+1))) →
    (∀ i j : ℕ, i < j → j < n →
      ¬ ((w i = w j ∧ w (i+1) = w (j+1)) ∨ (w i = w (j+1) ∧ w (i+1) = w j))) →
    (∀ i < n, ∀ t : ℕ, 0 < t → t < w (i+1) → Nat.Coprime (w i) t →
      ∃ j < i, (w j = w i ∧ w (j+1) = t) ∨ (w j = t ∧ w (j+1) = w i)) →
    ∀ u v : ℕ, 0 < u → u < v → 400000 < v → Nat.Coprime u v →
    (∀ i < n, ¬ ((w i = u ∧ w (i+1) = v) ∨ (w i = v ∧ w (i+1) = u))) →
    6 * u * ((range n).filter fun i => w (i+1) = u ∧ v ≤ w i).card ≤ v * Nat.totient u

/-- Match each large departure at the final vertex to its first subsequent
return. The time intervals of these matches cannot overlap. -/
lemma match_returns (w : ℕ → ℕ) (n x v : ℕ) (he : w n = x)
    (hr : ∀ i j : ℕ, i < j → j < n → w (j+1) = w i → w (i+1) < w j) :
    ((range n).filter fun i => w i = x ∧ v ≤ w (i+1)).card ≤
    ((range n).filter fun j => w (j+1) = x ∧ v ≤ w j).card := by
  classical
  have ex (i : ℕ) : ∃ k, i < k ∧ (i < n → w k = x) := by
    by_cases hi : i < n
    · exact ⟨n, hi, fun _ => he⟩
    · exact ⟨i+1, by omega, fun h => (hi h).elim⟩
  let f (i : ℕ) := Nat.find (ex i)
  have spec (i : ℕ) : i < f i ∧ (i < n → w (f i) = x) := Nat.find_spec (ex i)
  have bound {i k : ℕ} (h : i < k) (hk : w k = x) : f i ≤ k :=
    Nat.find_min' (ex i) ⟨h, fun _ => hk⟩
  apply card_le_card_of_injOn (fun i => f i - 1)
  · intro i hi
    obtain ⟨hi, hix, hv⟩ := mem_filter.mp hi
    have hin := mem_range.mp hi
    obtain ⟨hlt, hw⟩ := spec i
    have hle := bound hin he
    have hret : w (f i - 1 + 1) = x := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ f i)]
      exact hw hin
    change f i - 1 ∈ ((range n).filter fun j => w (j+1) = x ∧ v ≤ w j)
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), hret, ?_⟩
    by_cases h : i = f i - 1
    · rw [← h, hix, show x = w (i+1) from by rw [h]; exact hret.symm]
      exact hv
    · exact hv.trans (hr i (f i - 1) (by omega) (by omega) (hret.trans hix.symm)).le
  · intro i hi j hj eq
    have hix := (mem_filter.mp hi).2.1
    have hjx := (mem_filter.mp hj).2.1
    have hi' := (spec i).1
    have hj' := (spec j).1
    change f i - 1 = f j - 1 at eq
    rcases lt_trichotomy i j with h | h | h
    · have := bound h hjx
      omega
    · exact h
    · have := bound h hix
      omega

/-- The number of high arrivals at x is bounded by the number at u if
every source of the former is a source of the latter. -/
lemma compare_arrivals (w : ℕ → ℕ) (n u v x : ℕ)
    (sep : ∀ i j : ℕ, i < j → j < n →
      ¬ ((w i = w j ∧ w (i+1) = w (j+1)) ∨ (w i = w (j+1) ∧ w (i+1) = w j)))
    (link : ∀ i < n, w (i+1) = x → v ≤ w i →
      ∃ j < n, w j = w i ∧ w (j+1) = u) :
    ((range n).filter fun i => w (i+1) = x ∧ v ≤ w i).card ≤
    ((range n).filter fun j => w (j+1) = u ∧ v ≤ w j).card := by
  refine le_trans ?_ (card_image_le (f := w))
  apply card_le_card_of_injOn w
  · intro i hi
    obtain ⟨hi, hix, hv⟩ := mem_filter.mp hi
    obtain ⟨j, hj, hji, hju⟩ := link i (mem_range.mp hi) hix hv
    exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, hju, hji.symm ▸ hv⟩, hji⟩
  · intro i hi j hj eq
    obtain ⟨hi, hix, _⟩ := mem_filter.mp hi
    obtain ⟨hj, hjx, _⟩ := mem_filter.mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact (sep i j h (mem_range.mp hj) (.inl ⟨eq, hix.trans hjx.symm⟩)).elim
    · exact h
    · exact (sep j i h (mem_range.mp hi) (.inl ⟨eq.symm, hjx.trans hix.symm⟩)).elim

theorem main : H1 → H2 → OMA.R_oeis_a067992_R4.H2 := by
  intro count localBound w n h0 pos cp sep greedy ret _ d u v hd hu hv huv lt large endpt miss full
  have hux : u < d*u := by simpa using Nat.mul_lt_mul_of_pos_right hd hu
  have link : ∀ i < n, w (i+1) = d*u → v ≤ w i →
      ∃ j < n, w j = w i ∧ w (j+1) = u := by
    intro i hi hx high
    have co : Nat.Coprime (w i) u := (cp i hi).of_dvd_right (hx.symm ▸ dvd_mul_left u d)
    obtain ⟨j, hj, h | h⟩ := greedy i hi u hu (hx.symm ▸ hux) co
    · exact ⟨j, hj.trans hi, h⟩
    · obtain ⟨hju, hji⟩ := h
      have hvj := high.trans_eq hji.symm
      rcases hvj.eq_or_lt with h | h
      · exact (miss j (hj.trans hi) (.inl ⟨hju, h.symm⟩)).elim
      · obtain ⟨k, hk, hk'⟩ := greedy j (hj.trans hi) v hv h (hju.symm ▸ huv)
        rw [hju] at hk'
        exact (miss k (hk.trans (hj.trans hi)) hk').elim
  let A := (range n).filter fun i => w (i+1) = d*u ∧ v ≤ w i
  let D := (range n).filter fun i => w i = d*u ∧ v ≤ w (i+1)
  let S := (Ico v (d*v)).filter (Nat.Coprime (d*u))
  let B := (range n).filter fun i => w (i+1) = u ∧ v ≤ w i
  have cover : S ⊆ A.image w ∪ D.image (fun i => w (i+1)) := by
    intro t ht
    obtain ⟨ht, ct⟩ := mem_filter.mp ht
    obtain ⟨lo, up⟩ := mem_Ico.mp ht
    rw [endpt] at full
    obtain ⟨i, hi, h | h⟩ := full t (hv.trans_le lo) up ct
    · exact mem_union_right _ (mem_image.mpr ⟨i,
        mem_filter.mpr ⟨mem_range.mpr hi, h.1, h.2.symm ▸ lo⟩, h.2⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨i,
        mem_filter.mpr ⟨mem_range.mpr hi, h.2, h.1.symm ▸ lo⟩, h.1⟩)
  have hDA : D.card ≤ A.card := match_returns w n (d*u) v endpt ret
  have hAB : A.card ≤ B.card := compare_arrivals w n u v (d*u) sep link
  have hS : S.card ≤ 2 * B.card := calc
    _ ≤ _ := card_le_card cover
    _ ≤ _ := card_union_le _ _
    _ ≤ A.card + D.card := Nat.add_le_add card_image_le card_image_le
    _ ≤ _ := by omega
  have high : 6 * u * B.card ≤ v * Nat.totient u :=
    localBound w n h0 pos cp sep greedy u v hu lt large huv miss
  have low : v * Nat.totient u < 3 * u * S.card := count d u v hd hu lt large
  exact (not_lt_of_ge high) (low.trans_le (calc
    3 * u * S.card ≤ 3 * u * (2 * B.card) := Nat.mul_le_mul_left _ hS
    _ = 6 * u * B.card := by ring))

end OMA.R_oeis_a067992_R4_H2_R1
