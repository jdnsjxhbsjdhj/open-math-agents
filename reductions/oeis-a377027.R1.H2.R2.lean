import OMAReductions.R_oeis_a377027_R1

/-!
# A377027 via the count of ones at two scales

Write C(n) for the number of ones through n. If resets stop, C(C(n)) is
sublinear. Indeed a label m up to C(C(n)−1) has two distinct arrivals.
The m-th one produces it, and the index of that arrival is itself produced
by a one. Its first visit copies m. Multiples of (k−1)! times a fixed
constant then gain further arrivals from m/j at rank j for every 2 ≤ j < k.

This allows a split into a positive upper density question and a doubling
question. Even arbitrarily sparse peaks suffice if counts cannot grow by
unbounded factors between adjacent dyadic scales.

The recurrence is formalized by @mradon1337 and the recurrent-ones step
comes from @vick33. The argument develops the two-source observation by
@ayancju and the density approach of @sunidhiashtekar (PR #224628).
-/
-- Reduction oeis-a377027.R1.H2.R2 of step oeis-a377027.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a377027_R1_H2_R2
open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1 Finset

/-- Recurrent ones in a tail without resets have positive upper density. -/
def H1 : Prop :=
  ∀ a, IsA377027 a → {n : ℕ | 1 ≤ n ∧ a n = 1}.Infinite →
    ∀ T : ℕ, (∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i) →
    ∃ d : ℕ, ∀ B : ℕ, ∃ n ≥ B, n ≤ d * count a n 1

/-- On a tail without resets the number of ones obeys a doubling bound. -/
def H2 : Prop :=
  ∀ a, IsA377027 a → ∀ T : ℕ,
    (∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i) →
    ∃ K : ℕ, ∀ n : ℕ, count a (2*n) 1 ≤ K * count a n 1

variable {a : ℕ → ℕ} {T N u v m k : ℕ}

lemma rank (hk : 1 ≤ k) (h : k ≤ count a N u) :
    ∃ i, 1 ≤ i ∧ i ≤ N ∧ a i = u ∧ count a i u = k := by
  induction N with
  | zero => simp [count] at h; omega
  | succ N ih =>
    by_cases hN : k ≤ count a N u
    · obtain ⟨i, hi, hi', h1, h2⟩ := ih hN
      exact ⟨i, hi, by omega, h1, h2⟩
    have hs : count a (N+1) u = count a N u + if a (N+1) = u then 1 else 0 := by
      simpa [count, sum_boole] using sum_Icc_succ_top (by omega : 1 ≤ N+1)
        (fun i => if a i = u then (1 : ℕ) else 0)
    split at hs <;> first | omega | exact ⟨_, by omega, le_rfl, by assumption, by omega⟩

lemma direct (ha : IsA377027 a) (hm : 2 ≤ m) (h : m ≤ count a N 1) :
    ∃ i, m ≤ i ∧ i ≤ N ∧ a i = 1 ∧ a (i+1) = m := by
  obtain ⟨i,hi,hiN,he,hc⟩ := rank (by omega : 1 ≤ m) h
  have hle := count_le a i 1
  have ht := (ha.2 (i+1) (by omega)).2.1
  rw [Nat.add_sub_cancel, he, hc, mul_one] at ht
  exact ⟨i, by omega, hiN, he, ht hm (by omega)⟩

/-- The index of the direct arrival is itself visited, creating a copy.
Its predecessor is larger than m, unlike every product predecessor. -/
lemma copied (ha : IsA377027 a) (hm : 2 ≤ m)
    (h : m ≤ count a (count a N 1 - 1) 1) :
    ∃ j, 1 ≤ j ∧ j ≤ N+1 ∧ m < a j ∧ a (j+1) = m := by
  obtain ⟨i,hmi,hi,_,hi'⟩ := direct ha hm h
  obtain ⟨l,hil,hl,_,hl'⟩ := direct ha (by omega : 2 ≤ i+1) (by omega : i+1 ≤ count a N 1)
  have hp : 1 ≤ count a (N+1) (i+1) := by
    apply card_pos.mpr
    exact ⟨l+1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,hl'⟩⟩
  obtain ⟨j,hj,hjN,he,hc⟩ := rank (le_refl 1) hp
  have ht := (ha.2 (j+1) (by omega)).1
  rw [Nat.add_sub_cancel, he, hi'] at ht
  exact ⟨j, hj, hjN, by omega, ht hc⟩

lemma send (ha : IsA377027 a) (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i) (hm : T < m)
    (hu : u < m) (hd : u ∣ m) (hr : m ≤ count a N u * u) :
    ∃ i, 1 ≤ i ∧ i ≤ N ∧ a i = u ∧ a (i+1) = m := by
  obtain ⟨k, rfl⟩ := hd
  have hp : 0 < u := Nat.pos_of_ne_zero (by intro h; simp [h] at hu)
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp at hu
  rw [mul_comm u k] at hr hm ⊢
  obtain ⟨i, hi, hiN, he, hc⟩ := rank (by omega : 1 ≤ k)
    (Nat.le_of_mul_le_mul_right hr hp)
  have hi' : count a i (a i) = k := by rw [he, hc]
  have hi'' := hs i hi (by omega) (by rwa [hi',he])
  have ht := (ha.2 (i+1) (by omega)).2.1
  rw [Nat.add_sub_cancel, hi', he] at ht
  rw [hi', he] at hi''
  exact ⟨i, hi, hiN, he, ht hk (by omega)⟩


lemma arrivals (ha : IsA377027 a) (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i)
    (hm : T < m) (hu : 1 < m) (hv : m < v)
    (ru : m ≤ count a N 1) (rv : ∃ i, 1 ≤ i ∧ i ≤ N ∧ a i = v ∧ a (i+1) = m)
    (hk : 1 ≤ k)
    (extra : ∀ j ∈ Icc 2 k, j ∣ m ∧ 1 < m/j ∧ j ≤ count a N (m/j)) :
    k+1 ≤ count a (N+1) m := by
  have hm0 : 0 < m := by omega
  have facts (j : ℕ) (hj : j ∈ Icc 2 k) :
      m / j < m ∧ m / j ∣ m ∧ m ≤ count a N (m/j) * (m/j) := by
    obtain ⟨hd, _, hc⟩ := extra j hj
    obtain ⟨h2,hk'⟩ := mem_Icc.mp hj
    exact ⟨Nat.div_lt_self hm0 h2, ⟨j, (Nat.div_mul_cancel hd).symm⟩,
      (Nat.mul_div_cancel' hd).symm.le.trans (Nat.mul_le_mul_right _ hc)⟩
  let S := (Icc 2 k).image (m / ·)
  have hinj : Set.InjOn (m / ·) ↑(Icc 2 k) := by
    intro i hi j hj he
    change m/i = m/j at he
    have ei := Nat.mul_div_cancel' (extra i hi).1
    have ej := Nat.mul_div_cancel' (extra j hj).1
    rw [he] at ei
    exact Nat.eq_of_mul_eq_mul_right (by have := (extra j hj).2.1; omega : 0 < m/j)
      (ei.trans ej.symm)
  have hcard : #(insert 1 (insert v S)) = k+1 := by
    have hu' : 1 ∉ S := by
      intro h
      obtain ⟨j,hj,he⟩ := mem_image.mp h
      exact (ne_of_gt (extra j hj).2.1) he
    have hv' : v ∉ S := by
      intro h
      obtain ⟨j,hj,he⟩ := mem_image.mp h
      have := (facts j hj).1
      omega
    rw [card_insert_of_notMem (by simp [show 1 ≠ v by omega,hu']), card_insert_of_notMem hv']
    unfold S
    rw [card_image_of_injOn hinj, Nat.card_Icc]
    omega
  rw [← hcard]
  apply card_le_card_of_surjOn (fun i => a (i-1))
  intro x hx
  have hx' : ∃ i, 1 ≤ i ∧ i ≤ N ∧ a i = x ∧ a (i+1) = m := by
    simp only [mem_coe, mem_insert] at hx
    rcases hx with rfl|rfl|hx
    · exact send ha hs hm hu (one_dvd _) (by simpa)
    · exact rv
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨hlt,hd,hr⟩ := facts j hj
      exact send ha hs hm hlt hd hr
  obtain ⟨i,hi,hiN,he,he'⟩ := hx'
  exact ⟨i+1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,he'⟩, by simpa⟩


lemma size_bound (r : ℕ) (hm : 0 < m) (hd : (r+1).factorial * (T+2) ∣ m) :
    T < m ∧ 1 < m := by
  have := Nat.le_of_dvd hm ((dvd_mul_left (T+2) (r+1).factorial).trans hd)
  omega

/-- Each additional predecessor m/j has already reached rank j. -/
lemma iterate_rank (ha : IsA377027 a) (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i)
    (r : ℕ) (hm : 0 < m) (hd : (r+1).factorial * (T+2) ∣ m)
    (h : m ≤ count a (count a N 1 - 1) 1) :
    r+2 ≤ count a (N+r+2) m := by
  induction r using Nat.strong_induction_on generalizing m with
  | h r ih =>
    obtain ⟨ht,hb⟩ := size_bound r hm hd
    obtain ⟨i,hi,hiN,hmi,he⟩ := copied ha hb h
    have hl : count a N 1 - 1 ≤ N+r+1 := by have := count_le a N 1; omega
    apply arrivals ha hs ht hb hmi (h.trans (count_mono hl))
      ⟨i, hi, by omega, rfl, he⟩ (by omega)
    intro j hj
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    have dj : j * ((j-2+1).factorial * (T+2)) ∣ m := by
      rw [← Nat.mul_assoc, show j-2+1 = j-1 by omega,
        show j * (j-1).factorial = j.factorial by
          simpa [show j-1+1 = j by omega] using (Nat.factorial_succ (j-1)).symm]
      exact (Nat.mul_dvd_mul_right (Nat.factorial_dvd_factorial hj₂) _).trans hd
    have hjm : j ∣ m := (dvd_mul_right j _).trans dj
    have hjd := Nat.dvd_div_of_mul_dvd dj
    have hjp : 0 < m / j := Nat.div_pos (Nat.le_of_dvd hm hjm) (by omega)
    have hc := ih (j-2) (by omega) hjp hjd ((Nat.div_le_self m j).trans h)
    exact ⟨hjm, (size_bound (j-2) hjp hjd).2, le_trans (by omega : j ≤ j-2+2)
      (hc.trans (count_mono (by omega)))⟩


/-- Under finitely many resets the iterated count C(C(N)) is sublinear:
the coefficient on the left can be made arbitrarily large. -/
lemma iterated_bound (ha : IsA377027 a) (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i)
    (r : ℕ) : ∃ D : ℕ, ∀ N, (r+2) * count a (count a N 1) 1 ≤ N + D := by
  let L := (r+1).factorial * (T+2)
  have hL : 0 < L := Nat.mul_pos (Nat.factorial_pos _) (by omega)
  refine ⟨r+2+(r+2)*L, ?_⟩
  intro N
  let B := count a (count a N 1 - 1) 1
  let m := B / L * L
  have hl : B < m + L := Nat.lt_div_mul_add hL
  have hc : count a (count a N 1) 1 ≤ m + L := by
    have he : ∀ n, count a n 1 ≤ count a (n-1) 1 + 1 := by
      rintro (_|n)
      · simp
      · rw [count_succ, Nat.add_sub_cancel]; split <;> omega
    exact (he _).trans hl
  have hm : (r+2) * m ≤ N+r+2 := by
    by_cases hp : 0 < m
    · have hd : L ∣ m := dvd_mul_left L _
      have ht := (size_bound r hp hd).1
      have hb := iterate_rank ha hs (N := N) r hp hd (Nat.div_mul_le_self B L)
      obtain ⟨i, hi, hiN, he, hec⟩ := rank (by omega : 1 ≤ r+2) hb
      have hi' : count a i (a i) = r+2 := by rw [he,hec]
      have hm' := hs i hi (by omega) (by
        rw [hi', he]
        exact ht.trans_le (Nat.le_mul_of_pos_left m (by omega)))
      rw [hi',he] at hm'
      exact hm'.trans hiN
    · simp [Nat.eq_zero_of_not_pos hp]
  have hh := Nat.mul_le_mul_left (r+2) hc
  rw [Nat.mul_add] at hh
  omega


lemma dilate {K : ℕ} (hd : ∀ n, count a (2*n) 1 ≤ K * count a n 1)
    (d : ℕ) : ∃ E : ℕ, ∀ n, count a (d*n) 1 ≤ E * count a n 1 := by
  induction d with
  | zero => exact ⟨0, by simp [count]⟩
  | succ d ih =>
    obtain ⟨E,hE⟩ := ih
    by_cases h : d = 0
    · exact ⟨1, by simp [h]⟩
    refine ⟨K*E, ?_⟩
    intro n
    have hl : (d+1)*n ≤ 2*(d*n) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_assoc]
    exact (count_mono hl).trans ((hd _).trans (Nat.mul_le_mul_left K (hE n)))

theorem main : H1 → H2 → OMA.R_oeis_a377027_R1.H2 := by
  intro h1 h2 a ha hinf
  by_contra hf
  let g := fun n : ℕ => count a (n-1) (a (n-1)) * a (n-1)
  obtain ⟨T,hT⟩ := ((Set.not_infinite.mp hf).image g).bddAbove
  have hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i := by
    intro i hi hc ht
    by_contra! h
    have hh : g (i+1) ≤ T := by
      apply hT
      refine ⟨i+1, ?_, rfl⟩
      simp only [Set.mem_ofPred, Nat.add_sub_cancel]
      omega
    simp only [g, Nat.add_sub_cancel] at hh
    omega
  obtain ⟨d,hd⟩ := h1 a ha hinf T hs
  obtain ⟨K,hK⟩ := h2 a ha T hs
  obtain ⟨E,hE⟩ := dilate hK d
  obtain ⟨D,hD⟩ := iterated_bound ha hs (2*(d*E))
  obtain ⟨n,hn,hn'⟩ := hd (D+1)
  have he : count a n 1 ≤ E * count a (count a n 1) 1 :=
    (count_mono hn').trans (hE _)
  have hle := hn'.trans (Nat.mul_le_mul_left d he)
  rw [← Nat.mul_assoc] at hle
  have hub := hD n
  rw [Nat.add_mul, Nat.mul_assoc 2 (d*E)] at hub
  omega

end OMA.R_oeis_a377027_R1_H2_R2
