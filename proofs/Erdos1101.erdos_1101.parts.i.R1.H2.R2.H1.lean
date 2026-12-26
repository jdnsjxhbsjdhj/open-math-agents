import OMAReductions.R_Erdos1101_erdos_1101_parts_i_R1_H2_R2

-- Credit: @winsid96

/-! # Finding comparable moduli for Erdős 1101, part i

Look at consecutive jumps by a factor of e^4 between the prescribed
endpoints. Growth faster than e^(8m) at every jump contradicts the
polynomial bound at the last one. Sieve this block by least prime
factor, then use the pigeonhole principle on its dyadic intervals.
-/

namespace DyadicPool

open Finset Filter

/-- Comparing the endpoint with the geometric progression forces a slow jump. -/
lemma slow_jump {u : ℕ → ℕ} {x q r N : ℕ} (hq : 1 ≤ q)
    (h0 : 1 < u x) (hend : u (q ^ N * x) ≤ r ^ N) :
    ∃ t, x ≤ t ∧ t ≤ q ^ N * x ∧ u (q * t) ≤ r * u t := by
  by_contra! h
  have fast (n : ℕ) (hn : n ≤ N) : r ^ n < u (q ^ n * x) := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have hn' : n ≤ N := by omega
      have hlo : x ≤ q ^ n * x := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hq)
      have hhi := Nat.mul_le_mul_right x (Nat.pow_le_pow_right hq hn')
      rw [pow_succ', pow_succ', mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left r (ih hn').le) (h _ hlo hhi)
  exact (fast N le_rfl).not_ge hend

lemma find_scale {u : ℕ → ℕ} {e m b : ℕ}
    (he : 1 ≤ e) (hu : ∀ i, 1 < u i)
    (hend : u ((e ^ (32 * m)) ^ (2 * b)) ≤ ((e ^ (32 * m)) ^ (2 * b)) ^ m) :
    ∃ t, (e ^ (32 * m)) ^ b ≤ t ∧ t ≤ (e ^ (32 * m)) ^ (2 * b) ∧
      u (e ^ 4 * t) ≤ e ^ (8 * m) * u t := by
  have hx : (e ^ 4) ^ (8 * m * b) * (e ^ (32 * m)) ^ b = (e ^ (32 * m)) ^ (2 * b) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
    congr 1
    ring
  have hy : ((e ^ (32 * m)) ^ (2 * b)) ^ m = (e ^ (8 * m)) ^ (8 * m * b) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    ring
  have hz : u ((e ^ 4) ^ (8 * m * b) * (e ^ (32 * m)) ^ b) ≤
      (e ^ (8 * m)) ^ (8 * m * b) := by
    rw [hx, ← hy]
    exact hend
  simpa only [hx] using slow_jump (Nat.one_le_pow 4 e he) (hu _) hz

lemma factor_injective {u : ℕ → ℕ} (hu : ∀ i, 1 < u i)
    (hc : ∀ i j, i ≠ j → Nat.Coprime (u i) (u j)) :
    Function.Injective (fun i => (u i).minFac) := by
  intro i j hij
  by_contra hne
  change (u i).minFac = (u j).minFac at hij
  have hd : (u i).minFac ∣ u j := hij.symm ▸ Nat.minFac_dvd (u j)
  exact (Nat.minFac_prime (hu i).ne').ne_one
    (Nat.eq_one_of_dvd_coprimes (hc i j hne) (Nat.minFac_dvd _) hd)

/-- At most t indices can be lost to small factors, even on an arbitrary finite set. -/
lemma sift_card {u : ℕ → ℕ} (hu : ∀ i, 1 < u i)
    (hc : ∀ i j, i ≠ j → Nat.Coprime (u i) (u j)) (s : Finset ℕ) (t : ℕ) :
    s.card ≤ (s.filter fun i => t ≤ (u i).minFac).card + t := by
  have hbad : (s.filter fun i => ¬t ≤ (u i).minFac).card ≤ (range t).card := by
    apply card_le_card_of_injOn (fun i => (u i).minFac) _ (factor_injective hu hc).injOn
    intro i hi
    exact mem_range.mpr (lt_of_not_ge (mem_filter.mp hi).2)
  rw [card_range] at hbad
  have h := card_filter_add_card_filter_not (s := s) (fun i => t ≤ (u i).minFac)
  omega

lemma budget {e a m k : ℕ} (ha : a ≤ e) (he : 8 * m * k + (1 + k) ≤ e) (t : ℕ) :
    8 * m * a * (e * (k * t)) + t + k * t ≤ e ^ 4 * t := by
  have h1 : 1 ≤ e := by omega
  have h2 : 1 ≤ e ^ 2 := Nat.one_le_pow _ _ h1
  calc
    _ = ((8 * m * k) * (a * e) + (1 + k) * 1) * t := by ring
    _ ≤ ((8 * m * k) * e ^ 2 + (1 + k) * e ^ 2) * t := by
      exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _
        (by rw [pow_two]; exact Nat.mul_le_mul_right e ha)) (Nat.mul_le_mul_left _ h2))
    _ = (8 * m * k + (1 + k)) * e ^ 2 * t := by rw [← add_mul]
    _ ≤ e * e ^ 2 * t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)
    _ = e ^ 3 * t := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h1 (by decide))

/-- Adjacent closed intervals may share an endpoint. A choice of one bin suffices. -/
lemma dyadic_cover {x y N : ℕ} (hN : 1 ≤ N) (hlo : x ≤ y) (hhi : y ≤ 2 ^ N * x) :
    ∃ j < N, 2 ^ j * x ≤ y ∧ y ≤ 2 * (2 ^ j * x) := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases h : 2 ^ n * x ≤ y
    · exact ⟨n, by omega, h, by simpa only [pow_succ', mul_assoc] using hhi⟩
    have hn : 1 ≤ n := by
      by_contra! hn
      have hn' : n = 0 := by omega
      subst n
      simp [hlo] at h
    obtain ⟨j,hj,h1,h2⟩ := ih hn (le_of_not_ge h)
    exact ⟨j, by omega, h1, h2⟩

lemma select_bin {u : ℕ → ℕ} {s : Finset ℕ} {x N M : ℕ} (hN : 1 ≤ N)
    (hs : N * M ≤ s.card) (hb : ∀ i ∈ s, x ≤ u i ∧ u i ≤ 2 ^ N * x) :
    ∃ j < N, ∃ f : Fin M ↪ ℕ, ∀ i, f i ∈ s ∧
      2 ^ j * x ≤ u (f i) ∧ u (f i) ≤ 2 * (2 ^ j * x) := by
  have h (i : ℕ) (hi : i ∈ s) := dyadic_cover hN (hb i hi).1 (hb i hi).2
  choose! g hg hbounds using h
  obtain ⟨j, hj, hcard⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := g) (s := s) (t := range N) (n := M) (fun i hi => mem_range.mpr (hg i hi))
    ⟨0, mem_range.mpr hN⟩ (by simpa using hs)
  obtain ⟨r, hr, hrM⟩ := exists_subset_card_eq hcard
  refine ⟨j, mem_range.mp hj, (r.orderEmbOfFin hrM).toEmbedding, ?_⟩
  intro i
  obtain ⟨hi, heq⟩ := mem_filter.mp (hr (orderEmbOfFin_mem r hrM i))
  exact ⟨hi, heq ▸ hbounds _ hi⟩

/-- The endpoint bound and coprimality suffice on this finite block. -/
lemma extract {u : ℕ → ℕ} (hmono : StrictMono u) (hu : ∀ i, 1 < u i)
    (hc : ∀ i j, i ≠ j → Nat.Coprime (u i) (u j))
    {m k a t e : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (ha : 1 ≤ a)
    (he : e = 2 ^ a) (hlarge : 8 * m * k + (1 + k) ≤ e)
    (hslow : u (e ^ 4 * t) ≤ e ^ (8 * m) * u t) :
    ∃ A : ℕ, 1 ≤ A ∧ (2 * A) ^ 4 ≤ e ^ (32 * m) * (u t) ^ 4 ∧
      ∃ f : Fin (e * (k * t)) ↪ ℕ, ∀ i, k * t ≤ f i ∧
        t ≤ (u (f i)).minFac ∧ A ≤ u (f i) ∧ u (f i) ≤ 2 * A := by
  let s := (Ico (k * t) (e ^ 4 * t)).filter fun i => t ≤ (u i).minFac
  let N := 8 * m * a
  have hN : 1 ≤ N := by unfold N; exact Nat.succ_le_of_lt (by positivity)
  have hpow : 2 ^ N = e ^ (8 * m) := by
    rw [he, ← pow_mul, mul_comm a]
  have hsize : N * (e * (k * t)) ≤ s.card := by
    have hcard := sift_card hu hc (Ico (k * t) (e ^ 4 * t)) t
    rw [Nat.card_Ico] at hcard
    change e ^ 4 * t - k * t ≤ s.card + t at hcard
    have hle : a ≤ e := he.symm ▸ Nat.lt_two_pow_self.le
    have hbudget := budget hle hlarge t
    unfold N
    omega
  have hbounds (i : ℕ) (hi : i ∈ s) : u t ≤ u i ∧ u i ≤ 2 ^ N * u t := by
    obtain ⟨hi1, hi2⟩ := mem_Ico.mp (mem_filter.mp hi).1
    rw [hpow]
    exact ⟨hmono.monotone ((Nat.le_mul_of_pos_left t hk).trans hi1),
      (hmono.monotone hi2.le).trans hslow⟩
  obtain ⟨j, hj, f, hf⟩ := select_bin hN hsize hbounds
  refine ⟨2 ^ j * u t, Nat.mul_pos (by positivity) (hu t).le, ?_, f, ?_⟩
  · have hcap : 2 * (2 ^ j * u t) ≤ e ^ (8 * m) * u t := by
      rw [← mul_assoc, ← pow_succ', ← hpow]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)
    refine (Nat.pow_le_pow_left hcap 4).trans_eq ?_
    rw [mul_pow, ← pow_mul, show 8 * m * 4 = 32 * m by ring]
  · intro i
    obtain ⟨hi, hpair⟩ := hf i
    obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
    exact ⟨(mem_Ico.mp hi1).1, hi2, hpair⟩

end DyadicPool

open Filter

theorem OMA.solution : OMA.R_Erdos1101_erdos_1101_parts_i_R1_H2_R2.H1 := by
  intro u hmono hu hc m hm hbound k b W hk hb
  obtain ⟨B, hB⟩ := eventually_atTop.1 hbound
  let a := W + B + (8 * m * k + (1 + k))
  let e := 2 ^ a
  have hae : a < e := Nat.lt_two_pow_self
  have ha : 1 ≤ a := by unfold a; omega
  have he : 1 ≤ e := by omega
  have hlarge : 8 * m * k + (1 + k) ≤ e := by unfold a at hae; omega
  have hW : W ≤ e := by unfold a at hae; omega
  have hend : B ≤ (e ^ (32 * m)) ^ (2 * b) := by
    have hBe : B ≤ e := by unfold a at hae; omega
    exact hBe.trans ((Nat.le_self_pow (by omega : 32 * m ≠ 0) e).trans
      (Nat.le_self_pow (by omega : 2 * b ≠ 0) _))
  obtain ⟨t, hlo, hhi, hslow⟩ := DyadicPool.find_scale he hu (hB _ hend)
  obtain ⟨A, hA, hcap, hf⟩ := DyadicPool.extract hmono hu hc (by omega : 1 ≤ m)
    hk ha rfl hlarge hslow
  exact ⟨e, t, A, hW, hA, hlo, hhi, hcap, hf⟩
