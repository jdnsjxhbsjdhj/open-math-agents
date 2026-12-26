import OMAReductions.R_oeis_a292114_R1

-- Reduction oeis-a292114.R1.H1.R1 of step oeis-a292114.R1.H1
-- Credit: @MonMothma1ABY

/-!
First crossings for the sigma-minus-one iteration. For starts in [2, 2^x), let h be the
largest finite hitting time (or zero). Use every integral threshold below h.
The two open inputs concern the existence of one long terminating orbit and
the second moment of how many thresholds first occur in the same block.
Normalizing by min x h avoids assuming a particular growth law for h.
The first input is also proved necessary. No universal termination is used.
-/

namespace OMA.R_oeis_a292114_R1_H1_R1

open OMA.S_oeis_a292114 Filter Finset Function
open scoped Classical Topology

/-- A witness within exponential search volume for each large lifetime. -/
def H1 : Prop :=
  ∃ A : ℕ, 0 < A ∧ ∀ᶠ m : ℕ in atTop, ∃ n ∈ Ico 2 (2^(A*m)),
    ¬ ((step^[m]) n).Prime ∧ ∃ k : ℕ, ((step^[k]) n).Prime

/-- G restricts to terminating trajectories with a fresh vertex at depth t.
R is the first block containing such a trajectory. Count ordered pairs,
including the diagonal. The bound is automatic when h = 0. -/
def H2 : Prop :=
  let G := fun t n : ℕ =>
    2 ≤ n ∧ ¬ ((step^[t]) n).Prime ∧ (∃ k : ℕ, ((step^[k]) n).Prime) ∧
    ∀ y : ℕ, 2 ≤ y → y < n → ∀ u : ℕ, t ≤ u → (step^[u]) y ≠ (step^[t]) n
  let R := fun j t : ℕ =>
    (∃ n ∈ Ico (2^j) (2^(j+1)), G t n) ∧ ∀ y ∈ Ico 2 (2^j), ¬ G t y
  ∃ B : ℕ, ∀ᶠ x : ℕ in atTop,
    let h := (Ico 2 (2^x)).sup fun n => (hittingTime n).toNat
    min x h * (((range h) ×ˢ (range h)).filter fun p =>
      ∃ j : ℕ, R j p.1 ∧ R j p.2).card ≤ B * h^2

lemma primeStep {p : ℕ} (hp : p.Prime) : step p = p := by
  have h : 1 ∉ ({p} : Finset ℕ) := by simpa only [mem_singleton] using hp.ne_one.symm
  rw [step, hp.divisors, sum_insert h, sum_singleton]
  omega

lemma long_iff (n t : ℕ) :
    (¬ ((step^[t]) n).Prime ∧ ∃ k : ℕ, ((step^[k]) n).Prime) ↔ (t:ℤ) < hittingTime n := by
  by_cases hh : ∃ k : ℕ, ((step^[k]) n).Prime
  · rw [hittingTime, dif_pos hh]
    constructor
    · rintro ⟨hne, _⟩
      by_contra! hle
      have early : Nat.find hh ≤ t := by exact_mod_cast hle
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' early
      apply hne
      rw [hr, iterate_add_apply, iterate_fixed (primeStep (Nat.find_spec hh))]
      exact Nat.find_spec hh
    · intro hlt
      exact ⟨Nat.find_min hh (by exact_mod_cast hlt), hh⟩
  · rw [hittingTime, dif_neg hh]
    exact ⟨fun h => (hh h.2).elim, fun h => by omega⟩

lemma noMerge (n t : ℕ) (hi : (t:ℤ) < hittingTime n)
    (early : ∀ k : ℕ, 2 ≤ k → k < n → hittingTime k ≤ (t:ℤ)) :
    ∀ y : ℕ, 2 ≤ y → y < n → ∀ u : ℕ, t ≤ u → (step^[u]) y ≠ (step^[t]) n := by
  intro y hy hyn u htu eq
  obtain ⟨hne, k, hk⟩ := (long_iff n t).mpr hi
  have later : (u:ℤ) < hittingTime y := by
    apply (long_iff y u).mp
    refine ⟨by rw [eq]; exact hne, k + u, ?_⟩
    rw [iterate_add_apply, eq, ← iterate_add_apply, Nat.add_comm k t,
      iterate_add_apply, iterate_fixed (primeStep hk)]
    exact hk
  have := early y hy hyn
  omega

lemma pairBound (m : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ i ∈ range m, f i ∈ S) :
    m^2 ≤ S.card * (((range m) ×ˢ (range m)).filter fun p => f p.1 = f p.2).card := by
  let F := fun j => (range m).filter fun i => f i = j
  let T := ((range m) ×ˢ (range m)).filter fun p => f p.1 = f p.2
  have hmap : (range m : Set ℕ).MapsTo f S := fun i hi => hf i hi
  have hsum : (∑ j ∈ S, (F j).card) = m :=
    (card_eq_sum_card_fiberwise hmap).symm.trans (card_range m)
  have hpair : (T : Set (ℕ × ℕ)).MapsTo (fun p => f p.1) S :=
    fun p hp => hf p.1 (mem_product.mp (mem_filter.mp hp).1).1
  have hsq : (∑ j ∈ S, (F j).card ^ 2) = T.card := by
    rw [card_eq_sum_card_fiberwise hpair]
    refine sum_congr rfl fun j _ => ?_
    rw [sq, ← card_product]
    apply congrArg Finset.card
    ext p
    simp only [F, T, mem_product, mem_filter]
    grind
  have h := sq_sum_le_card_mul_sum_sq (s := S) (f := fun j => (F j).card)
  rw [hsum, hsq, Nat.cast_id] at h
  exact h

lemma allScales (P : ℕ → Prop) [DecidablePred P] (A B : ℕ) (ha : 0 < A)
    (h : ∀ᶠ m : ℕ in atTop, m ≤ B * ((Ico 1 (A*m)).filter P).card) :
    ∃ C : ℕ, ∀ᶠ x : ℕ in atTop, x ≤ C * ((Ico 1 x).filter P).card := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨2 * A * B, ?_⟩
  filter_upwards [eventually_ge_atTop ((N+1)*A)] with x hx
  have hm : N+1 ≤ x/A := (Nat.le_div_iff_mul_le ha).2 hx
  have lo : A * (x/A) ≤ x := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le ha).1 le_rfl
  have hi : x < (x/A + 1) * A := by
    by_contra! bad
    exact Nat.not_succ_le_self _ ((Nat.le_div_iff_mul_le ha).2 bad)
  have sub : (Ico 1 (A * (x/A))).filter P ⊆ (Ico 1 x).filter P := by
    intro i hmem
    obtain ⟨hi', hp⟩ := mem_filter.mp hmem
    obtain ⟨hl, hu⟩ := mem_Ico.mp hi'
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hl, hu.trans_le lo⟩, hp⟩
  have bound : x/A ≤ B * ((Ico 1 x).filter P).card :=
    (hN (x/A) (by omega)).trans (Nat.mul_le_mul_left B (card_le_card sub))
  calc
    x ≤ (x/A + 1) * A := hi.le
    _ ≤ (2 * (B * ((Ico 1 x).filter P).card)) * A :=
      Nat.mul_le_mul_right A (by omega)
    _ = 2 * A * B * ((Ico 1 x).filter P).card := by ring

/-- The exclusion can already be applied at every earlier depth. In
particular at s = 1 it rules out a previous occurrence of the same
divisor sum, without computing the remainder of either trajectory. -/
lemma freshPrefix (n t : ℕ) (hi : (t:ℤ) < hittingTime n)
    (early : ∀ k : ℕ, 2 ≤ k → k < n → hittingTime k ≤ (t:ℤ))
    (s : ℕ) (hs : s ≤ t) (y : ℕ) (hy : 2 ≤ y) (hyn : y < n)
    (u : ℕ) (hu : s ≤ u) : (step^[u]) y ≠ (step^[s]) n := by
  intro he
  apply noMerge n t hi early y hy hyn (t - s + u) (by omega)
  rw [iterate_add_apply, he, ← iterate_add_apply, Nat.sub_add_cancel hs]

/-- A least crossing gives an improving block. Even a later arrival of
a smaller start at the chosen vertex would contradict minimality. -/
lemma firstBlock (x t : ℕ)
    (ht : t < (Ico 2 (2^x)).sup fun n => (hittingTime n).toNat) :
    let G := fun t n : ℕ =>
      2 ≤ n ∧ ¬ ((step^[t]) n).Prime ∧ (∃ k : ℕ, ((step^[k]) n).Prime) ∧
      ∀ y : ℕ, 2 ≤ y → y < n → ∀ u : ℕ, t ≤ u → (step^[u]) y ≠ (step^[t]) n
    let R := fun j t : ℕ =>
      (∃ n ∈ Ico (2^j) (2^(j+1)), G t n) ∧ ∀ y ∈ Ico 2 (2^j), ¬ G t y
    let P := fun j : ℕ =>
      ∃ n ∈ Ico (2^j) (2^(j+1)), 0 ≤ hittingTime n ∧
        ∀ k ∈ Ico 2 (2^j), hittingTime k < hittingTime n
    ∃ j : ℕ, j ∈ Ico 1 x ∧ P j ∧ R j t := by
  intro G R P
  obtain ⟨a, ha, ha'⟩ := Finset.lt_sup_iff.mp ht
  obtain ⟨ha2, hax⟩ := mem_Ico.mp ha
  have ex : ∃ n : ℕ, 2 ≤ n ∧ (t:ℤ) < hittingTime n :=
    ⟨a, ha2, by omega⟩
  let n := Nat.find ex
  have hn : 2 ≤ n ∧ (t:ℤ) < hittingTime n := Nat.find_spec ex
  have hnx : n < 2^x := lt_of_le_of_lt (Nat.find_min' ex ⟨ha2, by omega⟩) hax
  have early : ∀ k : ℕ, 2 ≤ k → k < n → hittingTime k ≤ (t:ℤ) := by
    intro k hk hkn
    exact le_of_not_gt fun h => Nat.find_min ex hkn ⟨hk, h⟩
  let j := Nat.log 2 n
  have hj : 1 ≤ j := Nat.le_log_of_pow_le (by decide) (by simpa using hn.1)
  have hjx : j < x := Nat.log_lt_of_lt_pow (by omega) hnx
  have left : 2^j ≤ n := Nat.pow_log_le_self 2 (by omega)
  have block : n ∈ Ico (2^j) (2^(j+1)) :=
    mem_Ico.mpr ⟨left, Nat.lt_pow_succ_log_self (by decide) n⟩
  have before : ∀ y ∈ Ico 2 (2^j), hittingTime y ≤ (t:ℤ) := by
    intro y hy
    obtain ⟨hy2, hyj⟩ := mem_Ico.mp hy
    exact early y hy2 (hyj.trans_le left)
  refine ⟨j, mem_Ico.mpr ⟨hj, hjx⟩, ⟨n, block, by omega,
    fun k hk => lt_of_le_of_lt (before k hk) hn.2⟩, ?_, ?_⟩
  · have hit := (long_iff n t).mpr hn.2
    exact ⟨n, block, hn.1, hit.1, hit.2, freshPrefix n t hn.2 early t le_rfl⟩
  · intro y hy gy
    exact (before y hy).not_gt ((long_iff y t).mp ⟨gy.2.1, gy.2.2.1⟩)

/-- Each improving block needs a different nonnegative score. This
gives the converse growth bound independently of the second moment. -/
lemma capacity (x : ℕ) :
    let P := fun j : ℕ =>
      ∃ n ∈ Ico (2^j) (2^(j+1)), 0 ≤ hittingTime n ∧
        ∀ k ∈ Ico 2 (2^j), hittingTime k < hittingTime n
    ((Ico 1 x).filter P).card ≤ ((Ico 2 (2^x)).sup fun n => (hittingTime n).toNat) + 1 := by
  intro P
  let S := @Finset.filter ℕ P (fun j => Classical.propDecidable (P j)) (Ico 1 x)
  let h := (Ico 2 (2^x)).sup fun n => (hittingTime n).toNat
  have data : ∀ j ∈ S, ∃ n ∈ Ico (2^j) (2^(j+1)), 0 ≤ hittingTime n ∧
      ∀ k ∈ Ico 2 (2^j), hittingTime k < hittingTime n := by
    intro j hj
    simp only [S, mem_filter] at hj
    exact hj.2
  choose! a ha hn ht using data
  have loc : ∀ j ∈ S, 2 ≤ a j ∧ a j < 2^(j+1) ∧ j < x := by
    intro j hj
    have hb := mem_Ico.mp (ha j hj)
    simp only [S, mem_filter, mem_Ico] at hj
    have low : 2^1 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) hj.1.1
    exact ⟨low.trans hb.1, hb.2, hj.1.2⟩
  let f := fun j => (hittingTime (a j)).toNat
  have inc : StrictMonoOn f (S : Set ℕ) := by
    intro i hi j hj hij
    obtain ⟨hl, hu, _⟩ := loc i hi
    have lt : a i < 2^j := hu.trans_le (Nat.pow_le_pow_right (by decide) hij)
    have hp := ht j hj (a i) (mem_Ico.mpr ⟨hl, lt⟩)
    have := hn i hi
    unfold f
    omega
  have maps : (S : Set ℕ).MapsTo f (range (h+1)) := by
    intro j hj
    obtain ⟨hl, hu, hjx⟩ := loc j hj
    have hx : a j ∈ Ico 2 (2^x) :=
      mem_Ico.mpr ⟨hl, hu.trans_le (Nat.pow_le_pow_right (by decide) hjx)⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun n => (hittingTime n).toNat) hx))
  exact (Finset.card_le_card_of_injOn f maps inc.injOn).trans_eq (card_range (h+1))

/-- The first open input is necessary for positive density. -/
lemma growthNecessary (dense : OMA.R_oeis_a292114_R1.H1) : H1 := by
  obtain ⟨C, hc⟩ := dense
  let A := 2*C + 1
  have ha : 0 < A := by unfold A; omega
  have tend : Tendsto (fun m : ℕ => A*m) atTop atTop := by
    refine tendsto_atTop_mono (f := id) (fun m => ?_) tendsto_id
    exact Nat.le_mul_of_pos_left m ha
  refine ⟨A, ha, ?_⟩
  filter_upwards [tend.eventually hc, eventually_ge_atTop 1] with m hm hpos
  let h := (Ico 2 (2^(A*m))).sup fun n => (hittingTime n).toNat
  have bound : A*m ≤ C*(h+1) := hm.trans (Nat.mul_le_mul_left C (capacity (A*m)))
  have high : m < h := by
    by_contra! le
    have small : h+1 ≤ 2*m := by omega
    have bad := bound.trans (Nat.mul_le_mul_left C small)
    unfold A at bad
    nlinarith
  obtain ⟨n, hn, hit⟩ := Finset.lt_sup_iff.mp high
  exact ⟨n, hn, (long_iff n m).mpr (by omega)⟩

/-- Cauchy--Schwarz with the number of ordered collisions as second moment. -/
lemma spread (P : ℕ → Prop) [DecidablePred P] (R : ℕ → ℕ → Prop)
    (x h B : ℕ) (hh : 0 < h)
    (hits : ∀ t < h, ∃ j : ℕ, j ∈ Ico 1 x ∧ P j ∧ R j t)
    (mom : min x h * (((range h) ×ˢ (range h)).filter fun p =>
      ∃ j : ℕ, R j p.1 ∧ R j p.2).card ≤ B * h^2) :
    min x h ≤ B * ((Ico 1 x).filter P).card := by
  let S := (Ico 1 x).filter P
  let T := ((range h) ×ˢ (range h)).filter fun p => ∃ j : ℕ, R j p.1 ∧ R j p.2
  choose! f hf hp hr using hits
  have good : ∀ i ∈ range h, f i ∈ S := by
    intro i hi
    exact mem_filter.mpr ⟨hf i (mem_range.mp hi), hp i (mem_range.mp hi)⟩
  have sub : (((range h) ×ˢ (range h)).filter fun p => f p.1 = f p.2) ⊆ T := by
    intro p hpair
    obtain ⟨hm, he⟩ := mem_filter.mp hpair
    obtain ⟨hl, hu⟩ := mem_product.mp hm
    refine mem_filter.mpr ⟨hm, f p.1, hr p.1 (mem_range.mp hl), ?_⟩
    rw [he]
    exact hr p.2 (mem_range.mp hu)
  have lower : h^2 ≤ S.card * T.card :=
    (pairBound h S f good).trans (Nat.mul_le_mul_left _ (card_le_card sub))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < h^2 by positivity)
  calc
    min x h * h^2 ≤ min x h * (S.card * T.card) := Nat.mul_le_mul_left _ lower
    _ = S.card * (min x h * T.card) := by ring
    _ ≤ S.card * (B * h^2) := Nat.mul_le_mul_left _ mom
    _ = B * S.card * h^2 := by ring

theorem main : H1 → H2 → OMA.R_oeis_a292114_R1.H1 := by
  rintro ⟨A, ha, grow⟩
  rintro ⟨B, mom⟩
  let G := fun t n : ℕ =>
    2 ≤ n ∧ ¬ ((step^[t]) n).Prime ∧ (∃ k : ℕ, ((step^[k]) n).Prime) ∧
    ∀ y : ℕ, 2 ≤ y → y < n → ∀ u : ℕ, t ≤ u → (step^[u]) y ≠ (step^[t]) n
  let R := fun j t : ℕ =>
    (∃ n ∈ Ico (2^j) (2^(j+1)), G t n) ∧ ∀ y ∈ Ico 2 (2^j), ¬ G t y
  let P := fun j : ℕ =>
    ∃ n ∈ Ico (2^j) (2^(j+1)), 0 ≤ hittingTime n ∧
      ∀ k ∈ Ico 2 (2^j), hittingTime k < hittingTime n
  unfold OMA.R_oeis_a292114_R1.H1
  refine @allScales P (fun j => Classical.propDecidable (P j)) A B ha ?_
  have tend : Tendsto (fun m : ℕ => A*m) atTop atTop := by
    refine tendsto_atTop_mono (f := id) (fun m => ?_) tendsto_id
    exact Nat.le_mul_of_pos_left m ha
  filter_upwards [grow, tend.eventually mom] with m hg hm
  obtain ⟨n, hn, hit⟩ := hg
  have hn' := (long_iff n m).mp hit
  let h := (Ico 2 (2^(A*m))).sup fun i => (hittingTime i).toNat
  have hbig : m < h := Finset.lt_sup_iff.mpr ⟨n, hn, by omega⟩
  have hmin : m ≤ min (A*m) h := le_min (Nat.le_mul_of_pos_left m ha) hbig.le
  exact hmin.trans (@spread P (fun j => Classical.propDecidable (P j)) R (A*m) h B (by omega) (firstBlock (A*m)) hm)

end OMA.R_oeis_a292114_R1_H1_R1
