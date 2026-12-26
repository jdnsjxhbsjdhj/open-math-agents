import OMAReductions.R_oeis_a352920_R1

-- Credit: @para1lel for the first proof of the initial band and its cascade argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7f16f6ce53bdce18b0a7f4366fea60d6265a1658/proofs/oeis-a352920.R1.H1.lean (via LTS Wiki)
-- Credit: @GTXFerrari for the binary prefix argument and enlarged band.
/-!
# Multiples before the all-ones mask

For B = 2^i, index the proper nonempty submasks by the bits t deleted
from B-1. Write their successors F(t) = B h(t) + r(t). The remainder is
a submask of t. A proper submask has a strictly smaller successor in
the greedy walk, so F strictly decreases as bits are added to t.

Give t weight 4^h(t), multiplied by 4 if r(t) = t. In a prefix t < 2^j
the resulting sum P is at least three times the original sum W. Indeed,
when r(t) < t, the quotient drops strictly from r(t) to t. For fixed
remainder these drops have distinct final quotients. The geometric sum
therefore pays for the missing weights, simultaneously at all levels.

On adding the next bit, the new weight is at most the original weight
of the corresponding old term. Thus P grows by at most a factor 4/3
per bit. Comparing with the number of masks gives the claimed band.
See Broadhurst's conjecture at https://oeis.org/A352920. This proves
only the initial band, without any assumption about the predecessor.
-/

namespace PrefixWeight
open Finset OMA.S_oeis_a352920 OMA.R_oeis_a352920_R1

private def mass (h r : ℕ → ℕ) (t : ℕ) :=
  (if r t < t then 1 else 4) * 4 ^ h t

private lemma geometric (n : ℕ) : 3 * ∑ i ∈ range n, 4^i < 4^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

/-- Every lost factor of four is paid for by a larger quotient at the remainder. -/
private lemma budget (h r : ℕ → ℕ) (N : ℕ)
    (le : ∀ t < N, r t ≤ t)
    (fall : ∀ t < N, r t < t → h t < h (r t))
    (inj : ∀ u < N, ∀ v < N, r u = r v → h u = h v → u = v) :
    3 * (∑ t ∈ range N, 4 ^ h t) ≤ ∑ t ∈ range N, mass h r t := by
  let D := (range N).filter fun t => r t < t
  have maps : ∀ t ∈ D, r t ∈ range N := by
    intro t ht
    exact mem_range.mpr (lt_of_le_of_lt (le t (mem_range.mp (mem_filter.mp ht).1))
      (mem_range.mp (mem_filter.mp ht).1))
  have charge : 3 * (∑ t ∈ D, 4 ^ h t) ≤ ∑ t ∈ range N, 4 ^ h t := by
    rw [← sum_fiberwise_of_maps_to maps, mul_sum]
    apply sum_le_sum
    intro s _
    let E := D.filter fun t => r t = s
    have spec (t) (ht : t ∈ E) : t < N ∧ r t < t ∧ r t = s := by
      simpa only [E, D, mem_filter, mem_range, and_assoc] using ht
    have distinct : Set.InjOn h E := by
      intro u hu v hv he
      exact inj u (spec u hu).1 v (spec v hv).1
        ((spec u hu).2.2.trans (spec v hv).2.2.symm) he
    have sub : E.image h ⊆ range (h s) := by
      intro j hj
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hj
      obtain ⟨hlt, hd, hr⟩ := spec t ht
      rw [← hr]
      exact mem_range.mpr (fall t hlt hd)
    have upper := sum_le_sum_of_subset (f := fun i => 4 ^ i) sub
    rw [sum_image distinct] at upper
    exact (Nat.mul_le_mul_left 3 upper).trans (geometric _).le
  have conservation :
      (∑ t ∈ range N, mass h r t) + 3 * (∑ t ∈ D, 4 ^ h t) =
        4 * ∑ t ∈ range N, 4 ^ h t := by
    unfold D
    rw [mul_sum, sum_filter, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro t _
    unfold mass
    split <;> omega
  omega

private lemma upperBit {j t : ℕ} (ht : t < 2^j) :
    t &&& (2^j + t) = t := by
  have r : (2^j+t) &&& (2^j-1) = t := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mod_left, Nat.mod_eq_of_lt ht]
  exact calc
    _ = ((2^j+t) &&& (2^j-1)) &&& (2^j+t) := by rw [r]
    _ = _ := by rw [Nat.and_comm _ (2^j+t), ← Nat.and_assoc, Nat.and_self, r]

/-- An injective decreasing labeling of partial masks, with its low bits in the
mask, needs exponentially large weight at the empty mask. -/
private lemma cube {i : ℕ} (F : ℕ → ℕ)
    (inject : Set.InjOn F (Set.Iio (2^i)))
    (disjoint : ∀ t < 2^i, (F t % 2^i) &&& t = F t % 2^i)
    (order : ∀ u v : ℕ, u < v → v < 2^i → u &&& v = u → F v < F u) :
    3 * 6^i ≤ 4 * 4^i * 4^(F 0 / 2^i) := by
  let h := fun t => F t / 2^i
  let r := fun t => F t % 2^i
  let P := fun j => ∑ t ∈ range (2^j), mass h r t
  have splitF (t) : F t = 2^i * h t + r t := (Nat.div_add_mod _ _).symm
  have small (t) (ht : t < 2^i) : r t ≤ t := by
    exact (disjoint t ht).symm.trans_le Nat.and_le_right
  have pay (j : ℕ) (hj : j ≤ i) :
      3 * (∑ t ∈ range (2^j), 4 ^ h t) ≤ P j := by
    have l := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    apply budget h r (2^j) (fun t ht => small t (ht.trans_le l))
    · intro t ht hr
      have lt := ht.trans_le l
      have ho := order (r t) t hr lt (disjoint t lt)
      have top := small (r t) (hr.trans lt)
      by_contra! bad
      have := Nat.mul_le_mul_left (2^i) bad
      rw [splitF t, splitF (r t)] at ho
      omega
    · intro u hu v hv er eh
      apply inject (hu.trans_le l) (hv.trans_le l)
      rw [splitF u, splitF v, er, eh]
  have growth (j : ℕ) (hj : j < i) : 3 * P (j+1) ≤ 4 * P j := by
    have add : (∑ t ∈ range (2^j), mass h r (2^j + t)) ≤
        ∑ t ∈ range (2^j), 4 ^ h t := by
      apply sum_le_sum
      intro t ht
      have lo := mem_range.mp ht
      let u := 2^j + t
      have tu : t < u := Nat.lt_add_of_pos_left (by positivity : 0 < 2^j)
      have bd : u < 2^i := by
        refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
        unfold u
        rw [pow_succ]
        omega
      have ho : F u < F t := order t u tu bd (upperBit lo)
      have hle : h u ≤ h t := Nat.div_le_div_right ho.le
      change mass h r u ≤ _
      unfold mass
      split
      · rw [one_mul]
        exact Nat.pow_le_pow_right (by decide) hle
      · have lt : h u < h t := by
          by_contra! hh
          have hle' := small t (tu.trans bd)
          rw [splitF u, splitF t, le_antisymm hle hh] at ho
          omega
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) lt
    have step : P (j+1) = P j + ∑ t ∈ range (2^j), mass h r (2^j + t) := by
      unfold P
      rw [pow_succ, mul_two, sum_range_add]
    have := pay j hj.le
    omega
  have powers (j : ℕ) (hj : j ≤ i) : 3^j * P j ≤ 4^j * P 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ, mul_assoc]
      refine (Nat.mul_le_mul_left _ (growth j hj)).trans ?_
      rw [mul_left_comm, mul_assoc, mul_left_comm (4^j)]
      exact Nat.mul_le_mul_left _ (ih (by omega))
  have start : P 0 = 4 * 4 ^ h 0 := by simp [P, mass]
  have each : 2^i ≤ ∑ t ∈ range (2^i), 4 ^ h t := by
    simpa using sum_le_sum (s := range (2^i))
      (f := fun _ => (1:ℕ)) (g := fun t => 4 ^ h t) (fun _ _ => Nat.one_le_pow _ _ (by decide))
  have last := Nat.mul_le_mul_left (3^i) ((Nat.mul_le_mul_left 3 each).trans (pay i le_rfl))
  have c := last.trans (powers i le_rfl)
  rw [start, mul_left_comm, ← mul_pow, mul_left_comm (4^i), ← mul_assoc 4] at c
  exact c

private lemma clear {i x y : ℕ} (hx : x < 2^i) (hy : 2^i ∣ y) : x &&& y = 0 := by
  have h := (and_mersenne_eq_zero_iff_dvd.mpr hy)
  calc
    _ = (x &&& (2^i-1)) &&& y := by rw [and_mersenne_eq_self_of_lt hx]
    _ = _ := by rw [Nat.and_assoc, Nat.and_comm _ y, h, Nat.and_zero]

private lemma low {i t x : ℕ} (ht : t < 2^i) (hd : (2^i-(t+1)) &&& x = 0) :
    (x % 2^i) &&& t = x % 2^i := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hb := congrArg (fun a => a.testBit j) hd
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_succ ht, Nat.zero_testBit] at hb
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
  cases h : decide (j < i) <;> cases g : t.testBit j <;> simp_all

private lemma complement {i u v : ℕ} (hu : u < 2^i) (hv : v < 2^i)
    (sub : u &&& v = u) :
    (2^i-(v+1)) &&& (2^i-(u+1)) = 2^i-(v+1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hb := congrArg (fun a => a.testBit j) sub
  simp only [Nat.testBit_and] at hb
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_succ hu, Nat.testBit_two_pow_sub_succ hv]
  cases h : decide (j < i) <;> cases g : u.testBit j <;> simp_all

/-- Strict monotonicity of the successor on comparable positive masks. -/
private lemma follows {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (ne : b s ≠ b t)
    (sub : b s &&& b t = b s) : b (s+1) < b (t+1) := by
  have le := submask_mono hs ht sub
  have lt : s < t := lt_of_le_of_ne le (fun e => ne (congrArg b e))
  rcases lt_trichotomy (b (s+1)) (b (t+1)) with good | eq | bad
  · exact good
  · have : s+1 = t+1 := c_injOn (show 1 ≤ s+1 by omega) (show 1 ≤ t+1 by omega) eq
    omega
  have hd : b (t+1) &&& b s = 0 := by
    rw [Nat.and_comm, ← sub, Nat.and_assoc, c_disjoint_succ ht, Nat.and_zero]
  obtain ⟨j, hj, hjp, he⟩ := c_greedy_min hs (c_pos (by omega)) bad hd
  have : j = t+1 := c_injOn hjp (show 1 ≤ t+1 by omega) he
  omega

/-- If a multiple is still missing immediately before the predecessor, it
bounds the successors of every proper nonempty submask. -/
private lemma positions {i n q : ℕ} (hi : 4 < i) (hn : 1 ≤ n)
    (hit : b n = 2^i-1) (hq : 0 < q)
    (miss : ¬ ∃ j : ℕ, j+1 < n ∧ b j = q*2^i) :
    ∃ p : ℕ → ℕ, ∀ t : ℕ, 0 < t → t < 2^i-1 →
      1 ≤ p t ∧ b (p t) = 2^i-(t+1) ∧ b (p t+1) ≤ q*2^i := by
  have hn' : 1 < n := by
    have := Nat.lt_two_pow_self (n := i)
    by_contra! he
    rw [show n = 1 by omega, show b 1 = 1 from rfl] at hit
    omega
  have dvd : 2^i ∣ b (n-1) := by
    have hd := c_disjoint_succ (s := n-1) (by omega)
    rwa [show n-1+1 = n by omega, hit, and_mersenne_eq_zero_iff_dvd] at hd
  suffices ∀ t : ℕ, ∃ j : ℕ, 0 < t → t < 2^i-1 →
      1 ≤ j ∧ b j = 2^i-(t+1) ∧ b (j+1) ≤ q*2^i from Classical.axiomOfChoice this
  intro t
  by_cases ok : 0 < t ∧ t < 2^i-1
  · let x := 2^i-(t+1)
    have pos : 0 < x := by unfold x; omega
    have small : x < 2^i := by unfold x; omega
    have lt : x < b (n-1+1) := by
      rw [show n-1+1 = n by omega, hit]
      unfold x
      omega
    obtain ⟨j, hj, jp, ej⟩ := c_greedy_min (by omega) pos lt (clear small dvd)
    have early : j+1 < n := by
      by_contra! late
      rw [show n-1 = j by omega, ej] at dvd
      exact (Nat.not_le_of_lt small) (Nat.le_of_dvd pos dvd)
    refine ⟨j, fun _ _ => ⟨jp, ej, ?_⟩⟩
    by_contra! high
    have disj : q*2^i &&& b j = 0 := by
      rw [Nat.and_comm, ej]
      exact clear small (dvd_mul_left _ _)
    obtain ⟨k, hk, _, ek⟩ := c_greedy_min jp (by positivity) high disj
    exact miss ⟨k, by omega, ek⟩
  · exact ⟨0, fun a b => (ok ⟨a,b⟩).elim⟩

/-- A larger initial band than the one in H1. -/
theorem enlarged {i n q : ℕ} (hi : 4 < i) (hn : 1 ≤ n)
    (hit : b n = 2^i-1) (hq : 0 < q)
    (band : 4 * 4^i * 4^(q+1) < 3 * 6^i) :
    ∃ j : ℕ, j+1 < n ∧ b j = q*2^i := by
  by_contra miss
  obtain ⟨p, hp⟩ := positions hi hn hit hq miss
  -- Fill both endpoints with artificial labels, so that we can sum on a full cube.
  let F := fun t : ℕ => if t = 0 then (q+1)*2^i else
    if t < 2^i-1 then b (p t+1) else 0
  have top : F 0 = (q+1)*2^i := if_pos rfl
  have middle (t : ℕ) (a : 0 < t) (b' : t < 2^i-1) :
      F t = b (p t+1) := by simp [F, a.ne', b']
  have below (t : ℕ) (a : 0 < t) : F t < F 0 := by
    rw [top, add_mul, one_mul]
    have : 0 < 2^i := by positivity
    by_cases ht : t < 2^i-1
    · rw [middle t a ht]
      have := (hp t a ht).2.2
      omega
    · simp [F, a.ne', ht]
  have pos (t : ℕ) (a : t < 2^i-1) : 0 < F t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · rw [top]
      positivity
    rw [middle t h a]
    exact c_pos (by omega)
  have endpt (t : ℕ) (ht : 2^i-1 ≤ t) : F t = 0 := by
    have := Nat.lt_two_pow_self (n := i)
    simp [F, show t ≠ 0 by omega, not_lt.mpr ht]
  have distinct (u v) (lt : u < v) (hv : v < 2^i) : F u ≠ F v := by
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · exact (below v lt).ne'
    by_cases h : v < 2^i-1
    · rw [middle u hu (lt.trans h), middle v (hu.trans lt) h]
      intro he
      have eq : p u+1 = p v+1 :=
        c_injOn (show 1 ≤ p u+1 by omega) (show 1 ≤ p v+1 by omega) he
      have be := (hp u hu (lt.trans h)).2.1
      rw [Nat.succ.inj eq, (hp v (hu.trans lt) h).2.1] at be
      omega
    rw [endpt v (le_of_not_gt h)]
    exact (pos u (by omega)).ne'
  have inject : Set.InjOn F (Set.Iio (2^i)) := by
    intro u hu v hv he
    rcases lt_trichotomy u v with lt | eq | gt
    · exact (distinct u v lt hv he).elim
    · exact eq
    · exact (distinct v u gt hu he.symm).elim
  have mask (t) (ht : t < 2^i) : (F t % 2^i) &&& t = F t % 2^i := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · simp [top]
    by_cases h' : t < 2^i-1
    · obtain ⟨a, e, _⟩ := hp t h h'
      apply low ht
      rw [middle t h h', ← e]
      exact c_disjoint_succ a
    simp [endpt t (le_of_not_gt h')]
  have order (u v : ℕ) (lt : u < v) (hv : v < 2^i) (sub : u &&& v = u) :
      F v < F u := by
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · exact below v lt
    by_cases h : v < 2^i-1
    · obtain ⟨a, e, _⟩ := hp u hu (lt.trans h)
      obtain ⟨b', f, _⟩ := hp v (hu.trans lt) h
      rw [middle u hu (lt.trans h), middle v (hu.trans lt) h]
      apply follows b' a
      · omega
      rw [e, f]
      exact complement (lt.trans hv) hv sub
    rw [endpt v (le_of_not_gt h)]
    exact pos u (by omega)
  have impossible := cube F inject mask order
  rw [top, Nat.mul_div_cancel _ (by positivity)] at impossible
  exact band.not_ge impossible

end PrefixWeight

theorem OMA.solution : OMA.R_oeis_a352920_R1.H1 := by
  intro i n hi hn hit q hq band
  apply PrefixWeight.enlarged hi hn hit hq
  apply Nat.lt_of_mul_lt_mul_right (a := 11^i)
  calc
    _ = 4^i * (4 * 4^(q+1) * 11^i) := by ring
    _ < 4^i * (3 * 16^i) := by
      apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
      rw [mul_assoc 3] at band
      rw [mul_assoc 4]
      omega
    _ = 3 * (4*16)^i := by rw [mul_left_comm, mul_pow]
    _ ≤ 3 * (6*11)^i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [mul_pow, mul_assoc]
