import OMAReductions.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R1
import Mathlib

-- Step oeis-a262922.R3.H1.R3.H1.R1.H1.R1.H2 of oeis-a262922.R3.H1.R3.H1.R1.H1.R1
-- Credit: @gaogentleman-beep

/-!
# Escape from coefficients two through five

We prove the bounded coefficient hypothesis H2 of the alternating
reduction by @William7743. Set n = k + 2, H = R - 1, h = x + H.
If the orbit never exits, g = gcd(h, 2*n) is always in {2,3,4,5}
and the next value of h equals (h + 2*n)/g + H.

The proof has three parts.

* The total weight of feasible coefficient words decays exponentially.
  The local computation only needs parity and a set of residues modulo
  three. It uses five blocks of twelve letters, entirely in the kernel.
* Repetition of a long word forces collinearity by a determinant
  divisible by the product of its letters. This gives a rational slope
  at most positions, compatible with the update on consecutive positions.
* On these chains, large denominators account for few positions by
  counting words once more, with a cutoff adapted to each denominator.
  Small denominators force a long segment to contain a multiple of a
  fixed factorial product, where the intercept divides both inputs of
  the gcd and exceeds five.

The word lengths in the last two steps are unbounded. The finite
enumeration is used only to establish the uniform contraction estimate.
-/

namespace RWord
open scoped BigOperators

structure Walk (H n₀ : ℕ) (h g : ℕ → ℕ) : Prop where
  Hge : 7 ≤ H
  Hmod : H % 6 = 1
  start : H ≤ n₀
  bounds : ∀ n ≥ n₀, H ≤ h n ∧ h n ≤ 4*n
  coeff : ∀ n ≥ n₀, g n = Nat.gcd (h n) (2*n)
  small : ∀ n ≥ n₀, 2 ≤ g n ∧ g n ≤ 5
  step : ∀ n ≥ n₀, h (n+1) = (h n + 2*n) / g n + H

def word (g : ℕ → ℕ) (n l : ℕ) : List ℕ := (List.range' n l).map g

def cost (d : ℕ) : ℕ := if d = 2 then 17 else if d = 3 then 14 else if d = 4 then 12 else 11

noncomputable def wt (z : List ℕ) : ℝ := ((z.map cost).prod : ℝ) / 24^z.length

def BlockBound (n₀ : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ S : Finset (List ℕ), (∀ z ∈ S, ∃ n ≥ n₀, n % 60 = 8 ∧ z = word g n 60) →
    (∑ z ∈ S, wt z) ≤ (2/3 : ℝ)

def MassBound (n₀ : ℕ) (g : ℕ → ℕ) : Prop :=
  ∃ B r : ℝ, 0 < B ∧ 0 < r ∧ r < 1 ∧ ∀ l : ℕ, ∀ S : Finset (List ℕ),
    (∀ z ∈ S, ∃ n ≥ n₀, z = word g n l) → (∑ z ∈ S, wt z) ≤ B * r^l

def partNum (a : ℕ) : ℕ :=
  if a = 8 then 38260719547022520 else if a = 20 then 38468978776325920
  else if a = 32 then 32853786362159508 else if a = 44 then 33801838665699432
  else if a = 56 then 26388063799039270 else 0

def PartBound (n₀ : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ a : ℕ, (a=8 ∨ a=20 ∨ a=32 ∨ a=44 ∨ a=56) → ∀ S : Finset (List ℕ),
    (∀ z ∈ S, ∃ n ≥ n₀, n % 60 = a ∧ z = word g n 12) →
    (∑ z ∈ S, wt z) ≤ (partNum a : ℝ) / (24^12)

theorem word_append (g : ℕ → ℕ) (n l m : ℕ) :
    word g n (l+m) = word g n l ++ word g (n+l) m := by
  unfold word
  rw [← List.range'_append, Nat.one_mul, List.map_append]

@[simp]
theorem word_length (g : ℕ → ℕ) (n l : ℕ) : (word g n l).length = l := by
  simp [word]

theorem wt_append (u v : List ℕ) : wt (u ++ v) = wt u * wt v := by
  simp only [wt, List.map_append, List.prod_append, List.length_append, Nat.cast_mul, pow_add]
  ring

theorem wt_nonneg (z : List ℕ) : 0 ≤ wt z := by unfold wt; positivity

end RWord

namespace RWord

def tailW (g : ℕ → ℕ) (n l : ℕ) := word g (n-l) l
def prodW (g : ℕ → ℕ) (n l : ℕ) : ℕ := (tailW g n l).prod

def Cut (g : ℕ → ℕ) (n M l : ℕ) : Prop :=
  M < prodW g n l ∧ ∀ j < l, prodW g n j ≤ M

def Hit (n₀ : ℕ) (g : ℕ → ℕ) (N n m : ℕ) : Prop :=
  N ≤ n ∧ n ≤ 3*N ∧ N ≤ m ∧ m ≤ 3*N ∧ n ≠ m ∧
  ∃ l, n₀+l ≤ n ∧ n₀+l ≤ m ∧ 144*N^2 < prodW g n l ∧ tailW g n l = tailW g m l

def Good (n₀ : ℕ) (g : ℕ → ℕ) (N n : ℕ) : Prop :=
  n ≤ 2*N ∧ ∃ m, m ≤ 2*N ∧ Hit n₀ g N n m ∧ g n = g m

def sl (h : ℕ → ℕ) (n m : ℕ) : ℚ := ((h m : ℚ) - h n) / ((m : ℚ) - n)

def off (h : ℕ → ℕ) (a : ℕ → ℚ) (n : ℕ) : ℚ := h n - a n * n

def Link (g : ℕ → ℕ) (a : ℕ → ℚ) (n : ℕ) : Prop :=
  a (n+1) = (a n + 2) / (g n : ℚ)

def Nice (H N : ℕ) (h : ℕ → ℕ) (a : ℕ → ℚ) (n : ℕ) : Prop :=
  |a n| ≤ 3 ∧ 5 < off h a n ∧ off h a n ≤ 4 * (H : ℚ) ∧ (a n).den ≤ N

def Track (H N : ℕ) (h g : ℕ → ℕ) (a : ℕ → ℚ) (n l : ℕ) : Prop :=
  (∀ i, n-l ≤ i → i ≤ n → Nice H N h a i) ∧
  (∀ i, n-l ≤ i → i < n → Link g a i)

def band (N : ℕ) : Finset ℕ := Finset.Icc N (2*N)

noncomputable def bad (n₀ : ℕ) (g : ℕ → ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (band N).filter (fun n => ¬ Good n₀ g N n)

def scale (H : ℕ) : ℕ := 144 * H^2
def spanW (m : ℕ) : ℕ := 10*m + 40

end RWord

namespace RWord

/- A state records the possible residues of h modulo 3 and one bit forcing h
to be even. A forbidden edge is represented by the empty residue list.
At coefficient 3 the residue has to be zero and the new residue is unknown.
At any other coefficient d, division modulo 3 is multiplication by d. -/
def residueStep (a : ℕ) (m : List ℕ) (f : Bool) (d : ℕ) : List ℕ :=
  if 2*a % d = 0 ∧ (f = true → d % 2 = 0) then
    if d = 3 then
      if 0 ∈ m then [0,1,2] else []
    else
      (m.filter fun r => decide (r ≠ 0 ∨ a % 3 ≠ 0)).map
        fun r => ((r + 2*a)*d + 1) % 3
  else []

def forceEven (a d : ℕ) : Bool := decide (d % 2 = 1 ∨ a % d = 0)

set_option maxHeartbeats 4000000 in
theorem residueStep_sound {n a H b d : ℕ} {m : List ℕ} {f : Bool}
    (ha : n % 60 = a % 60) (hH : H % 6 = 1)
    (hd : d = Nat.gcd b (2*n)) (hlo : 2 ≤ d) (hhi : d ≤ 5)
    (hm : b % 3 ∈ m) (hf : f = true → b % 2 = 0) :
    ((b + 2*n) / d + H) % 3 ∈ residueStep a m f d ∧
      (forceEven a d = true → ((b + 2*n) / d + H) % 2 = 0) := by
  have dl : d ∣ b := by rw [hd]; exact Nat.gcd_dvd_left b (2*n)
  have dr : d ∣ 2*n := by rw [hd]; exact Nat.gcd_dvd_right b (2*n)
  have common : ∀ u : ℕ, u ∣ b → u ∣ 2*n → u ∣ d := by
    intro u hu hv
    rw [hd]
    exact Nat.dvd_gcd hu hv
  have choices : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  have pre : 2*a % d = 0 ∧ (f = true → d % 2 = 0) := by
    constructor
    · rcases choices with rfl|rfl|rfl|rfl <;> omega
    · intro h
      exact Nat.mod_eq_zero_of_dvd (common 2 (Nat.dvd_of_mod_eq_zero (hf h)) (by omega))
  constructor
  · unfold residueStep
    rw [if_pos pre]
    by_cases e : d = 3
    · have z : b % 3 = 0 := Nat.mod_eq_zero_of_dvd (e ▸ dl)
      rw [z] at hm
      rw [if_pos e, if_pos hm]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · rw [if_neg e]
      apply List.mem_map.mpr
      refine ⟨b % 3, List.mem_filter.mpr ⟨hm, decide_eq_true ?_⟩, ?_⟩
      · have c := common 3
        omega
      · rcases choices with rfl|rfl|rfl|rfl <;> omega
  · simp only [forceEven, decide_eq_true_eq]
    intro t
    have c2 := common 2
    have c4 := common 4
    have c8 := common 8
    rcases choices with rfl|rfl|rfl|rfl <;> omega

/- We count words, not state realizations. Each coefficient has exactly one
successor state and contributes its integer numerator to the product. -/
def residueCount : ℕ → ℕ → List ℕ → Bool → ℕ
  | 0, _, _, _ => 1
  | k+1, a, m, f =>
    let branch := fun d =>
      let next := residueStep a m f d
      if next = [] then 0
      else cost d * residueCount k (a+1) next (forceEven a d)
    branch 2 + (branch 3 + (branch 4 + branch 5))

theorem residueCount_succ (k a : ℕ) (m : List ℕ) (f : Bool) :
    residueCount (k+1) a m f =
      ∑ d ∈ ({2,3,4,5} : Finset ℕ),
        if residueStep a m f d = [] then 0
        else cost d * residueCount k (a+1) (residueStep a m f d) (forceEven a d) := by
  rw [residueCount]
  simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem residueCount_check (a : ℕ) (ha : a=8 ∨ a=20 ∨ a=32 ∨ a=44 ∨ a=56) :
    residueCount 12 a [0,1,2] false = partNum a := by
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem residueCount_upper {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    (k a : ℕ) (m : List ℕ) (f : Bool) (S : Finset (List ℕ))
    (hs : ∀ z ∈ S, ∃ n ≥ n₀, n % 60 = a % 60 ∧ h n % 3 ∈ m ∧
      (f = true → h n % 2 = 0) ∧ z = word g n k) :
    (∑ z ∈ S, (z.map cost).prod) ≤ residueCount k a m f := by
  induction k generalizing a m f S with
  | zero =>
    have hsub : S ⊆ {[]} := by
      intro z hz
      obtain ⟨n, _, _, _, _, rfl⟩ := hs z hz
      exact Finset.mem_singleton.mpr rfl
    have hsum := Finset.sum_le_sum_of_subset (f := fun z : List ℕ => (z.map cost).prod) hsub
    simpa [residueCount] using hsum
  | succ k ih =>
    let head := fun z : List ℕ => z.headD 0
    let A := ({2,3,4,5} : Finset ℕ)
    have hmap : ∀ z ∈ S, head z ∈ A := by
      intro z hz
      obtain ⟨n, hn, _, _, _, rfl⟩ := hs z hz
      change g n ∈ A
      have := ht.small n hn
      simp only [A, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap, residueCount_succ]
    refine Finset.sum_le_sum ?_
    intro d _
    let U := S.filter fun z => head z = d
    let V := U.image List.tail
    have hcons : ∀ z ∈ U, z = d :: z.tail := by
      intro z hz
      obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
      obtain ⟨n, _, _, _, _, rfl⟩ := hs z hz
      change g n = d at he
      rw [← he]
      rfl
    have htgt : ∀ y ∈ V, ∃ n ≥ n₀, n % 60 = (a+1) % 60 ∧
        h n % 3 ∈ residueStep a m f d ∧
        (forceEven a d = true → h n % 2 = 0) ∧ y = word g n k := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
      obtain ⟨n, hn, ha, hm, hf, rfl⟩ := hs z hz
      change g n = d at he
      subst d
      have step := residueStep_sound ha ht.Hmod (ht.coeff n hn)
        (ht.small n hn).1 (ht.small n hn).2 hm hf
      rw [← ht.step n hn] at step
      exact ⟨n+1, by omega, by omega, step.1, step.2, rfl⟩
    have heq : (∑ z ∈ U, (z.map cost).prod) = cost d * ∑ z ∈ V, (z.map cost).prod := by
      have hinj : Set.InjOn List.tail (↑U : Set (List ℕ)) := by
        intro x hx y hy hxy
        exact (hcons x hx).trans ((congrArg (List.cons d) hxy).trans (hcons y hy).symm)
      unfold V
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro z hz
      exact congrArg (fun t : List ℕ => (t.map cost).prod) (hcons z hz)
    rw [heq]
    by_cases e : residueStep a m f d = []
    · have emp : V = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨_, _, _, hm, _, _⟩ := htgt z hz
        simp [e] at hm
      simp [e, emp]
    · rw [if_neg e]
      exact Nat.mul_le_mul_left _ (ih _ _ _ _ htgt)

theorem part_weight {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g) : PartBound n₀ g := by
  intro a ha S hs
  have upper : (∑ z ∈ S, (z.map cost).prod) ≤ residueCount 12 a [0,1,2] false := by
    apply residueCount_upper ht
    intro z hz
    obtain ⟨n, hn, he, hword⟩ := hs z hz
    refine ⟨n, hn, by omega, ?_, by simp, hword⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  rw [residueCount_check a ha] at upper
  calc
    (∑ z ∈ S, wt z) = ∑ z ∈ S, ((z.map cost).prod : ℝ) / 24^12 := by
      refine Finset.sum_congr rfl ?_
      intro z hz
      obtain ⟨n, _, _, rfl⟩ := hs z hz
      rw [wt, word_length]
    _ ≤ (partNum a : ℝ) / 24^12 := by
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast upper

end RWord

namespace RWord
open scoped BigOperators

/-- Every word is recovered from its two projections. Enlarging the image to
the full Cartesian product can only increase the sum of nonnegative weights. -/
theorem rb_split (l : ℕ) (S : Finset (List ℕ)) :
    (∑ z ∈ S, wt z) ≤
      (∑ z ∈ S.image (List.take l), wt z) * (∑ z ∈ S.image (List.drop l), wt z) := by
  let f := fun z : List ℕ => (z.take l, z.drop l)
  let F := fun p : List ℕ × List ℕ => wt p.1 * wt p.2
  have hi : Set.InjOn f ↑S := by
    intro u _ v _ he
    have h := congrArg (fun p : List ℕ × List ℕ => p.1 ++ p.2) he
    simpa only [f, List.take_append_drop] using h
  have sub : S.image f ⊆ S.image (List.take l) ×ˢ S.image (List.drop l) := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨z, hz, rfl⟩,
      Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  calc
    _ = ∑ p ∈ S.image f, F p := by
      rw [Finset.sum_image hi]
      refine Finset.sum_congr rfl ?_
      intro z _
      change wt z = wt (z.take l) * wt (z.drop l)
      rw [← wt_append, List.take_append_drop]
    _ ≤ ∑ p ∈ S.image (List.take l) ×ˢ S.image (List.drop l), F p :=
      Finset.sum_le_sum_of_subset_of_nonneg sub
        (fun p _ _ => mul_nonneg (wt_nonneg p.1) (wt_nonneg p.2))
    _ = _ := by
      rw [Finset.sum_product, Finset.sum_mul]
      simp only [F, Finset.mul_sum]

/-- Peel off one of the first four pieces. Its start residue and that of the
remaining suffix are both below 60. -/
private theorem rb_cons {n₀ : ℕ} {g : ℕ → ℕ} (hp : PartBound n₀ g)
    {a l : ℕ} {B : ℝ} (ha : a=8 ∨ a=20 ∨ a=32 ∨ a=44)
    (tail : ∀ S : Finset (List ℕ),
      (∀ z ∈ S, ∃ n ≥ n₀, n % 60 = a + 12 ∧ z = word g n l) →
      (∑ z ∈ S, wt z) ≤ B) :
    ∀ S : Finset (List ℕ),
      (∀ z ∈ S, ∃ n ≥ n₀, n % 60 = a ∧ z = word g n (12+l)) →
      (∑ z ∈ S, wt z) ≤ (partNum a : ℝ) / (24^12) * B := by
  intro S hS
  apply (rb_split 12 S).trans
  refine mul_le_mul (hp a (by omega) _ ?_) (tail _ ?_)
    (Finset.sum_nonneg fun z _ => wt_nonneg z) (by positivity)
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨n, hn, hm, rfl⟩ := hS w hw
    refine ⟨n, hn, hm, ?_⟩
    rw [word_append]
    exact List.take_left' (word_length g n 12)
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨n, hn, hm, rfl⟩ := hS w hw
    refine ⟨n+12, by omega, by omega, ?_⟩
    rw [word_append]
    exact List.drop_left' (word_length g n 12)

/-- The five projected bounds give a strict margin below two thirds. -/
theorem block_weight {n₀ : ℕ} {g : ℕ → ℕ} (hp : PartBound n₀ g) : BlockBound n₀ g := by
  have h₅ := hp 56 (by decide)
  have h₄ := rb_cons hp (a := 44) (l := 12) (by decide) h₅
  have h₃ := rb_cons hp (a := 32) (l := 24) (by decide) h₄
  have h₂ := rb_cons hp (a := 20) (l := 36) (by decide) h₃
  have h₁ := rb_cons hp (a := 8) (l := 48) (by decide) h₂
  intro S hS
  exact (h₁ S hS).trans (by norm_num [partNum])

end RWord

namespace RWord
open scoped BigOperators

theorem rmTake (g : ℕ → ℕ) (n k m : ℕ) :
    List.take k (word g n (k + m)) = word g n k := by
  rw [word_append]
  exact List.take_left' (word_length g n k)

theorem rmDrop (g : ℕ → ℕ) (n k m : ℕ) :
    List.drop k (word g n (k + m)) = word g (n + k) m := by
  rw [word_append]
  exact List.drop_left' (word_length g n k)

theorem rmCrude {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    (l : ℕ) (S : Finset (List ℕ))
    (hs : ∀ z ∈ S, ∃ n ≥ n₀, z = word g n l) :
    (∑ z ∈ S, wt z) ≤ (4 : ℝ)^l := by
  induction l generalizing S with
  | zero =>
    have hsub : S ⊆ {[]} := by
      intro z hz
      obtain ⟨n, _, rfl⟩ := hs z hz
      simp [word]
    calc
      _ ≤ ∑ z ∈ ({[]} : Finset (List ℕ)), wt z :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => wt_nonneg z)
      _ = _ := by simp [wt]
  | succ l ih =>
    have hsub : S.image (List.take 1) ⊆ {[2], [3], [4], [5]} := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨n, hn, rfl⟩ := hs w hw
      rw [Nat.add_comm l 1, rmTake]
      have hn' := ht.small n hn
      have hc : g n = 2 ∨ g n = 3 ∨ g n = 4 ∨ g n = 5 := by omega
      rcases hc with hc | hc | hc | hc <;> simp [word, hc]
    have hlead : (∑ z ∈ S.image (List.take 1), wt z) ≤ (4 : ℝ) := by
      calc
        _ ≤ ∑ z ∈ ({[2], [3], [4], [5]} : Finset (List ℕ)), wt z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => wt_nonneg z)
        _ ≤ _ := by norm_num [wt, cost]
    have htail : (∑ z ∈ S.image (List.drop 1), wt z) ≤ (4 : ℝ)^l := by
      apply ih
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨n, hn, rfl⟩ := hs w hw
      rw [Nat.add_comm l 1, rmDrop]
      exact ⟨n + 1, by omega, rfl⟩
    rw [pow_succ']
    exact (rb_split 1 S).trans (mul_le_mul hlead htail
      (Finset.sum_nonneg fun z _ => wt_nonneg z) (by norm_num))

theorem rmShort {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    {r : ℝ} (hr : 1/2 ≤ r) {l : ℕ} (hl : l ≤ 60) (S : Finset (List ℕ))
    (hs : ∀ z ∈ S, ∃ n ≥ n₀, z = word g n l) :
    (∑ z ∈ S, wt z) ≤ (8 : ℝ)^60 * r^l := by
  have hr0 : 0 ≤ r := by linarith
  calc
    _ ≤ (4 : ℝ)^l := rmCrude ht l S hs
    _ ≤ (8 * r)^l := pow_le_pow_left₀ (by norm_num) (by linarith) _
    _ = (8 : ℝ)^l * r^l := mul_pow (8 : ℝ) r l
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl)
      (pow_nonneg hr0 _)

/-- At a start congruent to eight, each complete block contributes at most
the sixtieth power of the target rate. Only the last fragment needs a loss. -/
theorem rmAligned {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    (hp : BlockBound n₀ g) {r : ℝ} (hr : 1/2 ≤ r) (hr60 : 2/3 ≤ r^60)
    (l : ℕ) : ∀ S : Finset (List ℕ),
    (∀ z ∈ S, ∃ n ≥ n₀, n % 60 = 8 ∧ z = word g n l) →
    (∑ z ∈ S, wt z) ≤ (8 : ℝ)^60 * r^l := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro S hs
    by_cases hl : 60 ≤ l
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
      have hlead : (∑ z ∈ S.image (List.take 60), wt z) ≤ r^60 := by
        refine (hp _ ?_).trans hr60
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨n, hn, hm, rfl⟩ := hs w hw
        exact ⟨n, hn, hm, rmTake g n 60 m⟩
      have htail : (∑ z ∈ S.image (List.drop 60), wt z) ≤ (8 : ℝ)^60 * r^m := by
        refine ih m (by omega) _ ?_
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨n, hn, hm, rfl⟩ := hs w hw
        exact ⟨n+60, by omega, by omega, rmDrop g n 60 m⟩
      have hr0 : 0 ≤ r := by linarith
      calc
        _ ≤ r^60 * ((8 : ℝ)^60 * r^m) := (rb_split 60 S).trans (mul_le_mul
          hlead htail (Finset.sum_nonneg fun z _ => wt_nonneg z) (pow_nonneg hr0 _))
        _ = _ := by rw [pow_add, mul_left_comm]
    · refine rmShort ht hr (by omega) S ?_
      intro z hz
      obtain ⟨n, hn, _, hw⟩ := hs z hz
      exact ⟨n, hn, hw⟩

/-- A prefix of length at most sixty brings each chosen residue to eight. -/
theorem rmPhase {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    (hp : BlockBound n₀ g) {r : ℝ} (hr : 1/2 ≤ r) (hr60 : 2/3 ≤ r^60)
    (l k : ℕ) (hk : k ≤ 60) (S : Finset (List ℕ))
    (hs : ∀ z ∈ S, ∃ n ≥ n₀, (n+k) % 60 = 8 ∧ z = word g n l) :
    (∑ z ∈ S, wt z) ≤ (8 : ℝ)^60 * 8^60 * r^l := by
  have hr0 : 0 ≤ r := by linarith
  by_cases hl : k ≤ l
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
    have hlead : (∑ z ∈ S.image (List.take k), wt z) ≤ (8 : ℝ)^60 * r^k := by
      refine rmShort ht hr hk _ ?_
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨n, hn, _, rfl⟩ := hs w hw
      exact ⟨n, hn, rmTake g n k m⟩
    have htail : (∑ z ∈ S.image (List.drop k), wt z) ≤ (8 : ℝ)^60 * r^m := by
      refine rmAligned ht hp hr hr60 m _ ?_
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨n, hn, hm, rfl⟩ := hs w hw
      exact ⟨n+k, by omega, hm, rmDrop g n k m⟩
    calc
      _ ≤ ((8 : ℝ)^60 * r^k) * (8^60 * r^m) := (rb_split k S).trans (mul_le_mul
        hlead htail (Finset.sum_nonneg fun z _ => wt_nonneg z) (by positivity))
      _ = _ := by rw [pow_add, mul_mul_mul_comm]
  · rw [mul_assoc]
    refine (rmShort ht hr (show l ≤ 60 by omega) S ?_).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    intro z hz
    obtain ⟨n, hn, _, hw⟩ := hs z hz
    exact ⟨n, hn, hw⟩

theorem mass_bound {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    (hp : BlockBound n₀ g) : MassBound n₀ g := by
  classical
  let r : ℝ := 999 / 1000
  have hr : 1/2 ≤ r := by norm_num [r]
  have hr60 : 2/3 ≤ r^60 := by norm_num [r]
  refine ⟨60 * (8^60 * 8^60), r, by positivity, by norm_num [r], by norm_num [r], ?_⟩
  intro l S hs
  choose! n hn hw using hs
  let a : List ℕ → ℕ := fun z => n z % 60
  have ha : ∀ z ∈ S, a z ∈ Finset.range 60 :=
    fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  calc
    _ = ∑ j ∈ Finset.range 60, ∑ z ∈ S with a z = j, wt z :=
      (Finset.sum_fiberwise_of_maps_to ha wt).symm
    _ ≤ ∑ _j ∈ Finset.range 60, (8 : ℝ)^60 * 8^60 * r^l := by
      refine Finset.sum_le_sum ?_
      intro j hj
      have hj' := Finset.mem_range.mp hj
      refine rmPhase ht hp hr hr60 l ((68-j)%60) (by omega) _ ?_
      intro z hz
      obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
      change n z % 60 = j at he
      exact ⟨n z, hn z hz, by omega, hw z hz⟩
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]

end RWord

namespace RWord

theorem rcu_cons (g : ℕ → ℕ) {n l : ℕ} (hl : l+1 ≤ n) :
    tailW g n (l+1) = [g (n-(l+1))] ++ tailW g n l := by
  rw [Nat.add_comm l 1, tailW, word_append, show n-(1+l)+1=n-l by omega]
  simp [tailW, word]

theorem rcu_prod (g : ℕ → ℕ) {n l : ℕ} (hl : l+1 ≤ n) :
    prodW g n (l+1) = g (n-(l+1)) * prodW g n l := by
  rw [prodW, rcu_cons g hl]
  simp [prodW]

theorem rcu_letter (x : ℕ) (hx : 2 ≤ x) (hy : x ≤ 5) :
    (1 : ℝ) ≤ (x : ℝ) * wt [x] ^ 2 := by
  interval_cases x <;> norm_num [wt, cost]

/-- The weight of a suffix is at least the reciprocal square root of
its product.  The squared formulation avoids introducing square roots. -/
theorem rcu_bounds {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    {n l : ℕ} (hn : n₀+l ≤ n) :
    2^l ≤ prodW g n l ∧ prodW g n l ≤ 5^l ∧
    (1 : ℝ) ≤ (prodW g n l : ℝ) * wt (tailW g n l) ^ 2 := by
  induction l with
  | zero => norm_num [prodW, tailW, word, wt]
  | succ l ih =>
    obtain ⟨hlo,hhi,hw⟩ := ih (by omega)
    have hl : l+1 ≤ n := by omega
    obtain ⟨hx,hy⟩ := ht.small (n-(l+1)) (by omega)
    rw [rcu_prod g hl, rcu_cons g hl, wt_append, Nat.cast_mul]
    refine ⟨by rw [pow_succ']; exact Nat.mul_le_mul hx hlo,
      by rw [pow_succ']; exact Nat.mul_le_mul hy hhi, ?_⟩
    calc
      (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ ((g (n-(l+1)) : ℝ) * wt [g (n-(l+1))] ^ 2) *
          ((prodW g n l : ℝ) * wt (tailW g n l) ^ 2) :=
        mul_le_mul (rcu_letter _ hx hy) hw (by norm_num) (by positivity)
      _ = _ := by ring

theorem rcu_peak {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    {n l M : ℕ} (hn : n₀+l ≤ n) (hm : 1 ≤ M) (hc : Cut g n M l) :
    prodW g n l ≤ 5*M := by
  cases l with
  | zero =>
    have h0 : prodW g n 0 = 1 := by simp [prodW, tailW, word]
    omega
  | succ l =>
    rw [rcu_prod g (show l+1 ≤ n by omega)]
    exact Nat.mul_le_mul (ht.small _ (by omega)).2 (hc.2 l (Nat.lt_succ_self l))

theorem rcu_weight {P C d : ℕ} {w : ℝ} (hc : 1 ≤ C) (hw : 0 ≤ w)
    (hp : P ≤ 5*(C*d^2)) (h : (1 : ℝ) ≤ (P : ℝ)*w^2) :
    (1 : ℝ) ≤ 5*(C : ℝ)*d*w := by
  have hc' : (1 : ℝ) ≤ C := by exact_mod_cast hc
  have hp' : (P : ℝ) ≤ 5*((C : ℝ)*d^2) := by exact_mod_cast hp
  have hs : (1 : ℝ) ≤ (5*(C : ℝ)*d*w)^2 := by
    calc
      (1 : ℝ) ≤ (P : ℝ)*w^2 := h
      _ ≤ 5*((C : ℝ)*d^2)*w^2 := mul_le_mul_of_nonneg_right hp' (sq_nonneg _)
      _ ≤ (5*(C : ℝ))*(5*((C : ℝ)*d^2)*w^2) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      _ = _ := by ring
  by_contra! hlt
  have hpos := mul_pos (sub_pos.mpr hlt) (show 0 < 1+5*(C : ℝ)*d*w by positivity)
  nlinarith only [hs,hpos]

/-- Stop at the first suffix whose product exceeds the prescribed threshold. -/
theorem cut_exists {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    {n m C d : ℕ} (hn : n₀+spanW m ≤ n) (hc : 1 ≤ C) (hu : C ≤ 2^m)
    (hd : 1 ≤ d) (hv : d ≤ 2^m) :
    ∃ l ≤ spanW m, Cut g n (C*d^2) l ∧ C*d^2 < 5^l ∧
      (1 : ℝ) ≤ 5*(C : ℝ)*d*wt (tailW g n l) := by
  have hspan : C*d^2 < prodW g n (spanW m) := by
    calc
      C*d^2 ≤ 2^m*(2^m)^2 := Nat.mul_le_mul hu (Nat.pow_le_pow_left hv 2)
      _ = 2^(m+m*2) := by rw [pow_add, pow_mul]
      _ < 2^spanW m := Nat.pow_lt_pow_right (by decide) (by unfold spanW; omega)
      _ ≤ prodW g n (spanW m) := (rcu_bounds ht hn).1
  have hex : ∃ l, C*d^2 < prodW g n l := ⟨spanW m,hspan⟩
  let l := Nat.find hex
  have hl : l ≤ spanW m := Nat.find_min' hex hspan
  have hcut : Cut g n (C*d^2) l :=
    ⟨Nat.find_spec hex, fun j hj => le_of_not_gt (Nat.find_min hex hj)⟩
  have hnl : n₀+l ≤ n := by omega
  have hm : 1 ≤ C*d^2 := by
    simpa using Nat.mul_le_mul hc (Nat.pow_le_pow_left hd 2)
  obtain ⟨_,hhi,hw⟩ := rcu_bounds ht hnl
  exact ⟨l,hl,hcut,hcut.1.trans_le hhi,
    rcu_weight hc (wt_nonneg _) (rcu_peak ht hnl hm hcut) hw⟩

end RWord

namespace RWord

/-- Sum the bounds at each length that occurs, allowing empty length classes. -/
private theorem rct_mass {n₀ : ℕ} {g : ℕ → ℕ} {B r : ℝ}
    (hb : 0 < B) (hr : 0 < r) (hr1 : r < 1)
    (hm : ∀ l : ℕ, ∀ Z : Finset (List ℕ), (∀ z ∈ Z, ∃ n ≥ n₀, z = word g n l) →
      (∑ z ∈ Z, wt z) ≤ B * r^l)
    (Z : Finset (List ℕ)) (L : ℕ)
    (hz : ∀ z ∈ Z, L ≤ z.length ∧ ∃ n ≥ n₀, z = word g n z.length) :
    (∑ z ∈ Z, wt z) ≤ B * (r^L / (1-r)) := by
  let I := Finset.Ico L (Z.sup List.length + 1)
  have hmap : ∀ z ∈ Z, z.length ∈ I := by
    intro z h
    exact Finset.mem_Ico.mpr ⟨(hz z h).1, Nat.lt_succ_of_le (Finset.le_sup h)⟩
  calc
    (∑ z ∈ Z, wt z) = ∑ l ∈ I, ∑ z ∈ Z with z.length = l, wt z :=
      (Finset.sum_fiberwise_of_maps_to (g := List.length) hmap wt).symm
    _ ≤ ∑ l ∈ I, B * r^l := by
      apply Finset.sum_le_sum
      intro l _
      apply hm
      intro z h
      obtain ⟨hZ, hl⟩ := Finset.mem_filter.mp h
      rw [← hl]
      exact (hz z hZ).2
    _ = B * ∑ l ∈ I, r^l := (Finset.mul_sum _ _ _).symm
    _ ≤ B * (r^L / (1-r)) :=
      mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hr.le hr1) hb.le

/-- Count indices by the common tail word, then sum the mass over all lengths. -/
theorem mass_count {n₀ : ℕ} {g : ℕ → ℕ} {B r K : ℝ}
    (hb : 0 < B) (hr : 0 < r) (hr1 : r < 1) (hk : 0 ≤ K)
    (hm : ∀ l : ℕ, ∀ Z : Finset (List ℕ), (∀ z ∈ Z, ∃ n ≥ n₀, z = word g n l) →
      (∑ z ∈ Z, wt z) ≤ B * r^l)
    (S : Finset ℕ) (f : ℕ → ℕ) (L : ℕ)
    (hf : ∀ n ∈ S, L ≤ f n ∧ n₀ + f n ≤ n)
    (hc : ∀ n ∈ S, (((S.filter (fun m => tailW g m (f m) = tailW g n (f n))).card : ℕ) : ℝ)
      ≤ K * wt (tailW g n (f n))) :
    (S.card : ℝ) ≤ K * B * r^L / (1-r) := by
  let W := fun n => tailW g n (f n)
  have hZ : ∀ z ∈ S.image W, L ≤ z.length ∧ ∃ n ≥ n₀, z = word g n z.length := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hL, hn₀⟩ := hf n hn
    have hlen : (W n).length = f n := word_length _ _ _
    rw [hlen]
    exact ⟨hL, n - f n, by omega, rfl⟩
  calc
    (S.card : ℝ) ≤ K * ∑ z ∈ S.image W, wt z := by
      rw [Finset.card_eq_sum_card_image W S, Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
      exact hc n hn
    _ ≤ K * (B * (r^L / (1-r))) :=
      mul_le_mul_of_nonneg_left (rct_mass hb hr hr1 hm (S.image W) L hZ) hk
    _ = K * B * r^L / (1-r) := by rw [← mul_assoc, ← mul_div_assoc]

end RWord

namespace RWord

/-- Twice the signed area determined by three points of the walk. -/
private def rcDet (h : ℕ → ℕ) (n m k : ℕ) : ℤ :=
  ((h m : ℤ) - h n) * ((k : ℤ) - n) - ((h k : ℤ) - h n) * ((m : ℤ) - n)

private theorem rcStep {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    {i : ℕ} (hi : n₀ ≤ i) :
    (h i : ℤ) = ((h (i+1) : ℤ) - H) * g i - 2*i := by
  have hd : g i ∣ h i + 2*i := by
    rw [ht.coeff i hi]
    exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have he : h (i+1) * g i = h i + 2*i + H*g i := by
    rw [ht.step i hi, Nat.add_mul, Nat.div_mul_cancel hd]
  have hc : (h (i+1) : ℤ) * g i = (h i : ℤ) + 2*i + (H : ℤ)*g i := by
    exact_mod_cast he
  linarith only [hc]

private theorem rcStepDet {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    {n m k : ℕ} (hn : n₀ ≤ n) (hm : n₀ ≤ m) (hk : n₀ ≤ k)
    (em : g n = g m) (ek : g n = g k) :
    rcDet h n m k = (g n : ℤ) * rcDet h (n+1) (m+1) (k+1) := by
  unfold rcDet
  rw [rcStep ht hn, rcStep ht hm, rcStep ht hk, ← em, ← ek]
  push_cast
  ring

private theorem rcCons (g : ℕ → ℕ) (n l : ℕ) :
    word g n (l+1) = g n :: word g (n+1) l := by
  simp only [word, List.range'_succ, List.map_cons]

/-- A common sequence of divisors contracts the signed area by its product. -/
private theorem rcProduct {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    {n m k l : ℕ} (hn : n₀ ≤ n) (hm : n₀ ≤ m) (hk : n₀ ≤ k)
    (em : word g n l = word g m l) (ek : word g n l = word g k l) :
    rcDet h n m k = ((word g n l).prod : ℤ) * rcDet h (n+l) (m+l) (k+l) := by
  induction l generalizing n m k with
  | zero => simp [word]
  | succ l ih =>
    rw [rcCons, rcCons] at em ek
    obtain ⟨gm, wm⟩ := List.cons.inj em
    obtain ⟨gk, wk⟩ := List.cons.inj ek
    rw [rcStepDet ht hn hm hk gm gk, ih (n:=n+1) (m:=m+1) (k:=k+1)
        (by omega) (by omega) (by omega) wm wk,
      rcCons, List.prod_cons, Nat.cast_mul, mul_assoc,
      show n+1+l = n+(l+1) by omega, show m+1+l = m+(l+1) by omega,
      show k+1+l = k+(l+1) by omega]

private theorem rcSplit (g : ℕ → ℕ) {n j l : ℕ} (hn : l ≤ n) (hj : j ≤ l) :
    tailW g n l = word g (n-l) (l-j) ++ tailW g n j := by
  unfold tailW
  rw [← show n-l+(l-j) = n-j by omega, ← word_append, Nat.sub_add_cancel hj]

private theorem rcShorter {g : ℕ → ℕ} {n m j l : ℕ}
    (hn : l ≤ n) (hm : l ≤ m) (hj : j ≤ l) (h : tailW g n l = tailW g m l) :
    tailW g n j = tailW g m j := by
  rw [rcSplit g hn hj, rcSplit g hm hj] at h
  exact List.append_inj_right h (by simp)

private theorem rcBound {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    {N n m k : ℕ} (hn : n₀ ≤ n) (hm : n₀ ≤ m) (hk : n₀ ≤ k)
    (bn : n ≤ 3*N) (bm : m ≤ 3*N) (bk : k ≤ 3*N) :
    |rcDet h n m k| ≤ 72 * (N : ℤ)^2 := by
  have one (u v : ℕ) (hu : n₀ ≤ u) (bu : u ≤ 3*N) (bv : v ≤ 3*N) :
      |((h u : ℤ) - h n) * ((v : ℤ) - n)| ≤ 36 * (N : ℤ)^2 := by
    have un := (ht.bounds n hn).2
    have uu := (ht.bounds u hu).2
    have h1 : |(h u : ℤ) - h n| ≤ 12*N := abs_le.mpr ⟨by omega, by omega⟩
    have h2 : |(v : ℤ) - n| ≤ 3*N := abs_le.mpr ⟨by omega, by omega⟩
    rw [abs_mul]
    exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans
      (by apply le_of_eq; ring)
  exact (abs_sub _ _).trans ((add_le_add (one m k hm bm bk) (one k m hk bk bm)).trans
    (by apply le_of_eq; ring))

private theorem rcVanish {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    {N n m k l : ℕ} (hn : n₀+l ≤ n) (hm : n₀+l ≤ m) (hk : n₀+l ≤ k)
    (bn : n ≤ 3*N) (bm : m ≤ 3*N) (bk : k ≤ 3*N)
    (hw : 144*N^2 < prodW g n l) (em : tailW g n l = tailW g m l)
    (ek : tailW g n l = tailW g k l) : rcDet h n m k = 0 := by
  have h1 : n₀ ≤ n-l := by omega
  have h2 : n₀ ≤ m-l := by omega
  have h3 : n₀ ≤ k-l := by omega
  have hv := rcProduct ht h1 h2 h3 (l:=l) em ek
  rw [Nat.sub_add_cancel (by omega : l ≤ n), Nat.sub_add_cancel (by omega : l ≤ m),
    Nat.sub_add_cancel (by omega : l ≤ k)] at hv
  change rcDet h (n-l) (m-l) (k-l) = (prodW g n l : ℤ) * rcDet h n m k at hv
  have hb := rcBound ht h1 h2 h3 (N:=N) (by omega) (by omega) (by omega)
  have hp : 144*(N : ℤ)^2 < (prodW g n l : ℤ) := by exact_mod_cast hw
  have hp0 : 0 ≤ (prodW g n l : ℤ) := by positivity
  rw [hv, abs_mul, abs_of_nonneg hp0] at hb
  by_contra hx
  have hpos : 0 < |rcDet h n m k| := abs_pos.mpr hx
  have ha := le_mul_of_one_le_right hp0 (show 1 ≤ |rcDet h n m k| by omega)
  nlinarith only [ha, hb, hp, sq_nonneg (N : ℤ)]

/-- Any two long matching suffixes through the same endpoint give the same slope. -/
theorem hit_unique {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    {N n m k : ℕ} (hm : Hit n₀ g N n m) (hk : Hit n₀ g N n k) :
    sl h n m = sl h n k := by
  obtain ⟨_,bn,_,bm,nm,l,hn,hl,hp,em⟩ := hm
  obtain ⟨_,_,_,bk,nk,j,hn',hj,hp',ek⟩ := hk
  have hz : rcDet h n m k = 0 := by
    rcases le_total l j with hle|hle
    · exact rcVanish ht hn hl (by omega) bn bm bk hp em
        (rcShorter (by omega) (by omega) hle ek)
    · exact rcVanish ht hn' (by omega) hj bn bm bk hp'
        (rcShorter (by omega) (by omega) hle em) ek
  unfold rcDet at hz
  unfold sl
  have hm' : (m : ℚ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast nm.symm)
  have hk' : (k : ℚ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast nk.symm)
  apply (div_eq_div_iff hm' hk').mpr
  have he := congrArg (fun t : ℤ => (t : ℚ)) (sub_eq_zero.mp hz)
  push_cast at he
  exact he

end RWord

namespace RWord

private theorem rl_tail (g : ℕ → ℕ) {n l : ℕ} (hl : l ≤ n) :
    tailW g (n+1) (l+1) = tailW g n l ++ [g n] := by
  unfold tailW
  rw [Nat.add_sub_add_right, word_append, Nat.sub_add_cancel hl]
  simp [word, List.range']

private theorem rl_shift {H n₀ N n m : ℕ} {h g : ℕ → ℕ}
    (ht : Walk H n₀ h g) (hn : n ≤ 2*N) (hm : m ≤ 2*N)
    (hit : Hit n₀ g N n m) (hg : g n = g m) :
    Hit n₀ g N (n+1) (m+1) := by
  obtain ⟨hnN, _, hmN, _, hne, l, hln, hlm, hprod, hw⟩ := hit
  have hn₀ : n₀ ≤ n := by omega
  have hp := (ht.small n hn₀).1
  have en := rl_tail g (show l ≤ n by omega)
  have em := rl_tail g (show l ≤ m by omega)
  refine ⟨by omega, by omega, by omega, by omega, by omega, l+1,
    by omega, by omega, ?_, ?_⟩
  · unfold prodW at hprod ⊢
    rw [en, List.prod_append, List.prod_singleton]
    exact hprod.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  · rw [en, em, hw, hg]

private theorem rl_step {H n₀ n : ℕ} {h g : ℕ → ℕ}
    (ht : Walk H n₀ h g) (hn : n₀ ≤ n) :
    (h (n+1) : ℚ) = ((h n : ℚ) + 2*n) / (g n : ℚ) + H := by
  have hd : g n ∣ h n + 2*n := by
    rw [ht.coeff n hn]
    exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hg := (ht.small n hn).1
  have hz : (g n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ht.step n hn, Nat.cast_add, Nat.cast_div hd hz]
  push_cast
  rfl

private theorem rl_update {H n₀ N n m : ℕ} {h g : ℕ → ℕ}
    (ht : Walk H n₀ h g) (hit : Hit n₀ g N n m) (hg : g n = g m) :
    sl h (n+1) (m+1) = (sl h n m + 2) / (g n : ℚ) := by
  obtain ⟨_, _, _, _, hne, l, hln, hlm, _, _⟩ := hit
  have hn : n₀ ≤ n := by omega
  have hm : n₀ ≤ m := by omega
  have hpos := (ht.small n hn).1
  have hz : (g n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmn : (m : ℚ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  unfold sl
  rw [rl_step ht hm, rl_step ht hn, ← hg]
  push_cast
  rw [show (m : ℚ) + 1 - ((n : ℚ) + 1) = (m : ℚ) - n by ring]
  field_simp
  ring

private theorem rl_bounds {H n₀ N n m : ℕ} {h g : ℕ → ℕ}
    (ht : Walk H n₀ h g) (hn : n ≤ 2*N) (hm : m ≤ 2*N)
    (hit : Hit n₀ g N n m) :
    |sl h n m| ≤ 8*(N:ℚ) ∧ (sl h n m).den ≤ N := by
  obtain ⟨hnN, _, hmN, _, hne, l, hln, hlm, _, _⟩ := hit
  constructor
  · have hn' := (ht.bounds n (by omega)).2
    have hm' := (ht.bounds m (by omega)).2
    have hnq : (h n : ℚ) ≤ 8*(N : ℚ) := by
      exact_mod_cast (show h n ≤ 8*N by omega)
    have hmq : (h m : ℚ) ≤ 8*(N : ℚ) := by
      exact_mod_cast (show h m ≤ 8*N by omega)
    have hd : (1 : ℚ) ≤ |(m : ℚ) - n| := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hx : (n : ℚ) + 1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
        exact le_trans (by linarith : (1 : ℚ) ≤ (m : ℚ)-n) (le_abs_self _)
      · have hx : (m : ℚ) + 1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
        rw [abs_sub_comm]
        exact le_trans (by linarith : (1 : ℚ) ≤ (n : ℚ)-m) (le_abs_self _)
    rw [sl, abs_div]
    refine (div_le_self (abs_nonneg _) hd).trans (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [show (0:ℚ) ≤ h m by positivity]
    · linarith [show (0:ℚ) ≤ h n by positivity]
  · have hd : (sl h n m).den ∣ ((m : ℤ) - n).natAbs := by
      have hd' := Int.natAbs_dvd_natAbs.mpr
        (Rat.den_dvd ((h m : ℤ) - h n) ((m : ℤ) - n))
      simpa only [Int.natAbs_natCast, Rat.divInt_eq_div, Int.cast_sub,
        Int.cast_natCast, sl] using hd'
    exact (Nat.le_of_dvd (by omega) hd).trans (by omega)

/-- A repeated word can be extended by a matching next coefficient.
Uniqueness of the slope at the next index then links the chosen slopes. -/
theorem good_link {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    (hu : ∀ {N n m k : ℕ}, Hit n₀ g N n m → Hit n₀ g N n k → sl h n m = sl h n k)
    (N : ℕ) :
    ∃ a : ℕ → ℚ, (∀ n, Good n₀ g N n → |a n| ≤ 8*(N:ℚ) ∧ (a n).den ≤ N) ∧
      (∀ n, Good n₀ g N n → Good n₀ g N (n+1) → Link g a n) := by
  classical
  have pick : ∀ n, ∃ m, Good n₀ g N n →
      m ≤ 2*N ∧ Hit n₀ g N n m ∧ g n = g m := by
    intro n
    by_cases hgood : Good n₀ g N n
    · obtain ⟨m, hm⟩ := hgood.2
      exact ⟨m, fun _ => hm⟩
    · exact ⟨n, fun hn => (hgood hn).elim⟩
  choose k hk using pick
  refine ⟨fun n => sl h n (k n), ?_, ?_⟩
  · intro n hn
    obtain ⟨hm, hit, _⟩ := hk n hn
    exact rl_bounds ht hn.1 hm hit
  · intro n hn hn'
    obtain ⟨hm, hit, hg⟩ := hk n hn
    have hit' := rl_shift ht hn.1 hm hit hg
    exact (hu (hk (n+1) hn').2.1 hit').trans (rl_update ht hit hg)

end RWord

namespace RWord

private theorem rbo_link_mul {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    {a : ℕ → ℚ} {j : ℕ} (hj : n₀ ≤ j) (hl : Link g a j) :
    a (j+1) * (g j : ℚ) = a j + 2 := by
  have hg : (2 : ℚ) ≤ g j := by exact_mod_cast (ht.small j hj).1
  unfold Link at hl
  exact (eq_div_iff (by linarith : (g j : ℚ) ≠ 0)).mp hl

private theorem rbo_off_eq {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    {a : ℕ → ℚ} {j : ℕ} (hj : n₀ ≤ j) (hl : Link g a j) :
    (off h a (j+1) - H + a (j+1)) * (g j : ℚ) = off h a j := by
  have hd : g j ∣ h j + 2*j := by
    rw [ht.coeff j hj]
    exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hh : h (j+1) * g j = h j + 2*j + H * g j := by
    rw [ht.step j hj, Nat.add_mul, Nat.div_mul_cancel hd]
  have hq : (h (j+1) : ℚ) * g j = h j + 2*(j : ℚ) + (H : ℚ)*g j := by
    exact_mod_cast hh
  have ha := congrArg (fun x : ℚ => x * j) (rbo_link_mul ht hj hl)
  unfold off
  push_cast
  linarith only [hq, ha]

/-- Reserve one factor of two per step for the initial slope error. -/
private theorem rbo_slope {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    {a : ℕ → ℚ} {m i n : ℕ} (hi : n₀ ≤ i)
    (ha : |a i| ≤ 8 * ((2^m : ℕ) : ℚ))
    (hl : ∀ j, i ≤ j → j < n → Link g a j)
    {j : ℕ} (hj : i + m + 4 ≤ j) (hjn : j ≤ n) : |a j| ≤ 5/2 := by
  have aux : ∀ t, i ≤ t → t ≤ j → 2 * |a t| ≤ 4 + (2 : ℚ)^(j-t) := by
    intro t hit
    induction t, hit using Nat.le_induction with
    | base =>
      intro _
      have hp : 16 * (2 : ℚ)^m ≤ (2 : ℚ)^(j-i) := by
        calc
          _ = (2 : ℚ)^(m+4) := by rw [pow_add]; ring
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
      push_cast at ha
      linarith only [ha, hp]
    | succ t hit ih =>
      intro htj
      have prev := ih (by omega)
      rw [show j-t = j-(t+1)+1 by omega, pow_succ] at prev
      have hgi : n₀ ≤ t := hi.trans hit
      have hg : (2 : ℚ) ≤ g t := by exact_mod_cast (ht.small t hgi).1
      have hq : |a (t+1)| * (g t : ℚ) = |a t + 2| := by
        have hh := congrArg abs (rbo_link_mul ht hgi (hl t hit (by omega)))
        simpa only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (g t) : (0 : ℚ) ≤ _)] using hh
      have hb := mul_le_mul_of_nonneg_left hg (abs_nonneg (a (t+1)))
      have hc : |a t + 2| ≤ |a t| + 2 := by
        simpa using abs_add_le (a t) (2 : ℚ)
      linarith only [prev, hq, hb, hc]
  have hfinal := aux j (by omega) le_rfl
  rw [Nat.sub_self, pow_zero] at hfinal
  linarith only [hfinal]

/-- The interval 22 ≤ 4β ≤ 12H absorbs each new offset. Its error halves. -/
private theorem rbo_half {B C D A T E : ℚ}
    (hT : 7 ≤ T) (hD : 2 ≤ D) (hD' : D ≤ 5)
    (hA : |A| ≤ 5/2) (hE : 0 ≤ E) (hstep : (C-T+A)*D = B)
    (hB : 22 - E*2 ≤ 4*B ∧ 4*B ≤ 12*T + E*2) :
    22 - E ≤ 4*C ∧ 4*C ≤ 12*T + E := by
  have hd : 0 < D := by linarith only [hD]
  have ht : 0 ≤ T := by linarith only [hT]
  have het := mul_le_mul_of_nonneg_left hD hE
  have htd := mul_le_mul_of_nonneg_right hT hd.le
  have hdt := mul_le_mul_of_nonneg_left hD ht
  have hal := mul_le_mul_of_nonneg_right (abs_le.mp hA).1 hd.le
  have hau := mul_le_mul_of_nonneg_right (abs_le.mp hA).2 hd.le
  constructor
  · apply le_of_mul_le_mul_right _ hd
    linarith only [hstep, hB.1, het, htd, hau, hD']
  · apply le_of_mul_le_mul_right _ hd
    linarith only [hstep, hB.2, het, htd, hdt, hal, hD]

private theorem rbo_initial {A B J T M E : ℚ}
    (hA : |A| ≤ 5/2) (hB : 0 ≤ B) (hB' : B ≤ 4*J)
    (hJ : 0 ≤ J) (hJ' : J ≤ 2*M) (hT : 7 ≤ T)
    (hM : 1 ≤ M) (hE : 64*M ≤ E) :
    22 - E ≤ 4*(B - A*J) ∧ 4*(B - A*J) ≤ 12*T + E := by
  have hal := mul_le_mul_of_nonneg_right (abs_le.mp hA).1 hJ
  have hau := mul_le_mul_of_nonneg_right (abs_le.mp hA).2 hJ
  constructor
  · linarith only [hau, hB, hJ', hM, hE]
  · linarith only [hal, hB', hJ', hM, hE, hT]

theorem link_nice {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    {a : ℕ → ℚ} {m i n : ℕ} (hi : n₀ ≤ i) (hn : n ≤ 2*2^m)
    (hlen : i + spanW m ≤ n)
    (hb : ∀ j, i ≤ j → j ≤ n → |a j| ≤ 8*((2^m : ℕ):ℚ) ∧ (a j).den ≤ 2^m)
    (hl : ∀ j, i ≤ j → j < n → Link g a j) :
    Nice H (2^m) h a n := by
  unfold spanW at hlen
  let k := i+m+4
  have hik : i ≤ k := by unfold k; omega
  have hkn : k + (m+6) ≤ n := by unfold k; omega
  have hH : (7 : ℚ) ≤ H := by exact_mod_cast ht.Hge
  have hA : ∀ j, k ≤ j → j ≤ n → |a j| ≤ 5/2 := by
    intro j hj hjn
    exact rbo_slope ht hi (hb i le_rfl (by omega)).1 hl hj hjn
  have hβ : ∀ j, k ≤ j → j ≤ n →
      22 - (2 : ℚ)^(n-j) ≤ 4 * off h a j ∧
      4 * off h a j ≤ 12*(H : ℚ) + (2 : ℚ)^(n-j) := by
    intro j hkj
    induction j, hkj using Nat.le_induction with
    | base =>
      intro hnk
      have hb0 : (h k : ℚ) ≤ 4*(k : ℚ) := by
        exact_mod_cast (ht.bounds k (hi.trans hik)).2
      have hk0 : (k : ℚ) ≤ 2*(2 : ℚ)^m := by exact_mod_cast hnk.trans hn
      have he : 64*(2 : ℚ)^m ≤ (2 : ℚ)^(n-k) := by
        calc
          _ = (2 : ℚ)^(m+6) := by rw [pow_add]; ring
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
      exact rbo_initial (hA k le_rfl hnk) (Nat.cast_nonneg _) hb0
        (Nat.cast_nonneg _) hk0 hH (one_le_pow₀ (by norm_num)) he
    | succ j hkj ih =>
      intro hjn
      have prev := ih (by omega)
      rw [show n-j = n-(j+1)+1 by omega, pow_succ] at prev
      have hj := hik.trans hkj
      have hj₀ := hi.trans hj
      have hg : (2 : ℚ) ≤ g j := by exact_mod_cast (ht.small j hj₀).1
      have hg' : (g j : ℚ) ≤ 5 := by exact_mod_cast (ht.small j hj₀).2
      exact rbo_half hH hg hg' (hA (j+1) (by omega) hjn)
        (by positivity) (rbo_off_eq ht hj₀ (hl j hj (by omega))) prev
  have hoff := hβ n (by omega) le_rfl
  rw [Nat.sub_self, pow_zero] at hoff
  refine ⟨?_, ?_, ?_, (hb n (by omega) le_rfl).2⟩
  · linarith only [hA n (by omega) le_rfl]
  · linarith only [hoff.1]
  · linarith only [hoff.2, hH]

end RWord

namespace RWord

private lemma rsm_den {g : ℕ → ℕ} {a : ℕ → ℚ} {j : ℕ}
    (link : Link g a j) (pos : 0 < g j) : (a j).den ∣ (a (j+1)).den := by
  have hg : (g j : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  have e : a j = a (j+1) * (g j : ℚ) - 2 := by
    unfold Link at link
    rw [(eq_div_iff hg).mp link, add_sub_cancel_right]
  rw [e, Rat.sub_ofNat_den]
  simpa using Rat.mul_den_dvd (a (j+1)) (g j : ℚ)

-- The factor B remains after clearing the denominator, even if the two
-- factorials share prime factors.
private lemma rsm_clear {q : ℚ} {i B : ℕ} (hm : q.den * B ∣ i) :
    ∃ w : ℤ, q * (i : ℚ) = (↑(w * (B : ℤ)) : ℚ) := by
  obtain ⟨u, hu⟩ := hm
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have hq : q * (q.den : ℚ) = q.num := ((div_eq_iff hd).mp q.num_div_den).symm
  refine ⟨q.num * u, ?_⟩
  rw [hu]
  push_cast
  rw [← hq]
  ring

private lemma rsm_point {H n₀ N i : ℕ} {h g : ℕ → ℕ} {a : ℕ → ℚ}
    (ht : Walk H n₀ h g) (hstart : n₀ ≤ i) (hnice : Nice H N h a i)
    (hm : (a i).den * (4*H).factorial ∣ i) : False := by
  let B := (4*H).factorial
  obtain ⟨w, hw⟩ := rsm_clear hm
  let b : ℤ := (h i : ℤ) - w * (B : ℤ)
  have he : off h a i = (b : ℚ) := by
    unfold off b B
    rw [hw, Int.cast_sub, Int.cast_natCast]
  obtain ⟨_, hlo, hhi, _⟩ := hnice
  rw [he] at hlo hhi
  have hb : (5 : ℤ) < b := by exact_mod_cast hlo
  have hu : b ≤ 4 * (H : ℤ) := by exact_mod_cast hhi
  let c := b.toNat
  have hc : 5 < c := by unfold c; omega
  have hcu : c ≤ 4 * H := by unfold c; omega
  have hcb : (c : ℤ) = b := by unfold c; omega
  have hcB : c ∣ B := Nat.dvd_factorial (by omega) hcu
  have hci : c ∣ i := dvd_trans (dvd_mul_of_dvd_right hcB _) hm
  have hcB' : (c : ℤ) ∣ (B : ℤ) := by exact_mod_cast hcB
  have hch' : (c : ℤ) ∣ (h i : ℤ) := by
    have e : (h i : ℤ) = (c : ℤ) + w * B := by rw [hcb]; unfold b; ring
    rw [e]
    exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right hcB' _)
  have hch : c ∣ h i := by exact_mod_cast hch'
  have hcg : c ∣ g i := by
    rw [ht.coeff i hstart]
    exact Nat.dvd_gcd hch (dvd_mul_of_dvd_right hci _)
  obtain ⟨hg, hg'⟩ := ht.small i hstart
  exact (not_lt_of_ge ((Nat.le_of_dvd (by omega) hcg).trans hg')) hc

theorem small_absurd {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g) (D : ℕ) :
    ∃ L : ℕ, ∀ {N n : ℕ} {a : ℕ → ℚ}, n₀+L ≤ n → Track H N h g a n L →
      (a n).den ≤ D → False := by
  let L := D.factorial * (4*H).factorial
  have hL : 0 < L := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine ⟨L, ?_⟩
  intro N n a hlong tr hend
  let i := L * (n/L)
  have hilo : n-L ≤ i := by
    have hrem := Nat.mod_lt n hL
    have hdiv := Nat.mod_add_div n L
    unfold i
    omega
  have hihi : i ≤ n := Nat.mul_div_le n L
  have hstart : n₀ ≤ i := by omega
  have advance (k : ℕ) (hk : i+k ≤ n) : (a i).den ∣ (a (i+k)).den := by
    induction k with
    | zero => exact dvd_refl _
    | succ k ih =>
      have link := tr.2 (i+k) (by omega) (by omega)
      have hp := (ht.small (i+k) (by omega)).1
      exact dvd_trans (ih (by omega)) (rsm_den link (by omega))
  have hdvd := advance (n-i) (by omega)
  rw [show i+(n-i) = n by omega] at hdvd
  have hd := (Nat.le_of_dvd (a n).den_pos hdvd).trans hend
  have hd' := Nat.dvd_factorial (a i).den_pos hd
  apply rsm_point ht hstart (tr.1 i hilo hihi)
  exact dvd_trans (Nat.mul_dvd_mul_right hd' _) (dvd_mul_right L (n/L))

end RWord

namespace RWord

private theorem rsa_cons (g : ℕ → ℕ) {n l : ℕ} (h : l + 1 ≤ n) :
    tailW g n (l + 1) = g (n - (l + 1)) :: tailW g n l := by
  unfold tailW word
  rw [List.range'_succ, List.map_cons, show n - (l + 1) + 1 = n - l by omega]

private theorem rsa_step {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    {a : ℕ → ℚ} {i : ℕ} (hi : n₀ ≤ i) (hl : Link g a i) :
    (g i : ℚ) * a (i+1) = a i + 2 ∧
    (g i : ℚ) * off h a (i+1) = off h a i + (H - a (i+1)) * g i := by
  have hg : (g i : ℚ) ≠ 0 := by
    have hb := (ht.small i hi).1
    exact_mod_cast (show g i ≠ 0 by omega)
  have ha : (g i : ℚ) * a (i+1) = a i + 2 := by
    rw [mul_comm]
    exact (eq_div_iff hg).mp hl
  refine ⟨ha, ?_⟩
  have hd : g i ∣ h i + 2*i := by
    rw [ht.coeff i hi]
    exact Nat.dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have hx : h (i+1) * g i = h i + 2*i + H * g i := by
    rw [ht.step i hi, Nat.add_mul, Nat.div_mul_cancel hd]
  have hx' : (h (i+1) : ℚ) * g i = h i + 2*(i : ℚ) + H * (g i : ℚ) := by
    exact_mod_cast hx
  unfold off
  push_cast
  linear_combination hx' - (i : ℚ) * ha

private theorem rsa_shorten {H N n l : ℕ} {h g : ℕ → ℕ} {a : ℕ → ℚ}
    (t : Track H N h g a n (l+1)) : Track H N h g a n l :=
  ⟨fun i hi hj => t.1 i (by omega) hj, fun i hi hj => t.2 i (by omega) hj⟩

-- The slope difference contracts first. Once the slopes agree, the same exact
-- identity holds for the offsets because the inhomogeneous terms cancel.
private theorem rsa_transport {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    {N n m l : ℕ} {a : ℕ → ℚ} (hn : n₀+l ≤ n) (hm : n₀+l ≤ m)
    (tn : Track H N h g a n l) (tm : Track H N h g a m l)
    (hw : tailW g n l = tailW g m l) :
    (prodW g n l : ℚ) * (a n - a m) = a (n-l) - a (m-l) ∧
    (a n = a m → (prodW g n l : ℚ) * (off h a n - off h a m) =
      off h a (n-l) - off h a (m-l)) := by
  induction l with
  | zero => simp [prodW, tailW, word]
  | succ l ih =>
    rw [rsa_cons g (by omega), rsa_cons g (n := m) (by omega)] at hw
    obtain ⟨he, hw'⟩ := List.cons.inj hw
    obtain ⟨ha, hb⟩ := ih (by omega) (by omega) (rsa_shorten tn) (rsa_shorten tm) hw'
    have en : n - (l+1) + 1 = n - l := by omega
    have em : m - (l+1) + 1 = m - l := by omega
    obtain ⟨an, bn⟩ := rsa_step ht (by omega) (tn.2 (n-(l+1)) le_rfl (by omega))
    obtain ⟨am, bm⟩ := rsa_step ht (by omega) (tm.2 (m-(l+1)) le_rfl (by omega))
    rw [en] at an bn
    rw [em, ← he] at am bm
    have ep : prodW g n (l+1) = g (n-(l+1)) * prodW g n l := by
      unfold prodW
      rw [rsa_cons g (by omega), List.prod_cons]
    rw [ep, Nat.cast_mul]
    constructor
    · rw [mul_assoc, ha, mul_sub, an, am]
      ring
    · intro eq
      have eq' : a (n-l) = a (m-l) := by
        rw [eq, sub_self, mul_zero] at ha
        exact sub_eq_zero.mp ha.symm
      rw [mul_assoc, hb eq, mul_sub, bn, bm, eq']
      ring

-- A nonzero difference has a nonzero integral numerator after clearing
-- denominators. The product bound rules it out without reducing the offsets.
private theorem rsa_unique {x y : ℚ} {d e p b : ℕ}
    (hd : 0 < d) (he : 0 < e)
    (hx : ∃ u : ℤ, x * (d : ℚ) = u) (hy : ∃ v : ℤ, y * (e : ℚ) = v)
    (hb : |(p : ℚ) * (x - y)| ≤ b) (hp : b * (d * e) < p) : x = y := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  let z : ℤ := u * e - v * d
  have hz : (x-y) * ((d : ℚ) * e) = z := by
    dsimp [z]
    push_cast
    rw [← hu, ← hv]
    ring
  by_contra hne
  have hnz : z ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hz
    exact (mul_ne_zero (sub_ne_zero.mpr hne) (by positivity)) hz
  have h1 : (1 : ℤ) ≤ |z| := by
    have h0 := abs_pos.mpr hnz
    omega
  have h2 : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast h1
  rw [← hz, abs_mul, abs_of_nonneg (show 0 ≤ (d : ℚ) * e by positivity)] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℚ) p)
  rw [mul_one, ← mul_assoc] at h3
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p)] at hb
  have h4 : (p : ℚ) ≤ b * ((d : ℚ) * e) :=
    h3.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  exact hp.not_ge (by exact_mod_cast h4)

private theorem rsa_off (h : ℕ → ℕ) (a : ℕ → ℚ) (n : ℕ) :
    ∃ z : ℤ, off h a n * ((a n).den : ℚ) = z := by
  refine ⟨(h n : ℤ) * (a n).den - (a n).num * n, ?_⟩
  unfold off
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

theorem track_same {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    {N n m l : ℕ} {a : ℕ → ℚ} (hn : n₀+l ≤ n) (hm : n₀+l ≤ m)
    (tn : Track H N h g a n l) (tm : Track H N h g a m l)
    (hw : tailW g n l = tailW g m l)
    (pn : scale H * (a n).den^2 < prodW g n l)
    (pm : scale H * (a m).den^2 < prodW g m l) :
    a n = a m ∧ off h a n = off h a m := by
  have ep : prodW g n l = prodW g m l := by unfold prodW; rw [hw]
  rw [← ep] at pm
  have hs : 4*H ≤ scale H := by
    unfold scale
    nlinarith [ht.Hge]
  have hp : 4*H * ((a n).den * (a m).den) < prodW g n l := by
    rcases le_total (a n).den (a m).den with hle | hle
    · rw [pow_two] at pm
      exact lt_of_le_of_lt (Nat.mul_le_mul hs (Nat.mul_le_mul_right _ hle)) pm
    · rw [pow_two] at pn
      exact lt_of_le_of_lt (Nat.mul_le_mul hs (Nat.mul_le_mul_left _ hle)) pn
  obtain ⟨ha, hb⟩ := rsa_transport ht hn hm tn tm hw
  obtain ⟨ax, bx, cx, _⟩ := tn.1 (n-l) le_rfl (Nat.sub_le ..)
  obtain ⟨ay, by', cy, _⟩ := tm.1 (m-l) le_rfl (Nat.sub_le ..)
  have hh : (7 : ℚ) ≤ H := by exact_mod_cast ht.Hge
  have eq : a n = a m := by
    refine rsa_unique (a n).den_pos (a m).den_pos
      ⟨_, Rat.mul_den_eq_num _⟩ ⟨_, Rat.mul_den_eq_num _⟩ ?_ hp
    rw [ha]
    push_cast
    exact (abs_sub _ _).trans (by linarith)
  refine ⟨eq, rsa_unique (a n).den_pos (a m).den_pos
    (rsa_off h a n) (rsa_off h a m) ?_ hp⟩
  rw [hb eq]
  push_cast
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end RWord

namespace RWord

private theorem rfi_gap {h : ℕ → ℕ} {q : ℚ} {i j : ℕ} (hij : i < j)
    (heq : (h j : ℚ) - q * j = (h i : ℚ) - q * i) :
    q.den ≤ j - i := by
  have hq : q = Rat.divInt ((h j : ℤ) - h i) (j - i : ℕ) := by
    rw [Rat.divInt_eq_div]
    push_cast [Nat.cast_sub hij.le]
    have hlt : (i : ℚ) < j := by exact_mod_cast hij
    apply (eq_div_iff (sub_ne_zero.mpr hlt.ne')).2
    rw [mul_sub]
    linarith only [heq]
  apply Nat.le_of_dvd (Nat.sub_pos_of_lt hij)
  rw [hq]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

theorem same_fibre {N n : ℕ} {h : ℕ → ℕ} {a : ℕ → ℚ} (S : Finset ℕ) (hn : n ∈ S)
    (hd : (a n).den ≤ N)
    (hs : ∀ k ∈ S, k ∈ band N ∧ a k = a n ∧ off h a k = off h a n) :
    S.card * (a n).den ≤ 2*N := by
  have hline (k : ℕ) (hk : k ∈ S) : (h k : ℚ) - a n * k = off h a n := by
    have e := (hs k hk).2.2
    unfold off at e
    rw [(hs k hk).2.1] at e
    exact e
  have hb := Finset.mem_Icc.mp (hs n hn).1
  have hN : N ≤ 2*N := hb.1.trans hb.2
  calc
    S.card * (a n).den = (S ×ˢ Finset.range (a n).den).card := by
      rw [Finset.card_product, Finset.card_range]
    _ ≤ (Finset.Ico N (2*N + (a n).den)).card := by
      apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 + p.2)
      · rintro ⟨k, u⟩ hk
        obtain ⟨hks, hu⟩ := Finset.mem_product.mp hk
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hs k hks).1
        exact Finset.mem_Ico.mpr ⟨hlo.trans (Nat.le_add_right k u),
          Nat.add_lt_add_of_le_of_lt hhi (Finset.mem_range.mp hu)⟩
      · rintro ⟨i, u⟩ hi ⟨j, v⟩ hj heq
        obtain ⟨his, hu⟩ := Finset.mem_product.mp hi
        obtain ⟨hjs, hv⟩ := Finset.mem_product.mp hj
        have hul : u < (a n).den := Finset.mem_range.mp hu
        have hvl : v < (a n).den := Finset.mem_range.mp hv
        change i + u = j + v at heq
        rcases lt_trichotomy i j with hlt | he | hgt
        · have := rfi_gap hlt ((hline j hjs).trans (hline i his).symm)
          omega
        · exact Prod.ext he (show u = v by omega)
        · have := rfi_gap hgt ((hline i his).trans (hline j hjs).symm)
          omega
    _ = (a n).den + N := by
      rw [Nat.card_Ico, Nat.add_comm (2*N), Nat.add_sub_assoc hN]
      omega
    _ ≤ 2*N := by omega

end RWord

namespace RWord

theorem rbd_bad_mem {n₀ N x : ℕ} {g : ℕ → ℕ} (hx : x ∈ bad n₀ g N) :
    (N ≤ x ∧ x ≤ 2*N) ∧ ¬ Good n₀ g N x := by
  classical
  simpa only [bad, band, Finset.mem_filter, Finset.mem_Icc] using hx

theorem bad_fibre {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    {N : ℕ} {f : ℕ → ℕ}
    (hf : ∀ n ∈ bad n₀ g N, n₀ + f n ≤ n ∧ 144*N^2 < prodW g n (f n))
    (n : ℕ) (hn : n ∈ bad n₀ g N) :
    ((bad n₀ g N).filter (fun m => tailW g m (f m) = tailW g n (f n))).card ≤ 4 := by
  classical
  have hnP := (hf n hn).2
  apply le_trans _ (show (Finset.Icc (2 : ℕ) 5).card ≤ 4 by decide)
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · intro x hx
    obtain ⟨hx', _⟩ := Finset.mem_filter.mp hx
    have hx0 := (hf x hx').1
    exact Finset.mem_Icc.mpr (ht.small x (by omega))
  · intro x hx y hy hxy
    obtain ⟨hx', hxn⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy', hyn⟩ := Finset.mem_filter.mp hy
    obtain ⟨⟨hxL, hxU⟩, hxBad⟩ := rbd_bad_mem hx'
    obtain ⟨⟨hyL, hyU⟩, _⟩ := rbd_bad_mem hy'
    have hx0 := (hf x hx').1
    have hxP : 144*N^2 < prodW g x (f x) := by
      rw [prodW, hxn]
      exact hnP
    have hy0 := (hf y hy').1
    have hw := hxn.trans hyn.symm
    have hl : f x = f y := by
      simpa only [tailW, word_length] using congrArg List.length hw
    rw [← hl] at hy0 hw
    by_contra hne
    exact hxBad ⟨hxU, y, hyU,
      ⟨hxL, by omega, hyL, by omega, hne, f x, hx0, hy0, hxP, hw⟩, hxy⟩

end RWord

namespace RWord

/-- Endpoints with a full neighborhood of repeated coefficient words. -/
noncomputable def clean (n₀ : ℕ) (g : ℕ → ℕ) (N w : ℕ) : Finset ℕ :=
  Finset.Icc (N + 2*w) (2*N) \
    (((bad n₀ g N) ×ˢ Finset.range (2*w+1)).image (fun p => p.1 + p.2))

theorem clean_size (n₀ : ℕ) (g : ℕ → ℕ) (N w : ℕ) :
    N + 1 ≤ 2*w + (clean n₀ g N w).card + (bad n₀ g N).card * (2*w+1) := by
  let S := Finset.Icc (N+2*w) (2*N)
  let V := (bad n₀ g N) ×ˢ Finset.range (2*w+1)
  let U := V.image (fun p => p.1 + p.2)
  have hs : S ⊆ (S \ U) ∪ U := by
    intro i hi
    by_cases e : i ∈ U
    · exact Finset.mem_union_right _ e
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,e⟩)
  have hu : U.card ≤ (bad n₀ g N).card * (2*w+1) := by
    apply (Finset.card_image_le (s := V)).trans
    unfold V
    rw [Finset.card_product, Finset.card_range]
  have hc : S.card ≤ (clean n₀ g N w).card + (bad n₀ g N).card * (2*w+1) :=
    (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hu _))
  unfold S at hc
  rw [Nat.card_Icc] at hc
  omega

theorem clean_spec {n₀ N w n : ℕ} {g : ℕ → ℕ} (hn : n ∈ clean n₀ g N w) :
    N + 2*w ≤ n ∧ n ≤ 2*N ∧
    ∀ i, n-2*w ≤ i → i ≤ n → Good n₀ g N i := by
  classical
  obtain ⟨hi, hm⟩ := Finset.mem_sdiff.mp hn
  obtain ⟨hlo, hup⟩ := Finset.mem_Icc.mp hi
  refine ⟨hlo, hup, ?_⟩
  intro i hil hiu
  by_contra hbad
  have hmem : i ∈ bad n₀ g N := by
    unfold bad band
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hbad⟩
  exact hm (Finset.mem_image.mpr ⟨(i, n-i), Finset.mem_product.mpr
    ⟨hmem, Finset.mem_range.mpr (by change n-i < 2*w+1; omega)⟩,
    by change i+(n-i)=n; omega⟩)

theorem track_shorten {H N : ℕ} {h g : ℕ → ℕ} {a : ℕ → ℚ} {n w l : ℕ}
    (ht : Track H N h g a n w) (hl : l ≤ w) : Track H N h g a n l := by
  exact ⟨fun i hi hu => ht.1 i (by omega) hu, fun i hi hu => ht.2 i (by omega) hu⟩

end RWord

namespace RWord

/-- Bound endpoints which fail to have an equally labelled partner with
a sufficiently large common suffix. For one word there are at most
four such endpoints, distinguished by their next divisor. -/
theorem bad_estimate {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    {B r : ℝ} (hb : 0 < B) (hr : 0 < r) (hr1 : r < 1)
    (hm : ∀ l : ℕ, ∀ Z : Finset (List ℕ), (∀ z ∈ Z, ∃ n ≥ n₀, z = word g n l) →
      (∑ z ∈ Z, wt z) ≤ B * r^l)
    {t N : ℕ} (hN : N = 2^(3*t)) (hbig : 144 ≤ N) (hroom : n₀ + spanW (3*t) ≤ N) :
    ((bad n₀ g N).card : ℝ) ≤ 2880 * N * B * r^t / (1-r) := by
  classical
  have hpos : 0 < N := by omega
  have cuts : ∀ n : ℕ, ∃ l : ℕ, n ∈ bad n₀ g N →
      t ≤ l ∧ n₀ + l ≤ n ∧ 144*N^2 < prodW g n l ∧
      (1 : ℝ) ≤ 720 * N * wt (tailW g n l) := by
    intro n
    by_cases hn : n ∈ bad n₀ g N
    · have hlow : N ≤ n := by
        unfold bad band at hn
        exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      obtain ⟨l, hl, hc, hlt, hw⟩ := cut_exists ht
        (n := n) (m := 3*t) (C := 144) (d := N) (by omega) (by decide)
        (hN ▸ hbig) hpos (le_of_eq hN)
      have ht5 : 5^t ≤ N := by
        rw [hN, pow_mul]
        exact Nat.pow_le_pow_left (by decide) t
      have hsq : N ≤ 144*N^2 := by
        calc
          N ≤ N^2 := by nlinarith
          _ ≤ _ := by omega
      have hh : t ≤ l := by
        by_contra! hh
        have := Nat.pow_le_pow_right (show 0 < 5 by decide) hh.le
        omega
      refine ⟨l, fun _ => ⟨hh, by omega, hc.1, ?_⟩⟩
      norm_num at hw
      exact hw
    · exact ⟨0, fun e => (hn e).elim⟩
  choose f hf using cuts
  apply mass_count hb hr hr1 (by positivity) hm (bad n₀ g N) f t
  · intro n hn
    exact ⟨(hf n hn).1, (hf n hn).2.1⟩
  · intro n hn
    have h4 := bad_fibre ht (N := N) (f := f)
      (fun i hi => ⟨(hf i hi).2.1,(hf i hi).2.2.1⟩) n hn
    have hh : ((((bad n₀ g N).filter (fun m => tailW g m (f m) =
        tailW g n (f n))).card : ℕ) : ℝ) ≤ 4 := by exact_mod_cast h4
    linarith only [hh,(hf n hn).2.2.2]

/-- The same counting argument at the denominator of each individual
line. Distinct occurrences now lie in one residue class modulo that
denominator, paying for the increased weight of the shorter word. -/
theorem track_estimate {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g)
    {B r : ℝ} (hb : 0 < B) (hr : 0 < r) (hr1 : r < 1)
    (hm : ∀ l : ℕ, ∀ Z : Finset (List ℕ), (∀ z ∈ Z, ∃ n ≥ n₀, z = word g n l) →
      (∑ z ∈ Z, wt z) ≤ B * r^l)
    {a : ℕ → ℚ} {K m N : ℕ} (hN : N = 2^m) (hbig : scale H ≤ N)
    (S : Finset ℕ)
    (hs : ∀ n ∈ S, n ∈ band N ∧ n₀ + spanW m ≤ n ∧
      Track H N h g a n (spanW m) ∧ 5^K < (a n).den) :
    (S.card : ℝ) ≤ 10 * (scale H : ℝ) * N * B * r^K / (1-r) := by
  classical
  have hscale : 1 ≤ scale H := by unfold scale; nlinarith [ht.Hge]
  have cuts : ∀ n : ℕ, ∃ l : ℕ, n ∈ S →
      K ≤ l ∧ n₀ + l ≤ n ∧ Track H N h g a n l ∧
      scale H * (a n).den^2 < prodW g n l ∧
      (1 : ℝ) ≤ 5 * (scale H : ℝ) * (a n).den * wt (tailW g n l) := by
    intro n
    by_cases hn : n ∈ S
    · obtain ⟨_, hrm, tr, hd⟩ := hs n hn
      have hdN := (tr.1 n (Nat.sub_le ..) le_rfl).2.2.2
      obtain ⟨l,hl,hc,hlt,hw⟩ := cut_exists ht hrm hscale (hbig.trans_eq hN)
        (a n).den_pos (hdN.trans_eq hN)
      have hsq : (a n).den ≤ scale H * (a n).den^2 := by
        exact le_trans (show (a n).den ≤ (a n).den^2 by nlinarith)
          (Nat.le_mul_of_pos_left _ hscale)
      have hkl : K ≤ l := by
        by_contra! hbad
        have := Nat.pow_le_pow_right (show 0 < 5 by decide) hbad.le
        omega
      exact ⟨l, fun _ => ⟨hkl, by omega, track_shorten tr hl, hc.1, hw⟩⟩
    · exact ⟨0, fun e => (hn e).elim⟩
  choose f hf using cuts
  apply mass_count hb hr hr1 (by positivity) hm S f K
  · intro n hn
    exact ⟨(hf n hn).1, (hf n hn).2.1⟩
  · intro n hn
    let F := S.filter (fun i => tailW g i (f i) = tailW g n (f n))
    obtain ⟨_, hrn, tn, pn, wn⟩ := hf n hn
    have hfn : n ∈ F := Finset.mem_filter.mpr ⟨hn,rfl⟩
    have hd := (tn.1 n (Nat.sub_le ..) le_rfl).2.2.2
    have hfi : F.card * (a n).den ≤ 2*N := by
      apply same_fibre (h := h) (a := a) F hfn hd
      intro i hi
      obtain ⟨hiS,he⟩ := Finset.mem_filter.mp hi
      have hl : f i = f n := by
        simpa only [tailW,word_length] using congrArg List.length he
      obtain ⟨_,hri,ti,pi,_⟩ := hf i hiS
      rw [hl] at hri ti pi he
      exact ⟨(hs i hiS).1, track_same ht hri hrn ti tn he pi pn⟩
    have hfr : (F.card : ℝ) * (a n).den ≤ 2 * N := by exact_mod_cast hfi
    have hw := wt_nonneg (tailW g n (f n))
    change (F.card : ℝ) ≤ _
    calc
      (F.card : ℝ) ≤ F.card * (5 * (scale H : ℝ) * (a n).den * wt (tailW g n (f n))) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) wn
      _ = ((F.card : ℝ) * (a n).den) * (5 * (scale H : ℝ) * wt (tailW g n (f n))) := by ring
      _ ≤ (2 * (N : ℝ)) * (5 * (scale H : ℝ) * wt (tailW g n (f n))) :=
        mul_le_mul_of_nonneg_right hfr (by positivity)
      _ = _ := by ring

end RWord

namespace RWord

open Filter

private theorem rlm_small {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (a b : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, (a * (t : ℝ) + b) * r ^ t < ε := by
  have h := ((tendsto_self_mul_const_pow_of_lt_one hr.le hr1).const_mul a).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul b)
  have he' : a * 0 + b * 0 < ε := by simpa using he
  filter_upwards [h.eventually (gt_mem_nhds he')] with t ht
  rw [add_mul, mul_assoc]
  exact ht

theorem big_choice {B r : ℝ} (hb : 0 < B) (hr : 0 < r) (hr1 : r < 1)
    (A L : ℕ) :
    ∃ t : ℕ, A ≤ 2^(3*t) ∧ L ≤ spanW (3*t) ∧ A + 8 * spanW (3*t) ≤ 2^(3*t) ∧
      (2 * (spanW (3*t) : ℝ) + 1) * (2880 * B * r^t / (1-r)) < 1/4 := by
  have hp : 0 < 2880 * B / (1-r) := div_pos (by positivity) (sub_pos.mpr hr1)
  have hu := rlm_small hr hr1 60 81 (div_pos (by norm_num : (0 : ℝ) < 1/4) hp)
  have hv := rlm_small (by norm_num : (0 : ℝ) < 1/8) (by norm_num) 240
    ((A : ℝ) + 320) (by norm_num : (0 : ℝ) < 1/4)
  obtain ⟨t, ht, hs, hw⟩ := ((eventually_ge_atTop L).and (hv.and hu)).exists
  rw [div_pow, one_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < 8^t)] at hs
  have hsize : A + 8 * spanW (3*t) ≤ 2^(3*t) := by
    have he : 240 * (t : ℝ) + A + 320 ≤ 8^t := by
      linarith [show (0 : ℝ) < 8^t by positivity]
    have hn : 240 * t + A + 320 ≤ 8^t := by exact_mod_cast he
    rw [pow_mul]
    change A + 8 * spanW (3*t) ≤ 8^t
    rw [show A + 8 * spanW (3*t) = 240 * t + A + 320 by unfold spanW; ring]
    exact hn
  refine ⟨t, (Nat.le_add_right A _).trans hsize, by unfold spanW; omega, hsize, ?_⟩
  rw [lt_div_iff₀ hp] at hw
  calc
    _ = (60 * (t : ℝ) + 81) * r^t * (2880 * B / (1-r)) := by
      unfold spanW
      push_cast
      ring
    _ < _ := hw

theorem fixed_choice {B r : ℝ} (hb : 0 < B) (hr : 0 < r) (hr1 : r < 1)
    (C : ℕ) : ∃ K : ℕ, 10 * (C:ℝ) * B * r^K / (1-r) < 1/4 := by
  have hp : 0 < 10 * B / (1-r) := div_pos (by positivity) (sub_pos.mpr hr1)
  obtain ⟨K, hK⟩ := (rlm_small hr hr1 0 C (div_pos (by norm_num : (0 : ℝ) < 1/4) hp)).exists
  rw [lt_div_iff₀ hp] at hK
  refine ⟨K, ?_⟩
  calc
    _ = (0 * (K : ℝ) + C) * r^K * (10 * B / (1-r)) := by ring
    _ < _ := hK

end RWord

namespace RWord

/-- In an arbitrarily long dyadic band the endpoints outside the long
chains have vanishing density. On the chains a fixed upper bound for the
denominator is impossible, but the mass bound rules out large denominators
at almost every endpoint as well. -/
theorem no_walk {H n₀ : ℕ} {h g : ℕ → ℕ} (ht : Walk H n₀ h g) : False := by
  obtain ⟨B,r,hb,hr,hr1,hm⟩ := mass_bound ht (block_weight (part_weight ht))
  obtain ⟨K,hK⟩ := fixed_choice hb hr hr1 (scale H)
  obtain ⟨L,hL⟩ := small_absurd ht (5^K)
  obtain ⟨t,_,hlen,hspace,hdecay⟩ :=
    big_choice hb hr hr1 (n₀ + 144 + scale H) L
  let N := 2^(3*t)
  let w := spanW (3*t)
  change n₀ + 144 + scale H + 8*w ≤ N at hspace
  change L ≤ w at hlen
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have he : ((bad n₀ g N).card : ℝ) * (2*(w:ℝ)+1) < (N:ℝ)/4 := by
    calc
      _ ≤ 2880 * (N:ℝ) * B * r^t / (1-r) * (2*(w:ℝ)+1) :=
        mul_le_mul_of_nonneg_right (bad_estimate ht hb hr hr1 hm
          (t := t) (N := N) rfl (by omega) (by change n₀ + w ≤ N; omega)) (by positivity)
      _ = N * ((2*(w:ℝ)+1) * (2880 * B * r^t / (1-r))) := by ring
      _ < N * ((1:ℝ)/4) := mul_lt_mul_of_pos_left hdecay hN
      _ = _ := by ring
  obtain ⟨a,ha,hl⟩ := good_link ht (fun hn hm' => hit_unique ht hn hm') N
  have hc : ∀ n ∈ clean n₀ g N w, n ∈ band N ∧ n₀ + w ≤ n ∧
      Track H N h g a n w ∧ 5^K < (a n).den := by
    intro n hn
    obtain ⟨lo,hi,hgood⟩ := clean_spec hn
    have hn0 : n₀ + w ≤ n := by omega
    have lk : ∀ j, n-2*w ≤ j → j < n → Link g a j := by
      intro j hj hu
      exact hl _ (hgood j hj hu.le) (hgood (j+1) (by omega) (by omega))
    have tr : Track H N h g a n w := by
      constructor
      · intro j hj hjn
        apply link_nice ht (m := 3*t) (i := n-2*w)
        · omega
        · change j ≤ 2*N
          omega
        · change n-2*w+w ≤ j
          omega
        · intro k hk hkj
          exact ha k (hgood k hk (by omega))
        · exact fun k hk hkj => lk k hk (by omega)
      · exact fun i il ir => lk i (by omega) ir
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, hi⟩, hn0, tr, ?_⟩
    exact lt_of_not_ge (fun hle => hL (by omega) (track_shorten tr hlen) hle)
  have hsmall : ((clean n₀ g N w).card : ℝ) < (N:ℝ)/4 := by
    calc
      _ ≤ 10 * (scale H : ℝ) * N * B * r^K / (1-r) :=
        track_estimate ht hb hr hr1 hm (m := 3*t) (N := N) rfl (by omega) _ hc
      _ = N * (10 * (scale H : ℝ) * B * r^K / (1-r)) := by ring
      _ < N * ((1:ℝ)/4) := mul_lt_mul_of_pos_left hK hN
      _ = _ := by ring
  have htot := clean_size n₀ g N w
  have hwidth : 8*w ≤ N := by omega
  have hwidth' : 8*(w:ℝ) ≤ N := by exact_mod_cast hwidth
  have htot' : (N:ℝ)+1 ≤ 2*w + ((clean n₀ g N w).card : ℝ) +
      ((bad n₀ g N).card : ℝ) * (2*(w:ℝ)+1) := by exact_mod_cast htot
  linarith only [htot',hwidth',he,hsmall,hN]

end RWord

namespace RWord

private def rtNext (R : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1+1, (p.2+2*p.1+3+R) / Nat.gcd (p.2+R-1) (2*p.1+4))

private def rtCoeff (R : ℕ) (p : ℕ × ℕ) : ℕ :=
  Nat.gcd (p.2+R-1) (2*p.1+4)

private def rtState (R p x j : ℕ) : ℕ × ℕ :=
  (rtNext R)^[j] (p-1,x)

private theorem rtState_succ (R p x j : ℕ) :
    rtState R p x (j+1) = rtNext R (rtState R p x j) := by
  exact Function.iterate_succ_apply' (rtNext R) j (p-1,x)

private theorem rtIndex {p : ℕ} (hp : 1 ≤ p) (R x j : ℕ) :
    (rtState R p x j).1 + 2 = p+1+j := by
  induction j with
  | zero =>
    change p-1+2 = p+1+0
    omega
  | succ j ih =>
    rw [rtState_succ]
    change (rtState R p x j).1 + 1 + 2 = p+1+(j+1)
    omega

/-- Shift the modulus by two and the value by R−1. If all coefficients
stay in the range 2 through 5, the shifted trajectory is an infinite walk. -/
private theorem rtEscapes
    (kill : ∀ {H n₀ : ℕ} {h g : ℕ → ℕ}, Walk H n₀ h g → False)
    {R p x : ℕ} (hR : 4 ≤ R) (hr : R % 6 = 2) (hp : R ≤ p)
    (hx : x < 2*(p-1)+R-1) :
    ∃ j : ℕ, rtCoeff R (rtState R p x j) = 1 ∨ 6 ≤ rtCoeff R (rtState R p x j) := by
  by_contra hbad
  let H := R-1
  let n₀ := p+1
  let a (n : ℕ) := rtState R p x (n-n₀)
  let h (n : ℕ) := (a n).2 + H
  let g (n : ℕ) := rtCoeff R (a n)
  have index (n : ℕ) (hn : n₀ ≤ n) : (a n).1+2 = n := by
    unfold a
    rw [rtIndex (by omega : 1 ≤ p)]
    omega
  have coeff (n : ℕ) (hn : n₀ ≤ n) : g n = Nat.gcd (h n) (2*n) := by
    have hi := index n hn
    change Nat.gcd ((a n).2+R-1) (2*(a n).1+4) = Nat.gcd ((a n).2+H) (2*n)
    rw [show (a n).2+R-1 = (a n).2+H by omega, show 2*(a n).1+4 = 2*n by omega]
  have small (n : ℕ) (hn : n₀ ≤ n) : 2 ≤ g n ∧ g n ≤ 5 := by
    have pos : 0 < g n := by
      rw [coeff n hn]
      exact Nat.gcd_pos_of_pos_right _ (by omega)
    have no : ¬(g n = 1 ∨ 6 ≤ g n) := fun e => hbad ⟨n-n₀, e⟩
    omega
  have step (n : ℕ) (hn : n₀ ≤ n) : h (n+1) = (h n+2*n) / g n + H := by
    have hi := index n hn
    have es : a (n+1) = rtNext R (a n) := by
      unfold a
      rw [show n+1-n₀ = n-n₀+1 by omega, rtState_succ]
    change (a (n+1)).2+H = ((a n).2+H+2*n) / rtCoeff R (a n) + H
    rw [es]
    change ((a n).2+2*(a n).1+3+R) / rtCoeff R (a n) + H = _
    rw [show (a n).2+2*(a n).1+3+R = (a n).2+H+2*n by omega]
  have upper (n : ℕ) (hn : n₀ ≤ n) : h n ≤ 4*n := by
    induction n, hn using Nat.le_induction with
    | base =>
      change (rtState R p x (n₀-n₀)).2+H ≤ 4*n₀
      rw [Nat.sub_self]
      change x+H ≤ 4*n₀
      omega
    | succ n hn ih =>
      have hd := Nat.div_le_div_left (a := h n+2*n) (small n hn).1 (by decide)
      rw [step n hn]
      omega
  apply kill (H := H) (n₀ := n₀) (h := h) (g := g)
  refine ⟨by omega, by omega, by omega, ?_, coeff, small, step⟩
  exact fun n hn => ⟨Nat.le_add_left _ _, upper n hn⟩

/-- Choose one sufficiently large prime in the required progression.
The escape times on the finite set of allowed inputs have a common bound. -/
theorem finish_target
    (kill : ∀ {H n₀ : ℕ} {h g : ℕ → ℕ}, Walk H n₀ h g → False) :
  ∀ R : ℕ, 4≤R → R%6=2 →
    let next := (fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))
    let coeff := (fun p : ℕ × ℕ => Nat.gcd (p.2+R-1) (2*p.1+4))
    ∀ M : ℕ, ∃ p T : ℕ, M≤p ∧ p.Prime ∧ p ≡ 1 [MOD 3*(R+1)] ∧
      ∀ x : ℕ, 2*(2*(p-1)+R)<3*x → x<2*(p-1)+R-1 → x.Coprime p →
        ∃ j<T, coeff (next^[j] (p-1,x))=1 ∨
          6≤coeff (next^[j] (p-1,x)) := by
  intro R hR hr
  dsimp only
  intro M
  obtain ⟨p, hprime, hlarge, hcong⟩ :=
    Nat.exists_prime_gt_modEq_one (M+R) (show 3*(R+1) ≠ 0 by omega)
  let U := 2*(p-1)+R-1
  have each (x : ℕ) : ∃ j : ℕ, x < U →
      rtCoeff R (rtState R p x j) = 1 ∨ 6 ≤ rtCoeff R (rtState R p x j) := by
    by_cases hx : x < U
    · obtain ⟨j, hj⟩ := rtEscapes kill hR hr (by omega : R ≤ p) hx
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose t ht using each
  refine ⟨p, (Finset.range U).sup t + 1, by omega, hprime, hcong, ?_⟩
  intro x _ hx _
  refine ⟨t x, ?_, ht x hx⟩
  exact Nat.lt_succ_of_le (Finset.le_sup (f := t) (Finset.mem_range.mpr hx))

end RWord

theorem OMA.solution : OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R1.H2 := by
  exact RWord.finish_target (fun ht => RWord.no_walk ht)
