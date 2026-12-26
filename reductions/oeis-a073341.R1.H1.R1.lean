import OMAReductions.R_oeis_a073341_R1

-- Reduction oeis-a073341.R1.H1.R1 of step oeis-a073341.R1.H1
-- Credit: @MonMothma1ABY

/-!
Approximate squaring on quarters. Number the states by their numerators.
While the numerator is odd, F(x) = x*(x/4+1) is the numerator update.

A strictly increasing, permanently odd orbit cannot have an eventually
periodic residue sequence mod 4. Thus a rise from 1 to 3 at distance two
occurs arbitrarily late. The intermediate symbol can be 1 or 3, giving
precisely the two residues 33 and 41 mod 64.

For each residue it suffices to prove finiteness of the permanently odd
exceptions in the image of some fixed iterate. The depths may differ.
The conclusion below even works from every numerator at least five.
-/

namespace OMA.R_oeis_a073341_R1_H1_R1

open OMA.S_oeis_a073341

/-- The three successive residues 1, 1, 3. -/
def H1 : Prop :=
  let F := fun x : ℕ => x * (x / 4 + 1)
  ∃ d : ℕ, Set.Finite {y : ℕ | y % 64 = 33 ∧ (∃ z : ℕ, F^[d] z = y) ∧
    ∀ k : ℕ, F^[k] y % 2 = 1}

/-- The three successive residues 1, 3, 3. -/
def H2 : Prop :=
  let F := fun x : ℕ => x * (x / 4 + 1)
  ∃ d : ℕ, Set.Finite {y : ℕ | y % 64 = 41 ∧ (∃ z : ℕ, F^[d] z = y) ∧
    ∀ k : ℕ, F^[k] y % 2 = 1}

/-- One digit of the initial gap is recovered by cancelling an odd factor.
For related digit recovery see Lagarias and Sloane, Approximate Squaring,
https://arxiv.org/pdf/math/0309389#page=7, Section 3, proof of Lemma 1. -/
lemma lift_gap (a b k : ℕ) (hab : a ≤ b) (ho : a % 2 = 1) (hr : a % 4 = b % 4)
    (hd : 4^k ∣ b*(b/4+1) - a*(a/4+1)) : 4^(k+1) ∣ b-a := by
  let t := b/4-a/4
  have hb : b = a + 4*t := by dsimp [t]; omega
  have hq : b/4 = a/4 + t := by dsimp [t]; omega
  have hdiff : b*(b/4+1) - a*(a/4+1) = t * (a+4*(b/4+1)) := by
    apply Nat.sub_eq_of_eq_add
    rw [hq,hb]
    ring
  rw [hdiff] at hd
  have odd : Odd (a+4*(b/4+1)) := ⟨a/2+2*(b/4+1),by omega⟩
  have cop : Nat.Coprime 4 (a+4*(b/4+1)) :=
    (Nat.coprime_two_left.mpr odd).pow_left 2
  have dt := (cop.pow_left k).dvd_of_dvd_mul_right hd
  rw [show b-a = 4*t by omega, pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)]
  exact dt

/-- Two matching words of length k on an odd orbit force equal low base-four digits. -/
lemma separate (x : ℕ → ℕ) (inc : StrictMono x)
    (recx : ∀ i, x (i+1) = x i * (x i / 4 + 1)) (odd : ∀ i, x i % 2 = 1)
    (k i j : ℕ) (lt : i < j)
    (same : ∀ t < k, x (i+t) % 4 = x (j+t) % 4) : 4^k ∣ x j - x i := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    apply lift_gap _ _ k (inc lt).le (odd i) (same 0 (by omega))
    rw [← recx j, ← recx i]
    apply ih (i+1) (j+1) (by omega)
    intro t ht
    rw [add_assoc, add_assoc j]
    exact same (1+t) (by omega)

/-- In particular no pair of distinct starting positions has identical tails. -/
lemma different_tails (x : ℕ → ℕ) (inc : StrictMono x)
    (recx : ∀ i, x (i+1) = x i * (x i / 4 + 1)) (odd : ∀ i, x i % 2 = 1)
    (i j : ℕ) (lt : i < j) :
    ¬ ∀ t : ℕ, x (i+t) % 4 = x (j+t) % 4 := by
  intro same
  have h := separate x inc recx odd (x j - x i) i j lt (fun t _ => same t)
  exact (Nat.not_le_of_lt (Nat.lt_pow_self (by decide : 1 < 4)))
    (Nat.le_of_dvd (Nat.sub_pos_of_lt (inc lt)) h)

/-- If no rise at lag two occurs after B, successive two-term sums are
nonincreasing. Past a minimum the sequence has period two. -/
lemma flat_tail (s : ℕ → ℕ) (B : ℕ) (h : ∀ i, B ≤ i → s (i+2) ≤ s i) :
    ∃ i, B ≤ i ∧ ∀ t : ℕ, s (i+t) = s (i+2+t) := by
  classical
  let P := fun m : ℕ => ∃ i, B ≤ i ∧ s i + s (i+1) = m
  have ex : ∃ m, P m := ⟨_,B,le_rfl,rfl⟩
  obtain ⟨i,hi,he⟩ := Nat.find_spec ex
  have flat (t : ℕ) : s (i+t) + s (i+t+1) = Nat.find ex := by
    induction t with
    | zero => exact he
    | succ t ih =>
      have low := Nat.find_min' ex (show P (s (i+t+1) + s (i+t+2)) from
        ⟨i+t+1,by omega,rfl⟩)
      have le := h (i+t) (by omega)
      change s (i+t+1) + s (i+t+2) = _
      omega
  refine ⟨i,hi,fun t => ?_⟩
  have a := flat t
  have b : s (i+t+1) + s (i+t+2) = Nat.find ex := flat (t+1)
  rw [show i+2+t = i+t+2 by omega]
  omega

/-- Decode the two possible intermediate symbols. -/
lemma code (a : ℕ) (ha : a % 4 = 1)
    (hc : a*(a/4+1)*(a*(a/4+1)/4+1) % 4 = 3) :
    a % 64 = 33 ∨ a % 64 = 41 := by
  have b := OMA.R_oeis_a073341_R1.mod16 a
  rw [OMA.R_oeis_a073341_R1.mod4, b] at hc
  have test : ∀ i : Fin 64, i.val % 4 = 1 →
      let v := i.val*(i.val/4+1)%16
      v*(v/4+1)%4 = 3 → i.val = 33 ∨ i.val = 41 := by decide +kernel
  exact test ⟨a%64,Nat.mod_lt _ (by decide)⟩ (by change a%64%4 = 1; omega) hc

lemma visit (x : ℕ → ℕ) (inc : StrictMono x)
    (recx : ∀ i, x (i+1) = x i * (x i / 4 + 1)) (odd : ∀ i, x i % 2 = 1)
    (B : ℕ) : ∃ i, B ≤ i ∧ (x i % 64 = 33 ∨ x i % 64 = 41) := by
  by_contra h
  have fall (i : ℕ) (hi : B ≤ i) : x (i+2) % 4 ≤ x i % 4 := by
    by_contra! lt
    have a := odd i
    have b := odd (i+2)
    have hc : x (i+2) % 4 = 3 := by omega
    rw [recx (i+1),recx i] at hc
    exact h ⟨i,hi,code (x i) (by omega) hc⟩
  obtain ⟨i,_,same⟩ := flat_tail (fun i => x i % 4) B fall
  exact different_tails x inc recx odd i (i+2) (by omega) same


/-- Finiteness in the image of any fixed iterate suffices. Since every
tail also stays odd, a counterexample produces unbounded exceptions. -/
lemma even_iterate (ha : H1) (hb : H2) (N : ℕ) (hN : 5 ≤ N) :
    let F := fun z : ℕ => z * (z / 4 + 1)
    ∃ k : ℕ, F^[k] N % 2 = 0 := by
  intro F
  let x := fun i : ℕ => F^[i] N
  have recx (i : ℕ) : x (i+1) = x i * (x i / 4 + 1) :=
    Function.iterate_succ_apply' F i N
  have grow (i : ℕ) (hi : 5 ≤ x i) : x i < x (i+1) := by
    rw [recx i]
    have le := Nat.mul_le_mul_left (x i) (by omega : 2 ≤ x i / 4 + 1)
    omega
  have lower (i : ℕ) : 5 + i ≤ x i := by
    induction i with
    | zero => exact hN
    | succ i ih => have := grow i (by omega); omega
  have inc : StrictMono x := strictMono_nat_of_lt_succ fun i => grow i (by have := lower i; omega)
  by_contra h
  have odd (i : ℕ) : x i % 2 = 1 := by
    have hn : x i % 2 ≠ 0 := fun hi => h ⟨i,hi⟩
    omega
  obtain ⟨d,hd⟩ := ha
  obtain ⟨e,he⟩ := hb
  obtain ⟨B,hB⟩ := (hd.union he).bddAbove
  obtain ⟨i,hi,hr⟩ := visit x inc recx odd (B+d+e)
  have past (j : ℕ) (hj : j ≤ i) : ∃ z : ℕ, F^[j] z = x i := by
    refine ⟨x (i-j), ?_⟩
    unfold x
    rw [← Function.iterate_add_apply,Nat.add_sub_of_le hj]
  have future (k : ℕ) : F^[k] (x i) % 2 = 1 := by
    unfold x
    rw [← Function.iterate_add_apply]
    exact odd (k+i)
  have le : x i ≤ B := by
    apply hB
    rcases hr with hr | hr
    · exact Or.inl ⟨hr,past d (by omega),future⟩
    · exact Or.inr ⟨hr,past e (by omega),future⟩
  have := lower i
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7294193c813c5977843489bac963c507d616ecb/proofs/oeis-a073341.R1.H3.lean#L5-L15 (via LTS Wiki)
-- Credit: @asieke for the denominator-two argument in PR #81476.
private lemma half (a : ℕ) : ∀ b, 0 < a → Odd b → ∃ k : ℕ, ∃ m : ℤ,
    step^[k] (((a * b + 1 : ℕ) : ℚ) / 2) = m := by
  induction a using Nat.strong_induction_on with | h a ih => ?_
  intro b ha hb
  obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' a
  · obtain ⟨k, m, hm⟩ := ih c (by omega) (b * (2*c*b+3)) (by omega) (hb.mul ⟨c*b+1, by ring⟩)
    refine ⟨k+1, m, ?_⟩
    rw [Function.iterate_succ_apply, step, show ⌈(((2*c*b+1 : ℕ) : ℚ))/2⌉ = c*b+1 from
      Int.ceil_eq_iff.2 (by push_cast; constructor <;> linarith)]
    convert hm using 2; push_cast; ring
  · obtain ⟨e, rfl⟩ := hb
    exact ⟨0, 2*c*e+c+e+1, by push_cast; simp; ring⟩

lemma even_done (N : ℕ) (hN : 5 ≤ N) (he : N % 2 = 0) :
    ∃ k : ℕ, ∃ m : ℤ, step^[k] ((N : ℚ) / 4) = (m : ℚ) := by
  obtain ⟨a,ha,h⟩ : ∃ a, 0 < a ∧ N = 2*(a*1+1) := ⟨N/2-1,by omega,by omega⟩
  rw [h,show ((2*(a*1+1) : ℕ) : ℚ) / 4 = ((a*1+1 : ℕ) : ℚ) / 2 by push_cast; ring]
  exact half a 1 ha odd_one

/-- Pass to a natural-number orbit only until the first even numerator. -/
lemma finish (N k : ℕ) (hN : 5 ≤ N)
    (hit : (fun z : ℕ => z * (z / 4 + 1))^[k] N % 2 = 0) :
    ∃ j : ℕ, ∃ m : ℤ, step^[j] ((N : ℚ) / 4) = (m : ℚ) := by
  induction k generalizing N with
  | zero => exact even_done N hN hit
  | succ k ih =>
    by_cases he : N % 2 = 0
    · exact even_done N hN he
    rw [Function.iterate_succ_apply] at hit
    have hn : 5 ≤ N * (N / 4 + 1) := hN.trans (Nat.le_mul_of_pos_right _ (by omega))
    obtain ⟨j,m,hm⟩ := ih _ hn hit
    refine ⟨j+1,m,?_⟩
    rw [Function.iterate_succ_apply,OMA.R_oeis_a073341_R1.step_quarter N (by omega)]
    exact hm

theorem quarters (ha : H1) (hb : H2) (N : ℕ) (hN : 5 ≤ N) :
    ∃ k : ℕ, ∃ m : ℤ, step^[k] ((N : ℚ) / 4) = (m : ℚ) := by
  obtain ⟨k,hk⟩ := even_iterate ha hb N hN
  exact finish N k hN hk

/-- Conversely, both conditions follow from the six original classes alone.
The two codes correspond to n = 16 and n = 20 modulo 32. -/
lemma necessary (h : OMA.R_oeis_a073341_R1.H1) : H1 ∧ H2 := by
  let F := fun z : ℕ => z * (z / 4 + 1)
  have excluded (y : ℕ) (hy : y % 64 = 33 ∨ y % 64 = 41)
      (ho : ∀ k : ℕ, F^[k] y % 2 = 1) : False := by
    let n := y / 2
    have hn : 2 ≤ n := by dsimp [n]; omega
    have hr : n % 32 = 16 ∨ n % 32 = 20 := by dsimp [n]; omega
    have ee : y = 2*n+1 := by dsimp [n]; omega
    have he : (2*(n : ℚ)+1)/4 = (y : ℚ)/4 := by
      exact congrArg (fun v : ℚ => v/4) (by exact_mod_cast ee.symm : 2*(n : ℚ)+1 = y)
    obtain ⟨k,m,hm⟩ := h n hn (by omega)
    have track (i : ℕ) : step^[i] ((y : ℚ)/4) = ((F^[i] y : ℕ) : ℚ)/4 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        exact OMA.R_oeis_a073341_R1.step_quarter _ (by have := ho i; omega)
    rw [he,track] at hm
    have rat : ((F^[k] y : ℕ) : ℚ) = 4*(m : ℚ) := by linarith
    have int : ((F^[k] y : ℕ) : ℤ) = 4*m := by exact_mod_cast rat
    have := ho k
    omega
  constructor
  · refine ⟨0, Set.finite_empty.subset ?_⟩
    rintro y ⟨hy,_,ho⟩
    exact (excluded y (.inl hy) ho).elim
  · refine ⟨0, Set.finite_empty.subset ?_⟩
    rintro y ⟨hy,_,ho⟩
    exact (excluded y (.inr hy) ho).elim

theorem main : H1 → H2 → OMA.R_oeis_a073341_R1.H1 := by
  intro ha hb n hn _
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    quarters ha hb (2*n+1) (by omega)

end OMA.R_oeis_a073341_R1_H1_R1
