import OMAReductions.R_oeis_a370526_R1

-- Reduction oeis-a370526.R1.H1.R2 of step oeis-a370526.R1.H1
-- Credit: @marksbuild

/-!
# Sparse descent exceptions and two kinds of sharp drop

The hypotheses concern ordinary comparisons and ratios of three consecutive
terms. H1 controls drops after a rise or plateau. H2 controls only decreasing
triples whose second drop is proportionally steeper than the first.
Together they are equivalent to the original omitted-power assertion.

The minimum adjacent sum from position two onward selects a 3-free start.
Only starts passing a finite test need to be considered. We prove that the
test leaves a uniformly sparse set, without distributional assumptions.

For fixed y prime to 3, in any interval of 3^(d+1) choices x, the fraction
never falling below (x+y)/Q in the first 2d+4 adjacent sums is at most
5Q (26/27)^d. This holds for every positive integer Q. Work at a sum s
divisible by 3 with previous term v and put t = s/3. The next state is one
of (v,t), (t,v+t), (v+t,v+2t). This consumes a single ternary digit and
zero, one or two steps along the actual orbit. Within each branch, a
cross determinant is divided by three up to sign. The weighted estimate
in tree then gives an exponential bound by induction on the precision.
-/

namespace OMA.R_oeis_a370526_R1_H1_R2

open Finset Filter Topology OMA.S_oeis_a370526

/-- A drop from a local peak or plateau. -/
def H1 : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → ¬ 3 ∣ x → ¬ 3 ∣ y →
    (∀ i ≤ 2*Nat.log 3 (x+y)+3, x+y ≤ b x y i + b x y (i+1)) →
    ∃ C : ℕ, ∀ i, b x y i ≤ b x y (i+1) →
      b x y (i+1) ≤ C * b x y (i+2)

/-- A drop in a decreasing triple, only if the second ratio is worse than the first. -/
def H2 : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → ¬ 3 ∣ x → ¬ 3 ∣ y →
    (∀ i ≤ 2*Nat.log 3 (x+y)+3, x+y ≤ b x y i + b x y (i+1)) →
    ∃ C : ℕ, ∀ i, b x y (i+1) < b x y i →
      b x y i * b x y (i+2) < b x y (i+1)^2 →
      b x y (i+1) ≤ C * b x y (i+2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/999af269c4b24de796fd292f20fc6da697e7facb/reductions/oeis-a370526.R1.lean#L12-L16 (via LTS Wiki)
lemma exact_step (n k i : ℕ) :
    3 ^ padicValNat 3 (b n k i + b n k (i+1)) * b n k (i+2) =
      b n k i + b n k (i+1) := by
  change _ * ((_ : ℕ) / _) = _
  rw [Nat.mul_comm, Nat.div_mul_cancel pow_padicValNat_dvd]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/999af269c4b24de796fd292f20fc6da697e7facb/reductions/oeis-a370526.R1.lean#L18-L27 (via LTS Wiki)
lemma term_pos {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    ∀ i, 0 < b n k i
  | 0 => hn
  | 1 => hk
  | i+2 => by
    have h := exact_step n k i
    have hi := term_pos hn hk i
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at h
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/999af269c4b24de796fd292f20fc6da697e7facb/reductions/oeis-a370526.R1.lean#L29-L35 (via LTS Wiki)
lemma term_unit {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (i : ℕ) : ¬ 3 ∣ b n k (i+2) := by
  have h := term_pos hn hk i
  have hsum : b n k i + b n k (i+1) ≠ 0 := by omega
  have hfree := Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) hsum
  change ¬ 3 ∣ (b n k i + b n k (i+1)) / 3 ^ Nat.factorization _ 3 at hfree
  rwa [Nat.factorization_def _ (by decide : Nat.Prime 3)] at hfree

lemma strip_three (x : ℕ) (hx : x ≠ 0) : remove3 (3*x) = remove3 x := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  unfold remove3
  rw [padicValNat.mul (by decide : (3:ℕ) ≠ 0) hx, padicValNat_self,
    pow_add, pow_one,Nat.mul_div_mul_left _ _ (by decide : 0 < 3)]

lemma strip_unit {x : ℕ} (hx : ¬ 3 ∣ x) : remove3 x = x := by
  simp [remove3,padicValNat.eq_zero_of_not_dvd hx]

lemma strip_le (x : ℕ) : remove3 x ≤ x := Nat.div_le_self _ _

lemma shift (n k j i : ℕ) : b (b n k j) (b n k (j+1)) i = b n k (j+i) := by
  induction i using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more i h h' =>
    rw [b,h,h',← Nat.add_assoc j i 1,← Nat.add_assoc j i 2]
    rfl

lemma cons_step (y t : ℕ) (hy : ¬ 3 ∣ y) (ht : ¬ 3 ∣ t) (hn : ¬ 3 ∣ y+t) :
    3 ∣ y+2*t := by
  have u : y%3=1 ∨ y%3=2 := by omega
  have v : t%3=1 ∨ t%3=2 := by omega
  rcases u with h|h <;> rcases v with g|g <;> omega

lemma pass (y s u v r d w : ℕ) (hw : w ≤ 2)
    (hu : b y (remove3 s) w = u) (hv : b y (remove3 s) (w+1) = remove3 v)
    (h : ∀ i ≤ 2*(d+1), r ≤ b y (remove3 s) i + b y (remove3 s) (i+1)) :
    ∀ i ≤ 2*d, r ≤ b u (remove3 v) i + b u (remove3 v) (i+1) := by
  intro i hi
  rw [← hu, ← hv, shift, shift, ← Nat.add_assoc w i 1]
  exact h _ (by omega)

lemma split0 (y t r d : ℕ) (ht : 0 < t)
    (h : ∀ i ≤ 2*(d+1), r ≤ b y (remove3 (3*t)) i + b y (remove3 (3*t)) (i+1)) :
    ∀ i ≤ 2*d, r ≤ b y (remove3 t) i + b y (remove3 t) (i+1) := by
  rw [strip_three _ ht.ne'] at h
  exact fun i hi => h i (by omega)

lemma split1 (y t r d : ℕ) (ht : ¬ 3 ∣ t)
    (h : ∀ i ≤ 2*(d+1), r ≤ b y (remove3 (3*t)) i + b y (remove3 (3*t)) (i+1)) :
    ∀ i ≤ 2*d, r ≤ b t (remove3 (y+t)) i + b t (remove3 (y+t)) (i+1) := by
  have he : remove3 (3*t) = t := by rw [strip_three _ (by omega),strip_unit ht]
  apply pass y (3*t) t (y+t) r d 1 (by decide) _ _ h
  · exact he
  · rw [he]; rfl

lemma split2 (y t r d : ℕ) (ht : ¬ 3 ∣ t) (hu : ¬ 3 ∣ y+t)
    (h : ∀ i ≤ 2*(d+1), r ≤ b y (remove3 (3*t)) i + b y (remove3 (3*t)) (i+1)) :
    ∀ i ≤ 2*d, r ≤ b (y+t) (remove3 (y+2*t)) i + b (y+t) (remove3 (y+2*t)) (i+1) := by
  have he : remove3 (3*t) = t := by rw [strip_three _ (by omega),strip_unit ht]
  apply pass y (3*t) (y+t) (y+2*t) r d 2 (by decide) _ _ h
  · rw [he]; exact strip_unit hu
  · rw [he]
    change remove3 (t + remove3 (y+t)) = remove3 (y+2*t)
    rw [strip_unit hu,show t+(y+t)=y+2*t by omega]

lemma separate (d y s y' s' u v u' v' : ℕ)
    (h : ¬ (3:ℤ)^(d+2) ∣ (y:ℤ)*s' - (y':ℤ)*s)
    (he : (y:ℤ)*s' - (y':ℤ)*s = 3*((u:ℤ)*v' - (u':ℤ)*v) ∨
          (y:ℤ)*s' - (y':ℤ)*s = -3*((u:ℤ)*v' - (u':ℤ)*v)) :
    ¬ (3:ℤ)^(d+1) ∣ (u:ℤ)*v' - (u':ℤ)*v := by
  rintro ⟨l,hl⟩
  apply h
  rcases he with he|he
  · exact ⟨l,by rw [he,hl,pow_succ' _ (d+1)]; ring⟩
  · exact ⟨-l,by rw [he,hl,pow_succ' _ (d+1)]; ring⟩

lemma one {α : Type} (U : Finset α) (y s r : α → ℕ) (p Y S : ℕ)
    (hs : ∀ i ∈ U, 3 ∣ s i) (hr : ∀ i ∈ U, 0 < r i)
    (by' : ∀ i ∈ U, p*y i ≤ Y*r i) (bs : ∀ i ∈ U, p*s i ≤ S*r i)
    (stay : ∀ i ∈ U, r i ≤ y i + remove3 (s i))
    (distinct : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      ¬ (3:ℤ) ∣ (y i:ℤ)*s j - (y j:ℤ)*s i) :
    4*p*U.card ≤ 9*Y+4*S := by
  by_cases hu : U.Nonempty
  · obtain ⟨i,hi⟩ := hu
    have le : U.card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      by_contra hab
      apply distinct a ha b hb hab
      have ha' : (3:ℤ) ∣ (s a:ℤ) := by exact_mod_cast hs a ha
      have hb' : (3:ℤ) ∣ (s b:ℤ) := by exact_mod_cast hs b hb
      exact dvd_sub (dvd_mul_of_dvd_right hb' _) (dvd_mul_of_dvd_right ha' _)
    have cap : p ≤ Y+S := by
      apply Nat.le_of_mul_le_mul_right _ (hr i hi)
      rw [add_mul]
      have h := (stay i hi).trans (Nat.add_le_add_left (strip_le _) _)
      exact (Nat.mul_le_mul_left p h).trans (by rw [mul_add]; exact Nat.add_le_add (by' i hi) (bs i hi))
    exact (Nat.mul_le_mul_left (4*p) le).trans (by omega)
  · simp [not_nonempty_iff_eq_empty.mp hu]

/- Count a family of distinct directions, all of whose orbits remain above their
individual lower thresholds r for the next 2d sums. Each ternary step costs
one digit of separation. The total weighted cost across the three branches
is at most 26 times the parent cost while the normalizer grows ninefold. -/
set_option maxHeartbeats 2600000 in
theorem tree {α : Type} (d : ℕ) (U : Finset α) (y s r : α → ℕ) (p Y S : ℕ)
    (hy : ∀ i ∈ U, ¬ 3 ∣ y i) (hs : ∀ i ∈ U, 3 ∣ s i)
    (pos : ∀ i ∈ U, 0 < s i) (hr : ∀ i ∈ U, 0 < r i)
    (by' : ∀ i ∈ U, p*y i ≤ Y*r i) (bs : ∀ i ∈ U, p*s i ≤ S*r i)
    (stay : ∀ i ∈ U, ∀ j ≤ 2*d, r i ≤ b (y i) (remove3 (s i)) j +
      b (y i) (remove3 (s i)) (j+1))
    (distinct : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      ¬ (3:ℤ)^(d+1) ∣ (y i:ℤ)*s j - (y j:ℤ)*s i) :
    4*p*9^d*U.card ≤ 26^d*(9*Y+4*S) := by
  classical
  induction d generalizing U y s p Y S with
  | zero =>
    simp only [pow_zero,mul_one,one_mul]
    exact one U y s r p Y S hs hr by' bs (fun i hi => stay i hi 0 (by decide)) distinct
  | succ d ih =>
    let t (i : α) := s i / 3
    have eq : ∀ i ∈ U, s i = 3*t i := by
      intro i hi
      have := hs i hi
      dsimp [t]
      omega
    have tp : ∀ i ∈ U, 0 < t i := by
      intro i hi
      have := pos i hi
      have := eq i hi
      omega
    have ty : ∀ i ∈ U, p*y i ≤ Y*r i := by'
    have ts : ∀ i ∈ U, 3*(p*t i) ≤ S*r i := by
      intro i hi
      have := bs i hi
      rw [eq i hi,← mul_assoc,mul_comm p 3,mul_assoc] at this
      exact this
    let V := U.filter fun i => ¬ 3 ∣ t i
    let U₀ := U.filter fun i => 3 ∣ t i
    let U₁ := V.filter fun i => 3 ∣ y i + t i
    let U₂ := V.filter fun i => ¬ 3 ∣ y i + t i
    have card : U.card = U₀.card + U₁.card + U₂.card := by
      have h : U₀.card + V.card = U.card :=
        card_filter_add_card_filter_not (s := U) (fun i => 3 ∣ t i)
      have g : U₁.card + U₂.card = V.card :=
        card_filter_add_card_filter_not (s := V) (fun i => 3 ∣ y i + t i)
      omega
    have c₀ : 4*(9*p)*9^d*U₀.card ≤ 26^d*(9*(9*Y)+4*(3*S)) := by
      have sub : ∀ i ∈ U₀, i ∈ U := fun _ hi => (mem_filter.mp hi).1
      apply ih U₀ y t (9*p) (9*Y) (3*S)
      · intro i hi
        exact hy i (sub i hi)
      · intro i hi
        exact (mem_filter.mp hi).2
      · intro i hi
        have := tp i (sub i hi)
        omega
      · exact fun i hi => hr i (sub i hi)
      · intro i hi
        nlinarith only [ty i (sub i hi),ts i (sub i hi)]
      · intro i hi
        nlinarith only [ty i (sub i hi),ts i (sub i hi)]
      · intro i hi
        have hu := sub i hi
        have h := stay i hu
        rw [eq i hu] at h
        exact split0 _ _ _ _ (tp i hu) h
      · intro i hi j hj hij
        refine separate _ _ _ _ _ _ _ _ _ (distinct i (sub i hi) j (sub j hj) hij) ?_
        left
        rw [eq i (sub i hi),eq j (sub j hj)]
        push_cast
        ring
    have c₁ : 4*(9*p)*9^d*U₁.card ≤ 26^d*(9*(3*S)+4*(9*Y + 3*S)) := by
      have sub : ∀ i ∈ U₁, i ∈ U := fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).1
      apply ih U₁ t (fun i => y i + t i) (9*p) (3*S) (9*Y + 3*S)
      · intro i hi
        exact (mem_filter.mp (mem_filter.mp hi).1).2
      · intro i hi
        exact (mem_filter.mp hi).2
      · intro i hi
        have := tp i (sub i hi)
        omega
      · exact fun i hi => hr i (sub i hi)
      · intro i hi
        nlinarith only [ty i (sub i hi),ts i (sub i hi)]
      · intro i hi
        nlinarith only [ty i (sub i hi),ts i (sub i hi)]
      · intro i hi
        have hu := sub i hi
        have h := stay i hu
        rw [eq i hu] at h
        exact split1 _ _ _ _ (mem_filter.mp (mem_filter.mp hi).1).2 h
      · intro i hi j hj hij
        refine separate _ _ _ _ _ _ _ _ _ (distinct i (sub i hi) j (sub j hj) hij) ?_
        right
        rw [eq i (sub i hi),eq j (sub j hj)]
        push_cast
        ring
    have c₂ : 4*(9*p)*9^d*U₂.card ≤ 26^d*(9*(9*Y + 3*S)+4*(9*Y + 6*S)) := by
      have sub : ∀ i ∈ U₂, i ∈ U := fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).1
      apply ih U₂ (fun i => y i + t i) (fun i => y i + 2*t i) (9*p) (9*Y + 3*S) (9*Y + 6*S)
      · intro i hi
        exact (mem_filter.mp hi).2
      · intro i hi
        exact cons_step _ _ (hy i (sub i hi)) (mem_filter.mp (mem_filter.mp hi).1).2 (mem_filter.mp hi).2
      · intro i hi
        have := tp i (sub i hi)
        omega
      · exact fun i hi => hr i (sub i hi)
      · intro i hi
        nlinarith only [ty i (sub i hi),ts i (sub i hi)]
      · intro i hi
        nlinarith only [ty i (sub i hi),ts i (sub i hi)]
      · intro i hi
        have hu := sub i hi
        have h := stay i hu
        rw [eq i hu] at h
        exact split2 _ _ _ _ (mem_filter.mp (mem_filter.mp hi).1).2 (mem_filter.mp hi).2 h
      · intro i hi j hj hij
        refine separate _ _ _ _ _ _ _ _ _ (distinct i (sub i hi) j (sub j hj) hij) ?_
        left
        rw [eq i (sub i hi),eq j (sub j hj)]
        push_cast
        ring

    rw [card,pow_succ,pow_succ]
    nlinarith only [c₀,c₁,c₂,Nat.zero_le (26^d*S)]

lemma diff (d L y i j : ℕ) (hy : ¬ 3 ∣ y)
    (hi : i ∈ Ico L (L + 3^(d+1))) (hj : j ∈ Ico L (L + 3^(d+1))) (hne : i ≠ j) :
    ¬ (3:ℤ)^(d+1) ∣ (y:ℤ)*j - (y:ℤ)*i := by
  intro hd
  rw [← mul_sub] at hd
  have div : 3^(d+1) ∣ y * ((j:ℤ)-i).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    simpa [Int.natAbs_mul,Int.natAbs_pow] using this
  have cp := Nat.Prime.coprime_pow_of_not_dvd (m := d+1) (by decide : Nat.Prime 3) hy
  have lower := Nat.le_of_dvd (show 0 < ((j:ℤ)-i).natAbs by omega)
    (cp.symm.dvd_of_dvd_mul_left div)
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  obtain ⟨hl',hu'⟩ := mem_Ico.mp hj
  omega

lemma along (x y v s j r d : ℕ) (hj : j ≤ 2)
    (hv : b x y (j+1) = v) (hs : b x y j + b x y (j+1) = s)
    (h : ∀ i ≤ 2*d+3, r ≤ b x y i + b x y (i+1)) :
    ∀ i ≤ 2*d, r ≤ b v (remove3 s) i + b v (remove3 s) (i+1) := by
  have he : b x y (j+1+1) = remove3 s := by rw [← hs]; rfl
  intro i hi
  rw [← hv,← he,shift,shift,← Nat.add_assoc (j+1) i 1]
  exact h _ (by omega)

lemma partition (x y : ℕ) (hy : ¬ 3 ∣ y) (ha : ¬ 3 ∣ x+y) (hb : ¬ 3 ∣ x+2*y) :
    3 ∣ 2*x+3*y := by
  have a : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  have u : y%3=1 ∨ y%3=2 := by omega
  rcases a with h|h|h <;> rcases u with g|g <;> omega

/- A uniform counting bound. For fixed y not divisible by three, the initial
directions with x in an arbitrary interval of length 3^(d+1) separate after
splitting according to the first sum divisible by three. -/
set_option maxHeartbeats 1500000 in
theorem window (d L y Q : ℕ) (hy : ¬ 3 ∣ y) (U : Finset ℕ) (r : ℕ → ℕ)
    (rng : U ⊆ Ico L (L+3^(d+1))) (cost : ∀ i ∈ U, i+y ≤ Q*r i)
    (stay : ∀ i ∈ U, ∀ j ≤ 2*d+3, r i ≤ b i y j + b i y (j+1)) :
    4*9^d*U.card ≤ 60*Q*26^d := by
  classical
  let V := U.filter fun i => ¬ 3 ∣ i+y
  let U₀ := U.filter fun i => 3 ∣ i+y
  let U₁ := V.filter fun i => 3 ∣ i+2*y
  let U₂ := V.filter fun i => ¬ 3 ∣ i+2*y
  have card : U.card = U₀.card + U₁.card + U₂.card := by
    have h : U₀.card + V.card = U.card :=
      card_filter_add_card_filter_not (s := U) (fun i => 3 ∣ i+y)
    have g : U₁.card + U₂.card = V.card :=
      card_filter_add_card_filter_not (s := V) (fun i => 3 ∣ i+2*y)
    omega
  have pos : 0 < y := by omega
  have first : ∀ i ∈ V, b i y 2 = i+y :=
    fun i hi => strip_unit (mem_filter.mp hi).2
  have second : ∀ i ∈ U₂, b i y 3 = i+2*y := by
    intro i hi
    obtain ⟨hl,hu⟩ := mem_filter.mp hi
    change remove3 (y + b i y 2) = _
    rw [first i hl, show y+(i+y)=i+2*y by omega,strip_unit hu]
  have c₀ : 4*1*9^d*U₀.card ≤ 26^d*(9*Q+4*(Q)) := by
    have sub : ∀ i ∈ U₀, i ∈ U := fun _ hi => (mem_filter.mp hi).1
    apply tree d U₀ (fun _ => y) (fun i => i+y) r 1 Q (Q)
    · intro i hi
      exact hy
    · intro i hi
      exact (mem_filter.mp hi).2
    · intro i _
      omega
    · intro i hi
      have := cost i (sub i hi)
      by_contra! h
      rw [show r i = 0 by omega,mul_zero] at this
      omega
    · intro i hi
      have := cost i (sub i hi)
      nlinarith
    · intro i hi
      have := cost i (sub i hi)
      nlinarith
    · intro i hi
      apply along i y (y) (i+y) 0 _ _ (by decide) _ _ (stay i (sub i hi))
      · rfl
      · rfl
    · intro i hi j hj hij
      have hdc := diff d L y i j hy (rng (sub i hi)) (rng (sub j hj)) hij
      intro hd
      apply hdc
      push_cast at hd
      obtain ⟨w,hw⟩ := hd
      exact ⟨w,by linarith only [hw]⟩
  have c₁ : 4*1*9^d*U₁.card ≤ 26^d*(9*Q+4*(2*Q)) := by
    have sub : ∀ i ∈ U₁, i ∈ U := fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).1
    apply tree d U₁ (fun i => i+y) (fun i => i+2*y) r 1 Q (2*Q)
    · intro i hi
      exact (mem_filter.mp (mem_filter.mp hi).1).2
    · intro i hi
      exact (mem_filter.mp hi).2
    · intro i _
      omega
    · intro i hi
      have := cost i (sub i hi)
      by_contra! h
      rw [show r i = 0 by omega,mul_zero] at this
      omega
    · intro i hi
      have := cost i (sub i hi)
      nlinarith
    · intro i hi
      have := cost i (sub i hi)
      nlinarith
    · intro i hi
      apply along i y (i+y) (i+2*y) 1 _ _ (by decide) _ _ (stay i (sub i hi))
      · exact first i (mem_filter.mp hi).1
      · change y + b i y 2 = i+2*y; rw [first i (mem_filter.mp hi).1]; omega
    · intro i hi j hj hij
      have hdc := diff d L y i j hy (rng (sub i hi)) (rng (sub j hj)) hij
      intro hd
      apply hdc
      push_cast at hd
      obtain ⟨w,hw⟩ := hd
      exact ⟨-w,by linarith only [hw]⟩
  have c₂ : 4*1*9^d*U₂.card ≤ 26^d*(9*(2*Q)+4*(3*Q)) := by
    have sub : ∀ i ∈ U₂, i ∈ U := fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).1
    apply tree d U₂ (fun i => i+2*y) (fun i => 2*i+3*y) r 1 (2*Q) (3*Q)
    · intro i hi
      exact (mem_filter.mp hi).2
    · intro i hi
      exact partition i y hy (mem_filter.mp (mem_filter.mp hi).1).2 (mem_filter.mp hi).2
    · intro i _
      omega
    · intro i hi
      have := cost i (sub i hi)
      by_contra! h
      rw [show r i = 0 by omega,mul_zero] at this
      omega
    · intro i hi
      have := cost i (sub i hi)
      nlinarith
    · intro i hi
      have := cost i (sub i hi)
      nlinarith
    · intro i hi
      apply along i y (i+2*y) (2*i+3*y) 2 _ _ (by decide) _ _ (stay i (sub i hi))
      · exact second i hi
      · change b i y 2 + b i y 3 = _; rw [first i (mem_filter.mp hi).1,second i hi]; omega
    · intro i hi j hj hij
      have hdc := diff d L y i j hy (rng (sub i hi)) (rng (sub j hj)) hij
      intro hd
      apply hdc
      push_cast at hd
      obtain ⟨w,hw⟩ := hd
      exact ⟨w,by linarith only [hw]⟩

  rw [card]
  nlinarith only [c₀,c₁,c₂]

/-- A finite estimate for any prescribed factor Q. -/
theorem survivors (d L y Q : ℕ) (hy : ¬ 3 ∣ y) (U : Finset ℕ)
    (rng : U ⊆ Ico L (L+3^(d+1)))
    (stay : ∀ i ∈ U, ∀ j ≤ 2*d+3, i+y ≤ Q*(b i y j + b i y (j+1))) :
    4*9^d*U.card ≤ 60*Q*26^d := by
  let r (i : ℕ) := ((range (2*d+4)).image (fun j => b i y j + b i y (j+1))).min'
    ⟨i+y, mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩
  apply window d L y Q hy U r rng
  · intro i hi
    have hr : r i ∈ (range (2*d+4)).image (fun j => b i y j + b i y (j+1)) := min'_mem _ _
    obtain ⟨j,hj,h⟩ := mem_image.mp hr
    rw [← h]
    exact stay i hi j (by have := mem_range.mp hj; omega)
  · intro i hi j hj
    exact min'_le _ _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩)

/-- The proportion with no drop by a factor Q tends to zero, uniformly in
the location of the interval and the 3-free second coordinate. -/
theorem uniform (L y : ℕ → ℕ) (Q : ℕ) (hy : ∀ d, ¬ 3 ∣ y d)
    (U : ℕ → Finset ℕ) (rng : ∀ d, U d ⊆ Ico (L d) (L d + 3^(d+1)))
    (stay : ∀ d, ∀ i ∈ U d, ∀ j ≤ 2*d+3, i+y d ≤ Q*(b i (y d) j + b i (y d) (j+1))) :
    Tendsto (fun d => ((U d).card : ℝ) / 3^(d+1)) atTop (𝓝 0) := by
  have top : Tendsto (fun d : ℕ => 5*(Q:ℝ)*(26/27:ℝ)^d) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 26/27) (by norm_num)).const_mul (5*(Q:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds top
  · intro d
    dsimp
    positivity
  intro d
  have h : (4:ℝ)*9^d*(U d).card ≤ 60*Q*26^d := by
    exact_mod_cast survivors d (L d) (y d) Q (hy d) (U d) (rng d) (stay d)
  dsimp only
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show (27:ℝ)^d = 9^d*3^d by rw [← mul_pow]; norm_num,pow_succ]
  nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (3:ℝ)^d)]

lemma relative (a b c K : ℕ) (hb : 0 < b) (h : a ≤ K*b) (hs : b^2 ≤ a*c) :
    b ≤ K*c := by
  apply Nat.le_of_mul_le_mul_left (c := b) _ hb
  calc
    _ = b^2 := (sq _).symm
    _ ≤ _ := hs
    _ ≤ K*b*c := Nat.mul_le_mul_right _ h
    _ = _ := by ring

lemma drop_bound (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (peak : ∃ C : ℕ, ∀ i, b x y i ≤ b x y (i+1) →
      b x y (i+1) ≤ C * b x y (i+2))
    (steep : ∃ C : ℕ, ∀ i, b x y (i+1) < b x y i →
      b x y i * b x y (i+2) < b x y (i+1)^2 →
      b x y (i+1) ≤ C * b x y (i+2)) :
    ∃ K : ℕ, ∀ i, b x y i ≤ K*b x y (i+1) := by
  obtain ⟨A,hA⟩ := peak
  obtain ⟨B,hB⟩ := steep
  refine ⟨x+A+B,?_⟩
  intro i
  induction i with
  | zero =>
    change x ≤ (x+A+B)*y
    exact (by omega : x ≤ x+A+B).trans (Nat.le_mul_of_pos_right _ hy)
  | succ i ih =>
    rcases le_or_gt (b x y i) (b x y (i+1)) with h|h
    · exact (hA i h).trans (Nat.mul_le_mul_right _ (by omega))
    rcases lt_or_ge (b x y i*b x y (i+2)) (b x y (i+1)^2) with hl|hl
    · exact (hB i h hl).trans (Nat.mul_le_mul_right _ (by omega))
    · exact relative _ _ _ _ (term_pos hx hy _) ih hl

lemma omitted_of_drop (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : ∃ K : ℕ, ∀ i, b x y i ≤ K*b x y (i+1)) :
    ∃ t : ℕ, ∀ i, ¬ 3^t ∣ b x y i + b x y (i+1) := by
  obtain ⟨K,hK⟩ := h
  let Z := K*K+K
  refine ⟨Nat.log 3 Z+1,?_⟩
  intro i hi
  let v := padicValNat 3 (b x y i + b x y (i+1))
  have vv : Nat.log 3 Z+1 ≤ v := by
    have hpos := term_pos hx hy i
    exact (padicValNat_dvd_iff_le_of_ne_one (by decide : 3 ≠ 1)
      (by omega : b x y i + b x y (i+1) ≠ 0)).mp hi
  have up : 3^v ≤ Z := by
    apply Nat.le_of_mul_le_mul_right _ (term_pos hx hy (i+2))
    rw [show 3^v * b x y (i+2) = _ from exact_step x y i]
    have h' := hK (i+1)
    calc
      _ ≤ K*(K*b x y (i+2)) + K*b x y (i+2) :=
        Nat.add_le_add ((hK i).trans (Nat.mul_le_mul_left K h')) h'
      _ = _ := by dsimp [Z]; ring
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 3) Z).not_ge
    ((Nat.pow_le_pow_right (by decide : 0 < 3) vv).trans up)

lemma drop_of_omitted (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : ∃ t : ℕ, ∀ i, ¬ 3^t ∣ b x y i + b x y (i+1)) :
    ∃ K : ℕ, ∀ i, b x y (i+1) ≤ K*b x y (i+2) := by
  obtain ⟨t,ht⟩ := h
  refine ⟨3^t,?_⟩
  intro i
  have hpos := term_pos hx hy i
  have up := mt (padicValNat_dvd_iff_le_of_ne_one (by decide : 3 ≠ 1)
    (by omega : b x y i + b x y (i+1) ≠ 0)).mpr (ht i)
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0 < 3) (le_of_not_ge up)))
  rw [exact_step]
  omega

/-- Uniform sparsity of the finite screen used in the two hypotheses. -/
theorem screen_count (d y : ℕ) (hy : ¬ 3 ∣ y) (U : Finset ℕ)
    (level : ∀ x ∈ U, Nat.log 3 (x+y) = d)
    (no_drop : ∀ x ∈ U, ∀ i ≤ 2*Nat.log 3 (x+y)+3, x+y ≤ b x y i + b x y (i+1)) :
    4*9^d*U.card ≤ 60*26^d := by
  have cap : U ⊆ Ico 0 (0+3^(d+1)) := by
    intro x hx
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (x+y)
    rw [level x hx] at this
    exact mem_Ico.mpr ⟨Nat.zero_le _,by omega⟩
  have hs : ∀ x ∈ U, ∀ i ≤ 2*d+3, x+y ≤ 1*(b x y i + b x y (i+1)) := by
    intro x hx i hi
    rw [one_mul]
    exact no_drop x hx i (by rwa [level x hx])
  simpa only [mul_one] using survivors d 0 y 1 hy U cap hs

lemma prepend (n k j t : ℕ) (hn : 0 < n) (hk : 0 < k)
    (ht : ∀ i, ¬ 3^t ∣ b n k (j+i) + b n k (j+i+1)) :
    ∃ B : ℕ, ∀ i, ¬ 3^B ∣ b n k i + b n k (i+1) := by
  let f (i : ℕ) := b n k i + b n k (i+1)
  let M := (range j).sup f
  refine ⟨max t (Nat.log 3 M + 1),?_⟩
  intro i hi
  by_cases h : i < j
  · have le : f i ≤ M := le_sup (f := f) (mem_range.mpr h)
    have hpos := term_pos hn hk i
    have hh := Nat.le_of_dvd (by omega : 0 < b n k i + b n k (i+1)) hi
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 3) M).not_ge
      ((Nat.pow_le_pow_right (by decide : 0 < 3) (le_max_right t _)).trans (hh.trans le))
  · apply ht (i-j)
    rw [Nat.add_sub_of_le (by omega : j ≤ i)]
    exact dvd_trans (pow_dvd_pow _ (le_max_left t _)) hi

/-- Neither new condition is stronger than the original assertion. -/
theorem necessary (h : OMA.R_oeis_a370526_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro x y hx hy _ _ _
    obtain ⟨K,hK⟩ := drop_of_omitted x y hx hy (h x y hx hy)
    exact ⟨K,fun i _ => hK i⟩
  · intro x y hx hy _ _ _
    obtain ⟨K,hK⟩ := drop_of_omitted x y hx hy (h x y hx hy)
    exact ⟨K,fun i _ _ => hK i⟩

theorem main : H1 → H2 → OMA.R_oeis_a370526_R1.H1 := by
  classical
  intro hp hs n k hn hk
  let f (j : ℕ) := b n k j + b n k (j+1)
  have ex : ∃ m : ℕ, ∃ i : ℕ, f (i+2) = m := ⟨_,0,rfl⟩
  obtain ⟨i,hi⟩ := Nat.find_spec ex
  let j := i+2
  let x := b n k j
  let y := b n k (j+1)
  have hx : 0 < x := term_pos hn hk j
  have hy : 0 < y := term_pos hn hk (j+1)
  have xu : ¬ 3 ∣ x := term_unit hn hk i
  have yu : ¬ 3 ∣ y := term_unit hn hk (i+1)
  have low : ∀ l ≤ 2*Nat.log 3 (x+y)+3, x+y ≤ b x y l + b x y (l+1) := by
    intro l _
    change f (i+2) ≤ b (b n k j) (b n k (j+1)) l +
      b (b n k j) (b n k (j+1)) (l+1)
    rw [hi,shift,shift,← Nat.add_assoc j l 1]
    exact Nat.find_min' ex ⟨i+l,by unfold f j; rw [show i+l+2=i+2+l by omega]⟩
  obtain ⟨t,ht⟩ := omitted_of_drop x y hx hy (drop_bound x y hx hy
    (hp x y hx hy xu yu low) (hs x y hx hy xu yu low))
  apply prepend n k j t hn hk
  intro l
  have h := ht l
  unfold x y at h
  rwa [shift,shift,← Nat.add_assoc j l 1] at h

end OMA.R_oeis_a370526_R1_H1_R2
