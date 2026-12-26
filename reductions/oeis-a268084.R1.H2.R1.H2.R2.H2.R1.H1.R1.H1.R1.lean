import OMAReductions.R_oeis_a268084_R1_H2_R1_H2_R2_H2_R1_H1_R1

-- Reduction oeis-a268084.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1 of step oeis-a268084.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

/-!
# A268084: crossing counts and extension at the left end

Use the interval model of @a458312 (#361730) and the direction count of
#363528. First prove the bound when a repeated positive height difference
cannot extend a full step and still leave room above. This includes every
profile with at most three cell heights and every Sidon set of heights.

For each pair of cells whose midpoint crosses the mean, find the next
strict deficit in that row, or use the right boundary. This gives a
direction together with one parity bit. A collision forces a repeated
difference. Flat stretches supply the horizontal part of the count.

Induction then leaves a local extension problem. Only an even width with
a strict midpoint deficit and an odd suffix attaining its exact lower bound
can cause difficulty. In the two remaining height patterns, find one new
direction starting at the left end. Its first point can be taken at height
s 1. No other new directions are needed.
-/

namespace OMA.R_oeis_a268084_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1

/-- A three-term progression lies strictly below the top cell height. -/
def H1 : Prop := ∀ (t : ℕ) (s : ℕ → ℕ) (T : Set (ℕ × ℕ)),
  0 < t → t % 2 = 0 → Monotone s → 2*s t ≤ s (t+1) →
  2*s (t/2+1) < s 1 + s t →
  (∀ d b, (d,b) ∈ T ↔ 0 < d ∧ ∃ i : ℕ, i+2*d ≤ t-1 ∧
      s (i+d+1) ≤ s (i+1+1)+b ∧ s (i+2*d+1) ≤ s (i+d+1+1)+b ∧
      s (i+2*d+1) ≤ s (i+1+1)+2*b ∧ s (i+1)+b ≤ s (i+d+1+1) ∧
      s (i+d+1)+b ≤ s (i+2*d+1+1) ∧ s (i+1)+2*b ≤ s (i+2*d+1+1)) →
  T.ncard = (t-1)/2 →
  let cell := fun z : ℕ => ∃ i < t, s (i+1) = z
  (∃ a b c : ℕ, cell a ∧ cell b ∧ cell c ∧ a < b ∧ a+c = 2*b ∧ c < s t) →
  ∃ d b : ℕ, 0 < d ∧ 2*d ≤ t ∧
      s d ≤ s 1 + b ∧ s 1 + b ≤ s (d+1) ∧
      s (2*d) ≤ s 1 + 2*b ∧ s 1 + 2*b ≤ s (2*d+1) ∧ (d,b) ∉ T

/-- Four distinct cell heights have equal outer and inner sums, with no
three-term progression strictly below the top. -/
def H2 : Prop := ∀ (t : ℕ) (s : ℕ → ℕ) (T : Set (ℕ × ℕ)),
  0 < t → t % 2 = 0 → Monotone s → 2*s t ≤ s (t+1) →
  2*s (t/2+1) < s 1 + s t →
  (∀ d b, (d,b) ∈ T ↔ 0 < d ∧ ∃ i : ℕ, i+2*d ≤ t-1 ∧
      s (i+d+1) ≤ s (i+1+1)+b ∧ s (i+2*d+1) ≤ s (i+d+1+1)+b ∧
      s (i+2*d+1) ≤ s (i+1+1)+2*b ∧ s (i+1)+b ≤ s (i+d+1+1) ∧
      s (i+d+1)+b ≤ s (i+2*d+1+1) ∧ s (i+1)+2*b ≤ s (i+2*d+1+1)) →
  T.ncard = (t-1)/2 →
  let cell := fun z : ℕ => ∃ i < t, s (i+1) = z
  (¬ (∃ a b c : ℕ, cell a ∧ cell b ∧ cell c ∧ a < b ∧ a+c = 2*b ∧ c < s t)) →
  (∃ a b c d : ℕ, cell a ∧ cell b ∧ cell c ∧ cell d ∧
        a < b ∧ b < c ∧ c < d ∧ a+d = b+c) →
  ∃ d b : ℕ, 0 < d ∧ 2*d ≤ t ∧
      s d ≤ s 1 + b ∧ s 1 + b ≤ s (d+1) ∧
      s (2*d) ≤ s 1 + 2*b ∧ s 1 + 2*b ≤ s (2*d+1) ∧ (d,b) ∉ T



open Finset

/-!
A horizontal unit cell r is at height f r. For r < c, compare the sum of
the endpoint heights with twice the height just before and just after the
midpoint of their cell centres. An event is a crossing from strict deficit
to weak surplus. The comparison at the two ends of a nonconstant interval
lets us delete one end cell while removing at least one event.
-/

private lemma event_delete (f : ℕ → ℕ) (l u l' u' r c : ℕ)
    (hl : l ≤ l') (hu : u' ≤ u) (hr : l ≤ r) (hc : c < u)
    (gone : r < l' ∨ u' ≤ c) (rc : r < c) (rise : f r < f c)
    (lo : 2 * f ((r + c) / 2) < f r + f c)
    (hi : f r + f c ≤ 2 * f ((r + c + 1) / 2)) :
    (((Ico l' u') ×ˢ (Ico l' u')).filter fun p : ℕ × ℕ =>
      p.1 < p.2 ∧ f p.1 < f p.2 ∧
      2 * f ((p.1 + p.2) / 2) < f p.1 + f p.2 ∧
      f p.1 + f p.2 ≤ 2 * f ((p.1 + p.2 + 1) / 2)).card <
    (((Ico l u) ×ˢ (Ico l u)).filter fun p : ℕ × ℕ =>
      p.1 < p.2 ∧ f p.1 < f p.2 ∧
      2 * f ((p.1 + p.2) / 2) < f p.1 + f p.2 ∧
      f p.1 + f p.2 ≤ 2 * f ((p.1 + p.2 + 1) / 2)).card := by
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).mpr ⟨(r, c), ?_, ?_⟩
  · intro p h
    simp only [mem_filter, mem_product, mem_Ico] at h ⊢
    exact ⟨⟨⟨hl.trans h.1.1.1, h.1.1.2.trans_le hu⟩,
      ⟨hl.trans h.1.2.1, h.1.2.2.trans_le hu⟩⟩, h.2⟩
  · simp only [mem_filter, mem_product, mem_Ico]
    exact ⟨⟨⟨hr, rc.trans hc⟩, ⟨hr.trans rc.le, hc⟩⟩, rc, rise, lo, hi⟩
  · simp only [mem_filter, mem_product, mem_Ico]
    omega

theorem event_lower (t : ℕ) (f : ℕ → ℕ) (G : ℕ) (hf : Monotone f)
    (hg : ∀ i j : ℕ, i ≤ j → j < t → f i = f j → j + 1 ≤ i + G) :
    t ≤ G + (((Ico 0 t) ×ˢ (Ico 0 t)).filter fun rc : ℕ × ℕ =>
      rc.1 < rc.2 ∧ f rc.1 < f rc.2 ∧
      2 * f ((rc.1 + rc.2) / 2) < f rc.1 + f rc.2 ∧
      f rc.1 + f rc.2 ≤ 2 * f ((rc.1 + rc.2 + 1) / 2)).card := by
  classical
  suffices claim : ∀ k l : ℕ, l + k ≤ t →
      k ≤ G + (((Ico l (l+k)) ×ˢ (Ico l (l+k))).filter fun rc : ℕ × ℕ =>
        rc.1 < rc.2 ∧ f rc.1 < f rc.2 ∧
        2 * f ((rc.1 + rc.2) / 2) < f rc.1 + f rc.2 ∧
        f rc.1 + f rc.2 ≤ 2 * f ((rc.1 + rc.2 + 1) / 2)).card by
    simpa only [zero_add] using claim t 0 (by omega)
  intro k
  induction k with
  | zero => intro l _; exact Nat.zero_le _
  | succ k ih =>
    intro l bound
    have hl : l ≤ l + k := by omega
    rcases (hf hl).eq_or_lt with same | rise
    · have := hg l (l+k) hl (by omega) same
      omega
    have lt : l < l + k := lt_of_le_of_ne hl (fun h => rise.ne (congrArg f h))
    by_cases left : f l + f (l+k) ≤ 2 * f ((l + (l+k) + 1) / 2)
    · -- Delete the left cell. Take the first right cell above f l
      -- at which the comparison after the midpoint is nonnegative.
      have ex : ∃ c : ℕ, l < c ∧ f l < f c ∧
          f l + f c ≤ 2 * f ((l + c + 1) / 2) := ⟨l+k, lt, rise, left⟩
      let c := Nat.find ex
      have cm : c ≤ l+k := Nat.find_min' ex ⟨lt, rise, left⟩
      obtain ⟨lc, fc, up⟩ := (show l < c ∧ f l < f c ∧
        f l + f c ≤ 2 * f ((l + c + 1) / 2) from Nat.find_spec ex)
      have low : 2 * f ((l+c)/2) < f l + f c := by
        have prev := hf (show (l+c)/2 ≤ c-1 by omega)
        by_contra! bad
        have fl : f l < f (c-1) := by omega
        have low' : l < c-1 := lt_of_not_ge fun h => fl.not_ge (hf h)
        apply Nat.find_min ex (show c-1 < c by omega)
        refine ⟨low', fl, ?_⟩
        rw [show l + (c-1) + 1 = l+c by omega]
        have := hf (show c-1 ≤ c by omega)
        omega
      have smaller := ih (l+1) (by omega)
      have more := event_delete f l (l+(k+1)) (l+1) (l+1+k) l c
        (by omega) (by omega) le_rfl (by omega) (Or.inl (by omega)) lc fc low up
      omega
    · -- Delete the right cell. A nonnegative comparison after the
      -- midpoint always occurs by the penultimate cell.
      have penult : l ≤ l+k-1 ∧
          f (l+k-1) + f (l+k) ≤ 2 * f ((l+k-1 + (l+k) + 1) / 2) := by
        rw [show (l+k-1 + (l+k) + 1) / 2 = l+k by omega]
        have := hf (show l+k-1 ≤ l+k by omega)
        omega
      have ex : ∃ r : ℕ, l ≤ r ∧
          f r + f (l+k) ≤ 2 * f ((r + (l+k) + 1) / 2) := ⟨l+k-1, penult⟩
      let r := Nat.find ex
      obtain ⟨lr, up⟩ := (show l ≤ r ∧
        f r + f (l+k) ≤ 2 * f ((r + (l+k) + 1) / 2) from Nat.find_spec ex)
      have rm : r ≤ l+k-1 := Nat.find_min' ex penult
      have low : 2 * f ((r+(l+k))/2) < f r + f (l+k) := by
        rcases lr.eq_or_lt with eq | h
        · rw [← eq]
          have := hf (show (l+(l+k))/2 ≤ (l+(l+k)+1)/2 by omega)
          omega
        by_contra! bad
        apply Nat.find_min ex (show r-1 < r by omega)
        refine ⟨by omega, ?_⟩
        rw [show r-1 + (l+k) + 1 = r+(l+k) by omega]
        have := hf (show r-1 ≤ r by omega)
        omega
      have fr : f r < f (l+k) := by
        have := hf (show r ≤ (r+(l+k))/2 by omega)
        omega
      have smaller := ih l (by omega)
      have more := event_delete f l (l+(k+1)) l (l+k) r (l+k)
        le_rfl (by omega) lr (by omega) (Or.inr le_rfl) (by omega) fr low up
      omega

open OMA.R_oeis_a268084_R1_H2_R1_H2_R2_H2_R1_H1_R1 (three attained bounded balance)
open Finset

variable {t : ℕ} {s : ℕ → ℕ} {S : Set (ℕ × ℕ)}
  (hs : Monotone s) (ht : 2*s t ≤ s (t+1))
  (mem : ∀ d b, (d,b) ∈ S ↔ 0 < d ∧ ∃ i : ℕ, i+2*d ≤ t ∧
    s (i+d) ≤ s (i+1)+b ∧ s (i+2*d) ≤ s (i+d+1)+b ∧
    s (i+2*d) ≤ s (i+1)+2*b ∧ s i+b ≤ s (i+d+1) ∧
    s (i+d)+b ≤ s (i+2*d+1) ∧ s i+2*b ≤ s (i+2*d+1))

/-- Continue from a crossing up to the first later strict deficit or
the terminal column. The two heights at the left and at the midpoint
determine the endpoint by strictness at the top of its interval. -/
private theorem exit_exists {f : ℕ → ℕ} (hf : Monotone f)
    (endpt : ∀ j < t, 2*f j ≤ f t) {r c : ℕ} (hr : r < c) (hc : c < t)
    (rise : f r < f c) (up : f r + f c ≤ 2*f ((r+c+1)/2)) :
    ∃ u, c < u ∧ u ≤ t ∧ f r < f ((r+u)/2) ∧
      f r + f (u-1) ≤ 2*f ((r+u)/2) ∧
      2*f ((r+u)/2) ≤ f r + f u ∧
      (u < t → 2*f ((r+u)/2) < f r + f u) ∧
      ∀ q, c < q → q < u → f r + f q ≤ 2*f ((r+q)/2) := by
  classical
  have ex : ∃ q : ℕ, c < q ∧ (q = t ∨ 2*f ((r+q)/2) < f r + f q) :=
    ⟨t,hc,Or.inl rfl⟩
  let u := Nat.find ex
  have cu : c < u := (Nat.find_spec ex).1
  have ut : u ≤ t := Nat.find_min' ex ⟨hc,Or.inl rfl⟩
  have before : ∀ q, c < q → q < u → f r + f q ≤ 2*f ((r+q)/2) := by
    intro q cq qu
    exact le_of_not_gt fun h => Nat.find_min ex qu ⟨cq,Or.inr h⟩
  have strict : u < t → 2*f ((r+u)/2) < f r + f u :=
    fun h => (Nat.find_spec ex).2.resolve_left h.ne
  have mid := hf (show (r+c+1)/2 ≤ (r+u)/2 by omega)
  refine ⟨u,cu,ut,by omega,?_,?_,strict,before⟩
  · rcases (show c ≤ u-1 by omega).eq_or_lt with e | lt
    · rw [← e]; omega
    · have := before (u-1) lt (by omega)
      have := hf (show (r+(u-1))/2 ≤ (r+u)/2 by omega)
      omega
  · rcases ut.eq_or_lt with e | lt
    · rw [e]
      have := endpt ((r+t)/2) (by omega)
      omega
    · exact (strict lt).le

include hs mem in
private theorem exit_direction {r u : ℕ} (hu : r+2 ≤ u) (ut : u ≤ t)
    (rise : s (r+1) < s ((r+u)/2+1))
    (lo : s (r+1) + s u ≤ 2*s ((r+u)/2+1))
    (hi : 2*s ((r+u)/2+1) ≤ s (r+1) + s (u+1)) :
    ((u-r)/2, s ((r+u)/2+1) - s (r+1)) ∈ S := by
  let d := (u-r)/2
  let i := u-2*d
  let m := (r+u)/2
  have ix : i+2*d = u := by unfold i d; omega
  have a := hs (show i ≤ r+1 by unfold i d; omega)
  have b := hs (show r+1 ≤ i+1 by unfold i d; omega)
  have c := hs (show i+d ≤ m+1 by unfold i m d; omega)
  have e := hs (show m+1 ≤ i+d+1 by unfold i m d; omega)
  change s (r+1) < s (m+1) at rise
  change s (r+1) + s u ≤ 2*s (m+1) at lo
  change 2*s (m+1) ≤ s (r+1) + s (u+1) at hi
  change (d,s (m+1)-s (r+1)) ∈ S
  apply three mem (i := i) (M := s (m+1)) (show 0 < d by unfold d; omega)
  · exact ix.le.trans ut
  · omega
  · omega
  · exact c
  · exact e
  · rw [ix]
    omega
  · rw [ix]
    omega

/-- Two distinct exits giving the same positive height must realize
that difference on two pairs of cells. The lower pair can be extended
strictly beyond one more step within the original height range. -/
private theorem no_earlier {f : ℕ → ℕ} (hf : Monotone f)
    (sep : ∀ a b x y : ℕ, a < t → b < t → x < t → y < t →
      f a < f b → f a < f x → f x < f y → 2*f b < f a + f (t-1) →
      f b + f x ≠ f a + f y)
    {r j u x y v : ℕ} (ru : r < u) (ju : j < u) (xv : x < v) (yv : y < v) (vt : v ≤ t)
    (rise : f r < f j) (rise' : f x < f y)
    (hi : u < t → 2*f j < f r + f u) (lo : f x + f (v-1) ≤ 2*f y)
    (same : f j - f r = f y - f x) : v ≤ u := by
  by_contra! lt
  have top := hi (by omega)
  have := hf (show u ≤ v-1 by omega)
  have := hf (show u ≤ t-1 by omega)
  apply sep r j x y (by omega) (by omega) (by omega) (by omega)
    rise (by omega) rise' (by omega)
  omega

include hs mem in
theorem flat_bound {T : Finset (ℕ × ℕ)} (hT : ∀ x, x ∈ T ↔ x ∈ S)
    (i j : ℕ) (hij : i ≤ j) (hjt : j < t) (h : s (i+1) = s (j+1)) :
    j + 1 ≤ i + (2 * (T.filter (fun x => x.2 = 0)).card + 1) := by
  have hc : (Icc 1 ((j+1-i)/2)).card ≤ (T.filter (fun x => x.2 = 0)).card := by
    apply card_le_card_of_injOn (fun d => (d, 0))
    · intro d hd
      obtain ⟨hd, hu⟩ := mem_Icc.mp hd
      refine mem_filter.mpr ⟨(hT _).mpr ?_, rfl⟩
      refine three mem (i := i) (M := s (i+1)) hd (by omega)
        (hs (by omega)) le_rfl ?_ (hs (by omega)) ?_ (hs (by omega))
      · rw [h]
        exact hs (by omega)
      · rw [h]
        exact hs (by omega)
    · intro a _ b _ hab
      exact congrArg Prod.fst hab
  rw [Nat.card_Icc] at hc
  omega

include hs ht mem in
theorem direction_bound {T : Finset (ℕ × ℕ)} (hT : ∀ x, x ∈ T ↔ x ∈ S)
    (f : ℕ → ℕ) (fe : ∀ r, f r = s (r+1))
    (sep : ∀ a b x y : ℕ, a < t → b < t → x < t → y < t →
      f a < f b → f a < f x → f x < f y → 2*f b < f a + f (t-1) →
      f b + f x ≠ f a + f y) :
    t / 2 ≤ T.card := by
  classical
  let C := ((Ico 0 t) ×ˢ (Ico 0 t)).filter fun p : ℕ × ℕ =>
    p.1 < p.2 ∧ f p.1 < f p.2 ∧
    2 * f ((p.1+p.2)/2) < f p.1 + f p.2 ∧
    f p.1 + f p.2 ≤ 2 * f ((p.1+p.2+1)/2)
  have mono : Monotone f := by
    intro i j h
    rw [fe, fe]
    exact hs (by omega)
  have cap : ∀ j < t, 2*f j ≤ f t := by
    intro j h
    rw [fe, fe]
    have := hs (show j+1 ≤ t by omega)
    omega
  have event (p : ℕ × ℕ) (h : p ∈ C) :
      p.1 < p.2 ∧ p.2 < t ∧ 2*f ((p.1+p.2)/2) < f p.1 + f p.2 :=
    ⟨(mem_filter.mp h).2.1,(mem_Ico.mp (mem_product.mp (mem_filter.mp h).1).2).2,
      (mem_filter.mp h).2.2.2.1⟩
  have exits (p : ℕ × ℕ) (h : p ∈ C) :=
    exit_exists mono cap (event p h).1 (event p h).2.1
      (mem_filter.mp h).2.2.1 (mem_filter.mp h).2.2.2.2
  choose! U ok using exits
  let M := fun p : ℕ × ℕ => (p.1 + U p)/2
  let F := fun p : ℕ × ℕ =>
    (((U p-p.1)/2, f (M p)-f p.1), (U p-p.1)%2)
  let P := T.filter fun x => ¬ x.2 = 0
  have inj : C.card ≤ (P ×ˢ range 2).card := by
    apply card_le_card_of_injOn F
    · intro p hp
      obtain ⟨rc,ct,_⟩ := event p hp
      obtain ⟨cu,ut,rise,lo,hi,_⟩ := ok p hp
      apply mem_product.mpr
      refine ⟨mem_filter.mpr ⟨(hT _).mpr ?_,?_⟩,mem_range.mpr (Nat.mod_lt _ (by decide))⟩
      · simp only [F, M, fe] at rise lo hi ⊢
        rw [show U p-1+1 = U p by omega] at lo
        exact exit_direction hs mem (by omega) ut rise lo hi
      · exact (Nat.sub_pos_of_lt rise).ne'
    · intro p hp q hq eq
      obtain ⟨rc,_,low⟩ := event p hp
      obtain ⟨rc',_,low'⟩ := event q hq
      obtain ⟨cu,ut,rise,lo,_,hi,prev⟩ := ok p hp
      obtain ⟨cu',ut',rise',lo',_,hi',prev'⟩ := ok q hq
      simp only [F, M, Prod.mk.injEq] at eq
      obtain ⟨⟨width,same⟩,parity⟩ := eq
      have le := no_earlier mono sep (by omega : p.1 < U p) (by omega)
        (by omega : q.1 < U q) (by omega) ut' rise rise' hi lo' same
      have ge := no_earlier mono sep (by omega : q.1 < U q) (by omega)
        (by omega : p.1 < U p) (by omega) ut rise' rise hi' lo same.symm
      have left : p.1 = q.1 := by omega
      apply Prod.ext left
      rcases lt_trichotomy p.2 q.2 with lt | e | gt
      · have h := prev q.2 lt (by omega)
        rw [left] at h
        omega
      · exact e
      · have h := prev' p.2 gt (by omega)
        rw [← left] at h
        omega
  rw [card_product,card_range] at inj
  have ec : t ≤ 2 * (T.filter fun x => x.2 = 0).card + 1 + C.card := by
    apply event_lower t f _ mono
    intro i j ij jt e
    rw [fe, fe] at e
    exact flat_bound hs mem hT i j ij jt e
  have tot : (T.filter fun x => x.2 = 0).card + P.card = T.card :=
    card_filter_add_card_filter_not _
  omega

include hs ht mem in
theorem suffix_bound {T : Set (ℕ × ℕ)}
    (mem' : ∀ d b, (d,b) ∈ T ↔ 0 < d ∧ ∃ i : ℕ, i+2*d ≤ t-1 ∧
      s (i+d+1) ≤ s (i+1+1)+b ∧ s (i+2*d+1) ≤ s (i+d+1+1)+b ∧
      s (i+2*d+1) ≤ s (i+1+1)+2*b ∧ s (i+1)+b ≤ s (i+d+1+1) ∧
      s (i+d+1)+b ≤ s (i+2*d+1+1) ∧ s (i+1)+2*b ≤ s (i+2*d+1+1))
    (pos : 0 < t) (even : t % 2 = 0) (mid : s 0 + s t ≤ 2*s (t/2+1))
    (count : (t-1)/2 ≤ T.ncard) : t/2 ≤ S.ncard := by
  have sub : T ⊆ S := by
    rintro ⟨d,b⟩ h
    obtain ⟨hd,i,hi,hits⟩ := (mem' d b).mp h
    refine (mem d b).mpr ⟨hd,i+1,by omega,?_⟩
    simpa only [Nat.add_right_comm i 1 d, Nat.add_right_comm i 1 (2*d)] using hits
  obtain ⟨b,hb⟩ := (attained hs ht mem (d := t/2) (by omega)).mpr
    ⟨0,by omega,by simpa only [zero_add, show 2*(t/2) = t by omega] using mid⟩
  have proper : T ⊂ S := by
    refine (Set.ssubset_iff_of_subset sub).mpr ⟨_,hb,fun h => ?_⟩
    obtain ⟨_,i,hi,_⟩ := (mem' _ _).mp h
    omega
  have := Set.ncard_lt_ncard proper (bounded hs mem)
  omega

include hs ht mem in
private theorem extend (ap : H1) (quad : H2)
    {T : Set (ℕ × ℕ)} (suffix : ∀ d b, (d,b) ∈ T ↔ 0 < d ∧ ∃ i : ℕ, i+2*d ≤ t-1 ∧
      s (i+d+1) ≤ s (i+1+1)+b ∧ s (i+2*d+1) ≤ s (i+d+1+1)+b ∧
      s (i+2*d+1) ≤ s (i+1+1)+2*b ∧ s (i+1)+b ≤ s (i+d+1+1) ∧
      s (i+d+1)+b ≤ s (i+2*d+1+1) ∧ s (i+1)+2*b ≤ s (i+2*d+1+1))
    (pos : 0 < t) (count : (t-1)/2 ≤ T.ncard) : t/2 ≤ S.ncard := by
  classical
  have sub : T ⊆ S := by
    rintro ⟨d,b⟩ h
    obtain ⟨hd,i,hi,hits⟩ := (suffix d b).mp h
    refine (mem d b).mpr ⟨hd,i+1,by omega,?_⟩
    simpa only [Nat.add_right_comm i 1 d, Nat.add_right_comm i 1 (2*d)] using hits
  have sf := bounded hs mem
  have le := Set.ncard_le_ncard sub sf
  by_contra! small
  have even : t % 2 = 0 := by omega
  have tight : T.ncard = (t-1)/2 := by omega
  have deficit : 2*s (t/2+1) < s 1 + s t := by
    by_contra! h
    have := hs (show 0 ≤ 1 by omega)
    have := suffix_bound hs ht mem suffix pos even (by omega) count
    omega
  let f := fun r => s (r+1)
  let cell := fun z : ℕ => ∃ i < t, s (i+1) = z
  have newDir : ∃ d b : ℕ, 0 < d ∧ 2*d ≤ t ∧
      s d ≤ s 1 + b ∧ s 1 + b ≤ s (d+1) ∧
      s (2*d) ≤ s 1 + 2*b ∧ s 1 + 2*b ≤ s (2*d+1) ∧ (d,b) ∉ T := by
    by_cases has : ∃ a b c : ℕ, cell a ∧ cell b ∧ cell c ∧ a < b ∧ a+c = 2*b ∧ c < s t
    · exact ap t s T pos even hs ht deficit suffix tight has
    apply quad t s T pos even hs ht deficit suffix tight has
    by_contra missing
    have sep : ∀ a b x y : ℕ, a < t → b < t → x < t → y < t →
      f a < f b → f a < f x → f x < f y → 2*f b < f a + f (t-1) →
      f b + f x ≠ f a + f y := by
      intro i j k l it jt kt lt ab ax xy room eq
      have a : cell (f i) := ⟨i,it,rfl⟩
      have b : cell (f j) := ⟨j,jt,rfl⟩
      have x : cell (f k) := ⟨k,kt,rfl⟩
      have y : cell (f l) := ⟨l,lt,rfl⟩
      rcases lt_trichotomy (f j) (f k) with h | h | h
      · exact missing ⟨_,_,_,_,a,b,x,y,ab,h,xy,eq.symm⟩
      · have top : f (t-1) = s t := by unfold f; rw [show t-1+1 = t by omega]
        exact has ⟨_,_,_,a,b,y,ab,by omega,by omega⟩
      · exact missing ⟨_,_,_,_,a,x,b,y,ax,h,by omega,by omega⟩
    have dirs := direction_bound hs ht mem (T := sf.toFinset)
      (fun _ => sf.mem_toFinset) f (fun _ => rfl) sep
    rw [Set.ncard_eq_toFinset_card S sf] at small
    exact small.not_ge dirs
  obtain ⟨d,b,hd,dt,ml,mh,rl,rh,absent⟩ := newDir
  have hit : (d,b) ∈ S := by
    have := hs (show 0 ≤ 1 by omega)
    apply three mem (i := 0) (M := s 1 + b) hd (by omega)
    all_goals
      try simp only [zero_add]
      omega
  have proper := (Set.ssubset_iff_of_subset sub).mpr ⟨_,hit,absent⟩
  have := Set.ncard_lt_ncard proper sf
  omega

include hs ht mem in
private theorem by_width (ap : H1) (quad : H2) : t/2 ≤ S.ncard := by
  induction t generalizing s S with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    let g := fun j => s (j+1)
    let T := {v : ℕ × ℕ | 0 < v.1 ∧ ∃ i : ℕ, i+2*v.1 ≤ n ∧
      g (i+v.1) ≤ g (i+1)+v.2 ∧ g (i+2*v.1) ≤ g (i+v.1+1)+v.2 ∧
      g (i+2*v.1) ≤ g (i+1)+2*v.2 ∧ g i+v.2 ≤ g (i+v.1+1) ∧
      g (i+v.1)+v.2 ≤ g (i+2*v.1+1) ∧ g i+2*v.2 ≤ g (i+2*v.1+1)}
    have hg : Monotone g := fun _ _ h => hs (Nat.add_le_add_right h 1)
    have count : n/2 ≤ T.ncard := ih hg ht (fun _ _ => Iff.rfl)
    exact extend hs ht mem ap quad (T := T) (fun _ _ => Iff.rfl) (by omega) count

theorem main : H1 → H2 → OMA.R_oeis_a268084_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro ap quad t s _ hs ht _
  let hit := fun d b : ℕ => ∃ i : ℕ, i+2*d ≤ t ∧
      s (i+d) ≤ s (i+1)+b ∧ s (i+2*d) ≤ s (i+d+1)+b ∧
      s (i+2*d) ≤ s (i+1)+2*b ∧ s i+b ≤ s (i+d+1) ∧
      s (i+d)+b ≤ s (i+2*d+1) ∧ s i+2*b ≤ s (i+2*d+1)
  let B := {d : ℕ | 0 < d ∧ d ≤ t/2 ∧
    ∀ i, i+2*d ≤ t → 2*s (i+d+1) < s i + s (i+2*d)}
  let E := {v : ℕ × ℕ | 0 < v.1 ∧ hit v.1 v.2 ∧ ∃ c < v.2, hit v.1 c}
  let D := {v : ℕ × ℕ | 0 < v.1 ∧ hit v.1 v.2}
  change 2 ≤ B.ncard → B.ncard ≤ E.ncard
  intro _
  have ex : ∀ d b, (d,b) ∈ E ↔ (d,b) ∈ D ∧ ∃ c < b, (d,c) ∈ D := by
    intro d b
    constructor
    · rintro ⟨hd,hb,c,hc,hh⟩
      exact ⟨⟨hd,hb⟩,c,hc,hd,hh⟩
    · rintro ⟨⟨hd,hb⟩,c,hc,_,hh⟩
      exact ⟨hd,hb,c,hc,hh⟩
  have := balance hs ht.ge (fun _ _ => Iff.rfl) (B:=B) (fun _ => Iff.rfl) ex
  have := by_width hs ht.ge (S:=D) (fun _ _ => Iff.rfl) ap quad
  omega

end OMA.R_oeis_a268084_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1
