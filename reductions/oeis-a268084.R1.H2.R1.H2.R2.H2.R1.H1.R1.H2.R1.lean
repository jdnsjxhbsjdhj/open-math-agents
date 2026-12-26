import OMAReductions.R_oeis_a268084_R1_H2_R1_H2_R2_H2_R1_H1_R1

-- Reduction oeis-a268084.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1 of step oeis-a268084.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2
-- Credit: @MonMothma1ABY
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/327fe36eeb4f66db7a65f200d5a883de73b4cf89/reductions/oeis-a268084.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.lean
-- Reuse the crossing count, flat bound and exit construction from the sibling submission.

/-!
# A268084: odd equality and terminal exits

In the column model of @a458312 (#361730), the balance identity of
#363528 turns positive exact compensation into equality in the direction
count. We adapt the crossing count of #366063 and keep the parity bit.
An exit (r,u) has doubled span u-r, direction width floor((u-r)/2)
and height increment f(floor((r+u)/2)) - f(r).

With no identical span and increment at different endpoints, equality
forces the map from crossings onto positive directions with a parity
bit to be surjective. At an even-span exit on the terminal column, the
odd partner should give an exit one cell to the left. For odd spans
the move is automatic. This propagates terminal exits backwards from
the last constant stretch, eliminating every missing width.

The two remaining tasks deal with repeated labels at distinct endpoints.
The second involves only a count of midpoint crossings in a monotone
sequence and no direction set.
-/

namespace OMA.R_oeis_a268084_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1

open Finset

/-- Two distinct right endpoints give the same span and increment.
Count only positive heights. G bounds the constant runs. -/
def H1 : Prop := ∀ (t G : ℕ) (s : ℕ → ℕ),
  s 1 = 0 → Monotone s → s (t+1) = 2*s t → t%2 = 1 →
  (∃ d : ℕ, 0 < d ∧ d ≤ t/2 ∧
    ∀ i, i+2*d ≤ t → 2*s (i+d+1) < s i + s (i+2*d)) →
  let f := fun r => s (r+1)
  let X := fun r u : ℕ => r+2 ≤ u ∧ u ≤ t ∧ f r < f ((r+u)/2) ∧
      f r + f (u-1) ≤ 2*f ((r+u)/2) ∧
      2*f ((r+u)/2) ≤ f r + f u ∧
      (u < t → 2*f ((r+u)/2) < f r + f u)
  let P := {v : ℕ × ℕ | 0 < v.1 ∧ 0 < v.2 ∧ ∃ i : ℕ, i+2*v.1 ≤ t ∧
      s (i+v.1) ≤ s (i+1)+v.2 ∧ s (i+2*v.1) ≤ s (i+v.1+1)+v.2 ∧
      s (i+2*v.1) ≤ s (i+1)+2*v.2 ∧ s i+v.2 ≤ s (i+v.1+1) ∧
      s (i+v.1)+v.2 ≤ s (i+2*v.1+1) ∧ s i+2*v.2 ≤ s (i+2*v.1+1)}
  (∀ i j : ℕ, i ≤ j → j < t → f i = f j → j+1 ≤ i+G) →
  (∃ r u q v, X r u ∧ X q v ∧ u < v ∧
    u-r = v-q ∧ f ((r+u)/2)-f r = f ((q+v)/2)-f q) →
  t < G + 2*P.ncard

/-- A displaced odd partner. An even terminal exit has no predecessor
in the same column, but a shorter prefix has an exit of the same
increment and one greater span. Show a strict surplus of crossings. -/
def H2 : Prop := ∀ (t G : ℕ) (f : ℕ → ℕ),
  f 0 = 0 → Monotone f → f t = 2*f (t-1) → t%2 = 1 →
  let X := fun r u : ℕ => r+2 ≤ u ∧ u ≤ t ∧ f r < f ((r+u)/2) ∧
      f r + f (u-1) ≤ 2*f ((r+u)/2) ∧
      2*f ((r+u)/2) ≤ f r + f u ∧
      (u < t → 2*f ((r+u)/2) < f r + f u)
  let C := ((Ico 0 t) ×ˢ (Ico 0 t)).filter fun p : ℕ × ℕ =>
    p.1 < p.2 ∧ f p.1 < f p.2 ∧
    2 * f ((p.1+p.2)/2) < f p.1 + f p.2 ∧
    f p.1 + f p.2 ≤ 2 * f ((p.1+p.2+1)/2)
  (∀ i j : ℕ, i ≤ j → j < t → f i = f j → j+1 ≤ i+G) →
  (∀ r u q v : ℕ, X r u → X q v →
      u-r = v-q → f ((r+u)/2)-f r = f ((q+v)/2)-f q → u = v) →
  (∃ r q v, X r t ∧ 0 < r ∧ (t-r)%2 = 0 ∧ ¬ X (r-1) t ∧
    X q v ∧ v < t ∧ v-q = t-r+1 ∧ f ((q+v)/2)-f q = f ((r+t)/2)-f r) →
  t < G + C.card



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
    (X : ℕ → ℕ → Prop) (defn : ∀ r u, X r u ↔ r+2 ≤ u ∧ u ≤ t ∧ f r < f ((r+u)/2) ∧
      f r + f (u-1) ≤ 2*f ((r+u)/2) ∧
      2*f ((r+u)/2) ≤ f r + f u ∧
      (u < t → 2*f ((r+u)/2) < f r + f u))
    (sameSpan : ∀ r u q v, X r u → X q v →
      u-r = v-q → f ((r+u)/2)-f r = f ((q+v)/2)-f q → u = v)
    (first : f 0 = 0) (last : f t = 2*f (t-1)) (displaced : H2)
    (odd : t%2 = 1) (tight : T.card = t/2) :
    ∀ d : ℕ, 0 < d → d ≤ t/2 → ∃ b, (d,b) ∈ S := by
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
  have xmem (p : ℕ × ℕ) (hp : p ∈ C) : X p.1 (U p) := by
    obtain ⟨rc,_,_⟩ := event p hp
    obtain ⟨cu,ut,rise,lo,hi,strict,_⟩ := ok p hp
    exact (defn _ _).mpr ⟨by omega,ut,rise,lo,hi,strict⟩
  have maps : C.image F ⊆ P ×ˢ range 2 := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    · obtain ⟨rc,ct,_⟩ := event p hp
      obtain ⟨cu,ut,rise,lo,hi,_⟩ := ok p hp
      apply mem_product.mpr
      refine ⟨mem_filter.mpr ⟨(hT _).mpr ?_,?_⟩,mem_range.mpr (Nat.mod_lt _ (by decide))⟩
      · simp only [F, M, fe] at rise lo hi ⊢
        rw [show U p-1+1 = U p by omega] at lo
        exact exit_direction hs mem (by omega) ut rise lo hi
      · exact (Nat.sub_pos_of_lt rise).ne'
  have inj : Set.InjOn F C := by
    · intro p hp q hq eq
      obtain ⟨rc,_,low⟩ := event p hp
      obtain ⟨rc',_,low'⟩ := event q hq
      obtain ⟨cu,ut,rise,lo,_,hi,prev⟩ := ok p hp
      obtain ⟨cu',ut',rise',lo',_,hi',prev'⟩ := ok q hq
      simp only [F, M, Prod.mk.injEq] at eq
      obtain ⟨⟨width,same⟩,parity⟩ := eq
      have le := sameSpan _ _ _ _ (xmem p hp) (xmem q hq) (by omega) same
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
  have ec : t ≤ 2 * (T.filter fun x => x.2 = 0).card + 1 + C.card := by
    apply event_lower t f _ mono
    intro i j ij jt e
    rw [fe, fe] at e
    exact flat_bound hs mem hT i j ij jt e
  have tot : (T.filter fun x => x.2 = 0).card + P.card = T.card :=
    card_filter_add_card_filter_not _
  have surj : C.image F = P ×ˢ range 2 := by
    apply eq_of_subset_of_card_le maps
    rw [card_image_of_injOn inj,card_product,card_range]
    omega
  have proj (r u : ℕ) (h : X r u) : ((u-r)/2,f ((r+u)/2)-f r) ∈ S := by
    obtain ⟨ru,ut,rise,lo,hi,_⟩ := (defn _ _).mp h
    simp only [fe] at rise lo hi ⊢
    rw [show u-1+1 = u by omega] at lo
    exact exit_direction hs mem ru ut rise lo hi
  have prev (r : ℕ) (h : X r t) (pos : 0 < r) : X (r-1) t := by
    obtain ⟨rt,_,rise,lo,_,_⟩ := (defn _ _).mp h
    by_cases even : (t-r)%2 = 0
    · have target : (((t-r)/2,f ((r+t)/2)-f r),1) ∈ C.image F := by
        rw [surj]
        exact mem_product.mpr ⟨mem_filter.mpr ⟨(hT _).mpr (proj r t h),
          (Nat.sub_pos_of_lt rise).ne'⟩,mem_range.mpr (Nat.lt_succ_self 1)⟩
      obtain ⟨p,hp,eq⟩ := mem_image.mp target
      simp only [F,M,Prod.mk.injEq] at eq
      obtain ⟨⟨width,same⟩,parity⟩ := eq
      by_contra missing
      have here := xmem p hp
      obtain ⟨qu,ut,_⟩ := (defn _ _).mp here
      have earlier : U p < t := by
        by_contra! e
        have eq : U p = t := by omega
        have row : p.1 = r-1 := by omega
        rw [row,eq] at here
        exact missing here
      let G := 2 * (T.filter fun x => x.2 = 0).card + 1
      have runs : ∀ i j : ℕ, i ≤ j → j < t → f i = f j → j+1 ≤ i+G := by
        intro i j ij jt eq
        rw [fe,fe] at eq
        exact flat_bound hs mem hT i j ij jt eq
      have h2 := displaced t G f first mono last odd
      dsimp only at h2
      have unique := sameSpan
      simp only [defn] at unique missing here h
      have ex : t < G + C.card :=
        h2 runs unique ⟨r,p.1,U p,h,pos,even,missing,here,earlier,by omega,same⟩
      have card : C.card = (P ×ˢ range 2).card := by
        rw [← surj,card_image_of_injOn inj]
      rw [card_product,card_range] at card
      unfold G at ex
      omega
    · rw [defn,show (r-1+t)/2 = (r+t)/2 by omega]
      have := mono (show r-1 ≤ r by omega)
      have := cap ((r+t)/2) (by omega)
      exact ⟨by omega,le_rfl,by omega,by omega,by omega,by omega⟩
  have down (r q : ℕ) (rq : r ≤ q) (h : X q t) : X r t := by
    induction q, rq using Nat.le_induction with
    | base => exact h
    | succ q _ ih => exact ih (prev (q+1) h (by omega))
  intro d hd dt
  let r := t-2*d
  have rt : r+2*d = t := by unfold r; omega
  rcases (mono (show t-d ≤ t-1 by omega)).eq_or_lt with top | below
  · rw [fe,fe,show t-1+1 = t by omega] at top
    apply (attained hs ht mem hd).mpr
    refine ⟨r,rt.le,?_⟩
    rw [rt,show r+d = t-d by omega,top]
    have := hs (show r ≤ t by omega)
    omega
  have ex : ∃ j, f j = f (t-1) := ⟨_,rfl⟩
  let j := Nat.find ex
  have jt : j ≤ t-1 := Nat.find_min' ex rfl
  have atTop : f j = f (t-1) := Nat.find_spec ex
  have dj : t-d < j := lt_of_not_ge fun h => below.not_ge (atTop ▸ mono h)
  let q := 2*j-t
  have eq : q+t = 2*j := by unfold q; omega
  have hi : f q < f j := (mono (show q ≤ j by omega)).lt_of_ne
    (fun h => Nat.find_min ex (show q < j by omega) (h.trans atTop))
  have exitQ : X q t := by
    rw [defn,show (q+t)/2 = j by omega]
    have := cap j (by omega)
    exact ⟨by omega,le_rfl,hi,by omega,by omega,by omega⟩
  have hit := proj r t (down r q (by omega) exitQ)
  rw [show (t-r)/2 = d by omega] at hit
  exact ⟨_,hit⟩

theorem main : H1 → H2 → OMA.R_oeis_a268084_R1_H2_R1_H2_R2_H2_R1_H1_R1.H2 := by
  classical
  intro duplicate displaced t s first hs ht odd
  let hit := fun d b : ℕ => ∃ i : ℕ, i+2*d ≤ t ∧
      s (i+d) ≤ s (i+1)+b ∧ s (i+2*d) ≤ s (i+d+1)+b ∧
      s (i+2*d) ≤ s (i+1)+2*b ∧ s i+b ≤ s (i+d+1) ∧
      s (i+d)+b ≤ s (i+2*d+1) ∧ s i+2*b ≤ s (i+2*d+1)
  let B := {d : ℕ | 0 < d ∧ d ≤ t/2 ∧
    ∀ i, i+2*d ≤ t → 2*s (i+d+1) < s i + s (i+2*d)}
  let E := {v : ℕ × ℕ | 0 < v.1 ∧ hit v.1 v.2 ∧ ∃ c < v.2, hit v.1 c}
  let D := {v : ℕ × ℕ | 0 < v.1 ∧ hit v.1 v.2}
  change 0 < B.ncard → B.ncard = E.ncard → _
  intro pos equal
  obtain ⟨d,hd⟩ := Set.nonempty_of_ncard_ne_zero pos.ne'
  have missing : ∃ d : ℕ, 0 < d ∧ d ≤ t/2 ∧
      ∀ i, i+2*d ≤ t → 2*s (i+d+1) < s i + s (i+2*d) := ⟨d,hd⟩
  have hm : ∀ d b, (d,b) ∈ D ↔ 0 < d ∧ hit d b := fun _ _ => Iff.rfl
  have ex : ∀ d b, (d,b) ∈ E ↔ (d,b) ∈ D ∧ ∃ c < b, (d,c) ∈ D := by
    intro d b
    constructor
    · rintro ⟨hd,hb,c,hc,hh⟩
      exact ⟨⟨hd,hb⟩,c,hc,hd,hh⟩
    · rintro ⟨⟨hd,hb⟩,c,hc,_,hh⟩
      exact ⟨hd,hb,c,hc,hh⟩
  have bal := balance hs ht.ge hm (B:=B) (fun _ => Iff.rfl) ex
  have sf := bounded hs hm
  let T := sf.toFinset
  have hT : ∀ x, x ∈ T ↔ x ∈ D := fun _ => sf.mem_toFinset
  have tight : T.card = t/2 := by
    rw [Set.ncard_eq_toFinset_card D sf] at bal
    change sf.toFinset.card = t/2
    omega
  let f := fun r => s (r+1)
  let X := fun r u : ℕ => r+2 ≤ u ∧ u ≤ t ∧ f r < f ((r+u)/2) ∧
      f r + f (u-1) ≤ 2*f ((r+u)/2) ∧
      2*f ((r+u)/2) ≤ f r + f u ∧
      (u < t → 2*f ((r+u)/2) < f r + f u)
  have sameSpan : ∀ r u q v : ℕ, X r u → X q v →
      u-r = v-q → f ((r+u)/2)-f r = f ((q+v)/2)-f q → u = v := by
    let G := 2 * (T.filter fun x => x.2 = 0).card + 1
    have runs : ∀ i j : ℕ, i ≤ j → j < t → f i = f j → j+1 ≤ i+G := flat_bound hs hm hT
    let P := {v : ℕ × ℕ | 0 < v.1 ∧ 0 < v.2 ∧ ∃ i : ℕ, i+2*v.1 ≤ t ∧
      s (i+v.1) ≤ s (i+1)+v.2 ∧ s (i+2*v.1) ≤ s (i+v.1+1)+v.2 ∧
      s (i+2*v.1) ≤ s (i+1)+2*v.2 ∧ s i+v.2 ≤ s (i+v.1+1) ∧
      s (i+v.1)+v.2 ≤ s (i+2*v.1+1) ∧ s i+2*v.2 ≤ s (i+2*v.1+1)}
    have ph : P = ↑(T.filter fun x => ¬ x.2 = 0) := by
      ext ⟨a,b⟩
      rw [Finset.mem_coe, mem_filter, hT, hm]
      change 0 < a ∧ 0 < b ∧ hit a b ↔ (0 < a ∧ hit a b) ∧ ¬ b = 0
      simp only [Nat.pos_iff_ne_zero]
      tauto
    have cap : G + 2*P.ncard = t := by
      rw [ph,Set.ncard_coe_finset]
      have tot := card_filter_add_card_filter_not (s:=T) (fun x => x.2 = 0)
      unfold G
      omega
    intro r u q v hr hq span inc
    have more := duplicate t G s first hs ht odd missing runs
    rcases lt_trichotomy u v with lt | eq | gt
    · exact ((show t < G + 2*P.ncard from more ⟨r,u,q,v,hr,hq,lt,span,inc⟩).ne cap.symm).elim
    · exact eq
    · exact ((show t < G + 2*P.ncard from more ⟨q,v,r,u,hq,hr,gt,span.symm,inc.symm⟩).ne cap.symm).elim
  have last : f t = 2*f (t-1) := by
    unfold f
    rw [show t-1+1 = t by omega,ht]
  obtain ⟨dp,dt,bad⟩ := hd
  have all := direction_bound hs ht.ge hm hT f (fun _ => rfl) X
    (fun _ _ => Iff.rfl) sameSpan first last displaced odd tight
  obtain ⟨b,hb⟩ := all d dp dt
  obtain ⟨i,hi,he⟩ := (attained hs ht.ge hm dp).mp ⟨b,hb⟩
  exact ((bad i hi).not_ge he).elim

end OMA.R_oeis_a268084_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1
