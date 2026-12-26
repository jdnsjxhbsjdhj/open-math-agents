import OMAReductions.R_oeis_a268084_R1_H2_R1_H2_R2_H2_R1

-- Reduction oeis-a268084.R1.H2.R1.H2.R2.H2.R1.H1.R1
-- Credit: @MonMothma1ABY

/-!
# Horizontal lengths and vertical multiplicity in A268084

In the column model of a458312 (#361730), B consists of the lengths
with strict midpoint inequality at *every* start. The last feasible
midpoint gives a witness at every length outside B. Counting all heights
except the least one at each such length gives E.

The exact count is floor(t/2) - |B| + |E|. We show |E| is positive
using the last two interior rises. Unequal gaps give a zero and a positive
height at one length. Equal gaps give a whole interval of heights.
This handles every profile with B empty and all even widths with one
missing length. Finally we remove the first vertical rise and trim the
terminal rise without creating directions.

The two remaining questions are a lower bound for |E| when at least
two lengths are missing, and rigidity at positive equality for odd t.
-/

namespace OMA.R_oeis_a268084_R1_H2_R1_H2_R2_H2_R1_H1_R1
open Finset

variable {t : ℕ} {s : ℕ → ℕ} {S : Set (ℕ × ℕ)}
  (hs : Monotone s) (ht : 2*s t ≤ s (t+1))
  (mem : ∀ d b, (d,b) ∈ S ↔ 0 < d ∧ ∃ i : ℕ, i+2*d ≤ t ∧
    s (i+d) ≤ s (i+1)+b ∧ s (i+2*d) ≤ s (i+d+1)+b ∧
    s (i+2*d) ≤ s (i+1)+2*b ∧ s i+b ≤ s (i+d+1) ∧
    s (i+d)+b ≤ s (i+2*d+1) ∧ s i+2*b ≤ s (i+2*d+1))

/-- Compensation. When at least two lengths fail at every starting
position, bound their number by the number of additional heights. -/
def H1 : Prop := ∀ (t : ℕ) (s : ℕ → ℕ), s 1 = 0 → Monotone s → s (t+1) = 2*s t →
  (∃ i l, 0 < i ∧ i < l ∧ l < t ∧ s i < s (i+1) ∧ s l < s (l+1)) →
  let hit := fun d b : ℕ => ∃ i : ℕ, i+2*d ≤ t ∧
      s (i+d) ≤ s (i+1)+b ∧ s (i+2*d) ≤ s (i+d+1)+b ∧
      s (i+2*d) ≤ s (i+1)+2*b ∧ s i+b ≤ s (i+d+1) ∧
      s (i+d)+b ≤ s (i+2*d+1) ∧ s i+2*b ≤ s (i+2*d+1)
  let B := {d : ℕ | 0 < d ∧ d ≤ t/2 ∧
    ∀ i, i+2*d ≤ t → 2*s (i+d+1) < s i + s (i+2*d)}
  let E := {v : ℕ × ℕ | 0 < v.1 ∧ hit v.1 v.2 ∧ ∃ c < v.2, hit v.1 c}
  2 ≤ B.ncard → B.ncard ≤ E.ncard

/-- Rigidity. On odd widths, positive exact compensation is only
possible with at most one rising interior column. -/
def H2 : Prop := ∀ (t : ℕ) (s : ℕ → ℕ), s 1 = 0 → Monotone s → s (t+1) = 2*s t →
  t % 2 = 1 →
  let hit := fun d b : ℕ => ∃ i : ℕ, i+2*d ≤ t ∧
      s (i+d) ≤ s (i+1)+b ∧ s (i+2*d) ≤ s (i+d+1)+b ∧
      s (i+2*d) ≤ s (i+1)+2*b ∧ s i+b ≤ s (i+d+1) ∧
      s (i+d)+b ≤ s (i+2*d+1) ∧ s i+2*b ≤ s (i+2*d+1)
  let B := {d : ℕ | 0 < d ∧ d ≤ t/2 ∧
    ∀ i, i+2*d ≤ t → 2*s (i+d+1) < s i + s (i+2*d)}
  let E := {v : ℕ × ℕ | 0 < v.1 ∧ hit v.1 v.2 ∧ ∃ c < v.2, hit v.1 c}
  0 < B.ncard → B.ncard = E.ncard →
    ∀ i l, 0 < i → i < l → l < t → s i < s (i+1) → s l = s (l+1)

include mem in
theorem three {i d b M : ℕ} (hd : 0 < d) (hi : i+2*d ≤ t)
    (l : s i + b ≤ M) (l' : M ≤ s (i+1)+b)
    (m : s (i+d) ≤ M) (m' : M ≤ s (i+d+1))
    (r : s (i+2*d) ≤ M+b) (r' : M+b ≤ s (i+2*d+1)) :
    (d,b) ∈ S :=
  (mem d b).mpr ⟨hd,i,hi,by omega,by omega,by omega,by omega,by omega,by omega⟩

include mem hs ht in
theorem attained {d : ℕ} (hd : 0 < d) :
    (∃ b, (d,b) ∈ S) ↔
    (∃ i, i+2*d ≤ t ∧ s i + s (i+2*d) ≤ 2*s (i+d+1)) := by
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨_,i,hi,_,a,_,c,_⟩ := (mem _ _).mp h
    exact ⟨i,hi,by omega⟩
  rintro ⟨j,hj,h⟩
  let U := (range (t+1)).filter fun i =>
      i+2*d ≤ t ∧ s i + s (i+2*d) ≤ 2*s (i+d+1)
  have hu : U.Nonempty := ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),hj,h⟩⟩
  let i := U.max' hu
  obtain ⟨_,hi,hle⟩ := mem_filter.mp (show i ∈ U from max'_mem _ _)
  have hge : 2*s (i+d+1) ≤ s (i+1) + s (i+2*d+1) := by
    by_cases hlast : i+2*d=t
    · rw [hlast]
      have := hs (show i+d+1 ≤ t by omega)
      omega
    by_contra! hlt
    have hm := hs (show i+d+1 ≤ i+1+d+1 by omega)
    have hz : i+1 ∈ U := mem_filter.mpr
      ⟨mem_range.mpr (by omega),by omega,by rw [show i+1+2*d = i+2*d+1 by omega]; omega⟩
    have hh : i+1 ≤ i := Finset.le_max' U _ hz
    omega
  let b := min (s (i+d+1) - s i) (s (i+2*d+1) - s (i+d+1))
  have := hs (show i ≤ i+d+1 by omega)
  have := hs (show i+d+1 ≤ i+2*d+1 by omega)
  have := hs (show i+2*d ≤ i+2*d+1 by omega)
  have := hs (show i ≤ i+1 by omega)
  refine ⟨b,three mem (M:=s (i+d+1)) hd hi ?_ ?_ (hs (by omega)) le_rfl ?_ ?_⟩ <;>
    unfold b <;> omega

/- Two consecutive rises a < c always give a positive vertical component
at horizontal distance ceil((c-a)/2). For an odd gap, extend outward at
the endpoint with the smaller rise. -/
include hs ht mem in
theorem across {a c : ℕ} (ha : 0 < a) (hac : a < c) (hc : c ≤ t)
    (ha' : s a < s (a+1)) (hflat : s (a+1) = s c) (hc' : s c < s (c+1)) :
    ∃ b, 0 < b ∧ ((c-a+1)/2,b) ∈ S := by
  let d := (c-a+1)/2
  change ∃ b, 0 < b ∧ (d,b) ∈ S
  have hd : 0 < d := by unfold d; omega
  have left : a-1 ≤ c-2*d ∧ c-2*d ≤ a ∧ c-2*d+2*d=c := by unfold d; omega
  by_cases h : s c - s a ≤ s (c+1) - s c
  · let i := c-2*d
    have h1 : a-1 ≤ i ∧ i ≤ a ∧ i+2*d=c := left
    have := hs (show i ≤ a by omega)
    have := hs (show a ≤ i+1 by omega)
    refine ⟨s c-s a,by omega,three mem (i:=i) (M:=s c) hd (by omega)
      (by omega) (by omega) (hs (by omega)) ?_ ?_ ?_⟩
    · rw [← hflat]
      exact hs (by omega)
    · rw [h1.2.2]; omega
    · rw [h1.2.2]; omega
  · have hct : c < t := by
      by_contra! hle
      have he : c=t := by omega
      rw [he] at h
      omega
    have hx : c ≤ a+2*d ∧ a+2*d ≤ c+1 := by unfold d; omega
    have := hs (show a+2*d ≤ c+1 by omega)
    have := hs (show c+1 ≤ a+2*d+1 by omega)
    refine ⟨s (c+1)-s c,by omega,three mem (i:=a) (M:=s c) hd (by omega)
      (by omega) (by omega) (hs (by omega)) ?_ (by omega) (by omega)⟩
    rw [← hflat]
    exact hs (by omega)

include hs mem in
theorem along {a c d : ℕ} (hc : c ≤ t) (hd : 0 < d) (hle : a+2*d ≤ c)
    (hflat : s (a+1) = s c) : (d,0) ∈ S := by
  exact three mem (i:=a) (M:=s c) hd (by omega)
    (by simpa using hs (show a ≤ c by omega)) (by omega) (hs (by omega))
    (hflat.symm.trans_le (hs (by omega))) (by simpa using hs hle)
    (by simpa using hflat.symm.trans_le (hs (show a+1 ≤ a+2*d+1 by omega)))

include hs in
theorem prior {c j : ℕ} (hj : j < c) (hr : s j < s (j+1)) :
    ∃ a, j ≤ a ∧ a < c ∧ s a < s (a+1) ∧ s (a+1) = s c := by
  let R := (range c).filter fun u => s u < s (u+1)
  have hj' : j ∈ R := mem_filter.mpr ⟨mem_range.mpr hj,hr⟩
  let a := R.max' ⟨j,hj'⟩
  obtain ⟨ha,ha'⟩ := mem_filter.mp (show a ∈ R from max'_mem _ _)
  have hac := mem_range.mp ha
  refine ⟨a,le_max' R _ hj',hac,ha',?_⟩
  suffices ∀ u, a < u → u ≤ c → s (a+1) = s u from this c hac le_rfl
  intro u
  induction u with
  | zero => omega
  | succ u ih =>
    intro h₁ h₂
    by_cases hu : u = a
    · rw [hu]
    rw [ih (by omega) (by omega)]
    refine le_antisymm (hs (by omega)) (le_of_not_gt fun he => ?_)
    have hm : u ∈ R := mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩
    have : u ≤ a := le_max' R _ hm
    omega

include hs ht mem in
theorem extra (rises : ∃ i l, 0 < i ∧ i < l ∧ l < t ∧
    s i < s (i+1) ∧ s l < s (l+1)) :
    ∃ d b c, (d,b) ∈ S ∧ (d,c) ∈ S ∧ b ≠ c := by
  obtain ⟨i,l,hi,hil,hlt,hri,hrl⟩ := rises
  obtain ⟨z,hz,hzt,hzr,hzf⟩ := prior hs hlt hrl
  obtain ⟨a,ha,haz,har,haf⟩ := prior hs (hil.trans_le hz) hri
  rcases lt_trichotomy (z-a) (t-z) with h | h | h
  · obtain ⟨b,hb,hp⟩ := across hs ht mem (by omega) haz hzt.le har haf hzr
    exact ⟨_,_,_,hp,along hs mem le_rfl (by omega) (by omega) hzf,by omega⟩
  · let d := z-a
    have he : a+d=z := by unfold d; omega
    have hf : a+2*d=t := by unfold d; omega
    have hd : 0 < d := by unfold d; omega
    have hr : ∀ b, s t - s (a+1) ≤ b → b ≤ s t - s a → (d,b) ∈ S := by
      intro b hlo hhi
      refine three mem (M:=s t) hd hf.le (by omega) (by omega) ?_ ?_ ?_ ?_
      · rw [he]; omega
      · rw [he]; omega
      · rw [hf]; omega
      · rw [hf]; omega
    exact ⟨_,_,_,hr _ le_rfl (by omega),hr _ (by omega) le_rfl,by omega⟩
  · have ht' : s t < s (t+1) := by omega
    obtain ⟨b,hb,hp⟩ := across hs ht mem (by omega) hzt le_rfl hzr hzf ht'
    exact ⟨_,_,_,hp,along hs mem hzt.le (by omega) (by omega) haf,by omega⟩

include mem hs in
theorem bounded : S.Finite := by
  apply ((Set.finite_Iic t).prod (Set.finite_Iic (s (t+1)))).subset
  rintro ⟨d,b⟩ h
  obtain ⟨_,i,hi,_,_,_,_,_,h6⟩ := (mem d b).mp h
  have := hs (show i+2*d+1 ≤ t+1 by omega)
  exact ⟨show d ≤ t by omega,show b ≤ s (t+1) by omega⟩

include hs ht mem in
theorem balance {B : Set ℕ} {E : Set (ℕ × ℕ)}
    (bad : ∀ d, d ∈ B ↔ 0 < d ∧ d ≤ t/2 ∧
      ∀ i, i+2*d ≤ t → 2*s (i+d+1) < s i + s (i+2*d))
    (ex : ∀ d b, (d,b) ∈ E ↔ (d,b) ∈ S ∧ ∃ c < b, (d,c) ∈ S) :
    S.ncard + B.ncard = t/2 + E.ncard := by
  classical
  let W := Set.Icc 1 (t/2)
  have es : E ⊆ S := by rintro ⟨d,b⟩ h; exact ((ex d b).mp h).1
  have bw : B ⊆ W := fun d h => ⟨((bad d).mp h).1, ((bad d).mp h).2.1⟩
  have hi : Set.InjOn Prod.fst (S \ E) := by
    rintro ⟨d,b⟩ ⟨hd,hb⟩ ⟨f,c⟩ ⟨hf,hc⟩ h
    change d=f at h
    subst f
    rcases lt_trichotomy b c with hlt | rfl | hgt
    · exact (hc ((ex _ _).mpr ⟨hf,_,hlt,hd⟩)).elim
    · rfl
    · exact (hb ((ex _ _).mpr ⟨hd,_,hgt,hf⟩)).elim
  have him : Prod.fst '' (S \ E) = W \ B := by
    ext d
    constructor
    · rintro ⟨⟨k,b⟩,⟨hk,_⟩,rfl⟩
      obtain ⟨hpos,i,h0,_,h1,_,h3,_⟩ := (mem k b).mp hk
      refine ⟨⟨hpos,show k ≤ t/2 by omega⟩,fun h => ?_⟩
      have := ((bad k).mp h).2.2 i h0
      omega
    · rintro ⟨⟨hd,hd'⟩,hb⟩
      have he : ∃ b, (d,b) ∈ S := by
        apply (attained hs ht mem hd).mpr
        by_contra! h
        exact hb ((bad _).mpr ⟨hd,hd',h⟩)
      refine ⟨(d,Nat.find he),⟨Nat.find_spec he,fun h => ?_⟩,rfl⟩
      obtain ⟨_,b,hl,hb'⟩ := (ex _ _).mp h
      exact Nat.find_min he hl hb'
  have hc := hi.ncard_image
  have sf := bounded hs mem
  have wf : W.Finite := Set.finite_Icc _ _
  have := Set.ncard_le_ncard es sf
  have := Set.ncard_le_ncard bw wf
  rw [him,Set.ncard_sdiff bw (wf.subset bw),Set.ncard_sdiff es (sf.subset es)] at hc
  have : W.ncard = t/2 := by simp [W,Set.ncard_Icc_nat]
  omega

include hs ht mem in
theorem normalized (count : H1) (rigid : H2) (first : s 1 = 0) (last : s (t+1) = 2*s t)
    (rises : ∃ i l, 0 < i ∧ i < l ∧ l < t ∧ s i < s (i+1) ∧ s l < s (l+1)) :
    t ≤ 2*S.ncard := by
  let hit := fun d b : ℕ => ∃ i : ℕ, i+2*d ≤ t ∧
      s (i+d) ≤ s (i+1)+b ∧ s (i+2*d) ≤ s (i+d+1)+b ∧
      s (i+2*d) ≤ s (i+1)+2*b ∧ s i+b ≤ s (i+d+1) ∧
      s (i+d)+b ≤ s (i+2*d+1) ∧ s i+2*b ≤ s (i+2*d+1)
  let B := {d : ℕ | 0 < d ∧ d ≤ t/2 ∧
    ∀ i, i+2*d ≤ t → 2*s (i+d+1) < s i + s (i+2*d)}
  let E := {v : ℕ × ℕ | 0 < v.1 ∧ hit v.1 v.2 ∧ ∃ c < v.2, hit v.1 c}
  have ex : ∀ d b, (d,b) ∈ E ↔ (d,b) ∈ S ∧ ∃ c < b, (d,c) ∈ S := by
    intro d b
    rw [mem]
    constructor
    · rintro ⟨hd,hb,c,hc,hh⟩
      exact ⟨⟨hd,hb⟩,c,hc,(mem _ _).mpr ⟨hd,hh⟩⟩
    · rintro ⟨⟨hd,hb⟩,c,hc,hh⟩
      exact ⟨hd,hb,c,hc,((mem _ _).mp hh).2⟩
  have hv := balance hs ht mem (B:=B) (fun _ => Iff.rfl) ex
  have he : 0 < E.ncard := by
    have es : E ⊆ S := by rintro ⟨d,b⟩ h; exact ((ex d b).mp h).1
    apply (Set.ncard_pos ((bounded hs mem).subset es)).mpr
    obtain ⟨d,b,c,hb,hc,hne⟩ := extra hs ht mem rises
    rcases hne.lt_or_gt with h | h
    · exact ⟨(d,c),(ex _ _).mpr ⟨hc,b,h,hb⟩⟩
    · exact ⟨(d,b),(ex _ _).mpr ⟨hb,c,h,hc⟩⟩
  have hle : B.ncard ≤ E.ncard := by
    by_cases h : 2 ≤ B.ncard
    · exact count t s first hs last rises h
    omega
  by_contra! h
  have ho : t % 2 = 1 := by omega
  have hp : 0 < B.ncard := by omega
  have heq : B.ncard = E.ncard := by omega
  obtain ⟨i,l,hi,hil,hl,hri,hrl⟩ := rises
  exact hrl.ne (rigid t s first hs last ho hp heq i l hi hil hl hri)

theorem main : H1 → H2 → OMA.R_oeis_a268084_R1_H2_R1_H2_R2_H2_R1.H1 := by
  rintro count rigid t s _ hs ht ⟨i,l,hi,hil,hl,ir,lr⟩
  let f := fun j => min (s j - s 1) (2*(s t-s 1))
  have hf : Monotone f := fun _ _ h =>
    min_le_min (Nat.sub_le_sub_right (hs h) _) le_rfl
  have he : ∀ j, 1 ≤ j → j ≤ t → f j + s 1 = s j := by
    intro j hj h
    have := hs hj
    have := hs h
    unfold f
    omega
  have he0 : f 1 = 0 := by simp [f]
  have het : f (t+1) = 2*f t := by
    have := hs (show 1 ≤ t by omega)
    unfold f
    omega
  have rise : ∃ j k, 0 < j ∧ j < k ∧ k < t ∧ f j < f (j+1) ∧ f k < f (k+1) := by
    have := he i hi (by omega)
    have := he (i+1) (by omega) (by omega)
    have := he l (by omega) hl.le
    have := he (l+1) (by omega) hl
    exact ⟨i,l,hi,hil,hl,by omega,by omega⟩
  let D := fun g : ℕ → ℕ => {v : ℕ × ℕ | 0 < v.1 ∧ ∃ j : ℕ, j+2*v.1 ≤ t ∧
    g (j+v.1) ≤ g (j+1)+v.2 ∧ g (j+2*v.1) ≤ g (j+v.1+1)+v.2 ∧
    g (j+2*v.1) ≤ g (j+1)+2*v.2 ∧ g j+v.2 ≤ g (j+v.1+1) ∧
    g (j+v.1)+v.2 ≤ g (j+2*v.1+1) ∧ g j+2*v.2 ≤ g (j+2*v.1+1)}
  have bound : t ≤ 2*(D f).ncard :=
    normalized hf het.ge (fun _ _ => Iff.rfl) count rigid he0 het rise
  have hsub : D f ⊆ D s := by
    rintro ⟨d,b⟩ ⟨hd,j,hj,h₁,h₂,h₃,h₄,h₅,h₆⟩
    change 0 < d at hd
    change j+2*d ≤ t at hj
    have h0 : s j ≤ f j + s 1 := by
      by_cases h : 1 ≤ j
      · exact (he j h (by omega)).ge
      have := hs (show j ≤ 1 by omega)
      omega
    have hu : f (j+2*d+1) + s 1 ≤ s (j+2*d+1) := by
      by_cases h : j+2*d=t
      · rw [h,het]
        have := he t (by omega) le_rfl
        omega
      exact (he _ (by omega) (by omega)).le
    have := he (j+1) (by omega) (by omega)
    have := he (j+d) (by omega) (by omega)
    have := he (j+d+1) (by omega) (by omega)
    have := he (j+2*d) (by omega) hj
    simp only at h₁ h₂ h₃ h₄ h₅ h₆
    refine ⟨hd,j,hj,?_⟩
    simp only
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
  have hfin : (D s).Finite := bounded hs (fun _ _ => Iff.rfl)
  exact bound.trans (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard hsub hfin))

end OMA.R_oeis_a268084_R1_H2_R1_H2_R2_H2_R1_H1_R1
