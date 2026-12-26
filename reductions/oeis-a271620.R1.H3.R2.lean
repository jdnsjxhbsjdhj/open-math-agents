import OMAReductions.R_oeis_a271620_R1
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Prod

-- Credit: @GTXFerrari
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a271620.R1.H3.R1.lean (via LTS Wiki)
-- Credit: @TheBeems (pile reindexing and first-row option lemmas)

/-!
# A local oscillation criterion for Sharing Nim

In the deviation coordinates of desk notes 1219232 and 2515095, the cell
`(a,j)` has three features `a, a+3j, 2a+3j`. Count the low cells in a column
with fixed *first* feature. The argument uses conservation of incidences
on two intervals of different scales, without a simultaneous search for
a missing color. The new open condition only compares counts at nearby
columns. It does not prescribe any particular low colors there.
-/

namespace OMA.R_oeis_a271620_R1_H3_R2
open OMA.S_oeis_a271620 Finset

/-- Every color from 2 on partitions the features into the supports of
its cells. This follows from the matching and cut bounds of @sturdy4days
in the merged proof of oeis-a271620.R1.H3.R1.H2. -/
def H1 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g → ∀ c n : ℕ, 2 ≤ c →
    ∃! p : ℕ × ℕ, p.2 ≤ 7 * c ∧ g ![0, p.2, p.1 + 2*p.2] = c ∧
      (n = p.1 ∨ n = p.1 + 3*p.2 ∨ n = 2*p.1 + 3*p.2)

/-- For some fixed palette of k colors, a forward jump in the count
over a short interval is eventually at most one third of the palette.
All the cells in this test have second coordinate at most 7(k+1). -/
def H2 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g → ∃ k N : ℕ, 10 ≤ k ∧
    let count := fun a : ℕ => ((range (7*(k+1)+1)).filter fun j =>
      2 ≤ g ![0,j,a+2*j] ∧ g ![0,j,a+2*j] < k+2).card
    ∀ x y : ℕ, N ≤ x → x ≤ y → y < x + 756*(k+1) → count y ≤ count x + k / 3

section

private theorem move_reindex (s : Fin 3 → Fin 3) (hs : Function.Involutive s)
    {p q : Position} (h : IsMove p q) : IsMove (p ∘ s) (q ∘ s) := by
  obtain ⟨i, j, hij, u, hu, hcap, hqi, hqj, hrest⟩ := h
  have inv (l : Fin 3) : s (s l) = l := hs l
  refine ⟨s i, s j, fun he => hij (hs.injective he), u, hu, ?_, ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, inv] using hcap
  · simpa only [Function.comp_apply, inv] using hqi
  · simpa only [Function.comp_apply, inv] using hqj
  · intro l hli hlj
    apply hrest (s l)
    · intro he
      exact hli (by simpa only [inv] using congrArg s he)
    · intro he
      exact hlj (by simpa only [inv] using congrArg s he)

private theorem grundy_reindex {g : Position → ℕ} (hg : IsGrundy g)
    (s : Fin 3 → Fin 3) (hs : Function.Involutive s) (p : Position) :
    g (p ∘ s) = g p := by
  have inv (q : Position) : (q ∘ s) ∘ s = q := by
    funext l
    change q (s (s l)) = q l
    rw [hs l]
  have hg' : IsGrundy (fun q => g (q ∘ s)) := by
    intro r
    change IsLeast {c : ℕ | ∀ q : Position, IsMove r q → g (q ∘ s) ≠ c} (g (r ∘ s))
    have he :
        {c : ℕ | ∀ q : Position, IsMove r q → g (q ∘ s) ≠ c} =
          {c : ℕ | ∀ q : Position, IsMove (r ∘ s) q → g q ≠ c} := by
      ext c
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h q hq
        have hback : IsMove r (q ∘ s) := by
          simpa only [inv] using move_reindex s hs hq
        simpa only [inv] using h (q ∘ s) hback
      · intro h q hq
        exact h (q ∘ s) (move_reindex s hs hq)
    rw [he]
    exact hg (r ∘ s)
  exact congrFun (OMA.R_oeis_a271620_R1.grundy_unique hg' hg) p

private theorem grundy_swap_first {g : Position → ℕ} (hg : IsGrundy g) (u v : ℕ) :
    g ![u, 0, v] = g ![0, u, v] := by
  let s : Fin 3 → Fin 3 := ![1, 0, 2]
  have hs : Function.Involutive s := by
    intro l
    fin_cases l <;> rfl
  have he : (![0, u, v] : Position) ∘ s = ![u, 0, v] := by
    funext l
    fin_cases l <;> rfl
  rw [← he]
  exact grundy_reindex hg s hs ![0, u, v]

private theorem first_row_options {n : ℕ} {q : Position}
    (h : IsMove ![0, 0, n] q) :
    ∃ u : ℕ, 0 < u ∧ 2 * u ≤ n ∧ (q = ![0, u, n - u] ∨ q = ![u, 0, n - u]) := by
  obtain ⟨i, j, hij, u, hu, hcap, hqi, hqj, hrest⟩ := h
  have hi : i = 2 := by
    fin_cases i
    · change (![0, 0, n] : Position) j + 2 * u ≤ 0 at hcap
      omega
    · change (![0, 0, n] : Position) j + 2 * u ≤ 0 at hcap
      omega
    · rfl
  subst i
  fin_cases j
  · change 0 + 2 * u ≤ n at hcap
    refine ⟨u, hu, by omega, Or.inr ?_⟩
    funext l
    fin_cases l
    · change q 0 = u
      change q 0 = 0 + u at hqj
      simpa only [Nat.zero_add] using hqj
    · exact hrest 1 (by decide) (by decide)
    · exact hqi
  · change 0 + 2 * u ≤ n at hcap
    refine ⟨u, hu, by omega, Or.inl ?_⟩
    funext l
    fin_cases l
    · exact hrest 0 (by decide) (by decide)
    · change q 1 = u
      change q 1 = 0 + u at hqj
      simpa only [Nat.zero_add] using hqj
    · exact hqi
  · exact (hij rfl).elim

private theorem shift_value {g : Position → ℕ} (hg : IsGrundy g)
    (p : Position) (d : ℕ) : g (fun i => p i + d) = g p := by
  let T : Position → Position := fun r i => r i + d
  suffices hs : IsGrundy (g ∘ T) from
    congrFun (OMA.R_oeis_a271620_R1.grundy_unique hs hg) p
  intro r
  have he : {m : ℕ | ∀ q, IsMove r q → (g ∘ T) q ≠ m} =
      {m : ℕ | ∀ q, IsMove (T r) q → g q ≠ m} := by
    ext m
    simp only [Set.mem_ofPred_eq, Function.comp_apply]
    constructor
    · rintro h q ⟨i,j,ne,u,hu,cap,hi,hj,hl⟩
      dsimp [T] at cap hi hj hl
      let s : Position := fun l => q l - d
      have eq : T s = q := by
        funext l
        dsimp [T,s]
        rcases eq_or_ne l i with rfl|li
        · omega
        rcases eq_or_ne l j with rfl|lj
        · omega
        have := hl l li lj
        omega
      rw [← eq]
      refine h s ⟨i,j,ne,u,hu,by omega,?_,?_,?_⟩
      · dsimp [s]; omega
      · dsimp [s]; omega
      · intro l li lj; dsimp [s]; rw [hl l li lj]; omega
    · rintro h q ⟨i,j,ne,u,hu,cap,hi,hj,hl⟩
      refine h (T q) ⟨i,j,ne,u,hu,?_,?_,?_,?_⟩
      · dsimp [T]; omega
      · dsimp [T]; omega
      · dsimp [T]; omega
      · intro l li lj; dsimp [T]; rw [hl l li lj]
  rw [he]
  exact hg (T r)

end

/-- Every option of the bottom position has a translated copy among
the options of every cell in its column, up to swapping the two piles. -/
theorem column_lower {g : Position → ℕ} (hg : IsGrundy g) (x j : ℕ) :
    g ![0,0,x] ≤ g ![0,j,x+2*j] := by
  apply (hg ![0,0,x]).2
  intro q hq
  obtain ⟨u,hu,hcap,hq'⟩ := first_row_options hq
  have move : IsMove ![0,j,x+2*j] (fun i => (![u,0,x-u] : Position) i + j) := by
    refine ⟨2,0,by decide,j+u,by omega,?_,?_,?_,?_⟩
    · change 0 + 2 * (j + u) ≤ x + 2*j; omega
    · change x - u + j = x + 2*j - (j+u); omega
    · change u + j = 0 + (j+u); omega
    · intro l hl hi
      fin_cases l
      · exact (hi rfl).elim
      · exact Nat.zero_add _
      · exact (hl rfl).elim
  have hv := (hg _).1 _ move
  rw [shift_value hg] at hv
  rcases hq' with rfl | rfl
  · rwa [grundy_swap_first hg] at hv
  · exact hv

/-- A collection of low cells with both endpoints inside T can occupy
at most half the available endpoint slots. Charge the repeated endpoint
of a loop to the extra label 1. -/
private theorem double_charge (cover : H1) {g : Position → ℕ} (hg : IsGrundy g)
    (f : ℕ × ℕ → ℕ) (hf : ∀ p, f p = g ![0,p.2,p.1+2*p.2])
    (k : ℕ) (T : Finset ℕ) (D : Finset (ℕ × ℕ))
    (hD : ∀ p ∈ D, p.1 ∈ T ∧ p.1 + 3*p.2 ∈ T ∧
      2 ≤ f p ∧ f p < k+2 ∧ p.2 ≤ 7 * f p) :
    2 * D.card ≤ T.card * (k + 1) := by
  classical
  let l := fun p : ℕ × ℕ => (p.1, f p)
  let r := fun p : ℕ × ℕ => (p.1 + 3*p.2, if p.2 = 0 then 1 else f p)
  have uniq {p q : ℕ × ℕ} (hp : p ∈ D) (hq : q ∈ D) (e : f p = f q)
      {v : ℕ} (vp : v = p.1 ∨ v = p.1+3*p.2)
      (vq : v = q.1 ∨ v = q.1+3*q.2) : p = q := by
    obtain ⟨_,_,hc,_,hj⟩ := hD p hp
    obtain ⟨_,_,_,_,hj'⟩ := hD q hq
    apply (cover g hg (f p) v hc).unique
    · exact ⟨hj, (hf p).symm, vp.imp_right Or.inl⟩
    · exact ⟨by rwa [e], (hf q).symm.trans e.symm, vq.imp_right Or.inl⟩
  have hl : Set.InjOn l ↑D := by
    intro p hp q hq e
    obtain ⟨h,e⟩ := Prod.mk.inj e
    exact uniq hp hq e (Or.inl rfl) (Or.inl h)
  have hr : Set.InjOn r ↑D := by
    intro p hp q hq e
    have cp := (hD p hp).2.2.1
    have cq := (hD q hq).2.2.1
    obtain ⟨h,e⟩ := Prod.mk.inj e
    by_cases a : p.2 = 0
    · have b : q.2 = 0 := by split_ifs at e <;> omega
      exact Prod.ext (by omega) (by omega)
    · have ec : f p = f q := by split_ifs at e <;> omega
      exact uniq hp hq ec (Or.inr rfl) (Or.inr h)
  have hd : Disjoint (D.image l) (D.image r) := by
    rw [disjoint_left]
    intro z hl' hr'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hl'
    obtain ⟨q,hq,e⟩ := mem_image.mp hr'
    have cp := (hD p hp).2.2.1
    obtain ⟨h,e⟩ := Prod.mk.inj e
    have nz : q.2 ≠ 0 := by split_ifs at e <;> omega
    rw [if_neg nz] at e
    have eq := uniq hq hp e (Or.inr rfl) (Or.inl h)
    subst p
    omega
  have hs : D.image l ∪ D.image r ⊆ T ×ˢ Ico 1 (k+2) := by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨h,_,c,u,_⟩ := hD p hp
      exact mem_product.mpr ⟨h, mem_Ico.mpr (by dsimp [l]; omega)⟩
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨_,h,c,u,_⟩ := hD p hp
      exact mem_product.mpr ⟨h, mem_Ico.mpr (by dsimp [r]; split_ifs <;> omega)⟩
  have h := card_le_card hs
  rw [card_union_of_disjoint hd, card_image_iff.mpr hl, card_image_iff.mpr hr,
    card_product, Nat.card_Ico, show k+2-1 = k+1 by omega] at h
  rwa [two_mul]

/-- Somewhere in every block of 36d consecutive columns starting at an
even index there are more than k/3 low cells, where d = 21(k+1).
The central 34d features must get 34dk incidences. A low cell starting
in the block accounts for at most two of these via its endpoints. The
remaining incidences use sums from the block of half the scale. -/
theorem column_peak (cover : H1) {g : Position → ℕ} (hg : IsGrundy g)
    (k t : ℕ) (hk : 10 ≤ k) :
    ∃ y, 2*t ≤ y ∧ y < 2*t + 756*(k+1) ∧ k / 3 <
      ((range (7*(k+1)+1)).filter fun j =>
        2 ≤ g ![0,j,y+2*j] ∧ g ![0,j,y+2*j] < k+2).card := by
  let d := 21*(k+1)
  let I := Ico (2*t) (2*t+36*d)
  let V := Ico (2*t+d) (2*t+35*d)
  let T := Ico t (t+18*d)
  let J := range (7*(k+1)+1)
  let f := fun p : ℕ × ℕ => g ![0,p.2,p.1+2*p.2]
  let js := fun a : ℕ => J.filter fun j => 2 ≤ f (a,j) ∧ f (a,j) < k+2
  let C := I.sigma js
  let D := (T ×ˢ J).filter fun p => p.1 + 3*p.2 ∈ T ∧
    2 ≤ f p ∧ f p < k+2 ∧ p.2 ≤ 7 * f p
  let L := fun p : (a : ℕ) × ℕ => (p.1, f (p.1,p.2))
  let R := fun p : (a : ℕ) × ℕ => (p.1+3*p.2, f (p.1,p.2))
  let S := fun p : ℕ × ℕ => (2*p.1+3*p.2, f p)
  have cd : 2*D.card ≤ 18*d*(k+1) := by
    have h := double_charge cover hg f (fun _ => rfl) k T D (by
      intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      exact ⟨(mem_product.mp h).1,h'⟩)
    rwa [show T.card = 18*d by dsimp [T]; rw [Nat.card_Ico]; omega] at h
  have sub : V ×ˢ Ico 2 (k+2) ⊆ C.image L ∪ C.image R ∪ D.image S := by
    rintro ⟨n,c⟩ h
    obtain ⟨vn,cc⟩ := mem_product.mp h
    obtain ⟨vn1,vn2⟩ := mem_Ico.mp vn
    obtain ⟨lo,hi⟩ := mem_Ico.mp cc
    obtain ⟨⟨a,j⟩,⟨hj,hf,hit⟩,_⟩ := cover g hg c n lo
    change j ≤ 7*c at hj
    change f (a,j) = c at hf
    change n = a ∨ n = a+3*j ∨ n = 2*a+3*j at hit
    have jd : 3*j ≤ d := by dsimp [d]; omega
    have jJ : j ∈ J := mem_range.mpr (by omega)
    have mem (ha : a ∈ I) : (⟨a,j⟩ : (a : ℕ) × ℕ) ∈ C :=
      mem_sigma.mpr ⟨ha, mem_filter.mpr ⟨jJ,by simpa only [hf] using And.intro lo hi⟩⟩
    rcases hit with hl|hr|hs
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨⟨a,j⟩,mem (mem_Ico.mpr (by omega)),Prod.ext hl.symm hf⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨⟨a,j⟩,mem (mem_Ico.mpr (by omega)),Prod.ext hr.symm hf⟩))
    · have hd : (a,j) ∈ D := by
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr (by omega),jJ⟩,?_,?_,?_,?_⟩
        · exact mem_Ico.mpr (by dsimp; omega)
        · omega
        · omega
        · dsimp; omega
      exact mem_union_right _ (mem_image.mpr ⟨(a,j),hd,Prod.ext hs.symm hf⟩)
  have occ : 34*d*k ≤ C.card + C.card + D.card := by
    have h := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
        card_image_le))
    rwa [card_product, Nat.card_Ico 2 (k+2), show k+2-2 = k by omega,
      show V.card = 34*d by dsimp [V]; rw [Nat.card_Ico]; omega] at h
  by_contra bad
  have cc : C.card ≤ 36*d*(k/3) := by
    have small : ∀ a ∈ I, (js a).card ≤ k/3 := by
      intro a ha
      obtain ⟨l,u⟩ := mem_Ico.mp ha
      exact le_of_not_gt fun h => bad ⟨a,l,by rw [show 756 = 36 * 21 by decide,Nat.mul_assoc]; exact u,h⟩
    have h := sum_le_card_nsmul I (fun a => (js a).card) (k/3) small
    rw [nsmul_eq_mul, Nat.cast_id, show I.card = 36*d by dsimp [I]; rw [Nat.card_Ico]; omega] at h
    exact (card_sigma I js).le.trans h
  have aux := Nat.mul_le_mul_left d (show 3*(k/3) ≤ k by omega)
  have lt := Nat.mul_lt_mul_of_pos_left (show 9 < k by omega) (show 0 < d by dsimp [d]; omega)
  nlinarith only [aux,lt,occ,cd,cc]

theorem main : H1 → H2 → OMA.R_oeis_a271620_R1.H3 := by
  intro cover osc g hg
  obtain ⟨k,N,hk,h⟩ := osc g hg
  let row := fun a : ℕ => g ![0,0,a]
  refine ⟨max (k+1) ((range N).sup row), ?_⟩
  intro s i
  let x := 2^(2*s+3)*(2*i+1)
  change row x ≤ _
  by_cases e : x < N
  · exact le_max_of_le_right (le_sup (f := row) (mem_range.mpr e))
  apply le_max_of_le_left
  have even : ∃ t, x = 2*t := by
    refine ⟨2^(2*s+2)*(2*i+1),?_⟩
    dsimp [x]
    rw [show 2*s+3 = 2*s+2+1 by omega, pow_succ]
    ac_rfl
  obtain ⟨t,ht⟩ := even
  obtain ⟨y,lo,hi,peak⟩ := column_peak cover hg k t hk
  rw [← ht] at lo hi
  have upper := h x y (by omega) lo hi
  by_contra bad
  have empty : ((range (7*(k+1)+1)).filter fun j =>
      2 ≤ g ![0,j,x+2*j] ∧ g ![0,j,x+2*j] < k+2) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    have low := (mem_filter.mp hj).2.2
    have lb : row x ≤ g ![0,j,x+2*j] := column_lower hg x j
    omega
  simp only [empty,card_empty,zero_add] at upper
  exact (not_lt_of_ge upper) peak

end OMA.R_oeis_a271620_R1_H3_R2
