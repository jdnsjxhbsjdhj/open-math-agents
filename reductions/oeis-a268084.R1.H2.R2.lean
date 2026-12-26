import OMAReductions.R_oeis_a268084_R1

-- Reduction oeis-a268084.R1.H2.R2 of step oeis-a268084.R1.H2
-- Credit: @ipt01titus

/-!
# Abelian squares via periodic descent and the positions of a majority letter

Write f(i) for the number of marked letters in the first i positions.
A type (d,x) records a half-length and a number of marks per half.
The two estimates below involve just integer walks. They do not require
a classification of equality, even at length 4k+3.

The periodic descent builds on the transfer in the note by ilpoli on
oeis-a268084. The column argument builds on the observations of LRC07,
jaykobdetar and mariebks. A cyclic crossing supplies every width from one
through the number of marks in a period. Choosing the majority letter of
that period makes the gain large enough for induction.

In a shortest counterexample every type survives each trim of four
letters. Both estimates use this restriction.
At length 4k choose the majority letter of the whole word. A width x in
1 through k can be witnessed by two anagram arms, either adjacent or
separated by one unmarked letter. If neither is possible, the positions
of successive marks have strictly one-sided second differences at stride x.
The second estimate compares the number of witnessed widths with the
number of ordinary square types. It allows multiple types at one width.
-/

namespace OMA.R_oeis_a268084_R1_H2_R2
open OMA.S_oeis_a268084

/-- The one-sided case. Here g(j) is the first prefix length with j marks. -/
def H1 : Prop :=
  ∀ (k : ℕ) (f g : ℕ → ℕ), f 0 = 0 →
    (∀ i, i < 4*k → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1) →
    2*k ≤ f (4*k) →
    (∀ p A : ℕ, 0 < p → 3*p ≤ 4*k → ¬∀ i, i+p ≤ 4*k → f (i+p) = f i + A) →
    (∀ a i d x : ℕ, a ≤ 4 → 0 < d → i+2*d ≤ 4*k →
      f (i+d) = f i + x → f (i+2*d) = f (i+d) + x →
      ∃ j, a ≤ j ∧ j+2*d+4 ≤ 4*k+a ∧ f (j+d) = f j + x ∧ f (j+2*d) = f (j+d) + x) →
    (∀ j, j ≤ f (4*k) →
      g j ≤ 4*k ∧ f (g j) = j ∧ ∀ i, i < g j → f i < j) →
    (∃ x, 0 < x ∧ x ≤ k ∧
      (¬ ∃ a m b, a ≤ 4*k ∧ m ≤ 4*k ∧ b ≤ 4*k ∧ f m = f a+x ∧ f b = f m+x ∧
        (a+b = 2*m ∨ (a+b = 2*m+1 ∧ f m = f (m+1)))) ∧
      ((∀ j, j+2*x ≤ f (4*k) → 2*g (j+x) < g j + g (j+2*x)) ∨
       (∀ j, j+2*x ≤ f (4*k) → g j + g (j+2*x) < 2*g (j+x)))) →
    k ≤ {z : ℕ × ℕ | 0 < z.1 ∧ ∃ i, i+2*z.1 ≤ 4*k ∧
      f (i+z.1) = f i + z.2 ∧ f (i+2*z.1) = f (i+z.1) + z.2}.ncard

/-- Charge distinct widths with equal arms, allowing an unmarked central
letter, to actual square types. There is no condition on the second differences
of the inverse walk and no assumption that every width has equal arms. -/
def H2 : Prop :=
  ∀ (k : ℕ) (f : ℕ → ℕ), f 0 = 0 →
    (∀ i, i < 4*k → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1) →
    2*k ≤ f (4*k) →
    (∀ p A : ℕ, 0 < p → 3*p ≤ 4*k → ¬∀ i, i+p ≤ 4*k → f (i+p) = f i + A) →
    (∀ a i d x : ℕ, a ≤ 4 → 0 < d → i+2*d ≤ 4*k →
      f (i+d) = f i + x → f (i+2*d) = f (i+d) + x →
      ∃ j, a ≤ j ∧ j+2*d+4 ≤ 4*k+a ∧ f (j+d) = f j + x ∧ f (j+2*d) = f (j+d) + x) →
    {x : ℕ | 0 < x ∧ x ≤ k ∧ ∃ a m b, a ≤ 4*k ∧ m ≤ 4*k ∧ b ≤ 4*k ∧
      f m = f a + x ∧ f b = f m + x ∧
      (a+b = 2*m ∨ (a+b = 2*m+1 ∧ f m = f (m+1)))}.ncard ≤
    {z : ℕ × ℕ | 0 < z.1 ∧ ∃ i, i+2*z.1 ≤ 4*k ∧
      f (i+z.1) = f i + z.2 ∧ f (i+2*z.1) = f (i+z.1) + z.2}.ncard

/-- An integer walk with steps zero or one takes every value between its endpoints. -/
theorem inverse_walk {f : ℕ → ℕ} {N : ℕ} (h0 : f 0 = 0)
    (hs : ∀ i, i < N → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1) :
    ∃ g : ℕ → ℕ, ∀ j, j ≤ f N →
      g j ≤ N ∧ f (g j) = j ∧ ∀ i, i < g j → f i < j := by
  have aux (j : ℕ) : ∃ t, j ≤ f N → t ≤ N ∧ f t = j ∧ ∀ i, i < t → f i < j := by
    by_cases h : j ≤ f N
    · have ex : ∃ t, j ≤ f t := ⟨N,h⟩
      have le := Nat.find_min' ex h
      have ge := Nat.find_spec ex
      have lt (i : ℕ) (hi : i < Nat.find ex) : f i < j := Nat.lt_of_not_ge (Nat.find_min ex hi)
      refine ⟨Nat.find ex, fun _ => ⟨le, ?_, lt⟩⟩
      by_cases hz : Nat.find ex = 0
      · rw [hz, h0] at ge ⊢
        omega
      · have := lt (Nat.find ex - 1) (by omega)
        have step := hs (Nat.find ex - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at step
        omega
    · exact ⟨0, fun z => False.elim (h z)⟩
  choose g hg using aux
  exact ⟨g,hg⟩

/-- A cyclic list of chord lengths crosses upwards under a fixed shift. -/
theorem crossing (g : ℕ → ℕ) (A p x : ℕ) (hx : 0 < x) (hA : x < A)
    (per : ∀ j, 1 ≤ j → j ≤ 2*A → g (j+A) = g j + p) :
    ∃ j, 1 ≤ j ∧ j ≤ A ∧
      g j + g (j+2*x) ≤ 2*g (j+x) ∧ 2*g (j+x+1) ≤ g (j+1) + g (j+2*x+1) := by
  let D (j : ℕ) : ℤ := (g (j+x) : ℤ) - g j
  have shift (j : ℕ) (hj : j ∈ Finset.Icc 1 A) :
      ∃ t ∈ Finset.Icc 1 A, D t = D (j+x) := by
    rw [Finset.mem_Icc] at hj
    by_cases h : j+x ≤ A
    · exact ⟨j+x,Finset.mem_Icc.mpr (by omega),rfl⟩
    · let t := j+x-A
      have ht : 1 ≤ t ∧ t ≤ A := by unfold t; omega
      refine ⟨t, Finset.mem_Icc.mpr ht, ?_⟩
      have h₁ := per t ht.1 (by omega)
      have h₂ := per (t+x) (by omega) (by omega)
      rw [show t+A=j+x by unfold t; omega] at h₁
      rw [show t+x+A=j+x+x by unfold t; omega] at h₂
      unfold D
      omega
  have ne : (Finset.Icc 1 A).Nonempty := ⟨1,Finset.mem_Icc.mpr (by omega)⟩
  obtain ⟨lo,hlo,l⟩ := Finset.exists_min_image _ D ne
  obtain ⟨hi,hhi,h⟩ := Finset.exists_max_image _ D ne
  obtain ⟨u,hu,eu⟩ := shift lo hlo
  obtain ⟨v,hv,ev⟩ := shift hi hhi
  have low := l u hu
  have high := h v hv
  rw [eu] at low
  rw [ev] at high
  rw [Finset.mem_Icc] at hlo hhi
  let Q (j : ℕ) := g j + g (j+2*x) ≤ 2*g (j+x)
  have down : Q hi := by
    unfold D at high
    unfold Q
    rw [show hi+2*x=hi+x+x by omega]
    omega
  have up : 2*g (lo+x) ≤ g lo + g (lo+2*x) := by
    unfold D at low
    rw [show lo+2*x=lo+x+x by omega]
    omega
  by_contra! bad
  have propagate (a b : ℕ) (ha : 1 ≤ a) (hb : b ≤ A+1) (hab : a < b) (qa : Q a) :
      g b + g (b+2*x) < 2*g (b+x) := by
    induction b, hab using Nat.le_induction with
    | base =>
      have z := bad a ha (by omega) qa
      rwa [show a+1+2*x=a+2*x+1 by omega, show a+1+x=a+x+1 by omega]
    | succ b hab ih =>
      have z := bad b (by omega) (by omega) (le_of_lt (ih (by omega)))
      rwa [show b+1+2*x=b+2*x+1 by omega, show b+1+x=b+x+1 by omega]
  have loop := propagate hi (A+1) (by omega) (by omega) (by omega) down
  rw [show A+1=1+A by omega, show 1+A+2*x=1+2*x+A by omega, show 1+A+x=1+x+A by omega,
    per 1 (by omega) (by omega), per (1+2*x) (by omega) (by omega),
    per (1+x) (by omega) (by omega)] at loop
  by_cases h1 : lo = 1
  · subst lo; omega
  · have := propagate 1 lo (by omega) (by omega) (by omega) (by unfold Q; omega)
    omega

/- A period containing A marked letters supplies every positive half-count
through A, with half-length at most the period. -/
set_option maxHeartbeats 1600000 in
theorem period_band {f : ℕ → ℕ} {N p A : ℕ} (h0 : f 0 = 0)
    (hs : ∀ i, i < N → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (hp : 0 < p) (hn : 3*p ≤ N)
    (per : ∀ i, i+p ≤ N → f (i+p) = f i + A)
    (x : ℕ) (hx : 0 < x) (hxA : x ≤ A) :
    ∃ i d, 0 < d ∧ d ≤ p ∧ i+2*d ≤ N ∧
      f (i+d) = f i + x ∧ f (i+2*d) = f (i+d) + x := by
  by_cases he : x = A
  · refine ⟨0,p,hp,le_rfl,by omega,?_,?_⟩
    · rw [per 0 (by omega), he]
    · rw [show 0+2*p=0+p+p by omega, per (0+p) (by omega), he]
  have mono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) : f a ≤ f b := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih => exact le_trans (ih (by omega)) (hs b (by omega)).1
  have f1 := per 0 (by omega)
  rw [Nat.zero_add, h0, Nat.zero_add] at f1
  have f2 := per p (by omega)
  have f3 := per (p+p) (by omega)
  have fn := mono (p+p+p) N (by omega) le_rfl
  obtain ⟨g,hg⟩ := inverse_walk h0 hs
  have bound (j : ℕ) (hj : j ≤ 3*A) := hg j (by omega)
  have low (j t : ℕ) (hj : j ≤ 3*A) (ht : j ≤ f t) : g j ≤ t := by
    by_contra! h
    exact (Nat.not_lt_of_ge ht) ((bound j hj).2.2 t h)
  have gp (j : ℕ) (hj : 1 ≤ j) (h : j ≤ 2*A) : g (j+A) = g j+p := by
    have hj' := bound j (by omega)
    have hja := bound (j+A) (by omega)
    have gj := low j (p+p) (by omega) (by omega)
    have eq := per (g j) (by omega)
    have hle := low (j+A) (g j+p) (by omega) (by omega)
    have hpj : p ≤ g (j+A) := by
      by_contra! ht
      have := mono _ _ (le_of_lt ht) (show p ≤ N by omega)
      omega
    have eq' := per (g (j+A)-p) (by omega)
    rw [Nat.sub_add_cancel hpj] at eq'
    have := low j (g (j+A)-p) (by omega) (by omega)
    omega
  have flat (j t : ℕ) (hj : j+1 ≤ 3*A) (h : g j ≤ t) (h' : t < g (j+1)) : f t = j := by
    have H := bound j (by omega)
    have H' := bound (j+1) hj
    have := H'.2.2 t h'
    have := mono _ _ h (by omega)
    omega
  have strict (j k : ℕ) (h : j < k) (hk : k ≤ 3*A) : g j < g k := by
    have u := bound j (by omega)
    have v := bound k hk
    by_contra! h'
    have := mono _ _ h' u.1
    omega
  obtain ⟨j,hj,hja,down,up⟩ := crossing g A p x hx (by omega) gp
  have s := strict j (j+1) (by omega) (by omega)
  have t := strict (j+2*x) (j+2*x+1) (by omega) (by omega)
  have u := strict (j+x) (j+x+1) (by omega) (by omega)
  have v := strict j (j+x) (by omega) (by omega)
  have z := strict (j+x) (j+A) (by omega) (by omega)
  have q := gp j hj (by omega)
  have r := bound (j+2*x+1) (by omega)
  have y := bound (j+x) (by omega)
  let a := max (g j) (2*g (j+x)+1-g (j+2*x+1))
  have ha : g j ≤ a ∧ a < g (j+1) := by unfold a; omega
  have hb : g (j+2*x) ≤ 2*g (j+x)-a ∧ 2*g (j+x)-a < g (j+2*x+1) := by unfold a; omega
  have lt : a < g (j+x) := lt_of_lt_of_le ha.2 (low (j+1) (g (j+x)) (by omega) (by omega))
  have fa := flat j a (by omega) ha.1 ha.2
  have fb := flat (j+2*x) (2*g (j+x)-a) (by omega) hb.1 hb.2
  refine ⟨a,g (j+x)-a,by omega,by omega,by omega,?_,?_⟩
  · rw [show a+(g (j+x)-a)=g (j+x) by omega]; omega
  · rw [show a+2*(g (j+x)-a)=2*g (j+x)-a by omega,
        show a+(g (j+x)-a)=g (j+x) by omega]; omega

/-- Shift every old progression by a period in step length. The band of short
progressions and the shifted family have disjoint first coordinates. -/
theorem transfer {N p A : ℕ} {f : ℕ → ℕ}
    (h0 : f 0 = 0) (hs : ∀ i, i < N → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (hp : 0 < p) (hn : 3*p ≤ N)
    (per : ∀ i, i+p ≤ N → f (i+p) = f i + A)
    (S : ℕ → Set (ℕ × ℕ))
    (mem : ∀ n d x, (d,x) ∈ S n ↔ 0 < d ∧ ∃ i, i+2*d ≤ n ∧
      f (i+d) = f i + x ∧ f (i+2*d) = f (i+d) + x)
    (fin : ∀ n, n ≤ N → (S n).Finite) :
    A + (S (N-2*p)).ncard ≤ (S N).ncard := by
  let B := {z ∈ S N | z.1 ≤ p}
  have fb : B.Finite := (fin N le_rfl).subset (fun _ h => h.1)
  have surj : Set.Icc 1 A ⊆ Prod.snd '' B := by
    intro x hx
    obtain ⟨i,d,hd,dp,hi,e₁,e₂⟩ := period_band h0 hs hp hn per x hx.1 hx.2
    exact ⟨(d,x), ⟨(mem N d x).mpr ⟨hd,i,hi,e₁,e₂⟩,dp⟩,rfl⟩
  have card := (Set.ncard_le_ncard surj (fb.image _)).trans (Set.ncard_image_le fb)
  rw [Set.ncard_Icc_nat, Nat.add_sub_cancel] at card
  let T := S (N-2*p)
  let lift := fun z : ℕ × ℕ => (z.1+p,z.2+A)
  have inj : Function.Injective lift := by
    rintro ⟨d,x⟩ ⟨e,y⟩ h
    simpa [lift] using h
  have sub : B ∪ lift '' T ⊆ S N := by
    rintro _ (h | ⟨⟨d,x⟩,h,rfl⟩)
    · exact h.1
    obtain ⟨hd,i,hi,e₁,e₂⟩ := (mem _ d x).mp h
    have u := per (i+d) (by omega)
    have v := per (i+2*d) (by omega)
    have z := per (i+2*d+p) (by omega)
    refine (mem N (d+p) (x+A)).mpr ⟨by omega,i,by omega,?_,?_⟩
    · rw [← Nat.add_assoc]; omega
    · rw [show i+2*(d+p)=i+2*d+p+p by omega, ← Nat.add_assoc i d p]; omega
  have dj : Disjoint B (lift '' T) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨⟨d,x⟩,hd,rfl⟩
    have hh : d+p ≤ p := h.2
    have := ((mem _ d x).mp hd).1
    omega
  have le := Set.ncard_le_ncard sub (fin N le_rfl)
  rw [Set.ncard_union_eq dj fb ((fin _ (Nat.sub_le _ _)).image _),
      Set.ncard_image_of_injective _ inj] at le
  exact le_trans (Nat.add_le_add_right card _) le

/- If a width has neither a square nor equal arms separated by one
unmarked letter, the second differences at that width have constant sign. -/
set_option maxHeartbeats 1600000 in
theorem one_sign {N x : ℕ} {f g : ℕ → ℕ}
    (hs : ∀ i, i < N → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (hg : ∀ j, j ≤ f N → g j ≤ N ∧ f (g j) = j ∧ ∀ i, i < g j → f i < j)
    (hx : 0 < x)
    (miss : ¬ ∃ a m b, a ≤ N ∧ m ≤ N ∧ b ≤ N ∧ f m = f a+x ∧ f b = f m+x ∧
      (a+b = 2*m ∨ (a+b = 2*m+1 ∧ f m = f (m+1)))) :
    (∀ j, j+2*x ≤ f N → 2*g (j+x) < g j + g (j+2*x)) ∨
    (∀ j, j+2*x ≤ f N → g j + g (j+2*x) < 2*g (j+x)) := by
  have mono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) : f a ≤ f b := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih => exact le_trans (ih (by omega)) (hs b (by omega)).1
  have flat (j t : ℕ) (hj : j+1 ≤ f N) (h : g j ≤ t) (h' : t < g (j+1)) : f t = j := by
    have H := hg j (by omega)
    have H' := hg (j+1) hj
    have := H'.2.2 t h'
    have := mono _ _ h (by omega)
    omega
  have strict (j : ℕ) (hj : j+1 ≤ f N) : g j < g (j+1) := by
    have a := hg j (by omega)
    have b := hg (j+1) hj
    by_contra! h
    have := mono _ _ h a.1
    omega
  let Q (j : ℕ) := 2*g (j+x) < g j + g (j+2*x)
  have neq (j : ℕ) (h : j+2*x ≤ f N) : g j + g (j+2*x) ≠ 2*g (j+x) := by
    have a := hg j (by omega)
    have b := hg (j+x) (by omega)
    have c := hg (j+2*x) h
    exact fun e => miss ⟨_,_,_,a.1,b.1,c.1,by omega,by omega,Or.inl e⟩
  have next (j : ℕ) (h : j+1+2*x ≤ f N) : Q (j+1) ↔ Q j := by
    have a := hg j (by omega)
    have b := hg (j+x) (by omega)
    have c := hg (j+2*x) (by omega)
    have s := hg (j+1) (by omega)
    have t := hg (j+x+1) (by omega)
    have u := hg (j+2*x+1) (by omega)
    have aa := strict j (by omega)
    have bb := strict (j+x) (by omega)
    have cc := strict (j+2*x) (by omega)
    unfold Q
    rw [show j+1+x=j+x+1 by omega, show j+1+2*x=j+2*x+1 by omega]
    constructor
    · intro ht
      by_contra! hd
      let l := max (g j) (2*g (j+x)+1-g (j+2*x+1))
      let r := 2*g (j+x)-l
      have hl : g j ≤ l ∧ l < g (j+1) := by unfold l; omega
      have hr : g (j+2*x) ≤ r ∧ r < g (j+2*x+1) := by unfold r l; omega
      have el := flat j l (by omega) hl.1 hl.2
      have er := flat (j+2*x) r (by omega) hr.1 hr.2
      exact miss ⟨l,g (j+x),r,by omega,b.1,by omega,by omega,by omega,
        Or.inl (by unfold r; omega)⟩
    · intro hd
      by_contra! ht
      have hne := neq (j+1) h
      rw [show j+1+x=j+x+1 by omega, show j+1+2*x=j+2*x+1 by omega] at hne
      let m := (g j+g (j+2*x))/2
      have hm : g (j+x) ≤ m ∧ m+1 < g (j+x+1) := by unfold m; omega
      have e := flat (j+x) m (by omega) hm.1 (by omega)
      have e' := flat (j+x) (m+1) (by omega) (by omega) hm.2
      refine miss ⟨g j,m,g (j+2*x),a.1,by omega,c.1,by omega,by omega,?_⟩
      by_cases eq : g j+g (j+2*x) = 2*m
      · exact Or.inl eq
      · exact Or.inr ⟨by unfold m at *; omega, e.trans e'.symm⟩
  have same (j : ℕ) (h : j+2*x ≤ f N) : Q j ↔ Q 0 := by
    induction j with
    | zero => exact Iff.rfl
    | succ j ih => exact (next j h).trans (ih (by omega))
  by_cases h : Q 0
  · exact Or.inl fun j hj => (same j hj).mpr h
  · right
    intro j hj
    have := mt (same j hj).mp h
    unfold Q at this
    have := neq j hj
    omega

theorem slope_bound {N : ℕ} (f : ℕ → ℕ)
    (hs : ∀ i, i < N → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (i d : ℕ) (hi : i+d ≤ N) : f i ≤ f (i+d) ∧ f (i+d) ≤ f i+d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := ih (by omega)
    have := hs (i+d) (by omega)
    change f i ≤ f (i+d+1) ∧ f (i+d+1) ≤ f i+d+1; omega

theorem finite_steps {N : ℕ} {f : ℕ → ℕ}
    (hs : ∀ i, i < N → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (S : Set (ℕ × ℕ))
    (mem : ∀ d x, (d,x) ∈ S ↔ 0 < d ∧ ∃ i, i+2*d ≤ N ∧
      f (i+d) = f i + x ∧ f (i+2*d) = f (i+d) + x) :
    S.Finite := by
  apply ((Set.finite_Iic N).prod (Set.finite_Iic N)).subset
  rintro ⟨d,x⟩ h
  obtain ⟨_,i,hi,eq,_⟩ := (mem d x).mp h
  have := slope_bound f hs i d (by omega)
  exact ⟨show d ≤ N by omega,show x ≤ N by omega⟩

/-- A walk of length 4k that survives all four-letter trims and has no short
period has at least k types, under
the two estimates, provided marks are in the majority. -/
theorem aperiodic (h₁ : H1) (h₂ : H2) (k : ℕ) (f : ℕ → ℕ) (h0 : f 0 = 0)
    (hs : ∀ i, i < 4*k → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (hL : 2*k ≤ f (4*k))
    (aper : ∀ p A : ℕ, 0 < p → 3*p ≤ 4*k → ¬∀ i, i+p ≤ 4*k → f (i+p) = f i + A)
    (trim : ∀ a i d x : ℕ, a ≤ 4 → 0 < d → i+2*d ≤ 4*k →
      f (i+d) = f i + x → f (i+2*d) = f (i+d) + x →
      ∃ j, a ≤ j ∧ j+2*d+4 ≤ 4*k+a ∧ f (j+d) = f j + x ∧ f (j+2*d) = f (j+d) + x) :
    k ≤ {z : ℕ × ℕ | 0 < z.1 ∧ ∃ i, i+2*z.1 ≤ 4*k ∧
      f (i+z.1) = f i + z.2 ∧ f (i+2*z.1) = f (i+z.1) + z.2}.ncard := by
  let W := {x : ℕ | 0 < x ∧ x ≤ k ∧ ∃ a m b, a ≤ 4*k ∧ m ≤ 4*k ∧ b ≤ 4*k ∧
      f m = f a + x ∧ f b = f m + x ∧
      (a+b = 2*m ∨ (a+b = 2*m+1 ∧ f m = f (m+1)))}
  by_cases h : Set.Icc 1 k ⊆ W
  · have fw : W.Finite := (Set.finite_Iic k).subset (fun _ w => w.2.1)
    have le := Set.ncard_le_ncard h fw
    rw [Set.ncard_Icc_nat, Nat.add_sub_cancel] at le
    exact le.trans (h₂ k f h0 hs hL aper trim)
  · obtain ⟨x,hx,hmiss⟩ := Set.not_subset.mp h
    obtain ⟨g,hg⟩ := inverse_walk h0 hs
    exact h₁ k f g h0 hs hL aper trim hg ⟨x,hx.1,hx.2,
      fun witness => hmiss ⟨hx.1,hx.2,witness⟩,one_sign hs hg hx.1 (fun witness => hmiss ⟨hx.1,hx.2,witness⟩)⟩

/- In a shortest failure, trimming four letters in any distribution
between the two ends preserves each type. -/
set_option maxHeartbeats 800000 in
theorem trim_four (N : ℕ) (f : ℕ → ℕ)
    (hs : ∀ i, i < N → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (S : (ℕ → ℕ) → ℕ → Set (ℕ × ℕ))
    (mem : ∀ u n d x, (d,x) ∈ S u n ↔ 0 < d ∧ ∃ i, i+2*d ≤ n ∧
      u (i+d) = u i + x ∧ u (i+2*d) = u (i+d) + x)
    (ih : ∀ n, n < N → ∀ u : ℕ → ℕ, u 0 = 0 →
      (∀ i, i < n → u i ≤ u (i+1) ∧ u (i+1) ≤ u i+1) → n/4 ≤ (S u n).ncard)
    (bad : (S f N).ncard < N/4) :
    ∀ a i d x : ℕ, a ≤ 4 → 0 < d → i+2*d ≤ N →
      f (i+d) = f i + x → f (i+2*d) = f (i+d) + x →
      ∃ j, a ≤ j ∧ j+2*d+4 ≤ N+a ∧ f (j+d) = f j + x ∧ f (j+2*d) = f (j+d) + x := by
  intro a i d x ha hd hi h₁ h₂
  let u := fun t => f (a+t)-f a
  have hu (t : ℕ) (ht : t < N-4) : u t ≤ u (t+1) ∧ u (t+1) ≤ u t+1 := by
    have := hs (a+t) (by omega)
    dsimp [u]
    rw [← Nat.add_assoc]
    omega
  have lower := ih (N-4) (by omega) u (by simp [u]) hu
  have witness (b y : ℕ) (h : (b,y) ∈ S u (N-4)) :
      ∃ j, a ≤ j ∧ j+2*b+4 ≤ N+a ∧ f (j+b) = f j + y ∧ f (j+2*b) = f (j+b) + y := by
    obtain ⟨_,j,hj,e₁,e₂⟩ := (mem _ _ _ _).mp h
    have := (slope_bound f hs a j (by omega)).1
    have := (slope_bound f hs a (j+b) (by omega)).1
    have := (slope_bound f hs a (j+2*b) (by omega)).1
    unfold u at e₁ e₂
    refine ⟨a+j,by omega,by omega,?_,?_⟩
    · rw [Nat.add_assoc]; omega
    · rw [Nat.add_assoc, Nat.add_assoc a j b]; omega
  have sub : S u (N-4) ⊆ S f N := by
    rintro ⟨b,y⟩ h
    obtain ⟨j,_,hj,e₁,e₂⟩ := witness b y h
    exact (mem _ _ _ _).mpr ⟨((mem _ _ _ _).mp h).1,j,by omega,e₁,e₂⟩
  have eq := Set.eq_of_subset_of_ncard_le sub (by omega) (finite_steps hs _ (mem f N))
  apply witness
  rw [eq]
  exact (mem _ _ _ _).mpr ⟨hd,i,hi,h₁,h₂⟩

set_option maxHeartbeats 2400000 in
theorem walk_bound (h₁ : H1) (h₂ : H2) (N : ℕ) (f : ℕ → ℕ) (h0 : f 0 = 0)
    (hs : ∀ i, i < N → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1) :
    N/4 ≤ {z : ℕ × ℕ | 0 < z.1 ∧ ∃ i, i+2*z.1 ≤ N ∧
      f (i+z.1) = f i + z.2 ∧ f (i+2*z.1) = f (i+z.1) + z.2}.ncard := by
  let S (u : ℕ → ℕ) (n : ℕ) := {z : ℕ × ℕ | 0 < z.1 ∧ ∃ i, i+2*z.1 ≤ n ∧
      u (i+z.1) = u i + z.2 ∧ u (i+2*z.1) = u (i+z.1) + z.2}
  change N/4 ≤ (S f N).ncard
  induction N using Nat.strong_induction_on generalizing f with
  | h N ih =>
    have fin (u : ℕ → ℕ) (hu : ∀ i, i < N → u i ≤ u (i+1) ∧ u (i+1) ≤ u i+1)
        (n : ℕ) (hn : n ≤ N) : (S u n).Finite :=
      finite_steps (N:=n) (f:=u) (fun i hi => hu i (by omega)) _ (fun _ _ => Iff.rfl)
    by_cases hn : 4*(N/4) < N
    · have sub : S f (4*(N/4)) ⊆ S f N := by
        rintro z ⟨hd,i,hi,a,b⟩
        exact ⟨hd,i,hi.trans hn.le,a,b⟩
      have shorter := ih _ hn f h0 (fun i hi => hs i (by omega))
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 4)] at shorter
      exact shorter.trans (Set.ncard_le_ncard sub (fin f hs N le_rfl))
    have le (i : ℕ) (hi : i ≤ N) : f i ≤ i := by
      have := (slope_bound f hs 0 i (by omega)).2
      simpa [h0] using this
    let g := fun i => i - f i
    have g0 : g 0 = 0 := by simp [g]
    have gs (i : ℕ) (hi : i < N) : g i ≤ g (i+1) ∧ g (i+1) ≤ g i+1 := by
      have := hs i hi
      unfold g
      omega
    have flip : (S g N).ncard ≤ (S f N).ncard := by
      let R := fun z : ℕ × ℕ => (z.1,z.1-z.2)
      have back (d x : ℕ) (h : (d,x) ∈ S g N) : R (d,x) ∈ S f N ∧ R (R (d,x)) = (d,x) := by
        obtain ⟨hd,i,hi,a,b⟩ := h
        change g (i+d) = g i + x at a
        change g (i+2*d) = g (i+d) + x at b
        change i+2*d ≤ N at hi
        have z := (slope_bound g gs i d (by omega)).2
        have := le i (by omega)
        have := le (i+d) (by omega)
        have := le (i+2*d) hi
        dsimp only [g] at a b z
        refine ⟨⟨hd,i,hi,?_,?_⟩,?_⟩
        · change f (i+d) = f i + (d-x); omega
        · change f (i+2*d) = f (i+d) + (d-x); omega
        · exact Prod.ext rfl (show d-(d-x) = x by omega)
      apply Set.ncard_le_ncard_of_injOn R _ _ (fin f hs N le_rfl)
      · rintro ⟨d,x⟩ h
        exact (back d x h).1
      · rintro ⟨d,x⟩ h ⟨e,y⟩ h' eq
        exact (back d x h).2.symm.trans ((congrArg R eq).trans (back e y h').2)
    have no_period (u : ℕ → ℕ) (u0 : u 0 = 0)
        (us : ∀ i, i < N → u i ≤ u (i+1) ∧ u (i+1) ≤ u i+1)
        (bad : (S u N).ncard < N/4)
        (p A : ℕ) (hp : 0 < p) (hN : 3*p ≤ N) (ha : p ≤ 2*A)
        (per : ∀ i, i+p ≤ N → u (i+p) = u i + A) : False := by
      have old := ih (N-2*p) (by omega) u u0 (fun i hi => us i (by omega))
      have := transfer u0 us hp hN per (S u) (fun _ _ _ => Iff.rfl) (fin u us)
      omega
    by_contra! bad
    have gbad : (S g N).ncard < N/4 := lt_of_le_of_lt flip bad
    have af (p A : ℕ) (hp : 0 < p) (hN : 3*p ≤ N)
        (per : ∀ i, i+p ≤ N → f (i+p) = f i + A) : False := by
      by_cases h : p ≤ 2*A
      · exact no_period f h0 hs bad p A hp hN h per
      apply no_period g g0 gs gbad p (p-A) hp hN (by omega)
      intro i hi
      have := per i hi
      have := le i (by omega)
      unfold g
      omega
    have ag (p A : ℕ) (hp : 0 < p) (hN : 3*p ≤ N)
        (per : ∀ i, i+p ≤ N → g (i+p) = g i + A) : False := by
      apply af p (p-A) hp hN
      intro i hi
      have eq := per i hi
      have := le i (by omega)
      have := le (i+p) hi
      have := (slope_bound f hs i p hi).1
      unfold g at eq
      omega
    have finish (u : ℕ → ℕ) (u0 : u 0 = 0)
        (us : ∀ i, i < N → u i ≤ u (i+1) ∧ u (i+1) ≤ u i+1)
        (aper : ∀ p A : ℕ, 0 < p → 3*p ≤ N → ¬∀ i, i+p ≤ N → u (i+p) = u i + A)
        (fail : (S u N).ncard < N/4) (major : N ≤ 2*u N) : N/4 ≤ (S u N).ncard := by
      have trim := trim_four N u us S (fun _ _ _ _ => Iff.rfl) ih fail
      let k := N/4
      have eq : N = 4*k := by unfold k; omega
      have H : k ≤ (S u (4*k)).ncard := by
        rw [eq] at us aper major trim
        exact aperiodic h₁ h₂ k u u0 us (by omega) aper trim
      rwa [← eq] at H
    by_cases h : N ≤ 2*f N
    · exact bad.not_ge (finish f h0 hs af bad h)
    · exact gbad.not_ge (finish g g0 gs ag gbad (by unfold g; omega))

theorem counts (v : List Bool) : v.count false + v.count true = v.length := by
  induction v with
  | nil => rfl
  | cons b v ih => cases b <;> simp <;> omega

theorem step_type (w : List Bool) (i d : ℕ) (hd : 0 < d) (h : i + 2*d ≤ w.length)
    (e : (w.take i).count true + (w.take (i+2*d)).count true = 2 * (w.take (i+d)).count true) :
    (w.drop i).take (2*d) ∈ abSq w := by
  have hl : ((w.drop i).take (2*d)).length = 2*d := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  refine ⟨(List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix, d, hd, hl, ?_⟩
  rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, show 2*d-d=d by omega,
    List.drop_drop, List.perm_iff_count]
  rw [show i+2*d=i+d+d by omega, List.take_add (i:=i+d), List.count_append,
      List.take_add (i:=i) (j:=d), List.count_append] at e
  have h₁ := counts ((w.drop i).take d)
  have h₂ := counts ((w.drop (i+d)).take d)
  simp only [List.length_take, List.length_drop] at h₁ h₂
  intro b
  cases b <;> omega

theorem hit (w : List Bool) (i d b : ℕ) (hd : 0 < d) (h : i + 2*d ≤ w.length)
    (e₁ : (w.take (i+d)).count true = (w.take i).count true + b)
    (e₂ : (w.take (i+2*d)).count true = (w.take (i+d)).count true + b) :
    (d,b) ∈ (fun s : Multiset Bool => (s.card / 2, s.count true / 2)) ''
      (((↑) : List Bool → Multiset Bool) '' abSq w) := by
  refine ⟨↑((w.drop i).take (2*d)), ⟨_, step_type w i d hd h (by omega), rfl⟩, ?_⟩
  rw [List.take_add (i:=i) (j:=2*d), List.count_append] at e₂
  simp only [Multiset.coe_count, Multiset.coe_card]
  rw [List.length_take, List.length_drop]
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem word_bound (h₁ : H1) (h₂ : H2) (w : List Bool) :
    w.length/4 ≤ numDistinct w ∧ w.length/4 ≤ numNonequiv w := by
  let f := fun i => (w.take i).count true
  have hs (i : ℕ) (_ : i < w.length) : f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1 := by
    unfold f
    rw [List.take_add_one, List.count_append]
    cases w[i]? with
    | none => simp
    | some b => cases b <;> simp
  let S := {z : ℕ × ℕ | 0 < z.1 ∧ ∃ i, i+2*z.1 ≤ w.length ∧
      f (i+z.1) = f i + z.2 ∧ f (i+2*z.1) = f (i+z.1) + z.2}
  let T := ((↑) : List Bool → Multiset Bool) '' abSq w
  let code := fun s : Multiset Bool => (s.card/2,s.count true/2)
  have sub : S ⊆ code '' T := by
    rintro ⟨d,x⟩ ⟨hd,i,hi,a,b⟩
    exact hit w i d x hd hi a b
  have finite : (abSq w).Finite := by
    apply (w.sublists.toFinset.finite_toSet).subset
    intro v hv
    simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_sublists] using hv.1.sublist
  have ft : T.Finite := finite.image _
  have bound : w.length/4 ≤ S.ncard := walk_bound h₁ h₂ w.length f rfl hs
  have answer := (bound.trans (Set.ncard_le_ncard sub (ft.image code))).trans (Set.ncard_image_le ft)
  exact ⟨answer.trans (Set.ncard_image_le finite),answer⟩

theorem main : H1 → H2 → OMA.R_oeis_a268084_R1.H2 := by
  intro h₁ h₂ n _
  have minimum (F : List Bool → ℕ) (h : ∀ w, w.length/4 ≤ F w) :
      n/4 ≤ sInf {v : ℕ | ∃ w : List Bool, w.length = n ∧ F w = v} := by
    let X := {v : ℕ | ∃ w : List Bool, w.length = n ∧ F w = v}
    have ne : X.Nonempty := ⟨_, List.replicate n false, List.length_replicate, rfl⟩
    obtain ⟨w,hw,he⟩ := Nat.sInf_mem ne
    have le := h w
    rw [hw] at le
    exact le.trans he.le
  exact ⟨minimum numDistinct (fun w => (word_bound h₁ h₂ w).1),
    minimum numNonequiv (fun w => (word_bound h₁ h₂ w).2)⟩

end OMA.R_oeis_a268084_R1_H2_R2
