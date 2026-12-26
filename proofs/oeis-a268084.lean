import OMAStatements.S_oeis_a268084

/-!
# A268084. A counterexample for abelian-square anagram classes

Use 38 runs of 8001 zeros. The heights in the table are the numbers of ones
preceding the runs. The cuts of the word form a lattice path. An abelian
square determines a three-term progression on this path. We count possible
displacements using a small table of endpoint inequalities.

The odd dilation idea is related to A268084 board note 2850070.
-/

namespace BinaryCounterexample
open OMA.S_oeis_a268084

def h (i : ℕ) : ℕ :=
  ([0,1,4,5,6,7,12,13,14,21,30,51,52,53,54,91,98,135,144,
    217,226,263,270,307,308,309,310,331,340,347,348,349,354,355,356,357,360,361][i]?).getD 361

def labels : List (ℕ × ℕ) :=
  [(0,0), (1,1), (1,7), (1,9), (2,1), (2,37), (3,2), (3,6), (3,38),
   (3,44), (4,4), (4,6), (4,22), (5,5), (5,7), (5,31), (6,37), (7,38)]

theorem heights (i : ℕ) (hi : i ≤ 37) :
    h (i-1) ≤ h i ∧ h i ≤ 361 ∧ h i % 2 = i % 2 ∧ h (37-i) + h i = 361 := by
  have t : ∀ j : Fin 38, h (j.val-1) ≤ h j.val ∧ h j.val ≤ 361 ∧
      h j.val % 2 = j.val % 2 ∧ h (37-j.val) + h j.val = 361 := by
    decide +kernel
  exact t ⟨i, by omega⟩

set_option maxHeartbeats 2500000 in
theorem table (i e : ℕ) (hi : i + e ≤ 37)
    (hl : h (i-1) + h (i+e) ≤ 2 * h (i+e/2))
    (hu : 2 * h (i+e/2) ≤ h i + h (i+e)) :
    (e, h (i+e) - h (i+e/2)) ∈ labels := by
  have t : ∀ a b : Fin 38, a.val + b.val ≤ 37 →
      h (a.val-1) + h (a.val+b.val) ≤ 2 * h (a.val+b.val/2) →
      2 * h (a.val+b.val/2) ≤ h a.val + h (a.val+b.val) →
      (b.val, h (a.val+b.val) - h (a.val+b.val/2)) ∈ labels := by
    decide +kernel
  exact t ⟨i, by omega⟩ ⟨e, by omega⟩ hi hl hu

/-- Coordinates of a possible cut. Closed intervals include the vertical joins. -/
def OnPath (X Y : ℕ) : Prop :=
  X ≤ 304038 ∧ Y ≤ 361 ∧ h ((X-1)/8001) ≤ Y ∧ Y ≤ h (X/8001)

theorem slide {X Y r : ℕ} (p : OnPath X Y) (hr : r ≤ X % 8001) :
    OnPath (X-r) Y := by
  by_cases he : r = 0
  · simpa [he]
  obtain ⟨hx,hy,hl,hu⟩ := p
  have heq : (X-r)/8001 = X/8001 := by omega
  refine ⟨by omega, hy, ?_, by rw [heq]; exact hu⟩
  have h1 := (heights (X/8001) (by omega)).1
  rw [show (X-1)/8001 = X/8001 by omega] at hl
  rcases show (X-r-1)/8001 = X/8001 ∨ (X-r-1)/8001 = X/8001-1 by omega with h2|h2
  · rw [h2]; exact hl
  · rw [h2]; exact h1.trans hl

theorem mirrorHeight (X : ℕ) (hx : X ≤ 304038) :
    h ((304038-X-1)/8001) + h (X/8001) = 361 := by
  by_cases he : X = 304038
  · subst X; decide +kernel
  rw [show (304038-X-1)/8001 = 37-X/8001 by omega]
  exact (heights _ (by omega)).2.2.2

theorem mirror {X Y : ℕ} (p : OnPath X Y) :
    OnPath (304038-X) (361-Y) := by
  obtain ⟨hx,hy,hl,hu⟩ := p
  have hm := mirrorHeight X hx
  have hn := mirrorHeight (304038-X) (by omega)
  rw [show 304038 - (304038-X) = X by omega] at hn
  unfold OnPath
  omega

theorem interior {X Y : ℕ} (p : OnPath X Y) (hx : X % 8001 ≠ 0) :
    Y = h (X/8001) := by
  obtain ⟨_,_,hl,hu⟩ := p
  rw [show (X-1)/8001 = X/8001 by omega] at hl
  exact le_antisymm hu hl

/-- A progression with nonintegral run displacement cannot meet a join at
the middle point. The two endpoint heights would have opposite parities. -/
theorem middle {X Y x y : ℕ} (p : OnPath X Y)
    (q : OnPath (X+2*x) (Y+2*y)) (hx : x % 8001 ≠ 0)
    (hm : (X+x) % 8001 = 0) : False := by
  have hp := p.1
  have hq := q.1
  have a : X % 8001 ≠ 0 := by omega
  have b : (X+2*x) % 8001 ≠ 0 := by omega
  have u := (heights (X/8001) (by omega)).2.2.1
  have v := (heights ((X+2*x)/8001) (by omega)).2.2.1
  rw [← interior p a] at u
  rw [← interior q b] at v
  have hsum : X/8001 + (X+2*x)/8001 + 1 = 2*((X+x)/8001) := by omega
  omega

theorem atJoin {X Y x y : ℕ} (p : OnPath X Y)
    (q : OnPath (X+x) (Y+y)) (r : OnPath (X+2*x) (Y+2*y))
    (hx : x % 8001 ≠ 0) (hp : X % 8001 = 0) :
    (2*x/8001,y) ∈ labels := by
  have hr := r.1
  have h2 : 2*x % 8001 ≠ 0 := by
    intro hz
    exact hx (Nat.mod_eq_zero_of_dvd
      ((show Nat.Coprime 8001 2 by decide).dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hz)))
  have a := interior q (by rw [Nat.add_mod, hp, Nat.zero_add, Nat.mod_mod]; exact hx)
  have b := interior r (by rw [Nat.add_mod, hp, Nat.zero_add, Nat.mod_mod]; exact h2)
  have hdvd := Nat.dvd_of_mod_eq_zero hp
  rw [Nat.add_div_of_dvd_right hdvd, show x/8001 = 2*x/8001/2 by omega] at a
  rw [Nat.add_div_of_dvd_right hdvd] at b
  have h1 := p.2.2.1
  have h0 := p.2.2.2
  rw [show (X-1)/8001 = X/8001-1 by omega] at h1
  have e := table (X/8001) (2*x/8001) (by omega) (by omega) (by omega)
  rw [← a, ← b, show Y+2*y-(Y+y) = y by omega] at e
  exact e

theorem labelOfTriple {X Y x y : ℕ} (p : OnPath X Y)
    (q : OnPath (X+x) (Y+y)) (r : OnPath (X+2*x) (Y+2*y))
    (hx : x % 8001 ≠ 0) :
    (2*x/8001,y) ∈ labels := by
  let t := min (X % 8001) (min ((X+x) % 8001) ((X+2*x) % 8001))
  have t1 : t ≤ X % 8001 := min_le_left _ _
  have t2 : t ≤ (X+x) % 8001 := (min_le_right _ _).trans (min_le_left _ _)
  have t3 : t ≤ (X+2*x) % 8001 := (min_le_right _ _).trans (min_le_right _ _)
  have a := slide p t1
  have b := slide q t2
  have c := slide r t3
  rw [show X+x-t = X-t+x by omega] at b
  rw [show X+2*x-t = X-t+2*x by omega] at c
  rcases show t = X % 8001 ∨ t = (X+x) % 8001 ∨ t = (X+2*x) % 8001 by
    unfold t; omega with h1|h2|h3
  · exact atJoin a b c hx (by omega)
  · exact (middle a c hx (by omega)).elim
  · have hu := c.1
    have hv := c.2.1
    have m1 := mirror c
    have m2 := mirror b
    have m3 := mirror a
    rw [show 304038-(X-t+x) = 304038-(X-t+2*x)+x by omega,
        show 361-(Y+y) = 361-(Y+2*y)+y by omega] at m2
    rw [show 304038-(X-t) = 304038-(X-t+2*x)+2*x by omega,
        show 361-Y = 361-(Y+2*y)+2*y by omega] at m3
    exact atJoin m1 m2 m3 hx (by omega)

/-- A coarse cover for displacements at multiples of 8001, plus the
4000 possible horizontal counts for each label from the endpoint test. -/
def spans : Finset (ℕ × ℕ) :=
  ((Finset.range 20 ×ˢ Finset.range 181).image (fun p => (8001*p.1,p.2))) ∪
  ((labels.toFinset ×ˢ Finset.range 4000).image
    (fun p => (p.1.1*8001/2+1+p.2,p.1.2)))

theorem spansBound : spans.card ≤ 75620 := by
  unfold spans
  refine (Finset.card_union_le _ _).trans
    ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans ?_)
  rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
      Finset.card_range]
  have hl : labels.toFinset.card ≤ 18 := labels.toFinset_card_le
  exact Nat.add_le_add (Nat.le_refl (20*181)) (Nat.mul_le_mul_right 4000 hl)

theorem memSpans {X Y x y : ℕ} (p : OnPath X Y)
    (q : OnPath (X+x) (Y+y)) (r : OnPath (X+2*x) (Y+2*y)) :
    (x,y) ∈ spans := by
  have hu := r.1
  have hv := r.2.1
  apply Finset.mem_union.mpr
  by_cases hx : x % 8001 = 0
  · left
    refine Finset.mem_image.mpr ⟨(x/8001,y), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_range.mpr (by dsimp; omega)⟩, ?_⟩
    exact Prod.ext (by dsimp; omega) rfl
  · right
    have h := labelOfTriple p q r hx
    have hb : x = (2*x/8001)*8001/2+1+(x-((2*x/8001)*8001/2+1)) ∧
        x-((2*x/8001)*8001/2+1) < 4000 := by
      rcases show 2*x/8001 = 2*(x/8001) ∨ 2*x/8001 = 2*(x/8001)+1 by omega with f|f <;> omega
    exact Finset.mem_image.mpr ⟨((2*x/8001,y), x-((2*x/8001)*8001/2+1)),
      Finset.mem_product.mpr ⟨List.mem_toFinset.mpr h, Finset.mem_range.mpr hb.2⟩,
      Prod.ext hb.1.symm rfl⟩

/-- Realize the lattice path by an actual list. -/
def Reach (a b : ℕ) : Prop :=
  ∃ w : List Bool, w.count false = a ∧ w.count true = b ∧
    (∀ u v, u ++ v = w → OnPath (u.count false) (u.count true))

theorem appendRun {a b n : ℕ} {c : Bool} (r : Reach a b)
    (ok : ∀ j ≤ n, OnPath (a + (List.replicate j c).count false)
      (b + (List.replicate j c).count true)) :
    Reach (a + (List.replicate n c).count false) (b + (List.replicate n c).count true) := by
  obtain ⟨w,ha,hb,hw⟩ := r
  refine ⟨w ++ List.replicate n c, by rw [List.count_append, ha],
    by rw [List.count_append, hb], ?_⟩
  intro u v huv
  rcases List.append_eq_append_iff.mp huv with ⟨t,ht,_⟩|⟨t,ht,hv⟩
  · exact hw u t ht.symm
  · have hp : t <+: List.replicate n c := ⟨v,hv.symm⟩
    obtain ⟨hle,he⟩ := List.prefix_replicate_iff.mp hp
    rw [ht, List.count_append, List.count_append, ha, hb, he]
    exact ok _ hle

theorem appendZeros {a b n : ℕ} (r : Reach a b)
    (ok : ∀ j ≤ n, OnPath (a+j) b) : Reach (a+n) b := by
  have c := appendRun (n := n) (c := false) r (by
    simpa [List.count_replicate] using ok)
  simpa [List.count_replicate] using c

theorem segment (i : ℕ) (hi : i ≤ 37) :
    Reach (8001*i) (h (i-1)) → Reach (8001*(i+1)) (h i) := by
  intro r
  obtain ⟨hl,hu,_,_⟩ := heights i hi
  have vert : Reach (8001*i) (h i) := by
    have a : ∀ j ≤ h i - h (i-1), OnPath (8001*i) (h (i-1) + j) := by
      intro j hj
      unfold OnPath
      rw [show (8001*i-1)/8001 = i-1 by omega, show 8001*i/8001 = i by omega]
      omega
    have b := appendRun (n := h i - h (i-1)) (c := true) r (by
      simpa [List.count_replicate] using a)
    simpa [List.count_replicate, Nat.add_sub_of_le hl] using b
  have horiz : ∀ j ≤ 8001, OnPath (8001*i+j) (h i) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst j
      unfold OnPath
      rw [Nat.add_zero, show (8001*i-1)/8001 = i-1 by omega, show 8001*i/8001 = i by omega]
      omega
    have hnext : h i ≤ h (i+1) := by
      by_cases hi' : i = 37
      · subst i; decide
      simpa using (heights (i+1) (by omega)).1
    unfold OnPath
    rw [show (8001*i+j-1)/8001 = i by omega]
    rcases show (8001*i+j)/8001 = i ∨ (8001*i+j)/8001 = i+1 by omega with hx|hx <;>
      rw [hx] <;> omega
  rw [Nat.mul_succ]
  exact appendZeros vert horiz

theorem reached (i : ℕ) (hi : i ≤ 38) : Reach (8001*i) (h (i-1)) := by
  induction i with
  | zero =>
    refine ⟨[],rfl,rfl,?_⟩
    intro u v hv
    have hu : u = [] := (List.append_eq_nil_iff.mp hv).1
    subst u
    unfold OnPath
    decide
  | succ i ih =>
    exact segment i (by omega) (ih (by omega))

theorem size (w : List Bool) : w.length = w.count false + w.count true := by
  induction w with
  | nil => rfl
  | cons c w ih => cases c <;> simp <;> omega

def bag (p : ℕ × ℕ) : Multiset Bool :=
  ↑(List.replicate (p.1+p.1) false ++ List.replicate (p.2+p.2) true)

theorem cover {w : List Bool}
    (hw : ∀ u v, u ++ v = w → OnPath (u.count false) (u.count true)) :
    ((↑) : List Bool → Multiset Bool) '' abSq w ⊆
      (↑(spans.image bag) : Set (Multiset Bool)) := by
  rintro _ ⟨u,⟨⟨a,b,hab⟩,⟨l,_,_,hp⟩⟩,rfl⟩
  let s := u.take l
  let t := u.drop l
  have he : s ++ t = u := List.take_append_drop _ _
  have hs : s.Perm t := hp
  have e : a ++ s ++ t ++ b = w := by rw [List.append_assoc a s t, he, hab]
  have p := hw a (s ++ t ++ b) (by simpa only [List.append_assoc] using e)
  have q := hw (a ++ s) (t ++ b) (by simpa only [List.append_assoc] using e)
  have r := hw (a ++ s ++ t) b e
  rw [List.count_append, List.count_append] at q
  simp only [List.count_append, ← hs.count_eq, Nat.add_assoc, ← two_mul] at r
  apply Finset.mem_image.mpr
  refine ⟨(s.count false, s.count true), memSpans p q r, ?_⟩
  unfold bag
  apply Multiset.coe_eq_coe.mpr
  apply List.perm_iff_count.mpr
  intro c
  rw [← he]
  cases c <;> simp [List.count_append, List.count_replicate, ← hs.count_eq]

theorem bound : minNonequiv 304399 ≤ 75620 := by
  obtain ⟨w,hw0,hw1,hw⟩ := reached 38 (by decide)
  have hwlen : w.length = 304399 := by rw [size,hw0,hw1]; decide +kernel
  have he : minNonequiv 304399 ≤ numNonequiv w :=
    Nat.sInf_le (show numNonequiv w ∈ {k : ℕ | ∃ v : List Bool,
      v.length = 304399 ∧ numNonequiv v = k} from ⟨w,hwlen,rfl⟩)
  refine he.trans ?_
  unfold numNonequiv
  refine (Set.ncard_le_ncard (cover hw) (spans.image bag).finite_toSet).trans ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le.trans spansBound

end BinaryCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a268084.main) := by
  intro h
  have hn := (h 304399 (by decide)).2
  have hb := BinaryCounterexample.bound
  omega
