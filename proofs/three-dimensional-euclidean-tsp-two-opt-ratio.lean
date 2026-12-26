import OMAStatements.S_three_dimensional_euclidean_tsp_two_opt_ratio

/-!
# A multiscale proof of the 2-opt bound in three dimensions

Credit: @mjkang-estrella
The LTS discussion also records @isturiz's alternative tour formalization.
The classical logarithmic bound in fixed dimension is due to Chandra,
Karloff and Tovey. The sharp planar result is by Brodowsky and Hougardy
(https://arxiv.org/abs/2010.02583).
Statement by @nlhoahiep. Source question: G. Narasimhan and M. Smid, Geometric
Spanner Networks, Problem 16,
https://people.scs.carleton.ca/~michiel/SpannerBook/openproblems.html
For the planar result and the obstruction to extending its proof, see
Brodowsky, Hougardy and Zhong, https://arxiv.org/abs/2109.00069, Section 7.

Here the comparison tour is sampled at a fine mesh δ. For lengths in [r,Kr],
a starting point is flat when the points within 2Kr lie in a tube of radius
r/10 about a line through it. At such points we project to that line. The
exchange inequality makes intervals about projected midpoints disjoint
within each orientation. This costs O(1) comparison lengths per band.

The key to summing the nonflat part is to slice the *same* finite sample at
all scales. At a nonflat center there are two separated short walks whose
projections overlap substantially for some direction in a polynomial-size
net. In every common slice, a packing at separation 10Kr can be augmented
when the separation is reduced to 10r/K. Well-separated centers allow these
augmentations simultaneously. The increases telescope across length bands.
This costs O(K^42) comparison lengths in total. Taking K of order
(log n)^(1/84) yields the claimed bound. All estimates are proved below.
-/

namespace SliceTour
open OMA.S_three_dimensional_euclidean_tsp_two_opt_ratio
open Finset Real
open scoped RealInnerProductSpace Classical
noncomputable section

/-! ## Oriented exchange inequality -/

def tailPt (l : List Pt) (i : ℕ) : Pt := l.getD i 0
def headPt (l : List Pt) (i : ℕ) : Pt := tailPt l ((i+1) % l.length)
def cost (a b : ℕ → Pt) (i : ℕ) : ℝ := dist (a i) (b i)
def edge (l : List Pt) := cost (tailPt l) (headPt l)

def Exchange (E : Finset ℕ) (a b : ℕ → Pt) : Prop :=
  ∀ i ∈ E, ∀ j ∈ E, i ≠ j →
    cost a b i + cost a b j ≤ dist (a i) (a j) + dist (b i) (b j)

lemma Exchange.subset {E F : Finset ℕ} {a b : ℕ → Pt} (h : Exchange E a b)
    (hF : F ⊆ E) : Exchange F a b :=
  fun i hi j hj => h i (hF hi) j (hF hj)

section
variable {l : List Pt} {i j : ℕ}

lemma nextPt (h : i+1 < l.length) : headPt l i = tailPt l (i+1) := by
  unfold headPt
  rw [Nat.mod_eq_of_lt h]

lemma rev_len (h : i ≤ j) (hj : j < l.length) :
    (reverseBlock (i+1) (j+1) l).length = l.length := by
  simp only [reverseBlock, List.length_append, List.length_take, List.length_reverse,
    List.length_drop]
  omega

lemma rev_pt (h : i ≤ j) (hj : j < l.length) {k : ℕ} (hk : k < l.length) :
    tailPt (reverseBlock (i+1) (j+1) l) k =
    if i < k ∧ k ≤ j then tailPt l (j - (k - (i+1))) else tailPt l k := by
  have hlen := rev_len h hj
  unfold tailPt
  unfold reverseBlock
  unfold reverseBlock at hlen
  rw [List.append_assoc] at hlen ⊢
  rw [List.getD_eq_getElem _ _ (hk.trans_eq hlen.symm)]
  by_cases hi : k ≤ i
  · rw [if_neg (by omega), List.getElem_append_left (by simp; omega),
        List.getElem_take, List.getD_eq_getElem l 0 hk]
  · rw [List.getElem_append_right (by simp; omega)]
    by_cases hj' : k ≤ j
    · rw [if_pos ⟨by omega,hj'⟩, List.getElem_append_left (by simp; omega),
          List.getElem_reverse, List.getElem_take, List.getElem_drop,
          List.getD_eq_getElem _ _ (by omega)]
      congr 1
      simp only [List.length_take, List.length_drop]
      omega
    · rw [if_neg (by omega), List.getElem_append_right (by simp; omega),
          List.getElem_drop, List.getD_eq_getElem _ _ hk]
      congr 1
      simp only [List.length_take, List.length_drop, List.length_reverse]
      omega

lemma rev_next (h : i ≤ j) (hj : j < l.length) {k : ℕ} (hk : j ≤ k) (hkl : k < l.length) :
    headPt (reverseBlock (i+1) (j+1) l) k = headPt l k := by
  unfold headPt
  rw [rev_len h hj, rev_pt h hj (Nat.mod_lt _ (by omega))]
  have hu : (k+1) % l.length = k+1 ∨ (k+1) % l.length = 0 := by
    rcases lt_or_eq_of_le (show k+1 ≤ l.length by omega) with he|he
    · exact Or.inl (Nat.mod_eq_of_lt he)
    · right; rw [he, Nat.mod_self]
  rw [if_neg (by omega)]

lemma cut_sum (f : ℕ → ℝ) {m : ℕ} (h : i < j) (hj : j < m) :
    ∑ k ∈ range m, f k = (∑ k ∈ range i, f k) + f i +
      (∑ k ∈ range (j-i-1), f (i+1+k)) + f j +
      ∑ k ∈ range (m-j-1), f (j+1+k) := by
  calc
    _ = ∑ k ∈ range (j+1+(m-j-1)), f k := by rw [show j+1+(m-j-1)=m by omega]
    _ = _ := by
      rw [sum_range_add, sum_range_succ, ← sum_range_succ f i,
        ← sum_range_add, show i+1+(j-i-1)=j by omega]

lemma exchange_lt (opt : IsTwoOptimal l) (h : i < j) (hj : j < l.length) :
    edge l i + edge l j ≤ dist (tailPt l i) (tailPt l j) + dist (headPt l i) (headPt l j) := by
  let w := reverseBlock (i+1) (j+1) l
  have hw : w.length = l.length := rev_len h.le hj
  have rp := fun {k} (hk : k < l.length) => rev_pt h.le hj hk
  have hp : ∀ k < i, edge w k = edge l k := by
    intro k hk
    unfold edge cost
    rw [nextPt (l:=w) (by omega), nextPt (l:=l) (by omega), rp (by omega),
      rp (by omega), if_neg (by omega), if_neg (by omega)]
  have hs : ∀ k, j < k → k < l.length → edge w k = edge l k := by
    intro k hk hl
    unfold edge cost
    rw [rp hl, if_neg (by omega), rev_next h.le hj hk.le hl]
  have hm : (∑ k ∈ range (j-i-1), edge w (i+1+k)) =
      ∑ k ∈ range (j-i-1), edge l (i+1+k) := by
    rw [← sum_range_reflect (fun k => edge l (i+1+k))]
    apply sum_congr rfl
    intro k hk
    simp only [mem_range] at hk
    unfold edge cost
    rw [nextPt (l:=w) (by omega), nextPt (l:=l) (by omega), rp (by omega),
      rp (by omega), if_pos (by omega), if_pos (by omega), dist_comm]
    congr 2 <;> omega
  have h1 : edge w i = dist (tailPt l i) (tailPt l j) := by
    unfold edge cost
    rw [nextPt (l:=w) (by omega), rp (by omega), rp (by omega),
      if_neg (by omega), if_pos (by omega), Nat.sub_self, Nat.sub_zero]
  have h2 : edge w j = dist (headPt l i) (headPt l j) := by
    unfold edge cost
    rw [rev_next h.le hj le_rfl hj, nextPt (l:=l) (i:=i) (by omega), rp hj,
      if_pos (by omega), show j-(j-(i+1))=i+1 by omega]
  have ht : (∑ k ∈ range l.length, edge l k) ≤ ∑ k ∈ range w.length, edge w k :=
    opt (i+1) (j+1) (by omega) (by omega)
  have hu : (∑ k ∈ range (l.length-j-1), edge w (j+1+k)) =
      ∑ k ∈ range (l.length-j-1), edge l (j+1+k) := by
    apply sum_congr rfl
    intro k hk
    simp only [mem_range] at hk
    exact hs _ (by omega) (by omega)
  have hv : (∑ k ∈ range i, edge w k) = ∑ k ∈ range i, edge l k :=
    sum_congr rfl fun k hk => hp k (mem_range.mp hk)
  rw [hw, cut_sum _ h hj, cut_sum (edge w) h hj, hv, hu, h1, h2, hm] at ht
  linarith only [ht]

lemma exchange_of_opt (opt : IsTwoOptimal l) :
    Exchange (range l.length) (tailPt l) (headPt l) := by
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact exchange_lt opt h (mem_range.mp hj)
  · rw [add_comm, dist_comm (tailPt l i), dist_comm (headPt l i)]
    exact exchange_lt opt h (mem_range.mp hi)
end

/-! ## A fine finite sample of the comparison tour -/

inductive Walk (S : Finset Pt) (δ : ℝ) (x : Pt) : Pt → Prop
  | nil : x ∈ S → Walk S δ x x
  | snoc {y z : Pt} : Walk S δ x y → z ∈ S → dist y z ≤ δ → Walk S δ x z

section
variable {S T P : Finset Pt} {δ r : ℝ} {x y z : Pt}

lemma Walk.mono (h : Walk S δ x y) (hS : S ⊆ T) : Walk T δ x y := by
  induction h with
  | nil hx => exact .nil (hS hx)
  | snoc _ hz hd ih => exact .snoc ih (hS hz) hd

lemma Walk.last (h : Walk S δ x y) : y ∈ S := by
  cases h with
  | nil hx => exact hx
  | snoc _ hz _ => exact hz

lemma Walk.trans (h : Walk S δ x y) (q : Walk S δ y z) : Walk S δ x z := by
  induction q with
  | nil => exact h
  | snoc _ hz hd ih => exact .snoc ih hz hd

lemma Walk.symm (h : Walk S δ x y) : Walk S δ y x := by
  induction h with
  | nil hx => exact .nil hx
  | snoc h hz hd ih =>
    exact Walk.trans (.snoc (.nil hz) h.last (by rwa [dist_comm])) ih

/-- Stop at the first exit, retaining only samples within twice the requested radius. -/
lemma Walk.exit (h : Walk S δ x y) (hr : 0 < r) (hd : δ ≤ r) (hy : r ≤ dist x y) :
    ∃ z, Walk (S.filter fun t => dist x t ≤ 2*r) δ x z ∧
      r ≤ dist x z ∧ dist x z ≤ 2*r := by
  let T := S.filter fun t => dist x t ≤ 2*r
  have aux : (Walk T δ x y ∧ dist x y < r) ∨
      ∃ z, Walk T δ x z ∧ r ≤ dist x z ∧ dist x z ≤ 2*r := by
    clear hy
    induction h with
    | nil hx =>
      exact Or.inl ⟨.nil (mem_filter.mpr ⟨hx, by rw [dist_self]; positivity⟩),
        by rwa [dist_self]⟩
    | @snoc v w h hw he ih =>
      rcases ih with ⟨p,hv⟩ | hdone
      · have hle : dist x w ≤ 2*r := by linarith [dist_triangle x v w]
        have q : Walk T δ x w := .snoc p (mem_filter.mpr ⟨hw, hle⟩) he
        rcases lt_or_ge (dist x w) r with k|k
        · exact Or.inl ⟨q,k⟩
        · exact Or.inr ⟨w,q,k,hle⟩
      · exact Or.inr hdone
  exact aux.resolve_left fun p => (not_lt_of_ge hy) p.2

lemma segment (hδ : 0 < δ) {k : ℕ} (h : dist x y ≤ (k:ℝ)*δ) :
    ∃ S : Finset Pt, Walk S δ x y ∧ S.card ≤ k+1 := by
  induction k generalizing y with
  | zero =>
    have he : x = y := dist_le_zero.mp (by simpa using h)
    subst y
    exact ⟨{x},.nil (by simp),by simp⟩
  | succ k ih =>
    push_cast at h
    rcases le_or_gt (dist x y) δ with hs|hs
    · exact ⟨insert y {x},.snoc (.nil (by simp)) (by simp) hs,
        (card_insert_le _ _).trans (by simp)⟩
    have hp := hδ.trans hs
    let t := δ / dist x y
    have ht : 0 ≤ t := (div_pos hδ hp).le
    have ht' : t ≤ 1 := (div_le_one hp).mpr hs.le
    have hh : t * ‖x-y‖ = δ := by
      rw [← dist_eq_norm]
      exact div_mul_cancel₀ _ hp.ne'
    let z := y + t • (x-y)
    have hzy : dist z y ≤ δ := by
      rw [dist_eq_norm, show z-y=t • (x-y) by dsimp [z]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hh]
    have hxz : dist x z ≤ (k:ℝ)*δ := by
      rw [dist_eq_norm, show x-z=(1-t) • (x-y) by dsimp [z]; rw [sub_smul, one_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht')]
      rw [dist_eq_norm] at h
      linarith
    obtain ⟨S,p,hS⟩ := ih hxz
    exact ⟨insert y S,.snoc (p.mono (subset_insert _ _)) (mem_insert_self _ _) hzy,
      (card_insert_le _ _).trans (by omega)⟩

def Sample (P S : Finset Pt) (δ : ℝ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, Walk S δ x y
end

section
variable {P : Finset Pt} {l : List Pt} {i : ℕ}
lemma tail_mem (h : IsTour P l) (hi : i < l.length) : tailPt l i ∈ P := by
  rw [← h.2, List.mem_toFinset, tailPt, List.getD_eq_getElem l _ hi]
  exact List.getElem_mem hi

lemma head_mem (h : IsTour P l) (hi : i < l.length) : headPt l i ∈ P :=
  tail_mem h (Nat.mod_lt _ (by omega))

lemma tour_index (h : IsTour P l) {x : Pt} (hx : x ∈ P) :
    ∃ i < l.length, tailPt l i = x := by
  rw [← h.2,List.mem_toFinset,List.mem_iff_getElem] at hx
  obtain ⟨i,hi,he⟩ := hx
  exact ⟨i,hi, by rw [tailPt,List.getD_eq_getElem _ _ hi,he]⟩

lemma tour_card (h : IsTour P l) : P.card = l.length := by
  rw [← h.2,List.toFinset_card_of_nodup h.1]

lemma tour_pos (h : IsTour P l) (hn : 4 ≤ P.card) : 0 < tourLength l := by
  have hlen : 1 < l.length := by rw [← tour_card h]; omega
  change 0 < ∑ i ∈ range l.length, edge l i
  apply lt_of_lt_of_le _ (single_le_sum (f:=edge l) (fun i _ => dist_nonneg)
    (mem_range.mpr (show 0 < l.length by omega)))
  unfold edge cost
  rw [nextPt hlen]
  apply dist_pos.mpr
  rw [tailPt,tailPt,List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ hlen]
  exact fun he => Nat.zero_ne_one (h.1.getElem_inj_iff.mp he)

lemma dist_point (hi : i < l.length) : dist (tailPt l 0) (tailPt l i) ≤ tourLength l := by
  suffices h : dist (tailPt l 0) (tailPt l i) ≤ ∑ j ∈ range i, edge l j from
    h.trans (sum_le_sum_of_subset_of_nonneg (range_mono hi.le) (fun _ _ _ => dist_nonneg))
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, show edge l i = dist (tailPt l i) (tailPt l (i+1)) by
      unfold edge cost; rw [nextPt hi]]
    exact (dist_triangle ..).trans (add_le_add (ih (by omega)) le_rfl)

lemma diameter (h : IsTour P l) {x y : Pt} (hx : x ∈ P) (hy : y ∈ P) :
    dist x y ≤ 2*tourLength l := by
  obtain ⟨i,hi,rfl⟩ := tour_index h hx
  obtain ⟨j,hj,rfl⟩ := tour_index h hy
  linarith [dist_triangle_left (tailPt l i) (tailPt l j) (tailPt l 0), dist_point hi, dist_point hj,
    dist_comm (tailPt l i) (tailPt l 0), dist_comm (tailPt l j) (tailPt l 0)]

lemma build_sample (h : IsTour P l) {δ : ℝ} (hd : 0 < δ) :
    ∃ S, Sample P S δ ∧ (S.card:ℝ) * δ ≤ tourLength l + 2*P.card*δ := by
  have H (i : ℕ) : ∃ T, Walk T δ (tailPt l i) (headPt l i) ∧
      (T.card:ℝ)*δ ≤ edge l i + 2*δ := by
    let d := edge l i
    have h0 : 0 ≤ d := dist_nonneg
    obtain ⟨T,p,hT⟩ := segment (x:=tailPt l i) (y:=headPt l i) (k:=⌈d/δ⌉₊)
      hd ((div_le_iff₀ hd).mp (Nat.le_ceil _))
    have h1 : (T.card:ℝ) ≤ (⌈d/δ⌉₊:ℝ)+1 := by exact_mod_cast hT
    have h2 := (Nat.ceil_lt_add_one (div_nonneg h0 hd.le))
    have h3 : ((⌈d/δ⌉₊:ℝ)-1)*δ < d := (lt_div_iff₀ hd).mp (by linarith)
    exact ⟨T,p, by change _ ≤ d + _; linarith [mul_le_mul_of_nonneg_right h1 hd.le]⟩
  choose T p hT using H
  let S := (range l.length).biUnion T
  have ps (i : ℕ) (hi : i < l.length) : Walk S δ (tailPt l i) (headPt l i) :=
    (p i).mono (subset_biUnion_of_mem T (mem_range.mpr hi))
  have allp (i : ℕ) (hi : i < l.length) : Walk S δ (tailPt l 0) (tailPt l i) := by
    induction i with
    | zero => exact .nil (ps 0 hi).symm.last
    | succ i ih =>
      have q := ps i (by omega)
      rw [nextPt hi] at q
      exact (ih (by omega)).trans q
  refine ⟨S,?_,?_⟩
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := tour_index h hx
    obtain ⟨j,hj,rfl⟩ := tour_index h hy
    exact (allp i hi).symm.trans (allp j hj)
  · have hc : (S.card:ℝ) ≤ ∑ i ∈ range l.length, ((T i).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s:=range l.length) (t:=T))
    refine (mul_le_mul_of_nonneg_right hc hd.le).trans ?_
    rw [sum_mul]
    refine (sum_le_sum (s:=range l.length) (fun i _ => hT i)).trans ?_
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,tour_card h]
    change (∑ i ∈ range l.length, edge l i) + _ ≤ (∑ i ∈ range l.length, edge l i) + _
    exact le_of_eq (by ring)
end

/-! ## Packing finite sets and slicing a walk -/
def Spaced (A : Finset Pt) (r : ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r ≤ dist x y

def pack (S : Finset Pt) (r : ℝ) : ℝ :=
  (((S.powerset.filter fun A => Spaced A r).sup Finset.card : ℕ) : ℝ)

section
variable {S A P : Finset Pt} {r δ : ℝ}

lemma Spaced.subset {T : Finset Pt} (h : Spaced A r) (hT : T ⊆ A) : Spaced T r :=
  fun x hx y hy => h x (hT hx) y (hT hy)

lemma le_pack (hs : A ⊆ S) (ha : Spaced A r) : (A.card:ℝ) ≤ pack S r := by
  unfold pack
  exact_mod_cast (Finset.le_sup (f:=Finset.card)
    (show A ∈ S.powerset.filter (fun B => Spaced B r) from
      mem_filter.mpr ⟨mem_powerset.mpr hs,ha⟩))

lemma pack_max (S : Finset Pt) (r : ℝ) :
    ∃ A ⊆ S, Spaced A r ∧ (A.card:ℝ) = pack S r := by
  let W := S.powerset.filter fun A => Spaced A r
  have hw : W.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Spaced]⟩⟩
  obtain ⟨A,ha,hm⟩ := exists_max_image W Finset.card hw
  obtain ⟨hs,hA⟩ := mem_filter.mp ha
  refine ⟨A,mem_powerset.mp hs,hA,le_antisymm (le_pack (mem_powerset.mp hs) hA) ?_⟩
  unfold pack
  exact_mod_cast (Finset.sup_le hm : W.sup Finset.card ≤ A.card)

lemma pack_bounds (S : Finset Pt) (r : ℝ) : 0 ≤ pack S r ∧ pack S r ≤ S.card := by
  obtain ⟨A,ha,_,he⟩ := pack_max S r
  rw [← he]
  exact ⟨by positivity,by exact_mod_cast card_le_card ha⟩

lemma cover (S : Finset Pt) (hr : 0 < r) :
    ∃ A ⊆ S, Spaced A r ∧ ∀ x ∈ S, ∃ y ∈ A, dist x y < r := by
  obtain ⟨A,hs,ha,he⟩ := pack_max S r
  refine ⟨A,hs,ha,?_⟩
  intro x hx
  by_contra! h
  have hn : x ∉ A := fun hx' => (not_le_of_gt hr) ((h x hx').trans_eq (dist_self _))
  have hp : Spaced (insert x A) r := by
    intro u hu v hv huv
    rcases mem_insert.mp hu with e|hu0 <;> rcases mem_insert.mp hv with f|hv0
    · exact (huv (e.trans f.symm)).elim
    · rw [e]; exact h _ hv0
    · rw [f, dist_comm]; exact h _ hu0
    · exact ha _ hu0 _ hv0 huv
  have he' := le_pack (insert_subset hx hs) hp
  rw [card_insert_of_notMem hn,← he] at he'
  push_cast at he'
  linarith

def bin (f : Pt → ℝ) (h : ℝ) (x : Pt) : ℤ := ⌊f x / h⌋

lemma bin_span {a b h : ℝ} (hh : 0 < h) :
    b-a ≤ ((Icc ⌊a/h⌋ ⌊b/h⌋).card:ℝ)*h := by
  rw [← div_le_iff₀ hh,sub_div,Int.card_Icc]
  have hv : (⌊b/h⌋:ℝ)+1-(⌊a/h⌋:ℝ) ≤ (((⌊b/h⌋+1-⌊a/h⌋).toNat:ℕ):ℝ) := by
    exact_mod_cast Int.self_le_toNat (⌊b/h⌋+1-⌊a/h⌋)
  linarith [Int.floor_le (a/h),Int.lt_floor_add_one (b/h)]

lemma Walk.slice {x y : Pt} (w : Walk S δ x y) {f : Pt → ℝ} {h : ℝ} (hh : 0 < h)
    (hf : ∀ u v, dist u v ≤ δ → f u - f v ≤ h)
    (a b : ℝ) (ha : min (f x) (f y) ≤ a) (hb : b ≤ max (f x) (f y)) :
    Icc ⌊a/h⌋ ⌊b/h⌋ ⊆ S.image (bin f h) := by
  have aux {u v : Pt} (p : Walk S δ u v) {k : ℤ}
      (hl : bin f h u ≤ k) (hu : k ≤ bin f h v) : k ∈ S.image (bin f h) := by
    induction p with
    | nil hx => exact mem_image.mpr ⟨_,hx,le_antisymm hl hu⟩
    | @snoc v z p hz he ih =>
      rcases le_or_gt k (bin f h v) with hm|hm
      · exact ih hm
      have hadd : bin f h z ≤ bin f h v + 1 := by
        unfold bin
        rw [← Int.floor_add_one]
        apply Int.floor_mono
        rw [← sub_le_iff_le_add', ← sub_div, div_le_one hh]
        exact hf _ _ (by rwa [dist_comm])
      exact mem_image.mpr ⟨_,hz,by omega⟩
  intro k hk
  have hL := (Int.floor_mono (div_le_div_of_nonneg_right ha hh.le)).trans (mem_Icc.mp hk).1
  have hU := (mem_Icc.mp hk).2.trans (Int.floor_mono (div_le_div_of_nonneg_right hb hh.le))
  rcases le_total (f x) (f y) with hl|hl
  · rw [min_eq_left hl] at hL
    rw [max_eq_right hl] at hU
    exact aux w hL hU
  · rw [min_eq_right hl] at hL
    rw [max_eq_left hl] at hU
    exact aux w.symm hL hU

lemma Spaced.count (hA : Spaced A r) (hp : A ⊆ P) (w : Sample P S δ)
    (hd : 0 < δ) (hr : 6*δ ≤ r) : (A.card:ℝ)*r ≤ r + 6*S.card*δ := by
  rcases le_or_gt A.card 1 with h|h
  · have h1 : (A.card:ℝ) ≤ 1 := by exact_mod_cast h
    nlinarith [show 0 ≤ (S.card:ℝ)*δ by positivity]
  let B := fun x : Pt => S.filter fun y => dist x y ≤ 2*(r/6)
  have disj : (A:Set Pt).PairwiseDisjoint B := by
    intro x hx y hy hne
    apply disjoint_left.mpr
    intro z hxz hyz
    have h1 := (mem_filter.mp hxz).2
    have h2 := (mem_filter.mp hyz).2
    have h3 := hA _ hx _ hy hne
    linarith [dist_triangle_right x y z]
  have hcount (x : Pt) (hx : x ∈ A) : r/6 ≤ ((B x).card:ℝ)*δ := by
    obtain ⟨y,hy,hne⟩ := exists_mem_ne h x
    obtain ⟨z,p,hz,_⟩ := (w _ (hp hx) _ (hp hy)).exit (r:=r/6)
      (by linarith) (by linarith) (by linarith [hA x hx y hy (Ne.symm hne)])
    have hi := p.slice (f:=dist x) hd
      (fun a b hab => by linarith [dist_triangle x b a,dist_comm a b]) 0 (r/6)
      (min_le_of_left_le (by simp)) (le_max_of_le_right hz)
    have hi' : ((Icc ⌊(0:ℝ)/δ⌋ ⌊(r/6)/δ⌋).card:ℝ) ≤ (B x).card := by
      exact_mod_cast (card_le_card hi).trans card_image_le
    linarith [bin_span (a:=0) (b:=r/6) hd, mul_le_mul_of_nonneg_right hi' hd.le]
  have hb : ∑ x ∈ A, ((B x).card:ℝ) ≤ S.card := by
    have hc : A.biUnion B ⊆ S := by
      intro y hy
      obtain ⟨x,_,hx⟩ := mem_biUnion.mp hy
      exact (mem_filter.mp hx).1
    have he := card_le_card hc
    rw [card_biUnion disj] at he
    exact_mod_cast he
  have hh := sum_le_sum hcount
  rw [sum_const,nsmul_eq_mul,← sum_mul] at hh
  linarith [mul_le_mul_of_nonneg_right hb hd.le]
end

/-! ## Coordinate grids in three dimensions -/
def code (q : ℝ) (x : Pt) (i : Fin 3) : ℤ := ⌊q * x i⌋
def cube (B : ℝ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 3 => Icc ⌊-B⌋ ⌊B⌋)

lemma code_mem {x : Pt} {B q : ℝ} (hq : 0 < q) (hx : ‖x‖ * q ≤ B) :
    code q x ∈ cube B := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have h : |q * x i| ≤ B := by
    rw [abs_mul,abs_of_pos hq,mul_comm,← Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) hq.le).trans hx
  exact mem_Icc.mpr ⟨Int.floor_mono (abs_le.mp h).1,Int.floor_mono (abs_le.mp h).2⟩

lemma cube_count {B : ℝ} (hb : 1 ≤ B) : ((cube B).card:ℝ) ≤ (4*B)^3 := by
  have h0 : ⌊-B⌋ ≤ ⌊B⌋ := Int.floor_mono (by linarith)
  have h1 : (((⌊B⌋+1-⌊-B⌋).toNat:ℕ):ℝ) ≤ 4*B := by
    have he : (((⌊B⌋+1-⌊-B⌋).toNat:ℕ):ℝ) = (⌊B⌋:ℝ)+1-(⌊-B⌋:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ ⌊B⌋+1-⌊-B⌋ by omega)
    linarith [Int.lt_floor_add_one (-B),Int.floor_le B]
  simp only [cube,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,
    Int.card_Icc,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) h1 3

lemma code_close {x y : Pt} {q : ℝ} (hq : 0 < q) (he : code q x = code q y) :
    dist x y ≤ 2/q := by
  have h (i : Fin 3) : ‖(x-y) i‖ ≤ 1/q := by
    have e : ⌊q*x i⌋ = ⌊q*y i⌋ := congrFun he i
    rw [PiLp.sub_apply, Real.norm_eq_abs, le_div_iff₀ hq, ← abs_of_pos hq,
      ← abs_mul, abs_le]
    have e' : (⌊q*x i⌋:ℝ) = (⌊q*y i⌋:ℝ) := by rw [e]
    constructor <;> linarith [Int.lt_floor_add_one (q*x i),Int.lt_floor_add_one (q*y i),
      Int.floor_le (q*x i),Int.floor_le (q*y i)]
  have hs : ‖x-y‖^2 ≤ ∑ _i : Fin 3, (1/q)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
  rw [dist_eq_norm]
  have hq' : 0 < 2/q := by positivity
  have ht : 2/q = 2*(1/q) := by ring
  nlinarith [sq_nonneg (1/q),show (2/q)^2 = 4*(1/q)^2 by ring]

def Directions (K : ℝ) (T : Finset Pt) : Prop :=
  (T.card:ℝ) ≤ K^24 ∧ ∀ x : Pt, ‖x‖ ≤ K^2 →
    ∃ F ∈ T, ‖F‖ ≤ K^2 ∧ dist F x ≤ 1/K^4

lemma directions {K : ℝ} (hk : 10000 ≤ K) : ∃ T, Directions K T := by
  have h0 : 1 ≤ K := by linarith
  have kp : 0 < K := by linarith
  let q := 2*K^4
  have hq : 0 < q := by dsimp [q]; positivity
  have hh (c : Fin 3 → ℤ) : ∃ F : Pt,
      (∃ x : Pt, ‖x‖ ≤ K^2 ∧ code q x = c) → ‖F‖ ≤ K^2 ∧ code q F = c := by
    by_cases h : ∃ x : Pt, ‖x‖ ≤ K^2 ∧ code q x = c
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun hn => (h hn).elim⟩
  choose f hf using hh
  refine ⟨(cube (K^2*q)).image f,?_,?_⟩
  · have h1 := one_le_pow₀ h0 (n:=6)
    have hB : 1 ≤ K^2*q := by dsimp [q]; linarith
    have hc : (((cube (K^2*q)).image f).card:ℝ) ≤ (cube (K^2*q)).card :=
      by exact_mod_cast card_image_le
    refine hc.trans ((cube_count hB).trans ?_)
    have ha : 4*(K^2*q) ≤ K^8 := by
      dsimp [q]
      have h2 : 8 ≤ K^2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ K^6 by positivity)]
    exact (pow_le_pow_left₀ (by positivity) ha 3).trans_eq (by ring)
  · intro x hx
    have h := hf (code q x) ⟨x,hx,rfl⟩
    exact ⟨f (code q x),mem_image_of_mem _ (code_mem hq (mul_le_mul_of_nonneg_right hx hq.le)),
      h.1,(code_close hq h.2).trans_eq (by dsimp [q]; field_simp)⟩

/-- A crude local bound on the number of oriented edges. -/
lemma local_count {K r : ℝ} (hk : 10000 ≤ K) (hr : 0 < r)
    {E : Finset ℕ} {a b : ℕ → Pt} (h : Exchange E a b)
    {x : Pt} (ha : ∀ i ∈ E, dist (a i) x ≤ 20*K*r)
    (hl : ∀ i ∈ E, r ≤ cost a b i ∧ cost a b i ≤ K*r) :
    (E.card:ℝ) ≤ K^12 := by
  have kp : 0 < K := by linarith
  let q := 4/r
  have hq : 0 < q := by dsimp [q]; positivity
  let C := cube (84*K)
  have hc (v : Pt) (hv : dist v x ≤ 21*K*r) : code q (v-x) ∈ C := by
    rw [dist_eq_norm] at hv
    apply code_mem hq
    exact (mul_le_mul_of_nonneg_right hv hq.le).trans_eq (by dsimp [q]; field_simp; ring)
  have hd (v w : Pt) (he : code q (v-x) = code q (w-x)) : dist v w ≤ r/2 := by
    have h' := code_close hq he
    rw [dist_sub_right] at h'
    exact h'.trans_eq (by dsimp [q]; field_simp; norm_num)
  let f := fun i => (code q (a i-x), code q (b i-x))
  have hj : E.card ≤ (C ×ˢ C).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      have h1 := ha i hi
      have h2 := (hl i hi).2
      unfold cost at h2
      exact mem_product.mpr ⟨hc _ (by nlinarith),hc _ (by linarith [dist_triangle_left (b i) x (a i)])⟩
    · intro i hi j hj he
      by_contra hn
      have h1 := hd _ _ (congrArg Prod.fst he)
      have h2 := hd _ _ (congrArg Prod.snd he)
      linarith only [h1,h2,(hl i hi).1,(hl j hj).1,h i hi j hj hn,hr]
  have hc' : (C.card:ℝ) ≤ K^6 := by
    refine (cube_count (B:=84*K) (by linarith)).trans ?_
    exact (pow_le_pow_left₀ (by positivity) (show 4*(84*K) ≤ K^2 by nlinarith) 3).trans_eq
      (by ring)
  rw [card_product] at hj
  have ht : (E.card:ℝ) ≤ (C.card:ℝ)*C.card := by exact_mod_cast hj
  exact ht.trans ((mul_self_le_mul_self (by positivity) hc').trans_eq (by ring))

/-! ## The nearly collinear part of one band -/

def perp (u v : Pt) : Pt := v - ⟪u,v⟫ • u

def Flat (P : Finset Pt) (K r : ℝ) (x : Pt) : Prop :=
  ∃ u : Pt, ‖u‖ = 1 ∧ ∀ y ∈ P, dist y x ≤ 2*K*r → ‖perp u (y-x)‖ ≤ r/10

lemma intervals (E : Finset ℕ) (m w : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (bounds : ∀ i ∈ E, a ≤ m i - w i ∧ m i + w i ≤ b)
    (gap : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → m i ≤ m j → m i + w i ≤ m j - w j) :
    2*(∑ i ∈ E, w i) ≤ b-a := by
  induction E using Finset.strongInductionOn generalizing a with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with h|h
    · simp only [h,sum_empty]; linarith
    obtain ⟨i,hi,hm⟩ := exists_min_image E m h
    have h' := ih _ (erase_ssubset hi) (bounds i hi).2
      (fun j hj => ⟨gap i hi j (mem_erase.mp hj).2 (Ne.symm (mem_erase.mp hj).1)
        (hm j (mem_erase.mp hj).2),(bounds j (mem_erase.mp hj).2).2⟩)
      (fun j hj k hk => gap j (mem_erase.mp hj).2 k (mem_erase.mp hk).2)
    rw [← add_sum_erase E w hi]
    linarith [(bounds i hi).1]

lemma line_cost {E : Finset ℕ} {a b : ℕ → Pt} {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (h : Exchange E a b) (f : Pt → ℝ)
    (hproj : ∀ i ∈ E, |f (a i)| ≤ 2*R ∧ |f (b i)| ≤ 2*R ∧
      r ≤ cost a b i ∧ cost a b i ≤ R ∧
      f (a i) ≤ f (b i) ∧ f (b i) - f (a i) ≤ cost a b i ∧
      cost a b i ≤ f (b i) - f (a i) + r/5)
    (herr : ∀ i ∈ E, ∀ j ∈ E, dist (a i) (a j) ≤ |f (a i) - f (a j)| + r/5 ∧
      dist (b i) (b j) ≤ |f (b i) - f (b j)| + r/5) :
    (∑ i ∈ E, cost a b i) ≤ 12*R := by
  let m := fun i => (f (a i)+f (b i))/2
  let w := fun i => cost a b i / 4
  have hb (i : ℕ) (hi : i ∈ E) : -3*R ≤ m i - w i ∧ m i + w i ≤ 3*R := by
    obtain ⟨ha,hb,_,hc,_⟩ := hproj i hi
    dsimp [m,w]
    constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,
      (abs_le.mp hb).2]
  have hg (i : ℕ) (hi : i ∈ E) (j : ℕ) (hj : j ∈ E) (ne : i ≠ j) (hm : m i ≤ m j) :
      m i + w i ≤ m j - w j := by
    obtain ⟨_,_,li,_,_,ui,_⟩ := hproj i hi
    obtain ⟨_,_,lj,_,_,uj,_⟩ := hproj j hj
    obtain ⟨he,hf⟩ := herr i hi j hj
    have hx := h i hi j hj ne
    dsimp [m,w] at hm ⊢
    rcases le_total (f (a i)) (f (a j)) with u|u <;>
      rcases le_total (f (b i)) (f (b j)) with v|v <;>
      simp only [abs_of_nonpos (sub_nonpos.mpr u), abs_of_nonpos (sub_nonpos.mpr v),
        abs_of_nonneg (sub_nonneg.mpr u),abs_of_nonneg (sub_nonneg.mpr v)] at he hf <;>
      linarith only [li,lj,ui,uj,hr,he,hf,hx,hm,
        (hproj i hi).2.2.2.2.2.2,(hproj j hj).2.2.2.2.2.2]
  have hs := intervals E m w (show -3*R ≤ 3*R by linarith) hb hg
  dsimp [w] at hs
  rw [← sum_div] at hs
  linarith

lemma proj_le {u : Pt} (hu : ‖u‖ = 1) (x : Pt) : |⟪u,x⟫| ≤ ‖x‖ :=
  (abs_real_inner_le_norm u x).trans_eq (by rw [hu,one_mul])

lemma flat_cost {P : Finset Pt} {x : Pt} {K r : ℝ} (hk : 0 < K) (hr : 0 < r)
    (flat : Flat P K r x) {E : Finset ℕ} {a b : ℕ → Pt} (h : Exchange E a b)
    (hp : ∀ i ∈ E, a i ∈ P ∧ b i ∈ P)
    (ha : ∀ i ∈ E, dist (a i) x ≤ K*r)
    (hl : ∀ i ∈ E, r ≤ cost a b i ∧ cost a b i ≤ K*r) :
    (∑ i ∈ E, cost a b i) ≤ 24*(K*r) := by
  obtain ⟨u,hu,hf⟩ := flat
  let f := fun z : Pt => ⟪u,z-x⟫
  have he (y z : Pt) (hy : y ∈ P) (hz : z ∈ P)
      (hy' : dist y x ≤ 2*K*r) (hz' : dist z x ≤ 2*K*r) :
      dist y z ≤ |f y - f z| + r/5 := by
    have hh : y-z = (f y-f z) • u + (perp u (y-x)-perp u (z-x)) := by
      dsimp [f,perp]; rw [sub_smul]; abel
    rw [dist_eq_norm,hh]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,hu,mul_one,Real.norm_eq_abs]
    linarith [norm_sub_le (perp u (y-x)) (perp u (z-x)),hf y hy hy',hf z hz hz']
  have a1 (i : ℕ) (hi : i ∈ E) : dist (a i) x ≤ 2*K*r := by
    linarith [ha i hi, show 0 ≤ K*r by positivity]
  have b1 (i : ℕ) (hi : i ∈ E) : dist (b i) x ≤ 2*K*r := by
    have hv := (hl i hi).2
    unfold cost at hv
    linarith [ha i hi,dist_triangle_left (b i) x (a i)]
  have hp' (i : ℕ) (hi : i ∈ E) :
      |f (a i)| ≤ 2*(K*r) ∧ |f (b i)| ≤ 2*(K*r) ∧
      |f (a i) - f (b i)| ≤ cost a b i ∧ cost a b i ≤ |f (a i) - f (b i)| + r/5 := by
    have hq := proj_le hu (a i - b i)
    have hq' : ⟪u,a i-b i⟫ = f (a i) - f (b i) := by
      dsimp [f]; rw [← inner_sub_right,sub_sub_sub_cancel_right]
    rw [hq',← dist_eq_norm] at hq
    refine ⟨(proj_le hu _).trans ?_,(proj_le hu _).trans ?_,hq,
      he _ _ (hp i hi).1 (hp i hi).2 (a1 i hi) (b1 i hi)⟩
    · rw [← dist_eq_norm]; linarith [a1 i hi]
    · rw [← dist_eq_norm]; linarith [b1 i hi]
  let q := fun i => f (a i) ≤ f (b i)
  rw [← sum_filter_add_sum_filter_not E q]
  have hh : 0 ≤ K*r := by positivity
  have h1 : (∑ i ∈ E with q i, cost a b i) ≤ 12*(K*r) := by
    apply line_cost hr hh (h.subset (filter_subset _ _)) f
    · intro i hi
      obtain ⟨hi,hq⟩ := mem_filter.mp hi
      obtain ⟨a2,b2,c1,c2⟩ := hp' i hi
      change f (a i) ≤ f (b i) at hq
      rw [abs_of_nonpos (sub_nonpos.mpr hq),neg_sub] at c1 c2
      exact ⟨a2,b2,(hl i hi).1,(hl i hi).2,hq,c1,c2⟩
    · intro i hi j hj
      have hi := (mem_filter.mp hi).1
      have hj := (mem_filter.mp hj).1
      exact ⟨he _ _ (hp i hi).1 (hp j hj).1 (a1 i hi) (a1 j hj),
        he _ _ (hp i hi).2 (hp j hj).2 (b1 i hi) (b1 j hj)⟩
  have h2 : (∑ i ∈ E with ¬q i, cost a b i) ≤ 12*(K*r) := by
    apply line_cost hr hh (h.subset (filter_subset _ _)) (fun t => -f t)
    · intro i hi
      obtain ⟨hi,hq⟩ := mem_filter.mp hi
      obtain ⟨a2,b2,c1,c2⟩ := hp' i hi
      have hq : f (b i) ≤ f (a i) := le_of_not_ge hq
      rw [abs_of_nonneg (sub_nonneg.mpr hq)] at c1 c2
      simp only [abs_neg,neg_sub_neg]
      exact ⟨a2,b2,(hl i hi).1,(hl i hi).2,neg_le_neg hq,c1,c2⟩
    · intro i hi j hj
      have hi := (mem_filter.mp hi).1
      have hj := (mem_filter.mp hj).1
      simp only [neg_sub_neg]
      rw [abs_sub_comm (f (a j)), abs_sub_comm (f (b j))]
      exact ⟨he _ _ (hp i hi).1 (hp j hj).1 (a1 i hi) (a1 j hj),
        he _ _ (hp i hi).2 (hp j hj).2 (b1 i hi) (b1 j hj)⟩
  linarith

/-! ## Finding a common direction at a nonflat center -/

lemma unit_of_pos (v : Pt) (h : 0 < ‖v‖) :
    ∃ u : Pt, ‖u‖ = 1 ∧ v = ‖v‖ • u := by
  refine ⟨‖v‖⁻¹ • v,?_,?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ‖v‖⁻¹),
      inv_mul_cancel₀ h.ne']
  · rw [smul_smul,mul_inv_cancel₀ h.ne',one_smul]

lemma perp_facts {u : Pt} (hu : ‖u‖ = 1) (z : Pt) :
    ⟪perp u z,u⟫ = 0 ∧ ⟪perp u z,z⟫ = ‖perp u z‖^2 ∧ ‖perp u z‖ ≤ ‖z‖ := by
  have he : ⟪perp u z,u⟫ = 0 := by
    rw [perp,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu,real_inner_comm z u]
    ring
  have h2 : ⟪perp u z,z⟫ = ‖perp u z‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv => rhs; arg 3; unfold perp
    rw [inner_sub_right,real_inner_smul_right,he,mul_zero,sub_zero]
  refine ⟨he,h2,?_⟩
  have h3 := (le_abs_self _).trans (abs_real_inner_le_norm (perp u z) z)
  rw [h2] at h3
  nlinarith [norm_nonneg z]

lemma transverse {K r d : ℝ} (hk : 10000 ≤ K) (hr : 0 < r)
    (hd : r/100 ≤ d) (hd' : d ≤ r/50)
    {u : Pt} (hu : ‖u‖ = 1) {z : Pt} (hz : ‖z‖ ≤ 2*K*r) (hb : r/10 < ‖perp u z‖) :
    ∃ F : Pt, ‖F‖ ≤ 100*K ∧ ⟪F,d • u⟫ = d ∧ ⟪F,z⟫ = d/2 := by
  let b := perp u z
  have hp : 0 < ‖b‖ := by dsimp [b]; linarith
  obtain ⟨h1,h2,_⟩ := perp_facts hu z
  let c := (d/2 - ⟪u,z⟫) / ‖b‖^2
  refine ⟨u + c • b,?_,?_,?_⟩
  · have hv : |d/2 - ⟪u,z⟫| ≤ 99*K*‖b‖ := by
      obtain ⟨lo,hi⟩ := abs_le.mp (proj_le hu z)
      have ht := mul_le_mul_of_nonneg_left hb.le (show 0 ≤ K by linarith)
      have hl := mul_le_mul_of_nonneg_right hk hr.le
      dsimp [b]
      rw [abs_le]
      constructor <;> linarith
    refine (norm_add_le ..).trans ?_
    have hc : |c| * ‖b‖ ≤ 99*K := by
      dsimp [c]
      rw [abs_div,abs_of_pos (by positivity : 0 < ‖b‖^2), div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hv hp.le]
    rw [norm_smul,hu,Real.norm_eq_abs]
    linarith
  · rw [real_inner_smul_right,inner_add_left,real_inner_smul_left,
       real_inner_self_eq_norm_sq,hu,show ⟪b,u⟫ = 0 from h1]
    ring
  · rw [inner_add_left,real_inner_smul_left,show ⟪b,z⟫ = ‖b‖^2 from h2]
    dsimp only [c]
    rw [div_mul_cancel₀ _ (by positivity)]
    ring

lemma shift_direction (F v : Pt) (hv : 0 < ‖v‖) (a : ℝ) (ha : 0 < a) :
    ∃ G : Pt, dist G F ≤ a ∧ a*‖v‖ ≤ |⟪G,v⟫| := by
  obtain ⟨u,hu,he⟩ := unit_of_pos v hv
  have h1 : ⟪u,v⟫ = ‖v‖ := by
    conv => lhs; arg 3; rw [he]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq,hu]; ring
  have h2 : ‖a • u‖ = a := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,hu,mul_one]
  rcases le_total 0 ⟪F,v⟫ with h|h
  · refine ⟨F+a • u,?_,?_⟩
    · rw [dist_eq_norm,add_sub_cancel_left,h2]
    · rw [inner_add_left,real_inner_smul_left,h1]
      exact le_trans (by linarith) (le_abs_self _)
  · refine ⟨F-a • u,?_,?_⟩
    · rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,h2]
    · rw [inner_sub_left,real_inner_smul_left,h1]
      exact le_trans (by linarith) (neg_le_abs _)

lemma proj_error {u v : Pt} {a b : ℝ} (ha : dist u v ≤ a) {x : Pt} (hb : ‖x‖ ≤ b) :
    |⟪u,x⟫-⟪v,x⟫| ≤ a*b := by
  rw [dist_eq_norm] at ha
  rw [← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

lemma find_direction {K r d : ℝ} {T : Finset Pt} (dir : Directions K T)
    (hk : 10000 ≤ K) (hr : 0 < r) (hd : r/100 ≤ d) (hd' : d ≤ r/50)
    {u : Pt} (hu : ‖u‖ = 1) {z v : Pt} (hz : ‖z‖ ≤ 2*K*r) (hb : r/10 < ‖perp u z‖)
    (hv : r/100 ≤ ‖v‖) (hv' : ‖v‖ ≤ r/50) :
    ∃ F ∈ T, ‖F‖ ≤ K^2 ∧ d-r/1000 ≤ ⟪F,d • u⟫ ∧
      d/2-r/1000 ≤ ⟪F,z⟫ ∧ ⟪F,z⟫ ≤ d/2+r/1000 ∧ r/K^3 ≤ |⟪F,v⟫| := by
  have kp : 0 < K := by linarith
  have dp : 0 < d := by linarith
  obtain ⟨F0,h0,h1,h2⟩ := transverse hk hr hd hd' hu hz hb
  obtain ⟨G,hg,hg'⟩ := shift_direction F0 v (by linarith) (1/(10000*K)) (by positivity)
  have hgn : ‖G‖ ≤ K^2 := by
    have hq : 1/(10000*K) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [dist_eq_norm] at hg
    nlinarith [norm_sub_norm_le G F0]
  obtain ⟨F,hF,hfn,he⟩ := dir.2 G hgn
  have hk2 : 10^8 ≤ K^2 := by nlinarith
  have hk3 : 10^12 ≤ K^3 := by linarith [mul_le_mul_of_nonneg_right hk2 kp.le]
  have hw : 1/K^4 ≤ 1/(10000*K) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith [mul_le_mul_of_nonneg_right hk3 kp.le]
  have hf0 : dist F F0 ≤ 2/(10000*K) := by
    rw [show (2:ℝ)/(10000*K)=1/(10000*K)+1/(10000*K) by ring]
    exact (dist_triangle F G F0).trans (add_le_add (he.trans hw) hg)
  have err (x : Pt) (hx : ‖x‖ ≤ 2*K*r) : |⟪F,x⟫-⟪F0,x⟫| ≤ r/1000 := by
    refine (proj_error hf0 hx).trans ?_
    field_simp
    linarith
  have hu' : ‖d • u‖ ≤ 2*K*r := by
    rw [norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_pos dp]
    linarith [mul_le_mul_of_nonneg_right hk hr.le]
  have h3 := err _ hu'
  have h4 := err _ hz
  rw [h1] at h3
  rw [h2] at h4
  refine ⟨F,hF,hfn,by linarith [(abs_le.mp h3).1],
    by linarith [(abs_le.mp h4).1],by linarith [(abs_le.mp h4).2],?_⟩
  have h5 := (abs_sub_abs_le_abs_sub ⟪G,v⟫ ⟪F,v⟫).trans
    (proj_error (by rwa [dist_comm] : dist G F ≤ 1/K^4) hv')
  have h6 : r/K^3 + 1/K^4*(r/50) ≤ 1/(10000*K)*(r/100) := by
    field_simp
    linarith [mul_le_mul_of_nonneg_right hk2 kp.le]
  linarith only [h5,h6,hg',mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 1/(10000*K) by positivity)]

/-! ## Two nearby portions of the walk hit many of the same slices -/

def label (K δ : ℝ) (F : Pt) : Pt → ℤ := bin (fun x => ⟪F,x⟫) (K^2*δ)
def fiber (S : Finset Pt) (K δ : ℝ) (F : Pt) (k : ℤ) :=
  S.filter fun x => label K δ F x = k

def PairAt (S : Finset Pt) (K r : ℝ) (x : Pt) : Prop :=
  ∃ y ∈ S, ∃ z ∈ S, dist x y ≤ 3*K*r ∧ dist x z ≤ 3*K*r ∧ r/20 ≤ dist y z

def marks (S : Finset Pt) (K δ r : ℝ) (x F : Pt) : Finset ℤ :=
  (S.image (label K δ F)).filter fun k => PairAt (fiber S K δ F k) K r x

lemma common_interval {a b c e d r w : ℝ} (hw : w ≤ r/1000)
    (hd : r/100 ≤ d) (hb : d-r/1000 ≤ b-a)
    (hc : d/2-r/1000 ≤ c-a) (hc' : c-a ≤ d/2+r/1000) (he : w ≤ |e-c|) :
    ∃ l u : ℝ, w ≤ u-l ∧ min a b ≤ l ∧ u ≤ max a b ∧ min c e ≤ l ∧ u ≤ max c e := by
  rcases le_total c e with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at he
    exact ⟨c,c+w,by linarith,min_le_of_left_le (by linarith),
      le_max_of_le_right (by linarith),min_le_left _ _,le_max_of_le_right (by linarith)⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at he
    exact ⟨c-w,c,by linarith,min_le_of_left_le (by linarith),
      le_max_of_le_right (by linarith),min_le_of_right_le (by linarith),le_max_left _ _⟩

section
variable {S P T : Finset Pt} {K r δ : ℝ} {x : Pt}

lemma small_scale (hk : 10000 ≤ K) (hd : 0 < δ) (hs : δ*K^10 ≤ r) :
    δ ≤ r/100 ∧ 6*δ ≤ K*r := by
  have hp : 1 ≤ K := by linarith
  have h1 : 100 ≤ K^10 := le_trans (by linarith : (100:ℝ) ≤ K)
    (le_self_pow₀ hp (by decide))
  have h2 := mul_le_mul_of_nonneg_left h1 hd.le
  have hr : 0 ≤ r := by linarith
  constructor <;> linarith [mul_le_mul_of_nonneg_right hp hr]

lemma many_marks (dir : Directions K T) (hk : 10000 ≤ K) (hr : 0 < r)
    (hd : 0 < δ) (hs : δ*K^10 ≤ r) (sample : Sample P S δ) (hx : x ∈ P)
    (far : ∃ y ∈ P, r ≤ dist x y) (bad : ¬Flat P K r x) :
    ∃ F ∈ T, r ≤ ((marks S K δ r x F).card:ℝ) * (K^5*δ) := by
  have kp : 0 < K := by linarith
  have hkr := mul_le_mul_of_nonneg_right hk hr.le
  have he := (small_scale hk hd hs).1
  obtain ⟨y0,hy0,hy0'⟩ := far
  obtain ⟨x',px,h1,h2⟩ := (sample _ hx _ hy0).exit (r:=r/100)
    (by positivity) he (by linarith)
  rw [dist_eq_norm'] at h1 h2
  let d := ‖x'-x‖
  have h2' : d ≤ r/50 := by dsimp [d]; linarith
  obtain ⟨u,hu,ht⟩ := unit_of_pos (x'-x) (by linarith)
  have hb : ¬∀ y ∈ P, dist y x ≤ 2*K*r → ‖perp u (y-x)‖ ≤ r/10 :=
    fun h => bad ⟨u,hu,h⟩
  push Not at hb
  obtain ⟨y,hy,hxy,hz⟩ := hb
  have hyx : r/10 < dist y x := by
    rw [dist_eq_norm]
    exact hz.trans_le (perp_facts hu _).2.2
  obtain ⟨y',py,h3,h4⟩ := (sample _ hy _ hx).exit (r:=r/100) (by positivity) he
    (by linarith)
  rw [dist_eq_norm'] at h3 h4
  have hz' : ‖y-x‖ ≤ 2*K*r := by rwa [← dist_eq_norm]
  obtain ⟨F,hF,hfn,ht',hz1,hz2,hy'⟩ := find_direction dir hk hr h1 h2' hu hz' hz h3
    (by linarith)
  rw [← ht, inner_sub_right] at ht'
  rw [inner_sub_right] at hz1 hz2 hy'
  have hw : r/K^3 ≤ r/1000 :=
    div_le_div_of_nonneg_left hr.le (by norm_num)
      ((show (1000:ℝ) ≤ K by linarith).trans (le_self_pow₀ (by linarith) (by decide)))
  obtain ⟨l,v,hlen,hx1,hx2,hy1,hy2⟩ := common_interval hw h1 ht' hz1 hz2 hy'
  let H := K^2*δ
  have hH : 0 < H := by dsimp [H]; positivity
  have hf : ∀ a b : Pt, dist a b ≤ δ → ⟪F,a⟫ - ⟪F,b⟫ ≤ H := by
    intro a b hab
    rw [← inner_sub_right]
    rw [dist_eq_norm] at hab
    exact (le_abs_self _).trans ((abs_real_inner_le_norm ..).trans
      (mul_le_mul hfn hab (norm_nonneg _) (sq_nonneg _)))
  have i1 := px.slice (f:=fun t => ⟪F,t⟫) hH hf l v hx1 hx2
  have i2 := py.slice (f:=fun t => ⟪F,t⟫) hH hf l v hy1 hy2
  have hi : Icc ⌊l/H⌋ ⌊v/H⌋ ⊆ marks S K δ r x F := by
    intro k hk'
    obtain ⟨a,ha,hka⟩ := mem_image.mp (i1 hk')
    obtain ⟨b,hb,hkb⟩ := mem_image.mp (i2 hk')
    obtain ⟨has,hax⟩ := mem_filter.mp ha
    obtain ⟨hbs,hby⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨mem_image.mpr ⟨a,has,hka⟩,a,mem_filter.mpr ⟨has,hka⟩,
      b,mem_filter.mpr ⟨hbs,hkb⟩,?_,?_,?_⟩
    · linarith
    · linarith [dist_triangle_left x b y]
    · linarith [dist_triangle y b x,dist_triangle_right b x a,dist_comm a b]
  have hc : ((Icc ⌊l/H⌋ ⌊v/H⌋).card:ℝ) ≤ (marks S K δ r x F).card :=
    by exact_mod_cast card_le_card hi
  have hL := (hlen.trans (bin_span hH)).trans (mul_le_mul_of_nonneg_right hc hH.le)
  refine ⟨F,hF,((div_le_iff₀ (by positivity : 0 < K^3)).mp hL).trans_eq ?_⟩
  dsimp only [H]
  ring
end

/-! ## Count the separated pairs by the increase in a packing number -/
section
variable {K r δ : ℝ} {A S B T P : Finset Pt}

lemma room {x : Pt} (hk : 10000 ≤ K) (hr : 0 < r) (ha : Spaced B (10*K*r))
    (h : PairAt S K r x) : ∃ y ∈ S, dist x y ≤ 3*K*r ∧ ∀ z ∈ B, r/100 ≤ dist y z := by
  obtain ⟨u,hu,v,hv,hxu,hxv,huv⟩ := h
  by_cases h0 : ∀ z ∈ B, r/100 ≤ dist u z
  · exact ⟨u,hu,hxu,h0⟩
  push Not at h0
  obtain ⟨z,hz,hu'⟩ := h0
  refine ⟨v,hv,hxv,?_⟩
  intro w hw
  by_contra! hv'
  have hkr := mul_le_mul_of_nonneg_right hk hr.le
  by_cases he : z = w
  · subst w
    linarith [dist_triangle_right u v z]
  have hxz : dist x z ≤ 3*K*r + r/100 := by linarith [dist_triangle x u z]
  have hxw : dist x w ≤ 3*K*r + r/100 := by linarith [dist_triangle x v w]
  linarith [ha z hz w hw he,dist_triangle_left z w x]

lemma grow (hk : 10000 ≤ K) (hr : 0 < r) (ha : Spaced A (20*K*r))
    (h : ∀ x ∈ A, PairAt S K r x) :
    (A.card:ℝ) ≤ pack S (10*K*(r/K^2)) - pack S (10*K*r) := by
  obtain ⟨B,hB,hb,hc⟩ := pack_max S (10*K*r)
  have hp (x : Pt) (hx : x ∈ A) := room hk hr hb (h x hx)
  choose! f hf hg hu using hp
  have kp : 0 < K := by linarith
  have hkr := mul_le_mul_of_nonneg_right hk hr.le
  have hsep (x : Pt) (hx : x ∈ A) (y : Pt) (hy : y ∈ A) (hne : x ≠ y) :
      r/100 ≤ dist (f x) (f y) := by
    linarith [dist_triangle x (f x) y,dist_triangle_right (f x) y (f y),ha x hx y hy hne,
      hg x hx,hg y hy]
  have hi : Set.InjOn f (A:Set Pt) := by
    intro x hx y hy he
    by_contra hn
    have hh := hsep x hx y hy hn
    rw [he,dist_self] at hh
    linarith
  have hd : Disjoint (A.image f) B := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have hh := hu x hx _ hy'
    rw [dist_self] at hh
    linarith
  have hscale : 10*K*(r/K^2) ≤ r/100 := by
    field_simp
    linarith
  have hfine : Spaced (A.image f ∪ B) (10*K*(r/K^2)) := by
    intro x hx y hy ne
    apply hscale.trans
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact hsep _ ha _ hb (fun he => ne (congrArg f he))
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact hu _ ha _ hy
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      rw [dist_comm]; exact hu _ hb _ hx
    · linarith [hb _ hx _ hy ne]
  have hl := le_pack (union_subset (image_subset_iff.mpr hf) hB) hfine
  rw [card_union_of_disjoint hd,card_image_of_injOn hi,Nat.cast_add,hc] at hl
  exact le_sub_iff_add_le.mpr hl

def capacity (S T : Finset Pt) (K δ r : ℝ) : ℝ :=
  ∑ F ∈ T, ∑ k ∈ S.image (label K δ F), pack (fiber S K δ F k) (10*K*r)

lemma capacity_bounds (S T : Finset Pt) (K δ r : ℝ) :
    0 ≤ capacity S T K δ r ∧ capacity S T K δ r ≤ (T.card:ℝ)*S.card := by
  constructor
  · exact sum_nonneg fun F _ => sum_nonneg fun k _ => (pack_bounds _ _).1
  · have h (F : Pt) :
        (∑ k ∈ S.image (label K δ F), pack (fiber S K δ F k) (10*K*r)) ≤ S.card := by
      have he : S.card = ∑ k ∈ S.image (label K δ F), (fiber S K δ F k).card :=
        card_eq_sum_card_fiberwise (f:=label K δ F) (fun x hx => mem_image_of_mem _ hx)
      refine (sum_le_sum (fun k _ => (pack_bounds (fiber S K δ F k) (10*K*r)).2)).trans_eq ?_
      exact_mod_cast he.symm
    unfold capacity
    exact (sum_le_card_nsmul T _ (S.card:ℝ) (fun F _ => h F)).trans_eq (by rw [nsmul_eq_mul])

lemma count_marks (hk : 10000 ≤ K) (hr : 0 < r) (ha : Spaced A (20*K*r)) (F : Pt) :
    (∑ x ∈ A, ((marks S K δ r x F).card:ℝ)) ≤
      (∑ k ∈ S.image (label K δ F), pack (fiber S K δ F k) (10*K*(r/K^2))) -
       ∑ k ∈ S.image (label K δ F), pack (fiber S K δ F k) (10*K*r) := by
  simp only [marks,← sum_boole (R:=ℝ)]
  rw [sum_comm,← sum_sub_distrib]
  apply sum_le_sum
  intro k _
  rw [sum_boole]
  exact grow hk hr (ha.subset (filter_subset _ _)) (fun x hx => (mem_filter.mp hx).2)

lemma charge (dir : Directions K T) (hk : 10000 ≤ K) (hr : 0 < r)
    (hd : 0 < δ) (hs : δ*K^10 ≤ r) (sample : Sample P S δ)
    (ha : Spaced A (20*K*r)) (hp : A ⊆ P)
    (far : ∀ x ∈ A, ∃ y ∈ P, r ≤ dist x y) (bad : ∀ x ∈ A, ¬Flat P K r x) :
    (A.card:ℝ)*r ≤ (capacity S T K δ (r/K^2) - capacity S T K δ r)*(K^5*δ) := by
  have kp : 0 < K := by linarith
  have aux (x : Pt) (hx : x ∈ A) :
      r ≤ (∑ F ∈ T, ((marks S K δ r x F).card:ℝ))*(K^5*δ) := by
    obtain ⟨F,hF,h⟩ := many_marks dir hk hr hd hs sample (hp hx) (far x hx) (bad x hx)
    exact h.trans (mul_le_mul_of_nonneg_right (single_le_sum
      (f:=fun F => ((marks S K δ r x F).card:ℝ)) (fun _ _ => by positivity) hF) (by positivity))
  have h := sum_le_sum aux
  rw [sum_const,nsmul_eq_mul,← sum_mul,sum_comm] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold capacity
  rw [← sum_sub_distrib]
  exact sum_le_sum fun F _ => count_marks hk hr ha F
end

/-! ## From local estimates to a whole band -/

lemma cover_cost {E : Finset ℕ} {a b : ℕ → Pt} {A : Finset Pt} {D M : ℝ}
    (hc : ∀ i ∈ E, ∃ x ∈ A, dist (a i) x < D)
    (h : ∀ x ∈ A, (∑ i ∈ E with dist (a i) x < D, cost a b i) ≤ M) :
    (∑ i ∈ E, cost a b i) ≤ A.card*M := by
  have h1 := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at h1
  apply le_trans _ h1
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  obtain ⟨x,hx,he⟩ := hc i hi
  have hp : ∀ y ∈ A, 0 ≤ if dist (a i) y < D then cost a b i else 0 := by
    intro y _
    split
    · exact dist_nonneg
    · exact le_rfl
  exact (if_pos he).symm.le.trans (single_le_sum hp hx)

section
variable {S T P : Finset Pt} {K r δ L : ℝ} {E : Finset ℕ} {a b : ℕ → Pt}

lemma good_total (hk : 10000 ≤ K) (hr : 0 < r) (hd : 0 < δ) (hs : δ*K^10 ≤ r)
    (sample : Sample P S δ) (hsize : (S.card:ℝ)*δ ≤ 4*L) (hR : K*r ≤ L)
    (h : Exchange E a b) (hp : ∀ i ∈ E, a i ∈ P ∧ b i ∈ P)
    (hl : ∀ i ∈ E, r ≤ cost a b i ∧ cost a b i ≤ K*r)
    (hg : ∀ i ∈ E, Flat P K r (a i)) : (∑ i ∈ E, cost a b i) ≤ 600*L := by
  have kp : 0 < K := by linarith
  obtain ⟨A,hA,ha,hc⟩ := cover (E.image a) (show 0 < K*r by positivity)
  have hP : A ⊆ P := hA.trans (image_subset_iff.mpr fun i hi => (hp i hi).1)
  have hcount := ha.count hP sample hd (small_scale hk hd hs).2
  have hloc (x : Pt) (hx : x ∈ A) :
      (∑ i ∈ E with dist (a i) x < K*r, cost a b i) ≤ 24*(K*r) := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (hA hx)
    exact flat_cost kp hr (hg _ hj) (h.subset (filter_subset _ _))
      (fun i hi => hp _ (mem_filter.mp hi).1) (fun i hi => (mem_filter.mp hi).2.le)
      (fun i hi => hl _ (mem_filter.mp hi).1)
  refine (cover_cost (fun i hi => hc _ (mem_image_of_mem _ hi)) hloc).trans ?_
  linarith only [hcount,hsize,hR]

lemma bad_total (dir : Directions K T) (hk : 10000 ≤ K) (hr : 0 < r)
    (hd : 0 < δ) (hs : δ*K^10 ≤ r) (sample : Sample P S δ)
    (h : Exchange E a b) (hp : ∀ i ∈ E, a i ∈ P ∧ b i ∈ P)
    (hl : ∀ i ∈ E, r ≤ cost a b i ∧ cost a b i ≤ K*r)
    (hg : ∀ i ∈ E, ¬Flat P K r (a i)) :
    (∑ i ∈ E, cost a b i) ≤
      (capacity S T K δ (r/K^2) - capacity S T K δ r)*(K^18*δ) := by
  have kp : 0 < K := by linarith
  obtain ⟨A,hA,ha,hc⟩ := cover (E.image a) (show 0 < 20*K*r by positivity)
  have hP : A ⊆ P := hA.trans (image_subset_iff.mpr fun i hi => (hp i hi).1)
  have far (x : Pt) (hx : x ∈ A) : ∃ y ∈ P, r ≤ dist x y := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hA hx)
    exact ⟨b i,(hp i hi).2,(hl i hi).1⟩
  have bad (x : Pt) (hx : x ∈ A) : ¬Flat P K r x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hA hx)
    exact hg i hi
  have hh := charge dir hk hr hd hs sample ha hP far bad
  have hloc (x : Pt) (_hx : x ∈ A) :
      (∑ i ∈ E with dist (a i) x < 20*K*r, cost a b i) ≤ r*K^13 := by
    let U := E.filter fun i => dist (a i) x < 20*K*r
    have hU : U ⊆ E := filter_subset _ _
    have h1 := local_count hk hr (x:=x) (h.subset hU)
      (fun i hi => (mem_filter.mp hi).2.le) (fun i hi => hl _ (hU hi))
    have h2 := sum_le_card_nsmul U (cost a b) (K*r) (fun i hi => (hl _ (hU hi)).2)
    rw [nsmul_eq_mul] at h2
    exact h2.trans ((mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ K*r)).trans_eq (by ring))
  refine (cover_cost (fun i hi => hc _ (mem_image_of_mem _ hi)) hloc).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ K^13)).trans_eq (by ring)

lemma band_cost (dir : Directions K T) (hk : 10000 ≤ K) (hr : 0 < r)
    (hd : 0 < δ) (hs : δ*K^10 ≤ r) (sample : Sample P S δ)
    (hsize : (S.card:ℝ)*δ ≤ 4*L) (hR : K*r ≤ L)
    (h : Exchange E a b) (hp : ∀ i ∈ E, a i ∈ P ∧ b i ∈ P)
    (hl : ∀ i ∈ E, r ≤ cost a b i ∧ cost a b i ≤ K*r) :
    (∑ i ∈ E, cost a b i) ≤ 600*L +
      (capacity S T K δ (r/K^2) - capacity S T K δ r)*(K^18*δ) := by
  rw [← sum_filter_add_sum_filter_not E (fun i => Flat P K r (a i))]
  exact add_le_add
    (good_total hk hr hd hs sample hsize hR (h.subset (filter_subset _ _))
      (fun _ hi => hp _ (mem_filter.mp hi).1) (fun _ hi => hl _ (mem_filter.mp hi).1)
      (fun _ hi => (mem_filter.mp hi).2))
    (bad_total dir hk hr hd hs sample (h.subset (filter_subset _ _))
      (fun _ hi => hp _ (mem_filter.mp hi).1) (fun _ hi => hl _ (mem_filter.mp hi).1)
      (fun _ hi => (mem_filter.mp hi).2))
end

/-! ## Sum the bands. The capacity differences telescope with a shift of two. -/

lemma telescope {f g : ℕ → ℝ} {c d M : ℝ} {J : ℕ} (hd : 0 ≤ d)
    (hg : ∀ j, 0 ≤ g j ∧ g j ≤ M)
    (hf : ∀ j < J, f j ≤ f (j+1) + c + (g (j+2) - g j)*d) :
    f 0 ≤ f J + J*c + 2*M*d := by
  let p := fun j => f j + (g j + g (j+1))*d
  have hs (j : ℕ) (hj : j ∈ range J) : p j - p (j+1) ≤ c := by
    dsimp only [p]
    linarith only [hf j (mem_range.mp hj)]
  have ht := sum_le_sum hs
  have hx : ∀ i, p i - p (i+1) = -(p (i+1) - p i) := by intro i; ring
  simp_rw [hx] at ht
  rw [sum_neg_distrib,sum_range_sub,sum_const,card_range,nsmul_eq_mul] at ht
  have h0 := mul_nonneg (add_nonneg (hg 0).1 (hg 1).1) hd
  have h1 := mul_le_mul_of_nonneg_right (add_le_add (hg J).2 (hg (J+1)).2) hd
  dsimp only [p] at ht
  linarith only [ht,h0,h1]

lemma multiscale {P S T : Finset Pt} {K δ L : ℝ} {J : ℕ}
    {E : Finset ℕ} {a b : ℕ → Pt}
    (dir : Directions K T) (hk : 10000 ≤ K) (hL : 0 < L) (hd : 0 < δ)
    (hs : δ*K^10 ≤ L/K^J) (sample : Sample P S δ) (hsize : (S.card:ℝ)*δ ≤ 4*L)
    (hn : (E.card:ℝ) ≤ K^J)
    (h : Exchange E a b) (hp : ∀ i ∈ E, a i ∈ P ∧ b i ∈ P)
    (hl : ∀ i ∈ E, cost a b i ≤ L) :
    (∑ i ∈ E, cost a b i) ≤ (1 + 600*(J:ℝ) + 8*K^42)*L := by
  have kp : 0 < K := by linarith
  have hk1 : 1 ≤ K := by linarith
  let R := fun j : ℕ => L/K^j
  let V := fun j : ℕ => E.filter fun i => cost a b i ≤ R j
  let f := fun j : ℕ => ∑ i ∈ V j, cost a b i
  let g := fun j : ℕ => capacity S T K δ (R (j+1))
  have hr (j : ℕ) : 0 < R j := by dsimp [R]; positivity
  have rstep (j : ℕ) : K * R (j+1) = R j := by
    dsimp [R]; rw [pow_succ]; field_simp
  have rmono {i j : ℕ} (hij : i ≤ j) : R j ≤ R i :=
    div_le_div_of_nonneg_left hL.le (by positivity) (pow_le_pow_right₀ hk1 hij)
  have r0 : R 0 = L := by simp [R]
  have h0 : f 0 = ∑ i ∈ E, cost a b i := by
    have hv : V 0 = E := filter_true_of_mem fun i hi => (hl i hi).trans_eq r0.symm
    rw [show f 0 = ∑ i ∈ V 0, cost a b i from rfl,hv]
  have hJ : f J ≤ L := by
    have hc : ((V J).card:ℝ) ≤ E.card := by exact_mod_cast card_filter_le E _
    have he := sum_le_card_nsmul (V J) (cost a b) (R J)
      (fun _ hi => (mem_filter.mp hi).2)
    rw [nsmul_eq_mul] at he
    exact he.trans ((mul_le_mul_of_nonneg_right (hc.trans hn) (hr J).le).trans_eq
      (mul_div_cancel₀ L (by positivity)))
  have step (j : ℕ) (hj : j < J) :
      f j ≤ f (j+1) + 600*L + (g (j+2)-g j)*(K^18*δ) := by
    let U := (V j).filter fun i => ¬cost a b i ≤ R (j+1)
    have hU : U ⊆ E := (filter_subset _ _).trans (filter_subset _ _)
    have hlen (i : ℕ) (hi : i ∈ U) :
        R (j+1) ≤ cost a b i ∧ cost a b i ≤ K * R (j+1) := by
      obtain ⟨hi,hc⟩ := mem_filter.mp hi
      rw [rstep]
      exact ⟨le_of_not_ge hc,(mem_filter.mp hi).2⟩
    have he := band_cost dir hk (hr (j+1)) hd (hs.trans (rmono hj)) sample hsize
      ((rstep j).le.trans ((rmono (Nat.zero_le j)).trans_eq r0))
      (h.subset hU) (fun i hi => hp i (hU hi)) hlen
    have heq : R (j+1)/K^2 = R (j+2+1) := by
      dsimp only [R]
      rw [div_div, ← pow_add]
    rw [heq] at he
    have hv : (V j).filter (fun i => cost a b i ≤ R (j+1)) = V (j+1) := by
      ext i
      simp only [V,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (rmono (by omega))⟩,h.2⟩⟩
    have ht := sum_filter_add_sum_filter_not (V j) (fun i => cost a b i ≤ R (j+1)) (cost a b)
    rw [hv] at ht
    change f (j+1) + (∑ i ∈ U, cost a b i) = f j at ht
    change (∑ i ∈ U, cost a b i) ≤ 600*L + (g (j+2)-g j)*(K^18*δ) at he
    linarith only [ht,he]
  have t := telescope (f:=f) (g:=g) (J:=J) (c:=600*L) (d:=K^18*δ)
    (M:=(T.card:ℝ)*S.card) (by positivity) (fun j => capacity_bounds S T K δ _) step
  rw [h0] at t
  have hm := mul_le_mul dir.1 hsize (by positivity) (by positivity)
  have hm' := mul_le_mul_of_nonneg_right hm (show 0 ≤ K^18 by positivity)
  linarith only [t,hJ,hm']

/-! ## Choice of the length ratio and proof for the stated tours -/

def constant : ℝ := 2*(1 + 600*85 + 8*(10000^42 + 2))

lemma parameters (n : ℝ) (hn : 4 ≤ n) :
    ∃ (K : ℝ) (J : ℕ), 10000 ≤ K ∧ n ≤ K^J ∧
      (1 + 600*(J:ℝ) + 8*K^42)*2 ≤ constant * (log n / log (log n)) := by
  have np : 0 < n := by linarith
  have hp : 1 < log n := by
    rw [Real.lt_log_iff_exp_lt np]
    linarith [Real.exp_one_lt_d9]
  have hp' : 0 < log n := by linarith
  let v := log (log n)
  have vp : 0 < v := Real.log_pos hp
  let p := log n / v
  have p1 : 1 ≤ p := (one_le_div vp).mpr (by
    dsimp only [v]; linarith [Real.log_le_sub_one_of_pos hp'])
  let K := max (10000:ℝ) (Real.exp (v/84))
  have hk : 10000 ≤ K := le_max_left _ _
  have kp : 0 < K := by linarith
  have hlog : v/84 ≤ log K := (Real.le_log_iff_exp_le kp).mpr (le_max_right _ _)
  have lp : 0 < log K := by linarith
  let J := ⌈log n / log K⌉₊
  have j1 : n ≤ K^J := by
    rw [← Real.log_le_log_iff np (by positivity : 0 < K^J),Real.log_pow]
    exact (div_le_iff₀ lp).mp (Nat.le_ceil _)
  have j2 : (J:ℝ) ≤ 85*p := by
    have hh : log n / log K ≤ 84*p := by
      have he : log n = p*v := (div_mul_cancel₀ _ vp.ne').symm
      apply (div_le_iff₀ lp).mpr
      linarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ p by linarith)]
    have hJ : (J:ℝ) < log n / log K + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have k1 : Real.exp (v/84)^42 ≤ 2*p := by
    rw [← Real.exp_nat_mul,show (↑(42:ℕ):ℝ)*(v/84) = v/2 by norm_num; ring]
    have hx : v/2 ≤ Real.exp (v/2) := by linarith [Real.add_one_le_exp (v/2)]
    have hy : Real.exp (v/2)*Real.exp (v/2) = log n := by
      rw [← Real.exp_add,add_halves,Real.exp_log hp']
    dsimp only [p]
    rw [← mul_div_assoc,le_div_iff₀ vp]
    linarith [mul_le_mul_of_nonneg_left hx (Real.exp_pos (v/2)).le]
  have k2 : K^42 ≤ (10000^42+2)*p := by
    have h1 := mul_le_mul_of_nonneg_left p1 (show (0:ℝ) ≤ 10000^42 by positivity)
    rcases max_choice (10000:ℝ) (Real.exp (v/84)) with h|h <;>
      rw [show K = _ from h] <;> linarith only [h1,p1,k1]
  refine ⟨K,J,hk,j1,?_⟩
  change _ ≤ constant * p
  unfold constant
  linarith only [p1,j2,k2]

lemma result {P : Finset Pt} {l l' : List Pt} (hn : 4 ≤ P.card) (h : IsTour P l)
    (opt : IsTwoOptimal l) (h' : IsTour P l') :
    tourLength l ≤ constant * (log P.card / log (log P.card)) * tourLength l' := by
  obtain ⟨K,J,hk,hN,hmain⟩ := parameters P.card (by exact_mod_cast hn)
  have kp : 0 < K := by linarith
  have hl := tour_pos h' hn
  let L := 2*tourLength l'
  have hL : 0 < L := by dsimp [L]; positivity
  let δ := (L/K^J)/K^10
  have hd : 0 < δ := by dsimp only [δ]; positivity
  have hs : δ*K^10 = L/K^J := div_mul_cancel₀ _ (by positivity)
  obtain ⟨S,sample,hsize⟩ := build_sample h' hd
  have hS : (S.card:ℝ)*δ ≤ 4*L := by
    have hc : (P.card:ℝ)*δ ≤ L := by
      have h1 : 1 ≤ K^10 := one_le_pow₀ (by linarith)
      have h2 : δ ≤ L/K^J := by linarith [mul_le_mul_of_nonneg_left h1 hd.le]
      exact (mul_le_mul hN h2 hd.le (by positivity)).trans_eq
        (mul_div_cancel₀ L (by positivity))
    dsimp only [L] at hc ⊢
    linarith
  obtain ⟨T,dir⟩ := directions hk
  have he (i : ℕ) (hi : i ∈ range l.length) : tailPt l i ∈ P ∧ headPt l i ∈ P :=
    ⟨tail_mem h (mem_range.mp hi),head_mem h (mem_range.mp hi)⟩
  have hc : ((range l.length).card:ℝ) ≤ K^J := by rw [card_range,← tour_card h]; exact hN
  have hu := multiscale dir hk hL hd hs.le sample hS hc (exchange_of_opt opt) he
    (fun i hi => diameter h' (he i hi).1 (he i hi).2)
  refine hu.trans ?_
  dsimp only [L]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hmain hl.le

end
end SliceTour

theorem OMA.solution : type_of% @OMA.S_three_dimensional_euclidean_tsp_two_opt_ratio.main := by
  exact ⟨SliceTour.constant,fun _ _ _ hn h opt h' => SliceTour.result hn h opt h'⟩
