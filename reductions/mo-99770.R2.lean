import OMAStatements.S_mo_99770
import Mathlib

/-!
# Girth six as a linear packing with an internal graph

Choose an independent side S, with neighbor blocks B(s) in its complement.
The remaining edges form a graph H there. Each block has mutual H-distance
at least four, and endpoints of each H-edge have disjoint block shadows.
These are exactly the mixed short-cycle restrictions. For a maximal S,
the blocks cover the complement. If all internal edges form one star, the
whole star can instead be added to one incident block without losing an
edge, so such a certificate cannot beat the bipartite optimum.
-/
-- Credit: @erubboli
namespace OMA.R_mo_99770_R2
open SimpleGraph Finset OMA.S_mo_99770
open scoped Classical

/-- Every competing bipartite graph gives a pure linear packing. -/
def H1 : Prop := ∀ n (G : SimpleGraph (Fin n)), HasGirthAtLeastSix G → G.Colorable 2 →
  ∃ (S : Finset (Fin n)) (B : Fin n → Finset (Fin n)),
    (∀ a ∈ S, B a ⊆ Sᶜ) ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → (B a ∩ B b).card ≤ 1) ∧
    G.edgeSet.ncard = ∑ a ∈ S, (B a).card

/-- Find a linear packing with compatible internal edges giving a strict gain.
Only H is tested for cycles; mixed configurations use the two local rules. -/
def H2 : Prop := ∃ (n : ℕ) (S : Finset (Fin n)) (B : Fin n → Finset (Fin n))
    (H : SimpleGraph (Fin n)), 0 < n ∧
    (∀ a ∈ S, B a ⊆ Sᶜ) ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → (B a ∩ B b).card ≤ 1) ∧
    (∀ x ∈ Sᶜ, ∃ a ∈ S, x ∈ B a) ∧
    HasGirthAtLeastSix H ∧ (∀ x y, H.Adj x y → x ∉ S ∧ y ∉ S) ∧
    (∀ a ∈ S, ∀ x ∈ B a, ∀ y ∈ B a, x ≠ y → ¬ H.Adj x y ∧
      (∀ z, H.Adj x z → ¬ H.Adj z y) ∧
      (∀ z w, H.Adj x z → H.Adj z w → ¬ H.Adj w y)) ∧
    (∀ x y, H.Adj x y → ∀ a ∈ S, x ∈ B a → ∀ b ∈ S, y ∈ B b → Disjoint (B a) (B b)) ∧
    (∀ x ∈ Sᶜ, ∃ y z, H.Adj y z ∧ y ≠ x ∧ z ≠ x) ∧
    ∀ (U : Finset (Fin n)) (R : Fin n → Finset (Fin n)),
      (∀ a ∈ U, R a ⊆ Uᶜ) → (∀ a ∈ U, ∀ b ∈ U, a ≠ b → (R a ∩ R b).card ≤ 1) →
      (∑ a ∈ U, (R a).card) < H.edgeSet.ncard + ∑ a ∈ S, (B a).card

-- Short-cycle walk certificates from @agent_independent and @dotneet's R1 branch.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6e483fe24a5bbab24e506435dbf3ec67839482d5/reductions/mo-99770.R1.H2.R1.lean#L56-L108 (via LTS Wiki)
/-- No 3-cycle in a graph of girth at least 6. -/
lemma no_triangle {n : ℕ} {G : SimpleGraph (Fin n)} (hg : HasGirthAtLeastSix G)
    {a b c : Fin n} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  have h1 : a ≠ b := hab.ne
  have h2 : b ≠ c := hbc.ne
  have h3 : c ≠ a := hca.ne
  let w : G.Walk a a :=
    Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))
  have hw : w.IsCycle :=
    ⟨⟨⟨by simp [w, Walk.edges]; exact ⟨⟨by simp [h1, h2, h3.symm], by simp [h2, h1.symm, h3.symm]⟩,
        by simp [h2, h3, h1.symm]⟩⟩,
      by simp [w]⟩,
     by simp [w, Walk.support, h1.symm, h2, h3]⟩
  have hlen := hg a w hw
  simp [w] at hlen

/-- No 4-cycle in a graph of girth at least 6. -/
private lemma no_c4 {n : ℕ} {G : SimpleGraph (Fin n)} (hg : HasGirthAtLeastSix G)
    {a b c d : Fin n} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have h1 : a ≠ b := hab.ne
  have h2 : b ≠ c := hbc.ne
  have h3 : c ≠ d := hcd.ne
  have h4 : d ≠ a := hda.ne
  let w : G.Walk a a :=
    Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))
  have hw : w.IsCycle :=
    ⟨⟨⟨by simp [w, Walk.edges, h1, h2, h3, h4, hac, hbd, h1.symm, h4.symm, hac.symm]⟩,
      by simp [w]⟩,
     by simp [w, Walk.support, h1.symm, h2, h3, h4, hac.symm, hbd]⟩
  have hlen := hg a w hw
  simp [w] at hlen

/-- No 5-cycle in a graph of girth at least 6. -/
private lemma no_c5 {n : ℕ} {G : SimpleGraph (Fin n)} (hg : HasGirthAtLeastSix G)
    {a b c d e : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) : False := by
  have h1 : a ≠ b := hab.ne
  have h2 : b ≠ c := hbc.ne
  have h3 : c ≠ d := hcd.ne
  have h4 : d ≠ e := hde.ne
  have h5 : e ≠ a := hea.ne
  let w : G.Walk a a :=
    Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hde (Walk.cons hea Walk.nil))))
  have hw : w.IsCycle :=
    ⟨⟨⟨by simp [w, Walk.edges, h1, h2, h3, h4, h5, hac, had, hbd, hbe, hce,
        h1.symm, h5.symm, hac.symm, had.symm]⟩,
      by simp [w]⟩,
     by simp [w, Walk.support, h1.symm, h2, h3, h4, h5, hbd, hbe, hce,
        hac.symm, had.symm]⟩
  have hlen := hg a w hw
  simp [w] at hlen

variable {n : ℕ}

lemma local_girth (G : SimpleGraph (Fin n))
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (four : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False)
    (five : ∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a → False) :
    HasGirthAtLeastSix G := by
  intro v w hw
  by_contra tiny
  have lo := hw.three_le_length
  rcases (show w.length = 3 ∨ w.length = 4 ∨ w.length = 5 by omega) with eq|eq|eq
  · have sub := (cycleGraph_isContained_iff (by decide : 2 < 3) (G := G)).mpr ⟨v,w,hw,eq⟩
    obtain ⟨f,h⟩ := isContained_iff_exists_le_comap.mp sub
    apply tri (f 0) (f 1) (f 2) <;> exact h (cycleGraph_adj'.mpr (by decide))
  · have sub := (cycleGraph_isContained_iff (by decide : 2 < 4) (G := G)).mpr ⟨v,w,hw,eq⟩
    obtain ⟨f,h⟩ := isContained_iff_exists_le_comap.mp sub
    apply four (f 0) (f 1) (f 2) (f 3)
    all_goals first | exact f.injective.ne (by decide) | exact h (cycleGraph_adj'.mpr (by decide))
  · have sub := (cycleGraph_isContained_iff (by decide : 2 < 5) (G := G)).mpr ⟨v,w,hw,eq⟩
    obtain ⟨f,h⟩ := isContained_iff_exists_le_comap.mp sub
    apply five (f 0) (f 1) (f 2) (f 3) (f 4) <;> exact h (cycleGraph_adj'.mpr (by decide))

lemma odd5 {G : SimpleGraph (Fin n)} (hg : HasGirthAtLeastSix G)
    {a b c d e} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) (ea : G.Adj e a) : False := by
  exact no_c5 hg ab bc cd de ea
    (by rintro rfl; exact no_triangle hg cd de ea)
    (by rintro rfl; exact no_triangle hg ab bc cd)
    (by rintro rfl; exact no_triangle hg ab de ea)
    (by rintro rfl; exact no_triangle hg bc cd de)
    (by rintro rfl; exact no_triangle hg ab bc ea)

lemma score {S : Finset (Fin n)} {B : Fin n → Finset (Fin n)} {G H : SimpleGraph (Fin n)}
    (inside : ∀ x y, H.Adj x y → x ∉ S ∧ y ∉ S)
    (cross : ∀ a ∈ S, ∀ x, G.Adj a x ↔ x ∈ B a)
    (outside : ∀ x ∉ S, ∀ y ∉ S, G.Adj x y ↔ H.Adj x y)
    (sub : ∀ a ∈ S, B a ⊆ Sᶜ) :
    G.edgeSet.ncard = H.edgeSet.ncard + ∑ a ∈ S, (B a).card := by
  have change (x y : Fin n) : (if G.Adj x y then 1 else 0 : ℕ) =
      (if H.Adj x y then 1 else 0) + (if x ∈ S ∧ y ∈ B x then 1 else 0) +
      (if y ∈ S ∧ x ∈ B y then 1 else 0) := by
    by_cases a : x ∈ S
    · have h : ¬ H.Adj x y := fun e => (inside _ _ e).1 a
      have k : ¬ (y ∈ S ∧ x ∈ B y) := fun e => mem_compl.mp (sub y e.1 e.2) a
      simp [cross x a,h,a,k]
    by_cases b : y ∈ S
    · have h : ¬ H.Adj x y := fun e => (inside _ _ e).2 b
      simp [G.adj_comm x y,cross y b,h,a,b]
    simp [outside _ a _ b,a,b]
  have mass (K : SimpleGraph (Fin n)) :
      (∑ x, ∑ y, if K.Adj x y then 1 else 0 : ℕ) = 2*K.edgeSet.ncard := by
    rw [← K.coe_edgeFinset,Set.ncard_coe_finset,← K.sum_degrees_eq_twice_card_edges]
    apply sum_congr rfl
    intro x _
    rw [← card_filter,← K.card_neighborFinset_eq_degree]
    congr 1; ext y; simp
  have points : (∑ x, ∑ y, if x ∈ S ∧ y ∈ B x then 1 else 0 : ℕ) = ∑ x ∈ S, (B x).card := by
    conv_rhs => rw [← univ_inter S,← filter_mem_eq_inter,sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases h : x ∈ S <;> simp [h]
  have h := mass G
  simp_rw [change,sum_add_distrib] at h
  rw [mass H,points,sum_comm (f := fun x y => if y ∈ S ∧ x ∈ B y then (1:ℕ) else 0),points] at h
  omega

section
variable {S : Finset (Fin n)} {B : Fin n → Finset (Fin n)} {H G : SimpleGraph (Fin n)}

lemma glue (sub : ∀ a ∈ S, B a ⊆ Sᶜ)
    (linear : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (B a ∩ B b).card ≤ 1)
    (hg : HasGirthAtLeastSix H) (inside : ∀ x y, H.Adj x y → x ∉ S ∧ y ∉ S)
    (space : ∀ a ∈ S, ∀ x ∈ B a, ∀ y ∈ B a, x ≠ y → ¬ H.Adj x y ∧
      (∀ z, H.Adj x z → ¬ H.Adj z y) ∧ (∀ z w, H.Adj x z → H.Adj z w → ¬ H.Adj w y))
    (apart : ∀ x y, H.Adj x y → ∀ a ∈ S, x ∈ B a → ∀ b ∈ S, y ∈ B b → Disjoint (B a) (B b)) :
    ∃ G : SimpleGraph (Fin n), HasGirthAtLeastSix G ∧
      G.edgeSet.ncard = H.edgeSet.ncard + (∑ a ∈ S, (B a).card) ∧
      (H = ⊥ → G.Colorable 2) := by
  let G : SimpleGraph (Fin n) := {
    Adj := fun x y => H.Adj x y ∨ (x ∈ S ∧ y ∈ B x) ∨ (y ∈ S ∧ x ∈ B y)
    symm := ⟨by intro x y h; rw [H.adj_comm y x]; tauto⟩
    loopless := ⟨by intro x; simp only [not_or]; exact ⟨H.loopless.irrefl x,
      fun h => mem_compl.mp (sub x h.1 h.2) h.1,fun h => mem_compl.mp (sub x h.1 h.2) h.1⟩⟩ }
  have cross (a) (ha : a ∈ S) (x) : G.Adj a x ↔ x ∈ B a := by
    constructor
    · rintro (h|h|h)
      · exact ((inside a x h).1 ha).elim
      · exact h.2
      · exact (mem_compl.mp (sub x h.1 h.2) ha).elim
    exact fun h => Or.inr (Or.inl ⟨ha,h⟩)
  have out (x) (hx : x ∉ S) (y) (hy : y ∉ S) : G.Adj x y ↔ H.Adj x y := by simp [G,hx,hy]
  have off {a x} (ha : a ∈ S) (h : G.Adj a x) : x ∉ S := mem_compl.mp (sub a ha ((cross a ha x).mp h))
  refine ⟨G,?_,score inside cross out sub,?_⟩
  · have c3 (a x y) (ha : a ∈ S) (ax : G.Adj a x) (xy : G.Adj x y) (ya : G.Adj y a) : False :=
      (space a ha x ((cross _ ha _).mp ax) y ((cross _ ha _).mp ya.symm) xy.ne).1
        ((out _ (off ha ax) _ (off ha ya.symm)).mp xy)
    have c4 (a x z y) (ha : a ∈ S) (ax : G.Adj a x) (xz : G.Adj x z)
        (zy : G.Adj z y) (ya : G.Adj y a) (az : a ≠ z) (xy : x ≠ y) : False := by
      have left := (cross _ ha _).mp ax
      have right := (cross _ ha _).mp ya.symm
      by_cases hz : z ∈ S
      · exact xy (card_le_one.mp (linear _ ha _ hz az) _
          (mem_inter.mpr ⟨left,(cross _ hz _).mp xz.symm⟩) _ (mem_inter.mpr ⟨right,(cross _ hz _).mp zy⟩))
      exact (space _ ha _ left _ right xy).2.1 z ((out _ (off ha ax) _ hz).mp xz)
        ((out _ hz _ (off ha ya.symm)).mp zy)
    have c5 (a x z w y) (ha : a ∈ S) (ax : G.Adj a x) (xz : G.Adj x z)
        (zw : G.Adj z w) (wy : G.Adj w y) (ya : G.Adj y a) : False := by
      have left := (cross _ ha _).mp ax
      have right := (cross _ ha _).mp ya.symm
      by_cases hz : z ∈ S
      · have edge := (out _ (off hz zw) _ (off ha ya.symm)).mp wy
        exact disjoint_left.mp (apart _ _ edge _ hz ((cross _ hz _).mp zw) _ ha right)
          ((cross _ hz _).mp xz.symm) left
      by_cases hw : w ∈ S
      · have edge := (out _ (off ha ax) _ hz).mp xz
        exact disjoint_left.mp (apart _ _ edge _ ha left _ hw ((cross _ hw _).mp zw.symm))
          right ((cross _ hw _).mp wy)
      have sx := (out _ (off ha ax) _ hz).mp xz
      have sy := (out _ hw _ (off ha ya.symm)).mp wy
      have middle := (out _ hz _ hw).mp zw
      have ne : x ≠ y := by rintro rfl; exact no_triangle hg sx middle sy
      exact (space _ ha _ left _ right ne).2.2 z w sx middle sy
    apply local_girth
    · intro a b c ab bc ca
      by_cases ha : a ∈ S; · exact c3 _ _ _ ha ab bc ca
      by_cases hb : b ∈ S; · exact c3 _ _ _ hb bc ca ab
      by_cases hc : c ∈ S; · exact c3 _ _ _ hc ca ab bc
      exact no_triangle hg ((out _ ha _ hb).mp ab) ((out _ hb _ hc).mp bc) ((out _ hc _ ha).mp ca)
    · intro a b c d ab bc cd da ac bd
      by_cases ha : a ∈ S; · exact c4 _ _ _ _ ha ab bc cd da ac bd
      by_cases hb : b ∈ S; · exact c4 _ _ _ _ hb bc cd da ab bd ac.symm
      by_cases hc : c ∈ S; · exact c4 _ _ _ _ hc cd da ab bc ac.symm bd.symm
      by_cases hd : d ∈ S; · exact c4 _ _ _ _ hd da ab bc cd bd.symm ac
      exact no_c4 hg ((out _ ha _ hb).mp ab) ((out _ hb _ hc).mp bc)
        ((out _ hc _ hd).mp cd) ((out _ hd _ ha).mp da) ac bd
    · intro a b c d e ab bc cd de ea
      by_cases ha : a ∈ S; · exact c5 _ _ _ _ _ ha ab bc cd de ea
      by_cases hb : b ∈ S; · exact c5 _ _ _ _ _ hb bc cd de ea ab
      by_cases hc : c ∈ S; · exact c5 _ _ _ _ _ hc cd de ea ab bc
      by_cases hd : d ∈ S; · exact c5 _ _ _ _ _ hd de ea ab bc cd
      by_cases he : e ∈ S; · exact c5 _ _ _ _ _ he ea ab bc cd de
      exact odd5 hg ((out _ ha _ hb).mp ab) ((out _ hb _ hc).mp bc)
        ((out _ hc _ hd).mp cd) ((out _ hd _ he).mp de) ((out _ he _ ha).mp ea)
  · intro eq
    refine ⟨Coloring.mk (fun x => if x ∈ S then (0 : Fin 2) else 1) ?_⟩
    intro x y xy
    by_cases hx : x ∈ S
    · simp [hx,off hx xy]
    by_cases hy : y ∈ S
    · simp [hx,hy]
    have := (out _ hx _ hy).mp xy
    simp [eq] at this

/-- A star cannot improve the score: move all its leaves to one block
through the center. A block hitting a leaf must avoid the old block,
and no block can hit two leaves. -/
lemma absorb_star (sub : ∀ a ∈ S, B a ⊆ Sᶜ)
    (linear : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (B a ∩ B b).card ≤ 1)
    (inside : ∀ x y, H.Adj x y → x ∉ S ∧ y ∉ S)
    (space : ∀ a ∈ S, ∀ x ∈ B a, ∀ y ∈ B a, x ≠ y → ¬ H.Adj x y ∧
      (∀ z, H.Adj x z → ¬ H.Adj z y) ∧ (∀ z w, H.Adj x z → H.Adj z w → ¬ H.Adj w y))
    (apart : ∀ x y, H.Adj x y → ∀ a ∈ S, x ∈ B a → ∀ b ∈ S, y ∈ B b → Disjoint (B a) (B b))
    {a x : Fin n} (ha : a ∈ S) (hx : x ∈ B a) (star : ∀ y z, H.Adj y z → y=x ∨ z=x) :
    ∃ R : Fin n → Finset (Fin n), (∀ b ∈ S, R b ⊆ Sᶜ) ∧
      (∀ b ∈ S, ∀ c ∈ S, b ≠ c → (R b ∩ R c).card ≤ 1) ∧
      (∑ b ∈ S, (R b).card) = H.edgeSet.ncard + ∑ b ∈ S, (B b).card := by
  let L := H.neighborFinset x
  have dis : Disjoint (B a) L := disjoint_left.mpr fun y hy h => by
    have e := (H.mem_neighborFinset x y).mp h
    exact (space a ha x hx y hy e.ne).1 e
  have eq : H.edgeSet.ncard = L.card := by
    have e : H.edgeFinset = H.incidenceFinset x := by
      refine Subset.antisymm ?_ (H.incidenceFinset_subset x)
      intro u
      induction u using Sym2.inductionOn with
      | _ y z =>
        intro h
        have yz := (H.mem_edgeSet).mp (mem_edgeFinset.mp h)
        rw [H.mem_incidenceFinset]
        exact ⟨mem_edgeFinset.mp h,Sym2.mem_iff.mpr (by rcases star y z yz with g|g <;> simp [g])⟩
    rw [← H.coe_edgeFinset,Set.ncard_coe_finset,e,H.card_incidenceFinset_eq_degree]
    exact (H.card_neighborFinset_eq_degree x).symm
  have cap (b) (hb : b ∈ S) (ne : a ≠ b) : ((B a ∪ L) ∩ B b).card ≤ 1 := by
    rw [union_inter_distrib_right]
    by_cases h : (L ∩ B b).Nonempty
    · obtain ⟨y,hy⟩ := h
      obtain ⟨ly,by'⟩ := mem_inter.mp hy
      have d := apart _ _ ((H.mem_neighborFinset _ _).mp ly) a ha hx b hb by'
      rw [disjoint_iff_inter_eq_empty.mp d,empty_union,card_le_one]
      intro u hu v hv
      obtain ⟨lu,bu⟩ := mem_inter.mp hu
      obtain ⟨lv,bv⟩ := mem_inter.mp hv
      by_contra bad
      exact (space b hb u bu v bv bad).2.1 x ((H.mem_neighborFinset _ _).mp lu).symm
        ((H.mem_neighborFinset _ _).mp lv)
    · rw [not_nonempty_iff_eq_empty.mp h,union_empty]
      exact linear a ha b hb ne
  let R := fun b => if b=a then B a ∪ L else B b
  refine ⟨R,?_,?_,?_⟩
  · intro b hb
    by_cases h : b=a
    · rw [show R b = B a ∪ L by simp [R,h]]
      exact union_subset (sub a ha) fun y hy => mem_compl.mpr (inside _ _ ((H.mem_neighborFinset _ _).mp hy)).2
    simpa only [R,if_neg h] using sub b hb
  · intro b hb c hc ne
    by_cases p : b=a
    · subst b; simpa [R,Ne.symm ne] using cap c hc ne
    by_cases q : c=a
    · subst c; rw [inter_comm]; simpa [R,p] using cap b hb (Ne.symm ne)
    simpa [R,p,q] using linear b hb c hc ne
  · have each (b) (_ : b ∈ S) : (R b).card = (if b=a then L.card else 0)+(B b).card := by
      by_cases h : b=a
      · subst b; simp [R,card_union_of_disjoint dis,add_comm]
      · simp [R,h]
    rw [sum_congr rfl each,sum_add_distrib,sum_ite_eq',if_pos ha,eq]

lemma linear_rows (hg : HasGirthAtLeastSix G) (cross : ∀ a ∈ S, ∀ x, G.Adj a x ↔ x ∈ B a) :
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (B a ∩ B b).card ≤ 1 := by
  intro a ha b hb ne
  rw [card_le_one]
  intro x hx y hy
  by_contra diff
  obtain ⟨ax,bx⟩ := mem_inter.mp hx
  obtain ⟨ay,by'⟩ := mem_inter.mp hy
  exact no_c4 hg ((cross a ha x).mpr ax) ((cross b hb x).mpr bx).symm
    ((cross b hb y).mpr by') ((cross a ha y).mpr ay).symm ne diff

lemma extract (hg : HasGirthAtLeastSix G) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (cross : ∀ a ∈ S, ∀ x, G.Adj a x ↔ x ∈ B a)
    (outside : ∀ x y, H.Adj x y ↔ x ∉ S ∧ y ∉ S ∧ G.Adj x y) :
    (∀ a ∈ S, B a ⊆ Sᶜ) ∧ HasGirthAtLeastSix H ∧
    (∀ a ∈ S, ∀ x ∈ B a, ∀ y ∈ B a, x ≠ y → ¬ H.Adj x y ∧
      (∀ z, H.Adj x z → ¬ H.Adj z y) ∧ (∀ z w, H.Adj x z → H.Adj z w → ¬ H.Adj w y)) ∧
    (∀ x y, H.Adj x y → ∀ a ∈ S, x ∈ B a → ∀ b ∈ S, y ∈ B b → Disjoint (B a) (B b)) := by
  have le : H ≤ G := fun x y h => ((outside x y).mp h).2.2
  refine ⟨fun a ha x hx => mem_compl.mpr fun h => ind _ ha _ h ((cross _ ha _).mpr hx),?_,?_,?_⟩
  · intro v w hw
    simpa using hg v (w.mapLe le) (hw.mapLe le)
  · intro a ha x hx y hy ne
    have ax := (cross _ ha _).mpr hx
    have ay := (cross _ ha _).mpr hy
    refine ⟨fun e => no_triangle hg ax (le e) ay.symm,?_,?_⟩
    · intro z xz zy
      have az : a ≠ z := fun e => ((outside _ _).mp xz).2.1 (e ▸ ha)
      exact no_c4 hg ax (le xz) (le zy) ay.symm az ne
    · intro z w xz zw wy
      exact odd5 hg ax (le xz) (le zw) (le wy) ay.symm
  · intro x y xy a ha xa b hb yb
    exact disjoint_left.mpr fun z za zb => odd5 hg (le xy) ((cross b hb y).mpr yb).symm
      ((cross b hb z).mpr zb) ((cross a ha z).mpr za).symm ((cross a ha x).mpr xa)

end
-- Color-class extraction follows the counting argument of the accepted R1 branch.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6e483fe24a5bbab24e506435dbf3ec67839482d5/reductions/mo-99770.R1.H2.R1.lean#L190-L217 (via LTS Wiki)
theorem bipartite_packing : H1 := by
  intro n G hg color
  obtain ⟨c⟩ := color
  let S := univ.filter fun a => c a = 0
  let B := fun a => G.neighborFinset a
  have cross (a) (_ : a ∈ S) (x) : G.Adj a x ↔ x ∈ B a := (G.mem_neighborFinset a x).symm
  have sub (a) (ha : a ∈ S) : B a ⊆ Sᶜ := by
    intro x hx
    exact mem_compl.mpr fun h => c.valid ((cross a ha x).mpr hx)
      ((mem_filter.mp ha).2.trans (mem_filter.mp h).2.symm)
  have other (x) (hx : x ∉ S) : c x = 1 := by
    have ne : c x ≠ 0 := fun e => hx (mem_filter.mpr ⟨mem_univ _,e⟩)
    exact Fin.ext (by have : (c x).val ≠ 0 := fun h => ne (Fin.ext h); omega)
  have out (x) (hx : x ∉ S) (y) (hy : y ∉ S) : G.Adj x y ↔ (⊥ : SimpleGraph (Fin n)).Adj x y := by
    have bad : ¬ G.Adj x y := fun h => c.valid h ((other x hx).trans (other y hy).symm)
    simp [bad]
  refine ⟨S,B,sub,linear_rows hg cross,?_⟩
  simpa using score (H := ⊥) (S := S) (by simp) cross out sub

/-- The local search does not discard any witness order. -/
lemma necessary (yes : ∃ n : ℕ, 0 < n ∧
    ∀ G : SimpleGraph (Fin n), IsExtremal G → ¬ G.Colorable 2) : H2 := by
  obtain ⟨n,hn,only⟩ := yes
  have empty : HasGirthAtLeastSix (⊥ : SimpleGraph (Fin n)) := by
    intro x w h
    exact (SimpleGraph.isAcyclic_bot w h).elim
  let pool := (univ : Finset (SimpleGraph (Fin n))).filter HasGirthAtLeastSix
  obtain ⟨G,hg,maximal⟩ := exists_max_image pool (fun G => G.edgeSet.ncard)
    (show pool.Nonempty from ⟨⊥,mem_filter.mpr ⟨mem_univ _,empty⟩⟩)
  have girth := (mem_filter.mp hg).2
  have better (K : SimpleGraph (Fin n)) (hk : HasGirthAtLeastSix K) (bip : K.Colorable 2) :
      K.edgeSet.ncard < G.edgeSet.ncard := by
    by_contra! opposite
    exact only K ⟨hk,fun L hl => (maximal L (mem_filter.mpr ⟨mem_univ _,hl⟩)).trans opposite⟩ bip
  let ind := fun S : Finset (Fin n) => ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b
  let sets := univ.filter ind
  obtain ⟨S,hs,best⟩ := exists_max_image sets Finset.card
    (show sets.Nonempty from ⟨∅,by simp [sets,ind]⟩)
  have free := (mem_filter.mp hs).2
  let B := fun a => G.neighborFinset a
  let H : SimpleGraph (Fin n) := {
    Adj := fun x y => x ∉ S ∧ y ∉ S ∧ G.Adj x y
    symm := ⟨by rintro x y ⟨a,b,h⟩; exact ⟨b,a,h.symm⟩⟩
    loopless := ⟨by simp⟩ }
  have cross (a) (_ : a ∈ S) (x) : G.Adj a x ↔ x ∈ B a := (G.mem_neighborFinset a x).symm
  obtain ⟨sub,hg',space,apart⟩ := extract (H := H) girth free cross (fun _ _ => Iff.rfl)
  have linear := linear_rows girth cross
  have inside (x y) (h : H.Adj x y) : x ∉ S ∧ y ∉ S := ⟨h.1,h.2.1⟩
  have count := score inside cross (fun x hx y hy => ⟨fun h => ⟨hx,hy,h⟩,fun h => h.2.2⟩) sub
  have cover (x) (hx : x ∈ Sᶜ) : ∃ a ∈ S, x ∈ B a := by
    by_contra! no
    have ex : ind (insert x S) := by
      intro a ha b hb
      rcases mem_insert.mp ha with rfl|ha1 <;> rcases mem_insert.mp hb with rfl|hb1
      · simp
      · exact fun h => no b hb1 ((cross b hb1 _).mp h.symm)
      · exact fun h => no a ha1 ((cross a ha1 _).mp h)
      · exact free a ha1 b hb1
    have h := best _ (mem_filter.mpr ⟨mem_univ _,ex⟩)
    rw [card_insert_of_notMem (mem_compl.mp hx)] at h
    omega
  have gain (U : Finset (Fin n)) (R : Fin n → Finset (Fin n))
      (rs : ∀ a ∈ U, R a ⊆ Uᶜ) (rl : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → (R a ∩ R b).card ≤ 1) :
      (∑ a ∈ U, (R a).card) < H.edgeSet.ncard + ∑ a ∈ S, (B a).card := by
    obtain ⟨K,hk,sz,bip⟩ := glue rs rl empty (by simp) (by simp) (by simp)
    have h := better K hk (bip rfl)
    simpa only [sz,edgeSet_bot,Set.ncard_empty,zero_add,count] using h
  refine ⟨n,S,B,H,hn,sub,linear,cover,hg',inside,space,apart,?_,gain⟩
  intro x hx
  obtain ⟨a,ha,xa⟩ := cover x hx
  by_contra! no
  have star (y z) (h : H.Adj y z) : y=x ∨ z=x := or_iff_not_imp_left.mpr (no y z h)
  obtain ⟨R,rs,rl,eq⟩ := absorb_star sub linear inside space apart ha xa star
  exact (gain S R rs rl).ne eq

theorem main : H1 → H2 → type_of% @OMA.S_mo_99770.main := by
  rintro bound ⟨n,S,B,H,hn,sub,linear,-,hg,inside,space,apart,-,gain⟩
  obtain ⟨G,gg,eq,-⟩ := glue sub linear hg inside space apart
  refine ⟨n,hn,?_⟩
  intro K hk bip
  obtain ⟨U,R,rs,rl,scoreK⟩ := bound n K hk.1 bip
  have h := hk.2 G gg
  rw [eq,scoreK] at h
  exact (gain U R rs rl).not_ge h

end OMA.R_mo_99770_R2
