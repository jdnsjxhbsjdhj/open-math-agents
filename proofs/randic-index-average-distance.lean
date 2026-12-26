import OMAStatements.S_randic_index_average_distance

/-!
# A sharp distributional inequality for the Randić index

Problem: Fajtlowicz's average distance conjecture, as in Li and Shi,
https://arxiv.org/abs/0906.5230. Statement by @vmancier.
Proof: @brownjasonlee with Codex.

Prior work: Lluis Eriksson posted a proof of the ordinary conjecture earlier on
2026-12-25 (05:13 UTC), https://airr.science/papers/ARR-2026-1WNJM25P068BQTW7/.
We found that work during review of this different argument. No priority claim
for the ordinary conjecture. See also Ilić, https://arxiv.org/abs/2612.21083,
for related vertex-deletion estimates in the radius problem.

We prove a stronger assertion in Rdx.weighted. Take two independent vertices
with any common distribution. The expected distance, plus √3 − 4/3, is at
most the Randić index. Equality is attained by the uniform measure on the
three leaves of a claw. Our induction allows arbitrary natural-valued
pseudometrics bounded by one on edges. In a smallest counterexample we
compare the cost of moving probability after a deletion with the loss of
index. We aggregate these comparisons over a terminal part of the nonleaf
graph, counting the effect of pendant vertices separately. Rdx.ordinary
then specializes the distribution and accounts for sampling distinct pairs.
-/

/-! ## Foundation -/

noncomputable section
open Finset
namespace Rdx
variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)

def nbr (v : V) := S.filter (G.Adj v)
def deg (v : V) : ℕ := (nbr G S v).card
def wt (d : ℕ) : ℝ := (Real.sqrt (d:ℝ))⁻¹
def index : ℝ :=
  (∑ u ∈ S, ∑ v ∈ nbr G S u, wt (deg G S u) * wt (deg G S v)) / 2

def meanDist (T : Finset V) (δ : V → V → ℕ) (p : V → ℝ) : ℝ :=
  ∑ u ∈ T, ∑ v ∈ T, p u * p v * (δ u v : ℝ)

def Prob (T : Finset V) (p : V → ℝ) : Prop :=
  (∀ x ∈ T, 0 ≤ p x) ∧ (∑ x ∈ T, p x) = 1

def sharp : ℝ := Real.sqrt 3 - 4 / 3

end Rdx
end

/-! ## StructureBase -/

noncomputable section
open Finset
namespace Rdx
variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)

def core := S.filter fun v => 2 ≤ deg G S v
def tips (v : V) := (nbr G S v).filter fun x => deg G S x = 1
def bundle (v : V) := insert v (tips G S v)
def mass (p : V → ℝ) (A : Finset V) : ℝ := ∑ x ∈ A, p x

def Cnx : Prop :=
  ∀ A : Finset V, A ⊆ S → A.Nonempty → A ≠ S → ∃ x ∈ A, ∃ y ∈ S, y ∉ A ∧ G.Adj x y

def metricOn (δ : V → V → ℕ) : Prop :=
  (∀ x ∈ S, δ x x = 0) ∧
  (∀ x ∈ S, ∀ y ∈ S, δ x y = δ y x) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, δ x z ≤ δ x y + δ y z) ∧
  (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → δ x y ≤ 1)

end Rdx
end

/-! ## Basic -/

noncomputable section
open Finset
namespace Rdx
variable {V : Type} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {x y z : V}

@[simp] lemma nbr_spec : y ∈ nbr G S x ↔ y ∈ S ∧ G.Adj x y := by simp [nbr]

lemma nbr_sub (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    nbr G S x ⊆ S := filter_subset _ _

lemma nbr_bound (xS : x ∈ S) : deg G S x < S.card := by
  apply card_lt_card
  refine ⟨nbr_sub .., fun h => ?_⟩
  exact (nbr_spec.mp (h xS)).2.ne rfl

lemma nbr_mono {T : Finset V} (h : T ⊆ S) : deg G T x ≤ deg G S x := by
  apply card_le_card
  intro u hu
  exact nbr_spec.mpr ⟨h (nbr_spec.mp hu).1,(nbr_spec.mp hu).2⟩

lemma Cnx.pos (h : Cnx G S) (hS : 2 ≤ S.card) (xS : x ∈ S) : 0 < deg G S x := by
  obtain ⟨u,hu,v,hv,_,e⟩ := h {x} (singleton_subset_iff.mpr xS) (singleton_nonempty x)
    (fun e => by rw [← e,card_singleton] at hS; omega)
  rw [mem_singleton] at hu
  subst u
  exact card_pos.mpr ⟨v,nbr_spec.mpr ⟨hv,e⟩⟩

lemma Cnx.closure (h : Cnx G S) {A : Finset V} (sub : A ⊆ S) (ne : A.Nonempty)
    (closed : ∀ x ∈ A, ∀ y ∈ S, G.Adj x y → y ∈ A) : A = S := by
  by_contra n
  obtain ⟨a,ha,b,hb,hb',e⟩ := h A sub ne n
  exact hb' (closed a ha b hb e)

lemma unique_of_deg1 (h : deg G S x = 1) (hy : y ∈ S) (ey : G.Adj x y)
    (hz : z ∈ S) (ez : G.Adj x z) : y = z := by
  obtain ⟨w, hw⟩ := card_eq_one.mp (show (nbr G S x).card = 1 from h)
  have a := (nbr_spec (G:=G)).mpr ⟨hy,ey⟩
  have b := (nbr_spec (G:=G)).mpr ⟨hz,ez⟩
  rw [hw, mem_singleton] at a b
  exact a.trans b.symm

@[simp] lemma core_spec : x ∈ core G S ↔ x ∈ S ∧ 2 ≤ deg G S x := by simp [core]
@[simp] lemma tips_spec : y ∈ tips G S x ↔ y ∈ S ∧ G.Adj x y ∧ deg G S y = 1 := by
  simp [tips,and_assoc]
@[simp] lemma bundle_spec : y ∈ bundle G S x ↔ y = x ∨ y ∈ tips G S x := by
  exact mem_insert
lemma Cnx.leaf_center (h : Cnx G S) (s3 : 3 ≤ S.card) (hx : x ∈ S) (dx : deg G S x = 1)
    (hy : y ∈ S) (e : G.Adj x y) : y ∈ core G S := by
  have py := h.pos (by omega) hy
  apply core_spec.mpr
  refine ⟨hy,?_⟩
  by_contra hn
  have dy : deg G S y = 1 := by omega
  have sub : ({x,y} : Finset V) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
  have eq := h.closure sub (by simp) (by
    intro a ha b hb ab
    simp only [mem_insert,mem_singleton] at ha ⊢
    rcases ha with rfl|rfl
    · exact Or.inr (unique_of_deg1 dx hb ab hy e)
    · exact Or.inl (unique_of_deg1 dy hb ab hx e.symm))
  rw [← eq, card_insert_of_notMem (by simp [e.ne]), card_singleton] at s3
  omega

lemma Cnx.decomp (h : Cnx G S) (s3 : 3 ≤ S.card) (hx : x ∈ S) :
    ∃ u ∈ core G S, x ∈ bundle G S u := by
  by_cases b : 2 ≤ deg G S x
  · exact ⟨x,core_spec.mpr ⟨hx,b⟩,mem_insert_self ..⟩
  have p := h.pos (by omega) hx
  have d : deg G S x = 1 := by omega
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (nbr G S x).card from p)
  obtain ⟨hy,e⟩ := nbr_spec.mp hy
  exact ⟨y,h.leaf_center s3 hx d hy e, bundle_spec.mpr (.inr (tips_spec.mpr ⟨hx,e.symm,d⟩))⟩

lemma bundle_inj (a : x ∈ core G S) (b : y ∈ core G S)
    (xz : z ∈ bundle G S x) (yz : z ∈ bundle G S y) : x = y := by
  obtain ⟨xs,xd⟩ := core_spec.mp a
  obtain ⟨ys,yd⟩ := core_spec.mp b
  rcases bundle_spec.mp xz with rfl|xz <;> rcases bundle_spec.mp yz with rfl|yz
  · rfl
  · have := (tips_spec.mp yz).2.2; omega
  · have := (tips_spec.mp xz).2.2; omega
  · exact unique_of_deg1 (tips_spec.mp xz).2.2 xs (tips_spec.mp xz).2.1.symm ys
      (tips_spec.mp yz).2.1.symm

end Rdx
end

/-! ## Cluster -/

noncomputable section
open Finset
namespace Rdx
variable {V : Type} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {x y z : V}

variable {A T : Finset V}

def expand (G : SimpleGraph V) [DecidableRel G.Adj] (S A : Finset V) :=
  A.biUnion (bundle G S)

lemma expand_iff : x ∈ expand G S A ↔ ∃ u ∈ A, x ∈ bundle G S u := by
  exact mem_biUnion

lemma in_expand (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : A ⊆ expand G S A :=
  fun u hu => expand_iff.mpr ⟨u,hu,mem_insert_self ..⟩

lemma expand_sub (a : A ⊆ core G S) : expand G S A ⊆ S := by
  intro u hu
  obtain ⟨x,hx,h⟩ := expand_iff.mp hu
  rcases bundle_spec.mp h with rfl|t
  · exact (core_spec.mp (a hx)).1
  · exact (tips_spec.mp t).1

lemma Cnx.expand_core (h : Cnx G S) (s3 : 3 ≤ S.card) :
    expand G S (core G S) = S :=
  Subset.antisymm (expand_sub (Subset.refl _)) fun _ hx => expand_iff.mpr (h.decomp s3 hx)

lemma core_in_expand (a : A ⊆ core G S) (hs : x ∈ core G S) (hx : x ∈ expand G S A) : x ∈ A := by
  obtain ⟨u,hu,h⟩ := expand_iff.mp hx
  rw [bundle_inj hs (a hu) (mem_insert_self ..) h]
  exact hu

lemma erase_expand (a : A ⊆ core G S) (xA : x ∈ A) :
    expand G S (A.erase x) = expand G S A \ bundle G S x := by
  ext y
  simp only [expand_iff, mem_erase, mem_sdiff]
  constructor
  · rintro ⟨v,⟨n,hv⟩,vy⟩
    exact ⟨⟨v,hv,vy⟩,fun xy => n (bundle_inj (a hv) (a xA) vy xy)⟩
  · rintro ⟨⟨v,hv,h⟩,hn⟩
    exact ⟨v,⟨by rintro rfl; exact hn h,hv⟩,h⟩

lemma Cnx.expand_conn (h : Cnx G A) (S : Finset V) : Cnx G (expand G S A) := by
  intro B bsub bn hd
  by_contra hc
  push Not at hc
  have cl : ∀ x ∈ B, ∀ y ∈ expand G S A, G.Adj x y → y ∈ B :=
    fun x hx y hy e => by by_contra hn; exact hc x hx y hy hn e
  obtain ⟨z,hz⟩ := bn
  obtain ⟨w,hw,hzw⟩ := expand_iff.mp (bsub hz)
  have bw : w ∈ B := by
    rcases bundle_spec.mp hzw with rfl|t
    · exact hz
    · exact cl z hz w (in_expand G S hw) (tips_spec.mp t).2.1.symm
  have eq := h.closure (show B ∩ A ⊆ A from inter_subset_right)
    ⟨w,mem_inter.mpr ⟨bw,hw⟩⟩ (by
      intro x hx y hy e
      exact mem_inter.mpr ⟨cl x (mem_inter.mp hx).1 y (in_expand G S hy) e,hy⟩)
  apply hd
  apply Subset.antisymm bsub
  intro u hu
  obtain ⟨v,hv,hvu⟩ := expand_iff.mp hu
  have bv : v ∈ B := (mem_inter.mp (show v ∈ B ∩ A by rw [eq]; exact hv)).1
  rcases bundle_spec.mp hvu with rfl|t
  · exact bv
  · exact cl v bv u hu (tips_spec.mp t).2.1

lemma Cnx.core_conn (h : Cnx G S) (s3 : 3 ≤ S.card) : Cnx G (core G S) := by
  intro A a na n
  by_contra hc
  push Not at hc
  have eq : expand G S A = S := by
    apply h.closure (expand_sub a) (na.mono (in_expand ..))
    intro u hu v hv e
    obtain ⟨x,hx,hxu⟩ := expand_iff.mp hu
    have hxs := (core_spec.mp (a hx)).1
    rcases bundle_spec.mp hxu with rfl|t
    · by_cases kv : v ∈ core G S
      · apply in_expand G S
        by_contra nv
        exact hc _ hx _ kv nv e
      have pos := h.pos (by omega) hv
      simp [hv] at kv
      exact expand_iff.mpr ⟨_,hx,bundle_spec.mpr (.inr (tips_spec.mpr ⟨hv,e,by omega⟩))⟩
    · have vd := unique_of_deg1 (tips_spec.mp t).2.2 hv e hxs (tips_spec.mp t).2.1.symm
      rw [vd]
      exact in_expand G S hx
  apply n
  apply Subset.antisymm a
  intro u hu
  exact core_in_expand a hu (by rw [eq]; exact (core_spec.mp hu).1)

lemma sum_bundles (a : A ⊆ core G S) (f : V → ℝ) :
    ∑ x ∈ expand G S A, f x = ∑ x ∈ A, ∑ y ∈ bundle G S x, f y := by
  apply sum_biUnion
  intro u hu v hv hn
  exact disjoint_left.mpr fun _ hx hy => hn (bundle_inj (a hu) (a hv) hx hy)

end Rdx
end

/-! ## Partition -/

noncomputable section
open Finset
namespace Rdx
variable {V : Type} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {x y z : V}

variable {H A B : Finset V} {r : V} {q : V → ℝ}

structure Part (G : SimpleGraph V) (H A : Finset V) : Prop where
  sub : A ⊆ H
  ne : A.Nonempty
  diff : A ≠ H
  closed : ∀ x ∈ A, ∀ y ∈ H, G.Adj x y → y ∈ A

lemma Part.flip (h : Part G H A) : Part G H (H \ A) := by
  refine ⟨sdiff_subset,?_,?_,?_⟩
  · exact sdiff_nonempty.mpr fun t => h.diff (Subset.antisymm h.sub t)
  · obtain ⟨x,hx⟩ := h.ne
    intro eq
    exact (mem_sdiff.mp (show x ∈ H \ A by rw [eq]; exact h.sub hx)).2 hx
  · intro x hx y hy e
    exact mem_sdiff.mpr ⟨hy, fun a => (mem_sdiff.mp hx).2
      (h.closed _ a _ (mem_sdiff.mp hx).1 e.symm)⟩

lemma disconnected (h : ¬ Cnx G H) : ∃ A, Part G H A := by
  unfold Cnx at h
  push Not at h
  obtain ⟨A,s,n,d,c⟩ := h
  exact ⟨A,s,n,d,fun x hx y hy e => by by_contra z; exact c x hx y hy z e⟩

lemma away_part (h : ¬ Cnx G H) (r : V) : ∃ A, Part G H A ∧ r ∉ A := by
  obtain ⟨A,a⟩ := disconnected h
  by_cases k : r ∈ A
  · exact ⟨_,a.flip,fun z => (mem_sdiff.mp z).2 k⟩
  · exact ⟨A,a,k⟩

def sealedAt (G : SimpleGraph V) (H A : Finset V) (r : V) :=
  ∀ u ∈ A, ∀ v ∈ H, G.Adj u v → v ∈ A ∨ v = r

lemma Part.seal (p : Part G (H.erase r) A) : sealedAt G H A r := by
  intro u hu v hv e
  by_cases z : v = r
  · exact .inr z
  · exact .inl (p.closed _ hu _ (mem_erase.mpr ⟨z,hv⟩) e)

lemma Part.avoid_outside (h : Cnx G H) (a : Part G (H.erase r) A)
    (b : Part G (H.erase x) B) (xA : x ∈ A) (br : r ∉ B) : B ⊆ A := by
  intro u hu
  by_contra n
  have sub : B \ A ⊆ H := fun _ hb => (mem_erase.mp (b.sub (mem_sdiff.mp hb).1)).2
  have eq := h.closure sub ⟨u,mem_sdiff.mpr ⟨hu,n⟩⟩ (by
    intro v hv w hw e
    obtain ⟨vB,va⟩ := mem_sdiff.mp hv
    have wa : w ∉ A := by
      intro wA
      rcases a.seal _ wA _ (sub hv) e.symm with va'|vr
      · exact va va'
      · exact br (vr ▸ vB)
    exact mem_sdiff.mpr ⟨b.closed _ vB _ (mem_erase.mpr ⟨by rintro rfl; contradiction,hw⟩) e,wa⟩)
  exact (mem_sdiff.mp (show x ∈ B \ A by rw [eq]; exact (mem_erase.mp (a.sub xA)).2)).2 xA

lemma Cnx.restrict (h : Cnx G H) (a : A ⊆ H) (ra : r ∈ A)
    (sl : ∀ u ∈ A, u ≠ r → ∀ v ∈ H, G.Adj u v → v ∈ A) : Cnx G A := by
  by_contra n
  obtain ⟨B,b,br⟩ := away_part n r
  have eq := h.closure (b.sub.trans a) b.ne (by
    intro u hu v hv e
    exact b.closed u hu v (sl u (b.sub hu) (by rintro rfl; contradiction) v hv e) e)
  exact br (by rw [eq]; exact a ra)

structure TerminalSide (G : SimpleGraph V) (H A : Finset V) (q : V → ℝ) (r : V) extends
    Part G (H.erase r) A : Prop where
  root : r ∈ H
  light : mass q A ≤ 1/2
  whole : Cnx G (insert r A)
  inside : Cnx G A
  survive : ∀ x ∈ A, Cnx G (H.erase x)
  after : ∀ x ∈ A, Cnx G ((insert r A).erase x)

lemma terminal_exists (h : Cnx G H) (p : Prob H q)
    (cut : ∃ r ∈ H, ¬ Cnx G (H.erase r)) : ∃ r A, TerminalSide G H A q r := by
  classical
  let P := fun T : Finset V => ∃ z ∈ H, Part G (H.erase z) T ∧ mass q T ≤ 1/2
  have ex : ∃ T, P T := by
    obtain ⟨r,rH,nr⟩ := cut
    obtain ⟨A,a⟩ := disconnected nr
    by_cases l : mass q A ≤ 1/2
    · exact ⟨A,r,rH,a,l⟩
    have e := sum_sdiff (f:=q) a.sub
    have t : ∑ v ∈ H.erase r, q v ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (erase_subset r H) (f:=q) (fun x hx _ => p.1 x hx)).trans_eq p.2
    exact ⟨_,r,rH,a.flip,by unfold mass at *; linarith⟩
  have exn : ∃ n, ∃ A, P A ∧ A.card = n := by obtain ⟨A,pa⟩ := ex; exact ⟨_,A,pa,rfl⟩
  obtain ⟨A,pa,ca⟩ := Nat.find_spec exn
  have minimal : ∀ T, P T → A.card ≤ T.card := fun T t => ca.trans_le (Nat.find_min' exn ⟨T,t,rfl⟩)
  obtain ⟨r,rH,a,l⟩ := pa
  have sub : A ⊆ H := a.sub.trans (erase_subset ..)
  have ra : r ∉ A := fun z => (mem_erase.mp (a.sub z)).1 rfl
  have sm : ∀ T : Finset V, T ⊂ A → ∀ z ∈ H, Part G (H.erase z) T → False := by
    intro T st z hz b
    have w : mass q T ≤ mass q A := sum_le_sum_of_subset_of_nonneg st.1 (fun i hi _ => p.1 _ (sub hi))
    exact (not_lt_of_ge (minimal T ⟨z,hz,b,w.trans l⟩)) (card_lt_card st)
  have surv : ∀ x ∈ A, Cnx G (H.erase x) := by
    intro x hx
    by_contra n
    obtain ⟨B,b,rb⟩ := away_part n r
    exact sm B ⟨a.avoid_outside h b hx rb, fun w => (mem_erase.mp (b.sub (w hx))).1 rfl⟩ x (sub hx) b
  have sub' : insert r A ⊆ H := insert_subset rH sub
  have cn : Cnx G A := by
    by_contra n
    obtain ⟨B,b⟩ := disconnected n
    have st : B ⊂ A := ⟨b.sub,fun z => b.diff (Subset.antisymm b.sub z)⟩
    apply sm B st r rH
    refine ⟨b.sub.trans a.sub,b.ne,?_,?_⟩
    · intro eq
      exact a.diff (Subset.antisymm a.sub (by rw [←eq]; exact b.sub))
    · intro u hu v hv e
      exact b.closed _ hu _ (a.closed _ (b.sub hu) _ hv e) e
  refine ⟨r,A,a,rH,l,h.restrict sub' (mem_insert_self ..) ?_,cn,surv,?_⟩
  · intro u hu nu v hv e
    exact mem_insert.mpr (a.seal _ ((mem_insert.mp hu).resolve_left nu) _ hv e).symm
  · intro x hx
    apply (surv x hx).restrict (erase_subset_erase _ sub')
      (mem_erase.mpr ⟨by rintro rfl; contradiction,mem_insert_self r A⟩)
    intro u hu nu v hv e
    obtain ⟨nv,vH⟩ := mem_erase.mp hv
    exact mem_erase.mpr ⟨nv, mem_insert.mpr (a.seal _
      ((mem_insert.mp (mem_erase.mp hu).2).resolve_left nu) _ vH e).symm⟩
end Rdx
end

/-! ## Connectivity -/

noncomputable section
open Finset
namespace Rdx
variable {V : Type} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {x y z : V}

variable {H A : Finset V} {r : V} {q : V → ℝ}

lemma Cnx.erase_leaf (h : Cnx G S) (d : deg G S x = 1) : Cnx G (S.erase x) := by
  by_contra n
  obtain ⟨A,a⟩ := disconnected n
  obtain ⟨y,b⟩ := card_eq_one.mp (show (nbr G S x).card = 1 from d)
  obtain ⟨B,t,ny⟩ : ∃ B, Part G (S.erase x) B ∧ y ∉ B := by
    by_cases c : y ∈ A
    · exact ⟨_,a.flip,fun z => (mem_sdiff.mp z).2 c⟩
    · exact ⟨A,a,c⟩
  have eq := h.closure (t.sub.trans (erase_subset ..)) t.ne (by
    intro u hu v hv e
    by_cases p : v = x
    · subst v
      have z : u ∈ nbr G S x := nbr_spec.mpr ⟨(mem_erase.mp (t.sub hu)).2,e.symm⟩
      rw [b,mem_singleton] at z
      exact False.elim (ny (z ▸ hu))
    exact t.closed _ hu _ (mem_erase.mpr ⟨p,hv⟩) e)
  exact ny (by rw [eq]; exact (nbr_spec.mp (by rw [b]; simp : y ∈ nbr G S x)).1)

lemma Cnx.deg_two (h : Cnx G S) (c : ∀ y ∈ S, Cnx G (S.erase y)) (s3 : 3 ≤ S.card)
    (hx : x ∈ S) : 2 ≤ deg G S x := by
  have d := h.pos (by omega) hx
  by_contra n
  have one : deg G S x = 1 := by omega
  obtain ⟨y,b⟩ := card_eq_one.mp (show (nbr G S x).card = 1 from one)
  have u : y ∈ nbr G S x := by rw [b]; simp
  obtain ⟨hy,e⟩ := nbr_spec.mp u
  have p := (c y hy).pos (by rw [card_erase_of_mem hy];omega)
    (mem_erase.mpr ⟨e.ne,hx⟩)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (nbr G (S.erase y) x).card from p)
  obtain ⟨hz,ez⟩ := nbr_spec.mp hz
  exact (mem_erase.mp hz).1 (unique_of_deg1 one (mem_erase.mp hz).2 ez hy e)

lemma TerminalSide.strong (t : TerminalSide G H A q r) :
    ∀ x ∈ insert r A, Cnx G ((insert r A).erase x) := by
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · have z : x ∉ A := fun y => (mem_erase.mp (t.sub y)).1 rfl
    rw [erase_insert z]
    exact t.inside
  · exact t.after _ hx

lemma TerminalSide.root_out (t : TerminalSide G H A q r) (c : Cnx G H) :
    ∃ y ∈ H, y ∉ insert r A ∧ G.Adj r y := by
  have sub : insert r A ⊆ H := insert_subset t.root (t.sub.trans (erase_subset ..))
  have n : insert r A ≠ H := by
    have z : r ∉ A := fun y => (mem_erase.mp (t.sub y)).1 rfl
    intro e
    exact t.diff (by rw [←e,erase_insert z])
  obtain ⟨x,hx,y,hy,ny,xy⟩ := c _ sub (by simp) n
  rcases mem_insert.mp hx with xp|xa
  · exact ⟨y,hy,ny,xp ▸ xy⟩
  · exact False.elim (ny (mem_insert.mpr (t.seal x xa y hy xy).symm))

lemma tips_off (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    x ∉ tips G S x := by simp

lemma Cnx.bundle_conn (c : Cnx G S) (s3 : 3 ≤ S.card)
    (hx : x ∈ core G S) (h : Cnx G ((core G S).erase x)) :
    Cnx G (S \ bundle G S x) := by
  have n := h.expand_conn S
  rw [erase_expand (Subset.refl _) hx,c.expand_core s3] at n
  exact n

lemma Cnx.layer (c : Cnx G S) (hc : ∀ x ∈ S, Cnx G (S.erase x))
    {δ : V → V → ℕ} (met : metricOn G S δ)
    (xS : x ∈ S) (yS : y ∈ S) {k : ℕ} (kp : 0<k) (kd : k<δ x y) :
    2 ≤ (S.filter (fun z => δ x z = k)).card := by
  let A := S.filter fun z => δ x z < k
  have xa : x ∈ A := mem_filter.mpr ⟨xS,by rw [met.1 _ xS]; exact kp⟩
  have ya : y ∉ A := fun hy => (Nat.not_lt.mpr kd.le) (mem_filter.mp hy).2
  have bd : ∀ u ∈ A, ∀ w ∈ S, w ∉ A → G.Adj u w → δ x w = k := by
    intro u hu w hw wn e
    obtain ⟨us,ud⟩ := mem_filter.mp hu
    have k1 := met.2.2.1 _ xS _ us _ hw
    have k2 := met.2.2.2 _ us _ hw e
    have k3 : ¬ δ x w < k := fun z => wn (mem_filter.mpr ⟨hw,z⟩)
    omega
  by_contra n
  obtain ⟨u,hu,w,hw,wn,e⟩ := c A (filter_subset _ _) ⟨x,xa⟩ (fun z => ya (z.symm ▸ yS))
  have wk := bd u hu w hw wn e
  have wm : w ∈ S.filter (fun z => δ x z = k) := mem_filter.mpr ⟨hw,wk⟩
  have a' : A ⊆ S.erase w := fun z hz => mem_erase.mpr
    ⟨by rintro rfl; contradiction,(mem_filter.mp hz).1⟩
  obtain ⟨a,ha,b,hb,bn,ab⟩ := hc w hw A a' ⟨x,xa⟩ (by
    intro eq
    exact ya (by rw [eq]; exact mem_erase.mpr ⟨by rintro rfl; omega,yS⟩))
  obtain ⟨bw,bs⟩ := mem_erase.mp hb
  have bm : b ∈ S.filter (fun z => δ x z = k) := mem_filter.mpr ⟨bs,bd a ha b bs bn ab⟩
  exact bw (card_le_one.mp (Nat.le_of_lt_succ (lt_of_not_ge n)) _ bm _ wm)
end Rdx
end

/-! ## Metric -/

noncomputable section
open Finset
namespace Rdx
variable {V : Type} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {x y z : V}

variable {A T : Finset V} {r : V} {δ ε : V → V → ℕ} {p : V → ℝ}

lemma metricOn.mono (m : metricOn G S δ) (a : A ⊆ S) : metricOn G A δ := by
  exact ⟨fun x hx => m.1 x (a hx),fun x hx z hz => m.2.1 x (a hx) z (a hz),
    fun x hx y hy z hz => m.2.2.1 x (a hx) y (a hy) z (a hz),
    fun x hx y hy e => m.2.2.2 x (a hx) y (a hy) e⟩

lemma metricOn.augment (m : metricOn G S δ) (f : V → ℕ)
    (fe : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≤ f y + 1) :
    ∃ ε : V → V → ℕ, metricOn G S ε ∧ (∀ x y, δ x y ≤ ε x y) ∧
      (∀ x y, f x ≤ ε x y + f y) := by
  let ε := fun x y => max (δ x y) (max (f x - f y) (f y - f x))
  refine ⟨ε, ⟨?_,?_,?_,?_⟩, fun x y => le_max_left .., ?_⟩
  · intro x hx
    simp [ε,m.1 x hx]
  · intro x hx y hy
    unfold ε
    rw [m.2.1 x hx y hy, max_comm (f x - f y)]
  · intro x hx y hy z hz
    have := m.2.2.1 x hx y hy z hz
    unfold ε
    omega
  · intro x hx y hy e
    have := m.2.2.2 x hx y hy e
    have f1 := fe x hx y hy e
    have f2 := fe y hy x hx e.symm
    unfold ε
    omega
  · intro x y
    unfold ε
    omega

-- A one- or two-level gain on pairs crossing the root.
lemma metricOn.liftSide (m : metricOn G S δ) (aS : A ⊆ S) (ar : sealedAt G S A r)
    (rs : r ∈ S) (rn : r ∉ A) :
    ∃ ε : V → V → ℕ, metricOn G S ε ∧ (∀ u v, δ u v ≤ ε u v) ∧
      ∀ u ∈ A, ∀ v ∈ S, v ∉ A → δ r v + (if G.Adj r u then 1 else 2) ≤ ε u v := by
  let f : V → ℕ := fun u => if u ∈ A then (if G.Adj r u then 1 else 0) else δ r u + 2
  have fe : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≤ f v + 1 := by
    intro u hu v hv e
    have a := m.2.2.1 r rs v hv u hu
    have b := m.2.2.2 v hv u hu e.symm
    unfold f
    by_cases h : u ∈ A
    · split_ifs <;> omega
    by_cases g : v ∈ A
    · have eq := (ar v g u hu e.symm).resolve_left h
      subst u
      simp [rn,g,m.1 _ rs,e]
    simp only [if_neg h,if_neg g]; omega
  obtain ⟨ε,em,ed,ef⟩ := m.augment f fe
  refine ⟨ε,em,ed,?_⟩
  intro u hu v hv nv
  have k := ef v u
  rw [em.2.1 v hv u (aS hu)] at k
  simp only [f,if_neg nv, if_pos hu] at k
  split_ifs at k ⊢ <;> omega

lemma dist_twice (m : metricOn G S δ) (xs : x ∈ S) (ys : y ∈ S) (zs : z ∈ S)
    (exy : G.Adj x y) (eyz : G.Adj y z) : δ x z ≤ 2 := by
  have a := m.2.2.1 _ xs _ ys _ zs
  have b := m.2.2.2 _ xs _ ys exy
  have c := m.2.2.2 _ ys _ zs eyz
  omega
end Rdx
end

/-! ## Energy -/

noncomputable section
open Finset
namespace Rdx
variable {V : Type} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {x y z : V}

variable {A T : Finset V} {δ ε : V → V → ℕ} {p : V → ℝ}

def crossSum (A B : Finset V) (δ : V → V → ℕ) (p : V → ℝ) : ℝ :=
  ∑ u ∈ A, ∑ w ∈ B, p u * p w * (δ u w : ℝ)

lemma metricOn.cross_add (m : metricOn G S δ) (sub : A ⊆ S) :
    meanDist S δ p = meanDist (S \ A) δ p + meanDist A δ p + 2 * crossSum A (S \ A) δ p := by
  let T := S \ A
  let k := fun u w => p u * p w * (δ u w : ℝ)
  have e : ∑ u ∈ T, ∑ v ∈ A, k u v = ∑ u ∈ A, ∑ v ∈ T, k u v := by
    rw [sum_comm]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    unfold k
    rw [m.2.1 v (mem_sdiff.mp hv).1 u (sub hu), mul_comm (p v)]
  change (∑ u ∈ S, ∑ v ∈ S, k u v) =
    (∑ u ∈ T, ∑ v ∈ T, k u v) + (∑ u ∈ A, ∑ v ∈ A, k u v) + 2*(∑ u ∈ A, ∑ v ∈ T, k u v)
  conv_lhs =>
    arg 2; ext u
    rw [← sum_sdiff sub]
  rw [sum_add_distrib, ←sum_sdiff sub (f:=fun u => ∑ v ∈ T, k u v),
      ←sum_sdiff sub (f:=fun u => ∑ v ∈ A, k u v)]
  change (∑ u ∈ T, ∑ v ∈ T, k u v) + _ + ((∑ u ∈ T, ∑ v ∈ A, k u v) + _) = _
  rw [e]
  ring

lemma meanDist_mono (a : ∀ u ∈ A, 0 ≤ p u) (b : ∀ u v, δ u v ≤ ε u v) :
    meanDist A δ p ≤ meanDist A ε p := by
  exact sum_le_sum fun u hu => sum_le_sum fun v hv =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (b u v)) (mul_nonneg (a u hu) (a v hv))

lemma Prob.mass_nonneg (pS : Prob S p) (sub : A ⊆ S) : 0 ≤ mass p A :=
  sum_nonneg fun u hu => pS.1 _ (sub hu)

lemma Prob.mass_sd (pS : Prob S p) (sub : A ⊆ S) : mass p (S \ A) = 1 - mass p A := by
  unfold mass
  exact eq_sub_of_add_eq ((sum_sdiff sub).trans pS.2)

lemma Prob.mass_le (pS : Prob S p) (sub : A ⊆ S) : mass p A ≤ 1 := by
  exact (sum_le_sum_of_subset_of_nonneg sub (fun u hu _ => pS.1 u hu)).trans_eq pS.2

def pile (p : V → ℝ) (q : ℝ) (y u : V) : ℝ := p u + if u = y then q else 0
lemma piled (pS : Prob S p) (sub : A ⊆ S) (hy : y ∈ S \ A) :
    Prob (S \ A) (pile p (mass p A) y) := by
  constructor
  · intro x hx
    exact add_nonneg (pS.1 _ (mem_sdiff.mp hx).1) (by split; exact pS.mass_nonneg sub; exact le_rfl)
  · simp only [pile, sum_add_distrib, sum_ite_eq', hy, if_true]
    exact (sum_sdiff sub).trans pS.2

lemma pile_eq (p : V → ℝ) (q : ℝ) (m : metricOn G T δ) (hy : y ∈ T) :
    meanDist T δ (pile p q y) = meanDist T δ p + 2 * q * (∑ u ∈ T, p u * (δ y u : ℝ)) := by
  have per : ∀ u ∈ T, (∑ v ∈ T, pile p q y u * pile p q y v * (δ u v : ℝ)) =
      (∑ v ∈ T, p u * p v * (δ u v : ℝ)) + q * (p u * δ y u) +
      (if u = y then q * (∑ v ∈ T, p v * (δ y v : ℝ)) else 0) := by
    intro u hu
    have aux : (∑ v ∈ T, pile p q y u * pile p q y v * (δ u v : ℝ)) =
        (∑ v ∈ T, pile p q y u * p v * (δ u v : ℝ)) + pile p q y u * q * δ u y := by
      simp only [pile, mul_add, add_mul, sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul,
        sum_ite_eq', hy, if_true]
    rw [aux]
    by_cases e : u = y
    · subst u
      simp only [pile, if_true, add_mul, sum_add_distrib, m.1 _ hy, Nat.cast_zero,
        mul_zero, add_zero,mul_sum]
      simp_rw [mul_assoc]
    · simp only [pile,if_neg e,add_zero,m.2.1 _ hu _ hy]; ring
  unfold meanDist
  rw [sum_congr rfl per, sum_add_distrib,sum_add_distrib]
  simp only [←mul_sum, sum_ite_eq', hy, if_true]
  ring

end Rdx
end

/-! ## Move -/

noncomputable section
open Finset
namespace Rdx
variable {V : Type} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {x y z : V}

variable {A T : Finset V} {δ ε : V → V → ℕ} {p : V → ℝ}

lemma loss_in (pA : ∀ u ∈ A, 0 ≤ p u) (f : V → ℝ)
    (h : ∀ u ∈ A, ∀ v ∈ A, (δ u v : ℝ) ≤ f u + f v - (if v = u then 2 * f u else 0)) :
    meanDist A δ p ≤ 2 * mass p A * (∑ u ∈ A, p u * f u) -
    2 * (∑ u ∈ A, (p u)^2 * f u) := by
  calc
    _ ≤ ∑ u ∈ A, ∑ v ∈ A, (p u * f u * p v + p u * (p v * f v) -
      if v = u then 2 * ((p u)^2 * f u) else 0) := by
        refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
        apply (mul_le_mul_of_nonneg_left (h u hu v hv) (mul_nonneg (pA u hu) (pA v hv))).trans_eq
        by_cases e : v = u <;> simp [e] <;> ring
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq', ←mul_sum, ←sum_mul]
      unfold mass
      have eq : (∑ u ∈ A, if u ∈ A then 2 * (p u ^ 2 * f u) else 0) =
          2 * ∑ u ∈ A, p u ^ 2 * f u := by
        rw [mul_sum]
        exact sum_congr rfl fun u hu => if_pos hu
      rw [eq]; ring

lemma loss_cross (pS : Prob S p) (sub : A ⊆ S) (f g : V → ℝ)
    (h : ∀ u ∈ A, ∀ v ∈ S \ A, (δ u v : ℝ) ≤ ε y v + f u + g v) :
    crossSum A (S \ A) δ p ≤ mass p A * (∑ v ∈ S \ A, p v * (ε y v : ℝ)) +
      (∑ u ∈ A, p u * f u) * (1 - mass p A) + mass p A * ∑ v ∈ S \ A, p v * g v := by
  calc
    _ ≤ ∑ u ∈ A, ∑ v ∈ S \ A, (p u * (p v * (ε y v : ℝ)) + p u * f u * p v +
      p u * (p v * g v)) := by
      refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
      apply (mul_le_mul_of_nonneg_left (h u hu v hv)
        (mul_nonneg (pS.1 _ (sub hu)) (pS.1 _ (mem_sdiff.mp hv).1))).trans_eq
      ring
    _ = _ := by
      simp only [sum_add_distrib, ←mul_sum, ←sum_mul]
      rw [←pS.mass_sd sub]; rfl

lemma move_loss (pS : Prob S p) (sub : A ⊆ S) (m : metricOn G S δ)
    (m' : metricOn G S ε) (em : ∀ u v, δ u v ≤ ε u v)
    (hy : y ∈ S \ A) (f g : V → ℝ)
    (h₁ : ∀ u ∈ A, ∀ v ∈ A, (δ u v : ℝ) ≤ f u + f v - (if v=u then 2*f u else 0))
    (h₂ : ∀ u ∈ A, ∀ v ∈ S \ A, (δ u v : ℝ) ≤ ε y v + f u + g v) :
    meanDist S δ p ≤ meanDist (S \ A) ε (pile p (mass p A) y) +
      2*(∑ u ∈ A, p u * f u) - 2*(∑ u ∈ A, p u ^ 2 * f u) +
      2*mass p A * (∑ v ∈ S \ A, p v * g v) := by
  have h := loss_in (fun u hu => pS.1 u (sub hu)) f h₁
  have k := loss_cross pS sub f g h₂
  have j := meanDist_mono (A:=S \ A) (fun u hu => pS.1 u (mem_sdiff.mp hu).1) em
  rw [m.cross_add sub, pile_eq _ _ (m'.mono sdiff_subset) hy]
  linarith only [h,k,j]

-- A graph-minimal counterexample carries its own restrictions on every legal deletion.
structure Minimal (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (δ : V → V → ℕ) (p : V → ℝ) : Prop where
  large : 3 ≤ S.card
  connected : Cnx G S
  met : metricOn G S δ
  prob : Prob S p
  bad : index G S < meanDist S δ p + sharp
  smaller : ∀ T ⊂ S, 2 ≤ T.card → Cnx G T → ∀ ε : V → V → ℕ, metricOn G T ε →
    ∀ p' : V → ℝ, Prob T p' → meanDist T ε p' + sharp ≤ index G T

lemma Minimal.move (w : Minimal G S δ p) (a : A ⊆ S) (ne : A.Nonempty)
    (size : 2 ≤ (S \ A).card) (hc : Cnx G (S \ A))
    (m' : metricOn G S ε) (em : ∀ u v, δ u v ≤ ε u v)
    (hy : y ∈ S \ A) (f g : V → ℝ)
    (h₁ : ∀ u ∈ A, ∀ v ∈ A, (δ u v : ℝ) ≤ f u + f v - (if v=u then 2*f u else 0))
    (h₂ : ∀ u ∈ A, ∀ v ∈ S \ A, (δ u v : ℝ) ≤ ε y v + f u + g v) :
    index G S - index G (S \ A) <
      2*(∑ u ∈ A, p u * f u) - 2*(∑ u ∈ A, p u ^ 2 * f u) +
      2*mass p A * (∑ v ∈ S \ A, p v * g v) := by
  obtain ⟨z,hz⟩ := ne
  have st : S \ A ⊂ S := ⟨sdiff_subset, fun sub => (mem_sdiff.mp (sub (a hz))).2 hz⟩
  have h := w.smaller _ st size hc ε (m'.mono sdiff_subset) _ (piled w.prob a hy)
  have l := move_loss w.prob a w.met m' em hy f g h₁ h₂
  linarith only [w.bad,h,l]
end Rdx
end

/-! ## Price -/

noncomputable section
open Finset
namespace Rdx
variable {V : Type} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {x y z : V}

variable {A T : Finset V} {δ ε : V → V → ℕ} {p : V → ℝ}

lemma bsub (xs : x ∈ S) : bundle G S x ⊆ S := by
  intro u hu
  rcases bundle_spec.mp hu with h|h
  · exact h.symm ▸ xs
  · exact (tips_spec.mp h).1

lemma bdist (m : metricOn G S δ) (xs : x ∈ S) (a : y ∈ bundle G S x) :
    (δ x y : ℝ) ≤ if y=x then (0:ℝ) else 1 := by
  by_cases b : y = x
  · simp [b,m.1 _ xs]
  obtain ⟨ys,e,_⟩ := tips_spec.mp ((bundle_spec.mp a).resolve_left b)
  rw [if_neg b]
  exact_mod_cast m.2.2.2 _ xs _ ys e

lemma Minimal.single_price (w : Minimal G S δ p) (xs : x ∈ S)
    (hc : Cnx G (S.erase x)) : index G S - index G (S.erase x) < 2*p x*(1-p x) := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (nbr G S x).card from
    w.connected.pos (by have := w.large;omega) xs)
  obtain ⟨ys,e⟩ := nbr_spec.mp hy
  have a : ({x} : Finset V) ⊆ S := singleton_subset_iff.mpr xs
  have h := w.move a (singleton_nonempty x)
    (by rw [sdiff_singleton_eq_erase, card_erase_of_mem xs];have := w.large;omega)
    (by rwa [sdiff_singleton_eq_erase]) w.met (fun _ _ => le_rfl)
    (show y ∈ S \ {x} from mem_sdiff.mpr ⟨ys,by simp [e.ne']⟩)
    (fun _ => 0) (fun _ => 1)
    (by simp [w.met.1 _ xs])
    (by
      intro u hu v hv
      obtain rfl := mem_singleton.mp hu
      have t := w.met.2.2.1 _ xs _ ys _ (mem_sdiff.mp hv).1
      have k := w.met.2.2.2 _ xs _ ys e
      exact_mod_cast (by omega : δ u v ≤ δ y v + 0 + 1))
  simp only [mul_zero, sum_const_zero, add_zero, sub_zero, mul_one, zero_add] at h
  have ms := w.prob.mass_sd a
  unfold mass at *
  rw [ms,sdiff_singleton_eq_erase,sum_singleton] at h
  exact h

lemma Minimal.bundle_price (w : Minimal G S δ p) (xc : x ∈ core G S)
    (hc : Cnx G ((core G S).erase x)) (size : 3 ≤ (core G S).card)
    (yc : y ∈ core G S) (xy : G.Adj x y) (m' : metricOn G S ε) (em : ∀ u v, δ u v ≤ ε u v)
    (g : V → ℝ) (gh : ∀ v ∈ S \ bundle G S x, (δ x v:ℝ) ≤ ε y v + g v) :
    index G S - index G (S \ bundle G S x) <
      2*mass p (tips G S x) - 2*(∑ u ∈ tips G S x, p u ^ 2) +
      2*mass p (bundle G S x) * (∑ v ∈ S \ bundle G S x, p v * g v) := by
  have xs := (core_spec.mp xc).1
  have b : bundle G S x ⊆ S := bsub xs
  have ss : (core G S).erase x ⊆ S \ bundle G S x := by
    intro v hv
    obtain ⟨nx,vc⟩ := mem_erase.mp hv
    exact mem_sdiff.mpr ⟨(core_spec.mp vc).1,fun z => nx
      (bundle_inj vc xc (mem_insert_self ..) z)⟩
  have sz : 2 ≤ (S \ bundle G S x).card := le_trans
    (by rw [card_erase_of_mem xc];omega) (card_le_card ss)
  let f := fun u => if u=x then (0:ℝ) else 1
  have h := w.move b (by simp [bundle]) sz (w.connected.bundle_conn w.large xc hc)
    m' em (ss (mem_erase.mpr ⟨xy.ne',yc⟩)) f g (by
      intro u hu v hv
      by_cases e : v = u
      · subst v; rw [if_pos rfl,w.met.1 _ (b hu)];push_cast;linarith
      rw [if_neg e]
      have t := w.met.2.2.1 _ (b hu) _ xs _ (b hv)
      rw [w.met.2.1 u (b hu) _ xs] at t
      have k₁ : (δ x u:ℝ) ≤ f u := bdist w.met xs hu
      have k₂ : (δ x v:ℝ) ≤ f v := bdist w.met xs hv
      have tt : (δ u v:ℝ) ≤ δ x u + (δ x v:ℝ) := by exact_mod_cast t
      linarith)
    (by
      intro u hu v hv
      have t := w.met.2.2.1 _ (b hu) _ xs _ (mem_sdiff.mp hv).1
      rw [w.met.2.1 u (b hu) _ xs] at t
      have k₁ : (δ x u:ℝ) ≤ f u := bdist w.met xs hu
      have tt : (δ u v:ℝ) ≤ δ x u + (δ x v:ℝ) := by exact_mod_cast t
      linarith [gh v hv])
  have z : ∀ k : V → ℝ, ∑ u ∈ bundle G S x, k u * f u = ∑ u ∈ tips G S x, k u := by
    intro k
    rw [bundle,sum_insert (tips_off G S x)]
    simp only [f,if_true,mul_zero,zero_add]
    refine sum_congr rfl fun u hu => ?_
    rw [if_neg (tips_spec.mp hu).2.1.ne',mul_one]
  rw [z p, z (fun u => p u ^ 2)] at h
  exact h
end Rdx
end

/-! ## Near -/

noncomputable section
open Finset
namespace Rdx
variable {V : Type} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {x y z : V}

variable {A T : Finset V} {δ ε : V → V → ℕ} {p : V → ℝ} {r : V}

def loadAt (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (p : V → ℝ) :=
  fun v => mass p (bundle G S v)

lemma Cnx.bprob (h : Cnx G S) (s3 : 3 ≤ S.card) (pS : Prob S p) :
    Prob (core G S) (loadAt G S p) := by
  refine ⟨fun u hu => pS.mass_nonneg (bsub (core_spec.mp hu).1),?_⟩
  unfold loadAt mass
  rw [←sum_bundles (Subset.refl _),h.expand_core s3]
  exact pS.2

lemma TerminalSide.cover (t : TerminalSide G (core G S) A (loadAt G S p) r) :
    mass p (expand G S A) ≤ 1/2 := by
  unfold mass
  rw [sum_bundles (t.sub.trans (erase_subset ..))]
  exact t.light

lemma TerminalSide.expseal (t : TerminalSide G (core G S) A (loadAt G S p) r)
    (c : Cnx G S) (s3 : 3 ≤ S.card) :
    sealedAt G S (expand G S A) r := by
  intro u hu v hv e
  have a := t.sub.trans (erase_subset ..)
  obtain ⟨x,hx,hxu⟩ := expand_iff.mp hu
  rcases bundle_spec.mp hxu with rfl|ux
  · by_cases vc : v ∈ core G S
    · exact (t.seal _ hx v vc e).imp_left (fun h => in_expand G S h)
    have d : deg G S v = 1 := by
      have n := c.pos (by omega) hv
      simp [hv] at vc
      omega
    exact .inl (expand_iff.mpr ⟨_,hx,bundle_spec.mpr (.inr (tips_spec.mpr ⟨hv,e,d⟩))⟩)
  · obtain ⟨_,xu,du⟩ := tips_spec.mp ux
    rw [unique_of_deg1 du hv e (core_spec.mp (a hx)).1 xu.symm]
    exact .inl (in_expand G S hx)

lemma TerminalSide.rs (t : TerminalSide G (core G S) A (loadAt G S p) r) :
    r ∉ expand G S A := by
  intro h
  exact (mem_erase.mp (t.sub (core_in_expand (t.sub.trans (erase_subset ..)) t.root h))).1 rfl

lemma TerminalSide.three (t : TerminalSide G (core G S) A (loadAt G S p) r)
    (hs : 2 ≤ A.card) : 3 ≤ (core G S).card := by
  have a := card_le_card t.sub
  rw [card_erase_of_mem t.root] at a
  omega

lemma Minimal.near_price (w : Minimal G S δ p)
    (t : TerminalSide G (core G S) A (loadAt G S p) r)
    (xs : x ∈ A) (e : G.Adj r x) (bare : tips G S x = ∅) (hs : 2≤A.card) :
    index G S - index G (S.erase x) < p x - 2 * p x ^ 2 := by
  have a := t.sub.trans (erase_subset ..)
  have xc := a xs
  have xS := (core_spec.mp xc).1
  have rS := (core_spec.mp t.root).1
  let E := expand G S A
  have ES : E ⊆ S := expand_sub a
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (nbr G A x).card from t.inside.pos hs xs)
  obtain ⟨ya,xy⟩ := nbr_spec.mp hy
  have yS := (core_spec.mp (a ya)).1
  obtain ⟨ε,m',em,gain⟩ := w.met.liftSide ES (t.expseal w.connected w.large) rS t.rs
  let g := fun v => if v ∈ E then (1:ℝ) else 0
  have gcond : ∀ v ∈ S \ bundle G S x, (δ x v:ℝ) ≤ ε y v + g v := by
    intro v hv
    have vS := (mem_sdiff.mp hv).1
    by_cases ve : v ∈ E
    · have k := w.met.2.2.1 x xS y yS v vS
      have u := w.met.2.2.2 x xS y yS xy
      have l := em y v
      simp only [g,if_pos ve]
      exact_mod_cast (by omega : δ x v ≤ ε y v + 1)
    · have k := w.met.2.2.1 x xS r rS v vS
      have u := w.met.2.2.2 x xS r rS e.symm
      have l := gain y (in_expand G S ya) v vS ve
      simp only [g,if_neg ve,add_zero]
      exact_mod_cast (by split_ifs at l <;> omega : δ x v ≤ ε y v)
  have j := w.bundle_price xc (t.survive _ xs) (t.three hs) (a ya) xy m' em g gcond
  simp only [bare, bundle, insert_empty_eq, sdiff_singleton_eq_erase, mass,
    sum_empty,sum_singleton,mul_zero,sub_zero,zero_add] at j
  have k : (∑ v ∈ S.erase x, p v * g v) ≤ 1/2 - p x := by
    simp only [g,mul_ite,mul_one,mul_zero,←sum_filter]
    have h : (S.erase x).filter (fun v => v ∈ E) = E.erase x := by
      ext v
      simp only [mem_filter,mem_erase]
      exact ⟨fun u => ⟨u.1.1,u.2⟩,fun u => ⟨⟨u.1,ES u.2⟩,u.2⟩⟩
    rw [h,sum_erase_eq_sub (in_expand G S xs)]
    exact sub_le_sub t.cover le_rfl
  apply j.trans_le
  nlinarith [mul_le_mul_of_nonneg_left k (w.prob.1 _ xS)]
end Rdx
end

/-! ## Totals -/

noncomputable section
open Finset
namespace Rdx
variable {V : Type} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {x y z : V}

variable {A B : Finset V} {δ : V → V → ℕ} {p : V → ℝ} {r : V}

lemma sqavg (f : V → ℝ) (A : Finset V) :
    (∑ x ∈ A, f x)^2 / (A.card:ℝ) ≤ ∑ x ∈ A, (f x)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq A f (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const, nsmul_eq_mul] at h
  by_cases z : A.card=0
  · simp [card_eq_zero.mp z]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < A.card)).mpr (by simpa using h)

def nleaf (G : SimpleGraph V) [DecidableRel G.Adj] (S A : Finset V) :=
  ∑ v ∈ A, (tips G S v).card

def leafMass (G : SimpleGraph V) [DecidableRel G.Adj] (S A : Finset V) (p : V → ℝ) :=
  ∑ v ∈ A, mass p (tips G S v)

def leafSq (G : SimpleGraph V) [DecidableRel G.Adj] (S A : Finset V) (p : V → ℝ) :=
  ∑ v ∈ A, ∑ u ∈ tips G S v, (p u)^2

lemma leaf_cost (G : SimpleGraph V) [DecidableRel G.Adj] (S A : Finset V) (p : V → ℝ) :
    (leafMass G S A p)^2 / (max 1 (nleaf G S A) : ℕ) ≤ leafSq G S A p := by
  let T := A.sigma (fun v => tips G S v)
  have cards : T.card = nleaf G S A := card_sigma _ _
  have h := sqavg (fun w : Σ _ : V, V => p w.2) T
  rw [cards] at h
  unfold T at h
  rw [sum_sigma, sum_sigma] at h
  unfold leafSq leafMass mass
  by_cases n : nleaf G S A = 0
  · have g : T=∅ := card_eq_zero.mp (cards.trans n)
    have e : ∑ v ∈ A, ∑ u ∈ tips G S v, p u = 0 := by
      have f := sum_sigma (s:=A) (t:=fun v => tips G S v) (fun w : Σ _ : V, V => p w.2)
      rw [← f]; change (∑ w ∈ T, p w.2) = 0
      rw [g,sum_empty]
    rw [e,zero_pow (by decide : 2 ≠ 0),zero_div]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [max_eq_right (by omega : 1 ≤ nleaf G S A)]
  exact h

lemma leaf_range (sub : A ⊆ core G S) (pp : Prob S p) :
    0 ≤ leafMass G S A p ∧ leafMass G S A p ≤ mass (loadAt G S p) A := by
  unfold leafMass mass loadAt
  constructor
  · exact sum_nonneg fun v _ => sum_nonneg fun u hu => pp.1 _ (tips_spec.mp hu).1
  refine sum_le_sum fun x hx => ?_
  unfold mass
  rw [bundle,sum_insert (tips_off G S x)]
  exact le_add_of_nonneg_left (pp.1 _ (core_spec.mp (sub hx)).1)

def bill (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (p : V → ℝ) (x : V) : ℝ :=
  2*loadAt G S p x - 2*(loadAt G S p x)^2 +
  (2*mass p (tips G S x) - 2*∑ u ∈ tips G S x, p u ^ 2)

lemma sum_bill (G : SimpleGraph V) [DecidableRel G.Adj] (S A : Finset V) (p : V → ℝ) :
    ∑ v ∈ A, bill G S p v =
    2*mass (loadAt G S p) A - 2*∑ v ∈ A, (loadAt G S p v)^2 +
    (2*leafMass G S A p - 2*leafSq G S A p) := by
  simp only [bill,sum_add_distrib,sum_sub_distrib,←mul_sum]
  rfl

lemma Minimal.basic_bill (w : Minimal G S δ p) (xc : x ∈ core G S)
    (hc : Cnx G ((core G S).erase x)) (size : 3 ≤ (core G S).card) :
    index G S - index G (S \ bundle G S x) < bill G S p x := by
  have z := w.connected.core_conn w.large
  obtain ⟨y,b⟩ := card_pos.mp (show 0 < (nbr G (core G S) x).card from
    z.pos (by omega) xc)
  obtain ⟨yc,e⟩ := nbr_spec.mp b
  have xs := (core_spec.mp xc).1
  have ys := (core_spec.mp yc).1
  have h := w.bundle_price xc hc size yc e w.met (fun _ _ => le_rfl) (fun _ => 1)
    (by
      intro v hv
      have a := w.met.2.2.1 x xs y ys v (mem_sdiff.mp hv).1
      have b := w.met.2.2.2 _ xs _ ys e
      exact_mod_cast (by omega : δ x v ≤ δ y v + 1))
  simp only [mul_one] at h
  have c := w.prob.mass_sd (bsub (G:=G) xs)
  apply h.trans_eq
  unfold bill loadAt
  unfold mass at *
  rw [c]; ring
end Rdx
end

/-! ## Save -/

noncomputable section
open Finset
namespace Rdx
variable {V : Type} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {x y z : V}

variable {A B : Finset V} {δ : V → V → ℕ} {p : V → ℝ} {r : V}

lemma discounted_mass (pp : Prob S p) (a : A ⊆ B) (b : B ⊆ S) (h : mass p B ≤ 1/2)
    {d : ℝ} (hd : 0 ≤ d) :
    (∑ v ∈ S \ A, p v * (1 - if v ∈ B then 0 else d)) ≤ 1 - mass p A - d/2 := by
  have key : ((S \ A).filter fun v => v ∉ B) = S \ B := by
    ext x
    simp only [mem_filter,mem_sdiff]
    exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,fun w => z.2 (a w)⟩,z.2⟩⟩
  have l : ∑ v ∈ S \ A, p v * (if v ∈ B then 0 else d) =
      (∑ v ∈ S \ B, p v)*d := by
    conv_rhs => rw [←key, sum_filter,sum_mul]
    simp only [mul_ite, ite_mul,mul_zero,zero_mul,ite_not]
  simp only [mul_sub, mul_one, sum_sub_distrib, l]
  have c := pp.mass_sd (a.trans b)
  have k := pp.mass_sd b
  unfold mass at *
  rw [c,k]
  nlinarith

lemma Minimal.save (w : Minimal G S δ p)
    (t : TerminalSide G (core G S) A (loadAt G S p) r)
    (hs : 2 ≤ A.card) (xa : x ∈ A) (e : G.Adj r x)
    (ya : y ∈ A) (xy : G.Adj x y) :
    index G S - index G (S \ bundle G S x) <
    bill G S p x - (if G.Adj r y then 1 else 2) * loadAt G S p x := by
  have a := t.sub.trans (erase_subset ..)
  have xc := a xa
  have xs := (core_spec.mp xc).1
  have yc := a ya
  have ys := (core_spec.mp yc).1
  have rs := (core_spec.mp t.root).1
  let E := expand G S A
  have b : E ⊆ S := expand_sub a
  have be : bundle G S x ⊆ E := fun _ k => expand_iff.mpr ⟨x,xa,k⟩
  obtain ⟨ε,me,em,gain⟩ := w.met.liftSide b (t.expseal w.connected w.large) rs t.rs
  let d : ℝ := if G.Adj r y then 1 else 2
  have hd : 0 ≤ d := by unfold d; split <;> norm_num
  let g := fun v => 1 - if v ∈ E then 0 else d
  have gh : ∀ v ∈ S \ bundle G S x, (δ x v:ℝ) ≤ ε y v + g v := by
    intro v hv
    have vs := (mem_sdiff.mp hv).1
    by_cases ve : v ∈ E
    · have k := w.met.2.2.1 x xs y ys v vs
      have u := w.met.2.2.2 x xs y ys xy
      have l := em y v
      simp only [g,if_pos ve,sub_zero]
      exact_mod_cast (by omega : δ x v ≤ ε y v + 1)
    · have k := w.met.2.2.1 x xs r rs v vs
      have u := w.met.2.2.2 x xs r rs e.symm
      have l := gain y (in_expand G S ya) v vs ve
      have h1 : δ x v + (if G.Adj r y then 1 else 2) ≤ ε y v + 1 := by omega
      have h2 : (δ x v : ℝ) + d ≤ ε y v + (1:ℝ) := by unfold d; exact_mod_cast h1
      simp only [g,if_neg ve]
      linarith
  have j := w.bundle_price xc (t.survive _ xa) (t.three hs) yc xy me em g gh
  have k : (∑ v ∈ S \ bundle G S x, p v * g v) ≤ 1 - mass p (bundle G S x) - d/2 :=
    discounted_mass w.prob be b t.cover hd
  refine j.trans_le ?_
  change _ ≤ bill G S p x - d * loadAt G S p x
  unfold bill loadAt
  nlinarith only [mul_le_mul_of_nonneg_left k (w.prob.mass_nonneg (be.trans b))]

lemma Minimal.save_all (w : Minimal G S δ p)
    (t : TerminalSide G (core G S) A (loadAt G S p) r)
    (hs : 2 ≤ A.card) {d : ℝ} (hd : d=1 ∨ d=2)
    (h : d=2 → ∀ x ∈ nbr G A r, ∃ y ∈ A, G.Adj x y ∧ ¬ G.Adj r y) :
    (∑ x ∈ A, (index G S - index G (S \ bundle G S x))) <
      (∑ x ∈ A, bill G S p x) - d * mass (loadAt G S p) (nbr G A r) := by
  unfold mass
  rw [nbr,sum_filter,mul_sum,← sum_sub_distrib]
  apply sum_lt_sum_of_nonempty t.ne
  intro x hx
  by_cases e : G.Adj r x
  · rw [if_pos e]
    rcases hd with rfl|rfl
    · obtain ⟨y,hya⟩ := card_pos.mp (show 0 < (nbr G A x).card from t.inside.pos hs hx)
      obtain ⟨ya,xy⟩ := nbr_spec.mp hya
      apply (w.save t hs hx e ya xy).trans_le
      have pn := (w.connected.bprob w.large w.prob).1 x (mem_erase.mp (t.sub hx)).2
      split <;> linarith
    · obtain ⟨y,ya,xy,ny⟩ := h rfl _ (nbr_spec.mpr ⟨hx,e⟩)
      simpa only [if_neg ny] using w.save t hs hx e ya xy
  · rw [if_neg e, mul_zero,sub_zero]
    exact w.basic_bill (mem_erase.mp (t.sub hx)).2 (t.survive _ hx) (t.three hs)
end Rdx
end

/-! ## TerminalTable -/

namespace Rdx
noncomputable section
def tqrt (n:ℕ) := Nat.sqrt (1000000000000 / n)
def tlo (n:ℕ) := (tqrt n : ℚ) / 1000000
def thi (n:ℕ) := ((tqrt n : ℚ)+1) / 1000000
def tzQ (b k : ℕ) := tlo (b+k) - (thi (b+k-1)-tlo (b+k))*((k:ℚ)-1+b*thi 2)
def tfQ (i b k : ℕ) :=
  tlo (b+k) * (tlo i - ((k:ℚ)+((b:ℚ)-1)*thi 2)/(2*((b:ℚ)+k-1)))
def txQ (b k : ℕ) : ℚ :=
  let a : ℚ := if k=1 then 18/100 else 16/100
  k*(tzQ b k -2*a^2)/(2-4*a)
set_option maxHeartbeats 2000000 in
theorem checkTerminal : ∀ b : Fin 5, ∀ k : Fin 7, 2 ≤ b.val →
  let B := b.val
  let K := k.val
  let x := txQ B K
  (K=0 ∨ 182/1000 < x) ∧ (K=0 ∨ B≠2 ∨ 1/4<x) ∧
  169/1000 < tfQ 2 B K + 4/25*x ∧
  111/1000 < tfQ 3 B K + 4/25*x ∧
  73/1000 < tfQ 4 B K + 4/25*x ∧
  0 < tfQ 2 B K ∧ 0 < tfQ 3 B K ∧ 0 < tfQ 4 B K := by
  decide +kernel
end
end Rdx

/-! ## TerminalAux -/

namespace Rdx
noncomputable section
lemma twt_pos {n : ℕ} (h : 0 < n) : 0 < wt n := by
  unfold wt
  positivity
lemma twt_sq {n : ℕ} (h : 0 < n) : wt n ^ 2 * (n:ℝ) = 1 := by
  have z : (n:ℝ) ≠ 0 := by positivity
  rw [wt, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ z]

lemma twt_bounds {n:ℕ} (h : 0 < n) :
    (tlo n : ℝ) ≤ wt n ∧ wt n ≤ (thi n : ℝ) := by
  let w := tqrt n
  have h1 : w * w * n ≤ 1000000000000 := (Nat.le_div_iff_mul_le h).mp (Nat.sqrt_le _)
  have h2 : 1000000000000 < (w+1)*(w+1)*n := by
    by_contra! he
    have ho : w+1 ≤ w := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le h).mpr he)
    omega
  have p1 : (w:ℝ)*(w:ℝ)*n ≤ 1000000000000 := by exact_mod_cast h1
  have p2 : (1000000000000:ℝ) < (w+1:ℝ)*(w+1)*n := by exact_mod_cast h2
  have pn : 0 < (n:ℝ) := by positivity
  have pw := twt_pos h
  have hsq := twt_sq h
  unfold tlo thi
  push_cast
  change (w:ℝ) / _ ≤ _ ∧ _ ≤ ((w:ℝ) + 1) / _
  constructor
  · apply le_of_sq_le_sq _ pw.le
    apply (mul_le_mul_iff_left₀ pn).mp
    linarith
  · apply le_of_sq_le_sq _ (by positivity)
    apply (mul_le_mul_iff_left₀ pn).mp
    linarith

def tz (b k : ℕ) : ℝ :=
  wt (b+k) - (wt (b+k-1)-wt (b+k))*((k:ℝ)-1+b*wt 2)
def tf (i b k : ℕ) : ℝ :=
  wt (b+k) * (wt i - ((k:ℝ)+((b:ℝ)-1)*wt 2)/(2*((b:ℝ)+k-1)))

lemma tz_bound {b k:ℕ} (hb : 2 ≤ b) :
    (tzQ b k : ℝ) ≤ tz b k := by
  have h1 := twt_bounds (n:=b+k) (by omega)
  have h2 := twt_bounds (n:=b+k-1) (by omega)
  have h3 := twt_bounds (n:=2) (by decide)
  have h4 : wt (b+k) ≤ wt (b+k-1) := by
    have : 0 < b+k-1 := by omega
    unfold wt
    apply inv_anti₀ (by positivity)
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le (b+k) 1)
  have h5 : (1:ℝ)/2 ≤ wt 2 := by
    apply le_of_sq_le_sq _ (twt_pos (n:=2) (by decide)).le
    have := twt_sq (n:=2) (by decide)
    norm_num at this
    linarith
  have h6 : (2:ℝ) ≤ b := by exact_mod_cast hb
  unfold tzQ tz
  push_cast
  refine sub_le_sub h1.1 (mul_le_mul (by linarith) (by gcongr; exact h3.2) ?_ (by linarith))
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

lemma tf_bound {b k i:ℕ} (hb : 2 ≤ b) (hi : 0 < i)
    (hq : 0 < tfQ i b k) : (tfQ i b k : ℝ) ≤ tf i b k := by
  have h1 := twt_bounds (n:=b+k) (by omega)
  have h2 := twt_bounds (n:=i) hi
  have h3 := twt_bounds (n:=2) (by decide)
  have hd : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hk : 0 ≤ (k:ℝ) := by positivity
  have ho : 0 < 2*((b:ℝ) + k - 1) := by linarith
  have ht : 0 ≤ (tlo (b+k) : ℝ) := by unfold tlo; push_cast; positivity
  have hv : 0 < (tfQ i b k : ℝ) := by exact_mod_cast hq
  unfold tfQ tf at *
  push_cast at hv ⊢
  refine mul_le_mul h1.1 (sub_le_sub h2.1 ?_) (pos_of_mul_pos_right hv ht).le
    (twt_pos (by omega)).le
  gcongr
  · linarith
  · exact h3.2

lemma tx_bound {b k : ℕ} {x : ℝ} (hb : 2 ≤ b) (hx : 0 ≤ x)
    (h : tz b k ≤ 2*(x/k)*(1-x/k) ∨ k=0) : (txQ b k : ℝ) ≤ x := by
  by_cases hk : k=0
  · simpa [txQ, hk] using hx
  have ht := (tz_bound (k:=k) hb).trans (h.resolve_right hk)
  have hp : 0 < (k:ℝ) := by positivity
  have cut (a:ℝ) (ha : a < 1/2) :
      (k:ℝ) * ((tzQ b k : ℝ)-2*a^2)/(2-4*a) ≤ x := by
    have hh : (tzQ b k : ℝ)-2*a^2 ≤ (x/k)*(2-4*a) := by
      nlinarith [sq_nonneg (x/k-a)]
    rw [div_le_iff₀ (by linarith : (0:ℝ)<2-4*a)]
    exact (mul_le_mul_of_nonneg_left hh hp.le).trans_eq (by field_simp)
  unfold txQ
  split_ifs
  · push_cast
    exact cut (18/100) (by norm_num)
  · push_cast
    exact cut (16/100) (by norm_num)
end
end Rdx

/-! ## TerminalData -/

namespace Rdx
noncomputable section

def tCostQ (s h : ℕ) : ℚ :=
  if s = h then (s+1:ℚ)/(2*s)
  else if s = h+1 then (3*s+1:ℚ)/(8*s)
  else 1/(2*((s:ℚ)-h))

def tBaseQ (s : ℕ) : ℚ := 2*s*tlo (2*s)/(s+2)

def tExtraQ (s h:ℕ) : ℚ :=
  if s=5 ∧ h=5 then 1/10
  else if s=5 ∧ h=4 then 3/50 else 0

def tPenalty (s : ℕ) := if s ≤ 7 then 2 else s

def tCompQ (s : ℕ) : ℚ :=
  if s=5 then 317/1000 else if s=6 then 3/10 else if s≤10 then 1/4 else 0

set_option maxHeartbeats 8000000 in
theorem terminal_numeric : ∀ i : Fin 32, ∀ j : Fin 32, 5 ≤ i.val → 2 ≤ j.val →
    j.val ≤ i.val →
    let s := i.val
    let h := j.val
    2 ≤ tBaseQ s * (s - (h:ℚ)/2) -
      h*thi (27*(h-1))*(1-tlo (tPenalty s)) + tCostQ s h + tExtraQ s h +
      tCompQ s := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem terminal_leaf_numeric : ∀ i : Fin 11, ∀ j : Fin 16, 5 ≤ i.val →
    let s := i.val
    let l := j.val
    tCompQ s ≤ (1/2-thi 8) * l * tlo (s+l) + 1/(2*((max 1 l : ℕ):ℚ)) := by
  decide +kernel
end
end Rdx

/-! ## TerminalLeaves -/

namespace Rdx
noncomputable section

lemma terminal_wt_le {a b:ℕ} (h : 0<a) (hab : a≤b) : wt b ≤ wt a := by
  unfold wt
  apply inv_anti₀ (by positivity)
  exact Real.sqrt_le_sqrt (by exact_mod_cast hab)

lemma tlo_pos (a:ℕ) : 0 ≤ (tlo a:ℝ) := by
  unfold tlo
  push_cast
  positivity

lemma thi_pos (a:ℕ) : 0 ≤ (thi a:ℝ) := by
  unfold thi
  push_cast
  positivity

lemma thi_8 : (thi 8 : ℝ) ≤ 354/1000 := by
  have h : thi 8 ≤ 354/1000 := by decide +kernel
  simpa using (Rat.cast_le (K:=ℝ)).mpr h

lemma terminal_leaf_bound {s:ℕ} (hs : 5 ≤ s) (l:ℕ) :
    (tCompQ s : ℝ) ≤ (1/2-wt 8)*l*wt (s+l) + 1/(2*((max 1 l:ℕ):ℝ)) := by
  have hh : wt 8 ≤ (thi 8:ℝ) := (twt_bounds (n:=8) (by decide)).2
  have h8 := thi_8
  have hg : 146/1000 ≤ 1/2-wt 8 := by linarith
  have hw : 0 < wt (s+l) := twt_pos (by omega)
  by_cases ht : s ≤ 10
  · by_cases hl : l < 16
    · have ht1 := terminal_leaf_numeric ⟨s, by omega⟩ ⟨l, hl⟩ hs
      have ht2 := (Rat.cast_le (K:=ℝ)).mpr ht1
      dsimp only at ht2
      push_cast at ht2 ⊢
      refine ht2.trans (add_le_add_left ?_ _)
      have ht3 := (twt_bounds (n:=s+l) (by omega)).1
      exact mul_le_mul (mul_le_mul_of_nonneg_right (sub_le_sub_left hh _) (by positivity))
        ht3 (tlo_pos _) (mul_nonneg (by linarith) (by positivity))
    · have bound : (tCompQ s : ℝ) ≤ 317/1000 := by
        unfold tCompQ
        split_ifs <;> norm_num
      have hp : (16:ℝ) ≤ l := by exact_mod_cast Nat.le_of_not_gt hl
      have hsp : (s:ℝ) ≤ 10 := by exact_mod_cast ht
      have aux : (3:ℝ) ≤ l*wt (s+l) := by
        have hz := twt_sq (n:=s+l) (by omega)
        rw [Nat.cast_add] at hz
        apply le_of_sq_le_sq _ (by positivity)
        apply (mul_le_mul_iff_left₀ (by linarith : 0 < (s:ℝ)+l)).mp
        rw [mul_pow, mul_assoc, hz, mul_one]
        nlinarith
      rw [mul_assoc]
      refine bound.trans ?_
      have hnon : 0 ≤ (1:ℝ)/(2*((max 1 l:ℕ):ℝ)) := by positivity
      linarith [mul_le_mul hg aux (by norm_num) (by linarith)]
  · have hz : tCompQ s = 0 := by simp [tCompQ,ht,show s ≠ 5 by omega,show s ≠ 6 by omega]
    rw [hz, Rat.cast_zero]
    exact add_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity)) hw.le)
      (by positivity)
end
end Rdx

/-! ## TerminalFinite -/

namespace Rdx
noncomputable section

def tBase (s:ℕ) : ℝ := 2*s*wt (2*s)/(s+2)
def tCost (s h:ℕ) : ℝ :=
  if s = h then (s+1:ℝ)/(2*s)
  else if s = h+1 then (3*s+1:ℝ)/(8*s)
  else 1/(2*((s:ℝ)-h))
def tExtra (s h:ℕ) : ℝ :=
  if s=5 ∧ h=5 then 1/10
  else if s=5 ∧ h=4 then 3/50 else 0

lemma tCost_cast (s h:ℕ) : (tCostQ s h:ℝ) = tCost s h := by
  unfold tCostQ tCost
  split_ifs <;> push_cast <;> rfl

lemma tBase_cast {s:ℕ} (hs:5 ≤ s) : (tBaseQ s:ℝ) ≤ tBase s := by
  have ha := (twt_bounds (n:=2*s) (by omega)).1
  unfold tBaseQ tBase
  push_cast
  gcongr

lemma tExtra_cast {s h:ℕ} (_hs:5 ≤ s) (_hh:2≤h) :
    (tExtraQ s h:ℝ) ≤ tExtra s h := by
  unfold tExtraQ tExtra
  split_ifs <;> norm_num

lemma tFinite {s h:ℕ} (hs:5 ≤ s) (hh:2≤h) (hhs:h ≤ s) (hS:s < 32) :
    2 ≤ tBase s * (s - (h:ℝ)/2) -
      h*wt (27*(h-1))*(1-wt (tPenalty s)) + tCost s h + tExtra s h +
      (tCompQ s:ℝ) := by
  have hc := terminal_numeric ⟨s,hS⟩ ⟨h,by omega⟩ hs hh hhs
  have hd := (Rat.cast_le (K:=ℝ)).mpr hc
  dsimp only at hd
  push_cast at hd
  rw [tCost_cast] at hd
  have hb := tBase_cast hs
  have hB := tExtra_cast hs hh
  have hsr : (h:ℝ) ≤ s := by exact_mod_cast hhs
  have hhn : 0 ≤ (h:ℝ) := by positivity
  have hu := (twt_bounds (n:=27*(h-1)) (by omega)).2
  have hq : 0 < tPenalty s := by unfold tPenalty; split <;> omega
  have he := (twt_bounds hq).1
  have ho : wt (tPenalty s) ≤ 1 := by
    simpa [wt] using terminal_wt_le (a:=1) (by decide) hq
  refine hd.trans (add_le_add_left (add_le_add (add_le_add_left (sub_le_sub ?_ ?_) _) hB) _)
  · exact mul_le_mul_of_nonneg_right hb (by linarith)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hu hhn)
      (sub_le_sub_left he _) (by linarith) (mul_nonneg hhn (thi_pos _))

end
end Rdx

/-! ## TerminalSmall -/

namespace Rdx
noncomputable section

lemma tz_lower {b k:ℕ} (hb : 2 ≤ b) : wt (b+k)/2 ≤ tz b k := by
  have hpos : 1 < b+k := by omega
  have hu : 0 < wt (b+k) := twt_pos (by omega)
  have hm : wt (b+k) ≤ wt (b+k-1) := by
    have : 0 < b+k-1 := by omega
    unfold wt
    apply inv_anti₀ (by positivity)
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le (b+k) 1)
  have hsq := twt_sq (n:=b+k) (by omega)
  have hs := twt_sq (n:=b+k-1) (by omega)
  have htwo : wt 2 ≤ 1 := by
    have h := twt_sq (n:=2) (by decide)
    norm_num at h
    nlinarith
  have hn : 1 < ((b:ℝ)+k) := by exact_mod_cast hpos
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hs
  rw [Nat.cast_add] at hsq
  have bound : 2*((b:ℝ)+k-1)*wt (b+k-1) ≤ (2*((b:ℝ)+k)-1)*wt (b+k) := by
    apply le_of_sq_le_sq _ (mul_nonneg (by linarith) hu.le)
    apply (mul_le_mul_iff_left₀ (by linarith : 0 < (b:ℝ)+k)).mp
    linear_combination 4*((b:ℝ)+k-1)*(b+k)*hs - (2*((b:ℝ)+k)-1)^2*hsq
  have hn' : (k:ℝ)-1+b*wt 2 ≤ (b:ℝ)+k-1 := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) b]
  unfold tz
  linarith [mul_le_mul_of_nonneg_left hn' (sub_nonneg.mpr hm)]

lemma terminal_k_bound {b k:ℕ} (hb : 2 ≤ b) (hB : b ≤ 4)
    {x : ℝ} (hx : x ≤ 1/2) (h : tz b k ≤ 2*(x/k)*(1-x/k) ∨ k=0) : k < 7 := by
  by_contra! h7
  have hp : 0 < (k:ℝ) := by positivity
  have hb' : (b:ℝ) ≤ 4 := by exact_mod_cast hB
  have hk' : (7:ℝ) ≤ k := by exact_mod_cast h7
  have hw := (tz_lower (k:=k) hb).trans (h.resolve_right (by omega))
  have hw' : wt (b+k) ≤ 2/(k:ℝ) := by
    nlinarith [div_le_div_of_nonneg_right hx hp.le,
      sq_nonneg (x / k), show (1/2:ℝ)/k*4 = 2/k by field_simp; ring]
  have hs := twt_sq (n:=b+k) (by omega)
  rw [Nat.cast_add] at hs
  have hs' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (twt_pos (by omega)).le hw' 2)
      (show (0:ℝ) ≤ (b:ℝ)+k by positivity)
  rw [hs] at hs'
  field_simp at hs'
  nlinarith
theorem terminal_small {b k:ℕ} (hb : 2 ≤ b) (hB : b ≤ 4)
    {x:ℝ} (hx:0≤x) (hx' : x≤1/2) (h : tz b k ≤ 2*(x/k)*(1-x/k) ∨ k=0) :
    (0<k → 182/1000<x) ∧ (b=2 → 0<k → 1/4<x) ∧
    169/1000 < tf 2 b k + 4/25*x ∧
    111/1000 < tf 3 b k + 4/25*x ∧
    73/1000 < tf 4 b k + 4/25*x := by
  have hk := terminal_k_bound hb hB hx' h
  obtain ⟨h1,h2,a,c,d,u,v,w⟩ :=
    checkTerminal ⟨b,by omega⟩ ⟨k,hk⟩ hb
  have hh := tx_bound hb hx h
  have tr {i:ℕ} {r:ℚ} (hi : 0 < i) (hf : 0 < tfQ i b k)
      (ht : r < tfQ i b k + 4/25*txQ b k) :
      (r:ℝ) < tf i b k + 4/25*x := by
    have hf' := tf_bound hb hi hf
    have htr : (r:ℝ) < ((tfQ i b k + 4/25*txQ b k:ℚ):ℝ) := by exact_mod_cast ht
    push_cast at htr
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hpos
    have hl : (182/1000:ℝ) < (txQ b k:ℝ) := by
      simpa using (Rat.cast_lt (K:=ℝ)).mpr (h1.resolve_left (Nat.ne_of_gt hpos))
    exact hl.trans_le hh
  · intro h2' hpos
    have hl : (1/4:ℝ) < (txQ b k:ℝ) := by
      simpa using (Rat.cast_lt (K:=ℝ)).mpr ((h2.resolve_left (Nat.ne_of_gt hpos)).resolve_left (not_not.mpr h2'))
    exact hl.trans_le hh
  · simpa using tr (by decide : 0<2) u a
  · simpa using tr (by decide : 0<3) v c
  · simpa using tr (by decide : 0<4) w d

end
end Rdx

/-! ## Terminal -/

namespace Rdx
noncomputable section

lemma terminal_far_base {s h:ℕ} (hs:32 ≤ s) (hhs:h ≤ s) :
    3/5*Real.sqrt s ≤ tBase s * (s-(h:ℝ)/2) := by
  have hs' : (32:ℝ) ≤ s := by exact_mod_cast hs
  have hh' : (h:ℝ) ≤ s := by exact_mod_cast hhs
  have hn : 0 < (s:ℝ) := by linarith
  have hw := twt_pos (n:=2*s) (by omega)
  have hl : 2/3*Real.sqrt s ≤ (s:ℝ)*wt (2*s) := by
    have hz := twt_sq (n:=2*s) (by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hz
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hn.le]
    nlinarith [congrArg (fun x : ℝ => (s:ℝ)*x) hz]
  have hratio : (9:ℝ)/10 ≤ (s:ℝ)/(s+2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hb : 0 ≤ tBase s := by unfold tBase; positivity
  calc
    _ = (2/3*Real.sqrt s) * (9/10) := by ring
    _ ≤ (s*wt (2*s)) * ((s:ℝ)/(s+2)) :=
      mul_le_mul hl hratio (by norm_num) (by positivity)
    _ = tBase s * ((s:ℝ)/2) := by unfold tBase; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hb

lemma terminal_far_cost {s h:ℕ} (hs:32 ≤ s) (hh:2≤h) (hhs:h ≤ s) :
    h*wt (27*(h-1))*(1-wt (tPenalty s)) ≤ 1/5*Real.sqrt s := by
  have hs' : (32:ℝ) ≤ s := by exact_mod_cast hs
  have hh' : (h:ℝ) ≤ s := by exact_mod_cast hhs
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hw := twt_pos (n:=27*(h-1)) (by omega)
  have hp := twt_pos (n:=tPenalty s) (by unfold tPenalty; split <;> omega)
  refine (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ h*wt (27*(h-1)))
     (by linarith : 1-wt (tPenalty s) ≤ 1)).trans ?_
  have hz := twt_sq (n:=27*(h-1)) (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one] at hz
  apply le_of_sq_le_sq _ (by positivity)
  apply (mul_le_mul_iff_left₀ (by linarith : (0:ℝ)<27*(h-1))).mp
  rw [mul_pow, mul_assoc, hz, mul_one, mul_pow, Real.sq_sqrt (by positivity)]
  have hsq : (h:ℝ)^2 ≤ ((s:ℝ)+2)*(h-1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hh') (show (0:ℝ) ≤ h-1 by linarith)]
  nlinarith [mul_nonneg (show (0:ℝ)≤2*s-50 by linarith) (show (0:ℝ)≤h-1 by linarith)]

theorem terminal_bundle {s h:ℕ} (hs:5 ≤ s) (hh:2≤h) (hhs:h ≤ s) (l:ℕ) :
    2 ≤ tBase s * (s - (h:ℝ)/2) -
      h*wt (27*(h-1))*(1-wt (tPenalty s)) + tCost s h + tExtra s h +
      ((1/2-wt 8)*l*wt (s+l) + 1/(2*((max 1 l:ℕ):ℝ))) := by
  have hf := terminal_leaf_bound hs l
  refine LE.le.trans ?_ (add_le_add_right hf _)
  by_cases hS : s < 32
  · exact tFinite hs hh hhs hS
  have hb := terminal_far_base (le_of_not_gt hS) hhs
  have hc := terminal_far_cost (le_of_not_gt hS) hh hhs
  have hn : 5 ≤ Real.sqrt (s:ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have hs' : (32:ℝ) ≤ s := by exact_mod_cast le_of_not_gt hS
    linarith
  have hp : 0 ≤ tCost s h := by
    have ht : (h:ℝ) ≤ s := by exact_mod_cast hhs
    unfold tCost
    split_ifs <;> try positivity
  have hz : tExtra s h = 0 := by
    unfold tExtra
    split_ifs <;> first | omega | rfl
  have hz' : tCompQ s = 0 := by
    unfold tCompQ
    split_ifs <;> first | omega | rfl
  rw [hz, hz', Rat.cast_zero]
  linarith
end
end Rdx

/-! ## TerminalMass -/

namespace Rdx
noncomputable section

/-- Root correction B₀, with D the root degree and h the number seen in this block. -/
lemma terminal_root_cost {D h : ℕ} (hh : 2 ≤ h) (hd : h < D) :
    ((D:ℝ)-h)/(2*(D-1))*wt D ≤ wt (27*(h-1)) := by
  have hh' : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hd' : (h:ℝ) < D := by exact_mod_cast hd
  have hp : (0:ℝ)<D-1 := by linarith
  have hn : (0:ℝ)<h-1 := by linarith
  have hz := twt_sq (n:=D) (by omega)
  have h1 := twt_sq (n:=27*(h-1)) (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one] at h1
  have aux (x e:ℝ) (hx : 0 < x) (he : e ≤ x) :
      27*e*(x-e)^2 ≤ 4*x^2*(x+1) := by
    have ha := mul_nonneg (sq_nonneg (x-3*e)) (show 0≤4*x-3*e by linarith)
    nlinarith [sq_nonneg x]
  apply le_of_sq_le_sq _ (twt_pos (by omega)).le
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < 27*(h-1)*D by
    exact mul_pos (by linarith) (by linarith))).mp
  rw [mul_pow,div_pow]
  have ha := aux (D-1) (h-1) hp (by linarith)
  rw [show (D:ℝ)-1-(h-1)=D-h by ring, sub_add_cancel] at ha
  rw [show (((D:ℝ)-h)^2/(2*(D-1))^2*wt D^2)*(27*(h-1)*D)
       = 27*(h-1)*((D:ℝ)-h)^2/(2*(D-1))^2*(wt D^2*D) by ring, hz, mul_one,
    ← mul_assoc, h1, one_mul]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- Cost from the total leaf mass. -/
lemma terminal_leaf_mass (l:ℕ) {p:ℝ} (_hp:0≤p) (hq:p≤1/2) :
    2*p-2*p^2/((max 1 l:ℕ):ℝ) ≤ 1 - 1/(2*((max 1 l:ℕ):ℝ)) := by
  have h : 1 ≤ ((max 1 l:ℕ):ℝ) := by exact_mod_cast le_max_left 1 l
  have hn : 0 < ((max 1 l:ℕ):ℝ) := by linarith
  have hmul := mul_nonneg (show 0≤1/2-p by linarith)
      (show 0≤((max 1 l:ℕ):ℝ)-1/2-p by linarith)
  field_simp
  linarith

/-- Cauchy penalty from near and far masses. -/
lemma terminal_core_mass {s h : ℕ} (hh:2≤h) (hhs:h ≤ s)
    {x y : ℝ} (hx:0≤x) (hy:0≤y) (hm:x+y≤1/2) (ht:s=h → y=0) :
    2*(x+y)-x-2*x^2/h-2*y^2/((s:ℝ)-h) ≤ 1 - tCost s h := by
  have hh' : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hn : (0:ℝ) < h := by linarith
  unfold tCost
  split_ifs with e f
  · rw [ht e,e]
    have hp := mul_nonneg (show 0≤1/2-x by linarith)
      (show 0≤(h:ℝ)-1-2*x by linarith)
    simp only [add_zero, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_div, sub_zero]
    field_simp
    linarith
  · rw [f, Nat.cast_add, Nat.cast_one, show (h:ℝ)+1-h=1 by ring, div_one]
    have hz : (0:ℝ)<h+1 := by linarith
    have hxy := mul_nonneg (show 0≤1/2-x-y by linarith) (show 0≤1/2+x-y by linarith)
    have hu : 2*(x+y)-x-2*x^2/h-2*y^2 ≤ 1-x-2*x^2/h-2*(1/2-x)^2 := by linarith
    refine hu.trans ?_
    field_simp
    nlinarith [sq_nonneg (4*((h:ℝ)+1)*x-h)]
  · have hw : (h:ℝ)+2 ≤ s := by exact_mod_cast (show h+2 ≤ s by omega)
    have hr : 0 < (s:ℝ)-h := by linarith
    have hu : 2*(x+y)-x-2*x^2/h-2*y^2/((s:ℝ)-h) ≤
        1-x-2*(1/2-x)^2/((s:ℝ)-h) := by
      have hn' : 0 ≤ 2*x^2/(h:ℝ) := by positivity
      have hz : 2*(x+y)-x-2*y^2/((s:ℝ)-h) ≤ 1-x-2*(1/2-x)^2/((s:ℝ)-h) := by
        have hv := mul_nonneg (show 0 ≤ 1/2-x-y by linarith)
          (show (0:ℝ) ≤ s-h-(1/2-x+y) by linarith)
        field_simp
        linarith
      linarith
    refine hu.trans ?_
    field_simp
    nlinarith [mul_nonneg hx (show (0:ℝ) ≤ s-h-2 by linarith)]

end
end Rdx

/-! ## RootUpper -/

noncomputable section
open Finset
namespace Rdx
variable {V : Type} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {x y z : V}

variable {A B : Finset V} {δ : V → V → ℕ} {p : V → ℝ} {r : V}

lemma mass_root_est {q : V → ℝ} {d c : ℝ}
    (h : B ⊆ A) (hB : 2 ≤ B.card)
    (nn : ∀ x ∈ A, 0 ≤ q x) (mx : mass q A ≤ 1/2)
    (mode : d=1 ∧ c=0 ∨ d=2 ∧ c=3/50 ∧ A.card=5 ∧ B.card=4) :
    2*mass q A - 2*∑ u ∈ A, (q u)^2 - d * mass q B ≤ 1 - tCost A.card B.card - c := by
  let x := mass q B
  let y := mass q (A \ B)
  have hx : 0 ≤ x := sum_nonneg fun u hu => nn _ (h hu)
  have hy : 0 ≤ y := sum_nonneg fun u hu => nn _ (mem_sdiff.mp hu).1
  have eq : x+y=mass q A := (add_comm ..).trans (sum_sdiff h)
  have hm := eq.trans_le mx
  have hbs := card_le_card h
  have hz : A.card = B.card → y=0 := by
    intro e
    have q' := eq_of_subset_of_card_le h e.le
    unfold y mass
    rw [q',sdiff_self];rfl
  have key : 2*(x+y) - d*x - 2*x^2/B.card - 2*y^2/((A.card:ℝ)-B.card) ≤
      1 - tCost A.card B.card - c := by
    rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl,sa,sb⟩
    · simpa using terminal_core_mass hB hbs hx hy hm hz
    · rw [sa,sb]
      norm_num [tCost]
      nlinarith [sq_nonneg (y-1/2),sq_nonneg x]
  have c1 := sqavg q B
  have c2 := sqavg q (A \ B)
  rw [card_sdiff_of_subset h,Nat.cast_sub hbs] at c2
  change x^2/_ ≤ _ at c1
  change y^2/_ ≤ _ at c2
  rw [←eq,←sum_sdiff h (f:=fun u => q u ^ 2)]
  change _ - d*x ≤ _
  simp only [mul_div_assoc] at key
  linarith only [key,c1,c2]

lemma Minimal.side_upper (w : Minimal G S δ p)
    (t : TerminalSide G (core G S) A (loadAt G S p) r)
    (hs : 2 ≤ A.card) (hr : 2 ≤ deg G A r)
    {d c : ℝ}
    (mode : d=1 ∧ c=0 ∨ d=2 ∧ c=3/50 ∧ A.card=5 ∧ (nbr G A r).card=4)
    (opt : d=2 → ∀ x ∈ nbr G A r, ∃ y ∈ A, G.Adj x y ∧ ¬ G.Adj r y) :
    (∑ v ∈ A, (index G S - index G (S \ bundle G S v))) <
    2 - tCost A.card (deg G A r) - c - 1/(2*((max 1 (nleaf G S A):ℕ):ℝ)) := by
  have v := w.save_all t hs (show d=1 ∨ d=2 from mode.imp And.left And.left) opt
  rw [sum_bill] at v
  have sub := t.sub.trans (erase_subset ..)
  have h := mass_root_est (nbr_sub G A r) hr (fun x hx =>
    (w.connected.bprob w.large w.prob).1 _ (sub hx)) t.light mode
  have b := leaf_range sub w.prob
  have f := terminal_leaf_mass (nleaf G S A) b.1 (b.2.trans t.light)
  have j := leaf_cost G S A p
  simp only [mul_div_assoc] at f
  unfold deg at *
  linarith only [v,h,f,j]

lemma outside_move (c : Cnx G A) (hs : 5 ≤ A.card) (rn : r ∉ A)
    (h : ∀ x ∈ nbr G A r, deg G (insert r A) x ≤ 2) :
    ∀ x ∈ nbr G A r, ∃ y ∈ A, G.Adj x y ∧ ¬ G.Adj r y := by
  have one : ∀ x ∈ nbr G A r, deg G A x = 1 := by
    intro x hx
    obtain ⟨xa,e⟩ := nbr_spec.mp hx
    have p := c.pos (by omega) xa
    have k := h x hx
    have diff : r ∉ A.filter (G.Adj x) := fun a => rn (mem_filter.mp a).1
    unfold deg nbr at *
    rw [filter_insert,if_pos e.symm,card_insert_of_notMem diff] at k
    omega
  intro x hx
  obtain ⟨xa,e⟩ := nbr_spec.mp hx
  have dx := one x hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (nbr G A x).card by exact (show 0 < deg G A x by omega))
  obtain ⟨ya,xy⟩ := nbr_spec.mp hy
  refine ⟨y,ya,xy,fun ry => ?_⟩
  have k := (core_spec.mp (c.leaf_center (by omega) xa dx ya xy)).2
  have l := one y (nbr_spec.mpr ⟨ya,ry⟩)
  omega
end Rdx
end

/-! ## Drop -/

noncomputable section
open Finset
namespace Rdx.Drop
variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)

def pairs (A B : Finset V) (f : V → V → ℝ) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ nbr G B x, f x y

omit [DecidableEq V] in
lemma pairs_swap (A B : Finset V) (f : V → V → ℝ) :
    pairs G A B f = pairs G B A (fun y x => f x y) := by
  unfold pairs nbr
  simp_rw [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [G.adj_comm x y]

lemma pairs_erase (v : V) (hv : v ∈ S) (B : Finset V) (f : V → V → ℝ) :
    pairs G S B f = pairs G (S.erase v) B f + ∑ w ∈ nbr G B v, f v w := by
  exact (sum_erase_add S (fun x => ∑ w ∈ nbr G B x, f x w) hv).symm

lemma weight_nn (d : ℕ) : 0 ≤ wt d := by unfold wt; positivity

lemma weight_sq (d : ℕ) : wt d ^ 2 = (d:ℝ)⁻¹ := by
  rw [wt, inv_pow, Real.sq_sqrt (by positivity)]

lemma nbr_erase (x v : V) : nbr G (S.erase v) x = (nbr G S x).erase v := by
  ext y
  simp [nbr, and_assoc]

lemma nbr_self (x : V) : nbr G (S.erase x) x = nbr G S x := by
  rw [nbr_erase, erase_eq_of_notMem]
  simp [nbr]

def coeff (d : ℕ) : ℝ := 1 / (2 * ((d:ℝ) - 1))

lemma coeff_nn (d : ℕ) (hd : 0 < d) : 0 ≤ coeff d := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  unfold coeff
  exact div_nonneg zero_le_one (mul_nonneg (by norm_num) (sub_nonneg.mpr h))

def change (v u : V) := if G.Adj v u then coeff (deg G S u) else 0

omit [DecidableEq V] in
lemma change_nn (v : V) (hv : v ∈ S) (u : V) : 0 ≤ change G S v u := by
  unfold change
  split_ifs with h
  · exact coeff_nn _ (card_pos.mpr ⟨v, mem_filter.mpr ⟨hv,h.symm⟩⟩)
  exact le_rfl

lemma change_sq (v : V) (hv : v ∈ S) (u : V)
    (hu : 0 < deg G (S.erase v) u) :
    wt (deg G (S.erase v) u) ^ 2 =
    (1 + 2 * change G S v u) * wt (deg G S u) ^ 2 := by
  rw [weight_sq, weight_sq]
  unfold change
  split_ifs with h
  · have e : deg G S u = deg G (S.erase v) u + 1 := by
      unfold deg
      rw [nbr_erase]
      exact (card_erase_add_one (show v ∈ nbr G S u from mem_filter.mpr ⟨hv,h.symm⟩)).symm
    rw [e,coeff]
    push_cast
    have hu' : 0 < (deg G (S.erase v) u : ℝ) := by exact_mod_cast hu
    rw [add_sub_cancel_right]
    field_simp
  · have h' : v ∉ nbr G S u := by
      intro he
      exact h (mem_filter.mp he).2.symm
    simp [deg,nbr_erase,erase_eq_of_notMem h']

lemma price {a b a' b' c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ea : a' ^ 2 = (1 + 2 * c) * a ^ 2) (eb : b' ^ 2 = (1 + 2 * d) * b ^ 2) :
    a' * b' ≤ a * b + c * (a * b) + d * (b * a) := by
  apply (sq_le_sq₀ (mul_nonneg ha' hb') (by positivity)).mp
  rw [mul_pow,ea,eb]
  nlinarith only [sq_nonneg ((c-d)*a*b)]

def edge (u w : V) : ℝ := wt (deg G S u) * wt (deg G S w)

def loss (v : V) : ℝ := ∑ u ∈ nbr G S v, edge G S v u

def charge (v : V) : ℝ := ∑ u ∈ nbr G S v,
  coeff (deg G S u) * ∑ w ∈ (nbr G S u).erase v, edge G S u w

def lower (v : V) : ℝ := ∑ u ∈ nbr G S v, wt (deg G S u) *
  (wt (deg G S v) - (∑ w ∈ (nbr G S u).erase v, wt (deg G S w)) /
    (2 * ((deg G S u : ℝ) - 1)))

lemma loss_charge (v : V) : lower G S v = loss G S v - charge G S v := by
  rw [loss,charge,← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  unfold edge coeff
  rw [← mul_sum]
  ring

lemma erase_loss (v : V) (hv : v ∈ S) :
    pairs G S S (edge G S) = pairs G (S.erase v) (S.erase v) (edge G S) + 2 * loss G S v := by
  rw [pairs_erase G S v hv, pairs_swap G (S.erase v) S,
    pairs_erase G S v hv, nbr_self, pairs_swap G (S.erase v) (S.erase v)]
  have h : (∑ u ∈ nbr G S v, edge G S u v) = loss G S v :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [h,loss]
  ring

lemma charge_eq (v : V) :
    pairs G (S.erase v) (S.erase v) (fun u w => change G S v u * edge G S u w) =
      charge G S v := by
  unfold pairs charge
  simp_rw [nbr_erase, ← mul_sum]
  have ev : (S.erase v).filter (G.Adj v) = nbr G S v := nbr_self G S v
  rw [← ev, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : G.Adj v u <;> simp [change,h]

lemma new_edge_le (v : V) (hv : v ∈ S) (u : V) (hu : u ∈ S.erase v)
    (w : V) (hw : w ∈ nbr G (S.erase v) u) :
    edge G (S.erase v) u w ≤ edge G S u w + change G S v u * edge G S u w +
      change G S v w * edge G S w u := by
  have ha : 0 < deg G (S.erase v) u := card_pos.mpr ⟨w,hw⟩
  have hb : 0 < deg G (S.erase v) w :=
    card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,(mem_filter.mp hw).2.symm⟩⟩
  exact price (weight_nn _) (weight_nn _) (weight_nn _) (weight_nn _)
    (change_nn G S v hv u) (change_nn G S v hv w)
    (change_sq G S v hv u ha) (change_sq G S v hv w hb)

lemma fresh_price (v : V) (hv : v ∈ S) :
    pairs G (S.erase v) (S.erase v) (edge G (S.erase v)) ≤
    pairs G (S.erase v) (S.erase v) (edge G S) + 2 * charge G S v := by
  let T := S.erase v
  refine le_trans (b := pairs G T T (fun u w => edge G S u w +
     change G S v u * edge G S u w + change G S v w * edge G S w u)) ?_ ?_
  · exact sum_le_sum fun u hu => sum_le_sum fun w hw => new_edge_le G S v hv u hu w hw
  · have h : pairs G T T (fun u w => change G S v w * edge G S w u) = charge G S v := by
      rw [pairs_swap]
      exact charge_eq G S v
    have h' : pairs G T T (fun u w => change G S v u * edge G S u w) = charge G S v :=
      charge_eq G S v
    unfold pairs at h h' ⊢
    simp only [sum_add_distrib]
    rw [h,h']
    unfold T
    exact le_of_eq (by ring)

theorem single (v : V) (hv : v ∈ S) :
    lower G S v ≤ index G S - index G (S.erase v) := by
  change lower G S v ≤ pairs G S S (edge G S) / 2 -
    pairs G (S.erase v) (S.erase v) (edge G (S.erase v)) / 2
  rw [loss_charge,erase_loss G S v hv]
  linarith only [fresh_price G S v hv]

omit [DecidableEq V] in
lemma nbr_mono {A B : Finset V} (h : A ⊆ B) (x : V) :
    nbr G A x ⊆ nbr G B x := by
  exact fun _ hw => mem_filter.mpr ⟨h (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩

omit [DecidableEq V] in
lemma tip_only {v u x : V} (hv : v ∈ S) (hu : u ∈ tips G S v)
    (hx : x ∈ nbr G S u) : x = v := by
  obtain ⟨he,h1⟩ := mem_filter.mp hu
  have h : v ∈ nbr G S u := mem_filter.mpr ⟨hv,(mem_filter.mp he).2.symm⟩
  obtain ⟨w,hw⟩ := card_eq_one.mp (show (nbr G S u).card = 1 from h1)
  rw [hw,mem_singleton] at h hx
  exact hx.trans h.symm

lemma bundle_sub (v : V) : S \ bundle G S v ⊆ S.erase v := by
  intro x hx
  obtain ⟨h,hn⟩ := mem_sdiff.mp hx
  exact mem_erase.mpr ⟨fun he => hn (he.symm ▸ mem_insert_self _ _),h⟩

lemma nbr_bundle (v : V) (hv : v ∈ S) (x : V) (hx : x ∈ S.erase v) :
    nbr G (S \ bundle G S v) x = nbr G (S.erase v) x := by
  apply Subset.antisymm (nbr_mono G (bundle_sub G S v) x)
  intro w hw
  obtain ⟨hw',he⟩ := mem_filter.mp hw
  obtain ⟨hne,hws⟩ := mem_erase.mp hw'
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hws,fun hb => ?_⟩,he⟩
  have ht : w ∈ tips G S v := (mem_insert.mp hb).resolve_left hne
  exact (mem_erase.mp hx).1 (tip_only G S hv ht (mem_filter.mpr
    ⟨(mem_erase.mp hx).2, he.symm⟩))

lemma isolated (v : V) (hv : v ∈ S) (x : V) (hx : x ∈ S.erase v)
    (hn : x ∉ S \ bundle G S v) : nbr G (S.erase v) x = ∅ := by
  obtain ⟨hne,hxs⟩ := mem_erase.mp hx
  have hb : x ∈ bundle G S v := by
    by_contra h
    exact hn (mem_sdiff.mpr ⟨hxs,h⟩)
  have ht : x ∈ tips G S v := (mem_insert.mp hb).resolve_left hne
  apply eq_empty_of_forall_notMem
  intro w hw
  rw [nbr_erase] at hw
  exact (mem_erase.mp hw).1 (tip_only G S hv ht (mem_erase.mp hw).2)

theorem bundle_index (v : V) (hv : v ∈ S) :
    index G (S \ bundle G S v) = index G (S.erase v) := by
  unfold index
  congr 1
  refine Eq.trans ?_ (sum_subset (bundle_sub G S v) (fun x hx hn => ?_))
  · refine sum_congr rfl fun x hx => ?_
    have ht := bundle_sub G S v hx
    rw [nbr_bundle G S v hv x ht]
    refine sum_congr rfl fun y hy => ?_
    unfold deg
    rw [nbr_bundle G S v hv x ht, nbr_bundle G S v hv y (mem_filter.mp hy).1]
  · rw [isolated G S v hv x hx hn,sum_empty]

theorem bundle_lower (v : V) (hv : v ∈ S) :
    lower G S v ≤ index G S - index G (S \ bundle G S v) := by
  rw [bundle_index G S v hv]
  exact single G S v hv

end Rdx.Drop
end

/-! ## DropSum -/

noncomputable section
open Finset
namespace Rdx.Drop
variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (S A : Finset V)

def credit (u : V) := ∑ w ∈ nbr G A u, edge G S u w

def expense (u : V) : ℝ := ∑ v ∈ nbr G A u, coeff (deg G S u) *
   (∑ w ∈ (nbr G S u).erase v, edge G S u w)

lemma charge_sum :
    (∑ v ∈ A, charge G S v) = ∑ u ∈ S, expense G S A u :=
  pairs_swap G A S (fun v u => coeff (deg G S u) *
    (∑ w ∈ (nbr G S u).erase v, edge G S u w))

lemma expense_eval (hA : A ⊆ S) (u : V) : expense G S A u =
    coeff (deg G S u) * ((deg G A u : ℝ) * loss G S u - credit G S A u) := by
  unfold expense
  rw [← mul_sum]
  congr 1
  have hx : ∀ v ∈ nbr G A u, (∑ w ∈ (nbr G S u).erase v, edge G S u w) =
      loss G S u - edge G S u v :=
    fun v hv => sum_erase_eq_sub (nbr_mono G hA u hv)
  rw [sum_congr rfl hx, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rfl

omit [DecidableEq V] in
lemma edge_nn (u w : V) : 0 ≤ edge G S u w :=
  mul_nonneg (weight_nn _) (weight_nn _)

lemma expense_mono (hA : A ⊆ S) (u : V) : expense G S A u ≤ expense G S S u := by
  unfold expense
  refine sum_le_sum_of_subset_of_nonneg (nbr_mono G hA u) ?_
  intro v hv _
  exact mul_nonneg (coeff_nn _ (card_pos.mpr ⟨v,hv⟩))
    (sum_nonneg fun w _ => edge_nn G S u w)

lemma expense_half (hA : A ⊆ S) (u : V) (hu : 2 ≤ deg G S u) :
    expense G S A u ≤ loss G S u / 2 := by
  refine (expense_mono G S A hA u).trans ?_
  rw [expense_eval G S S (Subset.refl _) u]
  have h : (1:ℝ) < deg G S u := by exact_mod_cast hu
  have hp : (deg G S u : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
  change (1 / (2 * ((deg G S u : ℝ) - 1))) *
    ((deg G S u : ℝ) * loss G S u - loss G S u) ≤ loss G S u / 2
  apply le_of_eq
  field_simp

lemma expense_zero (u : V) (hu : ∀ v ∈ nbr G A u, deg G S u = 1) :
    expense G S A u = 0 := by
  refine sum_eq_zero fun v hv => ?_
  simp [hu v hv,coeff]

omit [DecidableEq V] in
lemma valid_sub (hA : A ⊆ core G S) : A ⊆ S :=
  fun _ h => (mem_filter.mp (hA h)).1

lemma total_price (hA : A ⊆ core G S) :
    (∑ u ∈ A, loss G S u) - (∑ u ∈ S, expense G S A u) ≤
      ∑ v ∈ A, (index G S - index G (S \ bundle G S v)) := by
  rw [← charge_sum,← sum_sub_distrib]
  refine sum_le_sum fun v hv => ?_
  rw [← loss_charge]
  exact bundle_lower G S v (valid_sub G S A hA hv)

lemma total_half (hA : A ⊆ core G S) :
    (∑ u ∈ A, expense G S A u) ≤ (∑ u ∈ A, loss G S u)/2 := by
  rw [sum_div]
  exact sum_le_sum fun u hu => expense_half G S A (valid_sub G S A hA) u
    (mem_filter.mp (hA hu)).2

lemma price_away (hA : A ⊆ core G S)
    (hclosed : ∀ x ∈ A, ∀ y ∈ nbr G S x, y ∈ A ∨ y ∈ tips G S x) :
    (∑ u ∈ A, loss G S u)/2 ≤
      ∑ v ∈ A, (index G S - index G (S \ bundle G S v)) := by
  have hz : ∀ u ∈ S, u ∉ A → expense G S A u = 0 := by
    intro u hu hn
    refine expense_zero G S A u fun v hv => ?_
    obtain ⟨hv',e⟩ := mem_filter.mp hv
    have hm : u ∈ nbr G S v := mem_filter.mpr ⟨hu,e.symm⟩
    exact (mem_filter.mp ((hclosed v hv' u hm).resolve_left hn)).2
  have ht := total_price G S A hA
  rw [← sum_subset (valid_sub G S A hA) hz] at ht
  linarith only [ht,total_half G S A hA]

lemma price_root (hA : A ⊆ core G S) (r : V) (hr : r ∈ S) (hra : r ∉ A)
    (hclosed : ∀ x ∈ A, ∀ y ∈ nbr G S x, y ∈ A ∨ y ∈ tips G S x ∨ y = r) :
    (∑ u ∈ A, loss G S u)/2 - expense G S A r ≤
      ∑ v ∈ A, (index G S - index G (S \ bundle G S v)) := by
  have hz : ∀ u ∈ S, u ∉ insert r A → expense G S A u = 0 := by
    intro u hu hn
    refine expense_zero G S A u fun v hv => ?_
    obtain ⟨hv',e⟩ := mem_filter.mp hv
    have hm : u ∈ nbr G S v := mem_filter.mpr ⟨hu,e.symm⟩
    rcases hclosed v hv' u hm with h|h|h
    · exact False.elim (hn (mem_insert_of_mem h))
    · exact (mem_filter.mp h).2
    · exact False.elim (hn (mem_insert.mpr (.inl h)))
  have ht := total_price G S A hA
  rw [← sum_subset (insert_subset hr (valid_sub G S A hA)) hz,sum_insert hra] at ht
  linarith only [ht,total_half G S A hA]

omit [DecidableEq V] in
lemma weight_le_one (d : ℕ) (hd : 0 < d) : wt d ≤ 1 := by
  have hp : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [wt]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hp)

def internal : ℝ := pairs G A A (edge G S) / 2

def leaves : ℝ := ∑ v ∈ A, ((tips G S v).card : ℝ) * wt (deg G S v)

lemma loss_ge (hA : A ⊆ core G S) (v : V) :
    credit G S A v + ((tips G S v).card : ℝ) * wt (deg G S v) ≤ loss G S v := by
  have hs : nbr G A v ∪ tips G S v ⊆ nbr G S v :=
    union_subset (nbr_mono G (valid_sub G S A hA) v) (filter_subset _ _)
  have hd : Disjoint (nbr G A v) (tips G S v) := by
    refine disjoint_left.mpr fun y hy hz => ?_
    have h1 : deg G S y = 1 := (mem_filter.mp hz).2
    have h2 : 2 ≤ deg G S y := (mem_filter.mp (hA (mem_filter.mp hy).1)).2
    omega
  have hl : (∑ w ∈ tips G S v, edge G S v w) =
      ((tips G S v).card : ℝ) * wt (deg G S v) := by
    calc
      _ = ∑ _ ∈ tips G S v, wt (deg G S v) := by
        refine sum_congr rfl fun w hw => ?_
        have h : deg G S w = 1 := (mem_filter.mp hw).2
        simp [edge,h,wt]
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  rw [credit,← hl,← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg hs fun w _ _ => edge_nn G S v w

lemma sum_loss_ge (B : Finset V) (hB : B ⊆ core G S) :
    pairs G A B (edge G S) + leaves G S A ≤ ∑ v ∈ A, loss G S v := by
  change (∑ v ∈ A, credit G S B v) + _ ≤ _
  rw [leaves,← sum_add_distrib]
  exact sum_le_sum fun v _ => loss_ge G S B hB v

lemma pairs_insert (r : V) (hr : r ∉ A) :
    pairs G A (insert r A) (edge G S) = credit G S A r + pairs G A A (edge G S) := by
  have hs : (fun u v => edge G S v u) = edge G S :=
    funext fun _ => funext fun _ => mul_comm _ _
  rw [pairs_swap,hs]
  exact sum_insert hr

def deficit (r : V) : ℝ := ∑ v ∈ nbr G A r, (1 - wt (deg G S v))

def rootCoeff (r : V) : ℝ :=
  ((deg G S r : ℝ) - deg G A r) * wt (deg G S r) / (2 * ((deg G S r : ℝ) - 1))

omit [DecidableEq V] in
lemma credit_eq (r : V) :
    credit G S A r = wt (deg G S r) * ((deg G A r : ℝ) - deficit G S A r) := by
  unfold credit edge deficit deg
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sub_sub_cancel]

omit [DecidableEq V] in
lemma def_mono (hA : A ⊆ S) (r : V) (hr : r ∈ S) :
    deficit G S A r ≤ deficit G S S r := by
  unfold deficit
  refine sum_le_sum_of_subset_of_nonneg (nbr_mono G hA r) ?_
  intro x hx _
  have hm : r ∈ nbr G S x := mem_filter.mpr ⟨hr,(mem_filter.mp hx).2.symm⟩
  exact sub_nonneg.mpr (weight_le_one _ (card_pos.mpr ⟨r,hm⟩))

lemma root_charge (hA : A ⊆ S) (r : V) (hr : r ∈ core G S) :
    expense G S A r ≤ credit G S A r / 2 + rootCoeff G S A r * deficit G S A r := by
  have hd : 2 ≤ deg G S r := (mem_filter.mp hr).2
  have hp : (1:ℝ) < deg G S r := by exact_mod_cast hd
  have h1 := def_mono G S A hA r (mem_filter.mp hr).1
  have h2 : loss G S r ≤ wt (deg G S r) * ((deg G S r : ℝ) - deficit G S A r) := by
    rw [show loss G S r = credit G S S r from rfl,credit_eq]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left h1 _) (weight_nn _)
  rw [expense_eval G S A hA r,credit_eq]
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (deg G A r))) _)
    (coeff_nn _ (by omega))) ?_
  · unfold coeff rootCoeff
    apply le_of_eq
    have hh : (deg G S r : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp)
    field_simp
    ring

theorem sum_unrooted (hA : A ⊆ core G S)
    (hclosed : ∀ x ∈ A, ∀ y ∈ nbr G S x, y ∈ A ∨ y ∈ tips G S x) :
    internal G S A + leaves G S A / 2 ≤
      ∑ v ∈ A, (index G S - index G (S \ bundle G S v)) := by
  unfold internal
  linarith only [sum_loss_ge G S A A hA, price_away G S A hA hclosed]

theorem sum_rooted (hA : A ⊆ core G S) (r : V) (hr : r ∈ core G S) (hra : r ∉ A)
    (hclosed : ∀ x ∈ A, ∀ y ∈ nbr G S x, y ∈ A ∨ y ∈ tips G S x ∨ y = r) :
    internal G S A + leaves G S A / 2 - rootCoeff G S A r * deficit G S A r ≤
      ∑ v ∈ A, (index G S - index G (S \ bundle G S v)) := by
  have hl := sum_loss_ge G S A (insert r A) (insert_subset hr hA)
  rw [pairs_insert G S A r hra] at hl
  unfold internal
  linarith only [hl,price_root G S A hA r (mem_filter.mp hr).1 hra hclosed,
    root_charge G S A (valid_sub G S A hA) r hr]

end Rdx.Drop
end

/-! ## DropStrip -/

noncomputable section
open Finset
namespace Rdx.Drop
variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (S A B : Finset V)

lemma weight_anti {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) : wt m ≤ wt n := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  have h' : (n:ℝ) ≤ m := by exact_mod_cast hm
  simpa only [wt,one_div] using one_div_le_one_div_of_le (Real.sqrt_pos.mpr h) (Real.sqrt_le_sqrt h')

lemma strip_numeric (k l : ℕ) (hk : 2 ≤ k) :
    (wt k - wt (k+l)) * wt 2 * k ≤ wt 8 * ((l:ℝ) * wt (k+l)) := by
  have hq : wt 2 = 2 * wt 8 := by
    apply le_antisymm
    · apply (sq_le_sq₀ (weight_nn _) (mul_nonneg (by norm_num) (weight_nn _))).mp
      rw [mul_pow, weight_sq, weight_sq]
      norm_num
    · exact (sq_le_sq₀ (mul_nonneg (by norm_num) (weight_nn _)) (weight_nn _)).mp (by
        rw [mul_pow, weight_sq, weight_sq]
        norm_num)
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h : 2 * (k:ℝ) * wt k ≤ (2 * k + (l:ℝ)) * wt (k+l) := by
    have hn := weight_nn k
    have hd := weight_nn (k+l)
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow (2*(k:ℝ)+(l:ℝ)), weight_sq, weight_sq]
    push_cast
    have hkl : 0 < (k:ℝ) + l := by positivity
    field_simp
    nlinarith only [sq_nonneg (l:ℝ)]
  rw [hq]
  nlinarith only [mul_le_mul_of_nonneg_left h (weight_nn 8)]

def saving (v : V) := wt (deg G B v) - wt (deg G S v)

omit [DecidableEq V] in
lemma saving_nn (hB : B ⊆ S) (v : V) (hv : 2 ≤ deg G B v) :
    0 ≤ saving G S B v :=
  sub_nonneg.mpr (weight_anti (by omega) (card_le_card (nbr_mono G hB v)))

omit [DecidableEq V] in
lemma strip_edge (hB : B ⊆ S) (v w : V) (hv : 2 ≤ deg G B v) (hw : 2 ≤ deg G B w) :
    edge G B v w - edge G S v w ≤
    saving G S B v * wt 2 + saving G S B w * wt 2 := by
  have h1 := mul_le_mul_of_nonneg_left (weight_anti (by decide : 0 < 2) hw)
    (saving_nn G S B hB v hv)
  have hl := (weight_anti (by omega : 0 < deg G B v)
    (show deg G B v ≤ deg G S v from card_le_card (nbr_mono G hB v))).trans
    (weight_anti (by decide : 0 < 2) hv)
  have h2 := mul_le_mul_of_nonneg_left hl (saving_nn G S B hB w hw)
  unfold edge
  unfold saving at *
  linarith only [h1,h2]

def stripCost (C : Finset V) :=
  ∑ v ∈ A, saving G S B v * wt 2 * deg G C v

omit [DecidableEq V] in
lemma strip_internal (hB : B ⊆ S) (hk : ∀ v ∈ A, 2 ≤ deg G B v) :
    internal G B A - internal G S A ≤ stripCost G S A B A := by
  have h1 : pairs G A A (fun v _ => saving G S B v * wt 2) = stripCost G S A B A := by
    unfold pairs stripCost
    refine sum_congr rfl fun v _ => ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    rfl
  have h2 : pairs G A A (fun _ w => saving G S B w * wt 2) = stripCost G S A B A := by
    rw [pairs_swap]
    exact h1
  have h3 : pairs G A A (edge G B) - pairs G A A (edge G S) ≤
      pairs G A A (fun v _ => saving G S B v * wt 2) +
      pairs G A A (fun _ w => saving G S B w * wt 2) := by
    unfold pairs
    rw [← sum_sub_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro v hv
    rw [← sum_sub_distrib,← sum_add_distrib]
    exact sum_le_sum fun w hw =>
      strip_edge G S B hB v w (hk v hv) (hk w (mem_filter.mp hw).1)
  rw [h1,h2] at h3
  unfold internal
  linarith only [h3]

omit [DecidableEq V] in
lemma strip_le (hk : ∀ v ∈ A, 2 ≤ deg G B v)
    (he : ∀ v ∈ A, deg G S v = deg G B v + (tips G S v).card) :
    stripCost G S A B B ≤ wt 8 * leaves G S A := by
  unfold stripCost leaves saving
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [he v hv]
  exact strip_numeric _ _ (hk v hv)

omit [DecidableEq V] in
theorem unroot_strip (hA : A ⊆ S) (hk : ∀ v ∈ A, 2 ≤ deg G A v)
    (he : ∀ v ∈ A, deg G S v = deg G A v + (tips G S v).card) :
    index G A - internal G S A ≤ wt 8 * leaves G S A :=
  (strip_internal G S A A hA hk).trans (strip_le G S A A hk he)

lemma deg_insert (r : V) (hr : r ∉ A) (v : V) :
    (deg G (insert r A) v : ℝ) = deg G A v + if G.Adj r v then (1:ℝ) else 0 := by
  unfold deg nbr
  by_cases h : G.Adj r v
  · have hn : r ∉ A.filter (G.Adj v) := by simp [hr]
    rw [if_pos h,filter_insert,if_pos h.symm,card_insert_of_notMem hn]
    push_cast
    rfl
  · rw [if_neg h,filter_insert,if_neg (mt SimpleGraph.Adj.symm h),add_zero]

omit [DecidableEq V] in
lemma rootCoeff_bounds (hA : A ⊆ S) (r : V) (hr : r ∈ core G S) :
    0 ≤ rootCoeff G S A r ∧ rootCoeff G S A r ≤ wt 2 := by
  have hd : 2 ≤ deg G S r := (mem_filter.mp hr).2
  have hd' : (2:ℝ) ≤ deg G S r := by exact_mod_cast hd
  have hd1 : 0 < 2 * ((deg G S r : ℝ) - 1) := by linarith
  have h : (deg G A r : ℝ) ≤ deg G S r := by
    exact_mod_cast (show deg G A r ≤ deg G S r from card_le_card (nbr_mono G hA r))
  unfold rootCoeff
  constructor
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr h) (weight_nn _)) hd1.le
  · refine le_trans ?_ (weight_anti (by decide) hd)
    rw [div_le_iff₀ hd1,mul_comm (wt _)]
    apply mul_le_mul_of_nonneg_right _ (weight_nn _)
    linarith only [hd',Nat.cast_nonneg (α:=ℝ) (deg G A r)]

lemma strip_extra (hA : A ⊆ S) (r : V) (hr : r ∈ core G S) (hne : r ∉ A)
    (hk : ∀ v ∈ A, 2 ≤ deg G (insert r A) v) :
    rootCoeff G S A r * (deficit G S A r - deficit G (insert r A) A r) ≤
      stripCost G S A (insert r A) (insert r A) - stripCost G S A (insert r A) A := by
  have hB : insert r A ⊆ S := insert_subset (mem_filter.mp hr).1 hA
  unfold stripCost deficit
  rw [← sum_sub_distrib,← sum_sub_distrib]
  rw [mul_sum,nbr, sum_filter]
  refine sum_le_sum fun v hv => ?_
  rw [deg_insert G A r hne]
  split_ifs with h
  · have hh := mul_le_mul_of_nonneg_right (rootCoeff_bounds G S A hA r hr).2
      (saving_nn G S (insert r A) hB v (hk v hv))
    unfold saving at *
    linarith only [hh]
  · simp

theorem rooted_strip (hA : A ⊆ S) (r : V) (hr : r ∈ core G S) (hne : r ∉ A)
    (hk : ∀ v ∈ A, 2 ≤ deg G (insert r A) v)
    (he : ∀ v ∈ A, deg G S v = deg G (insert r A) v + (tips G S v).card) :
    internal G (insert r A) A - internal G S A +
      rootCoeff G S A r * (deficit G S A r - deficit G (insert r A) A r) ≤
    wt 8 * leaves G S A := by
  have hB : insert r A ⊆ S := insert_subset (mem_filter.mp hr).1 hA
  linarith only [strip_extra G S A hA r hr hne hk,
    strip_internal G S A (insert r A) hB hk, strip_le G S A (insert r A) hk he]

lemma deg_cover (hB : B ⊆ core G S) (x : V)
    (hx : ∀ y ∈ nbr G S x, y ∈ B ∨ y ∈ tips G S x) :
    deg G S x = deg G B x + (tips G S x).card := by
  have hs : B ⊆ S := valid_sub G S B hB
  have hd : Disjoint (nbr G B x) (tips G S x) := by
    refine disjoint_left.mpr fun y hy hz => ?_
    have h1 : deg G S y = 1 := (mem_filter.mp hz).2
    have h2 : 2 ≤ deg G S y := (mem_filter.mp (hB (mem_filter.mp hy).1)).2
    omega
  have he : nbr G S x = nbr G B x ∪ tips G S x := by
    refine Subset.antisymm ?_ (union_subset (nbr_mono G hs x) (filter_subset _ _))
    intro y hy
    exact mem_union.mpr ((hx y hy).imp_left (fun h => mem_filter.mpr ⟨h,(mem_filter.mp hy).2⟩))
  unfold deg
  rw [he,card_union_of_disjoint hd]

theorem stripped (hA : A ⊆ core G S)
    (hclosed : ∀ x ∈ A, ∀ y ∈ nbr G S x, y ∈ A ∨ y ∈ tips G S x)
    (hk : ∀ v ∈ A, 2 ≤ deg G A v) :
    index G A + (1/2 - wt 8) * leaves G S A ≤
      ∑ v ∈ A, (index G S - index G (S \ bundle G S v)) := by
  have he := fun x hx => deg_cover G S A hA x (hclosed x hx)
  linarith only [unroot_strip G S A (valid_sub G S A hA) hk he,
    sum_unrooted G S A hA hclosed]

theorem stripped_root (hA : A ⊆ core G S) (r : V) (hr : r ∈ core G S) (hne : r ∉ A)
    (hclosed : ∀ x ∈ A, ∀ y ∈ nbr G S x, y ∈ A ∨ y ∈ tips G S x ∨ y = r)
    (hk : ∀ v ∈ A, 2 ≤ deg G (insert r A) v) :
    internal G (insert r A) A + (1/2 - wt 8) * leaves G S A -
      rootCoeff G S A r * deficit G (insert r A) A r ≤
      ∑ v ∈ A, (index G S - index G (S \ bundle G S v)) := by
  have he : ∀ x ∈ A, deg G S x = deg G (insert r A) x + (tips G S x).card := by
    intro x hx
    refine deg_cover G S (insert r A) (insert_subset hr hA) x fun y hy => ?_
    rcases hclosed x hx y hy with h|h|h
    · exact .inl (mem_insert.mpr (.inr h))
    · exact .inr h
    · exact .inl (mem_insert.mpr (.inl h))
  linarith only [rooted_strip G S A (valid_sub G S A hA) r hr hne hk he,
    sum_rooted G S A hA r hr hne hclosed]

end Rdx.Drop
end

/-! ## DropChord -/

noncomputable section
open Finset
namespace Rdx.Drop

def scale (D : ℕ) : ℝ := Real.sqrt (2*(D:ℝ)) / ((D:ℝ)+2)

lemma chord (k j D : ℕ) (hk : 2 ≤ k) (hj : 2 ≤ j) (hK : k ≤ D) (hJ : j ≤ D) :
    scale D * ((k:ℝ)⁻¹ + (j:ℝ)⁻¹) ≤ wt k * wt j := by
  have ka : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ja : (2:ℝ) ≤ j := by exact_mod_cast hj
  have kb : (k:ℝ) ≤ D := by exact_mod_cast hK
  have jb : (j:ℝ) ≤ D := by exact_mod_cast hJ
  have kp : (0:ℝ) < k := by linarith
  have jp : (0:ℝ) < j := by linarith
  have t : 0 ≤ ((D:ℝ) * j - 2 * k) * ((D:ℝ) * k - 2 * j) :=
    mul_nonneg (by nlinarith) (by nlinarith)
  change scale D * _ ≤ _
  unfold scale
  apply (sq_le_sq₀ (by positivity) (mul_nonneg (weight_nn k) (weight_nn j))).mp
  rw [mul_pow,div_pow,Real.sq_sqrt (by positivity),mul_pow (wt k),weight_sq,weight_sq]
  field_simp
  nlinarith only [t]

variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (S A B : Finset V)

def degreeCredit (v : V) : ℝ := (deg G A v : ℝ) * (deg G B v : ℝ)⁻¹

omit [DecidableEq V] in
lemma credit_sum :
    pairs G A A (fun v _ => (deg G B v : ℝ)⁻¹) = ∑ v ∈ A, degreeCredit G A B v := by
  unfold pairs degreeCredit deg
  simp only [sum_const,nsmul_eq_mul]

omit [DecidableEq V] in
lemma chord_sum (D : ℕ) (hk : ∀ v ∈ A, 2 ≤ deg G B v)
    (hD : ∀ v ∈ A, deg G B v ≤ D) :
    scale D * (∑ v ∈ A, degreeCredit G A B v) ≤ internal G B A := by
  have h : scale D * (pairs G A A (fun v _ => (deg G B v : ℝ)⁻¹) +
      pairs G A A (fun _ w => (deg G B w : ℝ)⁻¹)) ≤ pairs G A A (edge G B) := by
    unfold pairs
    rw [← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro v hv
    rw [← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro w hw
    have hw' : w ∈ A := (mem_filter.mp hw).1
    exact chord _ _ _ (hk v hv) (hk w hw') (hD v hv) (hD w hw')
  rw [pairs_swap G A A (fun _ w => (deg G B w : ℝ)⁻¹),credit_sum] at h
  unfold internal
  linarith only [h]

omit [DecidableEq V] in
theorem chord_index (D : ℕ) (hk : ∀ v ∈ A, 2 ≤ deg G A v)
    (hD : ∀ v ∈ A, deg G A v ≤ D) : scale D * A.card ≤ index G A := by
  have h : (∑ v ∈ A, degreeCredit G A A v) = (A.card : ℝ) := by
    have h1 : ∀ v ∈ A, degreeCredit G A A v = 1 := by
      intro v hv
      have h0 : (deg G A v : ℝ) ≠ 0 := by
        exact_mod_cast (by have := hk v hv; omega : deg G A v ≠ 0)
      exact mul_inv_cancel₀ h0
    rw [sum_congr rfl h1,sum_const,nsmul_eq_mul,mul_one]
  have hx := chord_sum G A A D hk hD
  rw [h] at hx
  exact hx

lemma root_degree (r : V) (hr : r ∉ A) (hk : ∀ v ∈ A, 2 ≤ deg G (insert r A) v) :
    (A.card : ℝ) - (deg G A r : ℝ)/2 ≤ ∑ v ∈ A, degreeCredit G A (insert r A) v := by
  have hm : (A.card : ℝ) - (deg G A r : ℝ)/2 =
      ∑ v ∈ A, (1 - if G.Adj r v then (1:ℝ)/2 else 0) := by
    rw [sum_sub_distrib, ← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one, deg,nbr]
    ring
  rw [hm]
  refine sum_le_sum fun v hv => ?_
  have hp : (2:ℝ) ≤ deg G (insert r A) v := by exact_mod_cast hk v hv
  have hp' : (0:ℝ) < deg G (insert r A) v := by linarith
  unfold degreeCredit
  rw [← div_eq_mul_inv,le_div_iff₀ hp',deg_insert G A r hr v]
  rw [deg_insert G A r hr v] at hp
  split_ifs at * <;> linarith only [hp]

lemma scale_nn (D : ℕ) : 0 ≤ scale D := by unfold scale; positivity

lemma strip_nn : 0 ≤ (1:ℝ)/2 - wt 8 := by
  apply sub_nonneg.mpr
  apply (sq_le_sq₀ (weight_nn _) (by norm_num)).mp
  rw [weight_sq]
  norm_num

omit [DecidableEq V] in
lemma deg_le_cap (v : V) (hv : v ∈ B) :
    deg G B v ≤ B.card - 1 := by
  have h : nbr G B v ⊂ B := by
    refine ⟨filter_subset _ _,fun he => ?_⟩
    exact (mem_filter.mp (he hv)).2.ne rfl
  have hh : deg G B v < B.card := card_lt_card h
  omega

lemma inserts_cap (r : V) (hr : r ∉ A) (v : V) (hv : v ∈ A) :
    deg G (insert r A) v ≤ A.card := by
  have h := deg_le_cap G (insert r A) v (mem_insert_of_mem hv)
  rwa [card_insert_of_notMem hr,Nat.add_sub_cancel] at h

def tipCount := ∑ v ∈ A, (tips G S v).card

omit [DecidableEq V] in
lemma leaves_bound (D : ℕ) (hp : ∀ v ∈ A, 2 ≤ deg G S v)
    (hD : ∀ v ∈ A, deg G S v ≤ D + (tips G S v).card) :
    (tipCount G S A : ℝ) * wt (D + tipCount G S A) ≤ leaves G S A := by
  unfold leaves tipCount
  rw [Nat.cast_sum,sum_mul]
  refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (by positivity)
  have ht : (tips G S v).card ≤ ∑ u ∈ A, (tips G S u).card :=
    single_le_sum (f := fun u => (tips G S u).card) (fun _ _ => Nat.zero_le _) hv
  exact weight_anti (by have := hp v hv; omega)
    ((hD v hv).trans (Nat.add_le_add_left ht D))

lemma coeff_numeric (D h : ℕ) (hh : 2 ≤ h) (hD : h ≤ D) :
    ((D:ℝ) - h) * wt D / (2 * ((D:ℝ) - 1)) ≤ wt (27 * (h-1)) := by
  have hd : (h:ℝ) ≤ D := by exact_mod_cast hD
  have hh' : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hp : (0:ℝ) < D := by linarith
  have hq : 0 < (h:ℝ) - 1 := by linarith
  have he : 0 < (D:ℝ) - 1 := by linarith
  have h0 := weight_nn D
  have h1 := sub_nonneg.mpr hd
  have ht : 0 ≤ (((D:ℝ)-1) - 3*((h:ℝ)-1))^2 * (4*((D:ℝ)-1) - 3*((h:ℝ)-1)) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  apply (sq_le_sq₀ (by positivity) (weight_nn _)).mp
  rw [div_pow,mul_pow,weight_sq,weight_sq,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ h)]
  norm_num
  field_simp
  nlinarith only [ht,sq_nonneg ((D:ℝ)-1)]

lemma root_term (hA : A ⊆ S) (r : V) (_hr : r ∈ core G S) (hne : r ∉ A)
    (hk : ∀ v ∈ A, 2 ≤ deg G (insert r A) v) (hh : 2 ≤ deg G A r) :
    rootCoeff G S A r * deficit G (insert r A) A r ≤
      wt (27 * (deg G A r-1)) * ((deg G A r:ℝ) * (1-wt A.card)) := by
  have hd : deg G A r ≤ deg G S r := card_le_card (nbr_mono G hA r)
  have h1 : 0 ≤ deficit G (insert r A) A r := by
    refine sum_nonneg fun v hv => sub_nonneg.mpr (weight_le_one _ ?_)
    have := hk v (mem_filter.mp hv).1
    omega
  refine mul_le_mul (coeff_numeric _ _ hh hd) ?_ h1 (weight_nn _)
  have h2 : (deg G A r:ℝ) * (1-wt A.card) =
      ∑ _ ∈ nbr G A r, (1-wt A.card) := by
    rw [sum_const,nsmul_eq_mul]
    rfl
  rw [h2]
  refine sum_le_sum fun v hv => sub_le_sub_left ?_ _
  have hm : v ∈ A := (mem_filter.mp hv).1
  exact weight_anti (by have := hk v hm; omega) (inserts_cap G A r hne v hm)

def unrootBound (m D L : ℕ) : ℝ :=
  scale D * m + (1/2 - wt 8) * ((L:ℝ) * wt (D + L))

def rootBound (s h L : ℕ) : ℝ :=
  scale s * ((s:ℝ) - (h:ℝ)/2) + (1/2 - wt 8) * ((L:ℝ) * wt (s + L)) -
    wt (27 * (h-1)) * ((h:ℝ) * (1-wt s))

theorem unrooted (hA : A ⊆ core G S)
    (hclosed : ∀ x ∈ A, ∀ y ∈ nbr G S x, y ∈ A ∨ y ∈ tips G S x)
    (hk : ∀ v ∈ A, 2 ≤ deg G A v) (D : ℕ) (hD : ∀ v ∈ A, deg G A v ≤ D) :
    unrootBound A.card D (tipCount G S A) ≤
      ∑ v ∈ A, (index G S - index G (S \ bundle G S v)) := by
  have h1 : ∀ v ∈ A, deg G S v ≤ D + (tips G S v).card := by
    intro v hv
    rw [deg_cover G S A hA v (hclosed v hv)]
    exact Nat.add_le_add_right (hD v hv) _
  have hl := leaves_bound G S A D (fun _ hv => (mem_filter.mp (hA hv)).2) h1
  exact (add_le_add (chord_index G A D hk hD) (mul_le_mul_of_nonneg_left hl strip_nn)).trans
    (stripped G S A hA hclosed hk)

theorem rooted (hA : A ⊆ core G S) (r : V) (hr : r ∈ core G S) (hne : r ∉ A)
    (hclosed : ∀ x ∈ A, ∀ y ∈ nbr G S x, y ∈ A ∨ y ∈ tips G S x ∨ y = r)
    (hk : ∀ v ∈ A, 2 ≤ deg G (insert r A) v) (hh : 2 ≤ deg G A r) :
    rootBound A.card (deg G A r) (tipCount G S A) ≤
      ∑ v ∈ A, (index G S - index G (S \ bundle G S v)) := by
  have he : ∀ v ∈ A, deg G S v ≤ A.card + (tips G S v).card := by
    intro v hv
    refine le_trans ?_ (Nat.add_le_add_right (inserts_cap G A r hne v hv) _)
    apply le_of_eq
    refine deg_cover G S (insert r A) (insert_subset hr hA) v fun y hy => ?_
    rcases hclosed v hv y hy with h|h|h
    · exact .inl (mem_insert.mpr (.inr h))
    · exact .inr h
    · exact .inl (mem_insert.mpr (.inl h))
  have hl := leaves_bound G S A _ (fun _ hv => (mem_filter.mp (hA hv)).2) he
  have hq := (mul_le_mul_of_nonneg_left (root_degree G A r hne hk) (scale_nn A.card)).trans
    (chord_sum G A (insert r A) A.card hk (inserts_cap G A r hne))
  exact (sub_le_sub (add_le_add hq (mul_le_mul_of_nonneg_left hl strip_nn))
    (root_term G S A (valid_sub G S A hA) r hr hne hk hh)).trans
    (stripped_root G S A hA r hr hne hclosed hk)

end Rdx.Drop
end

/-! ## DropExact -/

noncomputable section
open Finset
namespace Rdx.Drop

lemma scale_tBase (s : ℕ) : scale s = tBase s := by
  unfold scale tBase wt
  push_cast
  by_cases h : s = 0
  · simp [h]
  have hp : 0 < (s:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hx : 0 < (2:ℝ) * s := by positivity
  have hy := Real.sqrt_pos.mpr hx
  congr 1
  rw [← div_eq_mul_inv,eq_div_iff hy.ne',← sq]
  exact Real.sq_sqrt hx.le

variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (S A : Finset V)

lemma root_deg_exact (r : V) (hr : r ∉ A) (hk : ∀ v ∈ A, 2 ≤ deg G (insert r A) v) :
    (A.card : ℝ) - (∑ v ∈ nbr G A r, 1 / (deg G (insert r A) v : ℝ)) =
    ∑ v ∈ A, degreeCredit G A (insert r A) v := by
  have hm : (A.card:ℝ) = ∑ _ ∈ A, (1:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one]
  rw [hm,nbr,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun v hv => ?_
  have h : (2:ℝ) ≤ deg G (insert r A) v := by exact_mod_cast hk v hv
  have hp : (0:ℝ) < deg G (insert r A) v := by linarith
  have hd := deg_insert G A r hr v
  unfold degreeCredit
  rw [← div_eq_mul_inv,eq_div_iff hp.ne']
  split_ifs at hd ⊢ <;> field_simp <;> linarith only [hd]

lemma root_precise (hA : A ⊆ core G S) (r : V) (hr : r ∈ core G S) (hne : r ∉ A)
    (hclosed : ∀ x ∈ A, ∀ y ∈ nbr G S x, y ∈ A ∨ y ∈ tips G S x ∨ y = r)
    (hk : ∀ v ∈ A, 2 ≤ deg G (insert r A) v) (hh : 2 ≤ deg G A r) :
    tBase A.card * ((A.card:ℝ) - ∑ v ∈ nbr G A r, 1/(deg G (insert r A) v : ℝ)) -
    wt (27*(deg G A r-1)) * deficit G (insert r A) A r +
    (1/2 - wt 8) * tipCount G S A * wt (A.card + tipCount G S A) ≤
      ∑ v ∈ A, (index G S - index G (S \ bundle G S v)) := by
  have he : ∀ v ∈ A, deg G S v ≤ A.card + (tips G S v).card := by
    intro v hv
    refine le_trans ?_ (Nat.add_le_add_right (inserts_cap G A r hne v hv) _)
    apply le_of_eq
    refine deg_cover G S (insert r A) (insert_subset hr hA) v fun y hy => ?_
    rcases hclosed v hv y hy with h|h|h
    · exact .inl (mem_insert.mpr (.inr h))
    · exact .inr h
    · exact .inl (mem_insert.mpr (.inl h))
  have hl := leaves_bound G S A _ (fun _ hv => (mem_filter.mp (hA hv)).2) he
  have hd : deg G A r ≤ deg G S r :=
    card_le_card (nbr_mono G (valid_sub G S A hA) r)
  have h1 : 0 ≤ deficit G (insert r A) A r := by
    refine sum_nonneg fun v hv => sub_nonneg.mpr (weight_le_one _ ?_)
    have := hk v (mem_filter.mp hv).1
    omega
  have hc := mul_le_mul_of_nonneg_right (coeff_numeric _ _ hh hd) h1
  change rootCoeff G S A r * _ ≤ _ at hc
  rw [← scale_tBase,root_deg_exact G A r hne hk]
  linarith only [hc,chord_sum G A (insert r A) A.card hk (inserts_cap G A r hne),
    mul_le_mul_of_nonneg_left hl strip_nn,stripped_root G S A hA r hr hne hclosed hk]

lemma insert_degree_sum (r : V) (hr : r ∉ A) :
    ∑ v ∈ insert r A, deg G (insert r A) v =
    (∑ v ∈ A, deg G A v) + 2 * deg G A r := by
  have hd : deg G (insert r A) r = deg G A r := by
    unfold deg nbr
    rw [filter_insert,if_neg (G.loopless.irrefl r)]
  have h : ∀ v ∈ A, deg G (insert r A) v =
      deg G A v + if G.Adj r v then 1 else 0 := by
    intro v _
    have h' := deg_insert G A r hr v
    split_ifs at h' ⊢ <;> exact_mod_cast h'
  rw [sum_insert hr,hd,sum_congr rfl h,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one]
  change deg G A r + ((∑ v ∈ A, deg G A v) + deg G A r) = _
  ring

lemma connected_degree_sum (hc : Cnx G A) :
    2 * (A.card - 1) ≤ ∑ v ∈ A, deg G A v := by
  have step : ∀ k : ℕ, k ≤ A.card → ∃ T : Finset V, T ⊆ A ∧ T.card = k ∧
      2 * (k - 1) ≤ ∑ v ∈ T, deg G T v := by
    intro k
    induction k with
    | zero => intro _; exact ⟨∅,empty_subset _,rfl,by simp⟩
    | succ k ih =>
      intro hk
      by_cases h0 : k = 0
      · obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < A.card)
        exact ⟨{v},singleton_subset_iff.mpr hv,by simp [h0],by simp [h0]⟩
      obtain ⟨T,hT,ht,h⟩ := ih (by omega)
      obtain ⟨x,hx,y,hy,hn,e⟩ := hc T hT (card_pos.mp (by omega)) (fun he => by
        rw [he] at ht
        omega)
      have hd : 0 < deg G T y := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,e.symm⟩⟩
      refine ⟨insert y T,insert_subset hy hT,by rw [card_insert_of_notMem hn,ht],?_⟩
      rw [insert_degree_sum G T y hn]
      omega
  obtain ⟨T,hT,ht,h⟩ := step _ le_rfl
  rwa [eq_of_subset_of_card_le hT ht.ge] at h

lemma root_full (r : V) (hr : r ∉ A) (hc : Cnx G A)
    (h5 : A.card = 5) (hR : (nbr G A r).card = 5) :
    13 ≤ ∑ v ∈ nbr G A r, deg G (insert r A) v := by
  have hn : nbr G A r = A :=
    eq_of_subset_of_card_le (show nbr G A r ⊆ A from filter_subset _ _) (by omega)
  have h := connected_degree_sum G A hc
  have hd := insert_degree_sum G A r hr
  have hh : deg G (insert r A) r = deg G A r := by
    unfold deg nbr
    rw [filter_insert,if_neg (G.loopless.irrefl r)]
  change deg G A r = 5 at hR
  rw [sum_insert hr,hh] at hd
  rw [hn]
  omega

end Rdx.Drop
end

/-! ## TerminalGain -/

namespace Rdx
noncomputable section
def tGainQ (s h b:ℕ) : ℚ :=
  if s=5 ∧ h=5 then ((b:ℚ)-2)/30 else
  if s=5 ∧ h=4 ∧ 3≤b then 3/50 else 0

def tGain (s h b:ℕ) : ℝ :=
  if s=5 ∧ h=5 then ((b:ℝ)-2)/30 else
  if s=5 ∧ h=4 ∧ 3≤b then 3/50 else 0

set_option maxHeartbeats 2000000 in
theorem tGain_numeric : ∀ i j k: Fin 8, 5 ≤ i.val → 2 ≤ j.val → j.val ≤ i.val →
    3 ≤ k.val → k.val ≤ i.val →
    tGainQ i.val j.val k.val +
      thi (27*(j.val-1))*(thi 2 - tlo k.val) ≤
      tBaseQ i.val * (1/2-1/k.val) := by
  decide +kernel

lemma tGain_cast (s h b:ℕ) : (tGainQ s h b:ℝ) = tGain s h b := by
  unfold tGainQ tGain
  split_ifs <;> push_cast <;> rfl

theorem tGain_bound {s h b:ℕ} (hs:5 ≤ s) (hh:2≤h) (hhs:h ≤ s)
    (hb:2≤b) (hb' : b ≤ s) :
    tBase s * (1/(b:ℝ)) + wt (27*(h-1))*(1-wt b) + tGain s h b ≤
    tBase s/2 + wt (27*(h-1))*(1-wt (tPenalty s)) := by
  have ht : 0 ≤ tBase s := by
    have hv := twt_pos (n:=2*s) (by omega)
    unfold tBase
    positivity
  have hu := twt_pos (n:=27*(h-1)) (by omega)
  have hbr : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 1/(b:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hbr
  by_cases hS : s ≤ 7
  · rw [show tPenalty s = 2 by simp [tPenalty,hS]]
    by_cases hB : b=2
    · subst b
      have hz : tGain s h 2=0 := by simp [tGain]
      rw [hz]
      push_cast
      linarith
    have h3 : 3 ≤ b := by omega
    have hc := tGain_numeric ⟨s,by omega⟩ ⟨h,by omega⟩ ⟨b,by omega⟩ hs hh hhs h3 hb'
    have hd := (Rat.cast_le (K:=ℝ)).mpr hc
    dsimp only at hd
    push_cast at hd
    rw [tGain_cast] at hd
    have hx : wt (27*(h-1))*(wt 2-wt b) ≤
        (thi (27*(h-1)):ℝ)*((thi 2:ℝ)-(tlo b:ℝ)) :=
      mul_le_mul (twt_bounds (by omega)).2
        (sub_le_sub (twt_bounds (by decide)).2 (twt_bounds (by omega)).1)
        (sub_nonneg.mpr (terminal_wt_le (by decide) hb)) (thi_pos _)
    linarith [mul_le_mul_of_nonneg_right (tBase_cast hs) (sub_nonneg.mpr hp)]
  · rw [show tPenalty s = s by simp [tPenalty,hS],show tGain s h b=0 by
          unfold tGain; split_ifs <;> first | rfl | omega]
    have hj := terminal_wt_le (by omega) hb'
    linarith [mul_le_mul_of_nonneg_left hj hu.le,mul_le_mul_of_nonneg_left hp ht]
open Finset
lemma tGain_sum {V:Type*} {s:ℕ} (A:Finset V) (b:V→ℕ)
    (hb:∀ v∈A, 2 ≤ b v) {bonus:ℝ} (h0:0 ≤ bonus)
    (full : s=5 → A.card=5 → 13 ≤ ∑ v∈A, b v)
    (almost : s=5 → A.card=4 → (∃ v∈A, 3 ≤ b v) ∨ 3/50 ≤ bonus) :
    tExtra s A.card ≤ (∑ v∈A,tGain s A.card (b v)) + bonus := by
  have hmn : ∀ v∈A, 0 ≤ tGain s A.card (b v) := by
    intro v hv
    have h : (2:ℝ) ≤ b v := by exact_mod_cast hb v hv
    unfold tGain
    split_ifs <;> linarith
  have hsum := sum_nonneg hmn
  unfold tExtra
  split_ifs with h k
  · have ht : (13:ℝ) ≤ ∑ v∈A, (b v:ℝ) := by exact_mod_cast full h.1 h.2
    simp only [tGain,if_pos h,← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul]
    rw [h.2]
    push_cast
    linarith
  · rcases almost k.1 k.2 with ⟨v,hv,hd⟩ | hc
    · have hle := single_le_sum hmn hv
      rw [show tGain s A.card (b v) = 3/50 by simp [tGain,k,hd]] at hle
      linarith
    · linarith
  · linarith

theorem terminal_near {V:Type*} {s:ℕ} (A:Finset V) (b:V→ℕ) (hs : 5 ≤ s)
    (hh:2≤A.card) (hhs:A.card ≤ s)
    (hb:∀ v∈A, 2 ≤ b v) (hb':∀ v∈A, b v ≤ s)
    {bonus:ℝ} (h0:0 ≤ bonus)
    (full : s=5 → A.card=5 → 13 ≤ ∑ v∈A, b v)
    (almost : s=5 → A.card=4 → (∃ v∈A, 3 ≤ b v) ∨ 3/50 ≤ bonus) :
    tBase s * (s-(A.card:ℝ)/2) -
      A.card*wt (27*(A.card-1))*(1-wt (tPenalty s)) + tExtra s A.card ≤
    tBase s * ((s:ℝ) - ∑ v∈A,1/(b v:ℝ)) -
      wt (27*(A.card-1))*(∑ v∈A,(1-wt (b v))) + bonus := by
  have he := tGain_sum A b hb h0 full almost
  have hx := sum_le_sum (s:=A) fun v hv => tGain_bound hs hh hhs (hb v hv) (hb' v hv)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul] at hx
  linarith only [hx,he]

end
end Rdx

/-! ## RootEnd -/

noncomputable section
open Finset
namespace Rdx
variable {V : Type} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {x y z : V}

variable {A B : Finset V} {δ : V → V → ℕ} {p : V → ℝ} {r : V}

lemma Minimal.center_cover (w : Minimal G S δ p) (xs : x ∈ core G S) (hy : y ∈ nbr G S x) :
    y ∈ core G S ∨ y ∈ tips G S x := by
  obtain ⟨ys,e⟩ := nbr_spec.mp hy
  have u := w.connected.pos (by have := w.large;omega) ys
  by_cases hd : 2 ≤ deg G S y
  · exact .inl (core_spec.mpr ⟨ys,hd⟩)
  · exact .inr (tips_spec.mpr ⟨ys,e,by omega⟩)

lemma Minimal.root_large (w : Minimal G S δ p)
    (t : TerminalSide G (core G S) A (loadAt G S p) r) (hs : 5 ≤ A.card) : False := by
  have rn : r ∉ A := fun h => (mem_erase.mp (t.sub h)).1 rfl
  have a := t.sub.trans (erase_subset ..)
  have m3 : 3 ≤ (insert r A).card := by rw [card_insert_of_notMem rn];omega
  have k : ∀ v ∈ A, 2 ≤ deg G (insert r A) v := fun v hv =>
    t.whole.deg_two t.strong m3 (mem_insert_of_mem hv)
  have h : 2 ≤ deg G A r := by
    have u := t.whole.deg_two t.strong m3 (mem_insert_self r A)
    unfold deg nbr at *
    rwa [filter_insert, if_neg (G.loopless.irrefl r)] at u
  have cov : ∀ v ∈ A, ∀ x ∈ nbr G S v, x ∈ A ∨ x ∈ tips G S v ∨ x=r := by
    intro v hv x hx
    rcases w.center_cover (a hv) hx with xc|xc
    · exact (t.seal _ hv _ xc (nbr_spec.mp hx).2).imp_right Or.inr
    · exact Or.inr (Or.inl xc)
  have lower := Drop.root_precise G S A a r t.root rn cov k h
  let N := nbr G A r
  have nh : 2 ≤ N.card := h
  have ns : N.card ≤ A.card := card_le_card (nbr_sub ..)
  obtain ⟨d,c,mode,op,al⟩ : ∃ d c : ℝ,
      (d=1 ∧ c=0 ∨ d=2 ∧ c=3/50 ∧ A.card=5 ∧ N.card=4) ∧
      (d=2 → ∀ x ∈ N, ∃ y ∈ A, G.Adj x y ∧ ¬G.Adj r y) ∧
      (A.card=5 → N.card=4 → (∃ v ∈ N, 3 ≤ deg G (insert r A) v) ∨ 3/50 ≤ c) := by
    by_cases f : A.card=5 ∧ N.card=4 ∧ ¬ ∃ v ∈ N, 3 ≤ deg G (insert r A) v
    · refine ⟨2,3/50, .inr ⟨rfl,rfl,f.1,f.2.1⟩, ?_,fun _ _ => .inr le_rfl⟩
      intro _
      apply outside_move t.inside hs rn
      exact fun v hv => Nat.le_of_lt_succ (lt_of_not_ge (fun hh => f.2.2 ⟨v,hv,hh⟩))
    · refine ⟨1,0,.inl ⟨rfl,rfl⟩,by norm_num,?_⟩
      intro sa sn
      exact .inl (by by_contra z; exact f ⟨sa,sn,z⟩)
  have upper := w.side_upper t (by omega) h mode op
  have cn : 0 ≤ c := by rcases mode with ⟨_,rfl⟩ | ⟨_,rfl,_⟩ <;> norm_num
  have gain := terminal_near N (deg G (insert r A)) hs nh ns
    (fun v hv => k _ (nbr_spec.mp hv).1)
    (fun v hv => Drop.inserts_cap G A r rn _ (nbr_spec.mp hv).1)
    cn (Drop.root_full G A r rn t.inside) al
  have base := terminal_bundle hs nh ns (nleaf G S A)
  unfold Drop.deficit Drop.tipCount deg at lower
  unfold deg at upper
  simp only [deg,N,nleaf] at gain base upper
  linarith only [lower,gain,base,upper]
end Rdx
end

/-! ## Ends -/

noncomputable section
open Finset
namespace Rdx
variable {V : Type} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {x y z : V}
variable {A B : Finset V} {δ : V → V → ℕ} {p : V → ℝ} {r : V}
open Drop

lemma end_numeric {t k : ℕ} (ht : 1 ≤ t) (hk : 2 ≤ k) :
    1 - 1 / (2*(t:ℝ)) ≤ wt (t+1) * (wt k + (t:ℝ)) - wt k := by
  have ub : wt k ≤ wt 2 := weight_anti (by decide) hk
  have a : wt (t+1) ≤ wt 1 := weight_anti (by decide) (by omega)
  have b : wt 2 ≤ wt 1 := weight_anti (by decide) (by decide)
  have e : wt 1 = 1 := by simp [wt]
  rw [e] at a b
  have c := weight_sq 2
  have d := weight_sq 3
  norm_num at c d
  by_cases h : t = 1
  · subst t
    norm_num
    nlinarith only [c,mul_nonneg (sub_nonneg.mpr ub) (sub_nonneg.mpr b)]
  by_cases h' : t = 2
  · subst t
    have u : wt 2 ≤ 71/100 := by nlinarith only [c,weight_nn 2]
    have l : 57/100 ≤ wt 3 := by nlinarith only [d,weight_nn 3]
    norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr (ub.trans u)) (sub_nonneg.mpr a),l]
  have u : (4:ℝ) ≤ ((t+1:ℕ):ℝ) := by exact_mod_cast (show 4 ≤ t+1 by omega)
  have v : 2 ≤ Real.sqrt ((t+1:ℕ):ℝ) := by
    nlinarith only [Real.sqrt_nonneg ((t+1:ℕ):ℝ),Real.sq_sqrt (show 0 ≤ ((t+1:ℕ):ℝ) by positivity),u]
  have z : wt (t+1) * ((t:ℝ)+1) = Real.sqrt ((t+1:ℕ):ℝ) := by
    unfold wt
    rw [← Nat.cast_succ]
    conv_lhs => rhs; rw [← Real.mul_self_sqrt (show 0 ≤ ((t+1:ℕ):ℝ) by positivity)]
    rw [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  nlinarith only [v,z,mul_nonneg (sub_nonneg.mpr (ub.trans b)) (sub_nonneg.mpr a),
    show 0 ≤ 1 / (2*(t:ℝ)) by positivity]

lemma tips_index (xs : x ∈ S) :
    index G S - index G (S \ tips G S x) = loss G S x - loss G (S \ tips G S x) x := by
  let T := S \ tips G S x
  have xt : x ∈ T := mem_sdiff.mpr ⟨xs,tips_off G S x⟩
  have eq : T.erase x = S \ bundle G S x := by
    ext u
    simp [T,bundle]
    tauto
  have same : ∀ u ∈ S.erase x, deg G T u = deg G S u := by
    intro u hu
    unfold deg
    congr 1
    apply Subset.antisymm (Drop.nbr_mono G (show T ⊆ S from sdiff_subset) u)
    intro v hv
    obtain ⟨vs,e⟩ := nbr_spec.mp hv
    exact nbr_spec.mpr ⟨mem_sdiff.mpr ⟨vs,fun h => (mem_erase.mp hu).1
      (tip_only G S xs h (nbr_spec.mpr ⟨(mem_erase.mp hu).2,e.symm⟩))⟩,e⟩
  have he : pairs G (T.erase x) (T.erase x) (edge G T) =
      pairs G (S.erase x) (S.erase x) (edge G S) := by
    rw [eq]
    refine Eq.trans ?_ (sum_subset (bundle_sub G S x) (fun u hu hn => ?_))
    · refine sum_congr rfl fun u hu => ?_
      have um := bundle_sub G S x hu
      rw [nbr_bundle G S x xs u um]
      refine sum_congr rfl fun v hv => ?_
      rw [edge, edge, same u um, same v (nbr_spec.mp hv).1]
    · rw [isolated G S x xs u hu hn,sum_empty]
  change pairs G S S (edge G S) / 2 - pairs G T T (edge G T) / 2 = _ - loss G T x
  rw [erase_loss G S x xs,erase_loss G T x xt,he]
  ring
end Rdx
end

/-! ## EndLeaf -/

noncomputable section
open Finset
namespace Rdx
variable {V : Type} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {x y z : V}
variable {A B : Finset V} {δ : V → V → ℕ} {p : V → ℝ} {r : V}
open Drop

lemma Minimal.end_leaf (w : Minimal G S δ p) (xc : x ∈ core G S)
    (d : deg G (core G S) x = 1) (small : loadAt G S p x ≤ 1/2) : False := by
  obtain ⟨xs,xd⟩ := core_spec.mp xc
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (nbr G (core G S) x).card = 1 from d)
  obtain ⟨yc,e⟩ := nbr_spec.mp (show y ∈ nbr G (core G S) x by rw [hy]; simp)
  obtain ⟨ys,yd⟩ := core_spec.mp yc
  let B := tips G S x
  have yn : y ∉ B := by
    intro yt
    have := (tips_spec.mp yt).2.2
    omega
  have sub : B ⊆ S := fun _ h => (tips_spec.mp h).1
  have eq : nbr G S x = insert y B := by
    ext u
    rw [mem_insert]
    constructor
    · intro h
      rcases w.center_cover xc h with hc|ht
      · exact Or.inl (unique_of_deg1 d hc (nbr_spec.mp h).2 yc e)
      · exact Or.inr ht
    · rintro (rfl|ht)
      · exact nbr_spec.mpr ⟨ys,e⟩
      · exact (mem_filter.mp ht).1
  have dx : deg G S x = B.card + 1 := by rw [deg,eq,card_insert_of_notMem yn]
  have cnt : 1 ≤ B.card := by omega
  have xt : x ∈ S \ B := mem_sdiff.mpr ⟨xs,tips_off G S x⟩
  have yt : y ∈ S \ B := mem_sdiff.mpr ⟨ys,yn⟩
  have new : nbr G (S \ B) x = {y} := by
    ext u
    rw [mem_singleton]
    constructor
    · intro hu
      obtain ⟨a,b⟩ := nbr_spec.mp hu
      have f := (Drop.nbr_mono G sdiff_subset x) hu
      rw [eq,mem_insert] at f
      exact f.resolve_right (mem_sdiff.mp a).2
    · rintro rfl
      exact nbr_spec.mpr ⟨yt,e⟩
  have dy : deg G (S \ B) y = deg G S y := by
    unfold deg
    congr 1
    refine Subset.antisymm (Drop.nbr_mono G sdiff_subset y) ?_
    intro u hu
    obtain ⟨us,ey⟩ := nbr_spec.mp hu
    exact nbr_spec.mpr ⟨mem_sdiff.mpr ⟨us,fun h => e.ne.symm
      (tip_only G S xs h (nbr_spec.mpr ⟨ys,ey.symm⟩))⟩,ey⟩
  have before : loss G S x = wt (B.card + 1) * (wt (deg G S y) + (B.card:ℝ)) := by
    have m : ∑ u ∈ B, wt (deg G S u) = (B.card:ℝ) := by
      calc
        _ = ∑ _u ∈ B, (1:ℝ) := sum_congr rfl fun u hu => by simp [wt,(tips_spec.mp hu).2.2]
        _ = _ := by simp
    unfold loss edge
    rw [← mul_sum,eq,sum_insert yn,m,dx]
  have after : loss G (S \ B) x = wt (deg G S y) := by
    rw [loss,new,sum_singleton,edge,dy,show deg G (S \ B) x = 1 by rw [deg,new,card_singleton]]
    simp [wt]
  have lower := end_numeric cnt yd
  rw [←before, ← after, ← tips_index xs] at lower
  have size : 2 ≤ (S \ B).card := by
    have ab : ({x,y} : Finset V) ⊆ S \ B := insert_subset xt (singleton_subset_iff.mpr yt)
    simpa [e.ne] using card_le_card ab
  have cc : Cnx G (S \ B) := by
    refine w.connected.restrict sdiff_subset xt ?_
    intro u hu un v vs ev
    exact mem_sdiff.mpr ⟨vs,fun vt => un
      (tip_only G S xs vt (nbr_spec.mpr ⟨(mem_sdiff.mp hu).1,ev.symm⟩))⟩
  have upper := w.move sub (card_pos.mp cnt) size cc w.met (fun _ _ => le_rfl)
    xt (fun _ => 1) (fun _ => 0) (by
      intro u hu v hv
      by_cases a : v = u
      · subst v
        rw [w.met.1 u (sub hu),if_pos rfl]
        norm_num
      rw [if_neg a]
      have h := dist_twice w.met (sub hu) xs (sub hv)
        (tips_spec.mp hu).2.1.symm (tips_spec.mp hv).2.1
      push_cast
      norm_num
      exact_mod_cast h) (by
      intro u hu v hv
      have a := w.met.2.2.1 u (sub hu) x xs v (mem_sdiff.mp hv).1
      have b := w.met.2.2.2 u (sub hu) x xs (tips_spec.mp hu).2.1.symm
      rw [add_zero]
      exact_mod_cast (show δ u v ≤ δ x v + 1 by omega))
  simp only [mul_zero,sum_const_zero,mul_one,add_zero] at upper
  have cap : mass p B ≤ 1/2 := by
    change (∑ u ∈ insert x B, p u) ≤ 1/2 at small
    rw [sum_insert (tips_off G S x)] at small
    unfold mass
    linarith only [small, w.prob.1 x xs]
  have z := terminal_leaf_mass B.card (w.prob.mass_nonneg sub) cap
  rw [max_eq_right cnt] at z
  unfold mass at z
  rw [mul_div_assoc] at z
  change 1 - 1 / (2*(B.card:ℝ)) ≤ index G S - index G (S \ B) at lower
  linarith only [lower,upper,z,sqavg p B]
end Rdx
end

/-! ## Small -/

noncomputable section
open Finset
namespace Rdx

def smallU (m D : ℕ) : ℝ :=
  if m = 3 then 2/3 else if m = 4 then 1 else if m = 5 then 4/3
  else if m = 6 then (if D = 4 then 7/4 else 19/12)
  else if D = 5 then 41/20 else 58/35

def smallB (L : ℕ) : ℝ :=
  if L = 0 then 0 else if L = 1 then 1/2 else 2 - 2/(L : ℝ)

private def smRt : ℕ → ℝ
  | 2 => 1414/1000
  | 3 => 1732/1000
  | 4 => 2
  | 5 => 2236/1000
  | 6 => 2449/1000
  | 7 => 2645/1000
  | 8 => 2828/1000
  | 9 => 3
  | 10 => 3162/1000
  | 12 => 3464/1000
  | 14 => 3741/1000
  | 16 => 4
  | _ => 0

private lemma smSqrtLB (n : ℕ) (hn : n ≤ 16) : smRt n ≤ √(n : ℝ) := by
  apply Real.le_sqrt_of_sq_le
  interval_cases n <;> norm_num [smRt]

private lemma smWtLB (n : ℕ) (h : 2 ≤ n) (hn : n ≤ 10) :
    (smRt n + 1/1000)⁻¹ ≤ wt n := by
  unfold wt
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have h1 : √(n:ℝ) ≤ smRt n + 1/1000 := by
    rw [Real.sqrt_le_iff]
    interval_cases n <;> norm_num [smRt]
  exact (inv_le_inv₀ ((Real.sqrt_pos.2 hn').trans_le h1) (Real.sqrt_pos.2 hn')).2 h1

set_option maxHeartbeats 700000 in
private lemma smTest (m D L : ℕ) (hm : 3 ≤ m) (hm' : m ≤ 7)
    (hD : D=m-1 ∨ (6 ≤ m ∧ D=m-2)) (hL : L ≤ 4) :
    smallU m D + smallB L + 2/5 ≤
    (m:ℝ)*smRt (2*D)/(D+2) +
    (if m=3 then (17:ℝ)/25 else 16/25)*(L:ℝ)*(smRt (D+L)+1/1000)⁻¹ := by
  rcases hD with rfl | ⟨hm6,rfl⟩
  · interval_cases m <;> interval_cases L <;> norm_num [smRt,smallB,smallU]
  · interval_cases m <;> interval_cases L <;> norm_num [smRt,smallB,smallU]

private lemma smTailAux (D L b s t : ℝ)
    (hd : 2 ≤ D) (hd' : D ≤ 6) (hl : 4 ≤ L) (hb : 3/5 ≤ b)
    (hs : 0 < s) (ht : 0 < t) (hsq : s^2 = D+L) (htq : t^2 = D+4) :
    2-2/L - 3/2 ≤ b*L*s⁻¹ - b*4*t⁻¹ := by
  have hp : 0 < L := by linarith
  have hst : t ≤ s := by nlinarith
  have ht' : t ≤ 16/5 := by nlinarith
  have hD : 0 ≤ D := by linarith
  have h1 : 2*D+4 ≤ s*t+D := by nlinarith
  have h2 : s^2*t ≤ b*L*(s*t+D) := by
    calc
      _ ≤ (D+L)*(16/5) := by rw [hsq]; gcongr
      _ ≤ (3/5)*L*(2*D+4) := by nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hl)]
      _ ≤ _ := by gcongr
  have h3 : s*t*(s+t) ≤ 2*L*(b*(s*t+D)) := by
    nlinarith [mul_le_mul_of_nonneg_left hst (show 0 ≤ s*t by positivity)]
  have hh : L*s⁻¹-4*t⁻¹ = (L-4)*(s*t+D)/(s*t*(s+t)) := by
    field_simp
    linear_combination -4 * hsq + L * htq
  have ht0 : 0 < s*t*(s+t) := by positivity
  calc
    _ = (L-4)*(1/(2*L)) := by field_simp; ring
    _ ≤ (L-4)*(b*(s*t+D)/(s*t*(s+t))) :=
       mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (by positivity) ht0).2 (by linarith)) (by linarith)
    _ = _ := by
      rw [mul_assoc b L, mul_assoc b 4, ← mul_sub, hh]
      ring

private lemma smTail (D L : ℕ) (hd : 2 ≤ D) (hd' : D ≤ 6) (hl : 4 ≤ L) (b : ℝ) (hb : 3/5 ≤ b) :
    smallB L - smallB 4 ≤ b*(L:ℝ)*wt (D+L) - b*4*wt (D+4) := by
  have hl' : (4:ℝ) ≤ L := by exact_mod_cast hl
  have e := smTailAux D L b (√(D+L:ℝ)) (√(D+4:ℝ))
    (by exact_mod_cast hd) (by exact_mod_cast hd') hl' hb (by positivity) (by positivity)
    (Real.sq_sqrt (by positivity)) (Real.sq_sqrt (by positivity))
  norm_num [smallB,wt,show L ≠ 0 by omega,show L ≠ 1 by omega]
  linarith only [e]

lemma smallGap (m D L : ℕ) (hm : 3 ≤ m) (hm' : m ≤ 7)
    (hD : D=m-1 ∨ (6 ≤ m ∧ D=m-2)) :
    smallU m D + smallB L + sharp ≤
    (m:ℝ)*√(2*D)/(D+2) +
    (if m=3 then (17:ℝ)/25 else 16/25)*(L:ℝ)*wt (D+L) := by
  have hd : 2 ≤ D := by omega
  have hd' : D ≤ 6 := by omega
  let b : ℝ := if m=3 then 17/25 else 16/25
  have hb : 3/5 ≤ b := by unfold b; split <;> norm_num
  have hb' : 0 ≤ b := by linarith
  have ha : sharp ≤ 2/5 := by
    unfold sharp
    have : √3 ≤ (26:ℝ)/15 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  have base (l : ℕ) (hl : l ≤ 4) : smallU m D + smallB l + sharp ≤
      (m:ℝ)*√(2*D)/(D+2) + b*(l:ℝ)*wt (D+l) := by
    have hs := smSqrtLB (2*D) (by omega)
    push_cast at hs
    have hw := smWtLB (D+l) (by omega) (by omega)
    refine le_trans (add_le_add le_rfl ha) ((smTest m D l hm hm' hD hl).trans ?_)
    exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity))
      (by positivity)) (mul_le_mul_of_nonneg_left hw (show 0 ≤ b*(l:ℝ) by positivity))
  rcases le_total L 4 with h|h
  · exact base L h
  have e := base 4 le_rfl
  push_cast at e
  change _ ≤ _ + b*(L:ℝ)*wt (D+L)
  linarith only [e, smTail D L hd hd' h b hb]

private lemma smBundleAux (D L : ℕ) (hd : 0 < D) (hd' : D ≤ 8) :
    smallB L + 17/40 ≤ 2 + (7:ℝ)/50*L*wt (D+L) := by
  have hw : 0 ≤ (7:ℝ)/50*L*wt (D+L) := by unfold wt; positivity
  by_cases h : L ≤ 1
  · interval_cases L <;> norm_num [smallB] at hw ⊢; linarith
  have hl : 0 < (L:ℝ) := by exact_mod_cast (by omega : 0<L)
  have hs : 0 < √((D+L:ℕ):ℝ) := by positivity
  rw [smallB, if_neg (by omega : L≠0), if_neg (by omega : L≠1)]
  rcases le_total L 15 with h15 | h15
  · have hx : 1/5 ≤ wt (D+L) := by
      unfold wt
      rw [← one_div, div_le_div_iff₀ (by norm_num) hs, one_mul, one_mul, Real.sqrt_le_iff]
      constructor
      · norm_num
      · norm_num
        exact_mod_cast (by omega : D+L ≤ 25)
    have hy : (17:ℝ)/40 ≤ 2/L + 7/50*L*(1/5) := by
      rw [← sub_le_iff_le_add, le_div_iff₀ hl]
      nlinarith [sq_nonneg ((L:ℝ)-425/56)]
    linarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ (7:ℝ)/50*L by positivity)]
  · have hL : (15:ℝ) ≤ L := by exact_mod_cast h15
    have hD : (D:ℝ) ≤ 8 := by exact_mod_cast hd'
    have hx : √((D+L:ℕ):ℝ) ≤ (L:ℝ)*10/31 := by
      rw [Real.sqrt_le_iff]
      push_cast
      constructor
      · positivity
      · nlinarith [sq_nonneg ((L:ℝ)-15)]
    have hy : (31:ℝ)/10 ≤ L*wt (D+L) := by
      unfold wt
      rw [← div_eq_mul_inv, le_div_iff₀ hs]
      linarith
    linarith [show 0 < (2:ℝ)/L by positivity]

lemma smallBundle (m L : ℕ) (hm : 8 ≤ m) (hm' : m ≤ 9) :
    2-2/(m:ℝ) + smallB L ≤ (m:ℝ)*√(2*((m-1:ℕ):ℝ))/(((m-1:ℕ):ℝ)+2) +
    (7:ℝ)/50*(L:ℝ)*wt ((m-1)+L) := by
  have hh := smBundleAux (m-1) L (by omega) (by omega)
  have hs : 4-2/(m:ℝ)-17/40 ≤ (m:ℝ)*√(2*((m-1:ℕ):ℝ))/(((m-1:ℕ):ℝ)+2) := by
    have hl := smSqrtLB (2*(m-1)) (by omega)
    push_cast at hl
    apply le_trans _ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl (show 0 ≤ (m:ℝ) by positivity)) (by positivity))
    interval_cases m <;> norm_num [smRt]
  linarith only [hh,hs]

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : Finset V} {δ : V → V → ℕ} {p : V → ℝ}

private def smK (δ : V → V → ℕ) (t : ℕ) (x y : V) : ℝ :=
  if t ≤ δ x y then 1 else 0

private def smFar (H : Finset V) (δ : V → V → ℕ) (t : ℕ) (p : V → ℝ) : ℝ :=
  ∑ x ∈ H, ∑ y ∈ H, p x*p y*smK δ t x y

omit [DecidableRel G.Adj] in
private lemma smDiag (hδ : metricOn G H δ) (hp : Prob H p) (t : ℕ) (ht : 0<t) :
    smFar H δ t p ≤ 1 - ∑ x ∈ H, p x ^ 2 := by
  unfold smFar
  calc
    _ ≤ ∑ x ∈ H, ∑ y ∈ H, (p x*p y - if x=y then p x^2 else 0) := by
      refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
      by_cases e : x=y
      · subst y
        simp [smK,hδ.1 x hx,show ¬ t ≤ 0 by omega,sq]
      simp only [smK, if_neg e, sub_zero]
      split
      · simp
      · simpa using mul_nonneg (hp.1 x hx) (hp.1 y hy)
    _ = _ := by
      simp only [sum_sub_distrib, sum_ite_eq, ← mul_sum, hp.2, mul_one]
      rw [sum_congr rfl (g:=fun x => p x ^ 2) (fun x hx => if_pos hx)]

private def smMove (p : V → ℝ) (x y z : V) : ℝ :=
  p z + (if z=x then p y else 0) - if z=y then p y else 0

private lemma smMoveSum (p : V → ℝ) {x y : V} (hx : x ∈ H) (hy : y ∈ H) (f : V → ℝ) :
    (∑ z ∈ H, smMove p x y z * f z) =
      (∑ z ∈ H, p z*f z) + p y*(f x-f y) := by
  simp only [smMove, sub_mul, add_mul, ite_mul, zero_mul, sum_sub_distrib, sum_add_distrib,
    sum_ite_eq', hx, hy, if_true]
  ring

omit [DecidableRel G.Adj] in
private lemma smTransfer (hδ : metricOn G H δ) (hp : Prob H p) {x y : V}
    (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y) (hpx : p x ≠ 0) (hpy : p y ≠ 0)
    (t : ℕ) (hd : δ x y < t)
    (hr : (∑ z ∈ H, p z * smK δ t y z) ≤ ∑ z ∈ H, p z * smK δ t x z) :
    Prob H (smMove p x y) ∧
    (H.filter fun z => smMove p x y z ≠ 0).card < (H.filter fun z => p z ≠ 0).card ∧
    smFar H δ t p ≤ smFar H δ t (smMove p x y) := by
  have he : smMove p x y y = 0 := by simp [smMove,hxy.symm]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro z hz
    by_cases e : z=y
    · rw [e,he]
    simp only [smMove,if_neg e,sub_zero]
    exact add_nonneg (hp.1 z hz) (by split <;> linarith [hp.1 y hy])
  · simpa [hp.2] using smMoveSum p hx hy (fun _ => 1)
  · apply card_lt_card
    constructor
    · intro z hz
      obtain ⟨hz,hm⟩ := mem_filter.mp hz
      simp only [mem_filter,hz,true_and]
      by_contra h
      by_cases ex : z=x
      · subst z
        contradiction
      by_cases ey : z=y
      · subst z; contradiction
      simp [smMove,h,ex,ey] at hm
    · intro hf
      exact (mem_filter.mp (hf (mem_filter.mpr ⟨hy,hpy⟩))).2 he
  · let k := smK δ t
    let r := fun u => ∑ z ∈ H, p z*k u z
    let q := smMove p x y
    let R := fun u => ∑ z ∈ H, q z*k u z
    have e (u : V) : R u = r u + p y*(k u x-k u y) := smMoveSum p hx hy (k u)
    have hk (u : V) (hu : u ∈ H) : k u x-k u y=k x u-k y u := by
      simp only [k,smK,hδ.2.1 u hu x hx,hδ.2.1 u hu y hy]
    have hx' : R x=r x := by
      rw [e]
      simp [k,smK,hδ.1 x hx,not_le.mpr hd,show ¬t ≤ 0 by omega]
    have hy' : R y=r y := by
      rw [e,hk y hy]
      simp [k,smK,hδ.1 y hy,not_le.mpr hd,show ¬t ≤ 0 by omega]
    have h0 : 0 ≤ p y*(r x-r y) := mul_nonneg (hp.1 y hy) (sub_nonneg.mpr hr)
    unfold smFar
    simp only [mul_assoc, ← mul_sum]
    change (∑ z ∈ H, p z*r z) ≤ ∑ z ∈ H, smMove p x y z*R z
    rw [smMoveSum p hx hy R,hx',hy']
    have hsum : (∑ z ∈ H, p z*R z) =
        (∑ z ∈ H, p z*r z)+p y*(r x-r y) := by
      unfold r
      rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun z hz => ?_
      rw [e,hk z hz]
      unfold r
      ring
    rw [hsum]
    linarith

omit [DecidableEq V] in
private lemma smSigma (hp : Prob H p) :
    1 ≤ ((H.filter fun z => p z ≠ 0).card:ℝ)*(∑ z ∈ H, p z^2) := by
  have h := sum_mul_sq_le_sq_mul_sq (H.filter fun z => p z ≠ 0) (fun _ => (1:ℝ)) p
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  have h1 : (∑ z ∈ H with p z ≠ 0, p z) = 1 := by
    rw [sum_filter]
    exact (sum_congr rfl (g:=p) (fun z _ => by by_cases e : p z=0 <;> simp [e])).trans hp.2
  have h2 : (∑ z ∈ H with p z ≠ 0, p z^2) = ∑ z ∈ H, p z^2 := by
    rw [sum_filter]
    exact sum_congr rfl fun z _ => by by_cases e : p z=0 <;> simp [e]
  simpa only [h1,h2,one_pow] using h

omit [DecidableRel G.Adj] in
private lemma smPack (hδ : metricOn G H δ) (hp : Prob H p)
    (t k : ℕ) (ht : 0<t) (hk : 0<k)
    (hpack : ∀ A : Finset V, A ⊆ H →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → t ≤ δ x y) → A.card ≤ k) :
    smFar H δ t p ≤ 1 - 1/(k:ℝ) := by
  classical
  let P := fun n => ∃ q : V → ℝ, Prob H q ∧ smFar H δ t p ≤ smFar H δ t q ∧
      (H.filter fun z => q z ≠ 0).card=n
  have hex : ∃ n, P n := ⟨_,p,hp,le_rfl,rfl⟩
  obtain ⟨q,hq,hv,hc⟩ := Nat.find_spec hex
  have he : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → q x ≠ 0 → q y ≠ 0 → δ x y < t →
      (∑ z ∈ H, q z*smK δ t y z) ≤ (∑ z ∈ H, q z*smK δ t x z) → False := by
    intro x hx y hy hxy hx0 hy0 hxy' hr
    obtain ⟨ha,hb,hd⟩ := smTransfer hδ hq hx hy hxy hx0 hy0 t hxy' hr
    exact (Nat.find_min hex (hb.trans_eq hc)) ⟨_,ha,hv.trans hd,rfl⟩
  have hs : (H.filter fun z => q z ≠ 0).card ≤ k := by
    refine hpack _ (filter_subset _ _) ?_
    intro x hx y hy hxy
    obtain ⟨hx,hx0⟩ := mem_filter.mp hx
    obtain ⟨hy,hy0⟩ := mem_filter.mp hy
    by_contra! hlt
    rcases le_total (∑ z ∈ H, q z*smK δ t y z) (∑ z ∈ H, q z*smK δ t x z) with h|h
    · exact he x hx y hy hxy hx0 hy0 hlt h
    exact he y hy x hx hxy.symm hy0 hx0 (by rw [hδ.2.1 y hy x hx]; exact hlt) h
  apply hv.trans
  apply (smDiag hδ hq t ht).trans
  apply sub_le_sub_left
  rw [div_le_iff₀' (by positivity : 0 < (k:ℝ))]
  exact (smSigma hq).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity))

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma smFarDeg (hδ : metricOn G H δ) (p : V → ℝ) (t k : ℕ)
    (h : ∀ x ∈ H, (H.filter fun z => t ≤ δ x z).card ≤ k) :
    smFar H δ t p ≤ (k:ℝ)*(∑ z ∈ H, p z^2) := by
  let a := fun x y => p x ^ 2 * smK δ t x y
  have hrow : (∑ x ∈ H, ∑ y ∈ H, a x y) ≤ (k:ℝ)*(∑ z ∈ H, p z^2) := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    simp only [a,smK,mul_ite,mul_one,mul_zero,←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h x hx) (sq_nonneg _)
  have hh : 2*smFar H δ t p ≤ (∑ x ∈ H, ∑ y ∈ H, a x y) + ∑ x ∈ H, ∑ y ∈ H, a y x := by
    unfold smFar
    rw [←sum_add_distrib, mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [←sum_add_distrib,mul_sum]
    refine sum_le_sum fun y hy => ?_
    simp only [a,smK,hδ.2.1 y hy x hx]
    split <;> nlinarith [sq_nonneg (p x-p y)]
  have he : (∑ x ∈ H, ∑ y ∈ H, a y x) = ∑ x ∈ H, ∑ y ∈ H, a x y := sum_comm
  linarith only [hh,he,hrow]

private lemma smStep (δ : V → V → ℕ) (H : Finset V) (x : V) (t : ℕ) :
    (H.filter fun z => δ x z=t).card + (H.filter fun z => t+1 ≤ δ x z).card
      ≤ (H.filter fun z => t ≤ δ x z).card := by
  rw [← card_union_of_disjoint]
  · apply card_le_card
    intro z hz
    simp only [mem_union, mem_filter] at hz ⊢
    rcases hz with h|h
    · exact ⟨h.1, h.2.ge⟩
    · exact ⟨h.1, by omega⟩
  · rw [disjoint_left]
    intro z h h'
    simp only [mem_filter] at h h'
    omega

omit [DecidableRel G.Adj] in
private lemma smBands (hδ : metricOn G H δ) (hm : H.card ≤ 7)
    (hw : ∀ x ∈ H, ∀ y ∈ H, ∀ k : ℕ, 0<k → k<δ x y →
       2 ≤ (H.filter fun z => δ x z=k).card) (x : V) (hx : x ∈ H) :
    (H.filter fun z => 2 ≤ δ x z).card ≤ H.card-3 ∧
    (H.filter fun z => 3 ≤ δ x z).card ≤ H.card-5 ∧ (∀ y ∈ H, δ x y ≤ 3) := by
  have h0 : 1 ≤ (H.filter fun z => δ x z=0).card :=
    card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,hδ.1 x hx⟩⟩
  have h1 := smStep δ H x 0
  have h2 := smStep δ H x 1
  have h3 := smStep δ H x 2
  have h4 := smStep δ H x 3
  have h5 := card_filter_le H (fun z => 0 ≤ δ x z)
  norm_num only [Nat.reduceAdd] at h1 h2 h3 h4
  refine ⟨?_,?_,?_⟩
  · by_contra! hc
    obtain ⟨y,hy⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
    obtain ⟨hy,hd⟩ := mem_filter.mp hy
    have := hw x hx y hy 1 (by omega) (by omega)
    omega
  · by_contra! hc
    obtain ⟨y,hy⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
    obtain ⟨hy,hd⟩ := mem_filter.mp hy
    have ha := hw x hx y hy 1 (by omega) (by omega)
    have hb := hw x hx y hy 2 (by omega) (by omega)
    omega
  · intro y hy
    by_contra! hc
    have ha := hw x hx y hy 1 (by omega) (by omega)
    have hb := hw x hx y hy 2 (by omega) (by omega)
    have he := hw x hx y hy 3 (by omega) (by omega)
    have hf : 1 ≤ (H.filter fun z => 4 ≤ δ x z).card :=
      card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hc⟩⟩
    omega

private lemma smPackTwo (hδ : metricOn G H δ) (hd : ∀ x ∈ H, 2 ≤ deg G H x)
    (A : Finset V) (ha : A ⊆ H) (hs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2 ≤ δ x y) :
    A.card ≤ H.card-2 := by
  rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp
  have hsub : A ∪ nbr G H x ⊆ H := union_subset ha (filter_subset _ _)
  have hdis : Disjoint A (nbr G H x) := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨hy',he⟩ := mem_filter.mp hy'
    have h1 := hδ.2.2.2 x (ha hx) y hy' he
    have h2 := hs x hx y hy he.ne
    omega
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hdis] at h1
  have h2 := hd x (ha hx)
  unfold deg at h2
  omega

private lemma smPackThree (hδ : metricOn G H δ) (hd : ∀ x ∈ H, 2 ≤ deg G H x)
    (hm : H.card ≤ 7) (A : Finset V) (ha : A ⊆ H)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 3 ≤ δ x y) :
    A.card ≤ 2 := by
  let B := fun x => insert x (nbr G H x)
  have hb (x : V) (hx : x ∈ A) : B x ⊆ H :=
    insert_subset (ha hx) (filter_subset _ _)
  have hc (x : V) (hx : x ∈ A) : 3 ≤ (B x).card := by
    have hn : x ∉ nbr G H x := fun h => (mem_filter.mp h).2.ne rfl
    have he := hd x (ha hx)
    unfold deg at he
    unfold B
    rw [card_insert_of_notMem hn]
    omega
  have hnear (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ B x) : δ x y ≤ 1 := by
    rcases mem_insert.mp hy with rfl|h
    · simp [hδ.1 _ (ha hx)]
    exact hδ.2.2.2 _ (ha hx) _ (hb x hx hy) (mem_filter.mp h).2
  have hdis : (↑A : Set V).PairwiseDisjoint B := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro z hz hz'
    have h1 := hnear x hx z hz
    have h2 := hnear y hy z hz'
    have h3 := hδ.2.1 y (ha hy) z (hb x hx hz)
    have h4 := hδ.2.2.1 x (ha hx) z (hb x hx hz) y (ha hy)
    have h5 := hs x hx y hy hxy
    omega
  have hsub : A.biUnion B ⊆ H := by
    intro z hz
    obtain ⟨x,hx,hxz⟩ := mem_biUnion.mp hz
    exact hb x hx hxz
  have h0 := card_le_card hsub
  rw [card_biUnion hdis] at h0
  have h1 : (∑ _x ∈ A, 3) ≤ ∑ x ∈ A, (B x).card := sum_le_sum hc
  simp at h1
  omega

omit [DecidableEq V] in
private lemma smExpansion (hd : ∀ x ∈ H, ∀ y ∈ H, δ x y ≤ 3) (p : V → ℝ) :
    meanDist H δ p = smFar H δ 1 p + smFar H δ 2 p + smFar H δ 3 p := by
  unfold meanDist smFar
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  have hh := hd x hx y hy
  unfold smK
  interval_cases δ x y <;> norm_num <;> ring

private lemma smMaxDeg (hδ : metricOn G H δ) {x y : V} (hx : x ∈ H) (hy : y ∈ H)
    (hxy : 3 ≤ δ x y) (v : V) (hv : v ∈ H) : deg G H v ≤ H.card - 2 := by
  have h1 : δ v x ≥ 2 ∨ δ v y ≥ 2 := by
    have := hδ.2.2.1 x hx v hv y hy
    rw [hδ.2.1 x hx v hv] at this
    omega
  obtain ⟨w,hw,he⟩ : ∃ w ∈ H, 2 ≤ δ v w := h1.elim (fun h => ⟨x,hx,h⟩) (fun h => ⟨y,hy,h⟩)
  have he' : w ≠ v := by rintro rfl; rw [hδ.1 _ hv] at he; omega
  have hn : v ∉ nbr G H v := fun h => (mem_filter.mp h).2.ne rfl
  have hw' : w ∉ insert v (nbr G H v) := by
    intro h
    have a := (mem_insert.mp h).resolve_left he'
    have := hδ.2.2.2 v hv w hw (mem_filter.mp a).2
    omega
  have hs := card_le_card (show insert w (insert v (nbr G H v)) ⊆ H from
    insert_subset hw (insert_subset hv (filter_subset _ _)))
  rw [card_insert_of_notMem hw',card_insert_of_notMem hn] at hs
  unfold deg
  omega

private lemma smLinear (m D : ℕ) (s x y z : ℝ)
    (hm : 3 ≤ m) (hm' : m ≤ 7) (hs : 1 ≤ (m:ℝ)*s)
    (hx : x ≤ 1-s) (hy : y ≤ ((m-3:ℕ):ℝ)*s) (hy' : y ≤ 1-1/((m-2:ℕ):ℝ))
    (hz : z ≤ ((m-5:ℕ):ℝ)*s) (hz' : z ≤ 1-1/(2:ℝ))
    (hD : (D=m-1 ∧ (6 ≤ m → z ≤ 0)) ∨ (D=m-2 ∧ 6 ≤ m)) :
    x+y+z ≤ smallU m D := by
  rcases hD with ⟨rfl,h⟩|⟨rfl,h⟩
  · interval_cases m <;> norm_num [smallU] at * <;> linarith
  · interval_cases m <;> norm_num [smallU] at * <;> linarith

lemma smallDist (hδ : metricOn G H δ) (hp : Prob H p)
    (hm : 3 ≤ H.card) (hm' : H.card ≤ 7)
    (hd : ∀ x ∈ H, 2 ≤ deg G H x)
    (hw : ∀ x ∈ H, ∀ y ∈ H, ∀ k : ℕ, 0<k → k<δ x y →
       2 ≤ (H.filter fun z => δ x z=k).card) :
    ∃ D : ℕ, (D=H.card-1 ∨ (6 ≤ H.card ∧ D=H.card-2)) ∧
      (∀ x ∈ H, deg G H x ≤ D) ∧ meanDist H δ p ≤ smallU H.card D := by
  have hb := smBands hδ hm' hw
  have hs : 1 ≤ (H.card:ℝ)*(∑ z ∈ H, p z^2) :=
    (smSigma hp).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_filter_le H (fun z => p z ≠ 0)) (by positivity))
  have hy := smFarDeg hδ p 2 (H.card-3) (fun x hx => (hb x hx).1)
  have hz := smFarDeg hδ p 3 (H.card-5) (fun x hx => (hb x hx).2.1)
  have hy' := smPack hδ hp 2 (H.card-2) (by decide) (by omega) (smPackTwo hδ hd)
  have hz' := smPack hδ hp 3 2 (by decide) (by decide) (smPackThree hδ hd hm')
  have hmain (D : ℕ) := smLinear H.card D _ _ _ _ hm hm' hs (smDiag hδ hp 1 (by decide)) hy hy' hz hz'
  by_cases h : 6 ≤ H.card ∧ ∃ x ∈ H, ∃ y ∈ H, 3 ≤ δ x y
  · obtain ⟨h6,x,hx,y,hy,hxy⟩ := h
    refine ⟨H.card-2,.inr ⟨h6,rfl⟩,smMaxDeg hδ hx hy hxy,?_⟩
    rw [smExpansion (fun x hx => (hb x hx).2.2)]
    exact hmain _ (.inr ⟨rfl,h6⟩)
  · refine ⟨H.card-1,.inl rfl,?_,?_⟩
    · intro x hx
      have hx' : x ∉ nbr G H x := fun h => (mem_filter.mp h).2.ne rfl
      have a := card_le_card (show insert x (nbr G H x) ⊆ H from insert_subset hx (filter_subset _ _))
      rw [card_insert_of_notMem hx'] at a
      unfold deg
      omega
    rw [smExpansion (fun x hx => (hb x hx).2.2)]
    refine hmain _ (.inl ⟨rfl,?_⟩)
    intro h6
    have h0 : smFar H δ 3 p = 0 := by
      refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
      have := show ¬3 ≤ δ x y from fun hxy => h ⟨h6,x,hx,y,hy,hxy⟩
      simp [smK,this]
    exact h0.le

end Rdx
end

/-! ## SmallCore -/

noncomputable section
open Finset
namespace Rdx
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : Finset V} {δ : V → V → ℕ} {p : V → ℝ}
variable {S A : Finset V}

omit [DecidableEq V] in
lemma smallLeafBudget (hp : Prob S p) (ha : A ⊆ S) :
    2*(∑ x ∈ A, p x) - 2*(∑ x ∈ A, p x^2) ≤ smallB A.card := by
  rcases A.eq_empty_or_nonempty with rfl | h
  · simp [smallB]
  have ht : (∑ x ∈ A, p x) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg ha (fun x hx _ => hp.1 x hx)).trans hp.2.le
  have hq := A.sum_mul_sq_le_sq_mul_sq (fun _ => (1:ℝ)) p
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hq
  rw [smallB, if_neg (card_pos.mpr h).ne']
  split
  next he =>
    rw [he] at hq
    push_cast at hq
    nlinarith [sq_nonneg (2*(∑ x ∈ A, p x)-1)]
  next he =>
    have h2 : (2:ℝ) ≤ A.card := by
      have := card_pos.mpr h
      exact_mod_cast (show 2 ≤ A.card by omega)
    have hap : (0:ℝ) < A.card := by linarith
    rw [le_sub_comm,div_le_iff₀ hap]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr ht),sq_nonneg (1-(∑ x ∈ A, p x))]

private def smTip (A : Finset V) (p : V → ℝ) (x y : V) : ℝ :=
  if x ∈ A then p x*p y - if y=x then p x^2 else 0 else 0

private lemma smTipSum (hp : Prob S p) (ha : A ⊆ S) :
    (∑ x ∈ S, ∑ y ∈ S, smTip A p x y) = (∑ x ∈ A, p x) - ∑ x ∈ A, p x^2 := by
  rw [← sum_sub_distrib]
  have h : S.filter (fun x => x ∈ A) = A := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp fun hx => ha hx)
  calc
    _ = ∑ x ∈ S, if x ∈ A then p x - p x^2 else 0 := by
      refine sum_congr rfl fun x hx => ?_
      by_cases e : x ∈ A
      · simp [smTip,e,sum_sub_distrib,←mul_sum,hp.2,hx]
      simp [smTip,e]
    _ = _ := by rw [←sum_filter,h]

private lemma smTipStep (hp : Prob S p) (hδ : metricOn G S δ)
    {v x y : V} (hv : v ∈ core G S) (hx : x ∈ bundle G S v) (hy : y ∈ S) (he : y ≠ x) :
    p x*p y*(δ x v : ℝ) ≤ smTip (S \ core G S) p x y := by
  rcases bundle_spec.mp hx with rfl | h
  · simp [smTip,hv,hδ.1 _ (core_spec.mp hv).1]
  obtain ⟨hx,hvx,hdeg⟩ := tips_spec.mp h
  have hk : x ∉ core G S := by simp [hx,hdeg]
  rw [smTip,if_pos (mem_sdiff.mpr ⟨hx,hk⟩),if_neg he,sub_zero]
  have hd := hδ.2.2.2 x hx v (core_spec.mp hv).1 hvx.symm
  exact mul_le_of_le_one_right (mul_nonneg (hp.1 x hx) (hp.1 y hy)) (by exact_mod_cast hd)

private lemma smBundleEdge (hp : Prob S p) (hδ : metricOn G S δ)
    {u v x y : V} (hu : u ∈ core G S) (hv : v ∈ core G S)
    (hx : x ∈ bundle G S u) (hy : y ∈ bundle G S v) :
    p x * p y * (δ x y : ℝ) - smTip (S \ core G S) p x y - smTip (S \ core G S) p y x
      ≤ p x * p y * (δ u v : ℝ) := by
  have hs (z : V) {w : V} (hw : w ∈ core G S) (hz : z ∈ bundle G S w) : z ∈ S :=
    expand_sub (Subset.refl _) (expand_iff.mpr ⟨_,hw,hz⟩)
  have xs := hs x hu hx
  have ys := hs y hv hy
  by_cases he : x=y
  · subst y
    have htip : smTip (S \ core G S) p x x = 0 := by simp [smTip,sq]
    rw [htip,hδ.1 x xs]
    simp only [Nat.cast_zero,mul_zero,sub_zero]
    exact mul_nonneg (mul_nonneg (hp.1 x xs) (hp.1 x xs)) (by positivity)
  have h1 := smTipStep hp hδ hu hx ys (Ne.symm he)
  have h2 := smTipStep hp hδ hv hy xs he
  have us := (core_spec.mp hu).1
  have vs := (core_spec.mp hv).1
  have h3 : (δ x y : ℝ) ≤ (δ x u : ℝ) + δ u v + δ y v := by
    exact_mod_cast (show δ x y ≤ δ x u + δ u v + δ y v by
      have ha := hδ.2.2.1 x xs u us y ys
      have hb := hδ.2.2.1 u us v vs y ys
      have hc := hδ.2.1 y ys v vs
      omega)
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 (mul_nonneg (hp.1 x xs) (hp.1 y ys))]

lemma smallCollapse (hc : Cnx G S) (hs : 3 ≤ S.card) (hp : Prob S p) (hδ : metricOn G S δ) :
    meanDist S δ p ≤ meanDist (core G S) δ (fun v => mass p (bundle G S v)) +
      smallB (S \ core G S).card := by
  let H := core G S
  let A := S \ H
  let f := fun x y => p x*p y*(δ x y:ℝ) - smTip A p x y - smTip A p y x
  have he (g : V → ℝ) : (∑ x ∈ S, g x) = ∑ u ∈ H, ∑ x ∈ bundle G S u, g x := by
    have h := sum_bundles (show H ⊆ core G S from Subset.refl _) g
    unfold H at *
    rw [hc.expand_core hs] at h
    exact h
  have hdouble : (∑ x ∈ S, ∑ y ∈ S, f x y)
      ≤ meanDist H δ (fun v => mass p (bundle G S v)) := by
    unfold meanDist
    rw [he]
    refine sum_le_sum fun u hu => ?_
    have hh : (∑ x ∈ bundle G S u, ∑ y ∈ S, f x y) =
        ∑ v ∈ H, ∑ x ∈ bundle G S u, ∑ y ∈ bundle G S v, f x y := by
      rw [sum_comm (s:=H)]
      exact sum_congr rfl fun x _ => he (f x)
    rw [hh]
    refine sum_le_sum fun v hv => ?_
    unfold mass
    rw [sum_mul, sum_mul]
    refine sum_le_sum fun x hx => ?_
    rw [mul_sum,sum_mul]
    exact sum_le_sum fun y hy => smBundleEdge hp hδ hu hv hx hy
  have ha : A ⊆ S := sdiff_subset
  have h1 := smTipSum hp ha
  have h2 : (∑ x ∈ S, ∑ y ∈ S, smTip A p y x) = ∑ x ∈ S, ∑ y ∈ S, smTip A p x y := sum_comm
  simp only [f,sum_sub_distrib,h2,h1] at hdouble
  change meanDist S δ p - _ - _ ≤ _ at hdouble
  change _ ≤ meanDist H δ _ + smallB A.card
  linarith only [hdouble,smallLeafBudget hp ha]


lemma smallCount (hc : Cnx G S) (hs : 3 ≤ S.card) :
    Drop.tipCount G S (core G S) = (S \ core G S).card := by
  have h := sum_bundles (show core G S ⊆ core G S from Subset.refl _) (fun _ => (1:ℝ))
  rw [hc.expand_core hs] at h
  simp only [bundle,sum_insert (tips_off G S _),sum_const,nsmul_eq_mul,mul_one,
    sum_add_distrib,←Nat.cast_sum] at h
  unfold Drop.tipCount
  rw [card_sdiff_of_subset (show core G S ⊆ S from filter_subset _ _)]
  have he : S.card = (core G S).card + ∑ v ∈ core G S, (tips G S v).card := by exact_mod_cast h
  omega

lemma smallIndex (hc : Cnx G S) (hs : 3 ≤ S.card) :
    Drop.internal G S (core G S) + Drop.leaves G S (core G S) ≤ index G S := by
  let H := core G S
  have h := sum_bundles (show core G S ⊆ core G S from Subset.refl _) (Drop.loss G S)
  rw [hc.expand_core hs] at h
  have h1 : (∑ v ∈ S, Drop.loss G S v) =
      (∑ v ∈ H, Drop.loss G S v) + Drop.leaves G S H := by
    rw [h,Drop.leaves,←sum_add_distrib]
    refine sum_congr rfl fun v hv => ?_
    rw [bundle,sum_insert (tips_off G S v)]
    have ht : (∑ z ∈ tips G S v, Drop.loss G S z) = ∑ _z ∈ tips G S v, wt (deg G S v) := by
      refine sum_congr rfl fun z hz => ?_
      obtain ⟨_,he,hd⟩ := tips_spec.mp hz
      obtain ⟨u,hu⟩ := card_eq_one.mp (show (nbr G S z).card=1 from hd)
      have hu' : v ∈ nbr G S z := nbr_spec.mpr ⟨(core_spec.mp hv).1,he.symm⟩
      rw [hu,mem_singleton] at hu'
      subst u
      simp [Drop.loss,hu,Drop.edge,hd,wt]
    rw [ht,sum_const,nsmul_eq_mul]
  have h2 := Drop.sum_loss_ge G S H H (show H ⊆ core G S from Subset.refl _)
  change Drop.pairs G H H (Drop.edge G S)/2 + Drop.leaves G S H ≤
      (∑ v ∈ S, Drop.loss G S v) / 2
  linarith only [h1,h2]

private lemma smStripNum (l : ℕ) :
    (wt 2 - wt (2+l)) * wt 2 * 2 ≤ (8/25)*((l:ℝ) * wt (2+l)) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have he : 1414/1000 ≤ 2*wt 2 := by
    apply (sq_le_sq₀ (by norm_num) (mul_nonneg (by norm_num) (Drop.weight_nn _))).mp
    rw [mul_pow,Drop.weight_sq]
    norm_num
  have ht : 1 ≤ (1414/1000+(8/25)*(l:ℝ))*wt (2+l) := by
    have := Drop.weight_nn (2+l)
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    rw [mul_pow,Drop.weight_sq]
    push_cast
    rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((l:ℝ)-1)]
  have ht2 := Drop.weight_sq 2
  norm_num at ht2
  nlinarith only [ht,ht2,mul_le_mul_of_nonneg_right he (Drop.weight_nn (2+l))]

lemma smallStrip (hc : Cnx G S) (hs : 3 ≤ S.card) (hk : ∀ v ∈ H, 2 ≤ deg G H v)
    (ha : H=core G S)
    (he : ∀ v ∈ H, deg G S v = deg G H v + (tips G S v).card) :
    index G H + (if H.card=3 then (17:ℝ)/25 else 16/25)*Drop.leaves G S H ≤ index G S := by
  have hsub : H ⊆ S := by rw [ha]; exact filter_subset _ _
  have hi := smallIndex hc hs
  rw [← ha] at hi
  split
  next h3 =>
    have hsp : Drop.stripCost G S H H H ≤ 8/25*Drop.leaves G S H := by
      unfold Drop.stripCost Drop.leaves Drop.saving
      rw [mul_sum]
      refine sum_le_sum fun v hv => ?_
      have hv' : deg G H v = 2 := by
        have := nbr_bound (G:=G) hv
        have := hk v hv
        omega
      rw [he v hv,hv']
      push_cast
      exact smStripNum _
    have hb := (Drop.strip_internal G S H H hsub hk).trans hsp
    change index G H - _ ≤ _ at hb
    linarith only [hb,hi]
  next =>
    have hw : wt 8 ≤ 9/25 := by
      apply (sq_le_sq₀ (Drop.weight_nn _) (by norm_num)).mp
      rw [Drop.weight_sq]
      norm_num
    have hn : 0 ≤ Drop.leaves G S H :=
      sum_nonneg fun v _ => mul_nonneg (by positivity) (Drop.weight_nn _)
    have hb := Drop.unroot_strip G S H hsub hk he
    linarith only [hb,hi,mul_le_mul_of_nonneg_right hw hn]

lemma smallClose (hc : Cnx G S) (hs : 3 ≤ S.card) (x : V) (_hx : x ∈ core G S)
    (y : V) (hy : y ∈ nbr G S x) : y ∈ core G S ∨ y ∈ tips G S x := by
  obtain ⟨hy,he⟩ := nbr_spec.mp hy
  have hp := hc.pos (by omega) hy
  rcases eq_or_ne (deg G S y) 1 with hd|hd
  · exact .inr (tips_spec.mpr ⟨hy,he,hd⟩)
  exact .inl (core_spec.mpr ⟨hy,by omega⟩)

lemma smallCore (hc : Cnx G S) (hs : 3 ≤ S.card) (hp : Prob S p) (hδ : metricOn G S δ)
    (hm : 3 ≤ (core G S).card) (hm' : (core G S).card ≤ 7)
    (hr : ∀ x ∈ core G S, Cnx G ((core G S).erase x)) :
    meanDist S δ p + sharp ≤ index G S := by
  let H := core G S
  let q := fun v => mass p (bundle G S v)
  have ha : H ⊆ S := filter_subset _ _
  have hq : Prob H q := hc.bprob hs hp
  have hh := hc.core_conn hs
  have hd (x : V) (hx : x ∈ H) : 2 ≤ deg G H x := hh.deg_two hr hm hx
  have hmδ := hδ.mono ha
  obtain ⟨D,hD,hD',hU⟩ := smallDist hmδ hq hm hm' hd
    (fun _ hx _ hy _ hk hk' => hh.layer hr hmδ hx hy hk hk')
  have he (v : V) (hv : v ∈ H) : deg G S v = deg G H v + (tips G S v).card :=
    Drop.deg_cover G S H (Subset.refl _) v (smallClose hc hs v hv)
  have hl := Drop.leaves_bound G S H D (fun _ hv => (core_spec.mp hv).2)
    (fun v hv => by rw [he v hv]; exact Nat.add_le_add_right (hD' v hv) _)
  have hi := Drop.chord_index G H D hd hD'
  let b := if H.card=3 then (17:ℝ)/25 else 16/25
  have hb : 0 ≤ b := by unfold b; split <;> norm_num
  have hbase : meanDist S δ p ≤ meanDist H δ q + smallB (Drop.tipCount G S H) := by
    rw [smallCount hc hs]
    exact smallCollapse hc hs hp hδ
  have hst : index G H + b*Drop.leaves G S H ≤ index G S := smallStrip hc hs hd rfl he
  have hn := smallGap H.card D (Drop.tipCount G S H) hm hm' hD
  unfold Drop.scale at hi
  rw [mul_comm,←mul_div_assoc] at hi
  change smallU H.card D + _ + _ ≤ _ + b * _ * _ at hn
  linarith only [hbase,hU,hi,hst,hn,mul_le_mul_of_nonneg_left hl hb]

lemma Minimal.smallCore (w : Minimal G S δ p)
    (hr : ∀ x ∈ core G S, Cnx G ((core G S).erase x))
    (hm : 3 ≤ (core G S).card) (hm' : (core G S).card ≤ 7) : False :=
  w.bad.not_ge (Rdx.smallCore w.connected w.large w.prob w.met hm hm' hr)

end Rdx
end

/-! ## SmallStar -/

noncomputable section
open Finset
namespace Rdx

private lemma smStarGap (k : ℕ) (hk : 1 ≤ k) : smallB k + sharp ≤ √(k:ℝ) := by
  by_cases he : k=3
  · subst k
    norm_num [smallB,sharp]
  have hc : sharp ≤ (2:ℝ)/5 := by
    have hs : √3 ≤ (26:ℝ)/15 := by rw [Real.sqrt_le_iff]; norm_num
    unfold sharp
    linarith only [hs]
  refine (add_le_add le_rfl hc).trans ?_
  apply Real.le_sqrt_of_sq_le
  rcases lt_or_ge k 6 with hl|hl
  · interval_cases k <;> norm_num [smallB] at *
  have h6 : (6:ℝ) ≤ k := by exact_mod_cast hl
  have hp : (0:ℝ) < k := by linarith only [h6]
  have h2 : (2:ℝ)/k ≤ 1 := (div_le_iff₀ hp).mpr (by linarith only [h6])
  rw [smallB,if_neg (show k ≠ 0 by omega),if_neg (show k ≠ 1 by omega)]
  nlinarith [div_nonneg (by norm_num : (0:ℝ) ≤ 2) hp.le]

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S : Finset V} {δ : V → V → ℕ} {p : V → ℝ} {c : V}

lemma starIndex (hc : c ∈ S) (hs : 2 ≤ S.card)
    (hn : ∀ x ∈ S, x ≠ c → nbr G S x = {c}) :
    index G S = √((S.erase c).card:ℝ) := by
  have he : nbr G S c = S.erase c := by
    ext x
    rw [nbr_spec,mem_erase]
    refine ⟨fun h => ⟨h.2.ne',h.1⟩,?_⟩
    intro h
    have hv : c ∈ nbr G S x := by rw [hn x h.2 h.1]; simp
    exact ⟨h.2,(nbr_spec.mp hv).2.symm⟩
  have hd : deg G S c = (S.erase c).card := by rw [deg,he]
  have hv (x : V) (hx : x ∈ S.erase c) : deg G S x = 1 := by
    rw [deg, hn x (mem_erase.mp hx).2 (mem_erase.mp hx).1,card_singleton]
  have hw : wt 1 = 1 := by simp [wt]
  have ha (x : V) (hx : x ∈ S.erase c) :
      (∑ y ∈ nbr G S x, wt (deg G S x)*wt (deg G S y)) = wt (S.erase c).card := by
    rw [hv x hx,hw,hn x (mem_erase.mp hx).2 (mem_erase.mp hx).1,sum_singleton,hd,one_mul]
  have hb (x : V) (hx : x ∈ S.erase c) :
      wt (deg G S c)*wt (deg G S x) = wt (S.erase c).card := by
    rw [hv x hx,hw,hd,mul_one]
  have hk : (0:ℝ) < (S.erase c).card :=
    by exact_mod_cast (show 0 < (S.erase c).card by rw [card_erase_of_mem hc]; omega)
  unfold index
  rw [← sum_erase_add _ _ hc,he,sum_congr rfl ha,sum_congr rfl hb,sum_const,nsmul_eq_mul]
  unfold wt
  have hp := Real.sqrt_pos.2 hk
  field_simp
  nlinarith only [Real.sq_sqrt hk.le]

lemma starCase (hc : c ∈ S) (hs : 2 ≤ S.card)
    (hn : ∀ x ∈ S, x ≠ c → nbr G S x = {c}) (m : metricOn G S δ) (pp : Prob S p) :
    meanDist S δ p + sharp ≤ index G S := by
  let f := fun x => if x ∈ S.erase c then (1:ℝ) else 0
  have hd (x : V) (hx : x ∈ S) : (δ x c:ℝ) ≤ f x := by
    by_cases h : x=c
    · subst x; simp [f,m.1 _ hc]
    have hv : c ∈ nbr G S x := by rw [hn x hx h]; simp
    rw [show f x = 1 from if_pos (mem_erase.mpr ⟨h,hx⟩)]
    exact_mod_cast m.2.2.2 x hx c hc (nbr_spec.mp hv).2
  have hb := loss_in (δ:=δ) pp.1 f (by
    intro x hx y hy
    by_cases h : y=x
    · subst y; rw [if_pos rfl,m.1 x hx,Nat.cast_zero]; linarith
    rw [if_neg h,sub_zero]
    have hxy : (δ x y : ℝ) ≤ (δ x c:ℝ) + δ y c := by
      rw [m.2.1 y hy c hc]
      exact_mod_cast m.2.2.1 x hx c hc y hy
    exact hxy.trans (add_le_add (hd x hx) (hd y hy)))
  have hm : mass p S = 1 := pp.2
  have eq (q : V → ℝ) : (∑ x ∈ S, q x * f x) = ∑ x ∈ S.erase c, q x := by
    have e : S.filter (fun x => x ∈ S.erase c) = S.erase c := by ext x; simp
    simp only [f, mul_ite,mul_one,mul_zero,←sum_filter,e]
  rw [hm,mul_one,eq p,eq (fun x => p x^2)] at hb
  rw [starIndex hc hs hn]
  apply (add_le_add (hb.trans (smallLeafBudget pp (erase_subset c S))) le_rfl).trans
  exact smStarGap _ (by rw [card_erase_of_mem hc]; omega)

lemma twoCase (h : Cnx G S) (n : S.card = 2) (m : metricOn G S δ) (pp : Prob S p) :
    meanDist S δ p + sharp ≤ index G S := by
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < S.card by omega)
  refine starCase hc n.ge ?_ m pp
  intro x hx hxc
  have hd : deg G S x = 1 := by
    have := h.pos n.ge hx
    have := nbr_bound (G:=G) hx
    omega
  obtain ⟨u,hu⟩ := card_eq_one.mp (show (nbr G S x).card = 1 from hd)
  have hu' := nbr_spec.mp (show u ∈ nbr G S x by rw [hu]; simp)
  have hc' : c ∈ S.erase x := mem_erase.mpr ⟨hxc.symm,hc⟩
  have hx' : u ∈ S.erase x := mem_erase.mpr ⟨hu'.2.ne',hu'.1⟩
  have : u=c := card_le_one.mp (by rw [card_erase_of_mem hx]; omega) _ hx' _ hc'
  exact this ▸ hu

lemma Minimal.oneCore (w : Minimal G S δ p) (n : (core G S).card=1) : False := by
  obtain ⟨c,hc⟩ := card_eq_one.mp n
  have hc' : c ∈ core G S := by rw [hc]; simp
  refine w.bad.not_ge (starCase (core_spec.mp hc').1 (by have := w.large; omega) ?_ w.met w.prob)
  intro x hx hxc
  have hd : deg G S x = 1 := by
    have ht := w.connected.pos (by have := w.large; omega) hx
    by_contra h
    have : x ∈ core G S := core_spec.mpr ⟨hx,by omega⟩
    rw [hc,mem_singleton] at this
    contradiction
  obtain ⟨u,hu⟩ := card_eq_one.mp (show (nbr G S x).card = 1 from hd)
  have hu' := nbr_spec.mp (show u ∈ nbr G S x by rw [hu]; simp)
  have huc := w.connected.leaf_center w.large hx hd hu'.1 hu'.2
  rw [hc,mem_singleton] at huc
  exact huc ▸ hu
end Rdx
end

/-! ## SmallLarge -/

noncomputable section
open Finset
namespace Rdx
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S : Finset V} {δ : V → V → ℕ} {p : V → ℝ}

private lemma smOverTen (m : ℕ) (hm : 10 ≤ m) :
    4-2/(m:ℝ) ≤ Drop.scale (m-1) * m := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold Drop.scale
  rw [div_mul_eq_mul_div, Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  rcases eq_or_lt_of_le hm with h|h
  · subst m
    have hx : (42:ℝ)/10 ≤ √(2*((10:ℝ)-1)) := Real.le_sqrt_of_sq_le (by norm_num)
    push_cast
    rw [le_div_iff₀ (by norm_num)]
    linarith only [hx]
  · have h1 : (11:ℝ) ≤ m := by exact_mod_cast (show 11 ≤ m by omega)
    have h2 : 48/11 ≤ √(2*((m:ℝ)-1)) := Real.le_sqrt_of_sq_le (by linarith)
    refine le_trans (sub_le_self _ (show 0 ≤ (2:ℝ)/m by positivity)) ?_
    rw [le_div_iff₀ (by linarith)]
    linarith only [h1,mul_le_mul_of_nonneg_right h2 hp.le]

lemma smallAllBundle (m L : ℕ) (hm : 8 ≤ m) :
    2-2/(m:ℝ) + smallB L ≤ Drop.unrootBound m (m-1) L := by
  unfold Drop.unrootBound
  rcases lt_or_ge m 10 with h|h
  · have hx : (7:ℝ)/50 ≤ 1/2 - wt 8 := by
      rw [le_sub_comm]
      apply (sq_le_sq₀ (Drop.weight_nn _) (by norm_num)).mp
      rw [Drop.weight_sq]
      norm_num
    apply (smallBundle m L hm (by omega)).trans
    unfold Drop.scale
    rw [mul_comm (√_ / _),←mul_div_assoc,mul_assoc (7/50:ℝ)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hx (mul_nonneg (by positivity) (Drop.weight_nn _)))
  · have hb : smallB L ≤ 2 := by
      unfold smallB
      split_ifs
      · norm_num
      · norm_num
      · exact sub_le_self _ (by positivity)
    have hh := mul_nonneg Drop.strip_nn (mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (Drop.weight_nn (m-1+L)))
    linarith only [hb,hh,smOverTen m h]

lemma smallLargeBundle (hc : Cnx G S) (hs : 3 ≤ S.card) (hm : 8 ≤ (core G S).card)
    (hr : ∀ x ∈ core G S, Cnx G ((core G S).erase x)) :
    2-2/((core G S).card:ℝ) + smallB (S \ core G S).card ≤
      ∑ v ∈ core G S, (index G S - index G (S \ bundle G S v)) := by
  let H := core G S
  have hh := hc.core_conn hs
  have hd (x : V) (hx : x ∈ H) : 2 ≤ deg G H x := hh.deg_two hr (by omega) hx
  rw [←smallCount hc hs]
  exact (smallAllBundle _ _ hm).trans
    (Drop.unrooted G S H (Subset.refl _) (smallClose hc hs) hd _ (Drop.deg_le_cap G H))

lemma smallTipsSum (hc : Cnx G S) (hs : 3 ≤ S.card) (f : V → ℝ) :
    (∑ x ∈ core G S, ∑ y ∈ tips G S x, f y) = ∑ y ∈ S \ core G S, f y := by
  have h := sum_bundles (show core G S ⊆ core G S from Subset.refl _) f
  rw [hc.expand_core hs] at h
  simp only [bundle,sum_insert (tips_off G S _),sum_add_distrib] at h
  have h1 := sum_sdiff (show core G S ⊆ S from filter_subset _ _) (f:=f)
  linarith only [h,h1]

lemma Minimal.largeCore (w : Minimal G S δ p)
    (hr : ∀ x ∈ core G S, Cnx G ((core G S).erase x))
    (hm : 8 ≤ (core G S).card) : False := by
  let H := core G S
  let q := loadAt G S p
  have hm' : 3 ≤ H.card := by unfold H; omega
  have hq : Prob H q := w.connected.bprob w.large w.prob
  have hc := w.connected.core_conn w.large
  have hrow (x : V) (hx : x ∈ H) :
      index G S - index G (S \ bundle G S x) <
      2*(∑ u ∈ tips G S x, p u) - 2*(∑ u ∈ tips G S x, p u^2) +
      (2*q x - 2*q x^2) := by
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (nbr G H x).card from hc.pos (by omega) hx)
    obtain ⟨hy,e⟩ := nbr_spec.mp hy
    have z := w.bundle_price hx (hr _ hx) hm' hy e w.met (fun _ _ => le_rfl) (fun _ => 1)
      (by
        intro v hv
        have h1 := (core_spec.mp hx).1
        have h2 := (core_spec.mp hy).1
        have h3 := w.met.2.2.1 _ h1 _ h2 _ (mem_sdiff.mp hv).1
        have h4 := w.met.2.2.2 _ h1 _ h2 e
        exact_mod_cast (show δ x v ≤ δ y v + 1 by omega))
    simp only [mul_one] at z
    have he := w.prob.mass_sd (bsub (G:=G) (core_spec.mp hx).1)
    unfold mass at he
    rw [he] at z
    unfold q loadAt mass
    unfold mass at z
    linarith only [z]
  have htot := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < H.card by omega)) hrow
  have htip := smallTipsSum w.connected w.large
  unfold H at htot
  conv_rhs at htot => rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,
    ←mul_sum,htip p,htip (fun u => p u^2),hq.2]
  have ht : 1/(H.card:ℝ) ≤ (∑ u ∈ H, q u^2) := by
    rw [div_le_iff₀' (by exact_mod_cast (show 0 < H.card by omega) : (0:ℝ) < H.card)]
    have h := H.sum_mul_sq_le_sq_mul_sq (fun _ => (1:ℝ)) q
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,hq.2] using h
  have hb := smallLeafBudget w.prob (show S \ core G S ⊆ S from sdiff_subset)
  have he := smallLargeBundle w.connected w.large hm hr
  unfold H at ht
  rw [div_eq_mul_inv] at ht he
  linarith only [htot, ht, hb, he]

lemma Minimal.unrootedCase (w : Minimal G S δ p)
    (hr : ∀ x ∈ core G S, Cnx G ((core G S).erase x))
    (hm : 3 ≤ (core G S).card) : False := by
  rcases le_or_gt (core G S).card 7 with h|h
  · exact w.smallCore hr hm h
  exact w.largeCore hr h

end Rdx
end

/-! ## TerminalTiny -/

namespace Rdx
noncomputable section
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S A : Finset V} {p: V → ℝ} {r x y z: V} {δ: V → V → ℕ}
namespace Tiny
variable (w : Minimal G S δ p) (t : TerminalSide G (core G S) A (loadAt G S p) r)
include t

lemma sub : A ⊆ core G S := t.sub.trans (erase_subset ..)
lemma subB : insert r A ⊆ core G S := insert_subset t.root (sub t)
lemma notroot : r ∉ A := fun a => (mem_erase.mp (t.sub a)).1 rfl
lemma bd (hs:2≤A.card) (hx : x ∈ insert r A) :
    2 ≤ deg G (insert r A) x :=
  t.whole.deg_two t.strong (by rw [card_insert_of_notMem (notroot t)]; omega) hx
lemma cap (hx : x ∈ insert r A) : deg G (insert r A) x ≤ A.card := by
  have hd := nbr_bound (G:=G) hx
  rw [card_insert_of_notMem (notroot t)] at hd
  omega

include w
lemma closed (hx:x∈A) : ∀ y∈nbr G S x, y∈insert r A ∨ y∈tips G S x := by
  intro y hy
  obtain ⟨ys,e⟩ := nbr_spec.mp hy
  by_cases hh : 2 ≤ deg G S y
  · exact Or.inl (mem_insert.mpr (t.seal _ hx _ (core_spec.mpr ⟨ys,hh⟩) e).symm)
  · have h := w.connected.pos (by have := w.large; omega) ys
    exact Or.inr (tips_spec.mpr ⟨ys,e,by omega⟩)

lemma deg_eq (hx:x∈A) : deg G S x = deg G (insert r A) x + (tips G S x).card :=
  Drop.deg_cover G S (insert r A) (subB t) x (closed w t hx)

lemma erase_cover (hx:x∈A) (y:V) :
    (nbr G S x).erase y = (nbr G (insert r A) x).erase y ∪ (tips G S x).erase y := by
  ext v
  simp only [mem_erase,mem_union]
  constructor
  · rintro ⟨ne,h⟩
    rcases closed w t hx v h with b|z
    · exact Or.inl ⟨ne,nbr_spec.mpr ⟨b,(nbr_spec.mp h).2⟩⟩
    · exact Or.inr ⟨ne,z⟩
  · rintro (⟨ne,h⟩|⟨ne,h⟩)
    · exact ⟨ne,nbr_spec.mpr ⟨(core_spec.mp (subB t (nbr_spec.mp h).1)).1,(nbr_spec.mp h).2⟩⟩
    · exact ⟨ne,(mem_filter.mp h).1⟩

lemma erase_sum (hx:x∈A) (y:V) :
    (∑ z∈(nbr G S x).erase y, wt (deg G S z)) ≤
    ((tips G S x).erase y).card + ((nbr G (insert r A) x).erase y).card * wt 2 := by
  have dis : Disjoint ((nbr G (insert r A) x).erase y) ((tips G S x).erase y) := by
    refine disjoint_left.mpr fun v a b => ?_
    have := (core_spec.mp (subB t (nbr_spec.mp (mem_erase.mp a).2).1)).2
    have := (tips_spec.mp (mem_erase.mp b).2).2.2
    omega
  rw [erase_cover w t hx y, sum_union dis,add_comm]
  refine add_le_add ?_ ?_
  · rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun v hv => by
         simp [(tips_spec.mp (mem_erase.mp hv).2).2.2,wt]),sum_const,nsmul_eq_mul,mul_one]
  · have h := sum_le_sum (s:=(nbr G (insert r A) x).erase y)
      (f:=fun v => wt (deg G S v)) (g:=fun _ => wt 2)
      (fun v hv => Drop.weight_anti (by decide)
        (core_spec.mp (subB t (nbr_spec.mp (mem_erase.mp hv).2).1)).2)
    simpa only [sum_const,nsmul_eq_mul] using h

def leafMass (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V) (p:V→ℝ) (x:V) :=
  mass p (tips G S x)

omit t in
lemma leaf_nn (x:V) : 0 ≤ leafMass G S p x :=
  w.prob.mass_nonneg (fun _ hv => (tips_spec.mp hv).1)

lemma budget (hx:x∈A) : p x + ∑ v∈A, leafMass G S p v ≤ 1/2 := by
  have ha : p x ≤ ∑ v∈A, p v := single_le_sum (fun v h => w.prob.1 _ (core_spec.mp (sub t h)).1) hx
  refine (add_le_add_left ha _).trans (LE.le.trans ?_ t.light)
  rw [← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun v _ => by
    simp only [loadAt,mass,bundle,leafMass,sum_insert (tips_off G S v)])

lemma leaf_cap (hx:x∈A) : leafMass G S p x ≤ 1/2 := by
  have he := single_le_sum (f:=leafMass G S p) (fun y _ => leaf_nn w y) hx
  linarith only [he,budget w t hx,w.prob.1 _ (core_spec.mp (sub t hx)).1]
open Drop
omit w t in
lemma exact_leaf (hx:x∈S) (hy:y∈tips G S x) :
    wt (deg G S x) - (wt (deg G S x-1)-wt (deg G S x)) *
      (∑ z∈(nbr G S x).erase y, wt (deg G S z)) = index G S - index G (S.erase y) := by
  obtain ⟨hyS,e,dy⟩ := tips_spec.mp hy
  have mx : x ∈ S.erase y := mem_erase.mpr ⟨e.ne,hx⟩
  have mm : y ∈ nbr G S x := nbr_spec.mpr ⟨hyS,e⟩
  have dn : ∀ z ∈ S.erase y, z ≠ x → deg G (S.erase y) z = deg G S z := by
    intro z hz hn
    have nh : y ∉ nbr G S z := fun h => hn (tip_only G S hx hy
      (nbr_spec.mpr ⟨(mem_erase.mp hz).2,(nbr_spec.mp h).2.symm⟩))
    rw [deg,nbr_erase,erase_eq_of_notMem nh]; rfl
  let T := S.erase y
  have same : pairs G (T.erase x) (T.erase x) (edge G T) =
      pairs G (T.erase x) (T.erase x) (edge G S) := by
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    obtain ⟨a,b⟩ := mem_erase.mp hu
    obtain ⟨c,d⟩ := mem_erase.mp (nbr_spec.mp hv).1
    simp only [edge,T,dn _ b a,dn _ d c]
  let σ := ∑ z∈(nbr G S x).erase y, wt (deg G S z)
  have old : loss G S y = wt (deg G S x) := by
    have n : nbr G S y = {x} := by
      ext u
      rw [mem_singleton]
      exact (show u ∈ nbr G S y ↔ u = x from
        ⟨tip_only G S hx hy,fun h => h.symm ▸ nbr_spec.mpr ⟨hx,e.symm⟩⟩)
    simp [loss,n,edge,dy,wt]
  have curr : pairs G T T (edge G S) =
      pairs G (T.erase x) (T.erase x) (edge G S) + 2 * (wt (deg G S x)*σ) := by
    rw [pairs_erase G T x mx,pairs_swap G (T.erase x) T,pairs_erase G T x mx,
      nbr_self,pairs_swap G (T.erase x) (T.erase x)]
    unfold edge
    simp only [T,nbr_erase,← sum_mul,← mul_sum,σ]
    ring
  have fresh : loss G T x = wt (deg G S x-1)*σ := by
    have dd : deg G T x = deg G S x-1 := by
      simp only [T,deg,nbr_erase,card_erase_of_mem mm]
    rw [loss,show nbr G T x = (nbr G S x).erase y from nbr_erase G S x y]
    unfold edge σ
    rw [dd,mul_sum]
    refine sum_congr rfl fun u hu => ?_
    rw [← nbr_erase] at hu
    have a := nbr_spec.mp hu
    rw [show deg G T u = deg G S u from dn u a.1 a.2.ne.symm]
  change _ = pairs G S S (edge G S) / 2 - pairs G T T (edge G T) / 2
  rw [erase_loss G S y hyS,erase_loss G T x mx,old,same,fresh]
  change pairs G (S.erase y) (S.erase y) (edge G S) = _ at curr
  rw [curr]
  unfold σ
  ring
lemma leaf_drop (hx:x∈A) (hy:y∈tips G S x) :
    tz (deg G (insert r A) x) (tips G S x).card < 2*p y*(1-p y) := by
  have h := erase_sum w t hx y
  have yb : y ∉ nbr G (insert r A) x := by
    intro yn
    have := (core_spec.mp (subB t (nbr_spec.mp yn).1)).2
    have := (tips_spec.mp hy).2.2
    omega
  have k : 1 ≤ (tips G S x).card := card_pos.mpr ⟨y,hy⟩
  rw [card_erase_of_mem hy,Nat.cast_sub k,Nat.cast_one,erase_eq_of_notMem yb] at h
  refine lt_of_le_of_lt ?_ (w.single_price (tips_spec.mp hy).1
    (w.connected.erase_leaf (tips_spec.mp hy).2.2))
  rw [← exact_leaf (core_spec.mp (sub t hx)).1 hy]
  have d := (core_spec.mp (sub t hx)).2
  have hw := weight_anti (n:=deg G S x-1) (m:=deg G S x) (by omega) (by omega)
  rw [deg_eq w t hx] at hw ⊢
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hw)) _

lemma site (hs:2≤A.card) (hS:A.card≤4) (hx:x∈A) :
    let b := deg G (insert r A) x
    let k := (tips G S x).card
    let m := leafMass G S p x
    (0<k → 182/1000 < m) ∧ (b=2 → 0<k → 1/4 < m) ∧
    169/1000 < tf 2 b k + 4/25*m ∧
    111/1000 < tf 3 b k + 4/25*m ∧
    73/1000 < tf 4 b k + 4/25*m := by
  have xb : x∈insert r A := mem_insert_of_mem hx
  have hlo := leaf_nn w x
  have hhi := leaf_cap w t hx
  refine terminal_small (bd t hs xb) ((cap t xb).trans hS) hlo hhi ?_
  by_cases h : (tips G S x).card = 0
  · exact Or.inr h
  left
  let T := tips G S x
  let a := leafMass G S p x/(T.card:ℝ)
  have hn : 0 < T.card := Nat.pos_of_ne_zero h
  have ha : a ≤ leafMass G S p x := div_le_self hlo (by exact_mod_cast hn)
  obtain ⟨y,hy,py⟩ : ∃ y∈T, p y ≤ a := by
    by_contra! hh
    have he := sum_lt_sum_of_nonempty (card_pos.mp hn) hh
    rw [sum_const,nsmul_eq_mul,show (T.card:ℝ)*a = leafMass G S p x from
      mul_div_cancel₀ _ (by positivity)] at he
    exact (lt_irrefl _ he)
  refine (leaf_drop w t hx hy).le.trans ?_
  change 2*p y*(1-p y) ≤ 2*a*(1-a)
  nlinarith only [mul_nonneg (sub_nonneg.mpr py)
    (show 0 ≤ 1-a-p y from by linarith only [py,ha,hhi])]
def item (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V) (x y:V) : ℝ :=
  wt (deg G S y) * (wt (deg G S x) -
    (∑ z∈(nbr G S y).erase x, wt (deg G S z))/(2*((deg G S y:ℝ)-1)))

lemma item_bound (hx:x∈A) (hy:y∈nbr G A x) :
    tf (deg G S x) (deg G (insert r A) y) (tips G S y).card ≤ item G S x y := by
  obtain ⟨ya,e⟩ := nbr_spec.mp hy
  have xC := (core_spec.mp (sub t hx)).2
  have xe : x ∉ tips G S y := fun h => by
    have := (tips_spec.mp h).2.2
    omega
  have xb : x ∈ nbr G (insert r A) y :=
    nbr_spec.mpr ⟨mem_insert_of_mem hx,e.symm⟩
  have h := erase_sum w t ya x
  rw [card_erase_of_mem xb,Nat.cast_sub (card_pos.mpr ⟨x,xb⟩),Nat.cast_one,
    erase_eq_of_notMem xe] at h
  have d := (core_spec.mp (sub t ya)).2
  have hd : 0 ≤ 2*((deg G S y:ℝ)-1) := by
    have : (2:ℝ) ≤ (deg G S y:ℝ) := by exact_mod_cast d
    linarith
  unfold item tf
  rw [deg_eq w t ya] at hd ⊢
  rw [Nat.cast_add] at hd ⊢
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_right h hd) _)
    (weight_nn _)

lemma item_nn (hx:x∈A) (hd:deg G S x ≤ 4) (bare:tips G S x=∅) (hy:y∈nbr G S x) :
    0 ≤ item G S x y := by
  have yb := (closed w t hx y hy).resolve_right (by simp [bare])
  have dy := (core_spec.mp (subB t yb)).2
  have a : (2:ℝ) ≤ deg G S y := by exact_mod_cast dy
  have xs : x ∈ nbr G S y :=
    nbr_spec.mpr ⟨(core_spec.mp (sub t hx)).1,(nbr_spec.mp hy).2.symm⟩
  have h := sum_le_sum (s:=(nbr G S y).erase x) (f:=fun z => wt (deg G S z)) (g:=fun _ => (1:ℝ))
    (fun z hz => weight_le_one _ (w.connected.pos (by have := w.large; omega)
      (nbr_spec.mp (mem_erase.mp hz).2).1))
  rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem xs,
    Nat.cast_sub (card_pos.mpr ⟨x,xs⟩),Nat.cast_one] at h
  have low : 1/2 ≤ wt (deg G S x) := by
    refine le_trans ?_ (weight_anti (by have := (core_spec.mp (sub t hx)).2; omega) hd)
    norm_num [wt,show Real.sqrt 4 = 2 from by norm_num]
  refine mul_nonneg (weight_nn _) (sub_nonneg.mpr (le_trans ?_ low))
  apply (div_le_iff₀ (by linarith : 0 < 2*((deg G S y:ℝ)-1))).mpr
  change _ ≤ (deg G S y:ℝ)-1 at h
  linarith
def tariff (d:ℕ) : ℝ := if d=2 then 169/1000 else if d=3 then 111/1000 else 73/1000

lemma bare_lower (hs:2≤A.card) (hS:A.card≤4) (hx:x∈A) (bare:tips G S x=∅)
    (hd:deg G S x≤4) :
    (deg G A x:ℝ)*tariff (deg G S x) ≤
      index G S - index G (S.erase x) + 4/25*(∑ v∈A,leafMass G S p v) := by
  have a := Drop.nbr_mono G (Drop.valid_sub G S A (sub t)) x
  have h : (∑ y∈nbr G A x,item G S x y) ≤ index G S - index G (S.erase x) :=
    le_trans (sum_le_sum_of_subset_of_nonneg a (fun y hy _ => item_nn w t hx hd bare hy))
      (single G S x (core_spec.mp (sub t hx)).1)
  have m := sum_le_sum_of_subset_of_nonneg (nbr_sub G A x) (fun y _ _ => leaf_nn w y)
  have hs' := add_le_add h (mul_le_mul_of_nonneg_left m (by norm_num : (0:ℝ)≤4/25))
  refine le_trans ?_ hs'
  rw [mul_sum,← sum_add_distrib]
  change ((nbr G A x).card:ℝ)*_ ≤ _
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y hy => ?_
  refine le_trans ?_ (add_le_add_left (item_bound w t hx hy) _)
  obtain ⟨_,_,h2,h3,h4⟩ := site w t hs hS (nbr_spec.mp hy).1
  have hl := (core_spec.mp (sub t hx)).2
  generalize deg G S x = d at hl hd ⊢
  interval_cases d
  · exact h2.le
  · exact h3.le
  · exact h4.le

lemma bare_high (hs:2≤A.card) (hS:A.card≤4) (hx:x∈A) (bare:tips G S x=∅) :
    ¬G.Adj r x ∧ 136/1000 < p x := by
  have hl := (core_spec.mp (sub t hx)).2
  have hd : deg G S x ≤ 4 := by
    rw [deg_eq w t hx,bare,card_empty,add_zero]
    exact (cap t (mem_insert_of_mem hx)).trans hS
  have q := bare_lower w t hs hS hx bare hd
  have u := budget w t hx
  have d := deg_insert G A r (notroot t) x
  have be : deg G S x = deg G (insert r A) x := by
    rw [deg_eq w t hx,bare,card_empty,add_zero]
  rw [← be] at d
  have ne : ¬G.Adj r x := by
    intro e
    have hz := w.near_price t hx e bare hs
    rw [if_pos e] at d
    have low : 169/1000 ≤ (deg G A x:ℝ)*tariff (deg G S x) := by
      generalize deg G S x = z at d hl hd ⊢
      rw [show (deg G A x:ℝ) = z-1 by linarith only [d]]
      interval_cases z <;> norm_num [tariff]
    linarith only [low,q,u,hz,sq_nonneg (p x-21/100)]
  refine ⟨ne,?_⟩
  rw [if_neg ne,add_zero] at d
  have eq : deg G S x = deg G A x := by exact_mod_cast d
  have cap3 : deg G S x ≤ 3 := by
    have := nbr_bound (G:=G) hx
    omega
  have low : 333/1000 ≤ (deg G A x:ℝ)*tariff (deg G S x) := by
    rw [← eq]
    generalize deg G S x = z at hl cap3 ⊢
    interval_cases z <;> norm_num [tariff]
  have hc := w.connected.bundle_conn (by have := w.large;omega) (sub t hx) (t.survive x hx)
  have s : Cnx G (S.erase x) := by
    convert hc using 1
    ext y
    simp [bundle,bare,and_comm]
  have hz := w.single_price (core_spec.mp (sub t hx)).1 s
  nlinarith only [low,q,u,hz,sq_nonneg (p x)]
lemma positive_tips (hs:2≤A.card) (hS:A.card≤4) (hx:x∈A) : 0 < (tips G S x).card := by
  have hd := bd t hs (mem_insert_self r A)
  have h : 2 ≤ (nbr G A r).card := by
    have e : nbr G (insert r A) r = nbr G A r := by
      ext v
      by_cases hv : v = r
      · simp [hv]
      · simp [hv]
    rwa [deg,e] at hd
  have u : (nbr G A r).card * (182/1000:ℝ) ≤ ∑ y∈nbr G A r, leafMass G S p y := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun y hy => ?_
    obtain ⟨ya,e⟩ := nbr_spec.mp hy
    refine ((site w t hs hS ya).1 ?_).le
    by_contra! hz
    exact (bare_high w t hs hS ya (card_eq_zero.mp (by omega))).1 e
  have m := sum_le_sum_of_subset_of_nonneg (nbr_sub G A r) (fun y _ _ => leaf_nn w y)
  have h2 : (2:ℝ) ≤ (nbr G A r).card := by exact_mod_cast h
  by_contra! q
  have gt := (bare_high w t hs hS hx (card_eq_zero.mp (by omega))).2
  linarith only [u,m,gt,h2,budget w t hx]

end Tiny
open Tiny

/-- No light terminal side with two to four non-root core vertices survives minimality. -/
theorem terminal_tiny (w : Minimal G S δ p) (t : TerminalSide G (core G S) A (loadAt G S p) r)
    (hs:2≤A.card) (hS:A.card≤4) : False := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card from by omega)
  have ub : (∑ y∈A,Tiny.leafMass G S p y) ≤ 1/2 := by
    linarith only [budget w t hx,w.prob.1 _ (core_spec.mp (sub t hx)).1]
  have h1 : A.card*(182/1000:ℝ) < ∑ y∈A,Tiny.leafMass G S p y := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_lt_sum_of_nonempty ⟨x,hx⟩ fun y hy =>
      (site w t hs hS hy).1 (positive_tips w t hs hS hy)
  have he : A.card = 2 := by
    by_contra h
    have low : (3:ℝ) ≤ A.card := by exact_mod_cast (show 3 ≤ A.card by omega)
    linarith only [h1,ub,low]
  have h2 : A.card*(1/4:ℝ) < ∑ y∈A,Tiny.leafMass G S p y := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_lt_sum_of_nonempty ⟨x,hx⟩ fun y hy =>
      (site w t hs hS hy).2.1 ?_ (positive_tips w t hs hS hy)
    exact le_antisymm ((cap t (mem_insert_of_mem hy)).trans he.le) (bd t hs (mem_insert_of_mem hy))
  rw [he,Nat.cast_ofNat] at h2
  linarith only [h2,ub]
end
end Rdx

/-! ## DropFinish -/

noncomputable section
open Finset
open OMA.S_randic_index_average_distance
namespace Rdx
namespace Drop

variable {V : Type} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V}
variable {δ : V → V → ℕ}

def transSum (δ : V → V → ℕ) (T : Finset V) (u : V) : ℝ :=
  ∑ v ∈ T, (δ u v : ℝ)
def distSum (δ : V → V → ℕ) (T : Finset V) : ℝ :=
  ∑ u ∈ T, transSum δ T u

def regular (δ : V → V → ℕ) (T : Finset V) : Prop :=
  (∀ u ∈ T, ∀ v ∈ T, δ u v + 1 ≤ T.card) ∧
  (∀ u ∈ T, 2 * transSum δ T u ≤ (T.card:ℝ) * (T.card - 1)) ∧
  3 * distSum δ T ≤ (T.card:ℝ) * (T.card - 1) * (T.card + 1)

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma grow_trans (h : metricOn G S δ) (sub : T ⊆ S) (t : regular δ T)
    {x y : V} (hx : x ∈ T) (hy : y ∈ S) (e : G.Adj x y) :
    2 * transSum δ T y ≤ (T.card:ℝ) * (T.card+1) := by
  have le : transSum δ T y ≤ (T.card:ℝ) + transSum δ T x := by
    have hz : (T.card:ℝ) = ∑ _ ∈ T, (1:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one]
    unfold transSum
    rw [hz,← sum_add_distrib]
    refine sum_le_sum fun u hu => ?_
    have a := h.2.2.1 y hy x (sub hx) u (sub hu)
    have b := h.2.2.2 y hy x (sub hx) e.symm
    exact_mod_cast (by omega : δ y u ≤ 1 + δ x u)
  linarith only [le,t.2.1 x hx]

omit [DecidableRel G.Adj] in
lemma grow_dist (h : metricOn G S δ) (sub : T ⊆ S) {y : V} (hy : y ∈ S) (ny : y ∉ T) :
    distSum δ (insert y T) = distSum δ T + 2 * transSum δ T y := by
  have ht : ∀ u ∈ T, transSum δ (insert y T) u = (δ y u : ℝ) + transSum δ T u := by
    intro u hu
    rw [transSum,sum_insert ny,h.2.1 u (sub hu) y hy]
    rfl
  have hy' : transSum δ (insert y T) y = transSum δ T y := by
    rw [transSum,sum_insert ny,h.1 y hy,Nat.cast_zero,zero_add]
    rfl
  rw [distSum,sum_insert ny,hy',sum_congr rfl ht,sum_add_distrib]
  unfold distSum transSum
  ring

omit [DecidableRel G.Adj] in
lemma grow_regular (h : metricOn G S δ) (sub : T ⊆ S) (t : regular δ T)
    {x y : V} (hx : x ∈ T) (hy : y ∈ S) (ny : y ∉ T) (e : G.Adj x y) :
    regular δ (insert y T) := by
  have a : ∀ z ∈ T, δ y z ≤ T.card := by
    intro z hz
    have := h.2.2.1 y hy x (sub hx) z (sub hz)
    have := h.2.2.2 y hy x (sub hx) e.symm
    have := t.1 x hx z hz
    omega
  have b := grow_trans h sub t hx hy e
  have hc := card_insert_of_notMem ny
  refine ⟨?_,?_,?_⟩
  · intro u hu v hv
    rw [hc]
    rcases mem_insert.mp hu with rfl|uT <;> rcases mem_insert.mp hv with rfl|vT
    · rw [h.1 _ hy]; omega
    · exact Nat.succ_le_succ (a _ vT)
    · rw [h.2.1 u (sub uT) _ hy]; exact Nat.succ_le_succ (a _ uT)
    · have := t.1 _ uT _ vT; omega
  · intro u hu
    rw [hc,Nat.cast_add,Nat.cast_one,transSum,sum_insert ny]
    rcases mem_insert.mp hu with rfl|uT
    · rw [h.1 _ hy,Nat.cast_zero,zero_add]
      unfold transSum at b
      linarith only [b]
    · rw [h.2.1 u (sub uT) y hy]
      have ha : (δ y u : ℝ) ≤ T.card := by exact_mod_cast a u uT
      have hb := t.2.1 u uT
      unfold transSum at hb
      linarith only [ha,hb]
  · rw [hc,Nat.cast_add,Nat.cast_one,grow_dist h sub hy ny]
    linarith only [t.2.2,b]

omit [DecidableRel G.Adj] in
lemma mean_upper (h : metricOn G S δ) (hc : Cnx G S) (hs : 2 ≤ S.card) :
    3 * distSum δ S ≤ (S.card:ℝ) * (S.card - 1) * (S.card + 1) := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
  have step : ∀ k : ℕ, k + 1 ≤ S.card → ∃ T : Finset V, T ⊆ S ∧ T.card = k+1 ∧ regular δ T := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨{x},singleton_subset_iff.mpr hx,card_singleton _,?_⟩
      simp [regular,distSum,transSum,h.1 x hx]
    | succ k ih =>
      intro hk
      obtain ⟨T,ht,he,hr⟩ := ih (by omega)
      obtain ⟨u,hu,v,hv,nv,e⟩ := hc T ht (card_pos.mp (by omega)) (fun hT => by
        rw [hT] at he; omega)
      exact ⟨insert v T,insert_subset hv ht,by rw [card_insert_of_notMem nv,he],
        grow_regular h ht hr hu hv nv e⟩
  obtain ⟨T,ht,he,hr⟩ := step (S.card-1) (by omega)
  have heq := eq_of_subset_of_card_le ht (by omega)
  rw [heq] at hr
  exact hr.2.2

lemma one_chord {k j n : ℝ} (ka : 1 ≤ k) (ja : 1 ≤ j) (kb : k + 1 ≤ n) (jb : j + 1 ≤ n) :
    Real.sqrt (n-1) / n * (k⁻¹ + j⁻¹) ≤ (Real.sqrt k)⁻¹ * (Real.sqrt j)⁻¹ := by
  have kp : 0 < k := by linarith
  have jp : 0 < j := by linarith
  have np : 0 < n := by linarith
  have n1 : 0 ≤ n-1 := by linarith
  have t : 0 ≤ ((n-1) * j - k) * ((n-1) * k - j) :=
    mul_nonneg (by nlinarith) (by nlinarith)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,div_pow,Real.sq_sqrt n1,mul_pow,inv_pow,inv_pow,
    Real.sq_sqrt kp.le,Real.sq_sqrt jp.le]
  field_simp
  nlinarith only [t]

lemma lower_general (hc : Cnx G S) (hs : 2 ≤ S.card) :
    Real.sqrt ((S.card:ℝ)-1) ≤ index G S := by
  let q := Real.sqrt ((S.card:ℝ)-1) / S.card
  have pos : ∀ v ∈ S, (1:ℝ) ≤ deg G S v := by
    intro v hv
    exact_mod_cast (show 1 ≤ deg G S v from hc.pos hs hv)
  have cap : ∀ v ∈ S, (deg G S v : ℝ) + 1 ≤ S.card := by
    intro v hv
    exact_mod_cast (show deg G S v + 1 ≤ S.card from nbr_bound hv)
  have h : q * (pairs G S S (fun v _ => (deg G S v : ℝ)⁻¹) +
      pairs G S S (fun _ w => (deg G S w : ℝ)⁻¹)) ≤ pairs G S S (edge G S) := by
    unfold pairs
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun v hv => ?_
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun w hw => ?_
    have hw' : w ∈ S := (mem_filter.mp hw).1
    exact one_chord (pos _ hv) (pos _ hw') (cap _ hv) (cap _ hw')
  have h1 : ∀ v ∈ S, degreeCredit G S S v = 1 := fun v hv =>
    mul_inv_cancel₀ (ne_of_gt <| lt_of_lt_of_le zero_lt_one (pos v hv))
  rw [pairs_swap G S S (fun _ w => (deg G S w : ℝ)⁻¹),credit_sum,
      sum_congr rfl h1,sum_const,nsmul_eq_mul,mul_one] at h
  have hn : (S.card:ℝ) ≠ 0 := by exact_mod_cast (show S.card ≠ 0 by omega)
  have he : q * S.card = Real.sqrt ((S.card:ℝ)-1) := div_mul_cancel₀ _ hn
  change _ ≤ pairs G S S (edge G S) / 2
  linarith only [h,he]

omit [DecidableEq V] in
lemma uniform_mean (S : Finset V) (δ : V → V → ℕ) :
    meanDist S δ (fun _ => (S.card:ℝ)⁻¹) = distSum δ S / (S.card:ℝ)^2 := by
  unfold meanDist distSum transSum
  simp only [← mul_sum]
  ring

lemma ordinary_bound {T N R : ℝ} (hn : 2 ≤ N) (gap : N ≤ 5 ∨ 6 ≤ N)
    (hT : 3*T ≤ N*(N-1)*(N+1)) (hR : Real.sqrt (N-1) ≤ R)
    (hw : T/N^2 + sharp ≤ R) : T/2/(N*(N-1)/2) ≤ R := by
  have np : 0 < N := by linarith
  have nm : 0 < N-1 := by linarith
  have he : T/2/(N*(N-1)/2) = T/(N*(N-1)) := by field_simp
  rw [he]
  by_cases hn5 : N ≤ 5
  · apply le_trans (b := (N+1)/3)
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hT]
    · refine le_trans (Real.le_sqrt_of_sq_le ?_) hR
      nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hn5)]
  · have he' : T/(N*(N-1)) = T/N^2 + T/(N^2*(N-1)) := by field_simp; ring
    rw [he']
    refine le_trans (add_le_add le_rfl ?_) hw
    apply le_trans (b := (N+1)/(3*N))
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hT np.le]
    · apply le_trans (b := (7:ℝ)/18)
      · rw [div_le_iff₀ (by positivity)]
        linarith only [gap.resolve_left hn5]
      · unfold sharp
        have : (31:ℝ)/18 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
        linarith only [this]

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma closed_walk {A : Finset V} (hclosed : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A)
    {x y : V} (p : G.Walk x y) (hx : x ∈ A) : y ∈ A := by
  induction p with
  | nil => exact hx
  | cons e p ih => exact ih (hclosed _ hx _ e)

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma full_cnx [Fintype V] (hg : G.Connected) : Cnx G univ := by
  intro A hA hne hnot
  by_contra hnone
  have hclosed : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A := by
    intro x hx y e
    by_contra hy
    exact hnone ⟨x,hx,y,mem_univ _,hy,e⟩
  obtain ⟨x,hx⟩ := hne
  apply hnot
  exact Subset.antisymm hA fun y _ =>
    (hg.preconnected x y).elim (fun p => closed_walk hclosed p hx)

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma full_metric [Fintype V] (hg : G.Connected) : metricOn G univ G.dist :=
  ⟨fun _ _ => SimpleGraph.dist_self,fun _ _ _ _ => SimpleGraph.dist_comm,
    fun _ _ _ _ _ _ => hg.dist_triangle,
    fun _ _ _ _ e => (SimpleGraph.dist_eq_one_iff_adj.mpr e).le⟩

lemma full_index {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    index G univ = randic G := by
  have hh : ∀ v, nbr G univ v = G.neighborFinset v := by
    intro v
    ext w
    simp only [nbr,mem_filter,mem_univ,true_and,SimpleGraph.mem_neighborFinset]
  have hd : ∀ v, deg G univ v = G.degree v := by
    intro v
    rw [deg,hh,G.card_neighborFinset_eq_degree]
  unfold index randic
  simp only [hd,nbr,sum_filter,wt,Real.sqrt_mul (Nat.cast_nonneg _),one_div,mul_inv]

end Drop

theorem ordinary
    (H : ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V),
      2 ≤ S.card → Cnx G S → ∀ (δ : V → V → ℕ), metricOn G S δ →
      ∀ p : V → ℝ, Prob S p → meanDist S δ p + sharp ≤ index G S)
    (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hg : G.Connected) :
    avgDist G ≤ randic G := by
  have hc := Drop.full_cnx hg
  have hm := Drop.full_metric hg
  have hs : 2 ≤ (univ : Finset (Fin n)).card := by simpa only [card_univ,Fintype.card_fin] using hn
  have hp : Prob (univ : Finset (Fin n)) (fun _ => ((univ : Finset (Fin n)).card:ℝ)⁻¹) := by
    refine ⟨fun _ _ => by positivity,?_⟩
    have h0 : ((univ : Finset (Fin n)).card : ℝ) ≠ 0 := by
      exact_mod_cast (show (univ : Finset (Fin n)).card ≠ 0 by omega)
    rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ h0]
  have h := H G univ hs hc G.dist hm _ hp
  rw [Drop.uniform_mean] at h
  have h2 : (2:ℝ) ≤ (univ : Finset (Fin n)).card := by exact_mod_cast hs
  have hgap : ((univ : Finset (Fin n)).card:ℝ) ≤ 5 ∨ 6 ≤ ((univ : Finset (Fin n)).card:ℝ) := by
    exact_mod_cast (show (univ : Finset (Fin n)).card ≤ 5 ∨ 6 ≤ (univ : Finset (Fin n)).card by omega)
  have hb := Drop.ordinary_bound h2 hgap (Drop.mean_upper hm hc hs)
    (Drop.lower_general hc hs) h
  rw [card_univ,Fintype.card_fin,Drop.full_index] at hb
  rw [avgDist,Nat.cast_choose_two]
  exact hb

end Rdx
end

/-! ## Finish -/

noncomputable section
open Finset
namespace Rdx
variable {V : Type} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {x y z : V}
variable {A B : Finset V} {δ : V → V → ℕ} {p : V → ℝ} {r : V}

lemma Minimal.impossible (w : Minimal G S δ p) : False := by
  have h := w.connected.core_conn w.large
  have pp := w.connected.bprob w.large w.prob
  have nn : 0 < (core G S).card := by
    by_contra! he
    have hh := pp.2
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero he),sum_empty] at hh
    norm_num at hh
  by_cases e1 : (core G S).card = 1
  · exact w.oneCore e1
  have n2 : 2 ≤ (core G S).card := by omega
  by_cases e2 : (core G S).card = 2
  · obtain ⟨u,v,ne,uv⟩ := card_eq_two.mp e2
    have choose : ∃ a ∈ core G S, loadAt G S p a ≤ 1/2 := by
      have hh := pp.2
      rw [uv,sum_insert (by simpa using ne),sum_singleton] at hh
      rw [uv]
      rcases le_or_gt (loadAt G S p u) (1/2) with hu|hu
      · exact ⟨u,by simp,hu⟩
      · exact ⟨v,by simp,by linarith⟩
    obtain ⟨a,ac,l⟩ := choose
    refine w.end_leaf ac ?_ l
    have := h.pos n2 ac
    have := nbr_bound (G:=G) ac
    omega
  by_cases cut : ∃ r ∈ core G S, ¬ Cnx G ((core G S).erase r)
  · obtain ⟨r,A,t⟩ := terminal_exists h pp cut
    have na := card_pos.mpr t.ne
    by_cases sa : A.card = 1
    · obtain ⟨u,hu⟩ := card_eq_one.mp sa
      have ua : u ∈ A := by rw [hu]; simp
      have uc := (mem_erase.mp (t.sub ua)).2
      have cap := t.light
      rw [mass,hu,sum_singleton] at cap
      refine w.end_leaf uc ?_ cap
      have le : nbr G (core G S) u ⊆ {r} := by
        intro v hv
        obtain ⟨vc,e⟩ := nbr_spec.mp hv
        rcases t.toPart.seal u ua v vc e with va|vr
        · rw [hu,mem_singleton] at va
          exact (e.ne va.symm).elim
        · exact mem_singleton.mpr vr
      have ub : deg G (core G S) u ≤ 1 := (card_le_card le).trans_eq (card_singleton _)
      exact le_antisymm ub (h.pos n2 uc)
    rcases le_or_gt 5 A.card with hs|hs
    · exact w.root_large t hs
    · exact terminal_tiny w t (by omega) (by omega)
  · push Not at cut
    exact w.unrootedCase cut (by omega)

/-- The sharp weighted version, with an arbitrary common distribution for independent draws.
The distance can even be a pseudometric bounded by one along graph edges. -/
theorem weighted (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 ≤ S.card → Cnx G S → ∀ δ : V → V → ℕ, metricOn G S δ →
    ∀ p : V → ℝ, Prob S p → meanDist S δ p + sharp ≤ index G S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro n h δ m p pp
    by_cases e : S.card = 2
    · exact twoCase h e m pp
    by_contra! bad
    exact (show Minimal G S δ p from ⟨by omega,h,m,pp,bad,ih⟩).impossible

end Rdx
end

/-! ## Optimality of the weighted constant on the three-leaf star -/

noncomputable section
open Finset
namespace Rdx.Drop.Sharpness

def tripod : SimpleGraph (Fin 4) where
  Adj x y := x ≠ y ∧ (x = 0 ∨ y = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel tripod.Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ (x=0 ∨ y=0)))

def leaves (x : Fin 4) : ℝ := if x = 0 then 0 else 1/3

lemma connected : tripod.Connected := by
  have reach : ∀ x, tripod.Reachable x 0 := by
    intro x
    by_cases h : x = 0
    · exact h ▸ SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (G := tripod) ⟨h,.inr rfl⟩
  exact { preconnected := fun x y => (reach x).trans (reach y).symm }

lemma leaf_distance (x y : Fin 4) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    tripod.dist x y = 2 := by
  have a : tripod.dist x 0 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ⟨hx,.inr rfl⟩
  have b : tripod.dist 0 y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ⟨hy.symm,.inl rfl⟩
  have c : tripod.dist x y ≤ tripod.dist x 0 + tripod.dist 0 y := connected.dist_triangle
  have d : tripod.dist x y ≠ 1 := fun he =>
    ((SimpleGraph.dist_eq_one_iff_adj.mp he).2).elim hx hy
  have e : tripod.dist x y ≠ 0 := fun he => hxy (connected.dist_eq_zero_iff.mp he)
  omega

private lemma two0 : (2 : Fin 4) ≠ 0 := by decide
private lemma three0 : (3 : Fin 4) ≠ 0 := by decide

lemma draw : Prob univ leaves := by
  constructor
  · intro x _
    unfold leaves
    split_ifs <;> norm_num
  · norm_num [leaves,Fin.sum_univ_four,two0,three0]

lemma mean : meanDist univ tripod.dist leaves = 4 / 3 := by
  have e1 := leaf_distance 1 2 (by decide) (by decide) (by decide)
  have e2 := leaf_distance 1 3 (by decide) (by decide) (by decide)
  have e3 := leaf_distance 2 3 (by decide) (by decide) (by decide)
  have e4 := leaf_distance 2 1 (by decide) (by decide) (by decide)
  have e5 := leaf_distance 3 1 (by decide) (by decide) (by decide)
  have e6 := leaf_distance 3 2 (by decide) (by decide) (by decide)
  norm_num [meanDist, leaves, Fin.sum_univ_four,SimpleGraph.dist_self,e1,e2,e3,e4,e5,e6,two0,three0]

lemma ind : index tripod univ = Real.sqrt 3 := by
  have d : ∀ v, deg tripod univ v = if v = 0 then 3 else 1 := by decide
  simp only [index, nbr, sum_filter, Fin.sum_univ_four, d, wt]
  have a : ∀ x y, tripod.Adj x y ↔ x ≠ y ∧ (x = 0 ∨ y = 0) := fun _ _ => Iff.rfl
  norm_num [a,two0,three0, Ne.symm two0, Ne.symm three0]
  have hp : 0 < Real.sqrt 3 := by positivity
  field_simp
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem attained : meanDist univ tripod.dist leaves + sharp = index tripod univ := by
  rw [ind,mean,sharp]
  ring

theorem best_constant (c : ℝ)
    (H : ∀ (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj], G.Connected →
      ∀ p : Fin 4 → ℝ, Prob univ p → meanDist univ G.dist p + c ≤
        OMA.S_randic_index_average_distance.randic G) :
    c ≤ sharp := by
  have h := H tripod connected leaves draw
  rw [← full_index,← attained] at h
  exact le_of_add_le_add_left h

/-- A real additive constant works in the weighted inequality on all connected graphs
exactly when it is at most the gap realized by the uniform distribution on the three leaves. -/
theorem exact_optimum (c : ℝ) :
    (∀ {n : ℕ}, 2 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
      ∀ p : Fin n → ℝ, Prob univ p → meanDist univ G.dist p + c ≤
        OMA.S_randic_index_average_distance.randic G) ↔ c ≤ sharp := by
  constructor
  · intro h
    exact best_constant c (h (n:=4) (by decide))
  intro hc n hn G _ hG p hp
  rw [← full_index]
  have hS : 2 ≤ (univ : Finset (Fin n)).card := by
    simpa only [card_univ,Fintype.card_fin] using hn
  exact (add_le_add le_rfl hc).trans (weighted G univ hS (full_cnx hG) G.dist
    (full_metric hG) p hp)

end Rdx.Drop.Sharpness
end

theorem OMA.solution : type_of% @OMA.S_randic_index_average_distance.main := by
  exact Rdx.ordinary Rdx.weighted
