import OMAStatements.S_mo_381051

/-!
# Partial linearization with a single surviving homotopy group
Source: https://mathoverflow.net/questions/381051/structures-between-pl-and-smooth
Credit: @Cameron-Lyons

This makes precise the codimension-nine suggestion by user171227 in
the source discussion. We give a tangential structure, as opposed to
postulating a new differentiability class for coordinate changes.

Take an ordered face-to-face cubulation of a PL manifold, for example
the cubical subdivision of a triangulation. In every cube delete the
union of the flats on which nine specified coordinates equal 1/2.
Include all choices of nine. These closed polyhedra agree on faces:
in the cubical dual decomposition this is the skeleton of codimension
at least nine. On the open complement give the stable tangent PL
microbundle a real vector bundle reduction, with the identification as
part of the data. One works stably, so that the tangent directions of a
parameter cube are harmless trivial summands. Use exactly the same rule
on products with cubes, counting the parameter coordinates as well.
Forgetting gives PL data, and a smoothing induces a reduction everywhere.
This description is by partial bundle data on an actual open set.

Here is a classifying model and the check on cubulations. Use the usual
reduction fibration p : E → B, the mapping-path replacement of BO → BPL.
The external smoothing input is the standard interpretation of its lifts
as stable reductions (Hirsch–Mazur, Smoothings of Piecewise Linear
Manifolds) and that F = PL/O is 6-connected with π₇ F = Θ₇ = ℤ/28
(Hirsch–Mazur and Kervaire–Milnor, Groups of homotopy spheres I).
See also the discussion of PL/O and the fibration in §18.1 of
https://www.maths.gla.ac.uk/~mpowell/topological-manifolds-lecture-notes.pdf .

An m-cube of BC is an ordinary cube in B with a continuous lift over
kept m. Face and degeneracy maps are restrictions and projections.
Cubical connections also work, since a minimum or maximum equal to 1/2
uses at least one midpoint coordinate of the input. Thus there are
natural maps Sing(BO) ≃ Sing(E) → BC → Sing(B). Over a cubical complex
with a given PL bundle, compatible cubes glue to a lift exactly on the
specified complement, by locally finite closed pasting. The same applies
to concordances, with the cubical tensor interval. In particular the
construction recovers the homotopy-invariant lifting problem over the
ordinary space, independently of the chosen cubulation: all cubical
sets are cofibrant and the displayed projection is a Kan fibration,
as proved by fills. One may equivalently use a common cubulation of a
PL cylinder relative to its ends. No compatibility of midpoint loci
under arbitrary subdivision is required.

For a horn normalize the missing face to first coordinate 1 by reflection
and permutation. Compatible data paste on walls n false. At low dimensions
project onto the horn from the exterior point (2,1/2,...,1/2). At higher
dimensions use signed radial projection from the center, clipping the
first coordinate at the top. Its only possible undefined points would
have all n transverse coordinates equal to 1/2 and have already been
removed. For a full boundary in total dimension at least nine the usual
central projection works. To extend a partial lift over a nonconstant
base cube, move from the projected point to the given point with all
coordinates traveling at unit speed until they arrive. Lift the base
homotopy and evaluate at the arrival time. This time vanishes on the
prescribed faces, so even arbitrary homotopy lifting preserves the data.

The fiber over a vertex consists of maps from kept m to F. Based
homotopy is exactly concordant, using the good subset of the prism.
The ordinary cubical singular fiber maps to it by restriction, identically
through dimension eight. Thus in degree seven the multiplication is the
usual one, by naturality. The label in typeK checks this also for explicit
concatenation. All higher groups vanish since one can fill every boundary
in those dimensions. For the cubical interpretation and passage to
realization see D. Carranza and C. Kapulkin, Homotopy groups of cubical
sets, https://arxiv.org/abs/2202.03511 , Theorems 3.20, 3.24 and 3.25.
Consequently the homotopy fiber PL/C has type K(ℤ/28,7).
-/

namespace OMA.S_mo_381051

open Function Set Topology
open scoped Classical unitInterval

noncomputable section

variable {n : ℕ} {b : Bool} {u : Prism n} {E B F : Type} [TopologicalSpace E]
  [TopologicalSpace B] [TopologicalSpace F] {p : E → B} {x : F} {f g : Q n → F}

/-! ## Clipped radial coordinates -/

def clip : ℝ → I := projIcc 0 1 zero_le_one

lemma clip_cont : Continuous clip := continuous_projIcc

@[simp] lemma clip_val (x : I) : clip x = x := projIcc_val _ x

lemma clip_bot {x} (h : x ≤ 0) : clip x = 0 := projIcc_of_le_left _ h
lemma clip_top {x} (h : 1 ≤ x) : clip x = 1 := projIcc_of_right_le _ h

lemma clip_mid {x} (h : (clip x : ℝ) = 1 / 2) : x = 1 / 2 := by
  simp only [clip,coe_projIcc,max_def,min_def] at h
  split_ifs at h <;> linarith

def stretch (c w : ℝ) (t : I) := clip (c + (t.val - c) / w)

lemma stretch_mid {w : ℝ} (hw : 0 < w) {t : I}
    (h : (stretch (1/2) w t : ℝ) = 1 / 2) : (t : ℝ) = 1 / 2 := by
  simpa [hw.ne',sub_eq_zero] using clip_mid h

lemma hit_end {t : I} {w : ℝ} (hw : 0 < w) (he : w = |2 * t.val - 1|) :
    stretch (1/2) w t = 0 ∨ stretch (1/2) w t = 1 := by
  rcases le_total 0 (2 * t.val - 1) with h|h
  · rw [abs_of_nonneg h] at he
    right
    apply clip_top
    rw [← sub_le_iff_le_add',le_div_iff₀ hw,he]
    linarith
  · rw [abs_of_nonpos h] at he
    left
    apply clip_bot
    rw [← le_sub_iff_add_le',div_le_iff₀ hw,he]
    linarith

/-! ## The denominator for boxes with or without the top face -/

/-- Use an exterior pole for horns of total dimension at most nine. -/
def pole (n : ℕ) (b : Bool) : ℝ := if b = true ∨ 8 < n then 1/2 else 2

lemma pole_pos (n b) : 0 < pole n b := by unfold pole; positivity

def score (b : Bool) (u : Prism n) : Option (Fin n) → ℝ
  | none => if b then |2 * u.1.val - 1| else 1 - u.1.val / pole n b
  | some i => |2 * (u.2 i).val - 1|

def scale (b : Bool) (u : Prism n) :=
  Finset.univ.sup' Finset.univ_nonempty (score b u)

lemma below_scale (b) (u : Prism n) (i) : score b u i ≤ scale b u :=
  Finset.le_sup' _ (Finset.mem_univ _)

lemma extreme (b) (u : Prism n) : ∃ i, scale b u = score b u i :=
  let ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (score b u)
  ⟨i,hi⟩

lemma scale_cont (n b) : Continuous (scale (n := n) b) := by
  apply Continuous.finset_sup'_apply (f := fun i u => score b u i)
  rintro (_|i) _ <;> cases b <;> simp [score] <;> fun_prop

lemma coord_bound (a : I) : |2 * a.val - 1| ≤ 1 :=
  abs_le.mpr ⟨by linarith [a.2.1],by linarith [a.2.2]⟩

lemma scale_le_one (b) (u : Prism n) : scale b u ≤ 1 := by
  obtain ⟨_|i,h⟩ := extreme b u
  · rw [h,score]
    split
    · exact coord_bound _
    · exact sub_le_self _ (div_nonneg u.1.2.1 (pole_pos _ _).le)
  · rw [h]
    exact coord_bound _

/-! ## The pole does not obstruct the construction -/

lemma scale_pos (hb : b = true → 8 ≤ n) (hu : u ∈ good n) : 0 < scale b u := by
  by_contra! h
  have he : centers u.2 = univ := eq_univ_of_forall fun i => by
    have hi := (below_scale b u (some i)).trans h
    rw [score,abs_nonpos_iff] at hi
    change (u.2 i).val = 1 / 2
    linarith
  obtain ⟨h₁ : (centers u.2).ncard ≤ 8,h₂⟩ := hu
  rw [he,ncard_univ,Nat.card_fin] at h₁ h₂
  have ht := (below_scale b u none).trans h
  cases b <;> simp [score,pole,not_lt.2 h₁] at ht
  · linarith [u.1.2.2]
  · exact not_lt.2 (hb rfl) (h₂ (by linarith))

lemma one_on_walls (hu : u ∈ walls n b) : scale b u = 1 := by
  apply le_antisymm (scale_le_one b u)
  rcases hu.2 with h|⟨i,h⟩|⟨hb,h⟩
  · apply le_trans _ (below_scale b u none)
    cases b <;> norm_num [score,h]
  · apply le_trans _ (below_scale b u (some i))
    rcases h with h|h <;> norm_num [score,h]
  · apply le_trans _ (below_scale b u none)
    norm_num [score,h,hb]

/-! ## A continuous projection onto the requested faces -/

def project (b : Bool) (u : Prism n) : Prism n :=
  (stretch (pole n b) (scale b u) u.1,
   fun i => stretch (1/2) (scale b u) (u.2 i))

lemma project_cont (hb : b = true → 8 ≤ n) :
    ContinuousOn (project b) (good n) := by
  have hs : ∀ v ∈ good n, scale b v ≠ 0 := fun _ hv => (scale_pos hb hv).ne'
  have hc := clip_cont
  have hs' := scale_cont n b
  unfold project stretch
  fun_prop (disch := assumption)

lemma project_eq : EqOn (project b) id (walls n b) := by
  intro z hz
  simp [project,stretch,one_on_walls hz]

lemma on_face (hb : b = true → 8 ≤ n) (hu : u ∈ good n) :
    (project b u).1 = 0 ∨ (project b u).2 ∈ Cube.boundary (Fin n) ∨
      (b = true ∧ (project b u).1 = 1) := by
  have hw := scale_pos hb hu
  obtain ⟨_|i,hi⟩ := extreme b u
  · cases b
    · left
      have hc := pole_pos n false
      change scale false u = 1 - u.1.val / pole n false at hi
      apply clip_bot
      rw [← le_sub_iff_add_le',div_le_iff₀ hw,hi]
      linarith [div_mul_cancel₀ u.1.val hc.ne']
    · exact (hit_end hw (t := u.1) hi).imp_right fun h => .inr ⟨rfl,h⟩
  · exact .inr (.inl ⟨i,hit_end hw (t := u.2 i) hi⟩)

/-! ## Projection preserves the retained set -/

lemma centers_le (x : Q n) : (centers x).ncard ≤ n := by
  simpa using ncard_le_card (centers x)

lemma centers_lt {x : Q n} (h : x ∈ Cube.boundary (Fin n)) : (centers x).ncard < n := by
  obtain ⟨i,hi⟩ := h
  have hn : i ∉ centers x := by
    rcases hi with e|e <;> norm_num [centers,e]
  simpa using ncard_lt_card (s := centers x) fun he => hn (he ▸ mem_univ i)

lemma project_maps (hb : b = true → 8 ≤ n) :
    MapsTo (project b) (good n) (walls n b) := by
  intro z hz
  have hw := scale_pos hb hz
  have hsize := ncard_le_ncard
    (fun _ h => stretch_mid hw h : centers (project b z).2 ⊆ centers z.2)
  have face := on_face hb hz
  refine ⟨⟨hsize.trans hz.1,fun h => ?_⟩,face⟩
  by_cases hn : 8 < n
  · rw [project,pole,if_pos (Or.inr hn)] at h
    exact hsize.trans_lt (hz.2 (stretch_mid hw h))
  · rcases face with e|e|⟨_,e⟩ <;> try norm_num [e] at h
    exact (centers_lt e).trans_le (by omega)

/-! ## A continuous motion whose arrival time vanishes on fixed points -/

/-- Move each coordinate at speed one, stopping as it arrives. -/
def move (x y s : I) : I := clip (max (x.val - s.val) (min (x.val + s.val) y.val))

lemma move_finish {x y : I} {d : ℝ} (hd : dist x y ≤ d) : move x y (clip d) = y := by
  obtain ⟨hl,hr⟩ := abs_le.1 (show |x.val - y.val| ≤ clip d from le_max_of_le_right (le_min
    (abs_le.2 ⟨by linarith [x.2.1,y.2.2],by linarith [x.2.2,y.2.1]⟩) hd))
  rw [move,min_eq_right (by linarith),max_eq_right (by linarith),clip_val]

def travel (x y : Prism n) (s : I) : Prism n :=
  (move x.1 y.1 s,fun i => move (x.2 i) (y.2 i) s)

lemma travel_start (x y : Prism n) : travel x y 0 = x := by
  simp [travel,move]

lemma travel_finish (x y : Prism n) : travel x y (clip (dist x y)) = y :=
  Prod.ext (move_finish (le_max_left _ _))
    (funext fun i => move_finish ((dist_le_pi_dist x.2 y.2 i).trans (le_max_right _ _)))

/-! ## Relative filling over an arbitrary base cube -/

lemma lift_box (hp : lifting p) (hb : b = true → 8 ≤ n) : fills p n b := by
  intro f a hf ha he
  let g (x : good n) := project b x.1
  have hg : Continuous g := (project_cont hb).domRestrict
  have hclip := clip_cont
  let H (z : good n × I) := f (travel (g z.1) z.1.1 z.2)
  have hc : Continuous H := by
    unfold H travel move
    fun_prop
  obtain ⟨G,hG,hG₀,hG'⟩ := hp.2 (good n) H (a ∘ g) hc
    (ha.comp_continuous hg fun z => project_maps hb z.2)
    fun z => (he (project_maps hb z.2)).trans (congrArg f (travel_start _ _)).symm
  let V (z : good n) := G (z,clip (dist (g z) z.1))
  have hV : Continuous V := by unfold V; fun_prop
  let v (x : Prism n) := if h : x ∈ good n then V ⟨x,h⟩ else a x
  have hv (x) (h : x ∈ good n) : v x = V ⟨x,h⟩ := dif_pos h
  refine ⟨v,continuousOn_iff_continuous_domRestrict.2 (hV.congr fun z => (hv _ z.2).symm),
    fun x hx => ?_,fun x hx => ?_⟩
  · rw [comp_apply,hv x hx]
    exact (hG' _).trans (congrArg f (travel_finish _ _))
  · have ez : g ⟨x,hx.1⟩ = x := project_eq hx
    simp only [hv x hx.1,V,ez,dist_self,clip_bot le_rfl,hG₀,comp_apply]

/-! ## Coning a complete boundary in total dimension at least nine -/

def shell (f g : Q n → F) (z : Prism n) := if (1/2 : ℝ) ≤ z.1 then g z.2 else f z.2

lemma shell_cont (hu : based x n f) (hv : based x n g) :
    ContinuousOn (shell f g) (walls n true) := by
  refine .if (fun a ⟨ha,hf⟩ => ?_) (hv.1.comp continuousOn_snd fun _ h => h.1.1.1)
    (hu.1.comp continuousOn_snd fun _ h => h.1.1.1)
  have e := frontier_le_subset_eq continuous_const continuous_fst.subtype_val hf
  rcases ha.2 with h|h|⟨_,h⟩ <;> try norm_num [h] at e
  exact (hv.2 _ ha.1.1 h).trans (hu.2 _ ha.1.1 h).symm

lemma high (hn : 8 ≤ n) (hu : based x n f) (hv : based x n g) :
    concordant x n f g := by
  refine ⟨shell f g ∘ project true,(shell_cont hu hv).comp (project_cont fun _ => hn)
    (project_maps fun _ => hn),?_,?_⟩
  · intro y hy
    have hb : (0,y) ∈ walls n true :=
      ⟨⟨hy,by norm_num⟩,Or.inl rfl⟩
    have ht : (1,y) ∈ walls n true :=
      ⟨⟨hy,by norm_num⟩,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
    norm_num [project_eq hb,project_eq ht,shell]
  · intro z hz hb
    have h : z ∈ walls n true := ⟨hz,Or.inr (Or.inl hb)⟩
    rw [comp_apply,project_eq h,id_eq,shell]
    split
    exacts [hv.2 _ hz.1 hb,hu.2 _ hz.1 hb]

/-! ## Agreement with ordinary based homotopy through degree seven -/

lemma kept_all (hn : n ≤ 8) : kept n = univ :=
  eq_univ_of_forall fun y => (centers_le y).trans hn

lemma good_all (hn : n ≤ 7) : good n = univ :=
  eq_univ_of_forall fun z => ⟨(centers_le z.2).trans (by omega),
    fun _ => (centers_le z.2).trans_lt (by omega)⟩

lemma ordinary (hn : n ≤ 8) (hu : based x n f) :
    ∃ a : GenLoop (Fin n) F x, f = a := by
  rw [based,kept_all hn,continuousOn_univ] at hu
  exact ⟨⟨⟨f,hu.1⟩,fun y => hu.2 y trivial⟩,rfl⟩

lemma low (hn : n ≤ 7) (a b : GenLoop (Fin n) F x) :
    concordant x n a b ↔ (⟦a⟧ : π_ n F x) = ⟦b⟧ := by
  rw [Quotient.eq]
  change _ ↔ a.1.HomotopicRel b.1 (Cube.boundary (Fin n))
  constructor
  · rintro ⟨H,hc,he,hr⟩
    rw [good_all hn,continuousOn_univ] at hc
    rw [kept_all (by omega : n ≤ 8)] at he
    rw [good_all hn] at hr
    refine ⟨⟨⟨⟨H,hc⟩,fun y => (he y trivial).1,
      fun y => (he y trivial).2⟩,?_⟩⟩
    intro t y hy
    exact (hr (t,y) trivial hy).trans (a.2 y hy).symm
  · rintro ⟨H⟩
    exact ⟨H,H.continuous.continuousOn,fun y _ =>
      ⟨H.apply_zero y,H.apply_one y⟩,
      fun z _ hz => (H.eq_fst z.1 hz).trans (a.2 _ hz)⟩

/-! ## The cyclic label and compatibility with concatenation -/

lemma classify (hl : ∀ n, n < 7 → Subsingleton (π_ n F x))
    (e : π_ 7 F x ≃* Theta) : typeK x := by
  refine ⟨fun m hn a b ha hb => ?_,fun _ h => ordinary (by decide) h,fun a => e ⟦a⟧,
    e.surjective.comp Quotient.mk_surjective,fun a b => ?_,
    fun a b => (low (by decide) a b).trans e.injective.eq_iff.symm⟩
  · by_cases hm : 8 ≤ m
    · exact high hm ha hb
    obtain ⟨c,rfl⟩ := ordinary (by omega) ha
    obtain ⟨d,rfl⟩ := ordinary (by omega) hb
    exact (low (by omega) c d).mpr ((hl m (by omega)).elim _ _)
  · simp [← HomotopyGroup.mul_spec]
    exact (e.map_mul _ _).trans (mul_comm _ _)

end

end OMA.S_mo_381051

theorem OMA.solution : type_of% @OMA.S_mo_381051.main := by
  exact ⟨fun _ b hb => ⟨OMA.S_mo_381051.project b,OMA.S_mo_381051.project_cont hb,
      OMA.S_mo_381051.project_maps hb,OMA.S_mo_381051.project_eq⟩,
    fun _ _ _ _ _ hp _ => ⟨OMA.S_mo_381051.lift_box hp nofun,
      fun hn => OMA.S_mo_381051.lift_box hp fun _ => hn⟩,
    fun _ _ _ => OMA.S_mo_381051.classify⟩
