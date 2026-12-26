import OMAReductions.R_opg_strong_colorability_R4

/-!
# The regular rainbow case of strong colorability

Source: https://github.com/lefttosolve2/open-math-agents/pull/290051
Credit: @MonMothma1ABY

This file proves H2 of R4. The argument uses the rainbow-rectangle hypothesis
at every coloring with a sole conflict. It does not require regularity as an
additional assumption. The wide-rectangle case H1 is separate.

First, if two movable rows share the conflict's opposite endpoint, swapping
colors forces a saturated complete bipartite graph across two blocks. A second
pair of switches rules that out. One can now move the conflict through new
blocks, retaining sets of freely permutable rows in the blocks already used.
Their colors certify that a previous changed holder cannot be used again.
Finally, a maximal set of reachable original holders requires more incident
edges than their total degree allows.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/290051 (via LTS Wiki)
-- Credit: @zxcipo753 for the frame and rectangle predicates in R4.
namespace StrongRepair

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}
  {p : V → V} {R : V → V → Prop} {x y : V}

noncomputable def nbr (R : V → V → Prop) (v : V) : Finset V := by
  classical
  exact univ.filter (R v)

omit [DecidableEq V] in
lemma mem_nbr {v w : V} : w ∈ nbr R v ↔ R v w := by
  classical
  simp [nbr]

def Base (D : ℕ) (p : V → V) (R : V → V → Prop) : Prop :=
  (∀ z, (univ.filter fun v => p v = z).card ≤ 2 * D) ∧
  (∀ u v, R u v → R v u) ∧ (∀ u v, R u v → p u ≠ p v) ∧
  ∀ v, (nbr R v).card ≤ D

def Blocks (p : V → V) (c : V → Fin (2 * D)) : Prop :=
  ∀ u v, p u = p v → c u = c v → u = v

def Good (D : ℕ) (p : V → V) (R : V → V → Prop) : Prop :=
  ∃ c : V → Fin (2 * D), Blocks p c ∧ ∀ u v, R u v → c u ≠ c v

def Defect (p : V → V) (R : V → V → Prop) (x y : V) (c : V → Fin (2 * D)) : Prop :=
  Blocks p c ∧ c x = c y ∧
    ∀ u v, R u v → c u = c v → (u = x ∧ v = y) ∨ (u = y ∧ v = x)

def Linked (p : V → V) (R : V → V → Prop) (x y : V) (c : V → Fin (2 * D)) : Prop :=
  ∀ b, b ≠ c x → ∀ A : Set V, p x ∈ A → p y ∉ A →
    ∃ u v, p u ∈ A ∧ p v ∉ A ∧ R u v ∧
      ((c u = c x ∧ c v = b) ∨ (c u = b ∧ c v = c x))

def Frame (D : ℕ) (p : V → V) (R : V → V → Prop) : Prop :=
  Base D p R ∧ (∃ x y, R x y) ∧
  (∀ x y, R x y → ∃ c : V → Fin (2 * D), Defect p R x y c) ∧
  ∀ x y, R x y → ∀ c : V → Fin (2 * D), Defect p R x y c → Linked p R x y c

def Rectangle (p : V → V) (R : V → V → Prop) (x : V) (c : V → Fin (2 * D))
    (S : Finset V) (T : Finset (Fin (2 * D))) : Prop :=
  x ∈ S ∧ c x ∈ T ∧ S.card + T.card = 2 * D + 1 ∧
  (∀ u ∈ S, p u = p x ∧ T ⊆ (nbr R u).image c) ∧
  (S.erase x).image c = Tᶜ

def Tight (p : V → V) (R : V → V → Prop) (x : V) (c : V → Fin (2 * D))
    (S : Finset V) (T : Finset (Fin (2 * D))) : Prop :=
  Rectangle p R x c S T ∧ S.card = D + 1 ∧ T.card = D ∧
  ∀ u ∈ S, (nbr R u).image c = T ∧ Set.InjOn c (nbr R u)

def Rigid (D : ℕ) (p : V → V) (R : V → V → Prop) : Prop :=
  ∀ x y, R x y → ∀ c : V → Fin (2 * D), Defect p R x y c →
    ∃ S T, Tight p R x c S T

def Biclique (D : ℕ) (p : V → V) (R : V → V → Prop) : Prop :=
  ∃ P Q : Finset V, P.card = D ∧ Q.card = D ∧ ∃ X Y : V, X ≠ Y ∧
    (∀ u ∈ P, p u = X ∧ nbr R u = Q) ∧ (∀ v ∈ Q, p v = Y ∧ nbr R v = P)

end StrongRepair

namespace StrongRepair
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}
  {p : V → V} {R : V → V → Prop} {x y : V}

variable {c : V → Fin (2 * D)} {S : Finset V} {T : Finset (Fin (2*D))}

omit [Fintype V] in
lemma swap_blocks (bc : Blocks p c) {a b : V} (hab : p a = p b) :
    Blocks p (c ∘ Equiv.swap a b) := by
  have he (i : V) : p (Equiv.swap a b i) = p i := by
    by_cases hi : i = a
    · simpa [hi] using hab.symm
    by_cases hj : i = b
    · simpa [hj] using hab
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  intro i j hij h
  exact (Equiv.swap a b).injective (bc _ _ (by rw [he, he, hij]) h)

lemma tight_notin (tt : Tight p R x c S T) {a : V} (ha : a ∈ S) (hne : a ≠ x) :
    c a ∉ T := by
  have h : c a ∈ (S.erase x).image c := mem_image_of_mem c (mem_erase.mpr ⟨hne, ha⟩)
  rw [tt.1.2.2.2.2] at h
  exact mem_compl.mp h

lemma swap_conflict (fr : Frame D p R) (tt : Tight p R x c S T) {a b : V}
    (ha : a ∈ S) (hb : b ∈ S) {u v : V} (hu : u ∈ S) (huv : R u v)
    (he : (c ∘ Equiv.swap a b) u = (c ∘ Equiv.swap a b) v) :
    Equiv.swap a b u = x ∧ c v = c x := by
  have ep := fun w hw => (tt.1.2.2.2.1 w hw).1
  have hne := fr.1.2.2.1 u v huv
  have hv (w : V) (hw : w ∈ S) : v ≠ w := by
    rintro rfl
    exact hne ((ep u hu).trans (ep v hw).symm)
  simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (hv a ha) (hv b hb)] at he
  have hvs : c v ∈ T := by
    rw [← (tt.2.2.2 u hu).1]
    exact mem_image_of_mem c (mem_nbr.mpr huv)
  have hs : Equiv.swap a b u ∈ S := by
    by_cases h : u = a
    · simpa [h] using hb
    by_cases h' : u = b
    · simpa [h'] using ha
    rwa [Equiv.swap_apply_of_ne_of_ne h h']
  have eq : Equiv.swap a b u = x := by
    by_contra h
    exact tight_notin tt hs h (he.symm ▸ hvs)
  exact ⟨eq, by rw [eq] at he; exact he.symm⟩

lemma free_swap (fr : Frame D p R) (xy : R x y) (defc : Defect p R x y c)
    (tight : Tight p R x c S T) {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hax : a ≠ x) (hbx : b ≠ x) : Defect p R x y (c ∘ Equiv.swap a b) := by
  have hpa := (tight.1.2.2.2.1 a ha).1
  have hpb := (tight.1.2.2.2.1 b hb).1
  have xp := fr.1.2.2.1 x y xy
  have hya : y ≠ a := by rintro rfl; exact xp hpa.symm
  have hyb : y ≠ b := by rintro rfl; exact xp hpb.symm
  refine ⟨swap_blocks defc.1 (hpa.trans hpb.symm), ?_, ?_⟩
  · simpa only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hax.symm hbx.symm,
      Equiv.swap_apply_of_ne_of_ne hya hyb] using defc.2.1
  intro u v huv he
  have hup (w t : V) (hwt : R w t) (hw : w ∈ S)
      (h : (c ∘ Equiv.swap a b) w = (c ∘ Equiv.swap a b) t) : w = x ∧ t = y := by
    obtain ⟨h₁,h₂⟩ := swap_conflict fr tight ha hb hw hwt h
    have hx : w = x := (Equiv.swap a b).injective
      (h₁.trans (Equiv.swap_apply_of_ne_of_ne hax.symm hbx.symm).symm)
    subst w
    rcases defc.2.2 _ _ hwt h₂.symm with h'|h'
    · exact h'
    · exact False.elim (xp (congrArg p h'.1))
  by_cases h : u ∈ S
  · exact .inl (hup u v huv h he)
  by_cases h' : v ∈ S
  · exact .inr (hup v u (fr.1.2.1 _ _ huv) h' he.symm).symm
  have ho (w : V) (hw : w ∉ S) : Equiv.swap a b w = w :=
    Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  simp only [Function.comp_apply, ho u h, ho v h'] at he
  exact defc.2.2 u v huv he

lemma active_swap (fr : Frame D p R) (xy : R x y) (defc : Defect p R x y c)
    (tight : Tight p R x c S T) {u z : V} (hu : u ∈ S) (huz : R u z)
    (hz : c z = c x) : Defect p R u z (c ∘ Equiv.swap x u) := by
  have hx := tight.1.1
  have hpu := (tight.1.2.2.2.1 u hu).1
  have xp := fr.1.2.2.1 u z huz
  have hzx : z ≠ x := by rintro rfl; exact xp hpu
  have hzu : z ≠ u := by rintro rfl; exact xp rfl
  refine ⟨swap_blocks defc.1 hpu.symm, ?_, ?_⟩
  · simp only [Function.comp_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hzx hzu, hz]
  intro i j hij he
  have hup (w t : V) (hwt : R w t) (hw : w ∈ S)
      (h : (c ∘ Equiv.swap x u) w = (c ∘ Equiv.swap x u) t) : w = u ∧ t = z := by
    obtain ⟨h₁,h₂⟩ := swap_conflict fr tight hx hu hw hwt h
    have eq : w = u := (Equiv.swap x u).injective (h₁.trans (Equiv.swap_apply_right x u).symm)
    subst w
    exact ⟨rfl, (tight.2.2.2 _ hu).2 (mem_nbr.mpr hwt) (mem_nbr.mpr huz) (h₂.trans hz.symm)⟩
  by_cases hi : i ∈ S
  · exact .inl (hup i j hij hi he)
  by_cases hj : j ∈ S
  · exact .inr (hup j i (fr.1.2.1 _ _ hij) hj he.symm).symm
  have ho (w : V) (hw : w ∉ S) : Equiv.swap x u w = w :=
    Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  simp only [Function.comp_apply, ho i hi, ho j hj] at he
  rcases defc.2.2 i j hij he with h|h
  · exact False.elim (hi (h.1.symm ▸ hx))
  · exact False.elim (hj (h.2.symm ▸ hx))

end StrongRepair

namespace StrongRepair
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}
  {p : V → V} {R : V → V → Prop} {x y : V}


/-- The colors of the rows of one block in F are freely interchangeable. -/
structure Quiet (p : V → V) (R : V → V → Prop) (c : V → Fin (2*D))
    (α : Fin (2*D)) (F : Finset V) : Prop where
  size : F.card = D
  block : ∀ u ∈ F, ∀ v ∈ F, p u = p v
  avoid : ∀ u ∈ F, c u ≠ α
  clear : ∀ u ∈ F, ∀ v ∈ F, ∀ w, R u w → c w ≠ c v

/-- A previously changed holder has a free set in its own block and
a second independent free set in which it has both a neighbor and a nonneighbor. -/
def Guarded (p : V → V) (R : V → V → Prop) (c : V → Fin (2*D))
    (α : Fin (2*D)) (P : Finset V) (x : V) : Prop :=
  ∃ F G : Finset V, F ⊆ P ∧ G ⊆ P ∧ Quiet p R c α F ∧ Quiet p R c α G ∧
    (∀ u ∈ F, p u = p x) ∧ (∀ v ∈ G, p v ≠ p x) ∧
    (∀ u ∈ F, ∀ v ∈ G, ¬R u v) ∧ ∃ a ∈ G, ∃ b ∈ G, R x a ∧ ¬R x b

end StrongRepair

namespace StrongRepair

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {p : V → V} {R : V → V → Prop}

/-- For degree one the frame itself is impossible. Orient each bichromatic
edge from the other color toward the defect color and contract the blocks.
Each block has at most one predecessor. The endpoint blocks are sources,
so forward reachability from the first gives a cut contradicting linkage. -/
lemma one_good (fr : Frame 1 p R) : Good 1 p R := by
  obtain ⟨base, ⟨x, y, xy⟩, crit, link⟩ := fr
  obtain ⟨c, hc⟩ := crit x y xy
  obtain ⟨b, hb⟩ := exists_ne (c x)
  let E : V → V → Prop := fun i j =>
    ∃ u v, p u = i ∧ p v = j ∧ R u v ∧ c u = b ∧ c v = c x
  have unique {z u v : V} (hu : R u z) (hv : R v z) : u = v :=
    card_le_one_iff.mp (base.2.2.2 z)
      (mem_nbr.mpr (base.2.1 _ _ hu)) (mem_nbr.mpr (base.2.1 _ _ hv))
  have pred {i j k : V} (hi : E i k) (hj : E j k) : i = j := by
    obtain ⟨u, v, rfl, hv, huv, _, cv⟩ := hi
    obtain ⟨w, z, rfl, hz, hwz, _, cz⟩ := hj
    have h := hc.1 v z (hv.trans hz.symm) (cv.trans cz.symm)
    subst z
    exact congrArg p (unique huv hwz)
  have source {i z w : V} (hw : R w z) (hz : c z = c x) (cw : c w = c x) :
      ¬ E i (p z) := by
    rintro ⟨u, v, _, hv, huv, cu, cv⟩
    have h := hc.1 v z hv (cv.trans hz.symm)
    subst v
    exact hb (cu.symm.trans ((congrArg c (unique huv hw)).trans cw))
  let A : Set V := {z | Relation.ReflTransGen E (p x) z}
  have ax : p x ∈ A := Relation.ReflTransGen.refl
  have ay : p y ∉ A := by
    intro h
    rcases Relation.ReflTransGen.cases_tail h with he | ⟨i, _, hi⟩
    · exact base.2.2.1 _ _ xy he.symm
    · exact source xy hc.2.1.symm rfl hi
  obtain ⟨u, v, au, av, uv, ⟨cu, cv⟩ | ⟨cu, cv⟩⟩ := link x y xy c hc b hb A ax ay
  · have e : E (p v) (p u) := ⟨v, u, rfl, rfl, base.2.1 _ _ uv, cv, cu⟩
    rcases Relation.ReflTransGen.cases_tail au with he | ⟨i, ai, hi⟩
    · rw [he] at e
      exact (source (base.2.1 _ _ xy) rfl hc.2.1.symm e).elim
    · exact (av ((pred hi e) ▸ (show i ∈ A from ai))).elim
  · have e : E (p u) (p v) := ⟨u, v, rfl, rfl, uv, cu, cv⟩
    exact (av (Relation.ReflTransGen.tail au e)).elim

end StrongRepair

namespace StrongRepair

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}
  {p : V → V} {R : V → V → Prop} {x y : V}

/-- If a row of F has a color outside the tight palette, every row of F
can be made to carry it by a swap. The neighbors of these rows are all
outside the block, so each row already has exactly the same palette as x. -/
private lemma free_rows {c : V → Fin (2 * D)} {F : Finset V}
    (fr : Frame D p R) (rig : Rigid D p R) (xy : R x y) (df : Defect p R x y c)
    (hF : F.card = D) (pf : ∀ v ∈ F, p v = p x ∧ v ≠ x)
    (sf : ∀ i ∈ F, ∀ j ∈ F, Defect p R x y (c ∘ Equiv.swap i j)) :
    F.Nonempty ∧ Set.InjOn c (nbr R x) ∧
    ∀ v ∈ F, (nbr R v).image c = (nbr R x).image c := by
  obtain ⟨S, T, tt⟩ := rig x y xy c df
  have hx : x ∉ F := fun h => (pf x h).2 rfl
  have block (v : V) (hv : v ∈ insert x F) : p v = p x := by
    rcases mem_insert.mp hv with h|h
    · exact congrArg p h
    · exact (pf v h).1
  have inj : Set.InjOn c (↑(insert x F) : Set V) := by
    intro u hu v hv
    exact df.1 u v ((block u hu).trans (block v hv).symm)
  have miss : ∃ i ∈ F, c i ∉ T := by
    by_contra! h
    have sub : (insert x F).image c ⊆ T := by
      intro d hd
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hd
      rcases mem_insert.mp hw with rfl|hw
      · exact tt.1.2.1
      · exact h w hw
    have bound := card_le_card sub
    rw [card_image_iff.mpr inj, card_insert_of_notMem hx, hF, tt.2.2.1] at bound
    omega
  obtain ⟨i, hi, hmiss⟩ := miss
  refine ⟨⟨i, hi⟩, (tt.2.2.2 x tt.1.1).2, ?_⟩
  intro v hv
  let d := c ∘ Equiv.swap v i
  have hd : Defect p R x y d := sf v hv i hi
  have keep {w : V} (hw : p w = p x) : (nbr R w).image d = (nbr R w).image c := by
    apply image_congr
    intro z hz
    have ne : p w ≠ p z := fr.1.2.2.1 w z (mem_nbr.mp hz)
    have zv : z ≠ v := by
      rintro rfl
      exact ne (hw.trans (pf _ hv).1.symm)
    have zi : z ≠ i := by
      rintro rfl
      exact ne (hw.trans (pf _ hi).1.symm)
    exact congrArg c (Equiv.swap_apply_of_ne_of_ne zv zi)
  obtain ⟨U, W, tw⟩ := rig x y xy d hd
  have wx := (tw.2.2.2 x tw.1.1).1
  have eq : W = T := wx.symm.trans ((keep rfl).trans (tt.2.2.2 x tt.1.1).1)
  have din : d v ∈ (U.erase x).image d := by
    rw [tw.1.2.2.2.2, eq]
    exact mem_compl.mpr (by simpa [d] using hmiss)
  obtain ⟨z, hz, he⟩ := mem_image.mp din
  have zu := (mem_erase.mp hz).2
  have zv := hd.1 z v (((tw.1.2.2.2.1 z zu).1).trans (pf v hv).1.symm) he
  subst z
  exact (keep (pf v hv).1).symm.trans (((tw.2.2.2 v zu).1).trans (wx.symm.trans (keep rfl)))

/-- A permitted swap away from x cannot replace exactly one color among
its neighbors while leaving a full set of freely swappable rows untouched. -/
lemma no_return {c : V → Fin (2*D)} {F G : Finset V} {a b : V}
    (fr : Frame D p R) (rig : Rigid D p R) (xy : R x y) (df : Defect p R x y c)
    (hF : F.card = D) (pf : ∀ v ∈ F, p v = p x ∧ v ≠ x)
    (ag : a ∈ G) (bg : b ∈ G) (rxa : R x a) (rxb : ¬ R x b)
    (_pg : ∀ v ∈ G, p v ≠ p x) (fg : ∀ u ∈ F, ∀ v ∈ G, ¬ R u v)
    (sf : ∀ i ∈ F, ∀ j ∈ F, Defect p R x y (c ∘ Equiv.swap i j))
    (sg : Defect p R x y (c ∘ Equiv.swap a b))
    (sfg : ∀ i ∈ F, ∀ j ∈ F, Defect p R x y ((c ∘ Equiv.swap a b) ∘ Equiv.swap i j))
    (hab : c a ≠ c b) : False := by
  obtain ⟨⟨v, hv⟩, inj, same⟩ := free_rows fr rig xy df hF pf sf
  obtain ⟨_, _, same'⟩ := free_rows fr rig xy sg hF pf sfg
  have keep : (nbr R v).image c = (nbr R v).image (c ∘ Equiv.swap a b) := by
    apply image_congr
    intro z hz
    have out (w : V) (hw : w ∈ G) : z ≠ w := by
      rintro rfl
      exact fg v hv _ hw (mem_nbr.mp hz)
    exact congrArg c (Equiv.swap_apply_of_ne_of_ne (out a ag) (out b bg)).symm
  have hit : c a ∈ (nbr R x).image (c ∘ Equiv.swap a b) := by
    rw [← same' v hv, ← keep, same v hv]
    exact mem_image_of_mem c (mem_nbr.mpr rxa)
  obtain ⟨z, hz, he⟩ := mem_image.mp hit
  have za : z ≠ a := by
    rintro rfl
    exact hab (by simpa using he.symm)
  have zb : z ≠ b := by
    rintro rfl
    exact rxb (mem_nbr.mp hz)
  rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne za zb] at he
  exact za (inj hz (mem_nbr.mpr rxa) he)

end StrongRepair

namespace StrongRepair

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}
  {p : V → V} {R : V → V → Prop} {x y : V}

/-- Swapping two rows of a quiet set neither touches the conflict endpoints
nor introduces a conflict on any edge leaving the set. -/
lemma quiet_swap {α : Fin (2*D)} {c : V → Fin (2*D)} {F : Finset V}
    (fr : Frame D p R) (_xy : R x y) (df : Defect p R x y c) (hx : c x = α)
    (qf : Quiet p R c α F) {a b : V} (ha : a ∈ F) (hb : b ∈ F) :
    Defect p R x y (c ∘ Equiv.swap a b) := by
  have fixed {u : V} (hu : u ∉ F) : (c ∘ Equiv.swap a b) u = c u := by
    have ne (z : V) (hz : z ∈ F) : u ≠ z := by
      rintro rfl
      exact hu hz
    exact congrArg c (Equiv.swap_apply_of_ne_of_ne (ne a ha) (ne b hb))
  have xf : x ∉ F := fun h => qf.avoid x h hx
  have yf : y ∉ F := fun h => qf.avoid y h (df.2.1.symm.trans hx)
  refine ⟨swap_blocks df.1 (qf.block a ha b hb), ?_, ?_⟩
  · rw [fixed xf, fixed yf, df.2.1]
  have clear_edge {u v : V} (hu : u ∈ F) (uv : R u v) :
      (c ∘ Equiv.swap a b) u ≠ (c ∘ Equiv.swap a b) v := by
    have hv : v ∉ F := fun h => fr.1.2.2.1 u v uv (qf.block u hu v h)
    have moved : Equiv.swap a b u ∈ F := by
      by_cases ea : u = a
      · simpa [ea] using hb
      by_cases eb : u = b
      · simpa [eb] using ha
      rwa [Equiv.swap_apply_of_ne_of_ne ea eb]
    rw [fixed hv]
    exact (qf.clear u hu _ moved v uv).symm
  intro u v uv eq
  by_cases hu : u ∈ F
  · exact (clear_edge hu uv eq).elim
  by_cases hv : v ∈ F
  · exact (clear_edge hv (fr.1.2.1 u v uv) eq.symm).elim
  rw [fixed hu, fixed hv] at eq
  exact df.2.2 u v uv eq

/-- The two quiet sets in a guard give independent swaps. Applying
no-return to the specified neighbor and non-neighbor excludes the guard. -/
lemma protected_forbidden {α : Fin (2*D)} {c : V → Fin (2*D)} {P : Finset V}
    (fr : Frame D p R) (rig : Rigid D p R) (xy : R x y) (df : Defect p R x y c)
    (hx : c x = α) (guarded : Guarded p R c α P x) : False := by
  obtain ⟨F, G, _, _, qf, qg, pf, pg, fg, a, ag, b, bg, xa, xb⟩ := guarded
  have sg := quiet_swap fr xy df hx qg ag bg
  have fixed {z : V} (hz : z ∉ G) : (c ∘ Equiv.swap a b) z = c z := by
    have ne (v : V) (hv : v ∈ G) : z ≠ v := by
      rintro rfl
      exact hz hv
    exact congrArg c (Equiv.swap_apply_of_ne_of_ne (ne a ag) (ne b bg))
  have out {v : V} (hv : v ∈ F) : v ∉ G := fun h => pg v h (pf v hv)
  have quiet : Quiet p R (c ∘ Equiv.swap a b) α F := by
    refine ⟨qf.size, qf.block, ?_, ?_⟩
    · intro u hu
      rw [fixed (out hu)]
      exact qf.avoid u hu
    · intro u hu v hv w uw
      have wg : w ∉ G := fun h => fg u hu w h uw
      rw [fixed wg, fixed (out hv)]
      exact qf.clear u hu v hv w uw
  have hx' : (c ∘ Equiv.swap a b) x = α :=
    (fixed (show x ∉ G from fun h => pg x h rfl)).trans hx
  have nz : c a ≠ c b := by
    intro he
    exact xb ((df.1 a b (qg.block a ag b bg) he) ▸ xa)
  refine no_return fr rig xy df qf.size ?_ ag bg xa xb pg fg ?_ sg ?_ nz
  · intro v hv
    refine ⟨pf v hv, ?_⟩
    rintro rfl
    exact qf.avoid _ hv hx
  · intro i hi j hj
    exact quiet_swap fr xy df hx qf hi hj
  · intro i hi j hj
    exact quiet_swap fr xy sg hx' quiet hi hj

end StrongRepair

/-!
# A shared blocker forces a saturated biclique

On a tight set, move one nonconflicting color from a row missing the
opposite endpoint onto a row meeting it. Every opposite row whose
color stays outside the forbidden set must now see the introduced
color. It did not see this color before, so it must meet the changed
row. This first shows that only one row misses the opposite endpoint.
A second swap, moving the defect, treats the original endpoint as well.
-/

namespace StrongRepair

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}
  {p : V → V} {R : V → V → Prop} {x y : V}
  {c : V → Fin (2 * D)} {S : Finset V} {T : Finset (Fin (2 * D))}

private lemma opposite_tight (fr : Frame D p R) (rig : Rigid D p R)
    (xy : R x y) (defc : Defect p R x y c) : ∃ U W, Tight p R y c U W :=
  rig y x (fr.1.2.1 _ _ xy) c
    ⟨defc.1, defc.2.1.symm, fun _ _ e h => (defc.2.2 _ _ e h).symm⟩

private lemma row_of_missing (hc : Blocks p c) (ht : Tight p R x c S T)
    {v : V} (hv : p v = p x) (hm : c v ∉ T) : v ∈ S := by
  have him : c v ∈ (S.erase x).image c := by
    rw [ht.1.2.2.2.2]
    exact mem_compl.mpr hm
  obtain ⟨u, hu, he⟩ := mem_image.mp him
  have h := (mem_erase.mp hu).2
  rwa [← hc u v ((ht.1.2.2.2.1 u h).1.trans hv.symm) he]

private lemma nbr_eq_palette (ht : Tight p R x c S T) :
    (nbr R x).image c = T :=
  (ht.2.2.2 x ht.1.1).1

omit [Fintype V] in
private lemma swap_retains_absence {L : Finset V} {a b : V} {d : Fin (2 * D)}
    (h : d ∉ L.image c) (ha : c a ≠ d) (hb : c b ≠ d) :
    d ∉ L.image (c ∘ Equiv.swap a b) := by
  intro H
  obtain ⟨z, hz, he⟩ := mem_image.mp H
  by_cases hza : z = a
  · subst z
    exact hb (by simpa using he)
  by_cases hzb : z = b
  · subst z
    exact ha (by simpa using he)
  exact h (mem_image.mpr ⟨z, hz, by simpa [Equiv.swap_apply_of_ne_of_ne hza hzb] using he⟩)

/-- A swap preserving the defect transfers the new neighbor color to
every opposite row whose color remains outside the forbidden set. -/
lemma swap_forces_edge (fr : Frame D p R) (rig : Rigid D p R)
    (xy : R x y) (defc : Defect p R x y c) {a b v : V}
    (post : Defect p R x y (c ∘ Equiv.swap a b))
    (ay : R a y) (by' : ¬ R b y) (hby : p b ≠ p y) (hv : p v = p y)
    (mb : c b ∉ (nbr R y).image c) (mv : c v ∉ (nbr R y).image c)
    (vb : c v ≠ c b) : R a v := by
  obtain ⟨U,W,t⟩ := opposite_tight fr rig xy defc
  have vu : v ∈ U := row_of_missing defc.1 t hv (by rwa [← nbr_eq_palette t])
  have bm : c b ∉ (nbr R v).image c := by
    rw [(t.2.2.2 v vu).1, ← nbr_eq_palette t]
    exact mb
  have va : v ≠ a := fun e => fr.1.2.2.1 _ _ ay (e ▸ hv)
  have vn : v ≠ b := fun e => hby (e ▸ hv)
  let c' := c ∘ Equiv.swap a b
  have ev : c' v = c v := by simp [c', Equiv.swap_apply_of_ne_of_ne va vn]
  obtain ⟨U',W',t'⟩ := opposite_tight fr rig xy post
  have vu' : v ∈ U' := by
    apply row_of_missing post.1 t' hv
    rw [← nbr_eq_palette t']
    change c' v ∉ (nbr R y).image c'
    rw [ev]
    intro hm
    obtain ⟨w, hw, he⟩ := mem_image.mp hm
    by_cases wa : w = a
    · subst w
      exact vb (by simpa [c'] using he.symm)
    have wb : w ≠ b := by
      rintro rfl
      exact by' (fr.1.2.1 _ _ (mem_nbr.mp hw))
    exact mv (mem_image.mpr ⟨w, hw, by
      simpa [c', Equiv.swap_apply_of_ne_of_ne wa wb] using he⟩)
  have newColor : c b ∈ (nbr R v).image c' := by
    rw [show (nbr R v).image c' = W' from (t'.2.2.2 v vu').1, ← nbr_eq_palette t']
    exact mem_image.mpr ⟨a, mem_nbr.mpr (fr.1.2.1 _ _ ay), by simp⟩
  obtain ⟨w,hw,he⟩ := mem_image.mp newColor
  by_cases wa : w = a
  · subst w
    exact fr.1.2.1 _ _ (mem_nbr.mp hw)
  by_cases wb : w = b
  · subst w
    exact (bm (mem_image_of_mem _ hw)).elim
  exact (bm (mem_image.mpr ⟨w, hw, by
    simpa [c', Equiv.swap_apply_of_ne_of_ne wa wb] using he⟩)).elim

/-- A missed row has a color absent from the other endpoint's neighbors.
Otherwise a legal swap would put that color on two such neighbors. -/
private lemma missed_color (fr : Frame D p R) (rig : Rigid D p R)
    (xy : R x y) (defc : Defect p R x y c) (tight : Tight p R x c S T)
    {u b : V} (hu : u ∈ S) (hne : u ≠ x) (huy : R u y)
    (hb : b ∈ S) (hby : ¬ R b y) : c b ∉ (nbr R y).image c := by
  have bx : b ≠ x := by rintro rfl; contradiction
  have bu : b ≠ u := by rintro rfl; contradiction
  have post := free_swap fr xy defc tight hu hb hne bx
  obtain ⟨U,W,t⟩ := opposite_tight fr rig xy post
  intro hm
  obtain ⟨w, hw, he⟩ := mem_image.mp hm
  have wb : w ≠ b := by
    rintro rfl
    exact hby (fr.1.2.1 _ _ (mem_nbr.mp hw))
  have wu : w ≠ u := by
    rintro rfl
    exact bu (defc.1 _ _ ((tight.1.2.2.2.1 _ hb).1.trans
      (tight.1.2.2.2.1 _ hu).1.symm) he.symm)
  exact wu ((t.2.2.2 y t.1.1).2 hw (mem_nbr.mpr (fr.1.2.1 _ _ huy))
    (by simpa [Equiv.swap_apply_of_ne_of_ne wu wb] using he))

/-- Two distinct missed rows would force a neighbor of a forbidden
color into the first rectangle. -/
private lemma unique_missed (fr : Frame D p R) (rig : Rigid D p R)
    (xy : R x y) (defc : Defect p R x y c) (tight : Tight p R x c S T)
    {u b a : V} (hu : u ∈ S) (hne : u ≠ x) (huy : R u y)
    (hb : b ∈ S) (hby : ¬ R b y) (ha : a ∈ S) (hay : ¬ R a y) : a = b := by
  have bx : b ≠ x := by rintro rfl; contradiction
  have ax : a ≠ x := by rintro rfl; contradiction
  have mb := missed_color fr rig xy defc tight hu hne huy hb hby
  have ma := missed_color fr rig xy defc tight hu hne huy ha hay
  obtain ⟨U,W,t⟩ := opposite_tight fr rig xy defc
  have him : c a ∈ (U.erase y).image c := by
    rw [t.1.2.2.2.2, ← nbr_eq_palette t]
    exact mem_compl.mpr ma
  obtain ⟨v,hv,hc⟩ := mem_image.mp him
  have hp := (t.1.2.2.2.1 v (mem_erase.mp hv).2).1
  have bp : p b ≠ p y := by
    rw [(tight.1.2.2.2.1 _ hb).1]
    exact fr.1.2.2.1 _ _ xy
  by_contra ab
  have hcb : c a ≠ c b := fun e => ab (defc.1 _ _
    ((tight.1.2.2.2.1 _ ha).1.trans (tight.1.2.2.2.1 _ hb).1.symm) e)
  have post := free_swap fr xy defc tight hu hb hne bx
  have huv := swap_forces_edge fr rig xy defc post huy hby bp hp mb
    (by rwa [hc]) (by rwa [hc])
  apply tight_notin tight ha ax
  rw [← (tight.2.2.2 _ hu).1]
  exact mem_image.mpr ⟨v, mem_nbr.mpr huv, hc⟩

/-- Make u the defect row instead of x. This allows us to apply the
ordinary two-row swap argument to x as well. -/
private lemma first_contact (fr : Frame D p R) (rig : Rigid D p R)
    (xy : R x y) (defc : Defect p R x y c) (tight : Tight p R x c S T)
    {u b v : V} (hu : u ∈ S) (hne : u ≠ x) (huy : R u y)
    (hb : b ∈ S) (hby : ¬ R b y) (hv : p v = p y)
    (mb : c b ∉ (nbr R y).image c) (mv : c v ∉ (nbr R y).image c)
    (vb : c v ≠ c b) : R x v := by
  have bx : b ≠ x := by rintro rfl; contradiction
  have bu : b ≠ u := by rintro rfl; contradiction
  have vx : v ≠ x := fun e => fr.1.2.2.1 _ _ xy (e ▸ hv)
  have vu : v ≠ u := fun e => fr.1.2.2.1 _ _ huy (e ▸ hv)
  let c' := c ∘ Equiv.swap x u
  have hb' : c' b = c b := by simp [c', Equiv.swap_apply_of_ne_of_ne bx bu]
  have hv' : c' v = c v := by simp [c', Equiv.swap_apply_of_ne_of_ne vx vu]
  have hp := (tight.1.2.2.2.1 _ hu).1
  have bp := (tight.1.2.2.2.1 _ hb).1
  have post : Defect p R u y c' := active_swap fr xy defc tight hu huy defc.2.1.symm
  obtain ⟨S',T',t'⟩ := rig u y huy c' post
  have eq : T' = T := by
    rw [← nbr_eq_palette t', ← (tight.2.2.2 _ hu).1]
    apply image_congr
    intro w hw
    have un := fr.1.2.2.1 _ _ (mem_nbr.mp hw)
    have wx : w ≠ x := by rintro rfl; exact un hp
    have wu : w ≠ u := by rintro rfl; exact un rfl
    simp [c', Equiv.swap_apply_of_ne_of_ne wx wu]
  have hx' : x ∈ S' := row_of_missing post.1 t' hp.symm (by
    rw [eq]
    simpa [c'] using tight_notin tight hu hne)
  have hbs : b ∈ S' := row_of_missing post.1 t' (bp.trans hp.symm) (by
    rw [eq, hb']
    exact tight_notin tight hb bx)
  have post' := free_swap fr huy post t' hx' hbs hne.symm bu
  have inx : c x ∈ (nbr R y).image c :=
    mem_image_of_mem _ (mem_nbr.mpr (fr.1.2.1 _ _ xy))
  have inu : c u ∈ (nbr R y).image c :=
    mem_image_of_mem _ (mem_nbr.mpr (fr.1.2.1 _ _ huy))
  refine swap_forces_edge fr rig huy post post' xy hby
    (by rw [bp]; exact fr.1.2.2.1 _ _ xy) hv ?_ ?_ ?_
  · rw [hb']
    exact swap_retains_absence mb (fun e => mb (e ▸ inx)) (fun e => mb (e ▸ inu))
  · rw [hv']
    exact swap_retains_absence mv (fun e => mv (e ▸ inx)) (fun e => mv (e ▸ inu))
  · rwa [hb', hv']

/-- If a nondefect row in the rectangle touches the opposite defect
endpoint, the graph contains a complete saturated D by D component. -/
lemma active_biclique (fr : Frame D p R) (rig : Rigid D p R) (xy : R x y)
    (defc : Defect p R x y c) (tight : Tight p R x c S T) {u : V}
    (hu : u ∈ S) (hne : u ≠ x) (huy : R u y) : Biclique D p R := by
  classical
  have hx := tight.1.1
  have miss : ∃ b ∈ S, ¬ R b y := by
    by_contra! h
    have hs : S ⊆ nbr R y := fun b hb => mem_nbr.mpr (fr.1.2.1 _ _ (h b hb))
    have hle := (card_le_card hs).trans (fr.1.2.2.2 y)
    rw [tight.2.1] at hle
    omega
  obtain ⟨b, hb, hby⟩ := miss
  have bx : b ≠ x := by rintro rfl; contradiction
  have bp : p b ≠ p y := by
    rw [(tight.1.2.2.2.1 _ hb).1]
    exact fr.1.2.2.1 _ _ xy
  have mb := missed_color fr rig xy defc tight hu hne huy hb hby
  obtain ⟨U,W,t⟩ := opposite_tight fr rig xy defc
  have him : c b ∈ (U.erase y).image c := by
    rw [t.1.2.2.2.2, ← nbr_eq_palette t]
    exact mem_compl.mpr mb
  obtain ⟨z,hz,hc⟩ := mem_image.mp him
  have hzu := (mem_erase.mp hz).2
  let P := S.erase b
  let Q := U.erase z
  have hp : P.card = D := by rw [show P = S.erase b from rfl, card_erase_of_mem hb, tight.2.1]; omega
  have hq : Q.card = D := by rw [show Q = U.erase z from rfl, card_erase_of_mem hzu, t.2.1]; omega
  have cross : ∀ a ∈ P, ∀ v ∈ Q, R a v := by
    intro a ha v hv
    obtain ⟨ab,as'⟩ := mem_erase.mp ha
    obtain ⟨vz,vu⟩ := mem_erase.mp hv
    have ay : R a y := by
      by_contra hay
      exact ab (unique_missed fr rig xy defc tight hu hne huy hb hby as' hay)
    by_cases vy : v = y
    · rwa [vy]
    have vp := (t.1.2.2.2.1 _ vu).1
    have vb : c v ≠ c b := by
      intro e
      exact vz (defc.1 _ _ (vp.trans (t.1.2.2.2.1 _ hzu).1.symm) (e.trans hc.symm))
    have mv : c v ∉ (nbr R y).image c := by
      rw [nbr_eq_palette t]
      exact tight_notin t vu vy
    by_cases ax : a = x
    · subst a
      exact first_contact fr rig xy defc tight hu hne huy hb hby vp mb mv vb
    have post := free_swap fr xy defc tight as' hb ax bx
    exact swap_forces_edge fr rig xy defc post ay hby bp vp mb mv vb
  refine ⟨P,Q,hp,hq,p x,p y,fr.1.2.2.1 _ _ xy,?_,?_⟩
  · intro a ha
    refine ⟨(tight.1.2.2.2.1 _ (mem_erase.mp ha).2).1, Eq.symm ?_⟩
    exact eq_of_subset_of_card_le (fun v hv => mem_nbr.mpr (cross a ha v hv))
      ((fr.1.2.2.2 a).trans hq.ge)
  · intro v hv
    refine ⟨(t.1.2.2.2.1 _ (mem_erase.mp hv).2).1, Eq.symm ?_⟩
    exact eq_of_subset_of_card_le
      (fun a ha => mem_nbr.mpr (fr.1.2.1 _ _ (cross a ha v hv)))
      ((fr.1.2.2.2 v).trans hp.ge)

end StrongRepair

/-!
# A free set missed by the endpoint is missed by its entire tight set

Permutations of F do not change the neighborhood of x in color space.
At least one color of F lies outside this fixed set of forbidden colors.
Putting such a color on v excludes every edge to v from the tight set.
-/

namespace StrongRepair

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}
  {p : V → V} {R : V → V → Prop} {x y : V}

lemma tight_avoids {c : V → Fin (2 * D)} {S F : Finset V} {T : Finset (Fin (2 * D))}
    (fr : Frame D p R) (rig : Rigid D p R) (xy : R x y)
    (df : Defect p R x y c) (tt : Tight p R x c S T)
    (hF : F.card = D) (pf : ∀ u ∈ F, ∀ v ∈ F, p u = p v)
    (af : ∀ v ∈ F, c v ≠ c x) (sep : ∀ v ∈ F, p v ≠ p x)
    (nx : ∀ v ∈ F, ¬ R x v)
    (sw : ∀ i ∈ F, ∀ j ∈ F, Defect p R x y (c ∘ Equiv.swap i j)) :
    ∀ u ∈ S, ∀ v ∈ F, ¬ R u v := by
  classical
  have inj : Set.InjOn c (F : Set V) :=
    fun u hu v hv => df.1 u v (pf u hu v hv)
  have out : ∃ w ∈ F, c w ∉ T := by
    by_contra! h
    have sub : F.image c ⊆ T := by
      intro a ha
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
      exact h u hu
    have eq : F.image c = T := eq_of_subset_of_card_le sub (by
      rw [card_image_iff.mpr inj, hF, tt.2.2.1])
    obtain ⟨v, hv, he⟩ := mem_image.mp (show c x ∈ F.image c by rw [eq]; exact tt.1.2.1)
    exact af v hv he
  obtain ⟨w, hw, hwt⟩ := out
  intro u hu v hv huv
  have ux : u ≠ x := by rintro rfl; exact nx v hv huv
  have up := (tt.1.2.2.2.1 u hu).1
  have uw : u ≠ w := fun he => sep w hw (he ▸ up)
  have uv : u ≠ v := fr.1.2.2.1 _ _ huv ∘ congrArg p
  let c' := c ∘ Equiv.swap v w
  have post : Defect p R x y c' := sw v hv w hw
  obtain ⟨S',T',t'⟩ := rig x y xy c' post
  have eq : T' = T := by
    rw [← (t'.2.2.2 x t'.1.1).1, ← (tt.2.2.2 x tt.1.1).1]
    apply image_congr
    intro z hz
    have zv : z ≠ v := by rintro rfl; exact nx z hv (mem_nbr.mp hz)
    have zw : z ≠ w := by rintro rfl; exact nx z hw (mem_nbr.mp hz)
    simp [c', Equiv.swap_apply_of_ne_of_ne zv zw]
  have hm : c' u ∈ (S'.erase x).image c' := by
    rw [t'.1.2.2.2.2, eq]
    apply mem_compl.mpr
    simpa [c', Equiv.swap_apply_of_ne_of_ne uv uw] using tight_notin tt hu ux
  obtain ⟨z,hz,he⟩ := mem_image.mp hm
  have hz' := (mem_erase.mp hz).2
  have ze := post.1 z u ((t'.1.2.2.2.1 z hz').1.trans up.symm) he
  subst z
  apply hwt
  rw [← eq, ← (t'.2.2.2 u hz').1]
  exact mem_image.mpr ⟨v, mem_nbr.mpr huv, by simp [c']⟩

end StrongRepair

namespace StrongRepair

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}
  {p : V → V} {R : V → V → Prop} {x y : V}
  {c : V → Fin (2 * D)} {S : Finset V} {T : Finset (Fin (2 * D))}
  {X Y : V} {P Q : Finset V}

-- The non-conflict rows use every color outside the forbidden palette.
private lemma k_row (h : Tight p R x c S T) {d : Fin (2 * D)} (hd : d ∉ T) :
    ∃ u ∈ S, u ≠ x ∧ p u = p x ∧ c u = d := by
  have hm : d ∈ (S.erase x).image c := h.1.2.2.2.2.symm ▸ mem_compl.mpr hd
  obtain ⟨u, hu, hc⟩ := mem_image.mp hm
  obtain ⟨ne, us⟩ := mem_erase.mp hu
  exact ⟨u, us, ne, (h.1.2.2.2.1 u us).1, hc⟩

private lemma k_row_mem (h : Tight p R x c S T) (bc : Blocks p c)
    {u : V} (hp : p u = p x) (hd : c u ∉ T) : u ∈ S := by
  obtain ⟨v, hv, _, pv, cv⟩ := k_row h hd
  exact bc v u (pv.trans hp.symm) cv ▸ hv

omit [DecidableEq V] in
private lemma k_outside (bc : Blocks p c)
    (left : ∀ u ∈ P, p u = X ∧ nbr R u = Q)
    {u : V} (hp : p u = X) (hu : u ∉ P) : c u ∉ P.image c := by
  rintro hd
  obtain ⟨v, hv, eq⟩ := mem_image.mp hd
  exact hu (bc v u ((left v hv).1.trans hp.symm) eq ▸ hv)

-- A D+1 row rectangle meets the D vertices of the biclique in its block.
private lemma k_palette (fr : Frame D p R) (h : Tight p R x c S T)
    (hp : p x = X) (pc : P.card = D)
    (left : ∀ u ∈ P, p u = X ∧ nbr R u = Q) :
    T = Q.image c := by
  have hit : ¬ Disjoint S P := by
    intro disj
    have sub : S ∪ P ⊆ univ.filter fun v => p v = X := by
      intro v hv
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hv with hs | hP
      · exact (h.1.2.2.2.1 v hs).1.trans hp
      · exact (left v hP).1
    have upper := (card_le_card sub).trans (fr.1.1 X)
    rw [card_union_of_disjoint disj, pc, h.2.1] at upper
    omega
  obtain ⟨u, us, up⟩ := not_disjoint_iff.mp hit
  rw [← (h.2.2.2 u us).1, (left u up).2]

private lemma k_change (fr : Frame D p R) (rig : Rigid D p R)
    (pc : P.card = D) (qc : Q.card = D) (ne : X ≠ Y)
    (left : ∀ u ∈ P, p u = X ∧ nbr R u = Q)
    (right : ∀ v ∈ Q, p v = Y ∧ nbr R v = P)
    {a z q u : V} (pa : p a = X) (na : a ∉ P) (az : R a z)
    (defc : Defect p R a z c) (hy : y ∈ Q) (cy : c y = c a)
    (hq : q ∈ Q) (qy : q ≠ y) (hu : u ∈ P) :
    ∃ w, p w = X ∧ c w = c q ∧ ∀ v ∈ P, c v ∈ (nbr R w).image c ↔ v = u := by
  have py := (right y hy).1
  have pq := (right q hq).1
  have pu := (left u hu).1
  have apart {i j : V} (pi : p i = X) (pj : p j = Y) : i ≠ j :=
    fun e => ne (pi.symm.trans ((congrArg p e).trans pj))
  have cross (v : V) (hv : v ∈ P) (t : V) (ht : t ∈ Q) : R v t :=
    mem_nbr.mp (by rw [(left v hv).2]; exact ht)
  have sep (v : V) (hv : v ∈ P) : c v ∉ Q.image c := by
    intro hd
    obtain ⟨t, ht, eq⟩ := mem_image.mp hd
    rcases defc.2.2 v t (cross v hv t ht) eq.symm with ⟨va, _⟩ | ⟨_, ta⟩
    · exact na (va ▸ hv)
    · exact apart pa (right t ht).1 ta.symm
  -- Move the conflict from the extra row a into any chosen row u of P.
  obtain ⟨S, T, h⟩ := rig a z az c defc
  have us := k_row_mem h defc.1 (pu.trans pa.symm)
    (by rw [k_palette fr h pa pc left]; exact sep u hu)
  let f := c ∘ Equiv.swap a u
  have uy := cross u hu y hy
  have df : Defect p R u y f := active_swap fr az defc h us uy cy
  have rev : Defect p R y u f :=
    ⟨df.1, df.2.1.symm, fun i j e eq => (df.2.2 i j e eq).symm⟩
  have yu := fr.1.2.1 _ _ uy
  have fQ (v : V) (hv : v ∈ Q) : f v = c v := by
    have pv := (right v hv).1
    simp [f, Equiv.swap_apply_of_ne_of_ne (apart pa pv).symm (apart pu pv).symm]
  have fa : f a = c u := by simp [f]
  -- The opposite block has a free row b with the old color of u.
  obtain ⟨U, W, g⟩ := rig y u yu f rev
  have palette := k_palette fr g py qc right
  obtain ⟨b, bs, by', pb', fb⟩ := k_row g (d := f a)
    (by rw [palette]; exact k_outside df.1 left pa na)
  have pb := pb'.trans py
  have nb : b ∉ Q := fun hb => sep u hu (mem_image.mpr
    ⟨b, hb, (fQ b hb).symm.trans (fb.trans fa)⟩)
  have qs : q ∈ U := by
    apply k_row_mem g df.1 (pq.trans py.symm)
    rw [palette]
    intro hd
    obtain ⟨v, hv, eq⟩ := mem_image.mp hd
    rcases df.2.2 v q (cross v hv q hq) eq with ⟨_, ey⟩ | ⟨_, eu⟩
    · exact qy ey
    · exact apart pu pq eu.symm
  -- Swap b and q without disturbing the conflict. The color of q now
  -- forces a row w in the first block whose neighbors see the new palette.
  let k := f ∘ Equiv.swap b q
  have dk : Defect p R y u k := free_swap fr yu rev g bs qs by' qy
  have rk : Defect p R u y k :=
    ⟨dk.1, dk.2.1.symm, fun i j e eq => (dk.2.2 i j e eq).symm⟩
  have kb : k b = c q := by simp [k, fQ q hq]
  have kq : k q = c u := by simp [k, fb, fa]
  have kX (v : V) (pv : p v = X) : k v = f v := by
    simp [k, Equiv.swap_apply_of_ne_of_ne (apart pv pb) (apart pv pq)]
  obtain ⟨M, N, t⟩ := rig u y uy k rk
  have pal := k_palette fr t pu pc left
  obtain ⟨w, ws, wu, pw', kw⟩ := k_row t (d := k b)
    (by rw [pal]; exact k_outside dk.1 right pb nb)
  have pw := pw'.trans pu
  have wa : w ≠ a := by
    intro e
    exact sep u hu (mem_image.mpr ⟨q, hq, by
      rw [← kb, ← kw, e, kX a pa, fa]⟩)
  have cw : c w = c q := by
    rw [← kb, ← kw, kX w pw]
    simp [f, Equiv.swap_apply_of_ne_of_ne wa wu]
  have nw : w ∉ P := fun hw => sep w hw (mem_image.mpr ⟨q, hq, cw.symm⟩)
  -- None of the four recolored vertices is adjacent to w.
  have unchanged : (nbr R w).image c = (nbr R w).image k := by
    apply image_congr
    intro v hv
    have wv := mem_nbr.mp hv
    have diff := fr.1.2.2.1 _ _ wv
    have va : v ≠ a := fun e => diff (pw.trans (pa.symm.trans (congrArg p e.symm)))
    have vu : v ≠ u := fun e => diff (pw.trans (pu.symm.trans (congrArg p e.symm)))
    have vb : v ≠ b := by
      rintro rfl
      rcases rk.2.2 w v wv kw with ⟨eq, _⟩ | ⟨eq, _⟩
      · exact wu eq
      · exact apart pw py eq
    have vq : v ≠ q := by
      rintro rfl
      exact nw (by rw [← (right v hq).2]; exact mem_nbr.mpr (fr.1.2.1 _ _ wv))
    simp [k, f, Equiv.swap_apply_of_ne_of_ne vb vq, Equiv.swap_apply_of_ne_of_ne va vu]
  refine ⟨w, pw, cw, fun v hv => ?_⟩
  rw [unchanged, (t.2.2.2 w ws).1, pal]
  constructor
  · intro hd
    obtain ⟨s, hs, eq⟩ := mem_image.mp hd
    by_cases sq : s = q
    · rw [sq, kq] at eq
      exact defc.1 v u ((left v hv).1.trans pu.symm) eq.symm
    · have sb : s ≠ b := fun e => nb (e ▸ hs)
      have ks : k s = c s := by
        simp [k, Equiv.swap_apply_of_ne_of_ne sb sq, fQ s hs]
      exact (sep v hv (mem_image.mpr ⟨s, hs, ks.symm.trans eq⟩)).elim
  · rintro rfl
    exact mem_image.mpr ⟨q, hq, kq⟩

lemma no_biclique (hd : 2 ≤ D) (fr : Frame D p R) (rig : Rigid D p R)
    (bk : Biclique D p R) : False := by
  obtain ⟨P, Q, pc, qc, X, Y, ne, left, right⟩ := bk
  obtain ⟨x, hx, v, hv, xv⟩ := one_lt_card.mp (show 1 < P.card by omega)
  obtain ⟨q, hq, y, hy, qy⟩ := one_lt_card.mp (show 1 < Q.card by omega)
  have px := (left x hx).1
  have py := (right y hy).1
  have xy : R x y := mem_nbr.mp (by rw [(left x hx).2]; exact hy)
  obtain ⟨c, defc⟩ := fr.2.2.1 x y xy
  obtain ⟨S, T, h⟩ := rig x y xy c defc
  -- Move the conflict outside P so that either x or v may receive it next.
  obtain ⟨a, ha, na⟩ := exists_mem_notMem_of_card_lt_card
    (show P.card < S.card by rw [pc, h.2.1]; omega)
  have pa := (h.1.2.2.2.1 a ha).1.trans px
  obtain ⟨z, hz, cz⟩ := mem_image.mp ((h.1.2.2.2.1 a ha).2 h.1.2.1)
  have az := mem_nbr.mp hz
  let f := c ∘ Equiv.swap x a
  have df : Defect p R a z f := active_swap fr xy defc h ha az cz
  have yx : y ≠ x := fun e => ne (px.symm.trans ((congrArg p e.symm).trans py))
  have ya : y ≠ a := fun e => ne (pa.symm.trans ((congrArg p e.symm).trans py))
  have fy : f y = f a := by
    simp [f, Equiv.swap_apply_of_ne_of_ne yx ya, defc.2.1]
  have step := fun u hu => k_change fr rig pc qc ne left right pa na az df hy fy hq qy
    (u := u) hu
  -- Both choices identify the same row by its block and color, yet
  -- prescribe different palettes for that row in the same coloring f.
  obtain ⟨w, pw, cw, wx⟩ := step x hx
  obtain ⟨t, pt, ct, tv⟩ := step v hv
  have wt := df.1 w t (pw.trans pt.symm) (cw.trans ct.symm)
  subst t
  exact xv ((tv x hx).mp ((wx x hx).mpr rfl))

end StrongRepair

namespace StrongRepair

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}
  {p : V → V} {R : V → V → Prop} {x : V}

-- Swapping the active row within its rectangle leaves every external
-- neighborhood unchanged. The same rectangle works at the new row.
lemma tight_move {c : V → Fin (2*D)} {S : Finset V} {T : Finset (Fin (2*D))}
    (fr : Frame D p R) (tt : Tight p R x c S T) {u : V} (hu : u ∈ S) :
    Tight p R u (c ∘ Equiv.swap x u) S T := by
  have hx := tt.1.1
  have block (v : V) (hv : v ∈ S) := (tt.1.2.2.2.1 v hv).1
  have fixed (v : V) (hv : v ∈ S) (w : V) (hw : w ∈ nbr R v) :
      (c ∘ Equiv.swap x u) w = c w := by
    have ne := fr.1.2.2.1 v w (mem_nbr.mp hw)
    have wx : w ≠ x := by rintro rfl; exact ne (block v hv)
    have wu : w ≠ u := by rintro rfl; exact ne ((block v hv).trans (block w hu).symm)
    simp [Equiv.swap_apply_of_ne_of_ne wx wu]
  have palette (v : V) (hv : v ∈ S) :
      (nbr R v).image (c ∘ Equiv.swap x u) = T :=
    (image_congr (fixed v hv)).trans (tt.2.2.2 v hv).1
  have stable (v : V) (hv : v ∈ S) : Equiv.swap x u v ∈ S := by
    by_cases vx : v = x
    · simpa [vx] using hu
    by_cases vu : v = u
    · simpa [vu] using hx
    rwa [Equiv.swap_apply_of_ne_of_ne vx vu]
  refine ⟨⟨hu, ?_, tt.1.2.2.1, ?_, ?_⟩, tt.2.1, tt.2.2.1, ?_⟩
  · simpa using tt.1.2.1
  · intro v hv
    exact ⟨(block v hv).trans (block u hu).symm, (palette v hv).ge⟩
  · rw [← tt.1.2.2.2.2]
    ext d
    constructor
    · intro hd
      obtain ⟨v, hv, eq⟩ := mem_image.mp hd
      obtain ⟨vu, vs⟩ := mem_erase.mp hv
      have nx : Equiv.swap x u v ≠ x := fun h =>
        vu ((Equiv.swap x u).injective (h.trans (Equiv.swap_apply_right x u).symm))
      exact mem_image.mpr ⟨_, mem_erase.mpr ⟨nx, stable v vs⟩, eq⟩
    · intro hd
      obtain ⟨v, hv, eq⟩ := mem_image.mp hd
      obtain ⟨vx, vs⟩ := mem_erase.mp hv
      have nu : Equiv.swap x u v ≠ u := fun h =>
        vx ((Equiv.swap x u).injective (h.trans (Equiv.swap_apply_left x u).symm))
      exact mem_image.mpr ⟨_, mem_erase.mpr ⟨nu, stable v vs⟩, by simpa using eq⟩
  · intro v hv
    refine ⟨palette v hv, ?_⟩
    intro a ha b hb eq
    exact (tt.2.2.2 v hv).2 ha hb
      ((fixed v hv a ha).symm.trans (eq.trans (fixed v hv b hb)))

lemma tight_quiet {c : V → Fin (2*D)} {S : Finset V} {T : Finset (Fin (2*D))}
    (tt : Tight p R x c S T) : Quiet p R c (c x) (S.erase x) := by
  have outside (u : V) (hu : u ∈ S.erase x) : c u ∉ T :=
    tight_notin tt (mem_erase.mp hu).2 (mem_erase.mp hu).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_erase_of_mem tt.1.1, tt.2.1, Nat.add_sub_cancel]
  · intro u hu v hv
    exact (tt.1.2.2.2.1 u (mem_erase.mp hu).2).1.trans
      (tt.1.2.2.2.1 v (mem_erase.mp hv).2).1.symm
  · intro u hu eq
    exact outside u hu (eq.symm ▸ tt.1.2.1)
  · intro u hu v hv w uw eq
    apply outside v hv
    rw [← eq, ← (tt.2.2.2 u (mem_erase.mp hu).2).1]
    exact mem_image_of_mem c (mem_nbr.mpr uw)

end StrongRepair

namespace StrongRepair

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}
  {p : V → V} {R : V → V → Prop}

-- Distinct holders of a color are in distinct blocks. If all rows of
-- their certificates were blocked by those same holders, the rows alone
-- would use their full neighbor capacity, leaving no room for r.
lemma count_escape {c₀ : V → Fin (2*D)} {α : Fin (2*D)} {U : Finset V} {r : V}
    (fr : Frame D p R) (bc : Blocks p c₀) (hU : ∀ x ∈ U, c₀ x = α)
    (hr : r ∈ U) (hr₀ : ∃ y ∈ U, R r y)
    (F : V → Finset V)
    (rows : ∀ x ∈ U, (F x).card = D ∧
      ∀ u ∈ F x, p u = p x ∧ u ≠ x ∧ ∃ w, c₀ w = α ∧ R u w) :
    ∃ x ∈ U, ∃ u ∈ F x, ∃ w, c₀ w = α ∧ R u w ∧ w ∉ U := by
  have separate : (U : Set V).PairwiseDisjoint F := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro u ux uy
    exact ne (bc x y (((rows x hx).2 u ux).1.symm.trans ((rows y hy).2 u uy).1)
      ((hU x hx).trans (hU y hy).symm))
  have cap : (U.biUnion (nbr R)).card ≤ (U.biUnion F).card := by
    rw [card_biUnion separate]
    apply card_biUnion_le.trans
    exact sum_le_sum fun x hx => (fr.1.2.2.2 x).trans (rows x hx).1.ge
  have outside : r ∉ U.biUnion F := by
    intro h
    obtain ⟨x, hx, hxr⟩ := mem_biUnion.mp h
    obtain ⟨hp, ne, _⟩ := (rows x hx).2 r hxr
    exact ne (bc r x hp ((hU r hr).trans (hU x hx).symm))
  obtain ⟨y, hy, ry⟩ := hr₀
  have inside : r ∈ U.biUnion (nbr R) :=
    mem_biUnion.mpr ⟨y, hy, mem_nbr.mpr (fr.1.2.1 _ _ ry)⟩
  by_contra no
  have sub : U.biUnion F ⊆ U.biUnion (nbr R) := by
    intro u hu
    obtain ⟨x, hx, ux⟩ := mem_biUnion.mp hu
    obtain ⟨w, cw, uw⟩ := ((rows x hx).2 u ux).2.2
    have hw : w ∈ U := by
      by_contra hn
      exact no ⟨x, hx, u, ux, w, cw, uw, hn⟩
    exact mem_biUnion.mpr ⟨w, hw, mem_nbr.mpr (fr.1.2.1 _ _ uw)⟩
  exact outside ((eq_of_subset_of_card_le sub cap).symm ▸ inside)

end StrongRepair

namespace StrongRepair
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}
  {p : V → V} {R : V → V → Prop} {x y : V}

variable {c c₀ : V → Fin (2 * D)} {S P U : Finset V} {T : Finset (Fin (2*D))}
  {α : Fin (2*D)}

/-- A path to a current sole defect at x,y. P is the union of the groups
left free at earlier switches. Every original α-neighbor of P has already
been reached. All changed α-holders other than the immediate predecessor
have a witness preventing a return. -/
structure Trail (p : V → V) (R : V → V → Prop) (c₀ : V → Fin (2*D))
    (α : Fin (2*D)) (U : Finset V) (x y : V) (c : V → Fin (2*D))
    (S : Finset V) (T : Finset (Fin (2*D))) (P : Finset V) : Prop where
  edge : R x y
  df : Defect p R x y c
  col : c x = α
  tight : Tight p R x c S T
  away : ∀ v ∈ P, p v ≠ p x
  clear : ∀ u ∈ S, ∀ v ∈ P, ¬ R u v
  past : ∀ v ∈ P, ∃ z ∈ U, p v = p z
  closed : ∀ v ∈ P, ∀ w, R v w → c₀ w = α → w ∈ U
  groups : ∀ v ∈ P, ∃ F : Finset V, F ⊆ P ∧ v ∈ F ∧ Quiet p R c α F
  stable : ∀ w, c₀ w = α → w ∉ U → c w = α
  back : c₀ y = α → y ∈ U
  prev : c₀ y ≠ α → ∃ F : Finset V, F ⊆ P ∧ Quiet p R c α F ∧ ∀ v ∈ F, p v = p y
  protect : ∀ z, c z = α → c₀ z ≠ α → z ≠ y → Guarded p R c α P z

def Ready (p : V → V) (R : V → V → Prop) (c₀ : V → Fin (2*D))
    (α : Fin (2*D)) (U : Finset V) (x : V) : Prop :=
  ∃ y c S T P, Trail p R c₀ α U x y c S T P

lemma ready_mono {W : Finset V} (h : Ready p R c₀ α U x) (le : U ⊆ W) :
    Ready p R c₀ α W x := by
  obtain ⟨y, c, S, T, P, t⟩ := h
  refine ⟨y, c, S, T, P, {t with back := fun h' => le (t.back h'), past := ?_, closed := ?_, stable := ?_}⟩
  · intro v hv
    obtain ⟨z, hz, he⟩ := t.past v hv
    exact ⟨z, le hz, he⟩
  · exact fun v hv w hr he => le (t.closed v hv w hr he)
  · exact fun w he hw => t.stable w he (fun h' => hw (le h'))

lemma Quiet.preserve {F : Finset V} {u : V} (q : Quiet p R c α F)
    (fr : Frame D p R) (t : Trail p R c₀ α U x y c S T P)
    (hF : F ⊆ P) (hu : u ∈ S) :
    Quiet p R (c ∘ Equiv.swap x u) α F := by
  have outside (v : V) (hv : v ∈ F) : Equiv.swap x u v = v := by
    have h := t.away v (hF hv)
    apply Equiv.swap_apply_of_ne_of_ne
    · exact fun hvx => h (congrArg p hvx)
    · exact fun hvu => h ((congrArg p hvu).trans (t.tight.1.2.2.2.1 u hu).1)
  refine ⟨q.size, q.block, ?_, ?_⟩
  · intro v hv
    simpa only [Function.comp_apply, outside _ hv] using q.avoid v hv
  · intro v hv b hb w hvw
    have h : w ∉ S := fun hw => t.clear w hw v (hF hv) (fr.1.2.1 v w hvw)
    have hn : Equiv.swap x u w = w :=
      Equiv.swap_apply_of_ne_of_ne (fun he => h (he.symm ▸ t.tight.1.1)) (fun he => h (he.symm ▸ hu))
    simpa only [Function.comp_apply, hn, outside b hb] using q.clear v hv b hb w hvw

lemma Guarded.preserve {z u : V} (g : Guarded p R c α P z)
    (fr : Frame D p R) (t : Trail p R c₀ α U x y c S T P) (hu : u ∈ S) :
    Guarded p R (c ∘ Equiv.swap x u) α (P ∪ S.erase u) z := by
  obtain ⟨F,G,hF,hG,qf,qg,pf,pg,sep,rest⟩ := g
  exact ⟨F,G,hF.trans subset_union_left, hG.trans subset_union_left, qf.preserve fr t hF hu,
    qg.preserve fr t hG hu, pf, pg, sep, rest⟩

lemma unique_hit (fr : Frame D p R) (rig : Rigid D p R) (hd : 2 ≤ D)
    (xy : R x y) (df : Defect p R x y c) (tt : Tight p R x c S T)
    {u : V} (hu : u ∈ S) (hne : u ≠ x) : ¬R u y :=
  fun h => no_biclique hd fr rig (active_biclique fr rig xy df tt hu hne h)

/-- Every row except the current holder has an original α-neighbor.
Returning to an earlier changed holder would activate a guarded vertex. -/
lemma original_rows (fr : Frame D p R) (rig : Rigid D p R) (hd : 2 ≤ D)
    (t : Trail p R c₀ α U x y c S T P) :
    (S.erase x).card = D ∧ ∀ u ∈ S.erase x, p u = p x ∧ u ≠ x ∧
      ∃ w, c₀ w = α ∧ R u w := by
  refine ⟨by rw [card_erase_of_mem t.tight.1.1, t.tight.2.1]; omega, ?_⟩
  intro u hu
  obtain ⟨hu',hus⟩ := mem_erase.mp hu
  have hcol : c x ∈ (nbr R u).image c := (t.tight.1.2.2.2.1 u hus).2 t.tight.1.2.1
  obtain ⟨w, hw, hwc⟩ := mem_image.mp hcol
  have uw := mem_nbr.mp hw
  refine ⟨(t.tight.1.2.2.2.1 u hus).1, hu', w, ?_, uw⟩
  by_contra hw₀
  have hwy : w ≠ y := by
    rintro rfl
    exact unique_hit fr rig hd t.edge t.df t.tight hus hu' uw
  have guard := t.protect w (hwc.trans t.col) hw₀ hwy
  have df := active_swap fr t.edge t.df t.tight hus uw hwc
  have df' : Defect p R w u (c ∘ Equiv.swap x u) :=
    ⟨df.1, df.2.1.symm, fun i j r h => (df.2.2 i j r h).symm⟩
  have col : (c ∘ Equiv.swap x u) w = α := df.2.1.symm.trans (by simpa using t.col)
  exact protected_forbidden fr rig (fr.1.2.1 u w uw) df' col (guard.preserve fr t hus)

/-- The preceding holder is protected when we leave this block. -/
lemma new_guard (fr : Frame D p R) (rig : Rigid D p R) (hd : 2 ≤ D)
    (t : Trail p R c₀ α U x y c S T P) {u : V} (hu : u ∈ S) (hne : u ≠ x)
    (q : Quiet p R (c ∘ Equiv.swap x u) α (S.erase u)) (hy : c₀ y ≠ α) :
    Guarded p R (c ∘ Equiv.swap x u) α (P ∪ S.erase u) y := by
  obtain ⟨F,hF,qF,pF⟩ := t.prev hy
  have hx : x ∈ S.erase u := mem_erase.mpr ⟨hne.symm, t.tight.1.1⟩
  have ex : 1 < (S.erase u).card := by rw [q.size]; omega
  obtain ⟨b, hb, hbx⟩ := exists_mem_ne ex x
  refine ⟨F, S.erase u, hF.trans subset_union_left, subset_union_right,
    qF.preserve fr t hF hu, q, pF, ?_, ?_, x, hx, b, hb, fr.1.2.1 _ _ t.edge, ?_⟩
  · intro v hv h
    exact fr.1.2.2.1 x y t.edge (((t.tight.1.2.2.2.1 v (mem_of_mem_erase hv)).1).symm.trans h)
  · exact fun i hi j hj h => t.clear j (mem_of_mem_erase hj) i (hF hi) (fr.1.2.1 _ _ h)
  · exact fun h => unique_hit fr rig hd t.edge t.df t.tight (mem_of_mem_erase hb) hbx
      (fr.1.2.1 _ _ h)

/-- Enlarge the reached set by every original α-neighbor of one
rectangle. All these new vertices can be reached in one switch. -/
lemma advance (fr : Frame D p R) (rig : Rigid D p R) (hd : 2 ≤ D)
    (bc : Blocks p c₀) (hU : ∀ i ∈ U, c₀ i = α) (hx : x ∈ U)
    (t : Trail p R c₀ α U x y c S T P) {W : Finset V} (le : U ⊆ W)
    (hw : ∀ i ∈ S, ∀ v, R i v → c₀ v = α → v ∈ W)
    {u w : V} (hu : u ∈ S) (un : u ≠ x) (uw : R u w) (cw : c₀ w = α)
    (nw : w ∉ U) : Ready p R c₀ α W w := by
  let d := c ∘ Equiv.swap x u
  let L := P ∪ S.erase u
  have hcw := t.stable w cw nw
  have newdef : Defect p R u w d := active_swap fr t.edge t.df t.tight hu uw (hcw.trans t.col.symm)
  have df : Defect p R w u d :=
    ⟨newdef.1, newdef.2.1.symm, fun i j r h => (newdef.2.2 i j r h).symm⟩
  have wu := fr.1.2.1 _ _ uw
  have cu : d u = α := by simpa [d] using t.col
  have col := df.2.1.trans cu
  obtain ⟨B, A, tt⟩ := rig w u wu d df
  have ts : Tight p R u d S T := tight_move fr t.tight hu
  have q : Quiet p R d α (S.erase u) := cu ▸ tight_quiet ts
  have past (v : V) (hv : v ∈ L) : ∃ z ∈ U, p v = p z := by
    rcases mem_union.mp hv with h|h
    · exact t.past v h
    · exact ⟨x, hx, (t.tight.1.2.2.2.1 v (mem_of_mem_erase h)).1⟩
  have away (v : V) (hv : v ∈ L) : p v ≠ p w := by
    intro eq
    obtain ⟨z, hz, hvz⟩ := past v hv
    have ez : w = z := bc _ _ (eq.symm.trans hvz) (cw.trans (hU z hz).symm)
    exact nw (ez.symm ▸ hz)
  have groups (v : V) (hv : v ∈ L) : ∃ F : Finset V, F ⊆ L ∧ v ∈ F ∧ Quiet p R d α F := by
    rcases mem_union.mp hv with hh|hh
    · obtain ⟨F, hf, hvf, qf⟩ := t.groups v hh
      exact ⟨F, hf.trans subset_union_left, hvf, qf.preserve fr t hf hu⟩
    · exact ⟨S.erase u, subset_union_right, hh, q⟩
  have nx (v : V) (hv : v ∈ L) : ¬R w v := by
    intro hvw
    rcases mem_union.mp hv with h|h
    · exact nw (t.closed v h w (fr.1.2.1 _ _ hvw) cw)
    · exact unique_hit fr rig hd uw newdef ts (mem_of_mem_erase h) (mem_erase.mp h).1
        (fr.1.2.1 _ _ hvw)
  refine ⟨u,d,B,A,L, ⟨wu, df, col, tt, away, ?_, ?_, ?_, groups, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi v hv
    obtain ⟨F, hF, hvF, qF⟩ := groups v hv
    exact tight_avoids fr rig wu df tt qF.size qF.block
      (fun j hj he => qF.avoid j hj (he.trans col)) (fun j hj => away j (hF hj))
      (fun j hj => nx j (hF hj)) (fun _ a _ b => quiet_swap fr wu df col qF a b) i hi v hvF
  · intro v hv
    obtain ⟨z,hz,pz⟩ := past v hv
    exact ⟨z, le hz, pz⟩
  · intro v hv j hvj hj
    rcases mem_union.mp hv with h|h
    · exact le (t.closed v h j hvj hj)
    · exact hw v (mem_of_mem_erase h) j hvj hj
  · intro z hz hn
    have ez : z ≠ x := by rintro rfl; exact hn (le hx)
    have eu : z ≠ u := by
      rintro rfl
      exact un (bc _ _ (t.tight.1.2.2.2.1 z hu).1 (hz.trans (hU x hx).symm))
    unfold d
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ez eu]
    exact t.stable z hz (fun hz' => hn (le hz'))
  · intro hcu
    exact False.elim (un (bc _ _ (t.tight.1.2.2.2.1 u hu).1 (hcu.trans (hU x hx).symm)))
  · intro _
    refine ⟨S.erase u, subset_union_right, q, ?_⟩
    exact fun v hv => (t.tight.1.2.2.2.1 v (mem_of_mem_erase hv)).1.trans
      (t.tight.1.2.2.2.1 u hu).1.symm
  · intro z hz hz₀ hzu
    by_cases eq : z = y
    · subst z
      exact new_guard fr rig hd t hu un q hz₀
    have ez : z ≠ x := fun e => hz₀ (e.symm ▸ hU x hx)
    simp only [d, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ez hzu] at hz
    exact (t.protect z hz hz₀ eq).preserve fr t hu

lemma start_ready {r s : V} (rig : Rigid D p R) (rs : R r s)
    (df : Defect p R r s c₀) (cr : c₀ r = α) (U : Finset V) (hs : s ∈ U) :
    Ready p R c₀ α U r := by
  obtain ⟨B, A, tt⟩ := rig r s rs c₀ df
  refine ⟨s,c₀,B,A,∅,⟨rs,df,cr,tt,?_,?_,?_,?_,?_,fun _ h _ => h,fun _ => hs,?_,?_⟩⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · exact fun h => (h (df.2.1.symm.trans cr)).elim
  · exact fun _ h h' => (h' h).elim

/-- A maximal collection of reachable original holders has at least D
other rows per block. The initial edge supplies one additional row.
The degree bound forces an exit, contradicting maximality. -/
theorem regular_good (hd : 1 ≤ D) (fr : Frame D p R) (rig : Rigid D p R) :
    Good D p R := by
  classical
  by_cases hone : D = 1
  · subst D
    exact one_good fr
  have hD : 2 ≤ D := by omega
  obtain ⟨r,s,rs⟩ := fr.2.1
  obtain ⟨c₀,df⟩ := fr.2.2.1 r s rs
  let α := c₀ r
  let fam : Set (Finset V) := {U | r ∈ U ∧ s ∈ U ∧
    (∀ x ∈ U, c₀ x = α) ∧ ∀ x ∈ U, Ready p R c₀ α U x}
  have init : ({r,s} : Finset V) ∈ fam := by
    refine ⟨by simp, by simp, ?_, ?_⟩
    · simp only [mem_insert, mem_singleton]
      rintro v (rfl|rfl)
      · rfl
      · exact df.2.1.symm
    · intro v hv
      rcases mem_insert.mp hv with eq|eq
      · subst v
        exact start_ready rig rs df rfl _ (by simp)
      · have es := mem_singleton.mp eq
        subst v
        exact start_ready rig (fr.1.2.1 _ _ rs)
          ⟨df.1,df.2.1.symm,fun i j e h => (df.2.2 i j e h).symm⟩ df.2.1.symm _ (by simp)
  obtain ⟨U, ⟨hr,hs,hcol,hready⟩, hmax⟩ := (Set.toFinite fam).exists_maximal ⟨_,init⟩
  let _ : Nonempty V := ⟨r⟩
  choose! y c S T P ht using (show ∀ x ∈ U, ∃ y c S T P,
    Trail p R c₀ α U x y c S T P from hready)
  obtain ⟨x, hx, u, hu, w, cw, huw, nw⟩ := count_escape fr df.1 hcol hr ⟨s,hs,rs⟩
    (fun x => (S x).erase x) (fun x hx => original_rows fr rig hD (ht x hx))
  let W := U ∪ (univ.filter fun v => c₀ v = α ∧ ∃ i ∈ S x, R i v)
  have le : U ⊆ W := subset_union_left
  have hit (i : V) (hi : i ∈ S x) (v : V) (hiv : R i v) (cv : c₀ v = α) : v ∈ W :=
    mem_union_right _ (mem_filter.mpr ⟨mem_univ _, cv, i, hi, hiv⟩)
  have mem : W ∈ fam := by
    refine ⟨le hr,le hs,?_,?_⟩
    · intro z hz
      rcases mem_union.mp hz with h|h
      · exact hcol _ h
      · exact (mem_filter.mp h).2.1
    · intro z hz
      by_cases old : z ∈ U
      · exact ready_mono (hready _ old) le
      obtain ⟨_, cz, i, hi, hiz⟩ := mem_filter.mp ((mem_union.mp hz).resolve_left old)
      by_cases e : i = x
      · subst i
        have eq := (ht x hx).stable z cz old
        rcases (ht x hx).df.2.2 x z hiz ((ht x hx).col.trans eq.symm) with h|h
        · have ez : z ∈ U := by
            rw [h.2]
            exact (ht x hx).back (h.2 ▸ cz)
          exact ready_mono (hready _ ez) le
        · exact (fr.1.2.2.1 _ _ hiz (congrArg p h.2.symm)).elim
      exact advance fr rig hD df.1 hcol hx (ht x hx) le hit hi e hiz cz old
  exact (nw (hmax mem le (hit u (mem_of_mem_erase hu) w huw cw))).elim



end StrongRepair

theorem OMA.solution : OMA.R_opg_strong_colorability_R4.H2 := by
  intro V instV eqV D hd p R fr _reg rig
  exact StrongRepair.regular_good (p := p) (R := R) hd fr rig
