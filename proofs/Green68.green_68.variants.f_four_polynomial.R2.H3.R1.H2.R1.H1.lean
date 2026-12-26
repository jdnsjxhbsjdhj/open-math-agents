import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Polynomial

-- Credit: @eetswa7
-- Cover cubic lines by separating plane-rich and plane-poor threefolds.
-- The two main incidence counts are in sparse_cover and pencil_cover.
-- Elim.bound proves a cubic-quadratic intersection bound by elimination.
-- select_planes and triangle_pencil provide skew slices for skew_chart.
-- Interp.interpolate and six_lines close the local tangent-section bound.


namespace CubicLines
variable {k : Type} [Field k]

-- The coordinates of the gradient on a projective line are binary quadratics.
-- Normalize three smooth points to zero, infinity and one.
lemma constant_gradient {ι : Type} (a b c : ι → k)
    (ha : ∃ i, a i ≠ 0)
    (zero : ∀ i j, a i * b j = a j * b i)
    (inf : ∀ i j, c i * b j = c j * b i)
    (one : ∀ i j, (a i + b i + c i) * (b j + 2*c j) =
      (a j + b j + c j) * (b i + 2*c i))
    (two : (2:k) ≠ 0) :
    ∀ s t : k, ∃ r : k, ∀ j,
      s^2*a j + s*t*b j + t^2*c j = r*a j := by
  obtain ⟨i, hi⟩ := ha
  intro s t
  refine ⟨(s^2*a i + s*t*b i + t^2*c i) / a i, fun j => ?_⟩
  have h : a i * c j = a j * c i := by
    apply mul_left_cancel₀ two
    linear_combination one i j - zero i j + inf i j
  rw [div_mul_eq_mul_div, eq_div_iff hi]
  linear_combination s*t * zero i j + t^2 * h

open Finset
lemma sparse_lines {α : Type} [DecidableEq α] (p : ℕ) (hp : 0 < p)
    (G : Finset α) (S : Finset (Finset α))
    (size : G.card ≤ 4*p^3)
    (many : ∀ L ∈ S, p ≤ 2 * (G.filter fun x => x ∈ L).card)
    (few : ∀ x ∈ G, (S.filter fun L => x ∈ L).card ≤ 6) :
    S.card ≤ 48*p^2 := by
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = ∑ _L ∈ S, p := by simp
    _ ≤ ∑ L ∈ S, 2 * (G.filter fun x => x ∈ L).card := sum_le_sum many
    _ = 2 * ∑ x ∈ G, (S.filter fun L => x ∈ L).card := by
      rw [← mul_sum]
      congr 1
      have count {β : Type} (s : Finset β) (P : β → Prop) [DecidablePred P] : (s.filter P).card = ∑ x ∈ s, if P x then 1 else 0 := by simp
      simp only [count]
      rw [sum_comm]
    _ ≤ 2 * ∑ _x ∈ G, 6 := Nat.mul_le_mul_left _ (sum_le_sum few)
    _ = 2 * (G.card * 6) := by simp
    _ ≤ 2 * (4*p^3 * 6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ size)
    _ = _ := by ring
end CubicLines

namespace CubicLines
open Finset MvPolynomial OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1
abbrev Pt (p : ℕ) := Fin 4 → ZMod p
variable {p : ℕ} [Fact p.Prime]
noncomputable def locus (F : MvPolynomial (Fin 4) (ZMod p)) : Finset (Pt p) :=
  univ.filter fun x => eval x F = 0
def straight (L : Finset (Pt p)) := Collinear (ZMod p) (L : Set (Pt p))
noncomputable def lines (X : Finset (Pt p)) := by
  classical
  exact X.powerset.filter fun L => L.card = p ∧ straight L

lemma through (F : MvPolynomial (Fin 4) (ZMod p)) (x v : Pt p) (vn : v ≠ 0)
    (h : ∀ t : ZMod p, eval (x + t • v) F = 0) :
    ∃ L ∈ lines (locus F), x ∈ L := by
  classical
  let f := fun t : ZMod p => x + t • v
  refine ⟨univ.image f, ?_, mem_image.mpr ⟨0,mem_univ _,by simp [f]⟩⟩
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨t,_,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _,h t⟩
  · have inj : Function.Injective f := by
      intro s t e
      exact smul_left_injective (ZMod p) vn (add_left_cancel e)
    rw [card_image_of_injective _ inj,card_univ,ZMod.card]
  · refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨x,v,?_⟩
    intro y hy
    obtain ⟨t,_,rfl⟩ := mem_image.mp hy
    exact ⟨t,add_comm _ _⟩

def Covered (X : Finset (Pt p)) (n : ℕ) :=
  ∃ S : Finset (Finset (Pt p)), S.card ≤ n ∧ (∀ L ∈ S, straight L) ∧
    ∀ x ∈ X, ∃ L ∈ S, x ∈ L

lemma singles (X : Finset (Pt p)) : Covered X X.card := by
  refine ⟨X.image (fun x => {x}),card_image_le,?_,?_⟩
  · intro L h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    simpa [straight] using collinear_singleton (ZMod p) x
  · exact fun x hx => ⟨{x},mem_image_of_mem _ hx,mem_singleton_self _⟩

def Sparse (X : Finset (Pt p)) (b : ℕ) :=
  ∃ E : Finset (Pt p), E.card ≤ b*p^2 ∧
    ∀ L ∈ lines X, ¬ L ⊆ E →
      (L.filter fun x => 6 < ((lines X).filter fun M => x ∈ M).card).card ≤ b

lemma sparse_cover (X : Finset (Pt p)) (size : X.card ≤ 4*p^3)
    (b : ℕ) (large : 2*b ≤ p) (hs : Sparse X b) :
    Covered ((lines X).biUnion id) ((48+b)*p^2) := by
  classical
  obtain ⟨E,eb,he⟩ := hs
  let S := (lines X).filter fun L => ¬ L ⊆ E
  let d := fun x : Pt p => ((lines X).filter fun M => x ∈ M).card
  let G := X.filter fun x => d x ≤ 6
  have bound : S.card ≤ 48*p^2 := by
    apply sparse_lines p (Fact.out : p.Prime).pos G S ((card_filter_le ..).trans size)
    · intro L hl
      obtain ⟨hL,hout⟩ := mem_filter.mp hl
      obtain ⟨sub,sz,_⟩ := mem_filter.mp hL
      have bad := he L hL hout
      have split := card_filter_add_card_filter_not (s := L) (fun x => 6 < d x)
      have eq : (G.filter fun x => x ∈ L) = L.filter fun x => ¬ 6 < d x := by
        ext x
        simp only [G, mem_filter,not_lt]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨mem_powerset.mp sub h.1,h.2⟩,h.1⟩⟩
      rw [eq]
      change (L.filter fun x => 6 < d x).card ≤ b at bad
      omega
    · intro x hx
      apply le_trans _ (mem_filter.mp hx).2
      apply card_le_card
      intro M hm
      obtain ⟨m,e⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨(mem_filter.mp m).1,e⟩
  obtain ⟨T,ts,tc,te⟩ := singles E
  refine ⟨S ∪ T,?_,?_,?_⟩
  · rw [add_mul]
    exact (card_union_le ..).trans (Nat.add_le_add bound (ts.trans eb))
  · intro L hl
    rcases mem_union.mp hl with h|h
    · exact (mem_filter.mp (mem_filter.mp h).1).2.2
    · exact tc L h
  · intro x hx
    obtain ⟨L,hL,hx⟩ := mem_biUnion.mp hx
    by_cases e : L ⊆ E
    · obtain ⟨M,m,n⟩ := te x (e hx)
      exact ⟨M,mem_union_right _ m,n⟩
    exact ⟨L,mem_union_left _ (mem_filter.mpr ⟨hL,e⟩),hx⟩

-- Remove one exceptional member of the pencil, leaving p fibers.
def Pencil (X : Finset (Pt p)) :=
  ∃ (E : Finset (Pt p)) (Y : ZMod p → Finset (Pt p)),
    E.card ≤ 4*p^2 ∧ (∀ i, Covered (Y i) (3*p)) ∧
    ∀ x ∈ X, x ∈ E ∨ ∃ i, x ∈ Y i

lemma pencil_cover (X : Finset (Pt p)) (h : Pencil X) : Covered X (7*p^2) := by
  classical
  obtain ⟨E,Y,sz,cov,hit⟩ := h
  unfold Covered at cov
  choose S hs using cov
  obtain ⟨T,ht,ct,et⟩ := singles E
  refine ⟨T ∪ univ.biUnion S,?_,?_,?_⟩
  · have b : (univ.biUnion S).card ≤ 3*p^2 := by
      calc
        _ ≤ ∑ i, (S i).card := card_biUnion_le
        _ ≤ ∑ _i : ZMod p, 3*p := sum_le_sum fun i _ => (hs i).1
        _ = _ := by simp [ZMod.card]; ring
    exact (card_union_le ..).trans ((Nat.add_le_add (ht.trans sz) b).trans (by apply le_of_eq; ring))
  · intro L hl
    rcases mem_union.mp hl with a|a
    · exact ct L a
    obtain ⟨i,_,m⟩ := mem_biUnion.mp a
    exact (hs i).2.1 L m
  · intro x hx
    rcases hit x hx with e|⟨i,m⟩
    · obtain ⟨L,l,z⟩ := et x e
      exact ⟨L,mem_union_left _ l,z⟩
    obtain ⟨L,l,z⟩ := (hs i).2.2 x m
    exact ⟨L,mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,l⟩),z⟩

def Geometry (b : ℕ) :=
  ∀ (q : ℕ) [Fact q.Prime], 2*b ≤ q →
    ∀ F : MvPolynomial (Fin 4) (ZMod q), Irreducible F → F.totalDegree = 3 →
    (¬ ∃ a : Pt q, ∀ x, eval x F = 0 →
      ∀ t : ZMod q, eval (x + t • (x-a)) F = 0) →
    (¬ ∃ v : Pt q, v ≠ 0 ∧ ∀ x, eval x F = 0 →
      ∀ t : ZMod q, eval (x + t • v) F = 0) →
    Sparse (locus F) b ∨ Pencil (locus F)

theorem of_geometry (b : ℕ) (h : Geometry b) : H1 := by
  classical
  refine ⟨48+6*b,?_⟩
  intro q inst F irr deg cone cyl
  have size := zeros F irr.ne_zero deg.le
  suffices Covered ((lines (locus F)).biUnion id) ((48+6*b)*q^2) by
    obtain ⟨S,sz,sc,hit⟩ := this
    refine ⟨S,sz,sc,?_⟩
    rintro x ⟨v,vn,hv⟩
    obtain ⟨L,m,e⟩ := through F x v vn hv
    exact hit x (mem_biUnion.mpr ⟨L,m,e⟩)
  have liftCov : ∀ n, n ≤ (48+6*b)*q^2 → Covered (locus F) n →
      Covered ((lines (locus F)).biUnion id) ((48+6*b)*q^2) := by
    rintro n hn ⟨S,sz,sc,hit⟩
    refine ⟨S,sz.trans hn,sc,?_⟩
    intro x hx
    obtain ⟨L,m,e⟩ := mem_biUnion.mp hx
    exact hit x (mem_powerset.mp (mem_filter.mp m).1 e)
  by_cases big : 2*b ≤ q
  · rcases h q big F irr deg cone cyl with s|t
    · obtain ⟨S,sz,sc,hit⟩ := sparse_cover (locus F) (size.trans (by omega)) b big s
      exact ⟨S,sz.trans (Nat.mul_le_mul_right _ (by omega)),sc,hit⟩
    exact liftCov _ (Nat.mul_le_mul_right _ (by omega)) (pencil_cover _ t)
  apply liftCov _ _ (singles _)
  apply size.trans
  rw [show 3*q^3 = (3*q)*q^2 by ring]
  exact Nat.mul_le_mul_right _ (by omega)
end CubicLines

namespace CubicLines
open Finset
variable {k : Type} [Field k] {V W : Type}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

-- At a flat point x on a contained line, the mixed polar B(x,y)
-- is a multiple of the gradient B(x,x). Distinct tangents therefore
-- force the mixed polar to vanish.
lemma mixed_zero (B : V →ₗ[k] V →ₗ[k] W) (sym : ∀ x y, B x y = B y x)
    (x y : V) (hx : ∃ r : k, B x y = r • B x x)
    (hy : ∃ s : k, B y x = s • B y y)
    (diff : ∀ r : k, B x x ≠ r • B y y) : B x y = 0 := by
  obtain ⟨r,hr⟩ := hx
  obtain ⟨s,hs⟩ := hy
  by_cases e : r = 0
  · simp [hr,e]
  exfalso
  apply diff (r⁻¹*s)
  rw [mul_smul,← hs,sym y x,hr,inv_smul_smul₀ e]

lemma third_impossible (B : V →ₗ[k] V →ₗ[k] W)
    (x y z : V) (s t : k) (sn : s ≠ 0) (hz : z = s • x + t • y)
    (reg : B x x ≠ 0) (xy : B x y = 0) (xz : B x z = 0) : False := by
  rw [hz,map_add,map_smul,map_smul,xy,smul_zero,add_zero] at xz
  exact (smul_ne_zero sn reg) xz

variable {p : ℕ} [Fact p.Prime]
def rich (X : Finset (Pt p)) (x : Pt p) :=
  6 < ((lines X).filter fun M => x ∈ M).card

-- Count the exceptional and ordinary points of a line separately.
lemma affine_three {L : Finset (Pt p)} (h : straight L)
    (x y z : Pt p) (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L)
    (ne : x ≠ y) (zy : z ≠ y) :
    ∃ s t : ZMod p, s ≠ 0 ∧ s+t=1 ∧ z = s • x + t • y := by
  obtain ⟨u,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 h
  obtain ⟨a,ha⟩ := hv x hx
  obtain ⟨b,hb⟩ := hv y hy
  obtain ⟨c,hc⟩ := hv z hz
  change x = a • v + u at ha
  change y = b • v + u at hb
  change z = c • v + u at hc
  have ab : a-b ≠ 0 := sub_ne_zero.mpr fun e => ne (by rw [ha,hb,e])
  have cb : c-b ≠ 0 := sub_ne_zero.mpr fun e => zy (by rw [hc,hb,e])
  let s := (c-b)/(a-b)
  refine ⟨s,1-s,div_ne_zero cb ab,by ring,?_⟩
  have eq : s*a + (1-s)*b = c := by
    have e : s*(a-b) = c-b := div_mul_cancel₀ _ ab
    linear_combination e
  rw [ha,hb,hc,smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,
    ← add_smul,← add_smul,eq,show s+(1-s)=1 by ring,one_smul]

abbrev HomPt (p : ℕ) := Pt p × ZMod p
def liftPt (x : Pt p) : HomPt p := (x,1)
lemma sparse_of_polar {U : Type} [AddCommGroup U] [Module (ZMod p) U] (X E : Finset (Pt p)) (b : ℕ)
    (sz : E.card ≤ b*p^2)
    (cuts : ∀ L ∈ lines X, ¬ L ⊆ E → (L ∩ E).card + 2 ≤ b)
    (B : HomPt p →ₗ[ZMod p] HomPt p →ₗ[ZMod p] U)
    (sym : ∀ x y, B x y = B y x)
    (regular : ∀ x ∈ X, x ∉ E → B (liftPt x) (liftPt x) ≠ 0)
    (flat : ∀ L ∈ lines X, ∀ x ∈ L, x ∉ E → rich X x →
      ∀ y ∈ L, ∃ r : ZMod p, B (liftPt x) (liftPt y) = r • B (liftPt x) (liftPt x))
    (distinct : ∀ L ∈ lines X, ∀ x ∈ L, x ∉ E → rich X x →
      ∀ y ∈ L, y ∉ E → rich X y → x ≠ y → ∀ r : ZMod p,
        B (liftPt x) (liftPt x) ≠ r • B (liftPt y) (liftPt y)) :
    Sparse X b := by
  classical
  refine ⟨E,sz,?_⟩
  intro L hL out
  let A := L.filter fun x => 6 < ((lines X).filter fun M => x ∈ M).card
  let D := A \ E
  have prop : ∀ x ∈ D, x ∈ L ∧ x ∉ E ∧ rich X x := by
    intro x h
    obtain ⟨m,n⟩ := mem_sdiff.mp h
    exact ⟨(mem_filter.mp m).1,n,(mem_filter.mp m).2⟩
  have mixed : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → B (liftPt x) (liftPt y) = 0 := by
    intro x hx y hy ne
    obtain ⟨m,n,r⟩ := prop x hx
    obtain ⟨i,j,k⟩ := prop y hy
    exact mixed_zero B sym _ _ (flat L hL x m n r y i) (flat L hL y i j k x m)
      (distinct L hL x m n r y i j k ne)
  have small : D.card ≤ 2 := by
    by_contra! big
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (D.erase x).card by rw [card_erase_of_mem hx]; omega)
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((D.erase x).erase y).card by
      rw [card_erase_of_mem hy,card_erase_of_mem hx]; omega)
    obtain ⟨zy,hz⟩ := mem_erase.mp hz
    obtain ⟨zx,hz⟩ := mem_erase.mp hz
    obtain ⟨yx,hy⟩ := mem_erase.mp hy
    obtain ⟨sub,_,st⟩ := mem_filter.mp hL
    obtain ⟨m,n,_⟩ := prop x hx
    obtain ⟨s,t,sn,one,eq⟩ := affine_three st x y z m (prop y hy).1 (prop z hz).1 yx.symm zy
    apply third_impossible B (liftPt x) (liftPt y) (liftPt z) s t sn _
      (regular x (mem_powerset.mp sub m) n) (mixed x hx y hy yx.symm) (mixed x hx z hz zx.symm)
    exact Prod.ext eq (by simp [liftPt,one])
  have le : (A ∩ E).card ≤ (L ∩ E).card :=
    card_le_card (inter_subset_inter (filter_subset _ _) (Subset.refl _))
  have total : (A ∩ E).card + D.card = A.card := card_inter_add_card_sdiff A E
  have bd := cuts L hL out
  change A.card ≤ b
  omega
end CubicLines

namespace CubicLines
open Finset
variable {p : ℕ} [Fact p.Prime]
abbrev Form (p : ℕ) [Fact p.Prime] := HomPt p →ₗ[ZMod p] ZMod p
def inSection (Z : HomPt p → Prop) (g : Form p) (u : HomPt p) := Z u ∧ g u = 0
def vertex (Z : HomPt p → Prop) (g : Form p) (x : HomPt p) :=
  ∀ u, inSection Z g u → ∀ t : ZMod p, Z (u + t • x)

lemma span_plane (Z : HomPt p → Prop) (hom : ∀ u, Z u → ∀ t : ZMod p, Z (t • u))
    (g h : Form p) (x y z : HomPt p) (gx : g x = 0) (gy : g y = 0)
    (gz : inSection Z g z) (vx : vertex Z g x) (vy : vertex Z h y)
    (same : ∀ u, g u = 0 → h u = 0) (a b c : ZMod p) :
    inSection Z g (a • x + b • y + c • z) := by
  have zc : inSection Z g (c • z) := ⟨hom z gz.1 c, by simp [gz.2]⟩
  have ux := vx _ zc a
  have gu : g (c • z + a • x) = 0 := by simp [gz.2,gx]
  have uy := vy _ ⟨ux,same _ gu⟩ b
  refine ⟨?_,by simp [gx,gy,gz.2]⟩
  rwa [add_comm _ (c • z),← add_assoc]

lemma off_line {X L : Finset (Pt p)} (hl : L ∈ lines X) (x : Pt p) (r : rich X x) :
    ∃ M ∈ lines X, x ∈ M ∧ ∃ z ∈ M, z ∉ L := by
  classical
  by_contra! bad
  have sub : ((lines X).filter fun M => x ∈ M) ⊆ {L} := by
    intro M hm
    obtain ⟨m,i⟩ := mem_filter.mp hm
    exact mem_singleton.mpr (eq_of_subset_of_card_le (fun z hz => bad M m i z hz)
      (by rw [(mem_filter.mp m).2.1,(mem_filter.mp hl).2.1]))
  have le := card_le_card sub
  rw [card_singleton] at le
  unfold rich at r
  omega

-- A plane through two distinct lifted points of L and one point off L
-- cannot lie in a plane-free tangent inSection.
def planeFree (Z : HomPt p → Prop) (g : Form p) (L : Finset (Pt p)) (x : Pt p) :=
  ∀ y ∈ L, x ≠ y → ∀ z : Pt p, z ∉ L →
    ¬ ∀ a b c : ZMod p, inSection Z g (a • liftPt x + b • liftPt y + c • liftPt z)

lemma separate {X L : Finset (Pt p)} (hl : L ∈ lines X)
    (x y : Pt p) (hx : x ∈ L) (hy : y ∈ L) (ne : x ≠ y) (r : rich X x)
    (Z : HomPt p → Prop) (hom : ∀ u, Z u → ∀ t : ZMod p, Z (t • u))
    (g h : Form p) (vx : vertex Z g (liftPt x)) (vy : vertex Z h (liftPt y))
    (tangent : ∀ M ∈ lines X, x ∈ M → ∀ z ∈ M, inSection Z g (liftPt z))
    (free : planeFree Z g L x) :
    ¬ ∀ u, g u = 0 → h u = 0 := by
  intro same
  obtain ⟨M,m,i,z,j,k⟩ := off_line hl x r
  exact free y hy ne z k (span_plane Z hom g h _ _ _
    (tangent L hl hx x hx).2 (tangent L hl hx y hy).2 (tangent M m i z j) vx vy same)
end CubicLines

namespace CubicLines
open Finset
variable {p : ℕ} [Fact p.Prime]
abbrev Tri (p : ℕ) [Fact p.Prime] :=
  HomPt p →ₗ[ZMod p] HomPt p →ₗ[ZMod p] Form p
def cubicZero (T : Tri p) (x : HomPt p) := T x x x = 0
def flatAt (T : Tri p) (x : HomPt p) := ∀ u, T x x u = 0 → T x u u = 0

lemma homogeneous (T : Tri p) (x : HomPt p) (hx : cubicZero T x) (t : ZMod p) :
    cubicZero T (t • x) := by
  unfold cubicZero at *
  simp [hx]

variable (T : Tri p)
lemma kernel_multiple (f g : Form p) (ne : f ≠ 0) (h : ∀ y, f y = 0 → g y = 0) :
    ∃ r : ZMod p, g = r • f := by
  obtain ⟨u,hu⟩ : ∃ u, f u ≠ 0 := by
    by_contra! e
    exact ne (LinearMap.ext e)
  refine ⟨g u / f u, LinearMap.ext fun y => ?_⟩
  have e := h (f u • y - f y • u) (by simp [mul_comm])
  simp only [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at e
  change g y = g u / f u * f y
  rw [div_mul_eq_mul_div,eq_div_iff hu,mul_comm,e,mul_comm]

lemma polar_multiple (swap : ∀ a b c, T a b c = T a c b) (two : (2 : ZMod p) ≠ 0)
    (x y : HomPt p) (ne : T x x ≠ 0) (flat : flatAt T x) (hy : T x x y = 0) :
    ∃ r : ZMod p, T x y = r • T x x := by
  apply kernel_multiple _ _ ne
  intro u hu
  have h := flat (u+y) (by rw [map_add,hu,hy,add_zero])
  simp only [map_add,LinearMap.add_apply,flat u hu,flat y hy,swap x u y,zero_add,add_zero] at h
  exact (mul_eq_zero.mp (show 2 * T x y u = 0 by rw [two_mul]; exact h)).resolve_left two

lemma flat_vertex (sym : ∀ a b, T a b = T b a) (swap : ∀ a b c, T a b c = T a c b)
    (x : HomPt p) (hx : cubicZero T x) (flat : flatAt T x) :
    vertex (cubicZero T) (T x x) x := by
  rintro u ⟨hu,e⟩ t
  unfold cubicZero at *
  have a := flat u e
  have b : T u u x = 0 := by rw [swap,sym u x,a]
  have c : T u x x = 0 := by rw [sym u x,swap,e]
  have d : T x u x = 0 := by rw [swap,e]
  have f : T u x u = 0 := by rw [sym u x,a]
  simp [hu,e,a,b,c,d,f,hx]

theorem sparse_of_sections (sym : ∀ a b, T a b = T b a)
    (swap : ∀ a b c, T a b c = T a c b) (two : (2 : ZMod p) ≠ 0)
    (X E : Finset (Pt p)) (b : ℕ)
    (sz : E.card ≤ b*p^2)
    (cuts : ∀ L ∈ lines X, ¬ L ⊆ E → (L ∩ E).card + 2 ≤ b)
    (reg : ∀ x ∈ X, x ∉ E → T (liftPt x) (liftPt x) ≠ 0)
    (tan : ∀ L ∈ lines X, ∀ x ∈ L, ∀ y ∈ L,
      inSection (cubicZero T) (T (liftPt x) (liftPt x)) (liftPt y))
    (free : ∀ L ∈ lines X, ∀ x ∈ L, x ∉ E →
      planeFree (cubicZero T) (T (liftPt x) (liftPt x)) L x)
    (few : ∀ x ∈ X, x ∉ E → rich X x → flatAt T (liftPt x)) :
    Sparse X b := by
  classical
  have sub : ∀ L ∈ lines X, L ⊆ X :=
    fun _ h => mem_powerset.mp (mem_filter.mp h).1
  apply sparse_of_polar X E b sz cuts T sym reg
  · intro L hl x hx n r y hy
    exact polar_multiple T swap two _ _ (reg x (sub L hl hx) n)
      (few x (sub L hl hx) n r) (tan L hl x hx y hy).2
  intro L hl x hx n r y hy m s ne a ha
  have vx := flat_vertex T sym swap _ (tan L hl x hx x hx).1 (few x (sub L hl hx) n r)
  have vy := flat_vertex T sym swap _ (tan L hl y hy y hy).1 (few y (sub L hl hy) m s)
  have nz : a ≠ 0 := by
    intro e
    rw [e,zero_smul] at ha
    exact reg x (sub L hl hx) n ha
  apply separate hl x y hx hy ne r _ (homogeneous T) _ _ vx vy
    (fun M h i => tan M h x i) (free L hl x hx n)
  intro u hu
  rw [ha,LinearMap.smul_apply,smul_eq_mul] at hu
  exact (mul_eq_zero.mp hu).resolve_left nz
end CubicLines

namespace CubicLines
open Finset
variable {p : ℕ} [Fact p.Prime]

-- In a hyperplane containing two skew lines choose coordinates so that the
-- residual quadric is u*v + d*s*t. Its homogeneous point (u,s,v,t) maps to
-- u•A + s•B + v•C + t•D. Only affine lifts are required in the cover.
def spanPair (A B : HomPt p) (x : Pt p) :=
  ∃ u v : ZMod p, (x,(1 : ZMod p)) = u • A + v • B

lemma pair_straight (A B : HomPt p) (L : Finset (Pt p))
    (h : ∀ x ∈ L, spanPair A B x) : straight L := by
  classical
  by_cases ne : L.Nonempty
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨a,b,ex⟩ := h x hx
    have x1 := congrArg Prod.fst ex
    have x2 := congrArg Prod.snd ex
    change x = a • A.1 + b • B.1 at x1
    change 1 = a * A.2 + b * B.2 at x2
    refine (collinear_iff_exists_forall_eq_smul_vadd _).2
      ⟨x,B.2 • A.1 - A.2 • B.1,?_⟩
    intro y hy
    obtain ⟨c,d,ey⟩ := h y hy
    have y1 := congrArg Prod.fst ey
    have y2 := congrArg Prod.snd ey
    change y = c • A.1 + d • B.1 at y1
    change 1 = c * A.2 + d * B.2 at y2
    change ∃ t : ZMod p, y = t • (B.2 • A.1 - A.2 • B.1) + x
    refine ⟨c*b-a*d,?_⟩
    have e : (c*b-a*d)*B.2 + a = c := by linear_combination a*y2 - c*x2
    have f : -((c*b-a*d)*A.2) + b = d := by linear_combination b*y2 - d*x2
    rw [x1,y1,smul_sub,smul_smul,smul_smul,sub_eq_add_neg,← neg_smul,
      add_add_add_comm,← add_smul,← add_smul,e,f]
  · rw [not_nonempty_iff_eq_empty.mp ne]
    refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨0,0,?_⟩
    simp

lemma normal_quadric (A B C D : HomPt p) (d : ZMod p) (X : Finset (Pt p))
    (chart : ∀ x ∈ X, ∃ u s v t : ZMod p, u*v+d*s*t=0 ∧
      (x,(1 : ZMod p)) = u • A + s • B + v • C + t • D) :
    Covered X (3*p) := by
  classical
  let line := fun Y Z : HomPt p => X.filter (spanPair Y Z)
  let F := fun r : ZMod p => line (A + r • B) (D + (-(d*r)) • C)
  let G := fun r : ZMod p => line (B + r • C) D
  let S := univ.image F ∪ univ.image G ∪ {line C D}
  refine ⟨S,?_,?_,?_⟩
  · have f : (univ.image F).card ≤ p := card_image_le.trans (by simp [ZMod.card])
    have g : (univ.image G).card ≤ p := card_image_le.trans (by simp [ZMod.card])
    have hp := (Fact.out : p.Prime).pos
    apply (card_union_le ..).trans
    rw [card_singleton]
    have k := card_union_le (univ.image F) (univ.image G)
    omega
  · have st : ∀ Y Z, straight (line Y Z) :=
      fun Y Z => pair_straight Y Z _ fun _ i => (mem_filter.mp i).2
    intro L hl
    rcases mem_union.mp hl with a|a
    · rcases mem_union.mp a with m|m
      · obtain ⟨r,_,rfl⟩ := mem_image.mp m
        exact st _ _
      · obtain ⟨r,_,rfl⟩ := mem_image.mp m
        exact st _ _
    · rw [mem_singleton.mp a]
      exact st _ _
  intro x hx
  obtain ⟨u,s,v,t,eq,e⟩ := chart x hx
  by_cases h : u = 0
  · subst u
    rw [zero_smul,zero_add] at e
    by_cases z : s = 0
    · rw [z,zero_smul,zero_add] at e
      exact ⟨line C D,mem_union_right _ (mem_singleton_self _),mem_filter.mpr ⟨hx,v,t,e⟩⟩
    refine ⟨G (v/s),mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _))),
      mem_filter.mpr ⟨hx,s,t,?_⟩⟩
    rw [smul_add,smul_smul,mul_div_cancel₀ _ z,e]
  refine ⟨F (s/u),mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _))),
    mem_filter.mpr ⟨hx,u,t,?_⟩⟩
  have hv : t * -(d*(s/u)) = v := by
    apply mul_right_cancel₀ h
    rw [mul_assoc,neg_mul,mul_assoc,div_mul_cancel₀ _ h]
    linear_combination -eq
  rw [smul_add,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ h,hv,
    add_comm (t • D),← add_assoc,e]

-- Interchange the two coordinates of either pair to make the pivot nonzero.
lemma pivot_quadric (A B C D : HomPt p) (a b c d : ZMod p) (nz : a ≠ 0)
    (X : Finset (Pt p))
    (chart : ∀ x ∈ X, ∃ u s v t : ZMod p, a*u*v+b*u*t+c*s*v+d*s*t=0 ∧
      (x,(1 : ZMod p)) = u • A + s • B + v • C + t • D) :
    Covered X (3*p) := by
  let j := c/a
  let k := b/a
  have aj : a*j=c := mul_div_cancel₀ _ nz
  have ak : a*k=b := mul_div_cancel₀ _ nz
  apply normal_quadric A (B - j • A) C (D - k • C) ((d-c*k)/a)
  intro x hx
  obtain ⟨u,s,v,t,eq,e⟩ := chart x hx
  refine ⟨u+s*j,s,v+t*k,t,?_,?_⟩
  · apply mul_left_cancel₀ nz
    rw [mul_zero,mul_add,← mul_assoc a _ t,← mul_assoc a _ s,mul_div_cancel₀ _ nz]
    linear_combination eq + (s*v+s*t*k)*aj + (u*t)*ak
  · rw [e,add_smul,add_smul,smul_sub,smul_sub,smul_smul,smul_smul]
    abel
end CubicLines

namespace CubicLines
open Finset MvPolynomial OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1
variable {p : ℕ} [Fact p.Prime]

def Sections (X : Finset (Pt p)) (b : ℕ) :=
  ∃ (T : Tri p) (E : Finset (Pt p)),
    (∀ a c, T a c = T c a) ∧ (∀ a c d, T a c d = T a d c) ∧
    E.card ≤ b*p^2 ∧
    (∀ L ∈ lines X, ¬ L ⊆ E → (L ∩ E).card + 2 ≤ b) ∧
    (∀ x ∈ X, x ∉ E → T (liftPt x) (liftPt x) ≠ 0) ∧
    (∀ L ∈ lines X, ∀ x ∈ L, ∀ y ∈ L,
      inSection (cubicZero T) (T (liftPt x) (liftPt x)) (liftPt y)) ∧
    (∀ L ∈ lines X, ∀ x ∈ L, x ∉ E →
      planeFree (cubicZero T) (T (liftPt x) (liftPt x)) L x) ∧
    (∀ x ∈ X, x ∉ E → rich X x → flatAt T (liftPt x))

def SkewCharts (X : Finset (Pt p)) :=
  ∃ (E : Finset (Pt p)) (Y : ZMod p → Finset (Pt p)),
    E.card ≤ 4*p^2 ∧ (∀ x ∈ X, x ∈ E ∨ ∃ i, x ∈ Y i) ∧
    ∀ i, ∃ (A B C D : HomPt p) (a b c d : ZMod p), a ≠ 0 ∧
      ∀ x ∈ Y i, ∃ u s v t : ZMod p, a*u*v+b*u*t+c*s*v+d*s*t=0 ∧
        (x,(1 : ZMod p)) = u • A + s • B + v • C + t • D

def Remaining (b : ℕ) :=
  ∀ (q : ℕ) [Fact q.Prime], 2*b ≤ q →
    ∀ F : MvPolynomial (Fin 4) (ZMod q), Irreducible F → F.totalDegree = 3 →
    (¬ ∃ a : Pt q, ∀ x, eval x F = 0 →
      ∀ t : ZMod q, eval (x + t • (x-a)) F = 0) →
    (¬ ∃ v : Pt q, v ≠ 0 ∧ ∀ x, eval x F = 0 →
      ∀ t : ZMod q, eval (x + t • v) F = 0) →
    ((2 : ZMod q) ≠ 0 ∧ Sections (locus F) b) ∨ SkewCharts (locus F)

theorem conditional_h1 (b : ℕ) (h : Remaining b) : H1 := by
  apply of_geometry b
  intro q inst big F irr deg cone cyl
  rcases h q big F irr deg cone cyl with ⟨two,T,E,sym,swap,sz,cuts,reg,tan,free,few⟩ |
    ⟨E,Y,sz,hit,charts⟩
  · exact Or.inl (sparse_of_sections T sym swap two _ E b sz cuts reg tan free few)
  right
  refine ⟨E,Y,sz,?_,hit⟩
  intro i
  obtain ⟨A,B,C,D,a,b',c,d,nz,chart⟩ := charts i
  exact pivot_quadric A B C D a b' c d nz _ chart
end CubicLines

namespace CubicLines
open Module Finset
open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
private lemma rank_lt_of_not_le {A B : Submodule K V} (h : ¬ A ≤ B) :
    finrank K ↥(A ⊓ B) < finrank K A := by
  by_contra! e
  exact h ((Submodule.eq_of_le_of_finrank_le inf_le_left e) ▸
    (inf_le_right : A ⊓ B ≤ B) : A ≤ B)

lemma common_neighbor (P Q R : Submodule K V)
    (line : finrank K ↥(P ⊓ Q) = 2) (plane : finrank K R = 3)
    (a : 2 ≤ finrank K ↥(P ⊓ R)) (b : 2 ≤ finrank K ↥(Q ⊓ R)) :
    P ⊓ Q ≤ R ∨ R ≤ P ⊔ Q := by
  by_cases h : P ⊓ Q ≤ R
  · exact Or.inl h
  right
  have lt := rank_lt_of_not_le h
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (P ⊓ R) (Q ⊓ R)
  rw [show (P ⊓ R) ⊓ (Q ⊓ R) = P ⊓ Q ⊓ R by simp only [inf_left_comm,inf_comm,inf_idem]] at eq
  have sub : (P ⊓ R) ⊔ (Q ⊓ R) ≤ R := sup_le inf_le_right inf_le_right
  have e := Submodule.eq_of_le_of_finrank_le sub (by omega)
  exact e ▸ (sup_le (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_right) :
    (P ⊓ R) ⊔ (Q ⊓ R) ≤ P ⊔ Q)

noncomputable def near (S : Finset (Submodule K V)) (P : Submodule K V) :=
  S.filter fun R => 2 ≤ finrank K ↥(P ⊓ R)

structure PlaneBounds (S : Finset (Submodule K V)) : Prop where
  dim : ∀ P ∈ S, finrank K P = 3
  star : ∀ W : Submodule K V, 1 ≤ finrank K W → (S.filter fun R => W ≤ R).card ≤ 100
  hyper : ∀ H : Submodule K V, finrank K H = 4 → (S.filter fun R => R ≤ H).card ≤ 3

lemma local_degree {S : Finset (Submodule K V)} (h : PlaneBounds S)
    {P Q : Submodule K V} (hp : P ∈ S) (hq : Q ∈ near S P) (ne : Q ≠ P) :
    (near (near S P) Q).card ≤ 103 := by
  obtain ⟨m,a⟩ := mem_filter.mp hq
  have dp := h.dim P hp
  have dq := h.dim Q m
  have n : ¬ P ≤ Q := fun e => ne (Submodule.eq_of_le_of_finrank_le e (by omega)).symm
  have lt := rank_lt_of_not_le n
  have eq := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have s := h.star (P ⊓ Q) (by omega)
  have t := h.hyper (P ⊔ Q) (by omega)
  apply le_trans _ ((card_union_le ..).trans (Nat.add_le_add s t))
  apply card_le_card
  intro R hr
  obtain ⟨i,b⟩ := mem_filter.mp hr
  obtain ⟨j,c⟩ := mem_filter.mp i
  rcases common_neighbor P Q R (by omega) (h.dim R j) c b with z|z
  · exact mem_union_left _ (mem_filter.mpr ⟨j,z⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨j,z⟩)

def Triangle (S : Finset (Submodule K V)) : Prop :=
  ∃ P ∈ S, ∃ Q ∈ S, ∃ R ∈ S,
    finrank K ↥(P ⊓ Q) = 1 ∧ finrank K ↥(P ⊓ R) = 1 ∧
    finrank K ↥(Q ⊓ R) = 1 ∧ P ⊓ Q ⊓ R = ⊥

lemma greedy_triangle {S T : Finset (Submodule K V)} (ambient : finrank K V = 5)
    (h : PlaneBounds S) (sub : T ⊆ S) (d : ℕ) (big : 2*d + 100 < T.card)
    (deg : ∀ P ∈ T, (near T P).card ≤ d) : Triangle S := by
  have far : ∀ P ∈ T, ∀ Q ∈ T, Q ∉ near T P → finrank K ↥(P ⊓ Q) = 1 := by
    intro P hp Q hq no
    have a := h.dim P (sub hp)
    have b := h.dim Q (sub hq)
    have c := Submodule.finrank_sup_add_finrank_inf_eq P Q
    have e := (P ⊔ Q : Submodule K V).finrank_le
    have n : ¬ 2 ≤ finrank K ↥(P ⊓ Q) := fun le => no (mem_filter.mpr ⟨hq,le⟩)
    omega
  obtain ⟨P,hp⟩ := card_pos.mp (show 0 < T.card by omega)
  have a := deg P hp
  obtain ⟨Q,hq,no⟩ : ∃ Q ∈ T, Q ∉ near T P := by
    by_contra! bad
    have := card_le_card (show T ⊆ near T P from bad)
    omega
  have pq := far P hp Q hq no
  have b := deg Q hq
  let F := S.filter fun R => P ⊓ Q ≤ R
  have f : F.card ≤ 100 := h.star _ pq.ge
  have le := (card_union_le (near T P ∪ near T Q) F).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add a b)) f)
  obtain ⟨R,hr,out⟩ : ∃ R ∈ T, R ∉ near T P ∪ near T Q ∪ F := by
    by_contra! bad
    have := (card_le_card (show T ⊆ near T P ∪ near T Q ∪ F from bad)).trans le
    omega
  simp only [mem_union,not_or] at out
  refine ⟨P,sub hp,Q,sub hq,R,sub hr,pq,far P hp R hr out.1.1,far Q hq R hr out.1.2,?_⟩
  have n : ¬ P ⊓ Q ≤ R := fun e => out.2 (mem_filter.mpr ⟨sub hr,e⟩)
  have lt := rank_lt_of_not_le n
  have zero : finrank K ↥(P ⊓ Q ⊓ R) = 0 := by omega
  exact (Submodule.eq_of_le_of_finrank_le (bot_le : (⊥ : Submodule K V) ≤ P ⊓ Q ⊓ R) (by rw [zero]; exact Nat.zero_le _)).symm

theorem select_planes {S : Finset (Submodule K V)} (ambient : finrank K V = 5)
    (h : PlaneBounds S) (big : 714 < S.card) : Triangle S := by
  by_cases low : ∀ P ∈ S, (near S P).card ≤ 307
  · exact greedy_triangle ambient h (Subset.refl S) 307 big low
  push Not at low
  obtain ⟨P,hp,high⟩ := low
  let T := (near S P).erase P
  have sub : T ⊆ near S P := erase_subset _ _
  have large : 2*103+100 < T.card := by
    have e : P ∈ near S P := mem_filter.mpr ⟨hp,by rw [inf_idem,h.dim P hp]; decide⟩
    unfold T
    rw [card_erase_of_mem e]
    omega
  apply greedy_triangle ambient h (sub.trans (filter_subset _ _)) 103 large
  intro Q hq
  apply le_trans _ (local_degree h hp (sub hq) (mem_erase.mp hq).1)
  exact card_le_card (filter_subset_filter _ sub)

lemma family_bound {α β : Type} (S : Finset α) (f : α → Finset β) (Y : Finset β)
    (n m a c : ℕ) (fits : ∀ i ∈ S, f i ⊆ Y)
    (size : ∀ i ∈ S, (f i).card = a)
    (meet : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (f i ∩ f j).card ≤ c)
    (bound : Y.card ≤ m) (gap : m + (n+1)*(n*c) < (n+1)*a) : S.card ≤ n := by
  by_contra! big
  obtain ⟨T,sub,ct⟩ := exists_subset_card_eq big
  let D := fun i => f i \ (T.erase i).biUnion f
  have low : ∀ i ∈ T, a ≤ (D i).card + n*c := by
    intro i hi
    have incl : f i ∩ (T.erase i).biUnion f ⊆ (T.erase i).biUnion (fun j => f i ∩ f j) := by
      intro x hx
      obtain ⟨l,r⟩ := mem_inter.mp hx
      obtain ⟨j,hj,v⟩ := mem_biUnion.mp r
      exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨l,v⟩⟩
    have ub : (f i ∩ (T.erase i).biUnion f).card ≤ n*c := by
      calc
        _ ≤ _ := card_le_card incl
        _ ≤ ∑ j ∈ T.erase i, (f i ∩ f j).card := card_biUnion_le
        _ ≤ ∑ _j ∈ T.erase i, c := sum_le_sum fun j hj =>
          meet i (sub hi) j (sub (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
        _ = _ := by simp [card_erase_of_mem hi,ct]
    rw [← size i (sub hi),← card_sdiff_add_card_inter (f i) ((T.erase i).biUnion f)]
    exact Nat.add_le_add_left ub _
  have dj : Set.PairwiseDisjoint (T : Set α) D := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne.symm,hj⟩,(mem_sdiff.mp hy).1⟩)
  have up : (T.biUnion D).card ≤ m := by
    apply le_trans _ bound
    apply card_le_card
    intro x hx
    obtain ⟨i,h,v⟩ := mem_biUnion.mp hx
    exact fits i (sub h) (mem_sdiff.mp v).1
  rw [card_biUnion dj] at up
  have le := sum_le_sum low
  rw [sum_add_distrib,sum_const,sum_const,ct,smul_eq_mul,smul_eq_mul] at le
  exact (not_lt_of_ge (le.trans (Nat.add_le_add up (le_refl _)))) gap

variable [Fintype V] [Fintype K]
noncomputable def vectors (P : Submodule K V) := (P : Set V).toFinset

omit [FiniteDimensional K V] in
lemma vector_count (P : Submodule K V) :
    (vectors P).card = Fintype.card K ^ finrank K P := by
  unfold vectors
  rw [Set.toFinset_card]
  exact Module.card_eq_pow_finrank (K := K) (V := P)

lemma count_planes (S : Finset (Submodule K V)) (Y : Finset V)
    (dim : ∀ P ∈ S, finrank K P = 3) (sub : ∀ P ∈ S, vectors P ⊆ Y)
    (n m : ℕ) (bound : Y.card ≤ m * Fintype.card K ^ 3)
    (large : 200 ≤ Fintype.card K) (case : (n = 100 ∧ m = 45) ∨ (n = 3 ∧ m = 3)) :
    S.card ≤ n := by
  let q := Fintype.card K
  apply family_bound S vectors Y n (m*q^3) (q^3) (q^2) sub _ _ bound
  · have hp : 0 < q^2 := pow_pos (by change 200 ≤ q at large; omega) _
    have hq : 200*q^2 ≤ q^3 := by
      rw [show q^3 = q*q^2 by ring]
      exact Nat.mul_le_mul_right _ large
    rcases case with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  · intro P h
    rw [vector_count,dim P h]
  · intro P hp Q hq ne
    have i : vectors P ∩ vectors Q = vectors (P ⊓ Q) := by
      ext x
      simp [vectors]
    have lt := rank_lt_of_not_le (show ¬ P ≤ Q from fun le =>
      ne (Submodule.eq_of_le_of_finrank_le le (by rw [dim P hp,dim Q hq])))
    rw [dim P hp] at lt
    rw [i,vector_count]
    exact Nat.pow_le_pow_right (by omega) (by omega)

theorem select_from_counts (S : Finset (Submodule K V)) (ambient : finrank K V = 5)
    (large : 200 ≤ Fintype.card K) (dim : ∀ P ∈ S, finrank K P = 3)
    (polar : ∀ W : Submodule K V, 1 ≤ finrank K W →
      ∃ Y : Finset V, Y.card ≤ 45 * Fintype.card K ^ 3 ∧
        ∀ P ∈ S, W ≤ P → vectors P ⊆ Y)
    (restriction : ∀ H : Submodule K V, finrank K H = 4 →
      ∃ Y : Finset V, Y.card ≤ 3 * Fintype.card K ^ 3 ∧
        ∀ P ∈ S, P ≤ H → vectors P ⊆ Y) :
    S.card ≤ 714 ∨ Triangle S := by
  by_cases small : S.card ≤ 714
  · exact Or.inl small
  right
  apply select_planes ambient _ (lt_of_not_ge small)
  refine ⟨dim,?_,?_⟩
  · intro W hw
    obtain ⟨Y,bd,sub⟩ := polar W hw
    exact count_planes _ Y (fun P h => dim P (mem_filter.mp h).1)
      (fun P h => sub P (mem_filter.mp h).1 (mem_filter.mp h).2) 100 45 bd large
      (.inl ⟨rfl,rfl⟩)
  · intro H hh
    obtain ⟨Y,bd,sub⟩ := restriction H hh
    exact count_planes _ Y (fun P h => dim P (mem_filter.mp h).1)
      (fun P h => sub P (mem_filter.mp h).1 (mem_filter.mp h).2) 3 3 bd large
      (.inr ⟨rfl,rfl⟩)
end CubicLines

namespace CubicLines
open Module Submodule
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

lemma extend_rank (P : Submodule K V) (v : V) (out : v ∉ P) :
    finrank K ↥(P ⊔ K ∙ v) = finrank K P + 1 := by
  have nz : v ≠ 0 := fun e => out (e.symm ▸ P.zero_mem)
  have eq := finrank_sup_add_finrank_inf_eq P (K ∙ v)
  rw [finrank_span_singleton nz] at eq
  by_contra bad
  have le := eq_of_le_of_finrank_le (le_sup_left : P ≤ P ⊔ K ∙ v) (by omega)
  exact out ((show K ∙ v ≤ P by rw [le]; exact le_sup_right) (mem_span_singleton_self _))

lemma pencil_space (ambient : finrank K V = 5) (P : Submodule K V)
    (dp : finrank K P = 3) (z : V) (nz : z ∉ P) :
    ∃ (E : Submodule K V) (H : K → Submodule K V),
      P ≤ E ∧ finrank K E = 4 ∧
      (∀ i, P ≤ H i ∧ finrank K (H i) = 4 ∧ z ∉ H i) ∧
      ∀ x : V, x ∈ E ∨ ∃ i, x ∈ H i := by
  let E := P ⊔ K ∙ z
  have de : finrank K E = 4 := by unfold E; rw [extend_rank P z nz,dp]
  have ze : z ∈ E := (le_sup_right : K ∙ z ≤ E) (mem_span_singleton_self z)
  obtain ⟨w,hw⟩ := E.exists_of_finrank_lt (by omega)
  have nw : w ∉ E := by simpa using hw 1 one_ne_zero
  have top : E ⊔ K ∙ w = ⊤ := eq_of_le_of_finrank_le le_top (by
    rw [finrank_top,ambient,extend_rank E w nw,de])
  let H := fun t : K => P ⊔ K ∙ (w+t • z)
  refine ⟨E,H,le_sup_left,de,?_,?_⟩
  · intro t
    have out : w+t • z ∉ E := fun h => nw (by simpa using E.sub_mem h (E.smul_mem t ze))
    have ep : P ≤ E := le_sup_left
    have dh : finrank K (H t) = 4 := by
      unfold H
      rw [extend_rank P _ (fun e => out (ep e)),dp]
    refine ⟨le_sup_left,dh,?_⟩
    intro h
    have incl : E ≤ H t := sup_le le_sup_left (by
      intro v hv
      obtain ⟨a,rfl⟩ := mem_span_singleton.mp hv
      exact (H t).smul_mem a h)
    have eq := eq_of_le_of_finrank_le incl (by omega)
    apply out
    rw [eq]
    exact (le_sup_right : K ∙ (w+t • z) ≤ H t) (mem_span_singleton_self _)
  · intro x
    by_cases e : x ∈ E
    · exact Or.inl e
    right
    obtain ⟨y,hy,u,hu,rfl⟩ := mem_sup.mp (show x ∈ E ⊔ K ∙ w by rw [top]; trivial)
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hu
    have an : a ≠ 0 := fun h => e (by rw [h,zero_smul,add_zero]; exact hy)
    obtain ⟨l,hl,v,hv,rfl⟩ := mem_sup.mp hy
    obtain ⟨b,rfl⟩ := mem_span_singleton.mp hv
    refine ⟨b/a,mem_sup.mpr ⟨l,hl,_,mem_span_singleton.mpr ⟨a,rfl⟩,?_⟩⟩
    rw [smul_add,smul_smul,mul_div_cancel₀ _ an,add_comm (a • w),add_assoc]

lemma slice_dim (ambient : finrank K V = 5) {Q H : Submodule K V}
    (dq : finrank K Q = 3) (dh : finrank K H = 4)
    {z : V} (zq : z ∈ Q) (out : z ∉ H) : finrank K ↥(Q ⊓ H) = 2 := by
  have e := finrank_sup_add_finrank_inf_eq Q H
  have a := (Q ⊔ H).finrank_le
  by_contra bad
  have eq := eq_of_le_of_finrank_le (inf_le_left : Q ⊓ H ≤ Q) (by omega)
  exact out ((show Q ≤ H from eq ▸ (inf_le_right : Q ⊓ H ≤ H)) zq)

structure Slice (P Q R H : Submodule K V) : Prop where
  base : P ≤ H
  dim : finrank K H = 4
  left : finrank K ↥(Q ⊓ H) = 2
  right : finrank K ↥(R ⊓ H) = 2
  skew : (Q ⊓ H) ⊓ (R ⊓ H) = ⊥
  outsideL : ¬ Q ⊓ H ≤ P
  outsideR : ¬ R ⊓ H ≤ P

theorem triangle_pencil {S : Finset (Submodule K V)} (ambient : finrank K V = 5)
    (dim : ∀ P ∈ S, finrank K P = 3) (tri : Triangle S) :
    ∃ P ∈ S, ∃ Q ∈ S, ∃ R ∈ S, ∃ (E : Submodule K V) (H : K → Submodule K V),
      P ≤ E ∧ finrank K E = 4 ∧ (∀ i, Slice P Q R (H i)) ∧
      ∀ x : V, x ∈ E ∨ ∃ i, x ∈ H i := by
  obtain ⟨P,hp,Q,hq,R,hr,pq,pr,qr,zero⟩ := tri
  obtain ⟨z,hz,nz⟩ := exists_mem_ne_zero_of_ne_bot (show Q ⊓ R ≠ ⊥ from
    fun e => by have := finrank_eq_zero.mpr e; omega)
  have out : z ∉ P := by
    intro a
    have b : z ∈ P ⊓ Q ⊓ R := ⟨⟨a,hz.1⟩,hz.2⟩
    rw [zero] at b
    exact nz b
  obtain ⟨E,H,base,de,info,cov⟩ := pencil_space ambient P (dim P hp) z out
  refine ⟨P,hp,Q,hq,R,hr,E,H,base,de,?_,cov⟩
  intro i
  obtain ⟨sub,dh,miss⟩ := info i
  have l := slice_dim ambient (dim Q hq) dh hz.1 miss
  have r := slice_dim ambient (dim R hr) dh hz.2 miss
  refine ⟨sub,dh,l,r,?_,?_,?_⟩
  · have eq : (Q ⊓ H i) ⊓ (R ⊓ H i) = (Q ⊓ R) ⊓ H i := by
      simp only [inf_left_comm,inf_comm,inf_idem]
    rw [eq,← finrank_eq_zero]
    by_contra bad
    have e := eq_of_le_of_finrank_le (inf_le_left : Q ⊓ R ⊓ H i ≤ Q ⊓ R) (by omega)
    exact miss ((show Q ⊓ R ≤ H i from e ▸ (inf_le_right : Q ⊓ R ⊓ H i ≤ H i)) hz)
  · intro a
    have := finrank_mono (le_inf a (inf_le_left : Q ⊓ H i ≤ Q))
    omega
  · intro a
    have := finrank_mono (le_inf a (inf_le_left : R ⊓ H i ≤ R))
    omega
end CubicLines

namespace CubicLines
open Finset Module MvPolynomial OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
abbrev Space (p : ℕ) [Fact p.Prime] := Submodule (ZMod p) (HomPt p)

def IncidenceData (X : Finset (Pt p)) (S : Finset (Space p)) : Prop :=
  (∀ P ∈ S, finrank (ZMod p) P = 3) ∧
  (∀ W : Space p, 1 ≤ finrank (ZMod p) W →
    ∃ Y : Finset (HomPt p), Y.card ≤ 45*p^3 ∧ ∀ P ∈ S, W ≤ P → vectors P ⊆ Y) ∧
  (∀ H : Space p, finrank (ZMod p) H = 4 →
    ∃ Y : Finset (HomPt p), Y.card ≤ 3*p^3 ∧ ∀ P ∈ S, P ≤ H → vectors P ⊆ Y) ∧
  (∀ H : Space p, finrank (ZMod p) H = 4 →
    (X.filter fun x => liftPt x ∈ H).card ≤ 4*p^2) ∧
  (∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, ∀ H, Slice P Q R H →
    ∃ (A B C D : HomPt p) (a b c d : ZMod p), a ≠ 0 ∧
      ∀ x ∈ X, liftPt x ∈ H → liftPt x ∉ P →
        ∃ u s v t : ZMod p, a*u*v+b*u*t+c*s*v+d*s*t=0 ∧
          liftPt x = u • A + s • B + v • C + t • D)

lemma many_or_few (X : Finset (Pt p)) (S : Finset (Space p))
    (large : 200 ≤ p) (h : IncidenceData X S) : S.card ≤ 714 ∨ SkewCharts X := by
  obtain ⟨dim,pol,res,cut,chart⟩ := h
  have ambient : finrank (ZMod p) (HomPt p) = 5 := by
    simp [HomPt,Pt,Module.finrank_prod]
  have alt := select_from_counts S ambient (by rw [ZMod.card]; exact large) dim
    (by rw [ZMod.card]; exact pol) (by rw [ZMod.card]; exact res)
  rcases alt with a|a
  · exact Or.inl a
  right
  obtain ⟨P,hp,Q,hq,R,hr,E,H,base,de,sl,cov⟩ := triangle_pencil ambient dim a
  refine ⟨X.filter fun x => liftPt x ∈ E,
    fun i => X.filter fun x => liftPt x ∈ H i ∧ liftPt x ∉ P,cut E de,?_,?_⟩
  · intro x hx
    by_cases e : liftPt x ∈ E
    · exact Or.inl (mem_filter.mpr ⟨hx,e⟩)
    obtain ⟨i,hi⟩ := (cov (liftPt x)).resolve_left e
    exact Or.inr ⟨i,mem_filter.mpr ⟨hx,hi,fun t => e (base t)⟩⟩
  · intro i
    obtain ⟨A,B,C,D,a,b,c,d,nz,desc⟩ := chart P hp Q hq R hr (H i) (sl i)
    refine ⟨A,B,C,D,a,b,c,d,nz,?_⟩
    intro x hx
    obtain ⟨m,u,v⟩ := mem_filter.mp hx
    exact desc x m u v

def LocalData (X : Finset (Pt p)) (S : Finset (Space p)) : Prop :=
  ∃ (T : Tri p) (Z : Finset (Pt p)) (D : Space p → Finset (Pt p)),
    (∀ a c, T a c = T c a) ∧ (∀ a c d, T a c d = T a d c) ∧
    (∀ U ∈ insert Z (S.image D), U.card ≤ 90*p^2 ∧
      ∀ L ∈ lines X, ¬ L ⊆ U → (L ∩ U).card ≤ 2) ∧
    (∀ x ∈ X, x ∉ Z → T (liftPt x) (liftPt x) ≠ 0) ∧
    (∀ L ∈ lines X, ∀ x ∈ L, ∀ y ∈ L,
      inSection (cubicZero T) (T (liftPt x) (liftPt x)) (liftPt y)) ∧
    (∀ L ∈ lines X, ∀ x ∈ L, x ∉ Z → (∀ P ∈ S, x ∉ D P) →
      planeFree (cubicZero T) (T (liftPt x) (liftPt x)) L x) ∧
    (∀ x ∈ X, x ∉ Z → (∀ P ∈ S, x ∉ D P) → rich X x → flatAt T (liftPt x))

lemma few_sections (X : Finset (Pt p)) (S : Finset (Space p))
    (small : S.card ≤ 714) (h : LocalData X S) : Sections X 64350 := by
  obtain ⟨T,Z,D,sym,swap,cuts,reg,tan,free,few⟩ := h
  let A := insert Z (S.image D)
  let E := A.biUnion id
  have size : A.card ≤ 715 :=
    (card_insert_le ..).trans (Nat.add_le_add (card_image_le.trans small) (le_refl _))
  have sub : ∀ U ∈ A, U ⊆ E := fun U hu _ hx => mem_biUnion.mpr ⟨U,hu,hx⟩
  have ez : Z ⊆ E := sub _ (mem_insert_self ..)
  have ed : ∀ x, x ∉ E → ∀ P ∈ S, x ∉ D P :=
    fun _ n _ m v => n (sub _ (mem_insert_of_mem (mem_image_of_mem D m)) v)
  refine ⟨T,E,sym,swap,?_,?_,fun x hx n => reg x hx (fun m => n (ez m)),tan,
    fun L hl x hx n => free L hl x hx (fun m => n (ez m)) (ed x n),
    fun x hx n => few x hx (fun m => n (ez m)) (ed x n)⟩
  · calc
      _ ≤ ∑ U ∈ A, U.card := card_biUnion_le
      _ ≤ ∑ _U ∈ A, 90*p^2 := sum_le_sum fun U m => (cuts U m).1
      _ = A.card * (90*p^2) := by simp
      _ ≤ 715*(90*p^2) := Nat.mul_le_mul_right _ size
      _ = _ := by ring
  intro L hl out
  have incl : L ∩ E ⊆ A.biUnion (fun U => L ∩ U) := by
    intro x hx
    obtain ⟨m,n⟩ := mem_inter.mp hx
    obtain ⟨U,u,v⟩ := mem_biUnion.mp n
    exact mem_biUnion.mpr ⟨U,u,mem_inter.mpr ⟨m,v⟩⟩
  have le : (L ∩ E).card ≤ 715*2 := by
    calc
      _ ≤ _ := card_le_card incl
      _ ≤ ∑ U ∈ A, (L ∩ U).card := card_biUnion_le
      _ ≤ ∑ _U ∈ A, 2 := sum_le_sum fun U u => (cuts U u).2 L hl (fun s => out (s.trans (sub U u)))
      _ = A.card * 2 := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ size
  omega

def AlgebraicInput :=
  ∀ (q : ℕ) [Fact q.Prime], 128700 ≤ q →
    ∀ F : MvPolynomial (Fin 4) (ZMod q), Irreducible F → F.totalDegree = 3 →
    (¬ ∃ a : Pt q, ∀ x, eval x F = 0 →
      ∀ t : ZMod q, eval (x + t • (x-a)) F = 0) →
    (¬ ∃ v : Pt q, v ≠ 0 ∧ ∀ x, eval x F = 0 →
      ∀ t : ZMod q, eval (x + t • v) F = 0) →
    ∃ S : Finset (Space q), IncidenceData (locus F) S ∧ LocalData (locus F) S

theorem h1_of_algebra (h : AlgebraicInput) : H1 := by
  apply conditional_h1 64350
  intro q inst big F irr deg cone cyl
  obtain ⟨S,a,b⟩ := h q big F irr deg cone cyl
  rcases many_or_few _ S (by omega) a with s|s
  · have two : (2 : ZMod q) ≠ 0 := by
      have e : ((2 : ℕ) : ZMod q).val = 2 := ZMod.val_natCast_of_lt (by omega)
      intro z
      norm_num at e
      rw [z,ZMod.val_zero] at e
      omega
    exact Or.inl ⟨two,few_sections _ S s b⟩
  exact Or.inr s
end CubicLines

namespace CubicLines.Elim
open Polynomial
noncomputable section
variable {R : Type} [CommRing R]
def cub (a b c : R) : R[X] := X^3 + (C a * X^2 + C b * X + C c)
def quad (d e : R) : R[X] := X^2 + (C d * X + C e)
def slope (a b d e : R) := b - e - (a-d)*d
def offset (a c d e : R) := c - (a-d)*e
def obstruction (a b c d e : R) :=
  let u := slope a b d e
  let v := offset a c d e
  v^2 - d*u*v + e*u^2

variable [IsDomain R]
lemma qc_deg (d e : R) : (quad d e).natDegree = 2 := by
  unfold quad
  rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
  rw [natDegree_X_pow]
  exact lt_of_le_of_lt (natDegree_add_le _ _) (by
    apply max_lt
    · exact lt_of_le_of_lt natDegree_mul_le (by simp)
    · simp)

lemma cub_deg (a b c : R) : (cub a b c).natDegree = 3 := by
  unfold cub
  rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
  rw [natDegree_X_pow]
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  apply max_lt
  · apply lt_of_le_of_lt (natDegree_add_le _ _)
    apply max_lt <;> apply lt_of_le_of_lt natDegree_mul_le <;> simp
  · simp

lemma nonzero (a b c d e : R) (pr : Prime (cub a b c)) :
    obstruction a b c d e ≠ 0 := by
  intro h
  let f := cub a b c
  let g := quad d e
  let u := slope a b d e
  let v := offset a c d e
  let l : R[X] := C u * X + C (u*d-v)
  let q : R[X] := X + C (a-d)
  let m := C (u^2) + l*q
  have rel : f = q*g + (C u * X + C v) := by
    simp only [f,q,g,cub,quad,u,v,slope,offset,map_sub,map_mul]
    ring
  have ident : g*m = l*f := by
    rw [rel]
    have ch := congrArg (C : R →+* R[X]) h
    change C (v^2-d*u*v+e*u^2) = C 0 at ch
    simp only [map_add,map_sub,map_pow,map_mul,map_zero] at ch
    simp only [m,l,g,quad,map_sub,map_mul,map_pow]
    linear_combination ch
  have small : ∀ w : R[X], w.natDegree ≤ 2 → f ∣ w → w = 0 := by
    intro w hw dw
    by_contra nz
    have t := natDegree_le_of_dvd dw nz
    have df : f.natDegree = 3 := cub_deg ..
    omega
  have ng : g ≠ 0 := by
    intro z
    have eq : g.natDegree = 2 := qc_deg ..
    simp [z] at eq
  have lm : l.natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by simp)
    · rw [natDegree_C]; decide
  have mm : m.natDegree ≤ 2 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · apply natDegree_mul_le.trans
      rw [show q.natDegree = 1 from natDegree_X_add_C _]
      omega
  have mz : m = 0 := by
    rcases pr.dvd_or_dvd (show f ∣ g*m by rw [ident]; exact dvd_mul_left _ _) with dg|dm
    · exact (ng (small g (qc_deg d e).le dg)).elim
    exact small m mm dm
  rw [mz,mul_zero,eq_comm] at ident
  have lz := (mul_eq_zero.mp ident).resolve_right pr.ne_zero
  have uz : u = 0 := by
    have t := congrArg (fun w : R[X] => w.coeff 1) lz
    simpa [l] using t
  have vz : v = 0 := by simpa [l,uz] using lz
  rw [uz,vz,map_zero,zero_mul,zero_add,add_zero] at rel
  rcases pr.dvd_or_dvd (show f ∣ q*g by rw [← rel]) with dq|dg
  · have eq : q.natDegree = 1 := natDegree_X_add_C _
    have z := small q (by omega) dq
    simp [z] at eq
  exact ng (small g (qc_deg d e).le dg)

omit [IsDomain R] in
lemma vanishes (a b c d e x : R) (f : x^3 + (a*x^2+b*x+c) = 0)
    (g : x^2+(d*x+e) = 0) : obstruction a b c d e = 0 := by
  have h : offset a c d e = -(slope a b d e * x) := by
    unfold offset slope
    linear_combination f - (x+a-d)*g
  unfold obstruction
  dsimp only
  rw [h]
  linear_combination (slope a b d e)^2 * g

open MvPolynomial in
omit [IsDomain R] in
lemma obstruction_degree {σ : Type} (a b c d e : MvPolynomial σ R)
    (ha : a.totalDegree ≤ 1) (hb : b.totalDegree ≤ 2) (hc : c.totalDegree ≤ 3)
    (hd : d.totalDegree ≤ 1) (he : e.totalDegree ≤ 2) :
    (obstruction a b c d e).totalDegree ≤ 6 := by
  have h := (totalDegree_sub a d).trans (max_le ha hd)
  have hu : (slope a b d e).totalDegree ≤ 2 :=
    (totalDegree_sub ..).trans (max_le ((totalDegree_sub ..).trans (max_le hb he))
      ((totalDegree_mul ..).trans (Nat.add_le_add h hd)))
  have hv : (offset a c d e).totalDegree ≤ 3 :=
    (totalDegree_sub ..).trans (max_le hc ((totalDegree_mul ..).trans (Nat.add_le_add h he)))
  apply (totalDegree_add ..).trans
  apply max_le
  · apply (totalDegree_sub ..).trans
    apply max_le
    · exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 hv)
    exact (totalDegree_mul ..).trans (Nat.add_le_add
      ((totalDegree_mul ..).trans (Nat.add_le_add hd hu)) hv)
  exact (totalDegree_mul ..).trans (Nat.add_le_add he
    ((totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 hu)))
end
end CubicLines.Elim

namespace CubicLines.Elim
open Finset MvPolynomial
variable {p n : ℕ} [Fact p.Prime]
abbrev BasePt (p n : ℕ) := Fin (n+1) → ZMod p
abbrev Coeff (p n : ℕ) := MvPolynomial (Fin (n+1)) (ZMod p)
lemma sz (f : Coeff p n) (nz : f ≠ 0) :
    (univ.filter fun x : BasePt p n => eval x f = 0).card ≤ f.totalDegree*p^n := by
  have h := schwartz_zippel_totalDegree nz (univ : Finset (ZMod p))
  rw [Fintype.piFinset_univ,card_univ,ZMod.card] at h
  have hp := (Fact.out : p.Prime).pos
  have e := (div_le_div_iff₀ (by positivity) (by positivity)).mp h
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,← pow_succ]
  exact_mod_cast e

structure Chart {α : Type} (S : Finset α) (p n : ℕ) [Fact p.Prime] where
  y : α → BasePt p n
  t : α → ZMod p
  inj : Function.Injective (fun x => (y x,t x))
  a : Coeff p n
  b : Coeff p n
  c : Coeff p n
  d : Coeff p n
  e : Coeff p n
  da : a.totalDegree ≤ 1
  db : b.totalDegree ≤ 2
  dc : c.totalDegree ≤ 3
  dd : d.totalDegree ≤ 1
  de : e.totalDegree ≤ 2
  pr : Prime (cub a b c)
  f : ∀ x ∈ S, (t x)^3 + (eval (y x) a * (t x)^2 + eval (y x) b * t x + eval (y x) c) = 0
  g : ∀ x ∈ S, (t x)^2 + (eval (y x) d * t x + eval (y x) e) = 0

theorem intersection {α : Type} {S : Finset α} (h : Chart S p n) :
    S.card ≤ 12*p^n := by
  classical
  let r := obstruction h.a h.b h.c h.d h.e
  let Y := univ.filter fun x : BasePt p n => eval x r = 0
  have bd : Y.card ≤ 6*p^n := (sz r (nonzero _ _ _ _ _ h.pr)).trans
    (Nat.mul_le_mul_right _ (obstruction_degree _ _ _ _ _ h.da h.db h.dc h.dd h.de))
  have mp : ∀ x ∈ S, h.y x ∈ Y := by
    intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have eq := vanishes _ _ _ _ _ _ (h.f x hx) (h.g x hx)
    simpa only [r,obstruction,slope,offset,map_sub,map_add,map_pow,map_mul] using eq
  suffices S.card ≤ Y.card * 2 from this.trans
    ((Nat.mul_le_mul_right 2 bd).trans (by apply le_of_eq; ring))
  by_contra! big
  obtain ⟨z,_,hz⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to mp big
  let F := S.filter fun x => h.y x = z
  let q := quad (eval z h.d) (eval z h.e)
  have nq : q ≠ 0 := by
    intro e
    have eq : q.natDegree = 2 := qc_deg ..
    simp [e] at eq
  have inj : Set.InjOn h.t (F : Set α) := by
    intro x hx w hw e
    exact h.inj (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hw).2.symm) e)
  have sub : F.image h.t ⊆ q.roots.toFinset := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨m,eq⟩ := mem_filter.mp hx
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots nq).mpr
    change Polynomial.eval (h.t x) q = 0
    simpa [q,quad,eq] using h.g x m
  have le := (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' q))
  rw [card_image_of_injOn inj,show q.natDegree = 2 from qc_deg ..] at le
  exact (not_lt_of_ge le) hz
end CubicLines.Elim

namespace CubicLines.Elim
open Finset MvPolynomial
noncomputable section
variable {p n : ℕ} [Fact p.Prime]

lemma linear_degree {I J : Type} (g : I → MvPolynomial J (ZMod p))
    (h : ∀ i, (g i).totalDegree ≤ 1) (f : MvPolynomial I (ZMod p)) :
    (aeval g f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [aeval_monomial]
  apply (totalDegree_mul ..).trans
  change (C _ : MvPolynomial J (ZMod p)).totalDegree + _ ≤ _
  rw [totalDegree_C,zero_add]
  apply le_trans _ (le_totalDegree hs)
  apply (totalDegree_finsetProd ..).trans
  exact sum_le_sum fun i _ => (totalDegree_pow ..).trans
    ((Nat.mul_le_mul_left _ (h i)).trans (by simp))

def shearVars (v : BasePt p n) : Fin (n+2) → Coeff p (n+1) :=
  Fin.cases (X 0) (fun i => X i.succ + C (v i)*X 0)

lemma shear_comp (v w : BasePt p n) (e : w = -v) :
    (aeval (shearVars v)).comp (aeval (shearVars w)) =
    AlgHom.id (ZMod p) (Coeff p (n+1)) := by
  subst w
  ext i
  cases i using Fin.cases with
  | zero => simp [shearVars]
  | succ j =>
    simp [shearVars,algebraMap_eq]

def shear (v : BasePt p n) : Coeff p (n+1) ≃ₐ[ZMod p] Coeff p (n+1) :=
  AlgEquiv.ofAlgHom (aeval (shearVars v)) (aeval (shearVars (-v)))
    (shear_comp v _ rfl) (shear_comp _ _ (neg_neg v).symm)

lemma shear_degree (v : BasePt p n) (f : Coeff p (n+1)) :
    (shear v f).totalDegree ≤ f.totalDegree := by
  apply linear_degree (shearVars v) _ f
  intro i
  cases i using Fin.cases with
  | zero => simp [shearVars]
  | succ j =>
    simp only [shearVars,Fin.cases_succ]
    exact (totalDegree_add ..).trans (max_le (by simp) ((totalDegree_mul ..).trans (by simp)))

def pt (t : ZMod p) (y : BasePt p n) : BasePt p (n+1) := Fin.cases t y

lemma shear_eval (v y : BasePt p n) (t : ZMod p) (f : Coeff p (n+1)) :
    eval (pt t y) (shear v f) = eval (pt t (y + t • v)) f := by
  have he : (eval (pt t y)).comp (shear v).toRingEquiv.toRingHom = eval (pt t (y + t • v)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change eval _ (aeval (shearVars v) (C r)) = _
      simp [algebraMap_eq]
    · intro i
      change eval _ (aeval (shearVars v) (X i)) = _
      cases i using Fin.cases <;> simp [shearVars,pt,mul_comm]
  exact DFunLike.congr_fun he f

def scales (f : Coeff p n) (k : ℕ) := ∀ (t : ZMod p) x, eval (t • x) f = t^k * eval x f

lemma direction (large : 6 < p) (f g : Coeff p (n+1))
    (fn : f ≠ 0) (gn : g ≠ 0) (fd : f.totalDegree ≤ 3) (gd : g.totalDegree ≤ 2)
    (fs : scales f 3) (gs : scales g 2) :
    ∃ v : BasePt p n, eval (pt 1 v) f ≠ 0 ∧ eval (pt 1 v) g ≠ 0 := by
  let w := X (0 : Fin (n+2)) * (f*g)
  have nz : w ≠ 0 := mul_ne_zero (X_ne_zero _) (mul_ne_zero fn gn)
  have deg : w.totalDegree ≤ 6 := (totalDegree_mul ..).trans
    (Nat.add_le_add (totalDegree_X _).le ((totalDegree_mul ..).trans (Nat.add_le_add fd gd)))
  obtain ⟨x,hx⟩ : ∃ x, eval x w ≠ 0 := by
    by_contra! bad
    have h := sz w nz
    have eq : (univ.filter fun x : BasePt p (n+1) => eval x w = 0) = univ := filter_true_of_mem (fun x _ => bad x)
    rw [eq,card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_succ p (n+1),mul_comm (p^(n+1))] at h
    exact (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_right (deg.trans_lt large) (by positivity))
  simp only [w,map_mul,eval_X,ne_eq,mul_eq_zero,not_or] at hx
  let v := fun i : Fin (n+1) => (x 0)⁻¹ * x i.succ
  have eq : pt 1 v = (x 0)⁻¹ • x := by
    funext i
    cases i using Fin.cases <;> simp [pt,v,hx.1]
  refine ⟨v,?_⟩
  rw [eq,fs,gs]
  exact ⟨mul_ne_zero (pow_ne_zero _ (inv_ne_zero hx.1)) hx.2.1,
    mul_ne_zero (pow_ne_zero _ (inv_ne_zero hx.1)) hx.2.2⟩
end
end CubicLines.Elim

namespace CubicLines.Elim
open Finset MvPolynomial
noncomputable section
variable {p n : ℕ} [Fact p.Prime]
def normal (v : BasePt p n) (f : Coeff p (n+1)) :=
  C ((eval (pt 1 v) f)⁻¹) * shear v f

def splitPoly (f : Coeff p (n+1)) := finSuccEquiv (ZMod p) (n+1) f

lemma normal_degree (v : BasePt p n) (f : Coeff p (n+1)) :
    (normal v f).totalDegree ≤ f.totalDegree :=
  (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add]; exact shear_degree v f)

lemma norm_prime (v : BasePt p n) (f : Coeff p (n+1)) (irr : Irreducible f)
    (nz : eval (pt 1 v) f ≠ 0) : Prime (splitPoly (normal v f)) := by
  apply (MulEquiv.prime_iff (finSuccEquiv (ZMod p) (n+1))).mpr
  apply prime_mul_iff.mpr
  exact Or.inr ⟨(isUnit_iff_ne_zero.mpr (inv_ne_zero nz)).map C,
    (MulEquiv.prime_iff (shear v)).mpr irr.prime⟩

lemma split_degree (f : Coeff p (n+1)) : (splitPoly f).natDegree ≤ f.totalDegree := by
  unfold splitPoly
  rw [natDegree_finSuccEquiv]
  exact degreeOf_le_totalDegree _ _

lemma coeff_degree (f : Coeff p (n+1)) (k i : ℕ) (deg : f.totalDegree ≤ k) :
    ((splitPoly f).coeff i).totalDegree ≤ k-i := by
  by_cases e : (splitPoly f).coeff i = 0
  · simp [e]
  have t := totalDegree_coeff_finSuccEquiv_add_le f i e
  unfold splitPoly
  omega

lemma split_eval (f : Coeff p (n+1)) (y : BasePt p n) (t : ZMod p) :
    Polynomial.eval t ((splitPoly f).map (eval y)) = eval (pt t y) f := by
  have h := eval_polynomial_eval_finSuccEquiv (x := y) f (C t)
  rw [eval_C] at h
  rw [Polynomial.eval_map]
  rw [← Polynomial.eval₂_at_apply,eval_C] at h
  exact h

lemma leading_one (v : BasePt p n) (f : Coeff p (n+1)) (k : ℕ)
    (deg : f.totalDegree ≤ k) (scale : scales f k) (large : k < p)
    (nz : eval (pt 1 v) f ≠ 0) : (splitPoly (normal v f)).coeff k = 1 := by
  let g := normal v f
  let q := (splitPoly g).map (eval 0)
  have le := (normal_degree v f).trans deg
  have eq : q - Polynomial.X^k = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Function.injective_id (α := ZMod p))
    · intro t
      change Polynomial.eval t (q - Polynomial.X^k) = 0
      rw [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,sub_eq_zero]
      unfold q g
      rw [split_eval,normal,map_mul,eval_C,shear_eval,zero_add]
      have e : pt t (t • v) = t • pt 1 v := by
        funext i
        cases i using Fin.cases <;> simp [pt]
      rw [e,scale,mul_comm (t^k),← mul_assoc,inv_mul_cancel₀ nz,one_mul]
    rw [ZMod.card]
    apply lt_of_le_of_lt (Polynomial.natDegree_sub_le ..)
    apply max_lt
    · exact lt_of_le_of_lt (Polynomial.natDegree_map_le.trans ((split_degree _).trans le)) large
    rw [Polynomial.natDegree_X_pow]
    exact large
  have top := congrArg (fun w : Polynomial (ZMod p) => w.coeff k) (sub_eq_zero.mp eq)
  change q.coeff k = _ at top
  simp only [q,Polynomial.coeff_map,Polynomial.coeff_X_pow_self] at top
  have dc := coeff_degree g k k le
  rw [Nat.sub_self] at dc
  have c := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero dc)
  rw [c,eval_C] at top
  change (splitPoly g).coeff k = 1
  rw [c,top,map_one]
end
end CubicLines.Elim

namespace CubicLines.Elim
open Finset MvPolynomial
noncomputable section
variable {p n : ℕ} [Fact p.Prime]
def tailPt (v : BasePt p n) (x : BasePt p (n+1)) : BasePt p n :=
  (fun i => x i.succ) - x 0 • v

lemma recover (v : BasePt p n) (x : BasePt p (n+1)) :
    pt (x 0) (tailPt v x + x 0 • v) = x := by
  unfold tailPt
  rw [sub_add_cancel]
  funext i
  cases i using Fin.cases <;> simp [pt]

lemma normal_zero (v : BasePt p n) (x : BasePt p (n+1)) (f : Coeff p (n+1))
    (h : eval x f = 0) :
    Polynomial.eval (x 0) ((splitPoly (normal v f)).map (eval (tailPt v x))) = 0 := by
  rw [split_eval,normal,map_mul,shear_eval,recover,h,mul_zero]

lemma cub_form {R : Type} [CommRing R] (w : Polynomial R) (deg : w.natDegree ≤ 3)
    (top : w.coeff 3 = 1) : w = cub (w.coeff 2) (w.coeff 1) (w.coeff 0) := by
  conv_lhs => rw [w.as_sum_range_C_mul_X_pow' (show w.natDegree < 4 by omega)]
  simp [sum_range_succ,top,cub]
  ring

lemma quad_form {R : Type} [CommRing R] (w : Polynomial R) (deg : w.natDegree ≤ 2)
    (top : w.coeff 2 = 1) : w = quad (w.coeff 1) (w.coeff 0) := by
  conv_lhs => rw [w.as_sum_range_C_mul_X_pow' (show w.natDegree < 3 by omega)]
  simp [sum_range_succ,top,quad]
  ring

theorem bound (large : 6 < p) (f g : Coeff p (n+1))
    (irr : Irreducible f) (gn : g ≠ 0) (fd : f.totalDegree ≤ 3) (gd : g.totalDegree ≤ 2)
    (fs : scales f 3) (gs : scales g 2) (S : Finset (BasePt p (n+1)))
    (hf : ∀ x ∈ S, eval x f = 0) (hg : ∀ x ∈ S, eval x g = 0) :
    S.card ≤ 12*p^n := by
  obtain ⟨v,fn,qn⟩ := direction large f g irr.ne_zero gn fd gd fs gs
  let F := splitPoly (normal v f)
  let G := splitPoly (normal v g)
  have df := (normal_degree v f).trans fd
  have dg := (normal_degree v g).trans gd
  have eqf := cub_form F ((split_degree _).trans df)
    (leading_one v f 3 fd fs (by omega) fn)
  have eqg := quad_form G ((split_degree _).trans dg)
    (leading_one v g 2 gd gs (by omega) qn)
  refine intersection (p := p) (n := n) (S := S)
    ⟨tailPt v,fun x => x 0,?_,F.coeff 2,F.coeff 1,F.coeff 0,G.coeff 1,G.coeff 0,
      coeff_degree _ 3 2 df,coeff_degree _ 3 1 df,coeff_degree _ 3 0 df,
      coeff_degree _ 2 1 dg,coeff_degree _ 2 0 dg,?_,?_,?_⟩
  · intro x y h
    have e : tailPt v x = tailPt v y := congrArg Prod.fst h
    have a : x 0 = y 0 := congrArg Prod.snd h
    exact (recover v x).symm.trans (by rw [e,a,recover])
  · rw [← eqf]
    exact norm_prime v f irr fn
  · intro x hx
    have h := normal_zero v x f (hf x hx)
    change Polynomial.eval _ (F.map _) = 0 at h
    rw [eqf] at h
    simpa [cub] using h
  · intro x hx
    have h := normal_zero v x g (hg x hx)
    change Polynomial.eval _ (G.map _) = 0 at h
    rw [eqg] at h
    simpa [quad] using h
end
end CubicLines.Elim

namespace CubicLines
open Finset MvPolynomial Elim
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
noncomputable section
def enc (x : HomPt p) : BasePt p 4 := pt x.2 x.1
def dec (x : BasePt p 4) : HomPt p := (fun i => x i.succ,x 0)
omit [Fact p.Prime] in
lemma dec_enc (x : HomPt p) : dec (enc x) = x := by
  apply Prod.ext
  · funext i
    simp [dec,enc,pt]
  simp [dec,enc,pt]
omit [Fact p.Prime] in
lemma enc_dec (x : BasePt p 4) : enc (dec x) = x := by
  funext i
  cases i using Fin.cases <;> simp [dec,enc,pt]
lemma dec_smul (x : BasePt p 4) (t : ZMod p) : dec (t • x) = t • dec x := rfl
def basisVec (p : ℕ) [Fact p.Prime] (i : Fin 5) : HomPt p :=
  dec (Pi.single i (1 : ZMod p))
lemma expand_vec (x : BasePt p 4) : ∑ i, x i • basisVec p i = dec x := by
  apply Prod.ext
  · funext j
    rw [show (∑ i, x i • basisVec p i).1 = ∑ i, (x i • basisVec p i).1 from map_sum (LinearMap.fst (ZMod p) (Pt p) (ZMod p)) (fun i => x i • basisVec p i) univ]
    simp [basisVec,dec,Finset.sum_apply,Pi.single_apply]
  rw [show (∑ i, x i • basisVec p i).2 = ∑ i, (x i • basisVec p i).2 from map_sum (LinearMap.snd (ZMod p) (Pt p) (ZMod p)) (fun i => x i • basisVec p i) univ]
  simp [basisVec,dec,Pi.single_apply]

def polarPoly (T : Tri p) (z : HomPt p) : Coeff p 4 :=
  ∑ i, ∑ j, C (T z (basisVec p j) (basisVec p i)) * X i * X j

lemma polar_eval (T : Tri p) (z : HomPt p) (x : BasePt p 4) :
    eval x (polarPoly T z) = T z (dec x) (dec x) := by
  conv_rhs => rw [← expand_vec x]
  simp only [polarPoly,map_sum,map_mul,eval_C,eval_X,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma polar_deg (T : Tri p) (z : HomPt p) : (polarPoly T z).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro i _
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul ..).trans
  exact Nat.add_le_add ((totalDegree_mul ..).trans (by simp : _ ≤ 1)) (totalDegree_X _).le

structure Model (F : Coeff p 3) where
  T : Tri p
  sym : ∀ a b, T a b = T b a
  swap : ∀ a b c, T a b c = T a c b
  form : Coeff p 4
  irr : Irreducible form
  deg : form.totalDegree ≤ 3
  rep : ∀ x, eval x form = T (dec x) (dec x) (dec x)
  aff : ∀ x, eval x F = T (liftPt x) (liftPt x) (liftPt x)

variable {F : Coeff p 3}
def NoCone (F : Coeff p 3) := ¬ ∃ a : Pt p, ∀ x, eval x F = 0 →
    ∀ t : ZMod p, eval (x + t • (x-a)) F = 0
def NoCyl (F : Coeff p 3) := ¬ ∃ v : Pt p, v ≠ 0 ∧ ∀ x, eval x F = 0 →
    ∀ t : ZMod p, eval (x + t • v) F = 0

lemma polar_nz (M : Model F) (cone : NoCone F) (cyl : NoCyl F)
    (z : HomPt p) (nz : z ≠ 0) (two : (2 : ZMod p) ≠ 0) : polarPoly M.T z ≠ 0 := by
  intro zero
  have q : ∀ u, M.T z u u = 0 := by
    intro u
    have e := polar_eval M.T z (enc u)
    rw [dec_enc,zero,map_zero] at e
    exact e.symm
  have rad : ∀ u v, M.T z u v = 0 := by
    intro u v
    have e := q (u+v)
    simp only [map_add,LinearMap.add_apply,q u,q v,M.swap z v u,zero_add,add_zero] at e
    exact (mul_eq_zero.mp (show 2 * M.T z u v = 0 by rw [two_mul]; exact e)).resolve_left two
  have vanish : ∀ x, eval x F = 0 → ∀ a b : ZMod p, cubicZero M.T (a • liftPt x + b • z) := by
    intro x hx a b
    rw [M.aff] at hx
    have r : ∀ u v, M.T u z v = 0 := by intro u v; rw [M.sym u z,rad]
    have s : ∀ u v, M.T u v z = 0 := by intro u v; rw [M.swap u v z,r]
    unfold cubicZero
    simp [rad,r,s,hx]
  by_cases h : z.2 = 0
  · apply cyl
    refine ⟨z.1,fun e => nz (Prod.ext e h),?_⟩
    intro x hx t
    rw [M.aff]
    have e : liftPt (x + t • z.1) = (1 : ZMod p) • liftPt x + t • z :=
      Prod.ext (by simp [liftPt]) (by simp [liftPt,h])
    rw [e]
    exact vanish x hx _ _
  apply cone
  refine ⟨z.2⁻¹ • z.1,?_⟩
  intro x hx t
  rw [M.aff]
  have e : liftPt (x+t • (x-z.2⁻¹ • z.1)) = (1+t) • liftPt x + (-(t*z.2⁻¹)) • z := by
    apply Prod.ext
    · change x+t • (x-z.2⁻¹ • z.1) = (1+t) • x + (-(t*z.2⁻¹)) • z.1
      rw [smul_sub,add_smul,one_smul,smul_smul,neg_smul]
      abel
    · change (1 : ZMod p) = (1+t)*1 + (-(t*z.2⁻¹))*z.2
      rw [neg_mul,mul_assoc,inv_mul_cancel₀ h]
      ring
  rw [e]
  exact vanish x hx _ _
end
end CubicLines

namespace CubicLines
open Finset MvPolynomial Elim
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Coeff p 3}
noncomputable section
def polarSet (M : Model F) (z : HomPt p) :=
  univ.filter fun u => cubicZero M.T u ∧ M.T z u u = 0
def polarAffine (M : Model F) (z : HomPt p) :=
  univ.filter fun x => liftPt x ∈ polarSet M z
lemma polar_count (M : Model F) (cone : NoCone F) (cyl : NoCyl F)
    (z : HomPt p) (nz : z ≠ 0) (large : 6 < p) :
    (polarSet M z).card ≤ 12*p^3 := by
  have two : (2 : ZMod p) ≠ 0 := by
    have e : ((2 : ℕ) : ZMod p).val = 2 := ZMod.val_natCast_of_lt (by omega)
    intro h
    norm_num at e
    rw [h,ZMod.val_zero] at e
    omega
  have inj : Function.Injective (@enc p) := Function.LeftInverse.injective dec_enc
  rw [← card_image_of_injective _ inj]
  apply bound large M.form (polarPoly M.T z) M.irr (polar_nz M cone cyl z nz two)
    M.deg (polar_deg _ _)
  · intro t x
    rw [M.rep,M.rep,dec_smul]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring
  · intro t x
    rw [polar_eval,polar_eval,dec_smul]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    rw [M.rep,dec_enc]
    exact (mem_filter.mp hu).2.1
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    rw [polar_eval,dec_enc]
    exact (mem_filter.mp hu).2.2

lemma affine_count (S : Finset (Pt p)) (Y : Finset (HomPt p))
    (h : ∀ x ∈ S, ∀ t : ZMod p, t ≠ 0 → t • liftPt x ∈ Y) :
    S.card * (p-1) ≤ Y.card := by
  let U := (univ : Finset (ZMod p)).erase 0
  have size : U.card = p-1 := by simp [U,ZMod.card]
  rw [← size,← card_product]
  apply card_le_card_of_injOn (fun a => a.2 • liftPt a.1)
  · intro a ha
    obtain ⟨u,v⟩ := mem_product.mp ha
    exact h _ u _ (mem_erase.mp v).1
  · rintro ⟨x,t⟩ hx ⟨y,s⟩ _ e
    change t • liftPt x = s • liftPt y at e
    have eq : t = s := by simpa [liftPt] using congrArg Prod.snd e
    subst s
    have tn : t ≠ 0 := (mem_erase.mp (mem_product.mp hx).2).1
    have xy : x = y := congrArg Prod.fst (smul_right_injective _ tn e)
    rw [xy]

lemma affine_polar_count (M : Model F) (cone : NoCone F) (cyl : NoCyl F)
    (z : HomPt p) (nz : z ≠ 0) (large : 6 < p) :
    (polarAffine M z).card ≤ 24*p^2 := by
  have h : (polarAffine M z).card * (p-1) ≤ (polarSet M z).card := by
    apply affine_count
    intro x hx t _
    obtain ⟨a,b⟩ := (mem_filter.mp (mem_filter.mp hx).2).2
    exact mem_filter.mpr ⟨mem_univ _,homogeneous M.T _ a t,by simp [b]⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p-1 by omega)
  apply (h.trans (polar_count M cone cyl z nz large)).trans
  rw [show 12*p^3 = 12*p^2*p by ring,show 24*p^2*(p-1) = 12*p^2*(2*(p-1)) by ring]
  exact Nat.mul_le_mul_left _ (by omega)
end
end CubicLines

namespace CubicLines
open Finset MvPolynomial Elim Module
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Coeff p 3}
lemma plane_polar (M : Model F) (large : 6 < p) (P : Space p)
    (h : ∀ u ∈ P, cubicZero M.T u) (z : HomPt p) (hz : z ∈ P) :
    vectors P ⊆ polarSet M z := by
  intro u hu
  have a : u ∈ P := by simpa [vectors] using hu
  refine mem_filter.mpr ⟨mem_univ _,h u a,?_⟩
  have six : (6 : ZMod p) ≠ 0 := by
    have e : ((6 : ℕ) : ZMod p).val = 6 := ZMod.val_natCast_of_lt large
    intro bad
    norm_num at e
    rw [bad,ZMod.val_zero] at e
    omega
  have pos := h _ (P.add_mem a hz)
  have neg := h _ (P.sub_mem a hz)
  have zero := h z hz
  unfold cubicZero at pos neg zero
  simp only [map_sub,map_add,LinearMap.add_apply,LinearMap.sub_apply] at pos neg
  have e : M.T u u z = M.T z u u := by rw [M.swap u u z,M.sym u z]
  rw [e,M.sym u z] at pos neg
  apply mul_left_cancel₀ six
  linear_combination pos - neg - 2*zero

lemma polar_stars (M : Model F) (cone : NoCone F) (cyl : NoCyl F)
    (large : 6 < p) (S : Finset (Space p))
    (onX : ∀ P ∈ S, ∀ u ∈ P, cubicZero M.T u) (W : Space p) (hw : 1 ≤ finrank (ZMod p) W) :
    ∃ Y : Finset (HomPt p), Y.card ≤ 45*p^3 ∧ ∀ P ∈ S, W ≤ P → vectors P ⊆ Y := by
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show W ≠ ⊥ from
    fun e => by have := Submodule.finrank_eq_zero.mpr e; omega)
  exact ⟨polarSet M z,(polar_count M cone cyl z nz large).trans
    (Nat.mul_le_mul_right _ (by decide)),fun P m sub => plane_polar M large P (onX P m) z (sub hz)⟩

lemma polar_cut (M : Model F) (z : HomPt p) (L : Finset (Pt p))
    (hl : L ∈ lines (locus F)) (out : ¬ L ⊆ polarAffine M z) :
    (L ∩ polarAffine M z).card ≤ 2 := by
  by_contra! big
  obtain ⟨D,sub,sz⟩ := exists_subset_card_eq big
  obtain ⟨x,y,w,xy,xw,yw,rfl⟩ := card_eq_three.mp sz
  have prop : ∀ a ∈ ({x,y,w} : Finset (Pt p)), a ∈ L ∧ M.T z (liftPt a) (liftPt a) = 0 := by
    intro a ha
    obtain ⟨m,k⟩ := mem_inter.mp (sub ha)
    exact ⟨m,(mem_filter.mp (mem_filter.mp k).2).2.2⟩
  obtain ⟨hx,qx⟩ := prop x (by simp)
  obtain ⟨hy,qy⟩ := prop y (by simp)
  obtain ⟨hw,qw⟩ := prop w (by simp)
  obtain ⟨m,_,st⟩ := mem_filter.mp hl
  obtain ⟨s,t,sn,o,e⟩ := affine_three st x y w hx hy hw xy yw.symm
  have tn : t ≠ 0 := by
    intro zero
    rw [zero,add_zero] at o
    apply xw
    simpa [zero,o] using e.symm
  have we : liftPt w = s • liftPt x + t • liftPt y := Prod.ext e (by simp [liftPt,o])
  rw [we] at qw
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,qx,qy] at qw
  have cross : M.T z (liftPt x) (liftPt y) + M.T z (liftPt y) (liftPt x) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero sn tn)
    linear_combination qw
  apply out
  intro a ha
  have f := (mem_filter.mp (mem_powerset.mp m ha)).2
  rw [M.aff] at f
  refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,f,?_⟩⟩
  by_cases eq : a = y
  · exact eq.symm ▸ qy
  obtain ⟨i,j,_,one,ea⟩ := affine_three st x y a hx hy ha xy eq
  have ae : liftPt a = i • liftPt x + j • liftPt y := Prod.ext ea (by simp [liftPt,one])
  rw [ae]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,qx,qy]
  linear_combination (i*j)*cross
end CubicLines

namespace CubicLines
open Finset MvPolynomial Elim Module
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Coeff p 3}
lemma reflect_mem {L : Finset (Pt p)} (size : L.card = p) (st : straight L)
    (x y : Pt p) (hx : x ∈ L) (hy : y ∈ L) : (2 : ZMod p) • x - y ∈ L := by
  obtain ⟨u,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 st
  let f := fun a : ZMod p => a • v + u
  have sub : L ⊆ univ.image f := by
    intro z hz
    obtain ⟨t,e⟩ := hv z hz
    exact mem_image.mpr ⟨t,mem_univ _,e.symm⟩
  have eq := eq_of_subset_of_card_le sub (card_image_le.trans (by rw [card_univ,ZMod.card,size]))
  obtain ⟨a,ha⟩ := hv x hx
  obtain ⟨b,hb⟩ := hv y hy
  change x = a • v + u at ha
  change y = b • v + u at hb
  rw [eq]
  refine mem_image.mpr ⟨2*a-b,mem_univ _,?_⟩
  unfold f
  rw [ha,hb,sub_smul,mul_smul,two_smul,two_smul]
  abel

lemma line_tangent (M : Model F) (large : 18 < p) (L : Finset (Pt p))
    (hl : L ∈ lines (locus F)) (x : Pt p) (hx : x ∈ L) (y : Pt p) (hy : y ∈ L) :
    inSection (cubicZero M.T) (M.T (liftPt x) (liftPt x)) (liftPt y) := by
  obtain ⟨sub,size,st⟩ := mem_filter.mp hl
  have h : ∀ a ∈ L, M.T (liftPt a) (liftPt a) (liftPt a) = 0 := by
    intro a ha
    rw [← M.aff]
    exact (mem_filter.mp (mem_powerset.mp sub ha)).2
  refine ⟨h y hy,?_⟩
  have lin : ∀ u v : Pt p, liftPt ((2 : ZMod p) • u - v) =
      (2 : ZMod p) • liftPt u - liftPt v := by
    intro u v
    exact Prod.ext rfl (by change (1 : ZMod p) = 2*1-1; ring)
  have a := h _ (reflect_mem size st x y hx hy)
  have b := h _ (reflect_mem size st y x hy hx)
  rw [lin] at a b
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    h x hx,h y hy,M.sym (liftPt y) (liftPt x),M.swap (liftPt x) (liftPt y) (liftPt x)] at a b
  have nz : (18 : ZMod p) ≠ 0 := by
    have q : ((18 : ℕ) : ZMod p).val = 18 := ZMod.val_natCast_of_lt large
    intro z
    norm_num at q
    rw [z,ZMod.val_zero] at q
    omega
  apply mul_left_cancel₀ nz
  linear_combination -2*a - b
end CubicLines

namespace CubicLines
open Finset MvPolynomial Elim Module
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Coeff p 3}
noncomputable section
def restrictionVars (A : Pt p →ₗ[ZMod p] HomPt p) (i : Fin 5) : Coeff p 3 :=
  ∑ j : Fin 4, C (enc (A (Pi.single j 1)) i) * X j

lemma restriction_eval (A : Pt p →ₗ[ZMod p] HomPt p) (x : Pt p) (f : Coeff p 4) :
    eval x (aeval (restrictionVars A) f) = eval (enc (A x)) f := by
  have e : (eval x).comp (aeval (restrictionVars A)).toRingHom = eval (enc (A x)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [algebraMap_eq]
    intro i
    simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X,
      restrictionVars,map_sum,map_mul,eval_C,eval_X]
    let E : HomPt p →ₗ[ZMod p] ZMod p :=
      { toFun := fun u => enc u i
        map_add' := by intro a b; cases i using Fin.cases <;> simp [enc,pt]
        map_smul' := by intro t a; cases i using Fin.cases <;> simp [enc,pt] }
    have decomp : ∑ j : Fin 4, x j • (Pi.single j 1 : Pt p) = x := by
      funext k
      simp [Finset.sum_apply,Pi.single_apply]
    change ∑ j, E (A (Pi.single j 1)) * x j = E (A x)
    conv_rhs => rw [← decomp,map_sum,map_sum]
    apply sum_congr rfl
    intro j _
    rw [map_smul,map_smul,smul_eq_mul,mul_comm]
  exact DFunLike.congr_fun e f

def NoHyper (M : Model F) := ∀ H : Space p, finrank (ZMod p) H = 4 →
  ∃ x ∈ H, ¬ cubicZero M.T x

def hyperSet (M : Model F) (H : Space p) :=
  univ.filter fun u => u ∈ H ∧ cubicZero M.T u

lemma hyper_count (M : Model F) (no : NoHyper M) (H : Space p)
    (dim : finrank (ZMod p) H = 4) : (hyperSet M H).card ≤ 3*p^3 := by
  let E := LinearEquiv.ofFinrankEq (R := ZMod p) (Pt p) H (by simp [Pt,dim])
  let A := H.subtype.comp E.toLinearMap
  let g := aeval (restrictionVars A) M.form
  have ev : ∀ x, eval x g = M.T (A x) (A x) (A x) := by
    intro x
    unfold g
    rw [restriction_eval,M.rep,dec_enc]
  have dg : g.totalDegree ≤ 3 := by
    apply le_trans _ M.deg
    apply linear_degree
    intro i
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul ..).trans (by simp)
  have pre : ∀ u ∈ H, ∃ x, A x = u := by
    intro u m
    obtain ⟨x,hx⟩ := E.surjective ⟨u,m⟩
    exact ⟨x,congrArg Subtype.val hx⟩
  have nz : g ≠ 0 := by
    obtain ⟨u,m,n⟩ := no H dim
    obtain ⟨x,rfl⟩ := pre u m
    intro z
    apply n
    rw [cubicZero,← ev,z,map_zero]
  let Z := univ.filter fun x : Pt p => eval x g = 0
  have sub : hyperSet M H ⊆ Z.image A := by
    intro u hu
    obtain ⟨m,n⟩ := (mem_filter.mp hu).2
    obtain ⟨x,rfl⟩ := pre u m
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,(ev x).trans n⟩,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans
    ((sz g nz).trans (Nat.mul_le_mul_right _ dg)))

lemma affine_hyper (M : Model F) (no : NoHyper M) (large : 4 ≤ p) (H : Space p)
    (dim : finrank (ZMod p) H = 4) :
    ((locus F).filter fun x => liftPt x ∈ H).card ≤ 4*p^2 := by
  have low : ((locus F).filter fun x => liftPt x ∈ H).card * (p-1) ≤ (hyperSet M H).card := by
    apply affine_count
    intro x hx t _
    obtain ⟨m,n⟩ := mem_filter.mp hx
    have eq := (mem_filter.mp m).2
    rw [M.aff] at eq
    exact mem_filter.mpr ⟨mem_univ _,H.smul_mem _ n,homogeneous M.T _ eq _⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p-1 by omega)
  apply (low.trans (hyper_count M no H dim)).trans
  rw [show 3*p^3 = p^2*(3*p) by ring,show 4*p^2*(p-1) = p^2*(4*(p-1)) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

lemma no_hyper (M : Model F) (cone : NoCone F) (cyl : NoCyl F) (large : 12 < p) :
    NoHyper M := by
  intro H dim
  by_contra! bad
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show H ≠ ⊥ from
    fun e => by have := Submodule.finrank_eq_zero.mpr e; omega)
  have le := (card_le_card (plane_polar M (by omega) H bad z hz)).trans
    (polar_count M cone cyl z nz (by omega))
  rw [vector_count,dim,ZMod.card,show p^4 = p*p^3 by ring] at le
  exact (not_lt_of_ge le) (Nat.mul_lt_mul_of_pos_right large (by positivity))
end
end CubicLines

namespace CubicLines
open Finset MvPolynomial Elim Module OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Coeff p 3}

def avoids (M : Model F) (S : Finset (Space p)) (x : Pt p) :=
  ∀ P ∈ S, ∃ u ∈ P, M.T (liftPt x) (liftPt x) u ≠ 0

structure GeometryFacts (M : Model F) (S : Finset (Space p)) : Prop where
  dim : ∀ P ∈ S, finrank (ZMod p) P = 3
  onX : ∀ P ∈ S, ∀ u ∈ P, cubicZero M.T u
  free : ∀ L ∈ lines (locus F), ∀ x ∈ L, avoids M S x →
    planeFree (cubicZero M.T) (M.T (liftPt x) (liftPt x)) L x
  few : ∀ x ∈ locus F, M.T (liftPt x) (liftPt x) ≠ 0 → avoids M S x →
    rich (locus F) x → flatAt M.T (liftPt x)
  chart : ∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, ∀ H, Slice P Q R H →
    ∃ (A B C D : HomPt p) (a b c d : ZMod p), a ≠ 0 ∧
      ∀ x ∈ locus F, liftPt x ∈ H → liftPt x ∉ P →
        ∃ u s v t : ZMod p, a*u*v+b*u*t+c*s*v+d*s*t=0 ∧
          liftPt x = u • A + s • B + v • C + t • D

lemma finish_incidence (M : Model F) (S : Finset (Space p)) (h : GeometryFacts M S)
    (cone : NoCone F) (cyl : NoCyl F) (large : 18 < p) :
    IncidenceData (locus F) S := by
  have no := no_hyper M cone cyl (by omega)
  refine ⟨h.dim,polar_stars M cone cyl (by omega) S h.onX,?_,
    affine_hyper M no (by omega),h.chart⟩
  intro H dim
  refine ⟨hyperSet M H,hyper_count M no H dim,?_⟩
  intro P hp sub u hu
  have i : u ∈ P := by simpa [vectors] using hu
  exact mem_filter.mpr ⟨mem_univ _,sub i,h.onX P hp u i⟩

lemma finish_local (M : Model F) (S : Finset (Space p)) (h : GeometryFacts M S)
    (cone : NoCone F) (cyl : NoCyl F) (large : 18 < p) :
    LocalData (locus F) S := by
  let z : HomPt p := (0,1)
  have nz : z ≠ 0 := by simp [z]
  have pick : ∀ P : Space p, ∃ u : HomPt p, u ≠ 0 ∧ (P ∈ S → u ∈ P) := by
    intro P
    by_cases m : P ∈ S
    · obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show P ≠ ⊥ from
        fun e => by have := Submodule.finrank_eq_zero.mpr e; have := h.dim P m; omega)
      exact ⟨u,nu,fun _ => hu⟩
    exact ⟨z,nz,fun i => (m i).elim⟩
  choose v hv using pick
  let D := fun P => polarAffine M (v P)
  have test : ∀ x ∈ locus F, ∀ u, x ∉ polarAffine M u → M.T (liftPt x) (liftPt x) u ≠ 0 := by
    intro x hx u out e
    have eq := (mem_filter.mp hx).2
    rw [M.aff] at eq
    apply out
    refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,eq,?_⟩⟩
    rw [M.sym u,M.swap _ u,e]
  have reg : ∀ x ∈ locus F, x ∉ polarAffine M z → M.T (liftPt x) (liftPt x) ≠ 0 := by
    intro x hx n e
    exact test x hx z n (by rw [e]; rfl)
  have avo : ∀ x ∈ locus F, (∀ P ∈ S, x ∉ D P) → avoids M S x := by
    intro x hx out P hp
    exact ⟨v P,(hv P).2 hp,test x hx _ (out P hp)⟩
  refine ⟨M.T,polarAffine M z,D,M.sym,M.swap,?_,reg,line_tangent M large,?_,?_⟩
  · intro U hu
    obtain ⟨w,wn,rfl⟩ : ∃ w : HomPt p, w ≠ 0 ∧ U = polarAffine M w := by
      rcases mem_insert.mp hu with eq|i
      · exact ⟨z,nz,eq⟩
      obtain ⟨P,_,eq⟩ := mem_image.mp i
      exact ⟨v P,(hv P).1,eq.symm⟩
    exact ⟨(affine_polar_count M cone cyl w wn (by omega)).trans
      (Nat.mul_le_mul_right _ (by decide)),polar_cut M w⟩
  · intro L hl x hx _ out
    exact h.free L hl x hx (avo x (mem_powerset.mp (mem_filter.mp hl).1 hx) out)
  · intro x hx n out
    exact h.few x hx (reg x hx n) (avo x hx out)

def OpenInput :=
  ∀ (q : ℕ) [Fact q.Prime], 128700 ≤ q →
    ∀ F : Coeff q 3, Irreducible F → F.totalDegree = 3 → NoCone F → NoCyl F →
    ∃ (M : Model F) (S : Finset (Space q)), GeometryFacts M S

theorem h1_of_geometry_facts (h : OpenInput) : H1 := by
  apply h1_of_algebra
  intro q inst large F irr deg cone cyl
  obtain ⟨M,S,facts⟩ := h q large F irr deg cone cyl
  exact ⟨S,finish_incidence M S facts cone cyl (by omega),
    finish_local M S facts cone cyl (by omega)⟩
end CubicLines

namespace CubicLines
open MvPolynomial Elim Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def affineVar (p : ℕ) [Fact p.Prime] : Fin 5 → Coeff p 3 := Fin.cases 1 X
def down (p : ℕ) [Fact p.Prime] : Coeff p 4 →ₐ[ZMod p] Coeff p 3 := aeval (affineVar p)

lemma down_degree (g : Coeff p 4) : (down p g).totalDegree ≤ g.totalDegree := by
  apply linear_degree
  intro i
  cases i using Fin.cases <;> simp [affineVar]

lemma down_eval (g : Coeff p 4) (x : Pt p) :
    eval x (down p g) = eval (enc (liftPt x)) g := by
  have eq : (eval x).comp (down p).toRingHom = eval (enc (liftPt x)) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [down,algebraMap_eq]
    intro i
    cases i using Fin.cases <;> simp [down,affineVar,enc,liftPt,pt]
  exact DFunLike.congr_fun eq g

lemma unit_degree_zero (f : Coeff p 3) (h : IsUnit f) : f.totalDegree = 0 := by
  obtain ⟨g,hg⟩ := isUnit_iff_exists_inv.mp h
  have n : g ≠ 0 := by intro e; simp [e] at hg
  have eq := totalDegree_mul_of_isDomain h.ne_zero n
  rw [hg,totalDegree_one] at eq
  omega

lemma lift_irreducible (f : Coeff p 3) (g : Coeff p 4)
    (irr : Irreducible f) (d : f.totalDegree = 3)
    (dg : g.totalDegree ≤ 3) (e : down p g = f) : Irreducible g := by
  have nz : g ≠ 0 := by intro h; apply irr.ne_zero; rw [← e,h,map_zero]
  have step : ∀ a b : Coeff p 4, g = a*b → IsUnit (down p a) → IsUnit a := by
    intro a b hab unit
    have m := (mul_ne_zero_iff.mp (hab ▸ nz : a*b ≠ 0))
    have ef : down p a * down p b = f := by rw [← map_mul,← hab,e]
    have n := mul_ne_zero_iff.mp (show down p a * down p b ≠ 0 by rw [ef]; exact irr.ne_zero)
    have eq := totalDegree_mul_of_isDomain n.1 n.2
    rw [ef,d,unit_degree_zero _ unit] at eq
    have le := down_degree b
    rw [hab,totalDegree_mul_of_isDomain m.1 m.2] at dg
    have zero : a.totalDegree = 0 := by omega
    have ca := totalDegree_eq_zero_iff_eq_C.mp zero
    have cn : coeff 0 a ≠ 0 := by intro z; apply m.1; rw [ca,z,map_zero]
    exact ca.symm ▸ (isUnit_iff_ne_zero.mpr cn).map (C : ZMod p →+* Coeff p 4)
  refine irreducible_iff.mpr ⟨fun u => irr.not_isUnit (e ▸ u.map (down p)),?_⟩
  intro a b h
  have t := (irreducible_iff.mp irr).2 (show f = down p a * down p b by rw [← map_mul,← h,e])
  exact t.imp (step a b h) (step b a (h.trans (mul_comm ..)))

lemma padded (s : Fin 4 →₀ ℕ) (c : ZMod p) :
    ∀ d : ℕ, (monomial s c).totalDegree ≤ d →
      ∃ (r : ZMod p) (l : List (Fin 5)), l.length = d ∧
        monomial s c = C r * (l.map (affineVar p)).prod := by
  apply induction_on_monomial (motive := fun f : Coeff p 3 =>
    ∀ d : ℕ, f.totalDegree ≤ d → ∃ (r : ZMod p) (l : List (Fin 5)), l.length = d ∧
      f = C r * (l.map (affineVar p)).prod)
  · intro a d _
    exact ⟨a,List.replicate d 0,by simp [affineVar]⟩
  intro f i ih d hd
  by_cases z : f = 0
  · exact ⟨0,List.replicate d 0,by simp [z]⟩
  rw [totalDegree_mul_of_isDomain z (X_ne_zero _),totalDegree_X] at hd
  obtain ⟨r,l,len,h⟩ := ih (d-1) (by omega)
  refine ⟨r,i.succ :: l,by simp [len]; omega,?_⟩
  rw [h,List.map_cons,List.prod_cons,show affineVar p i.succ = X i by simp [affineVar]]
  ring
end
end CubicLines

namespace CubicLines
open MvPolynomial Elim Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def coord (p : ℕ) [Fact p.Prime] (i : Fin 5) : Form p :=
  { toFun := fun x => enc x i
    map_add' := by intro a b; cases i using Fin.cases <;> simp [enc,pt]
    map_smul' := by intro t a; cases i using Fin.cases <;> simp [enc,pt] }

def simpleTri (p : ℕ) [Fact p.Prime] (i j k : Fin 5) : Tri p :=
  (coord p i).smulRight ((coord p j).smulRight (coord p k))

def symTri (r : ZMod p) (i j k : Fin 5) : Tri p :=
  (r/6) • (simpleTri p i j k + simpleTri p i k j + simpleTri p j i k +
    simpleTri p j k i + simpleTri p k i j + simpleTri p k j i)

def HasLift (f : Coeff p 3) : Prop :=
  ∃ (g : Coeff p 4) (T : Tri p), down p g = f ∧ g.totalDegree ≤ 3 ∧
    (∀ x, eval x g = T (dec x) (dec x) (dec x)) ∧
    (∀ a b, T a b = T b a) ∧ (∀ a b c, T a b c = T a c b)

lemma single_lift (r : ZMod p) (i j k : Fin 5) (six : (6 : ZMod p) ≠ 0) :
    HasLift (C r * (affineVar p i * (affineVar p j * affineVar p k))) := by
  refine ⟨C r * (X i * (X j * X k)),symTri r i j k,?_,?_,?_,?_,?_⟩
  · simp [down,algebraMap_eq]
  · apply (totalDegree_mul ..).trans
    rw [totalDegree_C,zero_add]
    apply (totalDegree_mul ..).trans
    exact Nat.add_le_add (totalDegree_X _).le ((totalDegree_mul ..).trans (by simp : _ ≤ 2))
  · intro x
    simp [symTri,simpleTri,coord,enc_dec]
    linear_combination -(x i*x j*x k) * (div_mul_cancel₀ r six)
  · intro a b
    apply LinearMap.ext; intro c
    simp [symTri,simpleTri]
    ring
  · intro a b c
    simp [symTri,simpleTri]
    ring

lemma lift_sum {ι : Type} (s : Finset ι) (f : ι → Coeff p 3)
    (h : ∀ i ∈ s, HasLift (f i)) : HasLift (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,T,eg,dg,rg,sg,tg⟩ := h i (mem_insert_self ..)
    obtain ⟨q,U,eq,dq,rq,sq,tq⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨g+q,T+U,by rw [map_add,eg,eq,sum_insert hi],
      (totalDegree_add ..).trans (max_le dg dq),?_,?_,?_⟩
    · intro x; simp only [map_add,rg,rq,LinearMap.add_apply]
    · intro a b; simp only [LinearMap.add_apply,sg a b,sq a b]
    · intro a b c; simp only [LinearMap.add_apply,tg a b c,tq a b c]

theorem model_exists (f : Coeff p 3) (irr : Irreducible f) (d : f.totalDegree = 3)
    (large : 6 < p) : Nonempty (Model f) := by
  have six : (6 : ZMod p) ≠ 0 := by
    have e : ((6 : ℕ) : ZMod p).val = 6 := ZMod.val_natCast_of_lt large
    intro z
    norm_num at e
    rw [z,ZMod.val_zero] at e
    omega
  have lift : HasLift f := by
    rw [f.as_sum]
    apply lift_sum
    intro s hs
    have le : (monomial s (coeff s f)).totalDegree ≤ 3 := by
      rw [totalDegree_monomial _ (mem_support_iff.mp hs)]
      exact (le_totalDegree hs).trans d.le
    obtain ⟨r,l,len,e⟩ := padded _ _ 3 le
    match l with
    | [i,j,k] =>
      rw [e]
      simpa using single_lift r i j k six
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  obtain ⟨g,T,e,dg,rep,sym,swap⟩ := lift
  refine ⟨⟨T,sym,swap,g,lift_irreducible f g irr d dg e,dg,rep,?_⟩⟩
  intro x
  rw [← e,down_eval,rep,dec_enc]
end
end CubicLines

namespace CubicLines
open Finset Module Submodule Elim
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Coeff p 3}
instance spaceFinite (p : ℕ) [Fact p.Prime] : Fintype (Space p) :=
  Fintype.ofInjective (fun P : Space p => (P : Set (HomPt p))) (fun _ _ h => SetLike.coe_injective h)
def planes (M : Model F) : Finset (Space p) :=
  univ.filter fun P => finrank (ZMod p) P = 3 ∧ ∀ u ∈ P, cubicZero M.T u

lemma affine_fill {L : Finset (Pt p)} (size : L.card = p) (st : straight L)
    (x y : Pt p) (hx : x ∈ L) (hy : y ∈ L) (ne : x ≠ y)
    (a b : ZMod p) (one : a+b=1) : a • x + b • y ∈ L := by
  let f := fun t : ZMod p => t • x + (1-t) • y
  have sub : L ⊆ univ.image f := by
    intro z hz
    by_cases e : z = y
    · exact mem_image.mpr ⟨0,mem_univ _,by simp [f,e]⟩
    obtain ⟨u,v,_,sum,eq⟩ := affine_three st x y z hx hy hz ne e
    exact mem_image.mpr ⟨u,mem_univ _,by unfold f; rw [show 1-u=v by rw [← sum]; ring,← eq]⟩
  rw [eq_of_subset_of_card_le sub (card_image_le.trans (by rw [card_univ,ZMod.card,size]))]
  exact mem_image.mpr ⟨a,mem_univ _,by unfold f; rw [show 1-a=b by rw [← one]; ring]⟩
lemma free_of_avoids (M : Model F) (L : Finset (Pt p))
    (hl : L ∈ lines (locus F)) (x : Pt p) (hx : x ∈ L)
    (h : avoids M (planes M) x) :
    planeFree (cubicZero M.T) (M.T (liftPt x) (liftPt x)) L x := by
  intro y hy ne z hz full
  obtain ⟨_,size,st⟩ := mem_filter.mp hl
  let A := (ZMod p) ∙ liftPt x
  let B := A ⊔ (ZMod p) ∙ liftPt y
  let P := B ⊔ (ZMod p) ∙ liftPt z
  have nx : liftPt x ≠ 0 := by simp [liftPt]
  have ny : liftPt y ∉ A := by
    intro m
    obtain ⟨a,eq⟩ := mem_span_singleton.mp m
    have e : a = 1 := by simpa [liftPt] using congrArg Prod.snd eq
    rw [e,one_smul] at eq
    exact ne (congrArg Prod.fst eq)
  have nz : liftPt z ∉ B := by
    intro m
    obtain ⟨u,hu,v,hv,eq⟩ := mem_sup.mp m
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hu
    obtain ⟨b,rfl⟩ := mem_span_singleton.mp hv
    have one : a+b=1 := by simpa [liftPt] using congrArg Prod.snd eq
    have fst : a • x + b • y = z := congrArg Prod.fst eq
    exact hz (fst ▸ affine_fill size st x y hx hy ne a b one)
  have dim : finrank (ZMod p) P = 3 := by
    rw [extend_rank B _ nz,extend_rank A _ ny,finrank_span_singleton nx]
  have all : ∀ u ∈ P, inSection (cubicZero M.T) (M.T (liftPt x) (liftPt x)) u := by
    intro u m
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_sup.mp m
    obtain ⟨t,ht,r,hr,rfl⟩ := mem_sup.mp hv
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp ht
    obtain ⟨b,rfl⟩ := mem_span_singleton.mp hr
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hw
    exact full a b c
  have pin : P ∈ planes M := mem_filter.mpr ⟨mem_univ _,dim,fun u hu => (all u hu).1⟩
  obtain ⟨u,hu,n⟩ := h P pin
  exact n (all u hu).2
end
end CubicLines

namespace CubicLines
open Finset Module Submodule Elim
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Coeff p 3}
noncomputable section

def res (M : Model F) (A x : HomPt p) (t : ZMod p) :=
  3 * M.T A x x - 3 * t * M.T A A x

lemma residual_factor (M : Model F) (A x : HomPt p) (t : ZMod p)
    (a : cubicZero M.T A) (e : cubicZero M.T (x - t • A)) :
    M.T x x x = t * res M A x t := by
  unfold cubicZero at a e
  have eq : M.T x x A = M.T A x x := by rw [M.swap x x A,M.sym x A]
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    a,eq,M.sym x A,M.swap A x A] at e
  unfold res
  linear_combination e

lemma in_base (P H : Space p) (sub : P ≤ H)
    (dp : finrank (ZMod p) P = 3) (dh : finrank (ZMod p) H = 4)
    (A : HomPt p) (ha : A ∈ H) (out : A ∉ P) (x : HomPt p) (hx : x ∈ H) :
    ∃ t : ZMod p, x - t • A ∈ P := by
  have eq : P ⊔ (ZMod p) ∙ A = H := by
    apply eq_of_le_of_finrank_le (sup_le sub (by intro u hu; obtain ⟨a,rfl⟩ := mem_span_singleton.mp hu; exact H.smul_mem a ha))
    rw [extend_rank P A out,dp,dh]
  rw [← eq] at hx
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp hx
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hz
  exact ⟨t,by simpa using hy⟩

lemma residual_zero (M : Model F) (P V : Space p) (A : HomPt p)
    (az : cubicZero M.T A)
    (pz : ∀ x ∈ P, cubicZero M.T x) (vz : ∀ x ∈ V, cubicZero M.T x)
    (C : HomPt p) (cv : C ∈ V) (cp : C ∉ P)
    (s : ZMod p) (cs : C - s • A ∈ P)
    (x : HomPt p) (xv : x ∈ V) (t : ZMod p) (xt : x - t • A ∈ P)
    (two : (2 : ZMod p) ≠ 0) : res M A x t = 0 := by
  have simple : ∀ y ∈ V, ∀ r : ZMod p, y - r • A ∈ P → r ≠ 0 → res M A y r = 0 := by
    intro y hy r h n
    exact (mul_eq_zero.mp ((residual_factor M A y r az (pz _ h)).symm.trans (vz y hy))).resolve_left n
  by_cases tn : t ≠ 0
  · exact simple x xv t xt tn
  replace tn := not_not.mp tn
  subst t
  simp only [zero_smul,sub_zero] at xt
  have sn : s ≠ 0 := by intro e; rw [e,zero_smul,sub_zero] at cs; exact cp cs
  have plus := simple _ (V.add_mem cv xv) s (by rw [add_sub_right_comm]; exact P.add_mem cs xt) sn
  have minus := simple _ (V.sub_mem cv xv) s (by rw [sub_right_comm]; exact P.sub_mem cs xt) sn
  have zero := simple C cv s cs sn
  unfold res at *
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply] at plus minus
  apply mul_left_cancel₀ two
  linear_combination plus + minus - 2*zero
end
end CubicLines

namespace CubicLines
open Module Submodule Elim
variable {p : ℕ} [Fact p.Prime] {F : Coeff p 3}
noncomputable section
def mix (M : Model F) (A x y : HomPt p) (s t : ZMod p) :=
  6 * M.T A x y - 3*s*M.T A A y - 3*t*M.T A A x

lemma split_res (M : Model F) (A x y : HomPt p) (s t : ZMod p)
    (rx : res M A x s = 0) (ry : res M A y t = 0) :
    res M A (x+y) (s+t) = mix M A x y s t := by
  unfold res at *
  unfold mix
  simp only [map_add,LinearMap.add_apply,M.swap A y x]
  linear_combination rx + ry

lemma mix_expand (M : Model F) (W A B C D : HomPt p)
    (a b c d u s v t : ZMod p) :
    mix M W (u • A + s • B) (v • C + t • D) (u*a+s*b) (v*c+t*d) =
      mix M W A C a c*u*v + mix M W A D a d*u*t +
      mix M W B C b c*s*v + mix M W B D b d*s*t := by
  simp only [mix,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

lemma partner (U : Space p) (dim : finrank (ZMod p) U = 2)
    (x : HomPt p) (hx : x ∈ U) (nx : x ≠ 0) :
    ∃ y ∈ U, ∀ z ∈ U, ∃ a b : ZMod p, z = a • x + b • y := by
  let L := (ZMod p) ∙ x
  have sub : L ≤ U := by
    intro u hu
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hu
    exact U.smul_mem t hx
  have dl : finrank (ZMod p) L = 1 := finrank_span_singleton nx
  obtain ⟨y,hy,out⟩ : ∃ y ∈ U, y ∉ L := by
    by_contra! bad
    have eq := le_antisymm sub (show U ≤ L from bad)
    rw [eq,dim] at dl
    contradiction
  have eq : L ⊔ (ZMod p) ∙ y = U := by
    apply eq_of_le_of_finrank_le (sup_le sub ?_)
    · rw [extend_rank L y out,dl,dim]
    intro u hu
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hu
    exact U.smul_mem t hy
  refine ⟨y,hy,?_⟩
  intro z hz
  rw [← eq] at hz
  obtain ⟨r,hr,s,hs,rfl⟩ := mem_sup.mp hz
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hr
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp hs
  exact ⟨a,b,rfl⟩

lemma adjust (P : Space p) (W x y : HomPt p) (a b u s : ZMod p)
    (h : x - a • W ∈ P) (k : y - b • W ∈ P) :
    u • x + s • y - (u*a+s*b) • W ∈ P := by
  have e := P.add_mem (P.smul_mem u h) (P.smul_mem s k)
  rw [smul_sub,smul_sub,smul_smul,smul_smul] at e
  rw [add_smul]
  convert e using 1
  abel
end
end CubicLines

namespace CubicLines
open Finset Module Submodule Elim
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Coeff p 3}

lemma skew_chart (M : Model F) (no : NoHyper M) (two : (2 : ZMod p) ≠ 0)
    (P : Space p) (hp : P ∈ planes M) (Q : Space p) (hq : Q ∈ planes M)
    (R : Space p) (hr : R ∈ planes M) (H : Space p) (sl : Slice P Q R H) :
    ∃ (A B C D : HomPt p) (a b c d : ZMod p), a ≠ 0 ∧
      ∀ x ∈ locus F, liftPt x ∈ H → liftPt x ∉ P →
        ∃ u s v t : ZMod p, a*u*v+b*u*t+c*s*v+d*s*t=0 ∧
          liftPt x = u • A + s • B + v • C + t • D := by
  let U := Q ⊓ H
  let V := R ⊓ H
  have hu : U ≤ H := inf_le_right
  have hv : V ≤ H := inf_le_right
  have sum : U ⊔ V = H := by
    apply eq_of_le_of_finrank_le (sup_le hu hv)
    have e := finrank_sup_add_finrank_inf_eq (Q ⊓ H) (R ⊓ H)
    rw [sl.skew,sl.left,sl.right,finrank_eq_zero.mpr rfl] at e
    change finrank (ZMod p) H ≤ finrank (ZMod p) ↥((Q ⊓ H) ⊔ (R ⊓ H))
    rw [sl.dim]
    omega
  have left : ∀ x ∈ U, cubicZero M.T x := fun x m => (mem_filter.mp hq).2.2 x m.1
  have right : ∀ x ∈ V, cubicZero M.T x := fun x m => (mem_filter.mp hr).2.2 x m.1
  obtain ⟨dp,base⟩ := (mem_filter.mp hp).2
  obtain ⟨W,wu,wp⟩ : ∃ W ∈ U, W ∉ P := by
    by_contra! bad
    exact sl.outsideL bad
  obtain ⟨Z,zv,zp⟩ : ∃ Z ∈ V, Z ∉ P := by
    by_contra! bad
    exact sl.outsideR bad
  have axis := in_base P H sl.base dp sl.dim W (hu wu) wp
  obtain ⟨r,zr⟩ := axis Z (hv zv)
  have rz := residual_zero M P U W (left W wu) base left W wu wp 1
    (by simp)
  have sz := residual_zero M P V W (left W wu) base right Z zv zp r zr
  have fact : ∀ x ∈ U, ∀ y ∈ V, ∀ s t : ZMod p, x - s • W ∈ P → y - t • W ∈ P →
      M.T (x+y) (x+y) (x+y) = (s+t) * mix M W x y s t := by
    intro x hx y hy s t ex ey
    have m : x+y - (s+t) • W ∈ P := by
      rw [add_smul,add_sub_add_comm]
      exact P.add_mem ex ey
    rw [residual_factor M W _ _ (left W wu) (base _ m),
      split_res M _ _ _ _ _ (rz x hx s ex two) (sz y hy t ey two)]
  obtain ⟨w,hw,nw⟩ := no H sl.dim
  rw [← sum] at hw
  obtain ⟨A,ha,C,hc,rfl⟩ := mem_sup.mp hw
  obtain ⟨a,aa⟩ := axis A (hu ha)
  obtain ⟨c,cc⟩ := axis C (hv hc)
  have pivot : mix M W A C a c ≠ 0 := by
    intro e
    apply nw
    rw [cubicZero,fact A ha C hc a c aa cc,e,mul_zero]
  have na : A ≠ 0 := by intro e; apply nw; rw [e,zero_add]; exact right C hc
  have nc : C ≠ 0 := by intro e; apply nw; rw [e,add_zero]; exact left A ha
  obtain ⟨B,hb,ub⟩ := partner U sl.left A ha na
  obtain ⟨D,hd,vd⟩ := partner V sl.right C hc nc
  obtain ⟨b,bb⟩ := axis B (hu hb)
  obtain ⟨d,dd⟩ := axis D (hv hd)
  refine ⟨A,B,C,D,mix M W A C a c,mix M W A D a d,mix M W B C b c,mix M W B D b d,pivot,?_⟩
  intro x hx xh xp
  rw [← sum] at xh
  obtain ⟨l,hl,k,hk,eq⟩ := mem_sup.mp xh
  obtain ⟨u,s,rfl⟩ := ub l hl
  obtain ⟨v,t,rfl⟩ := vd k hk
  refine ⟨u,s,v,t,?_,by rw [← eq,add_assoc (u • A + s • B)]⟩
  have i := adjust P W A B a b u s aa bb
  have j := adjust P W C D c d v t cc dd
  have non : u*a+s*b+(v*c+t*d) ≠ 0 := by
    intro zero
    apply xp
    have e := P.add_mem i j
    rw [← add_sub_add_comm,← add_smul,zero,zero_smul,sub_zero,eq] at e
    exact e
  have g := (mem_filter.mp hx).2
  rw [M.aff,← eq,fact _ hl _ hk _ _ i j,mix_expand] at g
  exact (mul_eq_zero.mp g).resolve_left non
end CubicLines

namespace CubicLines
open Elim MvPolynomial Finset OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1
open scoped Classical

def SixLines :=
  ∀ (p : ℕ) [Fact p.Prime], 128700 ≤ p →
    ∀ (F : Coeff p 3) (M : Model F), ∀ x ∈ locus F,
      M.T (liftPt x) (liftPt x) ≠ 0 → avoids M (planes M) x →
      rich (locus F) x → flatAt M.T (liftPt x)

theorem h1_of_six (six : SixLines) : H1 := by
  apply h1_of_geometry_facts
  intro q inst large F irr deg cone cyl
  obtain ⟨M⟩ := model_exists F irr deg (by omega)
  have two : (2 : ZMod q) ≠ 0 := by
    have e : ((2 : ℕ) : ZMod q).val = 2 := ZMod.val_natCast_of_lt (by omega)
    intro z
    norm_num at e
    rw [z,ZMod.val_zero] at e
    omega
  exact ⟨M,planes M,fun _ h => (mem_filter.mp h).2.1,fun _ h => (mem_filter.mp h).2.2,
    free_of_avoids M,six q large F M,skew_chart M (no_hyper M cone cyl (by omega)) two⟩
end CubicLines

namespace CubicLines.Interp
open Module Submodule Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K]
abbrev V (K : Type) := Fin 3 → K
abbrev T3 (K : Type) [Field K] := V K →ₗ[K] V K →ₗ[K] V K →ₗ[K] K
abbrev Lin (K : Type) [Field K] := V K →ₗ[K] K
def poly (c : Fin 10 → K) (x : V K) :=
  c 0 * x 0^3 + c 1 * x 1^3 + c 2 * x 2^3 +
  c 3 * x 0^2*x 1 + c 4 * x 0^2*x 2 + c 5 * x 1^2*x 0 +
  c 6 * x 1^2*x 2 + c 7 * x 2^2*x 0 + c 8 * x 2^2*x 1 + c 9 * x 0*x 1*x 2
def table (K : Type) [Field K] : (Fin 10 → K) →ₗ[K] (V K → K) where
  toFun := poly
  map_add' := by intro x y; funext t; simp [poly]; ring
  map_smul' := by intro a x; funext t; simp [poly]; ring

def axis (K : Type) [Field K] (i : Fin 3) : V K := Pi.single i 1
lemma basis_sum (x : V K) : x = ∑ i, x i • axis K i := by
  funext j
  simp [Finset.sum_apply,axis,Pi.single_apply]

set_option maxHeartbeats 1200000 in
lemma diagonal (T : T3 K) : (fun x => T x x x) ∈ (table K).range := by
  let t := fun i j k => T (axis K i) (axis K j) (axis K k)
  refine ⟨![t 0 0 0,t 1 1 1,t 2 2 2,
    t 0 0 1+t 0 1 0+t 1 0 0,t 0 0 2+t 0 2 0+t 2 0 0,
    t 1 1 0+t 1 0 1+t 0 1 1,t 1 1 2+t 1 2 1+t 2 1 1,
    t 2 2 0+t 2 0 2+t 0 2 2,t 2 2 1+t 2 1 2+t 1 2 2,
    t 0 1 2+t 0 2 1+t 1 0 2+t 1 2 0+t 2 0 1+t 2 1 0],?_⟩
  funext x
  conv_rhs => rw [basis_sum x]
  simp [table,poly,t,Fin.sum_univ_succ]
  ring

def lin (a : V K) : Lin K :=
  ∑ i, a i • (LinearMap.proj i : Lin K)

lemma lin_inj : Function.Injective (lin (K := K)) := by
  intro a b e
  funext j
  have h := DFunLike.congr_fun e (axis K j)
  simpa [lin,LinearMap.sum_apply,axis,Pi.single_apply] using h

def mult (B : V K →ₗ[K] Lin K) : V K →ₗ[K] (V K → K) where
  toFun a x := B x x * lin a x
  map_add' := by
    intro a b
    funext x
    simp [lin,LinearMap.sum_apply,add_mul,sum_add_distrib,mul_add]
  map_smul' := by
    intro c a
    funext x
    simp [lin,LinearMap.sum_apply,mul_assoc,← Finset.mul_sum]
    ring

lemma mult_inj (B : V K →ₗ[K] Lin K) (w : V K) (nw : B w w ≠ 0)
    (two : (2 : K) ≠ 0) : Function.Injective (mult B) := by
  intro a b eq
  apply lin_inj
  apply LinearMap.ext
  intro x
  have exactAt : ∀ z, B z z ≠ 0 → lin a z = lin b z :=
    fun z nz => mul_left_cancel₀ nz (congrFun eq z)
  have e := exactAt w nw
  by_cases h : B x x ≠ 0
  · exact exactAt x h
  by_cases k : B (w+x) (w+x) ≠ 0
  · have t := exactAt _ k
    rw [map_add,map_add,e] at t
    exact add_left_cancel t
  have r : B (w-x) (w-x) ≠ 0 := by
    intro m
    apply nw
    replace k := not_not.mp k
    replace h := not_not.mp h
    simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,h] at k m
    apply mul_left_cancel₀ two
    linear_combination k + m
  have t := exactAt _ r
  rw [map_sub,map_sub,e] at t
  exact sub_right_inj.mp t
def times (B : V K →ₗ[K] Lin K) (l : Lin K) : T3 K :=
  LinearMap.mk₂ K (fun x y => B x y • l)
    (by intros; simp [add_smul]) (by intros; simp [mul_smul])
    (by intros; simp [add_smul]) (by intros; simp [mul_smul])

lemma product_mem (a b c : Lin K) :
    (fun x => a x*b x*c x) ∈ (table K).range :=
  diagonal (times (a.smulRight b) c)

variable {ι : Type} [Fintype ι]
def atPts (v : ι → V K) : (table K).range →ₗ[K] (ι → K) where
  toFun f i := f.val (v i)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma onto (v : ι → V K)
    (sep : ∀ i, ∃ a b c : Lin K, a (v i)*b (v i)*c (v i) ≠ 0 ∧
      ∀ j, j ≠ i → a (v j)*b (v j)*c (v j) = 0) :
    (atPts v).range = ⊤ := by
  apply eq_top_iff.mpr
  intro f _
  have single : ∀ i, (Pi.single i (f i) : ι → K) ∈ (atPts v).range := by
    intro i
    obtain ⟨a,b,c,n,z⟩ := sep i
    refine ⟨(f i / (a (v i)*b (v i)*c (v i))) •
      (⟨_,product_mem a b c⟩ : (table K).range),?_⟩
    funext j
    change _ * (a (v j)*b (v j)*c (v j)) = _
    by_cases e : j = i
    · subst j; rw [div_mul_cancel₀ _ n]; simp
    simp [z j e,e]
  have eq : f = ∑ i, Pi.single i (f i) := by
    funext j
    simp [Finset.sum_apply,Finset.sum_pi_single]
  rw [eq]
  exact sum_mem fun i _ => single i

lemma interpolate (v : ι → V K) (size : Fintype.card ι = 7)
    (sep : ∀ i, ∃ a b c : Lin K, a (v i)*b (v i)*c (v i) ≠ 0 ∧
      ∀ j, j ≠ i → a (v j)*b (v j)*c (v j) = 0)
    (B : V K →ₗ[K] Lin K) (w : V K) (nw : B w w ≠ 0)
    (two : (2 : K) ≠ 0) (T : T3 K)
    (q : ∀ i, B (v i) (v i) = 0) (c : ∀ i, T (v i) (v i) (v i) = 0) :
    ∃ l : Lin K, ∀ x, T x x x = B x x * l x := by
  let m := (mult B).codRestrict (table K).range (fun a => diagonal (times B (lin a)))
  have inj : Function.Injective m := fun a b e => mult_inj B w nw two (congrArg Subtype.val e)
  have dim := LinearMap.finrank_range_of_inj inj
  rw [finrank_pi,Fintype.card_fin] at dim
  have le := (table K).finrank_range_le
  rw [finrank_pi,Fintype.card_fin] at le
  have r := (atPts v).finrank_range_add_finrank_ker
  rw [onto v sep,finrank_top,finrank_pi,size] at r
  have eq : m.range = (atPts v).ker := by
    apply eq_of_le_of_finrank_le _ (by omega)
    rintro _ ⟨a,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change B (v i) (v i) * lin a (v i) = 0
    rw [q,zero_mul]
  have h : (⟨_,diagonal T⟩ : (table K).range) ∈ m.range := by
    rw [eq]
    exact LinearMap.mem_ker.mpr (funext c)
  obtain ⟨a,ea⟩ := h
  exact ⟨lin a,fun x => congrFun (congrArg Subtype.val ea.symm) x⟩
end
end CubicLines.Interp

namespace CubicLines.Interp
open Module Finset Submodule
open scoped Classical
variable {ι K : Type} [Field K] [Fintype ι]
def Good (v : ι → V K) (i a b : ι) :=
  ∃ l : Lin K, l (v i) ≠ 0 ∧ l (v a) = 0 ∧ l (v b) = 0
omit [Fintype ι] in
lemma rev {v : ι → V K} {i a b : ι} (g : Good v i a b) : Good v i b a := by
  obtain ⟨l,n,m,k⟩ := g
  exact ⟨l,n,k,m⟩

def Matching (v : ι → V K) := ∀ i a b c, a ≠ i → b ≠ i → c ≠ i →
  a ≠ b → a ≠ c → b ≠ c → Good v i a b ∨ Good v i a c

lemma separator (v : ι → V K) (size : Fintype.card ι = 7) (ok : Matching v) (i : ι) :
    ∃ a b c : Lin K, a (v i)*b (v i)*c (v i) ≠ 0 ∧
      ∀ j, j ≠ i → a (v j)*b (v j)*c (v j) = 0 := by
  let S := (univ : Finset ι).erase i
  have sz : S.card = 6 := by simp [S,size]
  have out : ∀ j ∈ S, j ≠ i := fun _ m => (mem_erase.mp m).1
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp (show 2 < S.card by omega)
  obtain ⟨r,s,hr,hs,rs,g⟩ : ∃ r s, r ∈ S ∧ s ∈ S ∧ r ≠ s ∧ Good v i r s := by
    rcases ok i x y z (out x hx) (out y hy) (out z hz) xy xz yz with e|e
    · exact ⟨x,y,hx,hy,xy,e⟩
    exact ⟨x,z,hx,hz,xz,e⟩
  let D := (S.erase r).erase s
  have ds : D.card = 4 := by
    unfold D
    rw [card_erase_of_mem (mem_erase.mpr ⟨rs.symm,hs⟩),card_erase_of_mem hr,sz]
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,eq⟩ := card_eq_four.mp ds
  have far : ∀ j ∈ ({a,b,c,d} : Finset ι), j ≠ i := by
    rw [← eq]
    exact fun j m => out j (mem_erase.mp (mem_erase.mp m).2).2
  have ai := far a (by simp)
  have bi := far b (by simp)
  have ci := far c (by simp)
  have di := far d (by simp)
  have pair : (Good v i a b ∧ Good v i c d) ∨ (Good v i a c ∧ Good v i b d) := by
    by_cases h : Good v i a b
    · by_cases k : Good v i c d
      · exact Or.inl ⟨h,k⟩
      exact Or.inr ⟨rev ((ok i c d a ci di ai cd ac.symm ad.symm).resolve_left k),
        rev ((ok i d c b di ci bi cd.symm bd.symm bc.symm).resolve_left (fun e => k (rev e)))⟩
    exact Or.inr ⟨(ok i a b c ai bi ci ab ac bc).resolve_left h,
      (ok i b a d bi ai di ab.symm bd ad).resolve_left (fun e => h (rev e))⟩
  have cover : ∀ j, j ≠ i → j = r ∨ j = s ∨ j = a ∨ j = b ∨ j = c ∨ j = d := by
    intro j ji
    by_cases jr : j = r
    · exact Or.inl jr
    by_cases js : j = s
    · exact Or.inr (.inl js)
    have m : j ∈ D := mem_erase.mpr ⟨js,mem_erase.mpr ⟨jr,mem_erase.mpr ⟨ji,mem_univ _⟩⟩⟩
    rw [eq] at m
    exact Or.inr (.inr (by simpa using m))
  obtain ⟨l,n,lr,ls⟩ := g
  rcases pair with ⟨⟨m,o,e,f⟩,⟨t,u,w,q⟩⟩|⟨⟨m,o,e,f⟩,⟨t,u,w,q⟩⟩ <;>
    refine ⟨l,m,t,mul_ne_zero (mul_ne_zero n o) u,?_⟩ <;>
    intro j ji <;> rcases cover j ji with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [lr,ls,e,f,w,q]
end CubicLines.Interp

namespace CubicLines.Interp
open Module Submodule
open scoped Classical
variable {K ι : Type} [Field K]

def Distinct (v : ι → V K) := ∀ i j, i ≠ j → ∀ t : K, v i ≠ t • v j

lemma dependent (v : ι → V K) (dist : Distinct v) (i a b : ι)
    (ai : a ≠ i) (bi : b ≠ i) (_ab : a ≠ b) (bad : ¬ Good v i a b) :
    ∃ r s : K, r ≠ 0 ∧ s ≠ 0 ∧ v i + s • v a = r • v b := by
  let W := (K ∙ v a) ⊔ (K ∙ v b)
  have hi : v i ∈ W := by
    by_contra n
    obtain ⟨l,nz,le⟩ := exists_le_ker_of_notMem n
    exact bad ⟨l,nz,le ((le_sup_left : K ∙ v a ≤ W) (mem_span_singleton_self _)),
      le ((le_sup_right : K ∙ v b ≤ W) (mem_span_singleton_self _))⟩
  obtain ⟨x,hx,y,hy,e⟩ := mem_sup.mp hi
  obtain ⟨s,rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hy
  refine ⟨r,-s,?_,?_,?_⟩
  · intro z; apply dist i a ai.symm s; simpa [z] using e.symm
  · intro z; apply dist i b bi.symm r; simpa [neg_eq_zero.mp z] using e.symm
  rw [← e,neg_smul]
  abel

lemma binary (B : V K →ₗ[K] Lin K) (T : T3 K) (x y : V K)
    (bx : B x x = 0) (byy : B y y = 0) (cx : T x x x = 0) (cy : T y y y = 0)
    (s t : K) (sn : s ≠ 0) (tn : t ≠ 0) (ne : s ≠ t)
    (bs : B (x+s • y) (x+s • y) = 0)
    (cs : T (x+s • y) (x+s • y) (x+s • y) = 0)
    (ct : T (x+t • y) (x+t • y) (x+t • y) = 0) (a b : K) :
    B (a • x+b • y) (a • x+b • y) = 0 ∧
    T (a • x+b • y) (a • x+b • y) (a • x+b • y) = 0 := by
  let l := T x x y + T x y x + T y x x
  let r := T y y x + T y x y + T x y y
  have cut : ∀ u : K, u ≠ 0 → T (x+u • y) (x+u • y) (x+u • y) = 0 → l + u*r = 0 := by
    intro u n h
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,cx,cy] at h
    apply mul_left_cancel₀ n
    unfold l r
    linear_combination h
  have e := cut s sn cs
  have f := cut t tn ct
  have rz : r = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination e - f
  have lz : l = 0 := by simpa [rz] using e
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,bx,byy,cx,cy] at bs ⊢
  constructor
  · apply mul_left_cancel₀ sn
    linear_combination (a*b)*bs
  · unfold l at lz
    unfold r at rz
    linear_combination (a^2*b)*lz + (a*b^2)*rz

lemma matching_of_no_plane (v : ι → V K) (dist : Distinct v)
    (B : V K →ₗ[K] Lin K) (T : T3 K) (q : ∀ i, B (v i) (v i) = 0)
    (c : ∀ i, T (v i) (v i) (v i) = 0)
    (no : ∀ i j, i ≠ j → ¬ ∀ a b : K,
      let w := a • v i+b • v j
      B w w = 0 ∧ T w w w = 0) : Matching v := by
  intro i a j k ai ji ki aj ak jk
  by_contra! bad
  obtain ⟨r,s,rn,sn,es⟩ := dependent v dist i a j ai ji aj bad.1
  obtain ⟨u,t,un,tn,et⟩ := dependent v dist i a k ai ki ak bad.2
  have ne : s ≠ t := by
    intro e
    subst t
    apply dist j k jk (r⁻¹*u)
    rw [mul_smul,← et,es,inv_smul_smul₀ rn]
  apply no i a ai.symm
  intro x y
  apply binary B T _ _ (q i) (q a) (c i) (c a) s t sn tn ne
  · simp [es,q]
  · simp [es,c]
  · simp [et,c]
end CubicLines.Interp

namespace CubicLines
open Finset Module Submodule Elim Interp
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Coeff p 3}
noncomputable section
abbrev Dir (p : ℕ) := Fin 3 → ZMod p

structure Frame (M : Model F) (x : Pt p) where
  E : Dir p →ₗ[ZMod p] HomPt p
  inj : Function.Injective E
  last : ∀ u, (E u).2 = 0
  tan : ∀ u, M.T (liftPt x) (liftPt x) (E u) = 0
  onto : ∀ w : HomPt p, w.2 = 0 → M.T (liftPt x) (liftPt x) w = 0 → ∃ u, E u = w

lemma frame_exists (M : Model F) (x : Pt p) (z : cubicZero M.T (liftPt x))
    (reg : M.T (liftPt x) (liftPt x) ≠ 0) : Nonempty (Frame M x) := by
  let g := M.T (liftPt x) (liftPt x)
  let I := LinearMap.inl (ZMod p) (Pt p) (ZMod p)
  let h := g.comp I
  have ne : h ≠ 0 := by
    intro e
    apply reg
    apply LinearMap.ext
    intro u
    have eq : u = I (u.1-u.2 • x) + u.2 • liftPt x := by
      apply Prod.ext <;> simp [I,liftPt]
    have hu : g (I (u.1-u.2 • x)) = 0 := DFunLike.congr_fun e _
    change g u = 0
    have zx : g (liftPt x) = 0 := z
    conv_lhs => rw [eq,map_add,map_smul,hu,zx,smul_zero,zero_add]
  have dim := h.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr ne),
    finrank_top,finrank_self,finrank_pi,Fintype.card_fin] at dim
  let A := LinearEquiv.ofFinrankEq (R := ZMod p) (Dir p) h.ker
    (by rw [finrank_pi,Fintype.card_fin]; omega)
  let E := I.comp (h.ker.subtype.comp A.toLinearMap)
  refine ⟨⟨E,?_,fun u => rfl,fun u => (A u).property,?_⟩⟩
  · intro u v eq
    exact A.injective (Subtype.ext (congrArg Prod.fst eq))
  intro w last hw
  have e : I w.1 = w := Prod.ext rfl last.symm
  have m : w.1 ∈ h.ker := show g (I w.1) = 0 by rw [e]; exact hw
  obtain ⟨u,hu⟩ := A.surjective ⟨w.1,m⟩
  exact ⟨u,(congrArg (fun r : h.ker => I r.val) hu).trans e⟩

variable {M : Model F} {x : Pt p}
def Frame.B (fr : Frame M x) : Dir p →ₗ[ZMod p] Lin (ZMod p) :=
  LinearMap.mk₂ (ZMod p) (fun a b => M.T (liftPt x) (fr.E a) (fr.E b))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

def Frame.C (fr : Frame M x) : T3 (ZMod p) :=
  LinearMap.mk₂ (ZMod p) (fun a b => (M.T (fr.E a) (fr.E b)).comp fr.E)
    (by intros; apply LinearMap.ext; intro u; simp)
    (by intros; apply LinearMap.ext; intro u; simp)
    (by intros; apply LinearMap.ext; intro u; simp)
    (by intros; apply LinearMap.ext; intro u; simp)

lemma translate (M : Model F) (X u : HomPt p) (z : cubicZero M.T X)
    (tan : M.T X X u = 0) (t : ZMod p) :
    M.T (u+t • X) (u+t • X) (u+t • X) = M.T u u u + 3*t*M.T X u u := by
  have e : M.T u u X = M.T X u u := by rw [M.swap u u X,M.sym u X]
  unfold cubicZero at z
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,e,
    M.sym u X,M.swap X u X,z,tan]
  ring

lemma Frame.nonflat (fr : Frame M x) (z : cubicZero M.T (liftPt x))
    (nf : ¬ flatAt M.T (liftPt x)) : ∃ u, fr.B u u ≠ 0 := by
  by_contra! all
  apply nf
  intro w hw
  have last : (w-w.2 • liftPt x).2 = 0 := by simp [liftPt]
  have zz : M.T (liftPt x) (liftPt x) (liftPt x) = 0 := z
  obtain ⟨u,e⟩ := fr.onto _ last (by rw [map_sub,map_smul,hw,zz,smul_zero,sub_zero])
  have b : M.T (liftPt x) (fr.E u) (fr.E u) = 0 := all u
  rw [e] at b
  simpa [M.swap (liftPt x) w (liftPt x),hw,zz] using b
end
end CubicLines

namespace CubicLines
open Module Finset Submodule Elim Interp
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Coeff p 3} {M : Model F} {x : Pt p}

lemma Frame.no_graph (fr : Frame M x) (z : cubicZero M.T (liftPt x))
    (avo : avoids M (planes M) x) (three : (3 : ZMod p) ≠ 0)
    (l : Lin (ZMod p)) (rel : ∀ u, fr.C u u u = fr.B u u * l u) : False := by
  let f : Dir p →ₗ[ZMod p] ZMod p := (-(3 : ZMod p)⁻¹) • l
  let G := fr.E + f.smulRight (liftPt x)
  have eq : ∀ u, G u = fr.E u + f u • liftPt x := fun _ => rfl
  have inj : Function.Injective G := by
    intro u v e
    rw [eq,eq] at e
    have t : f u = f v := by simpa [fr.last,liftPt] using congrArg Prod.snd e
    rw [t] at e
    exact fr.inj (add_right_cancel e)
  have dim : finrank (ZMod p) G.range = 3 := by
    rw [LinearMap.finrank_range_of_inj inj,finrank_pi,Fintype.card_fin]
  have onX : ∀ w ∈ G.range, cubicZero M.T w := by
    rintro _ ⟨u,rfl⟩
    rw [cubicZero,eq,translate M _ _ z (fr.tan u)]
    change fr.C u u u + 3 * (-(3 : ZMod p)⁻¹ * l u) * fr.B u u = 0
    rw [rel,← mul_assoc,mul_neg,mul_inv_cancel₀ three]
    ring
  obtain ⟨u,hu,non⟩ := avo G.range (mem_filter.mpr ⟨mem_univ _,dim,onX⟩)
  obtain ⟨w,rfl⟩ := hu
  apply non
  rw [eq,map_add,map_smul,fr.tan,z,smul_zero,zero_add]

lemma lines_equal {X : Finset (Pt p)} {L N : Finset (Pt p)}
    (hl : L ∈ lines X) (hn : N ∈ lines X)
    (xl : x ∈ L) (xn : x ∈ N) (y : Pt p) (yl : y ∈ L) (yn : y ∈ N) (yx : y ≠ x) :
    L = N := by
  obtain ⟨_,sl,tl⟩ := mem_filter.mp hl
  obtain ⟨_,sn,tn⟩ := mem_filter.mp hn
  apply eq_of_subset_of_card_le _ (by omega)
  intro z hz
  by_cases e : z = x
  · exact e.symm ▸ xn
  obtain ⟨a,b,_,one,eq⟩ := affine_three tl y x z yl xl hz yx e
  rw [eq]
  exact affine_fill sn tn y x yn xn yx a b one

lemma Frame.direction_zero (fr : Frame M x) (large : 18 < p)
    (L : Finset (Pt p)) (m : L ∈ lines (locus F)) (hx : x ∈ L)
    (y : Pt p) (hy : y ∈ L) :
    ∃ v, fr.E v = liftPt y - liftPt x ∧ fr.B v v = 0 ∧ fr.C v v v = 0 := by
  obtain ⟨yy,xy⟩ := line_tangent M large L m x hx y hy
  obtain ⟨xx,yx⟩ := line_tangent M large L m y hy x hx
  unfold cubicZero at yy xx
  obtain ⟨v,ev⟩ := fr.onto (liftPt y - liftPt x) (by simp [liftPt]) (by rw [map_sub,xy,xx,sub_zero])
  have e : M.T (liftPt x) (liftPt y) (liftPt y) = 0 := by
    rw [M.sym,M.swap]; exact yx
  refine ⟨v,ev,?_,?_⟩
  · change M.T (liftPt x) (fr.E v) (fr.E v) = 0
    rw [ev]
    simp [M.swap (liftPt x) (liftPt y) (liftPt x),xy,xx,e]
  change M.T (fr.E v) (fr.E v) (fr.E v) = 0
  rw [ev]
  simp [M.sym (liftPt y) (liftPt x),M.swap (liftPt x) (liftPt y) (liftPt x),xy,yx,xx,yy,e]
end CubicLines

namespace CubicLines
open Module Finset Submodule Elim Interp
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Coeff p 3} {M : Model F} {x : Pt p}

lemma Frame.no_pair (fr : Frame M x) (z : cubicZero M.T (liftPt x))
    (avo : avoids M (planes M) x) (L : Finset (Pt p)) (hl : L ∈ lines (locus F))
    (hx : x ∈ L) (y w : Pt p) (hy : y ∈ L) (ne : x ≠ y) (hw : w ∉ L)
    (r s : Dir p) (er : fr.E r = liftPt y - liftPt x) (es : fr.E s = liftPt w - liftPt x) :
    ¬ ∀ a b : ZMod p, let v := a • r + b • s
      fr.B v v = 0 ∧ fr.C v v v = 0 := by
  intro bad
  apply free_of_avoids M L hl x hx avo y hy ne w hw
  intro a b c
  let v := b • r + c • s
  have eq : a • liftPt x + b • liftPt y + c • liftPt w =
      fr.E v + (a+b+c) • liftPt x := by
    unfold v
    rw [map_add,map_smul,map_smul,er,es,smul_sub,smul_sub,add_smul,add_smul]
    abel
  obtain ⟨q,h⟩ := bad b c
  change M.T (liftPt x) (fr.E v) (fr.E v) = 0 at q
  change M.T (fr.E v) (fr.E v) (fr.E v) = 0 at h
  rw [eq]
  constructor
  · rw [cubicZero,translate M _ _ z (fr.tan v),q,h,mul_zero,zero_add]
  rw [map_add,map_smul,fr.tan,z,smul_zero,zero_add]

theorem six_lines : SixLines := by
  intro q inst large F M x hx reg avo richX
  have z : cubicZero M.T (liftPt x) := by
    rw [cubicZero,← M.aff]
    exact (mem_filter.mp hx).2
  obtain ⟨fr⟩ := frame_exists M x z reg
  by_contra nf
  obtain ⟨w,nw⟩ := fr.nonflat z nf
  unfold rich at richX
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq richX
  have size : Fintype.card S = 7 := by rw [Fintype.card_coe]; exact sz
  have mem (i : S) : i.val ∈ lines (locus F) := (mem_filter.mp (sub i.property)).1
  have hit (i : S) : x ∈ i.val := (mem_filter.mp (sub i.property)).2
  have pick (i : S) : ∃ y ∈ i.val, y ≠ x := by
    have big := (mem_filter.mp (mem i)).2.1
    exact exists_mem_ne (by omega) _
  choose y hy diff using pick
  have pts (i : S) := fr.direction_zero (by omega) _ (mem i) (hit i) (y i) (hy i)
  choose v ev b c using pts
  have outside : ∀ i j : S, i ≠ j → y j ∉ i.val := by
    intro i j ne hj
    exact ne (Subtype.ext (lines_equal (mem i) (mem j) (hit i) (hit j) (y j) hj (hy j) (diff j)))
  have dist : Distinct v := by
    intro i j ne t eq
    apply outside j i ne.symm
    have e := congrArg fr.E eq
    rw [ev,map_smul,ev] at e
    have a : y i - x = t • (y j - x) := congrArg Prod.fst e
    have r : y i = t • y j + (1-t) • x := by
      rw [sub_smul,one_smul]
      rw [smul_sub] at a
      rw [← sub_add_cancel (y i) x,a]
      abel
    rw [r]
    obtain ⟨_,l,st⟩ := mem_filter.mp (mem j)
    exact affine_fill l st _ _ (hy j) (hit j) (diff j) _ _ (by ring)
  have ok := matching_of_no_plane v dist fr.B fr.C b c
    (fun i j ne => fr.no_pair z avo _ (mem i) (hit i) _ _ (hy i) (diff i).symm
      (outside i j ne) _ _ (ev i) (ev j))
  have two : (2 : ZMod q) ≠ 0 := by
    have e : ((2 : ℕ) : ZMod q).val = 2 := ZMod.val_natCast_of_lt (by omega)
    intro h
    norm_num at e
    rw [h,ZMod.val_zero] at e
    omega
  have three : (3 : ZMod q) ≠ 0 := by
    have e : ((3 : ℕ) : ZMod q).val = 3 := ZMod.val_natCast_of_lt (by omega)
    intro h
    norm_num at e
    rw [h,ZMod.val_zero] at e
    omega
  obtain ⟨l,rel⟩ := interpolate v size (separator v size ok) fr.B w nw two fr.C b c
  exact fr.no_graph z avo three l rel
end CubicLines

theorem OMA.solution : OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1.H1 :=
  CubicLines.h1_of_six CubicLines.six_lines
