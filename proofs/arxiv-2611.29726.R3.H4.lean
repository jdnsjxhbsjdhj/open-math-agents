import OMAReductions.R_arxiv_2611_29726_R3
import Mathlib

/-
Step H4 of 4 of the reduction arxiv-2611.29726.R3. About the reduction and its four steps together:
This proves the formal statement as written (Schrijver's bound, Conjecture B of arXiv 2611.29726, proved by J. Wang,
Zenodo 10.5281/zenodo.25162974, CC BY 4.0). It does not address the c_d conjecture described in the site's problem text.

Ported from the Lean 4 archive "Schrijver" by Jianfeng Wang, version 1.0.0,
https://doi.org/10.5281/zenodo.25162974,
https://github.com/yukiiqwq245/Math/tree/29ad0b81f62f2312db6718788caa52daaf7c6e17/Schrijver
Licence: CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Changes: only the declarations this step uses, joined in one file, names shortened, the
score-table certificates replaced by a verified counting recursion, and a bridge to the
statement of the reduction added.
-/
noncomputable section
noncomputable section
open Finset
open scoped Classical
namespace aa
variable {V W : Type} [Fintype V] [Fintype W]
def a4 (G : SimpleGraph V) (v : V) : Finset V := univ.filter (G.Adj v)
def deg (G : SimpleGraph V) (v : V) : ℕ := (a4 G v).card
@[simp] lemma ao {G : SimpleGraph V} {v w : V} : w ∈ a4 G v ↔ G.Adj v w := by
 simp [a4]
structure aj (G : SimpleGraph V) (p : V → Finset V) : Prop where
 cover : ∀ v w, G.Adj v w ↔ w ∈ p v ∨ v ∈ p w
 disjoint : ∀ v w, w ∈ p v → v ∉ p w
def Balanced (G : SimpleGraph V) (p : V → Finset V) : Prop :=
 ∀ v, 2 * (p v).card = deg G v
abbrev EO (G : SimpleGraph V) := {p : V → Finset V // aj G p ∧ Balanced G p}
def epsilon (G : SimpleGraph V) : ℕ := Nat.card (EO G)
lemma aQ (G : SimpleGraph V) [Fintype (EO G)] : epsilon G = Fintype.card (EO G) :=
 Nat.card_eq_fintype_card
def K (n : ℕ) : SimpleGraph (Fin n) := ⊤
def al (n : ℕ) : ℕ := epsilon (K n)
def factor (d : ℕ) : ℝ := (al (d+1) : ℝ) ^ (((d:ℝ) + 1)⁻¹)
def target (G : SimpleGraph V) : ℝ := ∏ v, factor (deg G v)
def ab (G : SimpleGraph V) : Prop := ∀ v, Even (deg G v)
variable {G : SimpleGraph V} {p : V → Finset V} {i j : V}
omit [Fintype V] in
lemma aj.adj (h : aj G p) (hx : j ∈ p i) : G.Adj i j :=
 (h.cover i j).2 (Or.inl hx)
omit [Fintype V] in
lemma aj.reverse (h : aj G p) (e : G.Adj i j) :
  j ∈ p i ↔ i ∉ p j :=
 ⟨h.disjoint i j, fun h0 => ((h.cover i j).1 e).resolve_right h0⟩
lemma aj.sub (h : aj G p) (i : V) : p i ⊆ a4 G i :=
 fun _ hj => ao.mpr (h.adj hj)
lemma bm (v : V) : deg (⊤ : SimpleGraph V) v = Fintype.card V - 1 := by
 have h : a4 (⊤ : SimpleGraph V) v = univ.erase v := by
  ext w
  simp [SimpleGraph.top_adj, ne_comm]
 simp [deg, h]
@[simp] lemma cy {n : ℕ} (v : Fin n) : deg (K n) v = n-1 := by
 simp [K, bm]
end aa
end
namespace aa.av
open Real Finset
open scoped Classical
variable {V : Type} {S T : Finset V} {p : V → V} {i j : V}
structure ag (S : Finset V) (p : V → V) : Prop where
 inv : Function.Involutive p
 move : ∀ x, p x ≠ x ↔ x ∈ S
def aw (p : V → V) (T : Finset V) : Prop := ∀ x, p x ∈ T ↔ x ∈ T
lemma ag.aV (h : ag S p) (hi : i ∉ S) : p i = i := by
 by_contra e
 exact hi ((h.move i).mp e)
lemma ag.bR (h : ag S p) : aw p S := by
 intro i
 rw [← h.move,← h.move,h.inv,ne_comm]
lemma ag.ay (h : ag S p) (hi : i ∈ S) : p i ∈ S := (h.bR _).2 hi
lemma ag.other (h : ag S p) (hi : i ∈ S) : p i ∈ S.erase i :=
 mem_erase.mpr ⟨(h.move _).mpr hi,h.ay hi⟩
lemma aw.diff {A B : Finset V} (ha : aw p A) (hb : aw p B) :
  aw p (A \ B) := by
 intro i
 simp only [mem_sdiff,ha i,hb i]
def bY (A : Finset V) (p : V → V) (i : V) := if i ∈ A then p i else i
def join (A : Finset V) (p q : V → V) (i : V) := if i ∈ A then p i else q i
lemma ag.restrict (h : ag S p) (ht : T ⊆ S) (hs : aw p T) :
  ag T (bY T p) := by
 constructor
 ·intro i
  by_cases hi : i ∈ T
  ·simp only [bY,if_pos hi,if_pos ((hs _).mpr hi),h.inv i]
  ·simp [bY,hi]
 ·intro i
  by_cases hi : i ∈ T
  ·simp [bY,hi,(h.move i).mpr (ht hi)]
  ·simp [bY,hi]
lemma b3 {q : V → V} (ht : T ⊆ S) (hp : ag T p) (hq : ag (S \ T) q) :
  ag S (join T p q) ∧ aw (join T p q) T := by
 have hn {i : V} (hi : i ∉ T) : q i ∉ T := by
  by_cases hs : i ∈ S
  ·exact (mem_sdiff.mp (hq.ay (mem_sdiff.mpr ⟨hs,hi⟩))).2
  ·rwa [hq.aV (fun h => hs (mem_sdiff.mp h).1)]
 refine ⟨⟨?_,?_⟩,?_⟩
 ·intro i
  by_cases hi : i ∈ T
  ·simp only [join,if_pos hi,if_pos (hp.ay hi),hp.inv i]
  ·simp only [join,if_neg hi,if_neg (hn hi),hq.inv i]
 ·intro i
  by_cases hi : i ∈ T
  ·simp [join,hi,ht hi,(hp.move i).mpr hi]
  ·simp [join,hi,hq.move]
 ·intro i
  by_cases hi : i ∈ T
  ·simp [join,hi,hp.ay hi]
  ·simp [join,hi,hn hi]
variable [Fintype V]
def all (S : Finset V) := univ.filter (ag S)
def keep (S A : Finset V) := (all S).filter fun p => aw p A
@[simp] lemma ar : p ∈ all S ↔ ag S p := by simp [all]
@[simp] lemma aN : p ∈ keep S T ↔ ag S p ∧ aw p T := by simp [keep]
lemma cd (ht : T ⊆ S) (f : (V → V) → ℝ) :
  ∑ p ∈ keep S T, f p =
   ∑ x ∈ all T ×ˢ all (S \ T), f (join T x.1 x.2) := by
 symm
 apply sum_bij' (fun x _ => join T x.1 x.2) (fun p _ => (bY T p,bY (S \ T) p))
 ·intro x h
  obtain ⟨hp,hq⟩ := mem_product.mp h
  exact aN.mpr (b3 ht (ar.mp hp) (ar.mp hq))
 ·intro p h
  obtain ⟨hp,hk⟩ := aN.mp h
  exact mem_product.mpr ⟨ar.mpr (hp.restrict ht hk),
   ar.mpr (hp.restrict sdiff_subset (hp.bR.diff hk))⟩
 ·rintro ⟨p,q⟩ h
  obtain ⟨hp,hq⟩ := mem_product.mp h
  have h1 : ag T p := ar.mp hp
  have h2 : ag (S \ T) q := ar.mp hq
  apply Prod.ext
  ·ext i
   by_cases hi : i ∈ T
   ·simp [bY,join,hi]
   ·simp [bY,hi,h1.aV hi]
  ·ext i
   by_cases hi : i ∈ S \ T
   ·simp only [bY,join,if_pos hi,if_neg (mem_sdiff.mp hi).2]
   ·simp [bY,hi,h2.aV hi]
 ·intro p h
  have hp := (aN.mp h).1
  ext i
  by_cases hi : i ∈ S
  ·by_cases hk : i ∈ T <;> simp [bY,join,hi,hk]
  ·simp [bY,join,hi,hp.aV hi]
 ·intro _ _; rfl
lemma bj (ht : T ⊆ S) :
  (keep S T).card = (all T).card * (all (S \ T)).card := by
 have h := cd ht (fun _ => 1)
 simp only [sum_const,nsmul_eq_mul,mul_one,card_product] at h
 exact_mod_cast h
end aa.av
namespace aa.av
open Real Finset
open scoped Classical
variable {V : Type} [Fintype V] {S A : Finset V} {i j : V} {p : V → V}
omit [Fintype V] in
lemma ag.pair (h : ag S p) (hi : i ∈ S) (_hij : i ≠ j) :
  aw p {i,j} ↔ p i = j := by
 constructor
 ·intro hs
  have hh : p i ∈ ({i,j} : Finset V) := (hs i).mpr (by simp)
  exact mem_singleton.mp ((mem_insert.mp hh).resolve_left ((h.move i).mpr hi))
 ·intro he x
  have hj : p j = i := by rw [← he,h.inv]
  have h1 : p x = i ↔ x = j := by rw [← hj,h.inv.injective.eq_iff]
  have h2 : p x = j ↔ x = i := by rw [← he,h.inv.injective.eq_iff]
  simp only [mem_insert,mem_singleton,h1,h2,or_comm]
lemma cm (hi : i ≠ j) : (all ({i,j} : Finset V)).card = 1 := by
 rw [card_eq_one]
 refine ⟨Equiv.swap i j,?_⟩
 ext p
 rw [ar,mem_singleton]
 constructor
 ·intro h
  have he := (h.pair (by simp) hi).mp h.bR
  have he' : p j = i := by rw [← he,h.inv]
  ext x
  by_cases h1 : x = i
  ·subst x; simp [he]
  by_cases h2 : x = j
  ·subst x; simp [he']
  rw [h.aV (by simp [h1,h2]),Equiv.swap_apply_of_ne_of_ne h1 h2]
 ·rintro rfl
  refine ⟨fun x => Equiv.swap_apply_self i j x,fun x => ?_⟩
  by_cases h1 : x = i
  ·subst x; simp [hi.symm]
  by_cases h2 : x = j
  ·subst x; simp [hi]
  simp [Equiv.swap_apply_of_ne_of_ne h1 h2,h1,h2]
lemma bX (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
  ((all S).filter fun p => p i = j).card = (all (S \ {i,j})).card := by
 have he : (all S).filter (fun p => p i = j) = keep S {i,j} := by
  ext p
  rw [mem_filter,ar,aN]
  exact and_congr_right fun h => (h.pair hi hne).symm
 have hs : ({i,j} : Finset V) ⊆ S := by
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl <;> assumption
 rw [he,bj hs,cm hne,one_mul]
end aa.av
namespace aa.av
open Real Finset
open scoped Classical
def count : ℕ → ℕ
 | 0 => 1
 | 1 => 0
 | n+2 => (n+1)*count n
@[simp] lemma count_zero : count 0 = 1 := rfl
@[simp] lemma count_one : count 1 = 0 := rfl
lemma aK (n : ℕ) : count (n+2) = (n+1)*count n := rfl
lemma bH (n : ℕ) : 0 < count (n+n) := by
 induction n with
 | zero => decide
 | succ n ih =>
  rw [show n+1+(n+1)=n+n+2 by omega,aK]
  exact Nat.mul_pos (by omega) ih
lemma bZ (n : ℕ) : count (n+n+1) = 0 := by
 induction n with
 | zero => decide
 | succ n ih =>
  rw [show n+1+(n+1)+1=n+n+1+2 by omega,aK,ih,mul_zero]
lemma count_pos {d : ℕ} : 0 < count d ↔ Even d := by
 constructor
 ·intro h
  by_cases he : d = d/2+d/2
  ·exact ⟨d/2,he⟩
  rw [show d=d/2+d/2+1 by omega,bZ] at h
  omega
 ·rintro ⟨k,rfl⟩
  exact bH k
variable {V : Type} [Fintype V] {S T : Finset V}
lemma card_zero : (all (∅ : Finset V)).card = 1 := by
 rw [card_eq_one]
 refine ⟨id,?_⟩
 ext p
 rw [ar,mem_singleton]
 constructor
 ·intro h
  funext i
  exact h.aV (by simp)
 ·rintro rfl
  exact ⟨fun _ => rfl,fun _ => by simp⟩
lemma aG (S : Finset V) : (all S).card = count S.card := by
 induction S using Finset.strongInductionOn with
 | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  ·rw [card_zero,card_empty,count_zero]
  have hi' : 0 < S.card := card_pos.mpr ⟨i,hi⟩
  have hh := sum_fiberwise_of_maps_to (s:=all S) (t:=S.erase i) (g:=fun p => p i)
   (fun p hp => (ar.mp hp).other hi) (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hh
  rw [← hh]
  calc
   _ = ∑ _j ∈ S.erase i, count (S.card-2) := by
    refine sum_congr rfl (fun j hj => ?_)
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have hs : ({i,j} : Finset V) ⊆ S := by
          intro x hx
          simp only [mem_insert,mem_singleton] at hx
          rcases hx with rfl|rfl <;> assumption
    have hlt : S \ {i,j} ⊂ S :=
          ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hi)).2 (by simp)⟩
    rw [bX hi hj hne.symm,ih _ hlt,card_sdiff_of_subset hs,card_pair hne.symm]
   _ = count S.card := by
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hi]
    generalize S.card = n at hi' ⊢
    rcases n with _|(_|m)
    ·omega
    ·simp
    ·rfl
lemma bK (hs : T ⊆ S) :
  (keep S T).card = count T.card*count (S.card-T.card) := by
 rw [bj hs,aG,aG,card_sdiff_of_subset hs]
end aa.av
namespace aa.Angle
open Real Finset MeasureTheory
def mean (f : ℝ → ℝ) : ℝ := (∫ t in (0:ℝ)..π, f t) / π
def H (d : ℕ) : ℝ := mean fun t => sin t ^ d
lemma bE (a : ℝ) : mean (fun _ => a) = a := by
 simp [mean,intervalIntegral.integral_const,smul_eq_mul,pi_ne_zero]
@[simp] lemma H_zero : H 0 = 1 := by simp [H,bE]
lemma cu (d : ℕ) : 0 < H d :=
 div_pos (integral_sin_pow_pos _) pi_pos
lemma cw (d : ℕ) : H (d+2) = ((d:ℝ)+1)/(d+2:ℝ)*H d := by
 rw [H,mean,H,mean,integral_sin_pow]
 simp only [sin_zero,sin_pi,zero_pow (Nat.succ_ne_zero d),zero_mul,sub_zero,
  zero_div,zero_add,mul_div_assoc]
end aa.Angle
namespace aa.av
open Real Finset
open scoped Classical
def mu (d k : ℕ) : ℝ := count k * (count (d-k):ℝ) / count d
lemma cr {d : ℕ} (he : Even d) : mu d 0 = 1 := by
 have hp : 0 < (count d:ℝ) := by exact_mod_cast count_pos.mpr he
 simp [mu,hp.ne']
variable {V : Type} [Fintype V] {A S : Finset V}
lemma cq (he : Even S.card) (ha : A ⊆ S) :
  ((keep S A).card:ℝ) = (all S).card * mu S.card A.card := by
 have hp : 0 < (count S.card:ℝ) := by exact_mod_cast count_pos.mpr he
 rw [bK ha,aG,mu,mul_div_cancel₀ _ hp.ne',Nat.cast_mul]
end aa.av
namespace aa.aE
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
abbrev bz (V : Type) := V → Finset V
abbrev bU (V : Type) := V → V → V
def bA (G : SimpleGraph V) (S : Finset V) (i : V) :=
 if i ∈ S then a4 G i ∩ S else ∅
def size (G : SimpleGraph V) (S : Finset V) (i : V) := (bA G S i).card
def af (G : SimpleGraph V) := Fintype.piFinset fun i => av.all (a4 G i)
def accepts (X : bz V) (m : bU V) := ∀ i, av.aw (m i) (X i)
structure aP (G : SimpleGraph V) (S : Finset V) (X : bz V) : Prop where
 sub : ∀ i, X i ⊆ bA G S i
 sym : ∀ i j, j ∈ X i ↔ i ∈ X j
def aU (G : SimpleGraph V) (S : Finset V) := univ.filter (aP G S)
def aT (G : SimpleGraph V) (S : Finset V) (m : bU V) :=
 (aU G S).filter fun X => accepts X m
def bt (G : SimpleGraph V) (S : Finset V) (m : bU V) := ((aT G S m).card:ℝ)
def total (G : SimpleGraph V) (S : Finset V) := ∑ m ∈ af G, bt G S m
def F (G : SimpleGraph V) (S : Finset V) := total G S / (af G).card
def used (G : SimpleGraph V) (X : bz V) := Fintype.piFinset fun i => av.keep (a4 G i) (X i)
variable {m : bU V} {X : bz V} {i j : V}
@[simp] lemma aF : j ∈ bA G S i ↔ i ∈ S ∧ j ∈ S ∧ G.Adj i j := by
 by_cases hi : i ∈ S <;> simp [bA,hi,and_comm]
@[simp] lemma bd (G : SimpleGraph V) (i : V) : bA G univ i = a4 G i := by
 ext; simp
lemma b7 (G : SimpleGraph V) (S : Finset V) (i : V) : bA G S i ⊆ a4 G i :=
 fun _ h => ao.mpr (aF.mp h).2.2
@[simp] lemma ax : m ∈ af G ↔ ∀ i, ag (a4 G i) (m i) := by
 simp [af,Fintype.mem_piFinset]
@[simp] lemma bc : X ∈ aU G S ↔ aP G S X := by simp [aU]
@[simp] lemma an : X ∈ aT G S m ↔ aP G S X ∧ accepts X m := by
 simp [aT]
@[simp] lemma cf : m ∈ used G X ↔ m ∈ af G ∧ accepts X m := by
 simp [used,Fintype.mem_piFinset,accepts,forall_and]
lemma aP.bT (h : aP G S X) (i : V) : X i ⊆ a4 G i :=
 (h.sub i).trans (b7 G S i)
lemma cn (G : SimpleGraph V) (S : Finset V) (m : bU V) : 1 ≤ bt G S m := by
 have h : (fun _ : V => (∅ : Finset V)) ∈ aT G S m := by
  rw [an]
  exact ⟨⟨fun _ => empty_subset _,fun _ _ => by simp⟩,fun _ _ => by simp⟩
 unfold bt
 exact_mod_cast (show 1 ≤ (aT G S m).card from card_pos.mpr ⟨_,h⟩)
lemma aH (h : ab G) : 0 < (af G).card := by
 rw [af,Fintype.card_piFinset]
 exact prod_pos (fun i _ => by rw [aG]; exact count_pos.mpr (h i))
lemma b5 (h : ab G) (S : Finset V) : 0 < total G S :=
 sum_pos (fun _ _ => zero_lt_one.trans_le (cn _ _ _)) (card_pos.mp (aH h))
lemma cv (h : ab G) (S : Finset V) : 0 < F G S :=
 div_pos (b5 h _) (by exact_mod_cast aH h)
end aa.aE
namespace aa.av
open Real Finset
open scoped Classical
variable {V : Type} {S A : Finset V} {p : V → V} {x : V}
structure au (S A : Finset V) (p : V → V) : Prop extends ag S p where
 flip : ∀ x ∈ S, (p x ∈ A ↔ x ∉ A)
lemma au.ct (h : au S A p) (ha : A ⊆ S) (hx : x ∈ A) : p x ∈ S \ A :=
 mem_sdiff.mpr ⟨h.ay (ha hx),fun he => (h.flip x (ha hx)).mp he hx⟩
lemma au.cj (h : au S A p) (hx : x ∈ S \ A) : p x ∈ A :=
 (h.flip x (mem_sdiff.mp hx).1).mpr (mem_sdiff.mp hx).2
def au.toEquiv (h : au S A p) (ha : A ⊆ S) : (↥A ≃ ↥(S \ A)) where
 toFun x := ⟨p x,h.ct ha x.property⟩
 invFun y := ⟨p y,h.cj y.property⟩
 left_inv _ := Subtype.ext (h.inv _)
 right_inv _ := Subtype.ext (h.inv _)
lemma au.balance (h : au S A p) (ha : A ⊆ S) : 2*A.card = S.card := by
 have he := Fintype.card_congr (h.toEquiv ha)
 rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset ha] at he
 have := card_le_card ha
 omega
def ah (e : ↥A ≃ ↥(S \ A)) (x : V) : V :=
 if h : x ∈ A then e ⟨x,h⟩ else if h : x ∈ S \ A then e.symm ⟨x,h⟩ else x
lemma aB (e : ↥A ≃ ↥(S \ A)) (hx : x ∈ A) :
  ah (S:=S) (A:=A) e x = (e ⟨x,hx⟩).val := by
 rw [ah,dif_pos hx]
lemma aC (e : ↥A ≃ ↥(S \ A)) (hx : x ∈ S \ A) :
  ah (S:=S) (A:=A) e x = (e.symm ⟨x,hx⟩).val := by
 rw [ah,dif_neg (mem_sdiff.mp hx).2,dif_pos hx]
lemma bx (ha : A ⊆ S) (e : ↥A ≃ ↥(S \ A)) :
  au S A (ah e) := by
 have ho (x : V) (hx : x ∉ S) : ah e x = x := by
  rw [ah,dif_neg (fun h => hx (ha h)),dif_neg (fun h => hx (mem_sdiff.mp h).1)]
 have hf (x : V) (hx : x ∈ S) : ah e x ∈ A ↔ x ∉ A := by
  by_cases h : x ∈ A
  ·rw [aB e h]
   exact iff_of_false (mem_sdiff.mp (e ⟨x,h⟩).property).2 (not_not.mpr h)
  ·have hh := mem_sdiff.mpr ⟨hx,h⟩
   rw [aC e hh]
   exact iff_of_true (e.symm ⟨x,hh⟩).property h
 refine ⟨⟨?_,?_⟩,hf⟩
 ·intro x
  by_cases hx : x ∈ S
  ·by_cases h : x ∈ A
   ·rw [aB e h,aC e (e ⟨x,h⟩).property]
    simp
   ·have hh := mem_sdiff.mpr ⟨hx,h⟩
    rw [aC e hh,aB e (e.symm ⟨x,hh⟩).property]
    simp
  ·rw [ho x hx,ho x hx]
 ·intro x
  constructor
  ·intro hn
   by_contra hx
   exact hn (ho x hx)
  ·intro hx h
   have h1 := hf x hx
   rw [h] at h1
   exact iff_not_self h1
end aa.av
namespace aa.av
open Real Finset
open scoped Classical
variable {V : Type} [Fintype V] {S A : Finset V} {p : V → V}
def cross (S A : Finset V) := univ.filter (au S A)
@[simp] lemma aJ : p ∈ cross S A ↔ au S A p := by simp [cross]
def bL (ha : A ⊆ S) : ↥(cross S A) ≃ (↥A ≃ ↥(S \ A)) where
 toFun p := (aJ.mp p.property).toEquiv ha
 invFun e := ⟨ah e,aJ.mpr (bx ha e)⟩
 left_inv p := by
  have h := aJ.mp p.property
  apply Subtype.ext
  funext i
  change ah (h.toEquiv ha) i = p.val i
  by_cases hi : i ∈ A
  ·rw [aB _ hi]; rfl
  by_cases hs : i ∈ S
  ·rw [aC _ (mem_sdiff.mpr ⟨hs,hi⟩)]; rfl
  rw [ah,dif_neg hi,dif_neg (fun h => hs (mem_sdiff.mp h).1),h.aV hs]
 right_inv e := by
  ext x
  exact aB e x.property
lemma bG (ha : A ⊆ S) (hb : 2*A.card = S.card) :
  (cross S A).card = (S.card/2).factorial := by
 have h : Fintype.card ↥A = Fintype.card ↥(S \ A) := by
  rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset ha]
  omega
 obtain ⟨e⟩ := Fintype.card_eq.mp h
 have hh := Fintype.card_congr (bL ha)
 rw [Fintype.card_equiv e,Fintype.card_coe,Fintype.card_coe,show A.card=S.card/2 by omega] at hh
 exact hh
end aa.av
namespace aa.av
open Real Finset
open scoped Classical
variable {V : Type} {p q : V → V} {S : Finset V}
def orbit (f : V → V) (x : V) : Set V :=
 {y | ∃ i : ℕ, (f^[i]) x = y ∨ (f^[i]) y = x}
lemma bP (f : V → V) (x : V) : x ∈ orbit f x := ⟨0,Or.inl rfl⟩
lemma bO {f : V → V} (hf : Function.Injective f) (x : V) :
  orbit f (f x) = orbit f x := by
 ext y
 constructor
 ·rintro ⟨n,h|h⟩
  ·exact ⟨n+1,Or.inl (by rw [Function.iterate_succ_apply,h])⟩
  ·cases n with
   | zero =>
    have hh : y = f x := h
    exact ⟨1,Or.inl hh.symm⟩
   | succ n =>
    rw [Function.iterate_succ_apply'] at h
    exact ⟨n,Or.inr (hf h)⟩
 ·rintro ⟨n,h|h⟩
  ·cases n with
   | zero =>
    have hh : x = y := h
    exact ⟨1,Or.inr (congrArg f hh.symm)⟩
   | succ n =>
    rw [Function.iterate_succ_apply] at h
    exact ⟨n,Or.inl h⟩
  ·exact ⟨n+1,Or.inr (by rw [Function.iterate_succ_apply',h])⟩
lemma bh (hp : ag S p) (hq : ag S q) (n : ℕ) {x : V} (hx : x ∈ S) :
  ((p ∘ q)^[n]) x ≠ q x := by
 induction n using Nat.strong_induction_on generalizing x with
 | h n ih =>
  rcases n with _|(_|m)
  ·exact ((hq.move x).mpr hx).symm
  ·exact (hp.move _).mpr (hq.ay hx)
  ·intro h
   rw [Function.iterate_succ_apply',Function.comp_apply,
    Function.iterate_succ_apply] at h
   have h1 := congrArg p h
   rw [hp.inv] at h1
   have h2 := congrArg q h1
   rw [hq.inv] at h2
   exact ih m (by omega) (hp.ay (hq.ay hx)) h2
lemma ck (hp : ag S p) (hq : ag S q) {x : V} (hx : x ∈ S) :
  orbit (p ∘ q) x ≠ orbit (p ∘ q) (q x) := by
 intro he
 have hu := bP (p ∘ q) (q x)
 rw [← he] at hu
 obtain ⟨n,h|h⟩ := hu
 ·exact bh hp hq n hx h
 ·exact bh hp hq n (hq.ay hx) (h.trans (hq.inv x).symm)
def select (s : Set (Set V)) : Set V :=
 if h : ∃ c, c ∈ s then Classical.choose h else ∅
def aD (a b : Set V) : Prop := select {a,b} = a
lemma a3 {a b : Set V} (h : a ≠ b) : aD b a ↔ ¬aD a b := by
 unfold aD
 have hm : select {a,b} ∈ ({a,b} : Set (Set V)) := by
  have hh : ∃ c : Set V, c ∈ ({a,b} : Set (Set V)) := ⟨a,by simp⟩
  rw [select,dif_pos hh]
  exact Classical.choose_spec hh
 rw [Set.pair_comm b a]
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
 rcases hm with he|he
 ·simp [he,h]
 ·simp [he,h.symm]
lemma bF (hp : ag S p) (hq : ag S q) :
  ∃ c : V → Prop, ∀ x ∈ S, (c (p x) ↔ ¬c x) ∧ (c (q x) ↔ ¬c x) := by
 let f := p ∘ q
 have hi : Function.Injective f := hp.inv.injective.comp hq.inv.injective
 refine ⟨fun x => aD (orbit f x) (orbit f (q x)),?_⟩
 intro x hx
 have hh := a3 (ck hp hq hx)
 have he (y : V) : orbit f (p y) = orbit f (q y) := by
  have h := bO hi (q y)
  rwa [show f (q y) = p y by simp only [f,Function.comp_apply,hq.inv y]] at h
 dsimp only
 rw [← he (p x),hp.inv,hq.inv,he x]
 exact ⟨hh,hh⟩
end aa.av
namespace aa.aE
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : bU V} {X : bz V}
def flags (G : SimpleGraph V) : Finset (V × V) := univ.filter fun x => G.Adj x.1 x.2
def reverse (G : SimpleGraph V) (x : V × V) := if G.Adj x.1 x.2 then x.swap else x
def bg (m : bU V) (x : V × V) := (x.1, m x.1 x.2)
def bB (G : SimpleGraph V) (X : bz V) (m : bU V) := ∀ i, au (a4 G i) (X i) (m i)
def directed (G : SimpleGraph V) := univ.filter (aj G)
def compatible (G : SimpleGraph V) (m : bU V) := (directed G).filter fun X => bB G X m
@[simp] lemma bn : X ∈ directed G ↔ aj G X := by simp [directed]
@[simp] lemma ak : X ∈ compatible G m ↔ aj G X ∧ bB G X m := by
 simp [compatible]
@[simp] lemma ba {i j : V} : (i,j) ∈ flags G ↔ G.Adj i j := by simp [flags]
lemma bQ (G : SimpleGraph V) : ag (flags G) (reverse G) := by
 constructor
 ·rintro ⟨i,j⟩
  by_cases h : G.Adj i j
  ·simp [reverse,h,h.symm]
  ·simp [reverse,h]
 ·rintro ⟨i,j⟩
  by_cases h : G.Adj i j
  ·simp [reverse,h,h.ne']
  ·simp [reverse,h]
lemma cb (hm : m ∈ af G) : ag (flags G) (bg m) := by
 have h := ax.mp hm
 constructor
 ·rintro ⟨i,j⟩
  exact Prod.ext rfl ((h i).inv j)
 ·rintro ⟨i,j⟩
  simp [bg,(h i).move]
lemma aR (hm : m ∈ af G) : (compatible G m).Nonempty := by
 obtain ⟨c,hc⟩ := bF (cb hm) (bQ G)
 let X := fun i => (a4 G i).filter (fun j => c (i,j))
 have hx (i j : V) : j ∈ X i ↔ G.Adj i j ∧ c (i,j) := by simp [X]
 have hr (i j : V) (e : G.Adj i j) : c (j,i) ↔ ¬c (i,j) := by
  simpa only [reverse,if_pos e,Prod.swap_prod_mk] using (hc _ (ba.mpr e)).2
 refine ⟨X,ak.mpr ⟨⟨?_,?_⟩,?_⟩⟩
 ·intro i j
  rw [hx,hx]
  refine ⟨fun e => ?_,fun h => h.elim And.left (fun he => he.1.symm)⟩
  by_cases h : c (i,j)
  ·exact Or.inl ⟨e,h⟩
  ·exact Or.inr ⟨e.symm,(hr i j e).mpr h⟩
 ·intro i j h1 h2
  rw [hx] at h1 h2
  exact (hr i j h1.1).mp h2.2 h1.2
 ·intro i
  have h := ax.mp hm i
  refine ⟨h,fun j hj => ?_⟩
  have h1 := (hc (i,j) (ba.mpr (ao.mp hj))).1
  rw [hx,hx,and_iff_right (ao.mp (h.ay hj)),and_iff_right (ao.mp hj)]
  exact h1
lemma bB.balanced (h : bB G X m) (hp : aj G X) : Balanced G X :=
 fun i => (h i).balance (hp.sub i)
end aa.aE
namespace aa.aE
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : bU V} {X Y : bz V}
def ai (X Y : bz V) := fun i => symmDiff (Y i) (X i)
omit [Fintype V] in
lemma aL (X Y : bz V) : ai X (ai X Y) = Y := by
 funext i
 exact symmDiff_symmDiff_cancel_right _ _
lemma a1 (hx : ∀ i, X i ⊆ a4 G i) (hy : ∀ i, Y i ⊆ a4 G i) (i : V) :
  ai X Y i ⊆ a4 G i := by
 intro j h
 rw [ai,mem_symmDiff] at h
 exact h.elim (fun h => hy i h.1) (fun h => hx i h.1)
lemma b8 (hx : X ∈ compatible G m) (hy : Y ∈ compatible G m) :
  ai X Y ∈ aT G univ m := by
 obtain ⟨hx,hp⟩ := ak.mp hx
 obtain ⟨hy,hq⟩ := ak.mp hy
 have hs := a1 hx.sub hy.sub
 refine an.mpr ⟨⟨?_,?_⟩,?_⟩
 ·simpa only [bd] using hs
 ·intro i j
  by_cases h : G.Adj i j
  ·rw [ai,ai,mem_symmDiff,mem_symmDiff,hy.reverse h,hx.reverse h]
   tauto
  ·have h1 : j ∉ ai X Y i := fun h' => h (ao.mp (hs i h'))
   have h2 : i ∉ ai X Y j := fun h' => h (ao.mp (hs j h')).symm
   exact iff_of_false h1 h2
 ·intro i j
  by_cases hj : j ∈ a4 G i
  ·rw [ai,mem_symmDiff,mem_symmDiff,(hp i).flip j hj,(hq i).flip j hj]
   tauto
  ·rw [(hp i).aV hj]
lemma a8 (hx : X ∈ compatible G m) (hy : Y ∈ aT G univ m) :
  ai X Y ∈ compatible G m := by
 obtain ⟨hx,hp⟩ := ak.mp hx
 obtain ⟨hy,hq⟩ := an.mp hy
 have hs := a1 hx.sub hy.bT
 have h (i j : V) (he : G.Adj i j) :
   j ∈ ai X Y i ↔ i ∉ ai X Y j := by
  rw [ai,ai,mem_symmDiff,mem_symmDiff,hx.reverse he,hy.sym i j]
  tauto
 refine ak.mpr ⟨⟨?_,?_⟩,?_⟩
 ·intro i j
  refine ⟨fun he => ?_,fun h' => h'.elim (fun a => ao.mp (hs i a))
   (fun a => (ao.mp (hs j a)).symm)⟩
  exact or_iff_not_imp_left.mpr (fun hn => (h j i he.symm).mpr hn)
 ·intro i j hj
  exact (h i j (ao.mp (hs i hj))).mp hj
 ·intro i
  refine ⟨(hp i).toag,fun j hj => ?_⟩
  rw [ai,mem_symmDiff,mem_symmDiff,(hp i).flip j hj,hq i j]
  tauto
lemma a6 (hm : m ∈ af G) :
  (aT G univ m).card = (compatible G m).card := by
 obtain ⟨X,hx⟩ := aR hm
 exact card_bij' (fun Y _ => ai X Y) (fun Y _ => ai X Y)
  (fun _ hy => a8 hx hy) (fun _ hy => b8 hx hy)
  (fun _ _ => aL _ _) (fun _ _ => aL _ _)
end aa.aE
namespace aa.aE
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {X : bz V}
def weight (G : SimpleGraph V) (X : bz V) := ∏ i, mu (deg G i) (X i).card
lemma b2 (he : ab G) (h : ∀ i, X i ⊆ a4 G i) :
  ((used G X).card:ℝ) = (af G).card * weight G X := by
 rw [used,af,Fintype.card_piFinset,Fintype.card_piFinset,Nat.cast_prod,Nat.cast_prod,
  weight,← prod_mul_distrib]
 exact prod_congr rfl fun i _ => cq (he i) (h i)
lemma br (G : SimpleGraph V) (X : bz V) :
  (af G).filter (accepts X) = used G X := by
 ext; simp only [cf,mem_filter]
lemma a7 (G : SimpleGraph V) (S : Finset V) (f : bU V → ℝ) :
  ∑ m ∈ af G, bt G S m*f m =
   ∑ X ∈ aU G S, ∑ m ∈ used G X, f m := by
 have hh (m : bU V) : bt G S m*f m =
   ∑ X ∈ aU G S, if accepts X m then f m else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
 simp_rw [hh]
 rw [sum_comm]
 exact sum_congr rfl fun X _ => by rw [← sum_filter,br]
lemma weights (he : ab G) (S : Finset V) :
  total G S = (af G).card * ∑ X ∈ aU G S, weight G X := by
 have hh := a7 G S (fun _ => 1)
 simp only [mul_one,sum_const,nsmul_eq_mul] at hh
 rw [total,hh,mul_sum]
 exact sum_congr rfl fun X h => b2 he (bc.mp h).bT
lemma expansion (he : ab G) (S : Finset V) :
  F G S = ∑ X ∈ aU G S, weight G X := by
 have hp : 0 < ((af G).card : ℝ) := by exact_mod_cast aH he
 rw [F,weights he S,mul_div_cancel_left₀ _ hp.ne']
lemma cp (he : ab G) : F G ∅ = 1 := by
 let X := fun _ : V => (∅ : Finset V)
 have hx : aU G ∅ = {X} := by
  ext Y
  rw [bc,mem_singleton]
  constructor
  ·intro h
   funext i
   exact subset_empty.mp (by simpa [bA] using h.sub i)
  ·rintro rfl
   exact ⟨fun _ => empty_subset _,fun _ _ => by simp [X]⟩
 rw [expansion he,hx,sum_singleton,weight]
 exact prod_eq_one fun i _ => cr (he i)
end aa.aE
namespace aa.Open
open Real
def G (x : ℝ) : ℝ := - log (1-x) / 2
@[simp] lemma G_zero : G 0 = 0 := by simp [G]
end aa.Open
namespace aa.aZ
open Real
noncomputable section
def aW (d : ℕ) : ℝ :=
 log ((al (d+1) : ℝ)/2^(d/2*(d+1))) / (d+1:ℝ)
end
end aa.aZ
namespace aa.Open
open Finset Real
def Z (D j : ℝ) := (j-1)/(D*(D+2-j))
def arg (D j : ℝ) := j*Z D j/D
def row (D j : ℝ) := G (arg D j)
def tot (D : ℝ) (n : ℕ) := ∑ i ∈ range n, row D (i+1)
def pot (D : ℝ) (n : ℕ) := tot D n / (n+1:ℝ)
@[simp] lemma Z_one (D : ℝ) : Z D 1 = 0 := by simp [Z]
@[simp] lemma arg_one (D : ℝ) : arg D 1 = 0 := by simp [arg]
@[simp] lemma row_one (D : ℝ) : row D 1 = 0 := by simp [row]
@[simp] lemma cx (D : ℝ) : tot D 0 = 0 := by simp [tot]
@[simp] lemma tot_one (D : ℝ) : tot D 1 = 0 := by simp [tot]
end aa.Open
namespace aa.aE
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : bU V} {X : bz V}
lemma ca (G : SimpleGraph V) (X : bz V) :
  (af G).filter (bB G X) = Fintype.piFinset (fun i => cross (a4 G i) (X i)) := by
 ext m
 rw [mem_filter,ax,Fintype.mem_piFinset]
 simp only [aJ]
 exact ⟨And.right,fun h => ⟨fun i => (h i).toag,h⟩⟩
def multiplicity (G : SimpleGraph V) := ∏ i, ((deg G i/2).factorial : ℝ)
lemma multiplicity_pos (G : SimpleGraph V) : 0 < multiplicity G :=
 prod_pos (fun _ _ => by exact_mod_cast Nat.factorial_pos _)
lemma b0 (hx : aj G X) :
  ∑ m ∈ af G, (if bB G X m then (1:ℝ) else 0) =
   if Balanced G X then multiplicity G else 0 := by
 rw [← sum_filter]
 by_cases hb : Balanced G X
 ·rw [if_pos hb,ca,sum_const,nsmul_eq_mul,mul_one,Fintype.card_piFinset,Nat.cast_prod]
  exact prod_congr rfl fun i _ => by rw [bG (hx.sub i) (hb i)]; rfl
 ·have h : (af G).filter (bB G X) = ∅ := by
   apply eq_empty_of_forall_notMem
   exact fun _ hm => hb ((mem_filter.mp hm).2.balanced hx)
  rw [if_neg hb,h,sum_empty]
lemma cs (G : SimpleGraph V) :
  ((directed G).filter (Balanced G)).card = epsilon G := by
 rw [aQ]
 have he : (directed G).filter (Balanced G) =
   univ.filter (fun X : bz V => aj G X ∧ Balanced G X) := by
  ext; simp
 rw [he,Fintype.card_subtype]
lemma bo (G : SimpleGraph V) :
  total G univ = (epsilon G:ℝ)*multiplicity G := by
 have h (m : bU V) (hm : m ∈ af G) :
   bt G univ m = ∑ X ∈ directed G, if bB G X m then (1:ℝ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,bt,a6 hm]; rfl
 rw [total,sum_congr rfl h,sum_comm]
 have h1 (X : bz V) (hx : X ∈ directed G) := b0 (bn.mp hx)
 rw [sum_congr rfl h1,← sum_filter,sum_const,nsmul_eq_mul,cs]
end aa.aE
namespace aa.aE
open Real Finset av
open scoped Classical
lemma bq (a : ℕ) :
  (count (2*a) : ℝ) = a.factorial * (2:ℝ)^a * Angle.H (2*a) := by
 induction a with
 | zero => simp
 | succ a ih =>
  rw [Nat.mul_succ,aK,Angle.cw,Nat.factorial_succ,pow_succ]
  push_cast
  rw [ih]
  field_simp
def scale (d : ℕ) := (2:ℝ)^(d/2)*Angle.H d
lemma aI (d : ℕ) : 0 < scale d := mul_pos (by positivity) (Angle.cu d)
lemma count_eq {d : ℕ} (he : Even d) :
  (count d:ℝ) = (d/2).factorial*scale d := by
 obtain ⟨k,hk⟩ := he
 rw [scale,show d=2*k by omega,bq,Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
  mul_assoc]
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {X : bz V}
lemma bl (he : ab G) :
  ((af G).card:ℝ) = multiplicity G * ∏ i, scale (deg G i) := by
 rw [af,Fintype.card_piFinset,Nat.cast_prod,multiplicity,← prod_mul_distrib]
 refine prod_congr rfl fun i _ => ?_
 rw [aG]
 exact count_eq (he i)
lemma formula (he : ab G) :
  (epsilon G:ℝ) = F G univ * ∏ i, scale (deg G i) := by
 have hp := multiplicity_pos G
 have hq : 0 < ∏ i, scale (deg G i) := prod_pos fun _ _ => aI _
 rw [F,bo,bl he]
 field_simp
lemma bu (he : ab G) :
  log (epsilon G) = log (F G univ) + ∑ i, log (scale (deg G i)) := by
 have hq : 0 < ∏ i, scale (deg G i) := prod_pos fun _ _ => aI _
 rw [formula he,log_mul (cv he _).ne' hq.ne',log_prod (fun _ _ => (aI _).ne')]
end aa.aE
namespace aa.aE
open Real Finset av
open scoped Classical
open aZ
def term (p : ℕ → ℝ) (d n : ℕ) : ℝ :=
 if n = d then p d else Open.pot (↑(d-1:ℕ)) n
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i : V}
def Full (G : SimpleGraph V) (S : Finset V) (i : V) := size G S i = deg G i
def bk (G : SimpleGraph V) (p : ℕ → ℝ) (S : Finset V) :=
 ∑ i ∈ S, term p (deg G i) (size G S i)
def bb (G : SimpleGraph V) (p : ℕ → ℝ) (S : Finset V) :=
 bk G p S - log (F G S)
end aa.aE
noncomputable section
open Finset
open scoped Classical
namespace aa
section
variable (m : ℕ)
abbrev aS (m : ℕ) := Fin (m+m+1)
def a2 : Finset (aS m) := Ioc 0 ⟨m, by omega⟩
@[simp] lemma b4 : (a2 m).card = m := by simp [a2, Fin.card_Ioc]
lemma aO (x : aS m) : x ∈ a2 m ↔ 0 < x.val ∧ x.val ≤ m := by
 rw [a2, mem_Ioc]
 rfl
lemma a9 (x : aS m) (h : x ∈ a2 m) : -x ∉ a2 m := by
 have hx : x ≠ 0 := (mem_Ioc.mp h).1.ne'
 rw [aO] at h
 rw [aO, Fin.val_neg, if_neg hx]
 omega
lemma bI (x : aS m) (hx : x ≠ 0) : x ∈ a2 m ∨ -x ∈ a2 m := by
 have ht : x.val ≠ 0 := fun h => hx (Fin.ext h)
 rw [aO, aO, Fin.val_neg, if_neg hx]
 omega
def aA (i : aS m) : Finset (aS m) := (a2 m).image (fun x => x+i)
@[simp] lemma aq (i j : aS m) : j ∈ aA m i ↔ j-i ∈ a2 m := by
 simp only [aA,mem_image]
 constructor
 ·rintro ⟨x,hx,rfl⟩
  simpa
 ·intro h
  exact ⟨_,h,sub_add_cancel _ _⟩
lemma aY : aj (K (m+m+1)) (aA m) := by
 refine ⟨?_,?_⟩
 ·intro i j
  rw [K, SimpleGraph.top_adj, aq, aq, ← neg_sub j i]
  constructor
  ·exact fun h => bI m _ (sub_ne_zero.mpr h.symm)
  ·rintro h rfl
   simp [a2] at h
 ·intro i j
  rw [aq,aq,← neg_sub j i]
  exact a9 m _
lemma bs (i : aS m) : (aA m i).card = m := by
 exact (card_image_of_injective _ (add_left_injective i)).trans (b4 m)
def b9 : EO (K (m+m+1)) :=
 ⟨aA m, aY m, fun i => by rw [bs, cy]; omega⟩
lemma aM : 1 ≤ al (m+m+1) := by
 rw [al, aQ]
 exact Fintype.card_pos_iff.mpr ⟨b9 m⟩
end
lemma a0 {d : ℕ} (h : Even d) : 0 < factor d := by
 obtain ⟨m,rfl⟩ := h
 apply Real.rpow_pos_of_pos
 exact_mod_cast (show 0 < al (m+m+1) from aM m)
lemma bD {V : Type} [Fintype V] {G : SimpleGraph V} (h : ab G) :
  0 < target G :=
 prod_pos fun i _ => a0 (h i)
end aa
end
namespace aa.aE
open Real Finset av
open scoped Classical
open aZ aa.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
lemma full_univ (G : SimpleGraph V) (v : V) : Full G univ v := by
 rw [Full,size,bd]; rfl
end aa.aE
namespace aa.aE
open Real Finset av
open scoped Classical
open aZ aa.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
def bf (d : ℕ) := aW d - log (H d)
lemma bW (d : ℕ) :
  log (scale d) = (↑(d/2:ℕ):ℝ)*log 2 + log (H d) := by
 rw [scale,log_mul (by positivity) (cu d).ne',Real.log_pow]
lemma bS {d : ℕ} (he : Even d) : log (factor d) = bf d + log (scale d) := by
 have ht : 0 < (al (d+1):ℝ) := by
  obtain ⟨m,rfl⟩ := he
  exact_mod_cast (show 0 < al (m+m+1) from aM m)
 rw [factor,log_rpow ht,bf,aW,bW,log_div ht.ne' (by positivity),log_pow,
  Nat.cast_mul,Nat.cast_succ]
 field_simp
 ring
lemma eps_pos (he : ab G) : 0 < (epsilon G:ℝ) := by
 rw [formula he]
 exact mul_pos (cv he _) (prod_pos fun _ _ => aI _)
lemma bw (G : SimpleGraph V) (p : ℕ → ℝ) :
  bk G p univ = ∑ i, p (deg G i) := by
 apply sum_congr rfl
 intro i _
 rw [term,if_pos (show size G univ i = deg G i from full_univ _ _)]
lemma a5 (he : ab G) :
  bb G bf univ = log (target G) - log (epsilon G) := by
 rw [bb,bw,bu he,target,log_prod (fun i _ => (a0 (he i)).ne')]
 rw [sum_congr rfl (fun i _ => bS (he i)),sum_add_distrib]
 ring
end aa.aE
namespace Br
open aa aa.aE aa.Angle aa.aZ
open OMA.S_arxiv_2611_29726 OMA.R_arxiv_2611_29726_R3
open Real Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}
lemma bJ (G : SimpleGraph V) (v : V) : degree G v = deg G v := by
 rw [degree, deg, a4, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
 rfl
lemma aX (h : ∀ v, Even (degree G v)) : ab G := fun v => bJ G v ▸ h v
lemma bC (G : SimpleGraph V) : orientationCount G = epsilon G := by
 have hc (F : V → Bool) : Nat.card {w // F w = true} = #{w | F w = true} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
 have key (D : V → V → Bool) (h1 : ∀ v w, D v w = true ↔ G.Adj v w ∧ D w v = false) (v : V) :
   deg G v = #{w | D v w = true} + #{w | D w v = true} := by
  rw [deg, a4, ← card_union_of_disjoint]
  ·congr 1
   ext w
   simp only [mem_filter, mem_univ, true_and, mem_union]
   constructor
   ·intro h
    by_cases hw : D w v = true
    ·exact .inr hw
    ·exact .inl ((h1 v w).mpr ⟨h, by simpa using hw⟩)
   ·rintro (h | h)
    ·exact ((h1 v w).mp h).1
    ·exact ((h1 w v).mp h).1.symm
  ·rw [disjoint_left]
   intro w hw hw'
   simp only [mem_filter, mem_univ, true_and] at hw hw'
   simp [((h1 v w).mp hw).2] at hw'
 refine Nat.card_congr ⟨fun D => ⟨fun v => {w | D.1 v w = true}, ⟨?_, ?_⟩, ?_⟩,
  fun p => ⟨fun v w => decide (w ∈ p.1 v), ?_, ?_⟩, ?_, ?_⟩
 ·intro v w
  have h1 := D.2.1 v w
  have h2 := D.2.1 w v
  simp only [mem_filter, mem_univ, true_and]
  constructor
  ·intro h
   by_cases hw : D.1 w v = true
   ·exact .inr hw
   ·exact .inl (h1.mpr ⟨h, by simpa using hw⟩)
  ·rintro (h | h)
   ·exact (h1.mp h).1
   ·exact (h2.mp h).1.symm
 ·intro v w h
  simp only [mem_filter, mem_univ, true_and] at h ⊢
  simp [((D.2.1 v w).mp h).2]
 ·intro v
  have h1 := key D.1 D.2.1 v
  have h2 := D.2.2 v
  rw [hc, hc (fun w => D.1 w v)] at h2
  rw [h1, two_mul]
  exact congrArg _ h2
 ·intro v w
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  exact ⟨fun h => ⟨(p.2.1.cover v w).mpr (.inl h), p.2.1.disjoint v w h⟩,
   fun h => ((p.2.1.cover v w).mp h.1).resolve_right h.2⟩
 ·intro v
  have h1 : ∀ v w, decide (w ∈ p.1 v) = true ↔ G.Adj v w ∧ decide (v ∈ p.1 w) = false := by
   intro v w
   simp only [decide_eq_true_eq, decide_eq_false_iff_not]
   exact ⟨fun h => ⟨(p.2.1.cover v w).mpr (.inl h), p.2.1.disjoint v w h⟩,
    fun h => ((p.2.1.cover v w).mp h.1).resolve_right h.2⟩
  have h2 := key (fun v w => decide (w ∈ p.1 v)) h1 v
  have h3 := p.2.2 v
  have h4 : #{w | decide (w ∈ p.1 v) = true} = #(p.1 v) := by congr 1; ext; simp
  beta_reduce at h2
  rw [h4] at h2
  rw [hc, hc (fun w => decide (v ∈ p.1 w)), h4]
  omega
 ·intro D; ext v w; simp
 ·intro p; ext v w; simp
lemma ch (n : ℕ) : orientationCount (⊤ : SimpleGraph (Fin n)) = al n := bC _
lemma b1 (G : SimpleGraph V) :
  ∏ v, (orientationCount (⊤ : SimpleGraph (Fin (degree G v+1))) : ℝ)^(1/((degree G v:ℝ)+1)) =
   target G := by
 refine prod_congr rfl fun v _ => ?_
 rw [bJ, ch, factor, one_div]
lemma cz (d : ℕ) :
  log (orientationCount (⊤ : SimpleGraph (Fin (d+1)))/2^(d/2*(d+1)))/(d+1) = aW d := by
 rw [ch, aW]
lemma bV {S : Finset V} {i : V} (hi : i ∈ S) : #{j ∈ S | G.Adj i j} = size G S i := by
 rw [size, bA, if_pos hi]
 congr 1
 ext j
 simp [and_comm]
lemma F_br (G : SimpleGraph V) (S : Finset V) :
  F G S = Nat.card {q : {m : V → V → V // ∀ i, (m i).Involutive ∧ ∀ x, m i x ≠ x ↔ G.Adj i x} ×
   SimpleGraph V // q.2 ≤ G ∧ ∀ i x, (q.2.Adj i (q.1.1 i x) ↔ q.2.Adj i x) ∧
   (q.2.Adj i x → i ∈ S)} /
   Nat.card {m : V → V → V // ∀ i, (m i).Involutive ∧ ∀ x, m i x ≠ x ↔ G.Adj i x} := by
 have hm (m : V → V → V) : m ∈ af G ↔ ∀ i, (m i).Involutive ∧ ∀ x, m i x ≠ x ↔ G.Adj i x := by
  rw [ax]
  exact forall_congr' fun i => ⟨fun h => ⟨h.inv, fun x => (h.move x).trans ao⟩,
   fun h => ⟨h.1, fun x => (h.2 x).trans ao.symm⟩⟩
 rw [F]
 congr 1
 ·rw [total]
  simp only [bt]
  rw [← Nat.cast_sum, ← card_sigma]
  norm_cast
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ⟨fun q => ⟨⟨⟨q.1.1, (hm _).mp (mem_sigma.mp q.2).1⟩,
    ⟨fun i j => j ∈ q.1.2 i, ?_, ?_⟩⟩, ?_, ?_⟩,
   fun q => ⟨⟨q.1.1.1, fun i => {j | q.1.2.Adj i j}⟩, ?_⟩, ?_, ?_⟩
  ·constructor
   intro i j h
   exact ((an.mp (mem_sigma.mp q.2).2).1.sym i j).mp h
  ·constructor
   intro i h
   have := aF.mp ((an.mp (mem_sigma.mp q.2).2).1.sub i h)
   exact this.2.2.ne rfl
  ·intro i j h
   exact (aF.mp ((an.mp (mem_sigma.mp q.2).2).1.sub i h)).2.2
  ·intro i x
   exact ⟨(an.mp (mem_sigma.mp q.2).2).2 i x, fun h =>
    (aF.mp ((an.mp (mem_sigma.mp q.2).2).1.sub i h)).1⟩
  ·rw [mem_sigma, an]
   refine ⟨(hm _).mpr q.1.1.2, ⟨fun i j h => ?_, fun i j => ?_⟩, fun i x => ?_⟩
   ·have h : q.1.2.Adj i j := by simpa using h
    exact aF.mpr ⟨(q.2.2 i j).2 h, (q.2.2 j i).2 h.symm, q.2.1 h⟩
   ·simpa using ⟨fun h => h.symm, fun h => h.symm⟩
   ·simpa using (q.2.2 i x).1
  ·intro q; ext <;> simp
  ·intro q; ext <;> simp
 ·norm_cast
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight hm)
lemma b6 (G : SimpleGraph V) (T : Finset V) :
  ∑ i ∈ T, (if #{j ∈ T | G.Adj i j} = degree G i then
   log (orientationCount (⊤ : SimpleGraph (Fin (degree G i+1)))/2^(degree G i/2*(degree G i+1)))/
    (degree G i+1) - log ((∫ t in (0:ℝ)..π, sin t^degree G i)/π) else
   (∑ j ∈ range #{j ∈ T | G.Adj i j}, -log (1-(j+1)*j/((degree G i-1)^2*(degree G i-j))))/
     (2*(#{j ∈ T | G.Adj i j}+1))) -
  log (Nat.card {q : {m : V → V → V // ∀ i, (m i).Involutive ∧ ∀ x, m i x ≠ x ↔ G.Adj i x} ×
   SimpleGraph V // q.2 ≤ G ∧ ∀ i x, (q.2.Adj i (q.1.1 i x) ↔ q.2.Adj i x) ∧
   (q.2.Adj i x → i ∈ T)} /
   Nat.card {m : V → V → V // ∀ i, (m i).Involutive ∧ ∀ x, m i x ≠ x ↔ G.Adj i x}) =
  bb G bf T := by
 rw [bb, bk, F_br]
 congr 1
 refine sum_congr rfl fun i hi => ?_
 rw [bV hi, bJ, term]
 split_ifs with h
 ·rw [bf, cz]; rfl
 ·have h0 : 1 ≤ deg G i := by
   by_contra h0
   have : size G T i ≤ deg G i := by
    rw [← bV hi]; exact card_le_card fun j => by simp
   omega
  rw [Open.pot, Open.tot, mul_comm (2:ℝ), ← div_div, div_right_comm, sum_div]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Open.row, Open.G, Open.arg, Open.Z]
  push_cast [Nat.cast_sub h0]
  congr 3
  rw [mul_div_assoc', div_div]
  congr 1 <;> ring
lemma t4 : H4 := by
 intro V _ G D s L P M l he
 have hl : ∀ T, l T = bb G bf T := b6 G
 rw [hl, hl, bC, b1, a5 (aX he)]
 refine ⟨by rw [bb, bk, sum_empty, cp (aX he), log_one, sub_zero], fun h => ?_⟩
 exact ((Real.log_lt_log_iff (eps_pos (aX he)) (bD (aX he))).mp (sub_pos.mp h)).le
end Br
end
theorem OMA.solution : OMA.R_arxiv_2611_29726_R3.H4 := Br.t4
