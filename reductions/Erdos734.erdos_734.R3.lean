import FormalConjectures.ErdosProblems.«734»
import Mathlib

-- Credit: @Ethant35

/-!
# Binary transversals for Erdős 734

Start with a packing on n pairs of points, each block using at most one
point from each pair. An entire matching of n edges can remain uncovered in
addition to the square-root volume deficit. No symmetry is required.
Choose one point from every pair. Traces of size at least two survive,
and uncovered coordinate pairs become new two-point blocks.

The square-window idea and factorial moments appear in Cinna Davis's
restriction method, also used in the earlier reduction R1.H2.R1.
https://itsdavis.com/solved-conjectures/results/erdos-block-size-multiplicity/windows/
Here the samples are binary transversals. Freezing all columns of previously
tested words leaves independent private bits for the next test. Charge its
point probability to a scalar binomial bound, or charge one for each word
on a previous exception list. An induction on the remaining tests gives a
summable tail, without a joint distribution hypothesis.

For H2 one possible route is to maximize
  (4(m+1) + (m-2u)²) choose(m,u)
at the middle by taking consecutive ratios. At the middle the prefactor is
at most 5(m+1). The usual squared middle coefficient bound is
  (m+1) choose(m,floor(m/2))² ≤ 4^m.
The even case is also recorded in the proof of mo-512617, choose_even_sq_le.
Together with m+1 ≤ h² ≤ 4(m+1), these estimates suggest C = 10.
The packing and the scalar binomial estimate are both hypotheses below.
-/

namespace OMA.R_Erdos734_erdos_734_R3
open Finset
open scoped Classical

/-- A binary packing. Each coordinate has two possible labels. A repeated
labelled pair is forbidden, but the volume may fall short by z, in addition
to the n uncovered pairs within individual coordinates. The support counts
are averaged over whole square windows. Each word j has a list E j of up to b
other words (possibly including j itself) on which no intersection bound is
imposed. -/
def H1 : Prop :=
  ∃ A N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ (m b z : ℕ) (S : Fin m → Finset (Fin n)) (w : Fin m → Fin n → Bool)
      (E : Fin m → Finset (Fin m)),
      (∀ i, 2 ≤ (S i).card ∧ (S i).card < n) ∧
      (∀ i j, i ≠ j → ((S i ∩ S j).filter (fun x => w i x = w j x)).card ≤ 1) ∧
      (∀ j, (E j).card ≤ b) ∧
      (∀ i j, i ∉ E j →
        (2*(Nat.log 2 (S i).card + 1)*(S i ∩ S j).card)^2 ≤ A * (S i).card) ∧
      (4 * n.choose 2 ≤ (∑ i, (S i).card.choose 2) + z) ∧
      (z : ℝ) ≤ A * Real.sqrt n ∧
      ((2*(Nat.log 2 n + 1)*(b+1) : ℕ) : ℝ) ≤ A * Real.sqrt n ∧
      ∀ j : ℕ, ((univ.filter (fun i => j^2 ≤ (S i).card ∧
        (S i).card < (j+1)^2)).card : ℝ) ≤ A * (2*(j:ℝ)+1) * Real.sqrt n

/-- A pointwise quadratic-tail estimate for a single fair binomial mass.
Writing h = floor(sqrt m)+1 and D = |m-2u|, the bound for the probability
is C h / (h² + D²). There are no design parameters in this estimate. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ m u : ℕ,
    let h := Nat.sqrt m + 1
    let D := Nat.dist m (2*u)
    h*(h^2+D^2)*m.choose u ≤ C*h^2*2^m

/-- Comparing square-window indices loses at most one unit to the floors. -/
theorem root_edge (s y j e : ℕ) (ls : j^2 ≤ s) (hs : s < (j+1)^2)
    (ly : e^2 ≤ y) (hy : y < (e+1)^2) :
    Nat.dist j e * (j+1) ≤ Nat.dist s y + (j+1) := by
  rcases lt_trichotomy j e with h|h|h
  · rw [Nat.dist_eq_sub_of_le h.le]
    have aux : y ≤ Nat.dist s y + s := by unfold Nat.dist; omega
    set d := e-j
    have eq : e = j + d := by unfold d; omega
    have pd : 1 ≤ d := by unfold d; omega
    rw [eq] at ly
    nlinarith only [hs,ly,aux,Nat.mul_le_mul_left j pd,Nat.mul_le_mul_left d pd]
  · simp [h]
  · rw [Nat.dist_eq_sub_of_le_right h.le]
    have aux : s ≤ Nat.dist s y + y := by unfold Nat.dist; omega
    set d := j-e
    have eq : j = e + d := by unfold d; omega
    have pd : 1 ≤ d := by unfold d; omega
    rw [eq] at ls ⊢
    nlinarith only [ls,hy,aux,Nat.mul_le_mul_left e pd]

/-- Shifting r binary trials leaves the old and new length scales comparable. -/
private theorem scales {s m j h r A : ℕ} (js : j^2 ≤ s) (sj : s < (j+1)^2)
    (hm : m < h^2) (mh : h ≤ j+1) (hp : 1 ≤ h) (hs : m+r=s) (ra : r^2 ≤ A*s) :
    r ≤ (A+1)*(j+1) ∧ j+1 ≤ (A+4)*h := by
  have rr : r ≤ (A+1)*(j+1) := by
    apply Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0) |>.mp
    rw [mul_pow]
    exact ra.trans (Nat.mul_le_mul (by nlinarith) sj.le)
  refine ⟨rr,?_⟩
  have hi : (j+1)^2 ≤ h^2+(A+3)*(j+1) := by nlinarith only [rr,js,hm,hs]
  have hh := Nat.mul_le_mul_left h mh
  have jl : j+1 ≤ h+(A+3) := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < j+1)
    nlinarith only [hi,hh]
  nlinarith only [jl,Nat.mul_le_mul_left (A+3) hp]

/-- Transfer a quadratic tail in the number of successes to one in the
distance between square windows. -/
private theorem geometry {s m r u t A : ℕ} (hs : m+r=s) (ra : r^2 ≤ A*s)
    (ut : u ≤ t) (tu : t ≤ u+r) :
    let h := Nat.sqrt m + 1
    let j := Nat.sqrt s
    let d := Nat.dist j (Nat.sqrt (2*t))
    let D := Nat.dist m (2*u)
    (2*j+1)*(d+1)*(d+2)*h^2 ≤
      4*(A+4)^5 * (h*(h^2+D^2)) := by
  intro h j d D
  have hp : 1 ≤ h := Nat.succ_pos _
  have mh : h ≤ j+1 := Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega : m ≤ s)) 1
  obtain ⟨rr,jl⟩ := scales (Nat.sqrt_le' s) (Nat.lt_succ_sqrt' s)
    (Nat.lt_succ_sqrt' m) mh hp hs ra
  have ed : d*(j+1) ≤ Nat.dist s (2*t)+(j+1) :=
    root_edge _ _ _ _ (Nat.sqrt_le' _) (Nat.lt_succ_sqrt' _) (Nat.sqrt_le' _) (Nat.lt_succ_sqrt' _)
  have tr : Nat.dist s (2*t) ≤ D+r := by unfold D Nat.dist; omega
  have top : (d+2)*h ≤ D+(A+4)^2*h := by
    calc
      _ ≤ (d+2)*(j+1) := Nat.mul_le_mul_left _ mh
      _ ≤ D+(A+4)*(j+1) := by nlinarith only [ed,tr,rr]
      _ ≤ D+(A+4)*((A+4)*h) := Nat.add_le_add_left (Nat.mul_le_mul_left _ jl) _
      _ = _ := by ring
  have sq : (d+1)*(d+2)*h^2 ≤ 2*(A+4)^4*(h^2+D^2) := by
    calc
      _ ≤ ((d+2)*h)^2 := by nlinarith [Nat.zero_le ((d+2)*h^2)]
      _ ≤ (D+(A+4)^2*h)^2 := Nat.pow_le_pow_left top _
      _ ≤ 2*(D^2+((A+4)^2*h)^2) := by
        have aux := sq_nonneg ((D:ℤ)-((A:ℤ)+4)^2*h)
        zify
        nlinarith only [aux]
      _ ≤ 2*(A+4)^4*(h^2+D^2) := by
        have aux : 1 ≤ (A+4)^4 := Nat.one_le_pow _ _ (by omega)
        nlinarith only [Nat.mul_le_mul_right (D^2) aux]
  calc
    _ = (2*j+1)*((d+1)*(d+2)*h^2) := by ring
    _ ≤ (2*((A+4)*h))*(2*(A+4)^4*(h^2+D^2)) :=
      Nat.mul_le_mul ((show 2*j+1 ≤ 2*(j+1) by omega).trans (Nat.mul_le_mul_left 2 jl)) sq
    _ = _ := by ring

/-- Telescope on any finite set of distances. -/
private theorem telescope (F : Finset ℕ) :
    (∑ x ∈ F, 1 / (((x:ℝ)+1)*(x+2))) ≤ 1 := by
  have aux (k : ℕ) : (∑ x ∈ range k, 1 / (((x:ℝ)+1)*(x+2))) = 1 - 1 / ((k:ℝ)+1) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ,ih,Nat.cast_succ]
      have eq : (k:ℝ)+1+1 = k+2 := by ring
      rw [eq]
      field_simp
      ring
  have sub : F ⊆ range (F.sup id + 1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity))
  rw [aux]
  exact sub_le_self _ (by positivity)

/-- There are at most two windows at each distance from the target. -/
private theorem dist_sum (F : Finset ℕ) (e : ℕ) :
    (∑ j ∈ F, 1 / (((Nat.dist j e:ℝ)+1)*((Nat.dist j e:ℝ)+2))) ≤ 2 := by
  let D := F.image (fun j => Nat.dist j e)
  let f := fun d : ℕ => 1 / (((d:ℝ)+1)*(d+2))
  have fact (d : ℕ) : (F.filter (fun j => Nat.dist j e = d)).card ≤ 2 := by
    have sub : F.filter (fun j => Nat.dist j e = d) ⊆ ({e-d,e+d} : Finset ℕ) := by
      intro j hj
      have h := (mem_filter.mp hj).2
      simp only [mem_insert,mem_singleton]
      unfold Nat.dist at h
      omega
    have c := card_insert_le (e-d) ({e+d} : Finset ℕ)
    rw [card_singleton] at c
    exact (card_le_card sub).trans c
  have hD : ∀ j ∈ F, Nat.dist j e ∈ D := fun j hj => mem_image_of_mem _ hj
  rw [← sum_fiberwise_of_maps_to (g := fun j => Nat.dist j e) hD]
  calc
    _ ≤ ∑ d ∈ D, 2 * f d := by
      apply sum_le_sum
      intro d _
      calc
        _ = ∑ _j ∈ F.filter (fun j => Nat.dist j e = d), f d := by
          apply sum_congr rfl
          intro j hj
          rw [(mem_filter.mp hj).2]
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast fact d) (by unfold f; positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      have h : ∑ d ∈ D, f d ≤ 1 := telescope D
      linarith

private theorem transfer {s m r u t A C : ℕ} (hs : m+r=s) (ra : r^2 ≤ A*s)
    (ut : u ≤ t) (tu : t ≤ u+r)
    (binom : let h := Nat.sqrt m + 1
             let D := Nat.dist m (2*u)
             h*(h^2+D^2)*m.choose u ≤ C*h^2*2^m) :
    let j := Nat.sqrt s
    let d := Nat.dist j (Nat.sqrt (2*t))
    (2*j+1)*(d+1)*(d+2)*m.choose u ≤ (4*(A+4)^5*C)*2^m := by
  intro j d
  let h := Nat.sqrt m + 1
  let D := Nat.dist m (2*u)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < h^2 by unfold h; positivity)
  calc
    _ = ((2*j+1)*(d+1)*(d+2)*h^2)*m.choose u := by ring
    _ ≤ (4*(A+4)^5 * (h*(h^2+D^2)))*m.choose u :=
      Nat.mul_le_mul_right _ (geometry hs ra ut tu)
    _ = 4*(A+4)^5 * (h*(h^2+D^2)*m.choose u) := by rw [mul_assoc]
    _ ≤ 4*(A+4)^5 * (C*h^2*2^m) := Nat.mul_le_mul_left _ binom
    _ = _ := by ring

/-- Sum the transported upper bounds, first within each square window and
then over the distance of that window from the target. -/
private theorem weights_of_binomial (law : H2) (A : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n m t : ℕ) (s : Fin m → ℕ),
    (∀ j : ℕ, ((univ.filter (fun i => j^2 ≤ s i ∧ s i < (j+1)^2)).card : ℝ) ≤
      A * (2*(j:ℝ)+1) * Real.sqrt n) →
    ∃ p : Fin m → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) ≤ K * Real.sqrt n ∧
      ∀ i r u, r ≤ s i → r^2 ≤ A * s i → u ≤ t → t ≤ u + r →
        ((s i - r).choose u : ℝ) ≤ p i * 2^(s i - r) := by
  obtain ⟨C,binom⟩ := law
  let W := 4*(A+4)^5*C
  refine ⟨2*(W:ℝ)*A+1,by positivity,?_⟩
  intro n m t s hist
  let g := fun i => Nat.sqrt (s i)
  let F := univ.image g
  let e := Nat.sqrt (2*t)
  let d := fun j => Nat.dist j e
  let q := fun j : ℕ => (W:ℝ) / ((2*(j:ℝ)+1)*((d j:ℝ)+1)*((d j:ℝ)+2))
  refine ⟨fun i => q (g i),fun _ => by unfold q; positivity,?_,?_⟩
  · have hF : ∀ i ∈ univ, g i ∈ F := fun i hi => mem_image_of_mem g hi
    rw [← sum_fiberwise_of_maps_to hF]
    calc
      _ ≤ ∑ j ∈ F, ((W:ℝ)*A*Real.sqrt n) *
          (1 / (((d j:ℝ)+1)*((d j:ℝ)+2))) := by
        apply sum_le_sum
        intro j _
        let G := univ.filter (fun i => g i = j)
        have sub : G ⊆ univ.filter (fun i => j^2 ≤ s i ∧ s i < (j+1)^2) := by
          intro i hi
          have hh := (mem_filter.mp hi).2
          rw [← hh]
          exact mem_filter.mpr ⟨mem_univ _,Nat.sqrt_le' _,Nat.lt_succ_sqrt' _⟩
        have c : (G.card:ℝ) ≤ A*(2*(j:ℝ)+1)*Real.sqrt n :=
          (Nat.cast_le.mpr (card_le_card sub)).trans (hist j)
        calc
          _ = ∑ _i ∈ G, q j := by
            apply sum_congr rfl
            intro i hi
            rw [(mem_filter.mp hi).2]
          _ ≤ (A*(2*(j:ℝ)+1)*Real.sqrt n)*q j := by
            rw [sum_const,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right c (by unfold q; positivity)
          _ = _ := by unfold q; field_simp
      _ ≤ _ := by
        rw [← mul_sum]
        have bound := mul_le_mul_of_nonneg_left (dist_sum F e)
          (show 0 ≤ (W:ℝ)*A*Real.sqrt n by positivity)
        unfold d
        linarith only [bound,Real.sqrt_nonneg n]
  · intro i r u hr ra ut tu
    have tr : (2*g i+1)*(d (g i)+1)*(d (g i)+2)*(s i-r).choose u ≤ W*2^(s i-r) :=
      transfer (Nat.sub_add_cancel hr) ra ut tu (binom _ _)
    change (((s i-r).choose u : ℝ) ≤ q (g i) * 2^(s i-r))
    unfold q
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact_mod_cast tr

/-- On a family of bit assignments invariant under all changes in U, test a new
word on S. Of its positions only S \ U can have been exposed. Double-count
flips in U. For a fixed assignment at most one flip set produces each pattern. -/
private theorem expose {n : ℕ} (S U : Finset (Fin n)) (w : Fin n → Bool)
    (X : Finset (Fin n → Bool)) (t : ℕ) (p : ℝ) (hp : 0 ≤ p)
    (hu : U ⊆ S)
    (stable : ∀ x ∈ X, ∀ y : Fin n → Bool, (∀ a ∉ U, y a = x a) → y ∈ X)
    (mass : ∀ u : ℕ, u ≤ t → t ≤ u + (S \ U).card →
      (U.card.choose u : ℝ) ≤ p * 2^U.card) :
    ((X.filter (fun x => (S.filter (fun a => x a = w a)).card = t)).card : ℝ) ≤
      p * X.card := by
  let F := fun (Y : Finset (Fin n)) (x : Fin n → Bool) (a : Fin n) =>
    if a ∈ Y then !(x a) else x a
  let hit := fun x : Fin n → Bool => (S.filter (fun a => x a = w a)).card = t
  have inv (Y : Finset (Fin n)) (x : Fin n → Bool) : F Y (F Y x) = x := by
    funext a
    by_cases h : a ∈ Y <;> simp [F,h]
  have perm (Y : Finset (Fin n)) (hY : Y ∈ U.powerset) :
      (∑ x ∈ X, if hit (F Y x) then (1 : ℝ) else 0) = ((X.filter hit).card : ℝ) := by
    have st (x) (hx : x ∈ X) : F Y x ∈ X := by
      apply stable x hx
      intro a ha
      have hn : a ∉ Y := fun h => ha (mem_powerset.mp hY h)
      simp [F,hn]
    rw [← sum_boole]
    exact sum_bij (fun x _ => F Y x) st
      (fun x _ y _ eq => by simpa only [inv] using congrArg (F Y) eq)
      (fun x hx => ⟨F Y x,st x hx,inv Y x⟩) (fun _ _ => rfl)
  have row (x : Fin n → Bool) :
      (∑ Y ∈ U.powerset, if hit (F Y x) then (1 : ℝ) else 0) ≤ p * 2^U.card := by
    rw [sum_boole]
    let c := ((S \ U).filter (fun a => x a = w a)).card
    let P := fun Y => U.filter (fun a => F Y x a = w a)
    have splitY (Y : Finset (Fin n)) (hY : Y ⊆ U) :
        (S.filter (fun a => F Y x a = w a)).card = (P Y).card + c := by
      have union : S.filter (fun a => F Y x a = w a) =
          P Y ∪ (S \ U).filter (fun a => x a = w a) := by
        ext a
        by_cases h : a ∈ U
        · simp [P,h,hu h]
        · have hy : a ∉ Y := fun e => h (hY e)
          simp [P,F,h,hy]
      rw [union, card_union_of_disjoint]
      · rw [disjoint_left]
        intro a ha hb
        exact (mem_sdiff.mp (mem_filter.mp hb).1).2 (mem_filter.mp ha).1
    by_cases hct : c ≤ t
    · have cnt :
          (U.powerset.filter (fun Y => hit (F Y x))).card ≤ (U.powersetCard (t-c)).card := by
        apply card_le_card_of_injOn P
        · intro Y hY
          obtain ⟨hy, e⟩ := mem_filter.mp hY
          change (S.filter (fun a => F Y x a = w a)).card = t at e
          rw [splitY Y (mem_powerset.mp hy)] at e
          exact mem_powersetCard.mpr ⟨filter_subset ..,by omega⟩
        · intro Y hy Z hz eq
          have aY := mem_powerset.mp (mem_filter.mp hy).1
          have aZ := mem_powerset.mp (mem_filter.mp hz).1
          ext a
          have hh : a ∈ P Y ↔ a ∈ P Z := by rw [eq]
          by_cases ha : a ∈ U
          · simp only [P,mem_filter,ha,true_and,F] at hh
            cases hx : x a <;> cases hw : w a <;> simp [hx,hw] at hh <;> tauto
          · exact iff_of_false (fun e => ha (aY e)) (fun e => ha (aZ e))
      rw [card_powersetCard] at cnt
      have cc : c ≤ (S \ U).card := card_le_card (filter_subset ..)
      exact (Nat.cast_le.mpr cnt).trans (mass (t-c) (by omega) (by omega))
    · have emp : U.powerset.filter (fun Y => hit (F Y x)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro Y h
        obtain ⟨hy, e⟩ := mem_filter.mp h
        change (S.filter (fun a => F Y x a = w a)).card = t at e
        rw [splitY Y (mem_powerset.mp hy)] at e
        omega
      rw [emp, card_empty, Nat.cast_zero]
      positivity
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2^U.card)
  change (2:ℝ)^U.card * ((X.filter hit).card : ℝ) ≤ _
  calc
    _ = ∑ _Y ∈ U.powerset, ((X.filter hit).card : ℝ) := by simp [card_powerset]
    _ = ∑ Y ∈ U.powerset, ∑ x ∈ X, if hit (F Y x) then (1:ℝ) else 0 :=
      sum_congr rfl fun Y hY => (perm Y hY).symm
    _ = ∑ x ∈ X, ∑ Y ∈ U.powerset, if hit (F Y x) then (1:ℝ) else 0 := sum_comm
    _ ≤ ∑ _x ∈ X, p * 2^U.card := sum_le_sum fun x _ => row x
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

/-- A factorial moment estimate from an upper bound on the conditional mean
number of further hits. Removing the at most k previously tested events
leaves at least 2L hits in every bad sample. -/
private theorem thin_tail {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (hit : α → β → Prop) [DecidableRel hit] (k : ℕ) (L : ℝ) (hl : 0 < L)
    (cond : ∀ T : Finset β, T.card < k →
      let X := univ.filter (fun x : α => ∀ j ∈ T, hit x j)
      (∑ i ∈ univ \ T, ((X.filter (fun x => hit x i)).card : ℝ)) ≤ L * X.card) :
    (2 : ℝ)^k * ((univ.filter (fun x : α =>
      2*L+k ≤ ((univ.filter (hit x)).card : ℝ))).card : ℝ) ≤
        (Fintype.card α : ℝ) := by
  let B := univ.filter (fun x : α => 2*L+k ≤ ((univ.filter (hit x)).card : ℝ))
  let E := fun T : Finset β => univ.filter (fun x : α => ∀ j ∈ T, hit x j)
  have step (T : Finset β) (i : β) :
      E (insert i T) = (E T).filter (fun x => hit x i) := by
    ext x
    simp [E,and_comm]
  have ind (l : ℕ) (T : Finset β) (ht : T.card + l ≤ k) :
      (2:ℝ)^l * ((E T ∩ B).card : ℝ) ≤ (E T).card := by
    induction l generalizing T with
    | zero =>
      rw [pow_zero,one_mul]
      exact Nat.cast_le.mpr (card_le_card inter_subset_left)
    | succ l ih =>
      let Y := E T ∩ B
      have low (x) (hx : x ∈ Y) :
          2 * L ≤ (((univ \ T).filter (hit x)).card : ℝ) := by
        have hxb := (mem_filter.mp (mem_inter.mp hx).2).2
        have sub : univ.filter (hit x) ⊆ (univ \ T).filter (hit x) ∪ T := by
          intro i hi
          by_cases hj : i ∈ T
          · exact mem_union_right _ hj
          · exact mem_union_left _ (mem_filter.mpr
              ⟨mem_sdiff.mpr ⟨mem_univ _, hj⟩, (mem_filter.mp hi).2⟩)
        have hcnt := (card_le_card sub).trans (card_union_le ..)
        have hlk : T.card ≤ k := by omega
        have bb : ((univ.filter (hit x)).card : ℝ) ≤
            (((univ \ T).filter (hit x)).card : ℝ) + k := by
          exact_mod_cast hcnt.trans (Nat.add_le_add_left hlk _)
        linarith only [hxb,bb]
      have counts : 2 * L * (Y.card : ℝ) ≤
          ∑ i ∈ univ \ T, ((E (insert i T) ∩ B).card : ℝ) := by
        calc
          _ = ∑ _x ∈ Y, 2*L := by rw [sum_const,nsmul_eq_mul,mul_comm]
          _ ≤ ∑ x ∈ Y, (((univ \ T).filter (hit x)).card : ℝ) := sum_le_sum low
          _ = ∑ i ∈ univ \ T, ∑ x ∈ Y, if hit x i then (1:ℝ) else 0 := by
            rw [sum_comm]; simp_rw [sum_boole]
          _ = _ := by
            apply sum_congr rfl
            intro i hi
            have eq : Y.filter (fun x => hit x i) = E (insert i T) ∩ B := by
              ext x
              simp [Y,step,and_right_comm]
            rw [sum_boole,eq]
      apply le_of_mul_le_mul_left _ hl
      calc
        _ = (2:ℝ)^l * (2 * L * (Y.card : ℝ)) := by dsimp [Y]; ring
        _ ≤ (2:ℝ)^l * ∑ i ∈ univ \ T, ((E (insert i T) ∩ B).card : ℝ) := by
          exact mul_le_mul_of_nonneg_left counts (by positivity)
        _ ≤ ∑ i ∈ univ \ T, ((E (insert i T)).card : ℝ) := by
          rw [mul_sum]
          apply sum_le_sum
          intro i hi
          exact ih _ (by have := card_insert_le i T; omega)
        _ ≤ _ := by
          simp_rw [step]
          exact cond T (by omega)
  simpa [E,B] using ind k ∅ (by simp)

/-- The total of the inverse-square bounds is strictly less than one. -/
private theorem select_all {α : Type} [Fintype α] [Nonempty α] (n : ℕ) (hn : 1 ≤ n)
    (bad : ℕ → Finset α)
    (bd : ∀ t ∈ Icc 2 n, (t : ℝ)^2 * (bad t).card ≤ Fintype.card α) :
    ∃ x : α, ∀ t ∈ Icc 2 n, x ∉ bad t := by
  let N : ℝ := Fintype.card α
  have pos : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  have aux (m : ℕ) (hm : 1 ≤ m) (mn : m ≤ n) :
      (∑ t ∈ Icc 2 m, ((bad t).card : ℝ)) ≤ N - N / m := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h : m = 0
      · subst m; norm_num
      have mp : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      have inc : ((bad (m+1)).card : ℝ) ≤ N / m - N / ((m:ℝ)+1) := by
        have hh : ((m:ℝ)+1)^2 * ((bad (m+1)).card : ℝ) ≤ N := by
          simpa only [Nat.cast_add,Nat.cast_one] using bd (m+1) (mem_Icc.mpr ⟨by omega,mn⟩)
        field_simp
        nlinarith only [hh,show 0 ≤ m * ((bad (m+1)).card : ℝ) by positivity,
          show 0 ≤ ((bad (m+1)).card : ℝ) by positivity]
      rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
      linarith only [inc,ih (by omega) (by omega)]
  have strict : (∑ t ∈ Icc 2 n, ((bad t).card : ℝ)) < N :=
    (aux n hn le_rfl).trans_lt (sub_lt_self _ (div_pos pos (by positivity)))
  have sz : ((Icc 2 n).biUnion bad).card < (univ : Finset α).card := by
    apply card_biUnion_le.trans_lt
    rw [card_univ]
    unfold N at strict
    exact_mod_cast strict
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card sz
  exact ⟨x,fun t ht he => hx (mem_biUnion.mpr ⟨t,ht,he⟩)⟩

/-- Columns used by any of the already tested words need to be frozen. -/
private theorem frozen {n m A k : ℕ} (S : Fin m → Finset (Fin n))
    (T : Finset (Fin m)) (ht : T.card ≤ k) (i : Fin m)
    (overlap : ∀ j ∈ T, (k * (S i ∩ S j).card)^2 ≤ A * (S i).card) :
    ((S i) \ ((S i) \ T.biUnion S)).card^2 ≤ A * (S i).card := by
  rcases T.eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨j,hj,largest⟩ := exists_max_image T (fun j => (S i ∩ S j).card) ne
  have cnt : ((S i) \ ((S i) \ T.biUnion S)).card ≤ k * (S i ∩ S j).card := by
    calc
      _ ≤ (T.biUnion (fun x => S i ∩ S x)).card := by
        apply card_le_card
        intro a ha
        obtain ⟨hai,han⟩ := mem_sdiff.mp ha
        have mem : a ∈ T.biUnion S := by
          by_contra h
          exact han (mem_sdiff.mpr ⟨hai,h⟩)
        obtain ⟨x,hx,hax⟩ := mem_biUnion.mp mem
        exact mem_biUnion.mpr ⟨x,hx,mem_inter.mpr ⟨hai,hax⟩⟩
      _ ≤ ∑ x ∈ T, (S i ∩ S x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ T, (S i ∩ S j).card := sum_le_sum largest
      _ ≤ _ := by simp only [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ ht
  exact (Nat.pow_le_pow_left cnt 2).trans (overlap j hj)

private theorem test_word {n m A t : ℕ} (S : Fin m → Finset (Fin n))
    (w : Fin m → Fin n → Bool) (E : Fin m → Finset (Fin m))
    (overlap : ∀ i j, i ∉ E j →
      (2*(Nat.log 2 (S i).card + 1)*(S i ∩ S j).card)^2 ≤ A * (S i).card)
    (T : Finset (Fin m)) (ht : T.card ≤ 2 * (Nat.log 2 t + 1))
    (i : Fin m) (hi : i ∉ T.biUnion E)
    (p : ℝ) (hp : 0 ≤ p)
    (upper : ∀ r u, r ≤ (S i).card → r^2 ≤ A * (S i).card → u ≤ t → t ≤ u + r →
      (((S i).card - r).choose u : ℝ) ≤ p * 2^((S i).card - r))
    (X : Finset (Fin n → Bool))
    (stable : ∀ x ∈ X, ∀ y : Fin n → Bool, (∀ a ∈ T.biUnion S, y a = x a) → y ∈ X) :
    ((X.filter (fun x => ((S i).filter (fun a => x a = w i a)).card = t)).card : ℝ) ≤
      p * X.card := by
  by_cases ti : t ≤ (S i).card
  · let U := (S i) \ T.biUnion S
    have sub : U ⊆ S i := sdiff_subset
    apply expose (S i) U (w i) X t p hp sub
    · intro x hx y he
      exact stable x hx y (fun a ha => he a (fun h => (mem_sdiff.mp h).2 ha))
    · intro u hu htu
      have eq : (S i).card - (S i \ U).card = U.card := by
        have := card_sdiff_add_card_eq_card sub
        omega
      have sz : T.card ≤ 2 * (Nat.log 2 (S i).card + 1) :=
        ht.trans (by have := Nat.log_mono_right (b := 2) ti; omega)
      have bound : (S i \ U).card^2 ≤ A * (S i).card :=
        frozen S T sz i (fun j hj => overlap i j (fun h => hi (mem_biUnion.mpr ⟨j,hj,h⟩)))
      have bd := upper (S i \ U).card u (card_le_card sdiff_subset) bound hu htu
      rw [eq] at bd
      exact bd
  · have emp : X.filter (fun x => ((S i).filter (fun a => x a = w i a)).card = t) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply ti
      rw [← (mem_filter.mp hx).2]
      exact card_le_card (filter_subset ..)
    rw [emp,card_empty,Nat.cast_zero]
    positivity

/-- Reserve the exceptional words of each previous test at unit cost.
All the other words are paid for at their scalar binomial weights. -/
private theorem transversal {n m A b : ℕ} (hn : 3 ≤ n)
    (S : Fin m → Finset (Fin n)) (w : Fin m → Fin n → Bool)
    (E : Fin m → Finset (Fin m)) (he : ∀ j, (E j).card ≤ b)
    (overlap : ∀ i j, i ∉ E j →
      (2*(Nat.log 2 (S i).card + 1)*(S i ∩ S j).card)^2 ≤ A * (S i).card)
    (L : ℝ) (hl : 0 < L)
    (weights : ∀ t ∈ Icc 2 n, ∃ p : Fin m → ℝ, (∀ i, 0 ≤ p i) ∧
      (∑ i, p i) + ((2*(Nat.log 2 n+1)*(b+1) : ℕ) : ℝ) ≤ L ∧
      ∀ i r u, r ≤ (S i).card → r^2 ≤ A * (S i).card → u ≤ t → t ≤ u + r →
        (((S i).card - r).choose u : ℝ) ≤ p i * 2^((S i).card - r)) :
    ∃ x : Fin n → Bool, ∀ t ∈ Icc 2 n,
      ((univ.filter (fun i => ((S i).filter (fun a => x a = w i a)).card = t)).card : ℝ)
        < 3*L := by
  let hit := fun (t : ℕ) (x : Fin n → Bool) (i : Fin m) =>
    ((S i).filter (fun a => x a = w i a)).card = t
  let bad := fun t => univ.filter (fun x => 3*L ≤ ((univ.filter (hit t x)).card : ℝ))
  suffices h : ∀ t ∈ Icc 2 n, (t:ℝ)^2 * (bad t).card ≤ Fintype.card (Fin n → Bool) by
    obtain ⟨x,hx⟩ := select_all n (by omega) bad h
    refine ⟨x, fun t ht => lt_of_not_ge (fun hh => hx t ht ?_)⟩
    exact mem_filter.mpr ⟨mem_univ _,hh⟩
  intro t ht
  obtain ⟨p,hp,sp,upper⟩ := weights t ht
  let k := 2 * (Nat.log 2 t + 1)
  have low : t^2 ≤ 2^k := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) t
    rw [show k = (Nat.log 2 t).succ * 2 by unfold k; omega,pow_mul]
    exact Nat.pow_le_pow_left hh.le 2
  have kn : k ≤ 2 * (Nat.log 2 n + 1) := by
    have := Nat.log_mono_right (b := 2) (mem_Icc.mp ht).2
    unfold k; omega
  have hk : (k : ℝ) ≤ L := by
    have aux : k ≤ 2*(Nat.log 2 n + 1)*(b+1) :=
      kn.trans (Nat.le_mul_of_pos_right _ (by omega))
    exact (Nat.cast_le.mpr aux).trans ((le_add_of_nonneg_left (sum_nonneg fun i _ => hp i)).trans sp)
  let big := univ.filter (fun x => 2*L+k ≤ ((univ.filter (hit t x)).card : ℝ))
  have incl : bad t ⊆ big := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, by linarith only [hk,(mem_filter.mp hx).2]⟩
  calc
    _ ≤ (2:ℝ)^k * big.card := by
      exact mul_le_mul (by exact_mod_cast low)
        (Nat.cast_le.mpr (card_le_card incl)) (by positivity) (by positivity)
    _ ≤ _ := by
      apply thin_tail (hit t) k L hl
      intro T ht X
      let R := T.biUnion E
      have rc : R.card ≤ 2 * (Nat.log 2 n + 1) * (b+1) := by
        calc
          _ ≤ ∑ j ∈ T, (E j).card := card_biUnion_le
          _ ≤ ∑ _j ∈ T, b := sum_le_sum (fun j _ => he j)
          _ ≤ _ := by
            simp only [sum_const,smul_eq_mul]
            exact Nat.mul_le_mul (ht.le.trans kn) (by omega)
      let q := fun i => p i + if i ∈ R then (1:ℝ) else 0
      have qpos (i) : 0 ≤ q i := by unfold q; split <;> linarith [hp i]
      have total : ∑ i, q i ≤ L := by
        unfold q
        rw [sum_add_distrib,sum_boole]
        have eq : univ.filter (fun i => i ∈ R) = R := by ext; simp
        rw [eq]
        exact (add_le_add_right (Nat.cast_le.mpr rc) _).trans sp
      calc
        _ ≤ ∑ i ∈ univ \ T, q i * X.card := by
          apply sum_le_sum
          intro i hi
          by_cases h : i ∈ R
          · have ge : 1 ≤ q i := by simp [q,h,hp i]
            refine le_trans ?_ (mul_le_mul_of_nonneg_right ge (by positivity))
            rw [one_mul]
            exact Nat.cast_le.mpr (card_le_card (filter_subset ..))
          · rw [show q i = p i by simp [q,h]]
            apply test_word S w E overlap T ht.le i h (p i) (hp i) (upper i) X
            intro x hx y heq
            simp only [X,mem_filter,mem_univ,true_and] at hx ⊢
            intro j hj
            have eq : (S j).filter (fun a => y a = w j a) =
                (S j).filter (fun a => x a = w j a) := by
              apply filter_congr
              intro a ha
              rw [heq a (mem_biUnion.mpr ⟨j,hj,ha⟩)]
            unfold hit
            rw [eq]
            exact hx j hj
        _ ≤ _ := by
          rw [← sum_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (sum_le_sum_of_subset_of_nonneg (sdiff_subset : univ \ T ⊆ univ)
            (fun i _ _ => qpos i)).trans total

/-- A missing pair after choosing the transversal consumes at least one of
the four unused binary patterns on that pair. -/
private theorem capacity {n m : ℕ} (S : Fin m → Finset (Fin n))
    (w : Fin m → Fin n → Bool)
    (pack : ∀ i j, i ≠ j → ((S i ∩ S j).filter (fun x => w i x = w j x)).card ≤ 1)
    (x : Fin n → Bool) (Q : Finset (Fin n)) (hq : Q.card = 2) :
    (univ.filter (fun i => Q ⊆ S i)).card +
      (if ¬∃ i, Q ⊆ (S i).filter (fun a => x a = w i a) then 1 else 0) ≤ 4 := by
  let I := univ.filter (fun i => Q ⊆ S i)
  let r := fun (i : Fin m) (a : Q) => w i a
  have inj : Set.InjOn r I := by
    intro i hi j hj eq
    by_contra ne
    have sub : Q ⊆ (S i ∩ S j).filter (fun a => w i a = w j a) := by
      intro a ha
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hi).2 ha,(mem_filter.mp hj).2 ha⟩,
        congrFun eq ⟨a,ha⟩⟩
    have := (card_le_card sub).trans (pack i j ne)
    omega
  have cnt : (I.image r).card = I.card := card_image_of_injOn inj
  have four : Fintype.card (Q → Bool) = 4 := by
    simp [hq]
  split
  next h =>
    let b := fun a : Q => x a
    have miss : b ∉ I.image r := by
      intro he
      obtain ⟨i,hi,eq⟩ := mem_image.mp he
      apply h
      refine ⟨i,fun a ha => mem_filter.mpr ⟨(mem_filter.mp hi).2 ha,?_⟩⟩
      exact congrFun eq.symm ⟨a,ha⟩
    have sz := card_le_univ (insert b (I.image r))
    rw [four,card_insert_of_notMem miss,cnt] at sz
    exact sz
  next =>
    have sz := card_le_univ (I.image r)
    rw [four,cnt] at sz
    exact sz

/-- A single scalar lower bound for the packing volume controls every
transversal's deficit, without a list of admissible leave graphs. -/
private theorem leave {n m z : ℕ} (S : Fin m → Finset (Fin n))
    (w : Fin m → Fin n → Bool)
    (pack : ∀ i j, i ≠ j → ((S i ∩ S j).filter (fun a => w i a = w j a)).card ≤ 1)
    (budget : 4 * n.choose 2 ≤ (∑ i, (S i).card.choose 2) + z)
    (x : Fin n → Bool) :
    (((univ : Finset (Fin n)).powersetCard 2).filter (fun Q =>
      ¬∃ i, Q ⊆ (S i).filter (fun a => x a = w i a))).card ≤ z := by
  let P := (univ : Finset (Fin n)).powersetCard 2
  let hole := fun Q : Finset (Fin n) => ¬∃ i, Q ⊆ (S i).filter (fun a => x a = w i a)
  have cnt : (∑ Q ∈ P, (univ.filter (fun i => Q ⊆ S i)).card) =
      ∑ i, (S i).card.choose 2 := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have eq : P.filter (fun Q => Q ⊆ S i) = (S i).powersetCard 2 := by
      ext Q
      simp [P,mem_powersetCard,and_comm]
    rw [← card_filter,eq,card_powersetCard]
  have bd : (∑ i, (S i).card.choose 2) + (P.filter hole).card ≤ 4 * n.choose 2 := by
    rw [← cnt,card_filter,← sum_add_distrib]
    calc
      _ ≤ ∑ _Q ∈ P, 4 := sum_le_sum fun Q hQ => capacity S w pack x Q (mem_powersetCard.mp hQ).2
      _ = _ := by simp [P,card_powersetCard,mul_comm]
  exact Nat.le_of_add_le_add_left (bd.trans budget)

/-- Discard sub-pairs, complete by uncovered pairs, and bound the histogram.
The argument uses only linearity of the surviving traces. -/
private theorem complete {n m z : ℕ} (hn : 3 ≤ n) (B : Fin m → Finset (Fin n))
    (proper : ∀ i, (B i).card < n)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (holes : (((univ : Finset (Fin n)).powersetCard 2).filter
      (fun Q => ¬∃ i, Q ⊆ B i)).card ≤ z)
    (L : ℝ) (hl : 0 ≤ L)
    (hist : ∀ t ∈ Icc 2 n, ((univ.filter (fun i => (B i).card = t)).card : ℝ) ≤ L) :
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      (∀ e ∈ H, e.card < n) ∧
      ∀ t : ℕ, ((H.filter (fun e => e.card = t)).card : ℝ) ≤ L + z := by
  let I := univ.filter (fun i => 2 ≤ (B i).card)
  let P := ((univ : Finset (Fin n)).powersetCard 2).filter (fun Q => ¬∃ i, Q ⊆ B i)
  let H := I.image B ∪ P
  have psz (Q) (hq : Q ∈ P) : Q.card = 2 := (mem_powersetCard.mp (mem_filter.mp hq).1).2
  have bounds (e) (he : e ∈ H) : 2 ≤ e.card ∧ e.card < n := by
    rcases mem_union.mp he with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact ⟨(mem_filter.mp hi).2, proper i⟩
    · have := psz e h; omega
  refine ⟨H,⟨fun e he => (bounds e he).1,?_⟩,fun e he => (bounds e he).2,?_⟩
  · intro Q hq
    have pair_eq (e) (he : e ∈ P) (sub : Q ⊆ e) : e = Q :=
      (eq_of_subset_of_card_le sub (by rw [hq,psz e he])).symm
    by_cases h : ∃ i, Q ⊆ B i
    · obtain ⟨i,hi⟩ := h
      have hI : i ∈ I := mem_filter.mpr ⟨mem_univ _,hq ▸ card_le_card hi⟩
      refine ⟨B i, ⟨mem_union_left _ (mem_image_of_mem _ hI),hi⟩, ?_⟩
      rintro e ⟨he,sub⟩
      rcases mem_union.mp he with h|h
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        by_cases ji : j = i
        · rw [ji]
        · have bd := (card_le_card (subset_inter sub hi)).trans (linear j i ji)
          omega
      · rw [pair_eq e h sub] at h
        exact False.elim ((mem_filter.mp h).2 ⟨i,hi⟩)
    · have hP : Q ∈ P := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hq⟩,h⟩
      refine ⟨Q,⟨mem_union_right _ hP,Subset.rfl⟩,?_⟩
      rintro e ⟨he,sub⟩
      rcases mem_union.mp he with hh|hh
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hh
        exact False.elim (h ⟨i,sub⟩)
      · exact pair_eq e hh sub
  · intro t
    by_cases ht : t ∈ Icc 2 n
    · let J := univ.filter (fun i => (B i).card = t)
      have sub : H.filter (fun e => e.card = t) ⊆ J.image B ∪ P := by
        intro e he
        obtain ⟨h,eq⟩ := mem_filter.mp he
        rcases mem_union.mp h with h|h
        · obtain ⟨i,_,rfl⟩ := mem_image.mp h
          exact mem_union_left _ (mem_image_of_mem B (mem_filter.mpr ⟨mem_univ _,eq⟩))
        · exact mem_union_right _ h
      have cnt := ((card_le_card sub).trans (card_union_le ..)).trans
        (Nat.add_le_add card_image_le holes)
      calc
        _ ≤ (J.card : ℝ) + z := by exact_mod_cast cnt
        _ ≤ _ := add_le_add_left (hist t ht) _
    · have emp : H.filter (fun e => e.card = t) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨h,rfl⟩ := mem_filter.mp he
        exact ht (mem_Icc.mpr ⟨(bounds e h).1,(bounds e h).2.le⟩)
      rw [emp,card_empty,Nat.cast_zero]
      positivity

theorem main : H1 → H2 → type_of% @Erdos734.erdos_734 := by
  rintro ⟨A,N,make⟩ law
  obtain ⟨K,hK,weights⟩ := weights_of_binomial law A
  refine ⟨3*(K+A)+A,by positivity,Filter.eventually_atTop.2 ⟨max N 3,?_⟩⟩
  intro n hn
  obtain ⟨m,b,z,S,w,E,sz,pack,he,overlap,budget,hz,hb,windows⟩ := make n (by omega)
  have hn3 : 3 ≤ n := by omega
  let L := K * Real.sqrt n + A * Real.sqrt n
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨x,hx⟩ := transversal hn3 S w E he overlap L hl (by
    intro t _ht
    obtain ⟨p,hp,sp,bd⟩ := weights n m t (fun i => (S i).card) windows
    exact ⟨p,hp,add_le_add sp hb,bd⟩)
  let B := fun i => (S i).filter (fun a => x a = w i a)
  have proper (i) : (B i).card < n :=
    (card_le_card (filter_subset ..)).trans_lt (sz i).2
  have linear (i j) (ne : i ≠ j) : (B i ∩ B j).card ≤ 1 := by
    apply le_trans _ (pack i j ne)
    apply card_le_card
    intro a ha
    obtain ⟨hi,hj⟩ := mem_inter.mp ha
    obtain ⟨hai,ei⟩ := mem_filter.mp hi
    obtain ⟨haj,ej⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hai,haj⟩,ei.symm.trans ej⟩
  obtain ⟨H,d,pr,c⟩ := complete hn3 B proper linear (leave S w pack budget x)
    (3*L) (by positivity) (fun t ht => (hx t ht).le)
  refine ⟨H,d,pr,fun t => (c t).trans ?_⟩
  unfold L
  linarith only [hz]

end OMA.R_Erdos734_erdos_734_R3
