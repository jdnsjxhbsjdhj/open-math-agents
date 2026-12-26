import OMAStatements.S_oeis_a271620
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.ByContra

-- Credit: @PeteZahut068

/-!
# A271620 by counting sums of small colors

This argument splits the two components of the label graph. It suffices
to find one bound K and one finite width D in each component for which
the number S(t) of selected triples with sum below 3t reaches its linear
upper envelope to within a constant infinitely often. No fixed choice of
K is imposed, and the two components need not synchronize.

With q=1 or 2 residue classes, write A=(K+1)q. Weight the labels below
3t once and those from 3t through 6t+3D-1 twice. A selected triple of
sum below 12t receives weight at least four except below 3t, where it
receives three. Each label can contribute at most K+1 times. To attain
the extra one it must itself be the repeated endpoint of a selected
diagonal. Thus, with B(t) counting high diagonals below 3t,

    4 S(4t) + B(t) ≤ S(t) + 3 A t + 2 A D.

It follows that 5 S(t) - A t is bounded above, and tends to minus
infinity if B is unbounded. Infinitely many near-maximal counts therefore
leave only finitely many high diagonals.

The existence argument is from @MMexicann. The triple model follows
@TheBeems and @seionwon. The geometry and graph proofs are adapted from
@dzako's six-row reduction, PR #293006, with the representative of
each triple made explicit. The counting argument extends the signed
cut observation of @Ho2ru to the whole palette.
-/
open OMA.S_oeis_a271620
open scoped BigOperators

namespace OMA.R_oeis_a271620_R2
private theorem energy_decreases {p q : Position} (h : IsMove p q) :
    (∑ i, q i ^ 2) < ∑ i, p i ^ 2 := by
  obtain ⟨i, j, hij, k, hk, hbound, hqi, hqj, hrest⟩ := h
  let s := ((Finset.univ : Finset (Fin 3)).erase i).erase j
  have hsum (x : Position) :
      (∑ l, x l ^ 2) = (∑ l ∈ s, x l ^ 2) + x j ^ 2 + x i ^ 2 := by
    have hj : j ∈ (Finset.univ : Finset (Fin 3)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ hj]
  have hsame : (∑ l ∈ s, q l ^ 2) = ∑ l ∈ s, p l ^ 2 := by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hrest l (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl))
      (Finset.ne_of_mem_erase hl)]
  have hpi : p i = q i + k := by omega
  have hkj : p j + k ≤ q i := by omega
  rw [hsum q, hsum p, hsame, hpi, hqj]
  nlinarith [Nat.mul_le_mul_left k hkj, Nat.mul_pos hk hk]

private theorem moveWellFounded : WellFounded (fun q p : Position => IsMove p q) :=
  Subrelation.wf (fun h => energy_decreases h) (measure fun p : Position => ∑ i, p i ^ 2).wf

private theorem missing (p : Position) (g : ∀ q, IsMove p q → ℕ) :
    ∃ m : ℕ, ∀ q (h : IsMove p q), g q h ≠ m := by
  classical
  let energy (x : Position) : ℕ := ∑ i, x i ^ 2
  let value (q : Position) : ℕ := if h : IsMove p q then g q h else 0
  let values : Finset ℕ := Finset.univ.image (fun q : Fin 3 → Fin (energy p) =>
    value fun i => (q i).val)
  refine ⟨values.sup id + 1, ?_⟩
  intro q h
  have hq (i : Fin 3) : q i < energy p := by
    apply lt_of_le_of_lt _ (energy_decreases h)
    exact (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) (q i)).trans
      (Finset.single_le_sum (fun j _ => Nat.zero_le (q j ^ 2)) (Finset.mem_univ i))
  have hmem : g q h ∈ values := by
    apply Finset.mem_image.mpr
    refine ⟨fun i => ⟨q i, hq i⟩, Finset.mem_univ _, ?_⟩
    simp [value, h]
  exact ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hmem))

/-- Every position has a Grundy value because legal moves decrease the sum of squared piles. -/
private theorem exists_grundy : ∃ g : Position → ℕ, IsGrundy g := by
  classical
  let g : Position → ℕ := moveWellFounded.fix fun p rec => Nat.find (missing p rec)
  refine ⟨g, fun p => ?_⟩
  have he : g p = Nat.find (missing p (fun q _ => g q)) := by
    dsimp only [g]
    rw [WellFounded.fix_eq]
  rw [he]
  exact ⟨Nat.find_spec _, fun _ hm => Nat.find_min' _ hm⟩

private theorem sortedPiles (p : Position) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ p i ≤ p j ∧ p j ≤ p k := by
  by_cases h : p 0 ≤ p 1
  · by_cases g : p 1 ≤ p 2
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h, g⟩
    by_cases f : p 0 ≤ p 2
    · exact ⟨0, 2, 1, by decide, by decide, by decide, f, by omega⟩
    exact ⟨2, 0, 1, by decide, by decide, by decide, by omega, h⟩
  by_cases g : p 0 ≤ p 2
  · exact ⟨1, 0, 2, by decide, by decide, by decide, by omega, g⟩
  by_cases f : p 1 ≤ p 2
  · exact ⟨1, 2, 0, by decide, by decide, by decide, f, by omega⟩
  exact ⟨2, 1, 0, by decide, by decide, by decide, by omega, by omega⟩

private theorem third : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  decide

private theorem orders : ∀ i j k u v w : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    u ≠ v → u ≠ w → v ≠ w →
    (u = i ∧ v = j ∧ w = k) ∨ (u = i ∧ v = k ∧ w = j) ∨
    (u = j ∧ v = i ∧ w = k) ∨ (u = j ∧ v = k ∧ w = i) ∨
    (u = k ∧ v = i ∧ w = j) ∨ (u = k ∧ v = j ∧ w = i) := by
  decide

/-- t is the absolute deviation of the stationary pile scaled by three,
and d is the difference of the other two piles. -/
private theorem geometry :
    ∃ T : Position → ℕ → ℕ → Prop,
      (∀ p, ∃ a r : ℕ, ∀ t d, T p t d ↔
        (t = a ∧ d = a+2*r) ∨ (t = a+3*r ∧ d = a+r) ∨ (t = 2*a+3*r ∧ d = r)) ∧
      (∀ n r t d : ℕ, T ![0,r,n+2*r] t d ↔
        (t = n ∧ d = n+2*r) ∨ (t = n+3*r ∧ d = n+r) ∨ (t = 2*n+3*r ∧ d = r)) ∧
      (∀ p q, IsMove p q → ∃ t d e, T p t d ∧ T q t e ∧ e < d) ∧
      (∀ p t d e, T p t d → e < d → d % 2 = e % 2 → ∃ q, IsMove p q ∧ T q t e) := by
  let F := fun (x y z t d : ℕ) =>
    (2*x + t = y+z ∨ 2*x = y+z+t) ∧ (y+d=z ∨ y=z+d)
  let T := fun (p : Position) (t d : ℕ) =>
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ F (p i) (p j) (p k) t d
  have rot (p : Position) (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (t d : ℕ) : T p t d ↔ F (p i) (p j) (p k) t d ∨
        F (p j) (p i) (p k) t d ∨ F (p k) (p i) (p j) t d := by
    constructor
    · rintro ⟨u,v,w,uv,uw,vw,h⟩
      rcases orders i j k u v w ij ik jk uv uw vw with
        ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
        ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact .inl h
      · left; dsimp only [F] at *; omega
      · exact .inr (.inl h)
      · right; left; dsimp only [F] at *; omega
      · exact .inr (.inr h)
      · right; right; dsimp only [F] at *; omega
    · rintro (h|h|h)
      · exact ⟨i,j,k,ij,ik,jk,h⟩
      · exact ⟨j,i,k,ij.symm,jk,ik,h⟩
      · exact ⟨k,i,j,ik.symm,jk.symm,ij,h⟩
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨i,j,k,ij,ik,jk,h,g⟩ := sortedPiles p
    by_cases u : 2*p j ≤ p i + p k
    · refine ⟨p i + p k - 2*p j, p j - p i, fun t d => ?_⟩
      rw [rot p i j k ij ik jk]
      dsimp only [F]
      omega
    refine ⟨2*p j - (p i + p k), p k - p j, fun t d => ?_⟩
    rw [rot p i j k ij ik jk]
    dsimp only [F]
    omega
  · intro n r t d
    rw [rot _ 0 1 2 (by decide) (by decide) (by decide)]
    change F 0 r (n+2*r) t d ∨ F r 0 (n+2*r) t d ∨ F (n+2*r) 0 r t d ↔ _
    dsimp only [F]
    omega
  · rintro p q ⟨i,j,hij,k,hk,hb,hi,hj,fix⟩
    obtain ⟨l,li,lj⟩ := third i j hij
    have hl := fix l li lj
    refine ⟨(2*p l - (p i+p j)) + (p i+p j - 2*p l), p i-p j, q i-q j,
      ⟨l,i,j,li,lj,hij,?_⟩, ⟨l,i,j,li,lj,hij,?_⟩, ?_⟩
    · dsimp only [F]; omega
    · dsimp only [F]; omega
    · omega
  · rintro p t d e ⟨l,i,j,li,lj,hij,f⟩ lt par
    have go (a b : Fin 3) (la : l ≠ a) (lb : l ≠ b) (ab : a ≠ b)
        (hs : 2*p l+t = p a+p b ∨ 2*p l = p a+p b+t)
        (hd : p a = p b+d) : ∃ q, IsMove p q ∧ T q t e := by
      let k := (d-e)/2
      let q := fun x => if x = a then p a-k else if x = b then p b+k else p x
      have ha : q a = p a-k := by simp [q]
      have hb : q b = p b+k := by simp [q,ab.symm]
      have hl : q l = p l := by simp [q,la,lb]
      have hk : d = e + 2*k := by dsimp [k]; omega
      refine ⟨q, ⟨a,b,ab,k,by omega,by omega,ha,hb,?_⟩, l,a,b,la,lb,ab,?_⟩
      · intro x xa xb
        simp [q,xa,xb]
      · dsimp only [F]; omega
    rcases f with ⟨s,h|h⟩
    · exact go j i lj li hij.symm (by omega) (by omega)
    exact go i j li lj hij s h

/-- Moves are exactly the earlier triples with at least one label in common.
The parameters a,r describe the triple a, a+3r, 2a+3r. -/
private theorem graph :
    ∃ C : Position → ℕ → ℕ → Prop, (∀ n r, C ![0,r,n+2*r] n r) ∧
      ∀ p a r, C p a r →
      (∀ q, IsMove p q → ∃ b s, C q b s ∧
        (2*b+3*s < 2*a+3*r ∨ (2*b+3*s = 2*a+3*r ∧ s < r)) ∧
        ∃ t, (t = a ∨ t = a+3*r ∨ t = 2*a+3*r) ∧
          (t = b ∨ t = b+3*s ∨ t = 2*b+3*s)) ∧
      (∀ b s, (2*b+3*s < 2*a+3*r ∨ (2*b+3*s = 2*a+3*r ∧ s < r)) →
        (∃ t, (t = a ∨ t = a+3*r ∨ t = 2*a+3*r) ∧
          (t = b ∨ t = b+3*s ∨ t = 2*b+3*s)) →
        ∃ q, IsMove p q ∧ C q b s) := by
  obtain ⟨T,allT,row,fwd,rev⟩ := geometry
  let W := fun (a r t d : ℕ) =>
    (t = a ∧ d = a+2*r) ∨ (t = a+3*r ∧ d = a+r) ∨ (t = 2*a+3*r ∧ d = r)
  let C := fun (p : Position) (a r : ℕ) => ∀ t d, T p t d ↔ W a r t d
  have inv (a r t : ℕ) (h : t = a ∨ t = a+3*r ∨ t = 2*a+3*r) :
      ∃ d, W a r t d := by
    rcases h with h|h|h
    · exact ⟨_, .inl ⟨h,rfl⟩⟩
    · exact ⟨_, .inr (.inl ⟨h,rfl⟩)⟩
    exact ⟨_, .inr (.inr ⟨h,rfl⟩)⟩
  refine ⟨C, ?_, ?_⟩
  · intro n r t d
    exact row n r t d
  intro p a r hp
  constructor
  · intro q hq
    obtain ⟨b,s,hb⟩ := allT q
    obtain ⟨t,d,e,hd,he,lt⟩ := fwd p q hq
    have pd := (hp t d).mp hd
    have qe := (hb t e).mp he
    dsimp only [W] at pd
    exact ⟨b,s,hb,by omega,t,by omega,by omega⟩
  · rintro b s smaller ⟨t,ta,tb⟩
    obtain ⟨d,hd⟩ := inv a r t ta
    obtain ⟨e,he⟩ := inv b s t tb
    have pd := (hp t d).mpr hd
    dsimp only [W] at hd he
    have lt : e < d := by omega
    have par : d % 2 = e % 2 := by omega
    obtain ⟨q,hq,qe⟩ := rev p t d e pd lt par
    obtain ⟨y,z,hy⟩ := allT q
    have h := (hy t e).mp qe
    have uy : y = b := by omega
    have uz : z = s := by omega
    subst y z
    exact ⟨q,hq,hy⟩


/-- Same-color triples cannot meet. This statement includes both
endpoints and the sum, even when the two endpoints are equal. -/
private theorem separate {g : Position → ℕ} (hg : IsGrundy g) :
    ∀ p q : ℕ × ℕ, ∀ x : ℕ,
      (x=p.1 ∨ x=p.1+3*p.2 ∨ x=2*p.1+3*p.2) →
      (x=q.1 ∨ x=q.1+3*q.2 ∨ x=2*q.1+3*q.2) →
      g ![0,p.2,p.1+2*p.2] = g ![0,q.2,q.1+2*q.2] → p=q := by
  obtain ⟨C,canonical,both⟩ := graph
  have eq (m : ℕ) : ∀ a r, 2*a+3*r = m → ∀ p q, C p a r → C q a r → g p = g q := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a r
      induction r using Nat.strong_induction_on generalizing a with
      | h r jt =>
        intro ar p q hp hq
        have le (p q : Position) (hp : C p a r) (hq : C q a r) : g p ≤ g q := by
          apply (hg p).2
          intro y hy ey
          obtain ⟨b,s,cy,lt,touch⟩ := (both _ _ _ hp).1 y hy
          obtain ⟨z,hz,cz⟩ := (both _ _ _ hq).2 b s lt touch
          apply (hg q).1 z hz
          refine Eq.trans ?_ ey
          rcases lt with l | ⟨l,rs⟩
          · exact ih _ (by omega) b s rfl z y cz cy
          exact jt s rs b (by omega) z y cz cy
        exact le_antisymm (le p q hp hq) (le q p hq hp)

  have forbid (a r b s : ℕ) (x : ℕ)
      (ha : x=a ∨ x=a+3*r ∨ x=2*a+3*r)
      (hb : x=b ∨ x=b+3*s ∨ x=2*b+3*s)
      (e : g ![0,r,a+2*r] = g ![0,s,b+2*s]) :
      ¬(2*b+3*s < 2*a+3*r ∨ (2*b+3*s = 2*a+3*r ∧ s < r)) := by
    intro sm
    obtain ⟨q,mv,cq⟩ := (both _ _ _ (canonical a r)).2 b s sm ⟨x,ha,hb⟩
    exact (hg _).1 q mv ((eq _ b s rfl _ _ cq (canonical b s)).trans e.symm)
  rintro ⟨a,r⟩ ⟨b,s⟩ x ha hb e
  have := forbid a r b s x ha hb e
  have := forbid b s a r x hb ha e.symm
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

/-- Finite double count. Each label receives at most one incidence of
each color, with one extra for a repeated endpoint of a double. We
exclude a=0 so there are no other repeated endpoints. -/
private theorem incidence (F : ℕ × ℕ → ℕ) (K : ℕ) (Z : Finset (ℕ × ℕ)) (L : Finset ℕ)
    (valid : ∀ p ∈ Z, 0 < p.1 ∧ F p < K)
    (unique : ∀ p q : ℕ × ℕ, ∀ x : ℕ,
      (x=p.1 ∨ x=p.1+3*p.2 ∨ x=2*p.1+3*p.2) →
      (x=q.1 ∨ x=q.1+3*q.2 ∨ x=2*q.1+3*q.2) → F p = F q → p=q) :
    (∑ p ∈ Z, ((if p.1 ∈ L then 1 else 0) +
              (if p.1+3*p.2 ∈ L then 1 else 0) +
              (if 2*p.1+3*p.2 ∈ L then 1 else 0))) +
        (L.filter fun x => K ≤ F (x,0)).card ≤ (K+1)*L.card := by
  let hit := fun x (p : ℕ × ℕ) => x=p.1 ∨ x=p.1+3*p.2 ∨ x=2*p.1+3*p.2
  let m := fun x (p : ℕ × ℕ) => (if x=p.1 then 1 else 0) +
    (if x=p.1+3*p.2 then 1 else 0) + (if x=2*p.1+3*p.2 then 1 else 0)
  have localBound (x : ℕ) :
      (∑ p ∈ Z, m x p) + (if K ≤ F (x,0) then 1 else 0) ≤ K+1 := by
    have k : (Z.filter (fun p => hit x p)).card ≤ K := by
      apply le_trans _ (Finset.card_range K).le
      apply Finset.card_le_card_of_injOn F
      · intro p hp
        exact Finset.mem_range.mpr (valid p (Finset.mem_filter.mp hp).1).2
      intro p hp q hq e
      exact unique _ _ x (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 e
    have point (p : ℕ × ℕ) (hp : p ∈ Z) :
        m x p ≤ (if hit x p then 1 else 0) + (if p = (x,0) then 1 else 0) := by
      obtain ⟨a,r⟩ := p
      have := (valid _ hp).1
      change 0 < a at this
      simp only [m,hit,Prod.mk.injEq]
      split_ifs <;> omega
    have t := Finset.sum_le_sum point
    conv at t =>
      rhs
      rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_boole]
    simp only [Nat.cast_id] at t
    by_cases hx : (x,0) ∈ Z
    · have := (valid _ hx).2
      rw [if_pos hx] at t
      rw [if_neg (by omega : ¬K ≤ F (x,0))]
      omega
    rw [if_neg hx] at t
    split <;> omega
  have h := Finset.sum_le_sum (s := L) (fun x _ => localBound x)
  rw [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
    Nat.mul_comm _ (K+1),Finset.sum_comm] at h
  simp only [m,Finset.sum_add_distrib,Finset.sum_ite_eq',Nat.cast_id] at h
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  exact h

/-- A scalar estimate on fourfold scales. A deficit in the number of
diagonal hits forces the upper discrepancy of S to tend to minus infinity. -/
private theorem deficit (S B : ℕ → ℕ) (α E C : ℕ)
    (mono : Monotone S) (mb : Monotone B)
    (step : ∀ t, 4*S (4*t) + B t ≤ S t + 3*(α*t) + E)
    (often : ∀ N, ∃ t, N ≤ t ∧ α*t ≤ 5*S t + C) :
    ∃ M, ∀ n, B n ≤ M := by
  let U := 5*S 1 + 15*α + 5*E
  have upper (n : ℕ) : 5*S n ≤ α*n + U := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ 1
      · have := mono hn
        unfold U
        omega
      let t := (n+3)/4
      have nt : n ≤ 4*t := by unfold t; omega
      have tn : 4*t ≤ n+3 := by unfold t; omega
      have h := ih t (by unfold t; omega)
      have u := Nat.mul_le_mul_left α tn
      rw [Nat.mul_left_comm α 4 t,Nat.mul_add] at u
      have := mono nt
      have := step t
      unfold U at *
      omega
  refine ⟨U + 15*α + 5*E + 4*C, fun n => ?_⟩
  obtain ⟨j,hj,s⟩ := often (4*n)
  let t := (j+3)/4
  have jt : j ≤ 4*t := by unfold t; omega
  have u := Nat.mul_le_mul_left α (by unfold t; omega : 4*t ≤ j+3)
  rw [Nat.mul_left_comm α 4 t,Nat.mul_add] at u
  have := mb (show n ≤ t by omega)
  have := upper t
  have := mono jt
  have := step t
  omega

/-- On one component of the label set, count selected triples by
their sum. The factor five comes from two endpoints and a sum, with
the endpoints living at half the scale. -/
private theorem count_component (F : ℕ × ℕ → ℕ)
    (unique : ∀ p q : ℕ × ℕ, ∀ x : ℕ,
      (x=p.1 ∨ x=p.1+3*p.2 ∨ x=2*p.1+3*p.2) →
      (x=q.1 ∨ x=q.1+3*q.2 ∨ x=2*q.1+3*q.2) → F p = F q → p=q)
    (P : ℕ → Prop) [DecidablePred P] (q : ℕ)
    (closed : ∀ a r, P a → P (a+3*r) ∧ P (2*a+3*r))
    (size : ∀ t, ((Finset.range (3*t)).filter P).card = q*t)
    (K D C : ℕ)
    (often : ∀ N, ∃ t, N ≤ t ∧ (K+1)*q*t ≤ 5*
      (((Finset.range (3*t)) ×ˢ (Finset.range (D+1))).filter
        (fun p => 0 < p.1 ∧ P p.1 ∧ 2*p.1+3*p.2 < 3*t ∧ F p < K)).card + C) :
    ∃ B, ∀ n, P n → F (n,0) ≤ B := by
  let A (t : ℕ) := (Finset.range (3*t)).filter P
  let B (t : ℕ) := ((A t).filter fun n => K ≤ F (n,0)).card
  let Z (t : ℕ) := ((Finset.range (3*t)) ×ˢ (Finset.range (D+1))).filter
    (fun p => 0 < p.1 ∧ P p.1 ∧ 2*p.1+3*p.2 < 3*t ∧ F p < K)
  let S (t : ℕ) := (Z t).card
  have mem (t n : ℕ) : n ∈ A t ↔ n < 3*t ∧ P n := by
    unfold A
    rw [Finset.mem_filter,Finset.mem_range]
  have zmem (t : ℕ) (p : ℕ × ℕ) : p ∈ Z t ↔
      p.2 ≤ D ∧ 0 < p.1 ∧ P p.1 ∧ 2*p.1+3*p.2 < 3*t ∧ F p < K := by
    unfold Z
    rw [Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_range]
    exact ⟨fun h => ⟨by omega,h.2⟩,fun h => ⟨⟨by omega,by omega⟩,h.2⟩⟩
  have inc {i j : ℕ} (h : i ≤ j) : A i ⊆ A j := by
    intro x hx
    rw [mem] at hx ⊢
    exact ⟨by omega,hx.2⟩
  have monoB : Monotone B := by
    intro i j h
    apply Finset.card_le_card
    exact Finset.filter_subset_filter _ (inc h)
  have monoS : Monotone S := by
    intro i j h
    apply Finset.card_le_card
    intro p hp
    rw [zmem] at hp ⊢
    exact ⟨hp.1,hp.2.1,hp.2.2.1,by omega,hp.2.2.2.2⟩
  have step (t : ℕ) :
      4*S (4*t) + B t ≤ S t + 3*((K+1)*q*t) + 2*((K+1)*q*D) := by
    let X := A (2*t+D)
    let Y := X \ A t
    have sub : A t ⊆ X := inc (by omega)
    have valid (p) (hp : p ∈ Z (4*t)) : 0 < p.1 ∧ F p < K := by
      rw [zmem] at hp
      exact ⟨hp.2.1,hp.2.2.2.2⟩
    let count (L : Finset ℕ) (p : ℕ × ℕ) : ℕ :=
      (if p.1 ∈ L then 1 else 0) + (if p.1+3*p.2 ∈ L then 1 else 0) +
      (if 2*p.1+3*p.2 ∈ L then 1 else 0)
    have total (L) : (∑ p ∈ Z (4*t), count L p) +
        (L.filter fun n => K ≤ F (n,0)).card ≤ (K+1)*L.card :=
      incidence F K (Z (4*t)) L valid unique
    have part (p : ℕ × ℕ) (hp : p ∈ Z (4*t)) :
        4 ≤ (count X p + count Y p) + (if p ∈ Z t then 1 else 0) := by
      obtain ⟨d,pos,pc,lt,fk⟩ := (zmem _ _).mp hp
      obtain ⟨b,s⟩ := closed _ p.2 pc
      have end1 : p.1 ∈ X := (mem _ _).mpr ⟨by omega,pc⟩
      have end2 : p.1+3*p.2 ∈ X := (mem _ _).mpr ⟨by omega,b⟩
      by_cases small : 2*p.1+3*p.2 < 3*t
      · have pz : p ∈ Z t := (zmem _ _).mpr ⟨d,pos,pc,small,fk⟩
        have end3 : 2*p.1+3*p.2 ∈ X := (mem _ _).mpr ⟨by omega,s⟩
        unfold count
        rw [if_pos end1,if_pos end2,if_pos end3,if_pos pz]
        omega
      by_cases mid : 2*p.1+3*p.2 < 3*(2*t+D)
      · have end3 : 2*p.1+3*p.2 ∈ X := (mem _ _).mpr ⟨mid,s⟩
        have last : 2*p.1+3*p.2 ∈ Y := Finset.mem_sdiff.mpr
          ⟨end3,fun h => small ((mem _ _).mp h).1⟩
        unfold count
        rw [if_pos end1,if_pos end2,if_pos end3,if_pos last]
        omega
      have right (x) (hx : x ∈ X) (lo : 3*t ≤ x) : x ∈ Y :=
        Finset.mem_sdiff.mpr ⟨hx,fun h => lo.not_gt ((mem _ _).mp h).1⟩
      unfold count
      rw [if_pos end1,if_pos end2,if_pos (right _ end1 (by omega)),
        if_pos (right _ end2 (by omega))]
      omega
    have lower := Finset.sum_le_sum part
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm _ 4,
      Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at lower
    have sl : ((Z (4*t)).filter fun p => p ∈ Z t).card ≤ S t :=
      Finset.card_le_card (fun _ h => (Finset.mem_filter.mp h).2)
    have tb : B t ≤ (X.filter fun n => K ≤ F (n,0)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ sub)
    have sizex : X.card = q*(2*t+D) := size _
    have sizey : Y.card + (A t).card = X.card := Finset.card_sdiff_add_card_eq_card sub
    have sizea : (A t).card = q*t := size _
    have eq : (K+1)*X.card + (K+1)*Y.card = 3*((K+1)*q*t) + 2*((K+1)*q*D) := by
      have hy : Y.card = q*(t+D) := by
        suffices Y.card + (A t).card = q*(t+D) + (A t).card from Nat.add_right_cancel this
        rw [sizey,sizex,sizea]
        ring
      rw [sizex,hy]
      ring
    have xbound := total X
    have ybound := total Y
    change 4*(Z (4*t)).card + B t ≤ _
    omega
  obtain ⟨M,bound⟩ := deficit S B ((K+1)*q) (2*((K+1)*q*D)) C monoS monoB step often
  suffices h : ∃ t, ∀ n, P n → 3*t ≤ n → F (n,0) < K by
    obtain ⟨t,ht⟩ := h
    refine ⟨max K ((A t).sup fun i => F (i,0)),fun n pn => ?_⟩
    by_cases ge : 3*t ≤ n
    · exact le_max_of_le_left (ht n pn ge).le
    apply le_max_of_le_right
    exact Finset.le_sup (f := fun i => F (i,0)) ((mem _ _).mpr ⟨by omega,pn⟩)
  by_contra! no
  have grow (m : ℕ) : ∃ t, m ≤ B t := by
    induction m with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨t,ht⟩ := ih
      obtain ⟨n,pn,ge,bad⟩ := no t
      have bigger : B t < B (n+1) := by
        apply Finset.card_lt_card
        refine ⟨Finset.filter_subset_filter _ (inc (by omega)),?_⟩
        intro back
        have hn := back (show n ∈ (A (n+1)).filter (fun j => K ≤ F (j,0)) from
          Finset.mem_filter.mpr ⟨(mem _ _).mpr ⟨by omega,pn⟩,bad⟩)
        have := ((mem _ _).mp (Finset.mem_filter.mp hn).1).1
        omega
      exact ⟨n+1,by omega⟩
  obtain ⟨t,ht⟩ := grow (M+1)
  have := bound t
  omega

private theorem sizes (t : ℕ) :
    ((Finset.range (3*t)).filter fun a => a%3=0).card = t ∧
    ((Finset.range (3*t)).filter fun a => a%3≠0).card = 2*t := by
  have a : ∀ j, (∑ i ∈ Finset.range (3*j), if i%3=0 then 1 else 0 : ℕ) = j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 3*(j+1) = 3*j+1+1+1 by omega,Finset.sum_range_succ,
        Finset.sum_range_succ,Finset.sum_range_succ,ih]
      split_ifs <;> omega
  have h := a t
  rw [Finset.sum_boole,Nat.cast_id] at h
  have hs := Finset.card_filter_add_card_filter_not (s := Finset.range (3*t))
    (fun a => a%3=0)
  rw [Finset.card_range,h] at hs
  change t + ((Finset.range (3*t)).filter fun a => a%3≠0).card = 3*t at hs
  exact ⟨h,by omega⟩

/-- The component of labels divisible by three. A single finite
palette and a fixed width are sufficient. The lower estimate is
only required at arbitrarily large scales. -/
def H1 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g →
    ∃ K D C : ℕ, ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧
      (K+1)*t ≤ 5 * (((Finset.range (3*t)) ×ˢ (Finset.range (D+1))).filter
        (fun p => 0 < p.1 ∧ p.1 % 3 = 0 ∧ 2*p.1+3*p.2 < 3*t ∧
          g ![0,p.2,p.1+2*p.2] < K)).card + C

/-- The other component contains twice as many labels at scale t.
Its parameters and successful scales can be different. -/
def H2 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g →
    ∃ K D C : ℕ, ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧
      (K+1)*2*t ≤ 5 * (((Finset.range (3*t)) ×ˢ (Finset.range (D+1))).filter
        (fun p => 0 < p.1 ∧ p.1 % 3 ≠ 0 ∧ 2*p.1+3*p.2 < 3*t ∧
          g ![0,p.2,p.1+2*p.2] < K)).card + C

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271620.main := by
  intro h₀ h₁
  obtain ⟨g,hg⟩ := exists_grundy
  let F (p : ℕ × ℕ) := g ![0,p.2,p.1+2*p.2]
  have un := separate hg
  obtain ⟨K,D,C,h⟩ := h₀ g hg
  have h' : ∀ N, ∃ t, N ≤ t ∧ (K+1)*1*t ≤ 5*
      (((Finset.range (3*t)) ×ˢ (Finset.range (D+1))).filter
        (fun p => 0 < p.1 ∧ p.1 % 3 = 0 ∧ 2*p.1+3*p.2 < 3*t ∧ F p < K)).card + C := by
    simpa only [Nat.mul_one] using h
  obtain ⟨B,hB⟩ := count_component F un (fun a => a%3=0) 1
    (fun a r f => by omega)
    (fun t => by rw [Nat.one_mul]; exact (sizes t).1) K D C h'
  obtain ⟨J,E,G,hg'⟩ := h₁ g hg
  obtain ⟨B',hB'⟩ := count_component F un (fun a => a%3≠0) 2
    (fun a r f => by omega) (fun t => (sizes t).2) J E G hg'
  refine ⟨g,hg,max B B',fun n => ?_⟩
  by_cases hn : n%3=0
  · exact le_max_of_le_left (by simpa [F] using hB n hn)
  exact le_max_of_le_right (by simpa [F] using hB' n hn)

end OMA.R_oeis_a271620_R2
