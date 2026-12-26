import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H2_R2_H2_R2
import Mathlib

/-!
# Counting repeated primes via the square classes of their shifts

Call a repeated odd prime free if it divides no shift s+1 from an odd
prime of multiplicity one. We only need a bound on the number of odd
prime cubes and on the dimension of the square classes of (p²+1)/2
for free primes with multiplicity two.

Two distinct primes in the same class give coprime first coordinates
on a common negative Pell equation. Descent forces the trivial class
of (p²+1)/2 and proves coprimality of the coordinate products as well.
In this exceptional class, assign to p a prime divisor of the square
root of (p²+1)/2. These assignments are injective and avoid all other
exceptions. The product formula shows that every assigned prime either
appears to at least the third power or is itself a free square component.

Credit: @winsid96
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H2_R2_H2_R2_H1_R1

open Finset

/-- A bound on the number of odd prime cubes dividing n. -/
def H1 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    4 ≤ S.card → (n.primeFactors.filter (fun r => r ≠ 2 ∧ 3 ≤ n.factorization r)).card ≤ C

/-- Bounded dimension for the square classes of (p²+1)/2 from the free
square components. F may depend on n. Multiplying by 4 does not change
a square class, so the formula avoids natural number division. -/
def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1)
    let U := R.filter (fun q => ∀ p ∈ S, ¬q ∣ p+1)
    4 ≤ S.card → ∃ F : Finset ℕ, F.card ≤ K ∧
      ∀ p ∈ U, n.factorization p = 2 → ∃ T ∈ F.powerset,
        0 < (∏ i ∈ T, i) ∧ IsSquare (2*(∏ i ∈ T, i)*(p^2+1))

/-- Passing to the absolute value of a congruent integer preserves coprimality. -/
theorem transport {m n : ℕ} {w : ℤ} (hd : (m : ℤ) ∣ w - (n : ℤ)) :
    m.Coprime w.natAbs ↔ m.Coprime n := by
  apply not_iff_not.mp
  rw [Nat.Prime.not_coprime_iff_dvd, Nat.Prime.not_coprime_iff_dvd]
  have keep (p : ℕ) (hp : p ∣ m) : p ∣ w.natAbs ↔ p ∣ n := by
    have h := (Int.natCast_dvd_natCast.mpr hp).trans hd
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, ← Int.natCast_dvd_natCast]
    exact ⟨fun hw => by simpa using dvd_sub hw h, fun hn => by simpa using dvd_add h hn⟩
  constructor
  · rintro ⟨p, h, hp, hw⟩
    exact ⟨p, h, hp, (keep p hp).mp hw⟩
  · rintro ⟨p, h, hp, hn⟩
    exact ⟨p, h, hp, (keep p hp).mpr hn⟩

-- The contraction is adapted from @Aryan-Poonacha. We keep two
-- congruences so as to descend even when u and x are coprime.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9eb0e04ce0750e5f1b7a023b92fb8948043ee0af/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H2.R1.H1.R1.lean#L30-L64 (via LTS Wiki)
theorem contract_pair {D u v x y : ℤ} (hD : 1 < D)
    (hu : 0 < u) (hv : 0 ≤ v) (hux : u < x) (hy : 0 ≤ y)
    (h₁ : D * v^2 = u^2 + 1) (h₂ : D * y^2 = x^2 + 1) :
    ∃ X Y : ℤ, |X| < x ∧ u ∣ X - x ∧ (u*v) ∣ X*Y-x*y ∧ D*Y^2 = X^2+1 := by
  let X := (2*u^2+1)*x - 2*D*u*v*y
  let Y := (2*u^2+1)*y - 2*u*v*x
  have hx : 0 < x := lt_trans hu hux
  have hleft : (u*x)^2 < (D*v*y)^2 := by
    calc
      (u*x)^2 < (u^2+1)*(x^2+1) := by nlinarith [sq_nonneg u, sq_nonneg x]
      _ = (D*v*y)^2 := by rw [← h₁, ← h₂]; ring
  have hlt : u*x < D*v*y := by
    by_contra! hh
    nlinarith [mul_self_le_mul_self (show 0 ≤ D*v*y by positivity) hh]
  have hright : (D*u*v*y)^2 < ((u^2+1)*x)^2 := by
    calc
      (D*u*v*y)^2 = u^2*(D*v^2)*(D*y^2) := by ring
      _ = u^2*(u^2+1)*(x^2+1) := by rw [h₁,h₂]
      _ < ((u^2+1)*x)^2 := by
        have hp : 0 < (u^2+1)*(x-u)*(x+u) := by
          exact mul_pos (mul_pos (by positivity) (by omega)) (by omega)
        nlinarith only [hp]
  have hgt : D*u*v*y < (u^2+1)*x := by
    by_contra! hh
    nlinarith [mul_self_le_mul_self (show 0 ≤ (u^2+1)*x by positivity) hh]
  refine ⟨X,Y, abs_lt.mpr ⟨?_,?_⟩, ?_, ?_, ?_⟩
  · dsimp [X]
    linarith only [hgt]
  · dsimp [X]
    nlinarith only [mul_pos hu (sub_pos.mpr hlt)]
  · exact ⟨2*u*x-2*D*v*y, by dsimp [X]; ring⟩
  · refine ⟨8*D*u*v*x*y - 2*(2*u^2+1)*(x^2+D*y^2), ?_⟩
    dsimp [X,Y]
    linear_combination -4*u^2*x*y*h₁
  · dsimp [X,Y]
    linear_combination ((2*u^2+1)^2-4*D*u^2*v^2)*h₂ - 4*u^2*h₁

/-- Two positive solutions of the same negative Pell equation with
coprime first coordinates force D = 2. Moreover no prime can occur
on both sides, even if one includes the second coordinates. -/
theorem coprime_coordinates {D u v x y : ℕ} (hD : 1 < D)
    (hu : 0 < u) (hx : 0 < x)
    (h₁ : D*v^2 = u^2+1) (h₂ : D*y^2 = x^2+1)
    (hc : u.Coprime x) : D = 2 ∧ (u*v).Coprime (x*y) := by
  induction ht : u+x using Nat.strong_induction_on generalizing u v x y with
  | h t ih =>
    have step (a b c d : ℕ) (hs : a+c = t) (ha : 0 < a) (hl : a < c)
        (hab : D*b^2 = a^2+1) (hcd : D*d^2 = c^2+1) (hac : a.Coprime c) :
        D = 2 ∧ (a*b).Coprime (c*d) := by
      obtain ⟨X,Y,hX,hdiv,hprod,hn⟩ :=
        contract_pair (D := (D:ℤ)) (u := (a:ℤ)) (v := (b:ℤ)) (x := (c:ℤ)) (y := (d:ℤ))
          (by exact_mod_cast hD) (by exact_mod_cast ha) (by positivity)
          (by exact_mod_cast hl) (by positivity) (by exact_mod_cast hab) (by exact_mod_cast hcd)
      have hsmall : X.natAbs < c := by
        have : (X.natAbs : ℤ) < (c:ℤ) := by rw [Int.natCast_natAbs]; exact hX
        exact_mod_cast this
      have hnew : D*Y.natAbs^2 = X.natAbs^2+1 := by
        have : (D:ℤ)*(Y.natAbs:ℤ)^2 = (X.natAbs:ℤ)^2+1 := by
          rw [Int.natCast_natAbs, Int.natCast_natAbs, sq_abs, sq_abs]
          exact hn
        exact_mod_cast this
      have hpos : 0 < X.natAbs := by
        by_contra! h
        have hd : D ∣ 1 := ⟨Y.natAbs^2, by simpa [show X.natAbs = 0 by omega] using hnew.symm⟩
        exact (by omega : D ≠ 1) (Nat.dvd_one.mp hd)
      have hcop : a.Coprime X.natAbs := (transport hdiv).mpr hac
      obtain ⟨heq,hh⟩ := ih (a+X.natAbs) (by omega) ha hpos hab hnew hcop rfl
      have hboth : ((a*b:ℕ):ℤ) ∣ X*Y - ((c*d:ℕ):ℤ) := by simpa using hprod
      exact ⟨heq, (transport hboth).mp (by rwa [Int.natAbs_mul])⟩
    rcases lt_trichotomy u x with hl|he|hg
    · exact step u v x y ht hu hl h₁ h₂ hc
    · subst x
      have hone : u = 1 := by simpa using hc
      subst u
      have hv : v ≤ 1 := by nlinarith
      have hy : y ≤ 1 := by nlinarith
      have hv1 : v = 1 := by
        by_contra h
        rw [show v = 0 by omega] at h₁
        norm_num at h₁
      have hy1 : y = 1 := by
        by_contra h
        rw [show y = 0 by omega] at h₂
        norm_num at h₂
      subst v
      subst y
      norm_num at h₁
      simp [h₁]
    · obtain ⟨hd,hc'⟩ := step x y u v (by omega) hx hg h₂ h₁ hc.symm
      exact ⟨hd,hc'.symm⟩

/-- A finite supply of labels bounds a set if any label determines its source. -/
theorem count_labels {β : Type} [Nonempty β] (A : Finset ℕ) (L : Finset β)
    (R : ℕ → β → Prop) (cover : ∀ p ∈ A, ∃ l ∈ L, R p l)
    (sep : ∀ p ∈ A, ∀ q ∈ A, ∀ l, R p l → R q l → p = q) :
    A.card ≤ L.card := by
  classical
  choose! f hf hg using cover
  refine card_le_card_of_injOn f (fun p hp => hf p hp) ?_
  intro p hp q hq he
  exact sep p hp q hq (f q) (he ▸ hg p hp) (hg q hq)

/-- Reduce a positive label to a squarefree representative, allowing
square factors on either side of a product. -/
theorem reduce_label {d a b z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : Squarefree a) (hd : b^2*a = d) (hz : IsSquare (d*z)) :
    ∃ y : ℕ, a*y^2 = z := by
  obtain ⟨t,ht⟩ := hz
  have h : t^2 = b^2 * (a*z) := by rw [sq t, ← ht, ← hd, mul_assoc]
  have hbt : b ∣ t := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨_,h⟩
  obtain ⟨k,rfl⟩ := hbt
  rw [mul_pow] at h
  have hka : k^2 = a*z := Nat.eq_of_mul_eq_mul_left (by positivity) h
  have hak : a ∣ k := (hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp ⟨_,hka⟩
  obtain ⟨y,rfl⟩ := hak
  refine ⟨y, Nat.eq_of_mul_eq_mul_left ha ?_⟩
  calc
    a*(a*y^2) = (a*y)^2 := by ring
    _ = a*z := hka

/-- If two different primes get the same square class, it must be the
class of two. In particular each other class occurs at most once. -/
theorem same_label {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hd : 0 < d) (h₁ : IsSquare (d*(p^2+1))) (h₂ : IsSquare (d*(q^2+1))) :
    ∃ v : ℕ, 2*v^2 = p^2+1 := by
  obtain ⟨a,b,ha,hb,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hd
  obtain ⟨v,hv⟩ := reduce_label ha hb hs he h₁
  obtain ⟨y,hy⟩ := reduce_label ha hb hs he h₂
  have hbig : 1 < a := by
    by_contra! h
    have : a = 1 := by omega
    rw [this,one_mul] at hv
    have hlt : p < v := by nlinarith
    nlinarith [hp.pos]
  have hc : p.Coprime q := (Nat.coprime_primes hp hq).mpr hne
  obtain ⟨h2,_⟩ := coprime_coordinates hbig hp.pos hq.pos hv hy hc
  exact ⟨v,h2 ▸ hv⟩

/-- A prime in the second coordinate cannot be the first coordinate
of a second exceptional pair. -/
theorem disjoint_targets {p r v : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hv : 2*v^2 = p^2+1) (hd : r ∣ v) :
    ¬ ∃ w : ℕ, 2*w^2 = r^2+1 := by
  have hne : p ≠ r := by
    intro e
    subst r
    have h : p ∣ p^2+1 := by
      rw [← hv]
      exact dvd_mul_of_dvd_right (hd.trans (dvd_pow_self v (by decide : 2 ≠ 0))) 2
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p (by decide : 2 ≠ 0))).mp h)
  rintro ⟨w,hw⟩
  have hc := (coprime_coordinates (by decide : 1 < 2) hp.pos hr.pos hv hw
    ((Nat.coprime_primes hp hr).mpr hne)).2
  exact Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨r,hr,dvd_mul_of_dvd_right hd _,dvd_mul_right _ _⟩ hc

/-- A complete square already supplied by a shifted square leaves
no room for an incoming simple prime unless the exponent is at least three. -/
theorem square_target {n p r : ℕ} (hn : 0 < n)
    (prodEq : (∏ i ∈ n.primeFactors, (1 + i ^ n.factorization i)) = 2*n)
    (hp : p ∈ n.primeFactors) (he : n.factorization p = 2)
    (hr : r.Prime) (ho : r ≠ 2) (hd : r^2 ∣ p^2+1) :
    r ∈ n.primeFactors ∧ 2 ≤ n.factorization r ∧
    (n.factorization r = 2 →
      ∀ s ∈ n.primeFactors, n.factorization s = 1 → ¬ r ∣ s+1) := by
  let f := fun i : ℕ => 1 + i ^ n.factorization i
  have hpf : r^2 ∣ f p := by simpa [f,he,add_comm] using hd
  have hprod : f p * ∏ i ∈ n.primeFactors.erase p, f i = 2*n :=
    (mul_prod_erase _ f hp).trans prodEq
  have hc : r.Coprime 2 := (Nat.coprime_primes hr Nat.prime_two).mpr ho
  have hsq : r^2 ∣ n := by
    apply (hc.pow_left 2).dvd_of_dvd_mul_left
    rw [← hprod]
    exact dvd_mul_of_dvd_left hpf _
  refine ⟨hr.mem_primeFactors ((dvd_pow_self r (by decide : 2 ≠ 0)).trans hsq) hn.ne',
    (hr.pow_dvd_iff_le_factorization hn.ne').mp hsq, ?_⟩
  intro hr2 s hs hs1 hd'
  have hne : s ≠ p := by intro h; subst s; omega
  have hsf : r ∣ f s := by simpa [f,hs1,add_comm] using hd'
  have hsprod := hsf.trans (dvd_prod_of_mem f (mem_erase.mpr ⟨hne,hs⟩))
  have hcu : r^3 ∣ n := by
    apply (hc.pow_left 3).dvd_of_dvd_mul_left
    rw [← hprod, pow_succ]
    exact Nat.mul_dvd_mul hpf hsprod
  have := (hr.pow_dvd_iff_le_factorization hn.ne').mp hcu
  omega

/-- Distinct exceptional primes have disjoint sets of possible targets. -/
theorem exceptional_injection {p q r v y : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hv : 2*v^2 = p^2+1) (hy : 2*y^2 = q^2+1)
    (hd : r ∣ v) (hd' : r ∣ y) : p = q := by
  by_contra hne
  have hc := (coprime_coordinates (by decide : 1 < 2) hp.pos hq.pos hv hy
    ((Nat.coprime_primes hp hq).mpr hne)).2
  exact Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨r,hr,dvd_mul_of_dvd_right hd _,dvd_mul_of_dvd_right hd' _⟩ hc

theorem second_prime {p v : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hv : 2*v^2 = p^2+1) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ v := by
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by nlinarith [hp.two_le])
  refine ⟨r,hr,?_,hd⟩
  intro e
  subst r
  obtain ⟨u,rfl⟩ := hd
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two ho
  rw [ha] at hv
  ring_nf at hv
  omega

/-- Using the class of two as the origin saves the empty subset for
the exceptional primes. -/
theorem normalized_count (A F : Finset ℕ)
    (hp : ∀ p ∈ A, p.Prime)
    (ho : ∀ p ∈ A, ¬ ∃ v : ℕ, 2*v^2 = p^2+1)
    (hl : ∀ p ∈ A, ∃ T ∈ F.powerset,
      0 < (∏ i ∈ T, i) ∧ IsSquare (2*(∏ i ∈ T, i)*(p^2+1))) :
    A.card ≤ 2 ^ F.card - 1 := by
  rw [← card_powerset, ← card_erase_of_mem (empty_mem_powerset F)]
  apply count_labels A (F.powerset.erase ∅)
    (fun p T => 0 < (∏ i ∈ T, i) ∧ IsSquare (2*(∏ i ∈ T, i)*(p^2+1)))
  · intro p hpm
    obtain ⟨T,ht,hpos,h⟩ := hl p hpm
    refine ⟨T,mem_erase.mpr ⟨?_,ht⟩,hpos,h⟩
    intro e
    subst T
    simp only [prod_empty, mul_one] at h
    exact ho p hpm (reduce_label (by decide : 0 < 2) (by decide : 0 < 1)
      Nat.prime_two.squarefree (by decide : 1^2*2 = 2) h)
  · intro p hpm q hqm T ht ht'
    by_contra hne
    exact ho p hpm (same_label (hp p hpm) (hp q hqm) hne
      (Nat.mul_pos (by decide : 0 < 2) ht.1) ht.2 ht'.2)

/-- The square components cost at most twice the number of nonempty
products, plus the cost of the higher powers they can feed. No lower
bound on the number of simple primes is used here. -/
theorem count_free {n : ℕ} (hn : 0 < n)
    (prodEq : (∏ i ∈ n.primeFactors, (1 + i ^ n.factorization i)) = 2*n)
    (F : Finset ℕ) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1)
    let U := R.filter (fun q => ∀ p ∈ S, ¬q ∣ p+1)
    let C := n.primeFactors.filter (fun r => r ≠ 2 ∧ 3 ≤ n.factorization r)
    (∀ p ∈ U, n.factorization p = 2 → ∃ T ∈ F.powerset,
        0 < (∏ i ∈ T, i) ∧ IsSquare (2*(∏ i ∈ T, i)*(p^2+1))) →
    U.card ≤ 2 * (C.card + (2 ^ F.card - 1)) := by
  classical
  intro S R U C h
  let A := U.filter (fun p => n.factorization p = 2)
  let E := A.filter (fun p => ∃ v : ℕ, 2*v^2 = p^2+1)
  let W := A \ E
  have base (p : ℕ) (hp : p ∈ U) :
      p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p ≠ 1 :=
    mem_filter.mp (mem_filter.mp hp).1
  have pr (p : ℕ) (hp : p ∈ A) : p.Prime :=
    Nat.prime_of_mem_primeFactors (base p (mem_filter.mp hp).1).1
  have hW : W.card ≤ 2 ^ F.card - 1 := by
    apply normalized_count W F
    · exact fun p hp => pr p (mem_sdiff.mp hp).1
    · intro p hp hv
      exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,hv⟩)
    · intro p hp
      obtain ⟨hu,he⟩ := mem_filter.mp (mem_sdiff.mp hp).1
      exact h p hu he
  have hE : E.card ≤ (C ∪ W).card := by
    apply count_labels E (C ∪ W)
      (fun p r => r.Prime ∧ ∃ v : ℕ, 2*v^2 = p^2+1 ∧ r ∣ v)
    · intro p hp
      obtain ⟨ha,v,hv⟩ := mem_filter.mp hp
      obtain ⟨hu,he⟩ := mem_filter.mp ha
      obtain ⟨hm,ho,_⟩ := base p hu
      obtain ⟨r,hr,hro,hd⟩ := second_prime (pr p ha) ho hv
      have hd2 : r^2 ∣ p^2+1 := by
        rw [← hv, sq r, sq v]
        exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hd hd) 2
      obtain ⟨hrm,hr2,avoid⟩ := square_target hn prodEq hm he hr hro hd2
      refine ⟨r,?_,hr,v,hv,hd⟩
      by_cases ht : 3 ≤ n.factorization r
      · exact mem_union_left _ (mem_filter.mpr ⟨hrm,hro,ht⟩)
      have he2 : n.factorization r = 2 := by omega
      have hru : r ∈ U := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hrm,hro,by omega⟩,?_⟩
        intro s hs
        obtain ⟨hsm,_,hs1⟩ := mem_filter.mp hs
        exact avoid he2 s hsm hs1
      apply mem_union_right
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hru,he2⟩,fun he' =>
        disjoint_targets (pr p ha) hr hv hd (mem_filter.mp he').2⟩
    · rintro p hp q hq r ⟨hr,v,hv,hd⟩ ⟨_,y,hy,hd'⟩
      exact exceptional_injection (pr p (mem_filter.mp hp).1)
        (pr q (mem_filter.mp hq).1) hr hv hy hd hd'
  have hU : U ⊆ (C ∪ W) ∪ E := by
    intro p hp
    obtain ⟨hm,ho,hne⟩ := base p hp
    by_cases ht : 3 ≤ n.factorization p
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hm,ho,ht⟩))
    obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp hm
    have := hpp.factorization_pos_of_dvd hn.ne' hd
    by_cases he : p ∈ E
    · exact mem_union_right _ he
    exact mem_union_left _ (mem_union_right _
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,by omega⟩,he⟩))
  have := (card_le_card hU).trans (card_union_le (C ∪ W) E)
  have := card_union_le C W
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H2_R2_H2_R2.H1 := by
  rintro ⟨c,hc⟩ ⟨k,hk⟩
  refine ⟨2 * (c + (2 ^ k - 1)), ?_⟩
  intro n hn S R hfour
  obtain ⟨F,hF,hspan⟩ := hk n hn hfour
  obtain ⟨hpos,he⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at he
  exact (count_free hpos he F hspan).trans
    (Nat.mul_le_mul_left 2 (Nat.add_le_add (hc n hn hfour)
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) hF) 1)))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H2_R2_H2_R2_H1_R1
