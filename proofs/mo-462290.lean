import OMAStatements.S_mo_462290
open OMA.S_mo_462290

/-!
For each of four variables and each of k binary digits we have a choice
of 1, X^(2^j), or 1 + X^(2^j). Frobenius makes the last choice as cheap
as the second in the affine group. The 81^k resulting translations have
length O(2^k) and their span has dimension at least 16^k over the binary field.

A nontrivial character on the span is negative on at least 16^k choices:
each coordinate line through a negative entry contains a second negative
entry. Decomposing scalar functions into simultaneous eigenspaces gives
a Poincare inequality. Its Lp version bounds the distance of a long
translation by a constant times (81/16)^k times the short-step bound.
Counting words supplies a translation of length at least a constant
times 16^k. Comparing growth rates gives the claimed uniform gap.
-/

noncomputable section
open scoped BigOperators
open Finset

def tri {I R : Type} [CommRing R] (a : I → R) (j : I → Fin 3) (i : I) : R :=
  if j i = 0 then 1 else if j i = 1 then a i else 1 + a i


namespace Lamp
noncomputable section
open MvPolynomial

abbrev P := MvPolynomial (Fin 4) (ZMod 2)
abbrev K := FractionRing P

structure G where
  u : Kˣ
  t : K

private theorem G.ext {x y : G} (hu : x.u = y.u) (ht : x.t = y.t) : x = y := by
  cases x
  cases y
  simp_all

instance : Group G where
  mul x y := ⟨x.u * y.u, x.u.val * y.t + x.t⟩
  one := ⟨1, 0⟩
  inv x := ⟨x.u⁻¹, -((x.u⁻¹).val * x.t)⟩
  mul_assoc x y z := by
    apply G.ext
    · exact mul_assoc _ _ _
    · change (x.u * y.u).val * z.t + (x.u.val * y.t + x.t) =
        x.u.val * (y.u.val * z.t + y.t) + x.t
      rw [Units.val_mul, mul_assoc, mul_add, add_assoc]
  one_mul x := by
    apply G.ext
    · exact one_mul _
    · change (1 : K) * x.t + 0 = x.t
      simp
  mul_one x := by
    apply G.ext
    · exact mul_one _
    · change x.u.val * 0 + x.t = x.t
      simp
  inv_mul_cancel x := by
    apply G.ext
    · exact inv_mul_cancel _
    · exact add_neg_cancel _

private theorem cu (x y : G) : (x*y*x⁻¹*y⁻¹).u = 1 := by
  change x.u * y.u * x.u⁻¹ * y.u⁻¹ = 1
  rw [mul_comm x.u, mul_inv_cancel_right, mul_inv_cancel]

private theorem tc (x y : G) (hx : x.u = 1) (hy : y.u = 1) : Commute x y := by
  show x * y = y * x
  apply G.ext
  · exact mul_comm x.u y.u
  · change x.u.val * y.t + x.t = y.u.val * x.t + y.t
    simp [hx, hy, add_comm]

theorem metabel (x y z w : G) : Commute (x*y*x⁻¹*y⁻¹) (z*w*z⁻¹*w⁻¹) :=
  tc _ _ (cu x y) (cu z w)

def tr (x : P) : G := ⟨1, algebraMap P K x⟩

theorem tr_add (x y : P) : tr (x+y) = tr x * tr y := by
  apply G.ext
  · exact (one_mul _).symm
  · change algebraMap P K (x+y) = (1 : K) * algebraMap P K y + algebraMap P K x
    rw [map_add, one_mul, add_comm]

theorem tr_zero : tr 0 = 1 := by
  apply G.ext
  · rfl
  · exact map_zero (algebraMap P K)

theorem tr_injective : Function.Injective tr := by
  intro x y h
  exact IsFractionRing.injective P K (congrArg G.t h)

def a (k : ℕ) (i : Fin 4 × Fin k) : P := X i.1 ^ (2 ^ i.2.val)

private def digit {k : ℕ} (b : Fin k → Bool) : ℕ :=
  ∑ i : Fin k, if b i then 2 ^ i.val else 0

private theorem digit_succ {k : ℕ} (b : Fin (k+1) → Bool) :
    digit b = (if b 0 then 1 else 0) + 2 * digit (fun i : Fin k => b i.succ) := by
  unfold digit
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', mul_ite, mul_zero]

private theorem dinj (k : ℕ) : Function.Injective (digit (k := k)) := by
  induction k with
  | zero => intro b c _; exact Subsingleton.elim b c
  | succ k ih =>
    intro b c h
    rw [digit_succ, digit_succ] at h
    have hz : b 0 = c 0 := by
      cases hb : b 0 <;> cases hc : c 0 <;> simp [hb, hc] at h ⊢ <;> omega
    rw [hz] at h
    have ht := ih (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_left_cancel h))
    funext i
    refine Fin.cases hz (fun j => ?_) i
    exact congrFun ht j

private def expn {k : ℕ} (b : (Fin 4 × Fin k) → Bool) : Fin 4 →₀ ℕ :=
  Finsupp.indicator Finset.univ (fun i _ => digit (fun l : Fin k => b (i,l)))

private theorem einj (k : ℕ) : Function.Injective (expn (k := k)) := by
  intro b c h
  funext ⟨i,l⟩
  have he : digit (fun r : Fin k => b (i,r)) = digit (fun r : Fin k => c (i,r)) := by
    simpa [expn, Finsupp.indicator] using DFunLike.congr_fun h i
  exact congrFun (dinj k he) l

private theorem bp {k : ℕ} (b : (Fin 4 × Fin k) → Bool) :
    (∏ i, if b i then a k i else 1) = monomial (expn b) (1 : ZMod 2) := by
  unfold expn
  rw [Fintype.prod_prod_type, ← MvPolynomial.prod_X_pow
    (fun i => digit (fun l : Fin k => b (i,l))) Finset.univ]
  apply Finset.prod_congr rfl
  intro i _
  unfold digit
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro j _
  cases hb : b (i,j) <;> simp [hb, a]

theorem independent (k : ℕ) : LinearIndependent (ZMod 2)
    (fun b : (Fin 4 × Fin k) → Bool => ∏ i, if b i then a k i else 1) := by
  classical
  refine Fintype.linearIndependent_iff.mpr ?_
  intro f hf b
  have h := congrArg (MvPolynomial.coeff (expn b)) hf
  simp [coeff_sum, coeff_smul, bp, coeff_monomial, (einj k).eq_iff] at h
  exact h

private def factor (i : Fin 4) (c : Fin 3) : P :=
  if c = 0 then 1 else if c = 1 then X i else 1 + X i

private theorem factor_ne (i : Fin 4) (c : Fin 3) : factor i c ≠ 0 := by
  unfold factor
  split
  · exact one_ne_zero
  split
  · exact X_ne_zero i
  intro h
  have hh := congrArg (MvPolynomial.constantCoeff (σ := Fin 4) (R := ZMod 2)) h
  simp at hh

private def dil (i : Fin 4) (c : Fin 3) : G :=
  ⟨Units.mk0 (algebraMap P K (factor i c))
    (fun h => factor_ne i c (IsFractionRing.injective P K (h.trans (map_zero _).symm))), 0⟩

private theorem conj_dil (i : Fin 4) (c : Fin 3) (x : P) :
    dil i c * tr x * (dil i c)⁻¹ = tr (factor i c * x) := by
  let d := dil i c
  apply G.ext
  · change d.u * 1 * d.u⁻¹ = 1
    rw [mul_one, mul_inv_cancel]
  · change (d.u * 1).val * (-((d.u⁻¹).val * 0)) +
      (algebraMap P K (factor i c) * algebraMap P K x + 0) =
      algebraMap P K (factor i c * x)
    simp

private def basisSet : Set G :=
  insert (tr 1) (Set.range (fun p : Fin 4 × Fin 3 => dil p.1 p.2))

private theorem basisFinite : basisSet.Finite :=
  (Set.finite_range _).insert _

def S : Finset G := (basisFinite.union (basisFinite.image (fun x => x⁻¹))).toFinset

private theorem memS (x : G) : x ∈ S ↔ x ∈ basisSet ∨ ∃ y ∈ basisSet, y⁻¹ = x := by
  rw [S, Set.Finite.mem_toFinset]
  rfl

theorem symmS : ∀ x ∈ S, x⁻¹ ∈ S := by
  intro x hx
  rw [memS] at hx ⊢
  rcases hx with h | ⟨y, h, rfl⟩
  · exact Or.inr ⟨x,h,rfl⟩
  · rw [inv_inv]
    exact Or.inl h

private theorem memD (i : Fin 4) (c : Fin 3) : dil i c ∈ S :=
  (memS _).mpr (Or.inl (Or.inr ⟨(i,c),rfl⟩))

private theorem memT : tr 1 ∈ S := (memS _).mpr (Or.inl (Or.inl rfl))

private def cost (x : P) (n : ℕ) : Prop := Compression.Ball S n (tr x)

private theorem step (i : Fin 4) (c : Fin 3) {x : P} {m : ℕ} (hx : cost x m) :
    cost (factor i c * x) (m + 2) := by
  obtain ⟨l, hl, he, hn⟩ := hx
  refine ⟨dil i c :: (l ++ [(dil i c)⁻¹]), ?_, ?_, ?_⟩
  · intro y hy
    rw [List.mem_cons, List.mem_append, List.mem_singleton] at hy
    rcases hy with rfl | hy | rfl
    · exact memD _ _
    · exact hl _ hy
    · exact symmS _ (memD _ _)
  · simp only [List.prod_cons, List.prod_append, List.prod_nil, mul_one, he,
      ← mul_assoc, conj_dil]
  · simp; omega

private theorem iter (i : Fin 4) (c : Fin 3) (n : ℕ) {x : P} {m : ℕ} (hx : cost x m) :
    cost (factor i c ^ n * x) (m + 2 * n) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', mul_assoc, Nat.mul_succ, ← Nat.add_assoc]
    exact step i c ih

private theorem cost_prod (k : ℕ) (j : (Fin 4 × Fin k) → Fin 3) (s : Finset (Fin 4 × Fin k)) :
    cost (∏ i ∈ s, tri (a k) j i) (1 + 2 * ∑ i ∈ s, 2 ^ i.2.val) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, mul_zero, add_zero]
    exact ⟨[tr 1], by simpa using memT, by simp, le_rfl⟩
  | @insert i s hi ih =>
    have hf : tri (a k) j i = factor i.1 (j i) ^ (2 ^ i.2.val) := by
      unfold tri factor a
      split
      · rw [one_pow]
      split
      · rfl
      rw [add_pow_char_pow, one_pow]
    rw [Finset.prod_insert hi, hf, Finset.sum_insert hi, Nat.add_comm (2 ^ i.2.val),
      Nat.mul_add, ← Nat.add_assoc]
    exact iter i.1 (j i) _ ih

theorem short (k : ℕ) (j : (Fin 4 × Fin k) → Fin 3) :
    ∃ l : List G, (∀ x ∈ l, x ∈ S) ∧ l.prod = tr (∏ i, tri (a k) j i) ∧
      l.length ≤ 16 * 2^k + 1 := by
  obtain ⟨l,hl,he,hn⟩ := cost_prod k j Finset.univ
  refine ⟨l,hl,he,hn.trans ?_⟩
  have hs : (∑ i : Fin k, (2 : ℕ) ^ i.val) = 2^k - 1 := by
    rw [← Finset.sum_range (n := k) (fun i => (2 : ℕ)^i), Nat.geomSum_eq (by decide : 2 ≤ 2)]
    simp
  rw [Fintype.sum_prod_type]
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

end
end Lamp

open scoped BigOperators
noncomputable section
namespace TwinSpec
variable {V J : Type} [AddCommGroup V] [Fintype V] [Fintype J]

def E (f : V → ℝ) (a : V) := ∑ x, (f (x + a) - f x)^2

def Eig (f : V → ℝ) (a : V) : Prop :=
  ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ ∀ x, f (x + a) = r * f x

def splitF (a : V) (r : ℝ) (f : V → ℝ) (x : V) := (f x + r * f (x + a)) / 2

lemma split_energy (f : V → ℝ) (a b : V) :
    E (splitF a 1 f) b + E (splitF a (-1) f) b = E f b := by
  let u := fun x => (f (x + b) - f x)^2
  have ht : ∑ x, u (x + a) = ∑ x, u x := Equiv.sum_comp (Equiv.addRight a) u
  calc
    _ = ∑ x, (u x + u (x + a)) / 2 := by
      unfold E
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [u, splitF]
      rw [add_right_comm x b a]
      ring
    _ = E f b := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, ht]
      change (E f b + E f b) / 2 = E f b
      ring

omit [Fintype V] in
lemma split_eig (hv : ∀ x : V, x + x = 0) {f : V → ℝ} {a b : V}
    (r : ℝ) (hr : r = 1 ∨ r = -1) (hb : b = a ∨ Eig f b) : Eig (splitF a r f) b := by
  rcases hb with rfl | ⟨s, hs, hs'⟩
  · refine ⟨r, hr, fun x => ?_⟩
    unfold splitF
    rw [add_assoc, hv, add_zero]
    rcases hr with rfl | rfl <;> ring
  · refine ⟨s, hs, fun x => ?_⟩
    unfold splitF
    rw [add_right_comm x b a, hs' (x+a), hs' x]
    ring

lemma eigen_bound (g : J → V) (D : ℝ)
    (hc : ∀ c : V → ℝ, (∀ x y, c (x + y) = c x * c y) → (∃ x, c x = -1) →
      D ≤ ∑ j, if c (g j) = -1 then (1:ℝ) else 0)
    (f : V → ℝ) (h : V) (hf : ∀ a, Eig f a) :
    D * E f h ≤ ∑ j, E f (g j) := by
  by_cases hzero : ∀ x, f x = 0
  · simp [E, hzero]
  push Not at hzero
  obtain ⟨x, hx⟩ := hzero
  unfold Eig at hf
  choose c hc' hcf using hf
  rcases hc' h with hp | hn
  · have h0 : E f h = 0 := by simp [E, hcf h, hp]
    rw [h0, mul_zero]
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmul : ∀ a b, c (a + b) = c a * c b := by
    intro a b
    apply mul_right_cancel₀ hx
    rw [← hcf, ← add_assoc, hcf b, hcf a]
    ring
  refine (mul_le_mul_of_nonneg_right (hc c hmul ⟨h, hn⟩)
    (show 0 ≤ E f h from Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with hj
  · rw [one_mul]
    unfold E
    exact le_of_eq (Finset.sum_congr rfl fun y _ => by rw [hcf h, hcf (g j), hj, hn])
  · rw [zero_mul]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma bound (hv : ∀ x : V, x + x = 0) (g : J → V) (D : ℝ)
    (hc : ∀ c : V → ℝ, (∀ x y, c (x + y) = c x * c y) → (∃ x, c x = -1) →
      D ≤ ∑ j, if c (g j) = -1 then (1:ℝ) else 0)
    (h : V) (t : Finset V) (f : V → ℝ) (hf : ∀ a ∉ t, Eig f a) :
    D * E f h ≤ ∑ j, E f (g j) := by
  classical
  induction t using Finset.induction_on generalizing f with
  | empty => exact eigen_bound g D hc f h fun a => hf a (by simp)
  | @insert a t _ ih =>
    have hs : ∀ r : ℝ, r = 1 ∨ r = -1 → ∀ b ∉ t, Eig (splitF a r f) b := by
      intro r hr b hb
      refine split_eig hv r hr (or_iff_not_imp_left.mpr fun hba => ?_)
      exact hf b (by simp [hb, hba])
    have H := add_le_add (ih _ (hs 1 (Or.inl rfl))) (ih _ (hs (-1) (Or.inr rfl)))
    rw [← mul_add, split_energy, ← Finset.sum_add_distrib] at H
    simpa only [split_energy] using H
end TwinSpec

theorem specBound {V J : Type} [AddCommGroup V] [Fintype V] [Fintype J]
    (hv : ∀ x : V, x + x = 0) (g : J → V) (D : ℝ)
    (hc : ∀ c : V → ℝ, (∀ x y, c (x + y) = c x * c y) → (∃ x, c x = -1) →
      D ≤ ∑ j, if c (g j) = -1 then (1:ℝ) else 0)
    (f : V → ℝ) (h : V) :
    D * (∑ x, (f (x + h) - f x)^2) ≤ ∑ j, ∑ x, (f (x + g j) - f x)^2 := by
  classical
  exact TwinSpec.bound hv g D hc h Finset.univ f (by simp)
end

open Function Finset in
lemma TwinSpec.double {I : Type} [Fintype I] [DecidableEq I]
    (P : (I → Fin 3) → Prop)
    (hP : ∀ j, P j → ∀ i, ∃ k, k ≠ j i ∧ P (update j i k))
    (b : I → Fin 3) (hb : P b) (t : Finset I) :
    ∃ s : Finset (I → Fin 3), s.card = 2 ^ t.card ∧
      ∀ j ∈ s, P j ∧ ∀ i ∉ t, j i = b i := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨{b}, by simp, by simpa using hb⟩
  | @insert i t hi ih =>
    obtain ⟨s, hcard, hs⟩ := ih
    have h : ∀ j, ∃ k, j ∈ s → k ≠ b i ∧ P (update j i k) := by
      intro j
      by_cases hj : j ∈ s
      · obtain ⟨k,hk,hk'⟩ := hP j (hs j hj).1 i
        rw [(hs j hj).2 i hi] at hk
        exact ⟨k,fun _ => ⟨hk,hk'⟩⟩
      · exact ⟨0,by simp [hj]⟩
    choose k hk using h
    let f := fun j => update j i (k j)
    have hinj : Set.InjOn f s := by
      intro j hj l hl he
      funext a
      by_cases ha : a = i
      · subst a
        exact ((hs j hj).2 i hi).trans ((hs l hl).2 i hi).symm
      · simpa [f, update_of_ne ha] using congrFun he a
    have hdis : Disjoint s (s.image f) := by
      rw [disjoint_left]
      intro j hj hj'
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hj'
      exact (hk l hl).1 (by simpa [f] using (hs (f l) hj).2 i hi)
    refine ⟨s ∪ s.image f, ?_, ?_⟩
    · rw [card_union_of_disjoint hdis, card_image_of_injOn hinj, hcard, card_insert_of_notMem hi,
        pow_succ, Nat.mul_two]
    · intro j hj
      rcases mem_union.mp hj with h1 | h2
      · exact ⟨(hs j h1).1,fun a ha => (hs j h1).2 a (fun ha' => ha (mem_insert_of_mem ha'))⟩
      · obtain ⟨l,hl,rfl⟩ := mem_image.mp h2
        refine ⟨(hk l hl).2,fun a ha => ?_⟩
        simp only [mem_insert, not_or] at ha
        exact (update_of_ne ha.1 _ _).trans ((hs l hl).2 a ha.2)

lemma TwinSpec.neighbor (q : Fin 3 → ℝ) (h : q 2 = q 0 * q 1)
    (hsg : ∀ k, q k = 1 ∨ q k = -1) (t : Fin 3) (ht : q t = -1) :
    ∃ k, k ≠ t ∧ q k = -1 := by
  fin_cases t
  · change q 0 = -1 at ht
    rcases hsg 1 with h1 | h1
    · exact ⟨2, by decide, by rw [h, ht, h1, mul_one]⟩
    · exact ⟨1, by decide, h1⟩
  · change q 1 = -1 at ht
    rcases hsg 0 with h0 | h0
    · exact ⟨2, by decide, by rw [h, h0, ht, one_mul]⟩
    · exact ⟨0, by decide, h0⟩
  · change q 2 = -1 at ht
    rcases hsg 0 with h0 | h0
    · rw [h, h0, one_mul] at ht
      exact ⟨1, by decide, ht⟩
    · exact ⟨0, by decide, h0⟩

open Function Finset in
theorem countNeg {I R : Type} [Fintype I] [DecidableEq I] [CommRing R] (a : I → R) (c : R → ℝ)
    (hc : ∀ x y, c (x+y) = c x * c y) (hc2 : ∀ x, c x = 1 ∨ c x = -1)
    (b : I → Fin 3) (hb : c (∏ i, tri a b i) = -1) :
    (2:ℝ)^Fintype.card I ≤ ∑ j : I → Fin 3, if c (∏ i, tri a j i) = -1 then (1:ℝ) else 0 := by
  classical
  let P := fun j => c (∏ i, tri a j i) = -1
  have hP : ∀ j, P j → ∀ i, ∃ k, k ≠ j i ∧ P (update j i k) := by
    intro j hj i
    let q := fun k => c (∏ l, tri a (update j i k) l)
    have he : ∀ k, q k = c (tri a (update j i k) i * ∏ l ∈ univ.erase i, tri a j l) := by
      intro k
      dsimp [q]
      rw [← mul_prod_erase _ _ (mem_univ i)]
      congr 2
      refine prod_congr rfl fun l hl => ?_
      simp [tri, update_of_ne (mem_erase.mp hl).1]
    have hh : q 2 = q 0 * q 1 := by
      simp only [he, tri, update_self]
      norm_num [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, add_mul, hc]
    exact TwinSpec.neighbor q hh (fun _ => hc2 _) (j i) (by simpa [q, P] using hj)
  obtain ⟨s,hs,hs'⟩ := TwinSpec.double P hP b hb univ
  let _ : DecidablePred P := fun j => inferInstanceAs (Decidable (c (∏ i, tri a j i) = -1))
  have hsub : s ⊆ univ.filter P := fun j hj => mem_filter.mpr ⟨mem_univ _, (hs' j hj).1⟩
  have h := card_le_card hsub
  rw [hs, card_univ] at h
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hh := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_pow, Nat.cast_ofNat] at hh
  exact hh

namespace MoLp
open MeasureTheory
noncomputable section

private lemma power_le {p B u v w : ℝ} (hp : 1 ≤ p) (hB : 0 ≤ B)
    (hv : 0 ≤ v) (hvu : v ≤ u) (hw : 0 ≤ w) (hd : B * (u-v) ≤ w) :
    B * (Real.sqrt (u^p) - Real.sqrt (v^p))^2 ≤ p * (u^p + w^p) := by
  have hp0 : 0 < p := by linarith
  have hu := hv.trans hvu
  have hsr := Real.sqrt_le_sqrt (Real.rpow_le_rpow hv hvu hp0.le)
  have hs : (Real.sqrt (u^p) - Real.sqrt (v^p))^2 ≤ u^p - v^p := by
    nlinarith [Real.sq_sqrt (Real.rpow_nonneg hu p), Real.sq_sqrt (Real.rpow_nonneg hv p),
      mul_le_mul_of_nonneg_right hsr (Real.sqrt_nonneg (v^p))]
  apply (mul_le_mul_of_nonneg_left hs hB).trans
  rcases hu.eq_or_lt with e | hu'
  · have ev := le_antisymm (hvu.trans e.ge) hv
    rw [← e, ev, sub_self, mul_zero]
    positivity
  have bern := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ v/u - 1 by linarith [div_nonneg hv hu]) hp
  rw [show 1 + (v/u - 1) = v/u by ring, Real.div_rpow hv hu] at bern
  have bd : u^p - v^p ≤ p * u^(p-1) * (u-v) := by
    rw [Real.rpow_sub_one hu'.ne']
    have h := (le_div_iff₀ (Real.rpow_pos_of_pos hu' p)).mp bern
    field_simp at h ⊢
    nlinarith
  let m := max u w
  have hm : 0 ≤ m := hu.trans (le_max_left _ _)
  calc
    _ ≤ B * (p * u^(p-1) * (u-v)) := mul_le_mul_of_nonneg_left bd hB
    _ = p * (u^(p-1) * (B * (u-v))) := by ring
    _ ≤ p * (m^(p-1) * m) := by
      apply mul_le_mul_of_nonneg_left _ hp0.le
      exact mul_le_mul (Real.rpow_le_rpow hu (le_max_left ..) (sub_nonneg.mpr hp))
        (hd.trans (le_max_right ..)) (mul_nonneg hB (sub_nonneg.mpr hvu)) (by positivity)
    _ = p * m^p := by
      rw [← Real.rpow_add_one' hm (by simpa using hp0.ne'), sub_add_cancel]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hp0.le
      rcases max_choice u w with h|h <;> dsimp [m] <;> rw [h] <;>
        linarith [Real.rpow_nonneg hw p, Real.rpow_nonneg hu p]

private def aux (p x : ℝ) := Real.sqrt ((max x 0)^p)

private lemma aux_neg {p : ℝ} (hp : 1 ≤ p) (x : ℝ) :
    (aux p (-x) - aux p x)^2 = |x|^p := by
  have hp0 : p ≠ 0 := by linarith
  unfold aux
  rcases le_total 0 x with h|h
  · rw [max_eq_right (neg_nonpos.mpr h), max_eq_left h, Real.zero_rpow hp0,
      Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt (Real.rpow_nonneg h _), abs_of_nonneg h]
  · rw [max_eq_left (neg_nonneg.mpr h), max_eq_right h, Real.zero_rpow hp0,
      Real.sqrt_zero, sub_zero, Real.sq_sqrt (Real.rpow_nonneg (neg_nonneg.mpr h) _),
      abs_of_nonpos h]

private lemma aux_le {p B a b : ℝ} (hp : 1 ≤ p) (hB : 0 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x y : ℝ) (hd : |x-y| ≤ a+b) :
    B * (aux p x - aux p y)^2 ≤
      p * (|x|^p + |y|^p) + p * (2*B)^p * (a^p + b^p) := by
  have hp0 : 0 < p := by linarith
  wlog h : y ≤ x generalizing x y
  · rw [sub_sq_comm, add_comm (|x|^p)]
    exact this y x (by rwa [abs_sub_comm]) (le_of_not_ge h)
  let w := 2*B*max a b
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hd' : B * (max x 0 - max y 0) ≤ w := by
    have h1 : max x 0 - max y 0 ≤ 2*max a b := by
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hd
      apply sub_le_iff_le_add.mpr
      exact max_le (by linarith [le_max_left a b, le_max_right a b, le_max_left y 0])
        (by linarith [le_max_left a b, le_max_right y 0])
    calc
      _ ≤ B * (2*max a b) := mul_le_mul_of_nonneg_left h1 hB
      _ = w := by dsimp [w]; ring
  apply (power_le hp hB (le_max_right y 0) (max_le_max h le_rfl) hw hd').trans
  rw [mul_add]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow (le_max_right x 0) (max_le (le_abs_self x) (abs_nonneg x)) hp0.le).trans
        (le_add_of_nonneg_right (by positivity))) hp0.le
  · dsimp [w]
    rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc p]
    apply mul_le_mul_of_nonneg_left _ hp0.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases max_choice a b with h'|h' <;> rw [h'] <;>
      linarith [Real.rpow_nonneg ha p, Real.rpow_nonneg hb p]

private lemma scalar {V J : Type} [AddCommGroup V] [Fintype V] [Fintype J]
    (p : ℝ) (hp : 1 ≤ p) (hv : ∀ x : V, x + x = 0) (g : J → V)
    (D : ℝ) (hD : 0 < D) (hDJ : D ≤ Fintype.card J)
    (hs : ∀ (f : V → ℝ) (h : V), D * (∑ x, (f (x + h) - f x)^2) ≤
      ∑ j, ∑ x, (f (x + g j) - f x)^2) (f : V → ℝ) (h : V) :
    (D / Fintype.card J) ^ p * (∑ x, |f (x + h) - f x| ^ p) ≤
    (8*p)^p / Fintype.card J * ∑ j, ∑ x, |f (x + g j) - f x| ^ p := by
  let N := (Fintype.card J : ℝ)
  have hN : 0 < N := hD.trans_le hDJ
  have hp0 : 0 < p := by linarith
  let B := 4*p*N/D
  have hB : 0 < B := by dsimp [B]; positivity
  let A := fun k x : V ↦ |f (x+k) - f x| ^ p
  let S := fun k : V ↦ ∑ x, A k x
  let F := fun x : V ↦ aux p (f (x+h) - f x)
  have eh : (∑ x, (F (x+h) - F x)^2) = S h := by
    apply Finset.sum_congr rfl
    intro x _
    dsimp [F, A]
    rw [add_assoc, hv, add_zero, ← neg_sub (f (x+h)) (f x), aux_neg hp]
  have shift (k b : V) : ∑ x, A k (x+b) = S k :=
    Equiv.sum_comp (Equiv.addRight b) (A k)
  have est (k : V) : B * (∑ x, (F (x+k) - F x)^2) ≤
      p * (S h + S h) + p * (2*B)^p * (S k + S k) := by
    calc
      _ ≤ ∑ x, (p * (A h (x+k) + A h x) + p * (2*B)^p * (A k (x+h) + A k x)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro x _
        apply aux_le hp hB.le (abs_nonneg _) (abs_nonneg _)
        rw [show x + k + h = x + h + k by ac_rfl, sub_sub_sub_comm]
        exact abs_sub _ _
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_add_distrib, Finset.sum_add_distrib, shift, shift]
  have H := mul_le_mul_of_nonneg_left (hs F h) hB.le
  rw [eh, ← mul_assoc, show B*D = 4*p*N by dsimp [B]; field_simp, Finset.mul_sum _ _ B] at H
  have H' := H.trans (Finset.sum_le_sum (s := Finset.univ) (fun j _ => est (g j)))
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib] at H'
  change 4*p*N * S h ≤ N * _ + p * (2*B)^p * ((∑ j, S (g j)) + (∑ j, S (g j))) at H'
  have H'' : N * S h ≤ (2*B)^p * (∑ j, S (g j)) := by
    apply le_of_mul_le_mul_left _ hp0
    linarith
  change (D/N)^p * S h ≤ (8*p)^p / N * (∑ j, S (g j))
  rw [div_mul_eq_mul_div, le_div_iff₀ hN, mul_assoc, mul_comm (S h)]
  apply (mul_le_mul_of_nonneg_left H'' (Real.rpow_nonneg (div_nonneg hD.le hN.le) p)).trans
  rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
    show D/N * (2*B) = 8*p by dsimp [B]; field_simp; ring]

end
end MoLp

open MeasureTheory in
theorem lpBound (p : ℝ) (hp : 1 ≤ p)
    {V J : Type} [AddCommGroup V] [Fintype V] [Fintype J]
    (hv : ∀ x : V, x + x = 0) (g : J → V) (D : ℝ) (hD : 0 < D)
    (hDJ : D ≤ Fintype.card J)
    (hs : ∀ (f : V → ℝ) (h : V), D * (∑ x, (f (x + h) - f x)^2) ≤
      ∑ j, ∑ x, (f (x + g j) - f x)^2)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : V → Lp ℝ (ENNReal.ofReal p) μ) (h : V) :
    (D / Fintype.card J) ^ p * (∑ x, ‖f (x + h) - f x‖ ^ p) ≤
      (8*p)^p / Fintype.card J * ∑ j, ∑ x, ‖f (x + g j) - f x‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have h0 : ENNReal.ofReal p ≠ 0 := by positivity
  let A := fun k x : V ↦ fun ω : Ω ↦ |f (x+k) ω - f x ω| ^ p
  have hmem (k x : V) : MemLp (⇑(f (x+k)) - ⇑(f x)) (ENNReal.ofReal p) μ :=
    (Lp.memLp (f (x+k) - f x)).ae_eq (Lp.coeFn_sub _ _)
  have hi (k x : V) : Integrable (A k x) μ := by
    simpa only [A, ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs, Pi.sub_apply]
      using (hmem k x).integrable_norm_rpow h0 ENNReal.ofReal_ne_top
  have he (k x : V) : ∫ ω, A k x ω ∂μ = ‖f (x+k) - f x‖ ^ p := by
    rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub _ _), toReal_eLpNorm (hmem k x).1,
      lpNorm_eq_integral_norm_rpow_toReal h0 ENNReal.ofReal_ne_top (hmem k x).1,
      ENNReal.toReal_ofReal hp0.le, Real.rpow_inv_rpow _ hp0.ne']
    · simp only [A, Real.norm_eq_abs, Pi.sub_apply]
    · exact integral_nonneg (fun _ => by positivity)
  let S := fun k : V ↦ fun ω : Ω ↦ ∑ x, A k x ω
  have hiS (k : V) : Integrable (S k) μ :=
    integrable_finsetSum Finset.univ (fun x _ ↦ hi k x)
  have heS (k : V) : ∫ ω, S k ω ∂μ = ∑ x, ‖f (x+k) - f x‖ ^ p := by
    dsimp [S]
    rw [integral_finsetSum Finset.univ (fun x _ ↦ hi k x)]
    exact Finset.sum_congr rfl (fun x _ ↦ he k x)
  have H := integral_mono ((hiS h).const_mul ((D / Fintype.card J) ^ p))
    ((integrable_finsetSum Finset.univ (fun j _ ↦ hiS (g j))).const_mul ((8*p)^p / Fintype.card J))
    (fun ω ↦ MoLp.scalar p hp hv g D hD hDJ hs (fun x ↦ f x ω) h)
  rw [integral_const_mul, integral_const_mul, heS,
    integral_finsetSum Finset.univ (fun j _ ↦ hiS (g j))] at H
  simpa only [heS] using H

open MeasureTheory in
theorem lpBoundRatio (p : ℝ) (hp : 1 ≤ p)
    {V J : Type} [AddCommGroup V] [Fintype V] [Fintype J]
    (hv : ∀ x : V, x + x = 0) (g : J → V) (D : ℝ) (hD : 0 < D)
    (hDJ : D ≤ Fintype.card J)
    (hs : ∀ (f : V → ℝ) (h : V), D * (∑ x, (f (x + h) - f x)^2) ≤
      ∑ j, ∑ x, (f (x + g j) - f x)^2)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : V → Lp ℝ (ENNReal.ofReal p) μ)
    (h : V) (l u : ℝ) (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hlo : ∀ x, l ≤ ‖f (x+h) - f x‖) (hup : ∀ j x, ‖f (x+g j) - f x‖ ≤ u) :
    D / Fintype.card J * l ≤ 8*p*u := by
  have hp0 : 0 < p := by linarith
  have hN : 0 < (Fintype.card J : ℝ) := hD.trans_le hDJ
  have hV : 0 < (Fintype.card V : ℝ) := by positivity
  refine (Real.rpow_le_rpow_iff (by positivity) (by positivity) hp0).mp ?_
  apply le_of_mul_le_mul_left _ hV
  calc
    _ = (D/Fintype.card J)^p * ∑ _x : V, l^p := by
      rw [Real.mul_rpow (by positivity) hl, sum_const, card_univ, nsmul_eq_mul]; ring
    _ ≤ (D/Fintype.card J)^p * ∑ x, ‖f (x+h) - f x‖^p :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
        Real.rpow_le_rpow hl (hlo x) hp0.le) (by positivity)
    _ ≤ _ := lpBound p hp hv g D hD hDJ hs μ f h
    _ ≤ (8*p)^p / Fintype.card J * ∑ _j : J, ∑ _x : V, u^p :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => sum_le_sum fun x _ =>
        Real.rpow_le_rpow (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg) (hup j x) hp0.le) (by positivity)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [Real.mul_rpow (by positivity) hu]
      field_simp

namespace Gap
open Compression
open scoped Classical

def balls {G : Type} [Group G] (S : Finset G) : ℕ → Finset G
  | 0 => {1}
  | n+1 => (insert 1 S).biUnion fun x => (balls S n).image (x * ·)

variable {G : Type} [Group G] (S : Finset G)

lemma cards (n : ℕ) : (balls S n).card ≤ (S.card + 1)^n := by
  induction n with
  | zero => simp [balls]
  | succ n ih =>
    rw [balls, pow_succ']
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _x ∈ insert 1 S, (S.card + 1)^n :=
        sum_le_sum fun _ _ => card_image_le.trans ih
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_insert_le ..)

lemma inBalls {n : ℕ} {g : G} (hg : Ball S n g) : g ∈ balls S n := by
  obtain ⟨l, hl, rfl, hn⟩ := hg
  induction n generalizing l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this, balls]
  | succ n ih =>
    rw [balls, mem_biUnion]
    cases l with
    | nil => exact ⟨1, by simp, mem_image.mpr ⟨([] : List G).prod, ih [] (by simp) (by simp), by simp⟩⟩
    | cons x l =>
      simp only [List.length_cons] at hn
      exact ⟨x, mem_insert_of_mem (hl x (by simp)), mem_image.mpr
        ⟨l.prod, ih l (fun y hy => hl y (by simp [hy])) (by omega), rfl⟩⟩

lemma inClosure {n : ℕ} {g : G} (hg : Ball S n g) :
    g ∈ Subgroup.closure (S : Set G) := by
  obtain ⟨l, hl, rfl, _⟩ := hg
  exact Subgroup.list_prod_mem _ fun x hx => Subgroup.subset_closure (hl x hx)

lemma ztwo (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma twice {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  simpa [add_smul] using congrArg (fun a : ZMod 2 => a • x) (show (1:ZMod 2)+1=0 by decide)

end Gap

namespace Gap

variable {I R : Type} [Fintype I] [CommRing R] [Algebra (ZMod 2) R] (a : I → R)

def gen (j : I → Fin 3) := ∏ i, tri a j i

def W := Submodule.span (ZMod 2) (Set.range (gen a))

noncomputable instance wType : Fintype (W a) := by
  classical
  letI : Module.Finite (ZMod 2) (W a) :=
    Module.Finite.span_of_finite _ (Set.finite_range (gen a))
  letI : Finite (W a) := Module.finite_of_finite (ZMod 2)
  exact Fintype.ofFinite _

def step (j : I → Fin 3) : W a := ⟨gen a j, Submodule.subset_span ⟨j,rfl⟩⟩

lemma span_prop (P : R → Prop) (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ j, P (gen a j)) (x : W a) : P (x : R) := by
  refine Submodule.span_induction (p := fun y _ => P y) ?_ hz ?_ ?_ x.property
  · rintro _ ⟨j,rfl⟩
    exact hs j
  · exact fun u v _ _ => ha u v
  · intro z y _ hy
    rcases ztwo z with rfl | rfl
    · rwa [zero_smul]
    · rwa [one_smul]

lemma spec [DecidableEq I] (f : W a → ℝ) (h : W a) :
    (2:ℝ)^Fintype.card I * (∑ x, (f (x+h) - f x)^2) ≤
      ∑ j, ∑ x, (f (x + step a j) - f x)^2 := by
  refine specBound twice (step a) _ ?_ f h
  rintro c hc ⟨x,hx⟩
  have hzero : c 0 = 1 := by rw [← twice x, hc, hx]; norm_num
  let π := (W a).subtype.leftInverse
  have hre (y : W a) : π y = y :=
    LinearMap.leftInverse_apply_of_inj (W a).ker_subtype y
  let d : R → ℝ := fun y => c (π y)
  have hd (u v : R) : d (u+v) = d u * d v := by simp only [d, map_add, hc]
  have hd2 (u : R) : d u = 1 ∨ d u = -1 := by
    apply sq_eq_one_iff.mp
    rw [sq, ← hd, twice]
    simp only [d, map_zero, hzero]
  have hb : ∃ b, d (gen a b) = -1 := by
    by_contra! hne
    have hh := span_prop a (fun y => d y = 1)
      (by simp [d, hzero]) (fun u v hu hv => by rw [hd,hu,hv,one_mul])
      (fun j => (hd2 _).resolve_right (hne j)) x
    change c (π x) = 1 at hh
    rw [hre, hx] at hh
    norm_num at hh
  obtain ⟨b,hb⟩ := hb
  have H := countNeg a d hd hd2 b hb
  refine H.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  change (if c (π (step a j)) = -1 then (1 : ℝ) else 0) = _
  rw [hre]

end Gap

namespace Gap
open scoped Classical
open Compression Lamp

lemma big {I R : Type} [Fintype I] [CommRing R] [Algebra (ZMod 2) R] (a : I → R)
    (hi : LinearIndependent (ZMod 2) (fun b : I → Bool => ∏ i, if b i then a i else 1)) :
    2^(2^Fintype.card I) ≤ Fintype.card (W a) := by
  let v := fun b : I → Bool => ∏ i, if b i then a i else 1
  have hm (b : I → Bool) : v b ∈ W a := by
    refine Submodule.subset_span ⟨(fun i => if b i then 1 else 0), ?_⟩
    apply prod_congr rfl
    intro i _
    cases e : b i <;> simp [tri,e]
  let f : ((I → Bool) → ZMod 2) → W a := fun x =>
    ⟨Fintype.linearCombination (ZMod 2) v x, by
      rw [Fintype.linearCombination_apply]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hm i)⟩
  have inj : Function.Injective f := fun _ _ e =>
    linearIndependent_iff_injective_fintypeLinearCombination.mp hi (congrArg Subtype.val e)
  simpa [Fintype.card_fun, ZMod.card] using Fintype.card_le_of_injective f inj

lemma many (k : ℕ) : 2^(16^k) ≤ Fintype.card (W (a k)) := by
  simpa [Fintype.card_prod, pow_mul, show (2:ℕ)^4 = 16 by decide] using big (a k) (independent k)

abbrev H := Subgroup.closure (S : Set G)

def emb (k : ℕ) (x : W (a k)) : H :=
  ⟨tr x, span_prop (a k) (fun z => tr z ∈ H) (by rw [tr_zero]; exact H.one_mem)
    (fun z w hz hw => by rw [tr_add]; exact H.mul_mem hz hw)
    (fun j => inClosure S (short k j)) x⟩

lemma emb_inj (k : ℕ) : Function.Injective (emb k) :=
  fun _ _ e => Subtype.ext (tr_injective (congrArg Subtype.val e))

lemma diff (k : ℕ) (x y : W (a k)) :
    (emb k x : G)⁻¹ * (emb k (x+y) : G) = tr y := by
  change (tr x)⁻¹ * tr ((x : P) + (y : P)) = tr y
  rw [tr_add, inv_mul_cancel_left]

lemma infH : Infinite H := by
  refine ⟨fun hf => ?_⟩
  let _ := Fintype.ofFinite H
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (Fintype.card H) (show 1 < (16:ℕ) by decide)
  exact (not_lt.mpr ((many k).trans (Fintype.card_le_of_injective _ (emb_inj k))))
    (hk.trans (Nat.lt_two_pow_self))

lemma far (t n : ℕ) (ht : S.card + 1 < 2^(16^t)) :
    ∃ y : W (a (t+n)), ¬ Ball S (16^n) (tr y) := by
  by_contra! h
  let f : W (a (t+n)) → ↥(balls S (16^n)) :=
    fun y => ⟨tr y, inBalls S (h y)⟩
  have hf : Function.Injective f := fun _ _ e =>
    Subtype.ext (tr_injective (congrArg Subtype.val e))
  have hh := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe] at hh
  have hle := (many (t+n)).trans (hh.trans (cards S (16^n)))
  rw [pow_add, pow_mul] at hle
  exact (not_lt.mpr hle) (Nat.pow_lt_pow_left ht (by positivity))

def beta : ℝ := Real.logb 16 (81/8)

lemma betapow : (16:ℝ)^beta = 81/8 :=
  Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)

lemma growth (α c B : ℝ) (hc : 0 < c) (t : ℕ)
    (h : ∀ n : ℕ, (16/81:ℝ)^(t+n) * (c * ((16:ℝ)^α)^n) ≤ B * 2^(t+n)) :
    α ≤ beta := by
  by_contra! ha
  have hbase : 1 < (16/81:ℝ) * (16:ℝ)^α / 2 := by
    have H := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 16 by norm_num) ha
    rw [betapow] at H
    linarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (B * 2^t / ((16/81:ℝ)^t * c)) hbase
  rw [div_pow _ _ n, mul_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hn
  have H := h n
  rw [pow_add, pow_add] at H
  exact (not_lt.mpr H) (by convert hn using 1 <;> ring)

lemma bound : Bounded S beta := by
  intro p hp Ω m μ f α C c hα _ hC hc hup hlo
  have hp0 : 0 < p := by linarith
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (S.card + 1) (show 1 < (16:ℕ) by decide)
  apply growth α c (8*p*(C*17)) hc t
  intro n
  let k := t+n
  obtain ⟨y,hy⟩ := far t n (ht.trans (Nat.lt_two_pow_self))
  have low (x : W (a k)) :
      c * ((16:ℝ)^α)^n ≤ ‖f (emb k (x+y)) - f (emb k x)‖ := by
    refine le_trans ?_ (hlo (emb k x) (emb k (x+y)) (16^n) (by rw [diff]; exact hy))
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm α,
      Real.rpow_natCast_mul (by norm_num)]
    apply Real.rpow_le_rpow (by positivity) _ hα.le
    push_cast
    linarith
  have up (j) (x : W (a k)) :
      ‖f (emb k (x + step (a k) j)) - f (emb k x)‖ ≤ C * 17 * 2^k := by
    refine (hup (emb k x) (emb k (x + step (a k) j)) (16*2^k+1)
      (by rw [diff]; exact short k j)).trans ?_
    push_cast
    rw [mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ hC.le
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := k)]
  have dj : (2:ℝ)^Fintype.card (Fin 4 × Fin k) ≤
      (Fintype.card ((Fin 4 × Fin k) → Fin 3) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h := lpBoundRatio p hp twice (step (a k)) _ (by positivity) dj (spec (a k))
    μ (fun x => f (emb k x)) y _ _ (by positivity) (by positivity) low up
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, pow_mul, ← div_pow] at h
  rw [show (2/3:ℝ)^4 = 16/81 by norm_num, ← mul_assoc (8*p)] at h
  exact h

end Gap

theorem OMA.solution : type_of% @OMA.S_mo_462290.main := by
  refine ⟨Lamp.G, inferInstance, Lamp.S, Lamp.symmS, Gap.infH, Lamp.metabel,
    1 - Gap.beta, sub_pos.mpr ?_, ?_⟩
  · by_contra! hh
    have h := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 16 by norm_num) hh
    rw [Gap.betapow, Real.rpow_one] at h
    norm_num at h
  · rw [sub_sub_cancel]
    exact Gap.bound

