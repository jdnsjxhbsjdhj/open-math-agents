import OMAStatements.S_arxiv_2001_03289

/-!
# Odd tilings of the square by congruent convex polygons

Source of the question: Rao, Ren and Wang, arXiv:2001.03289, Conjecture 1.
Credit: @MattGaiser.

We put the plane in complex coordinates and identify directions that differ by
an odd-order root of unity. The signed sums of side lengths on the resulting
classes cancel separately on every tile. The key is an injectivity result for
an odd sum of rotations and reflections acting on finitely supported functions.

Collapse the directions except for the classes of 1, -1, I and -I, and apply
an arbitrary additive map to lengths. The new edge displacements close on
every tile. A sweep in generic height constructs a common vertex potential.
It gives an area identity valid even when one long edge meets several short
ones. A related count of height extrema bounds the number of sides by five.

A tile of nonzero transformed area must have a pair of nonconsecutive equal
sides. In the pentagon case the area identity forces the ratio between this
length and the intervening length to be rational. Comparing the actual edge
closure with its complex conjugate gives an impossibility in an odd cyclotomic
field. In the quadrilateral case the tile is a parallelogram, and following
parallel sides out to the square boundary finishes the proof.
-/

/-! ## Odd sums of rotations and reflections -/

namespace OddTile

open Finset Filter

variable {G : Type} [CommGroup G] {ι : Type} [Fintype ι]

lemma diag_sum (f : ι → ι → ZMod 2) (hs : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = ∑ i, f i i := by
  classical
  let h := fun p : ι × ι => if p.1 = p.2 then (0 : ZMod 2) else f p.1 p.2
  have hzero : ∑ p, h p = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · rintro ⟨i,j⟩ _
      by_cases he : i = j
      · simp [h, he]
      · simp only [h, Prod.swap_prod_mk, if_neg he, if_neg (Ne.symm he)]
        rw [hs i j, ← neg_eq_iff_add_eq_zero, ZMod.neg_eq_self_mod_two]
    · rintro ⟨i,j⟩ _ hn hc
      have he : i = j := (congrArg Prod.snd hc)
      simp [h, he] at hn
    · intros; exact mem_univ _
    · intros; exact Prod.swap_swap _
  rw [Fintype.sum_prod_type] at hzero
  calc
    _ = ∑ i, ∑ j, (h (i,j) + if i = j then f i i else 0) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      by_cases he : i = j <;> simp [he,h]
    _ = _ := by simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, hzero, zero_add]

lemma iterated_square (u : ι → G) (F : G → ZMod 2)
    (h : ∀ x, ∑ i, F (u i * x) = 0) (k : ℕ) (x : G) :
    ∑ i, F ((u i) ^ (2^k : ℕ) * x) = 0 := by
  induction k generalizing x with
  | zero => simpa using h x
  | succ k ih =>
    let q := fun i => (u i) ^ (2^k : ℕ)
    have hdiag := diag_sum (fun i j => F (q j * (q i * x))) (by
      intro i j
      rw [mul_left_comm])
    have hz : ∑ i, ∑ j, F (q j * (q i * x)) = 0 :=
      sum_eq_zero fun i _ => ih (q i * x)
    rw [hdiag] at hz
    simpa only [q, pow_succ 2 k, pow_mul, sq, mul_assoc] using hz

lemma escape (noOdd : ∀ g : G, ∀ n : ℕ, Odd n → g ^ n = 1 → g = 1)
    (g x : G) (F : G → ZMod 2) (hf : (Function.support F).Finite) :
    ∀ᶠ k : ℕ in atTop, F (g ^ (2^k : ℕ) * x) ≠ 0 → g ^ (2^k : ℕ) = 1 := by
  by_cases ht : IsOfFinOrder g
  · obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
    obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    rw [pow_mul] at he
    have he' := noOdd _ _ hm he
    filter_upwards [eventually_ge_atTop k] with a ha _
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [pow_add, pow_mul, he', one_pow]
  · have hnj : Function.Injective (fun k : ℕ => g ^ (2^k : ℕ) * x) := by
      intro a b h
      have he : (2:ℕ)^a = 2^b :=
        (pow_inj_iff_of_orderOf_eq_zero (orderOf_eq_zero_iff.mpr ht)).mp (mul_right_cancel h)
      exact (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective he
    obtain ⟨m,hm⟩ := (hf.preimage hnj.injOn).bddAbove
    filter_upwards [eventually_gt_atTop m] with k hk h
    exact (hk.not_ge (hm (show k ∈ (fun l : ℕ => g ^ (2^l : ℕ) * x) ⁻¹' Function.support F from h))).elim

def move (a : G) (b : Bool) (x : G) := if b then a / x else a * x

def undo (a : G) (b : Bool) (x : G) := if b then a / x else x / a

lemma odd_cancel_mod (noOdd : ∀ g : G, ∀ n : ℕ, Odd n → g ^ n = 1 → g = 1)
    (a : ι → G) (b : ι → Bool) (hc : Odd (Fintype.card ι))
    (F : G → ZMod 2) (hf : (Function.support F).Finite)
    (h : ∀ x, ∑ i, F (move (a i) (b i) x) = 0) (x : G) : F x = 0 := by
  classical
  let p := fun i j => if b i = b j then a i / a j else 1
  have hp : ∀ y, ∑ i, ∑ j, F (p i j * y) = 0 := by
    intro y
    let q := fun i j => F (move (a i) (b i) (undo (a j) (b j) y))
    have hq : ∑ i, ∑ j, q i j = 0 := by
      rw [sum_comm]
      exact sum_eq_zero fun j _ => h _
    have hs : ∀ i j, F (p i j * y) + q i j = F (p j i * y) + q j i := by
      intro i j
      by_cases e : b i = b j
      · have hz : ∀ i j, b i = b j → F (p i j * y) + q i j = 0 := by
          intro i j e
          have hmove : move (a i) (b i) (undo (a j) (b j) y) = a i / a j * y := by
            simp only [move, undo, e]
            split <;> simp [div_eq_mul_inv, mul_comm, mul_left_comm]
          simp only [p, if_pos e, q, hmove]
          rw [← neg_eq_iff_add_eq_zero, ZMod.neg_eq_self_mod_two]
        rw [hz i j e, hz j i e.symm]
      · have hmove : move (a i) (b i) (undo (a j) (b j) y) =
            move (a j) (b j) (undo (a i) (b i) y) := by
          cases hi : b i <;> cases hj : b j <;> simp [hi,hj] at e
          all_goals simp [move,undo,div_eq_mul_inv,mul_left_comm]
        simp only [p, if_neg e, if_neg (Ne.symm e), q, hmove]
    have hd := diag_sum (fun i j => F (p i j * y) + q i j) hs
    simp only [sum_add_distrib, hq, add_zero] at hd
    rw [hd, ← sum_add_distrib]
    apply sum_eq_zero
    intro i _
    have ht : move (a i) (b i) (undo (a i) (b i) y) = y := by
      simp only [move,undo]
      split <;> simp [div_eq_mul_inv, mul_left_comm]
    simp only [p, if_true, div_self', one_mul, q, ht]
    rw [← neg_eq_iff_add_eq_zero, ZMod.neg_eq_self_mod_two]
  have hpow := iterated_square (fun ij : ι × ι => p ij.1 ij.2) F
    (by intro y; rw [Fintype.sum_prod_type]; exact hp y)
  have hex : ∀ᶠ k : ℕ in atTop, ∀ i j, F (p i j ^ (2^k : ℕ) * x) ≠ 0 →
      p i j ^ (2^k : ℕ) = 1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    exact escape noOdd _ x F hf
  obtain ⟨k,hk⟩ := hex.exists
  have hz := hpow k x
  rw [Fintype.sum_prod_type] at hz
  have symm : ∀ i j, F (p i j ^ (2^k : ℕ) * x) = F (p j i ^ (2^k : ℕ) * x) := by
    intro i j
    have e : p j i = (p i j)⁻¹ := by
      by_cases e : b i = b j <;> simp [p,e,eq_comm]
    by_cases eq : p i j ^ (2^k : ℕ) = 1
    · rw [e, inv_pow, eq, inv_one]
    have ne : p j i ^ (2^k : ℕ) ≠ 1 := by rw [e, inv_pow]; simpa
    rw [not_ne_iff.mp (mt (hk i j) eq), not_ne_iff.mp (mt (hk j i) ne)]
  rw [diag_sum _ symm] at hz
  obtain ⟨m,hm⟩ := hc
  have he : (Fintype.card ι : ZMod 2) = 1 := by
    rw [hm]; push_cast; simp [show (2 : ZMod 2) = 0 by decide]
  simpa [p, he] using hz

lemma odd_cancel (noOdd : ∀ g : G, ∀ n : ℕ, Odd n → g ^ n = 1 → g = 1)
    (a : ι → G) (b s : ι → Bool) (hc : Odd (Fintype.card ι))
    (F : G → ℝ) (hf : (Function.support F).Finite)
    (h : ∀ x, ∑ i, (if s i then F (move (a i) (b i) x) else -F (move (a i) (b i) x)) = 0)
    (x : G) : F x = 0 := by
  classical
  let M := Submodule.span ℤ (Set.range F)
  have hfin : (Set.range F).Finite := by
    refine ((hf.image F).insert 0).subset ?_
    rintro _ ⟨y,rfl⟩
    by_cases hy : F y = 0
    · exact Or.inl hy
    · exact Or.inr ⟨y,hy,rfl⟩
  have : Module.Finite ℤ M := Module.Finite.iff_fg.mpr
    (Submodule.fg_def.mpr ⟨Set.range F,hfin,rfl⟩)
  let f : G → M := fun t => ⟨F t,Submodule.subset_span (Set.mem_range_self t)⟩
  have hf' : ∀ t, F t = 0 → f t = 0 := fun t ht => Subtype.ext ht
  have hm : ∀ y, ∑ i, (if s i then f (move (a i) (b i) y) else -f (move (a i) (b i) y)) = 0 := by
    intro y
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simpa only [apply_ite Subtype.val, Submodule.coe_neg, Submodule.coe_zero, f] using h y
  let B := Module.Free.chooseBasis ℤ M
  have he : ∀ j, ∀ t, ((B.coord j (f t) : ℤ) : ZMod 2) = 0 := by
    intro j
    refine odd_cancel_mod noOdd a b hc (fun t => (B.coord j (f t) : ZMod 2)) ?_ ?_
    · refine hf.subset ?_
      intro t ht
      change (B.coord j (f t) : ZMod 2) ≠ 0 at ht
      exact fun hh => ht (by rw [hf' t hh, map_zero, Int.cast_zero])
    · intro y
      have hz := congrArg (fun z : M => (B.coord j z : ZMod 2)) (hm y)
      simpa only [map_sum, map_zero, apply_ite (B.coord j), map_neg, Int.cast_sum, Int.cast_zero,
        Int.cast_ite, Int.cast_neg, ZMod.neg_eq_self_mod_two, ite_self] using hz
  have hh : f x = 0 := by
    apply B.repr.injective
    rw [map_zero]
    ext j
    have hall : ∀ z : M, (B.coord j z : ZMod 2) = 0 := by
      intro z
      induction z with
      | mk v hv =>
        induction hv using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨t,rfl⟩ := hw
          exact he j t
        | zero => exact (by rw [show (⟨(0:ℝ),_⟩ : M) = 0 from rfl, map_zero, Int.cast_zero])
        | add v w hv hw iv iw =>
          change (B.coord j ((⟨v,hv⟩ : M) + ⟨w,hw⟩) : ZMod 2) = 0
          rw [map_add,Int.cast_add,iv,iw,add_zero]
        | smul z v hv iv =>
          change (B.coord j (z • (⟨v,hv⟩ : M)) : ZMod 2) = 0
          rw [map_smul, smul_eq_mul, Int.cast_mul,iv,mul_zero]
    have hc' := hall (B j)
    have ho : (1 : ZMod 2) = 0 := by simp at hc'
    exact (one_ne_zero ho).elim
  exact congrArg Subtype.val hh

end OddTile

/-! ## The odd cyclotomic field obstruction -/

namespace OddTile

open Complex Polynomial IntermediateField
open scoped ComplexConjugate

def IsOddRoot (x : ℂ) : Prop := ∃ n : ℕ, Odd n ∧ x ^ n = 1

lemma IsOddRoot.ne {x : ℂ} (h : IsOddRoot x) : x ≠ 0 := by
  obtain ⟨n,ho,h⟩ := h
  rintro rfl
  rw [zero_pow ho.pos.ne'] at h
  exact zero_ne_one h

lemma IsOddRoot.norm {x : ℂ} (h : IsOddRoot x) : ‖x‖ = 1 := by
  obtain ⟨_,ho,h⟩ := h
  exact Complex.norm_eq_one_of_pow_eq_one h ho.pos.ne'

lemma IsOddRoot.star {x : ℂ} (h : IsOddRoot x) : conj x = x⁻¹ :=
  (Complex.inv_eq_conj h.norm).symm

lemma IsOddRoot.mul {x y : ℂ} (h : IsOddRoot x) (k : IsOddRoot y) : IsOddRoot (x*y) := by
  obtain ⟨n,hn,hx⟩ := h
  obtain ⟨m,hm,hy⟩ := k
  exact ⟨n*m,hn.mul hm,by rw [mul_pow, pow_mul,hx,one_pow,mul_comm n m,pow_mul,hy,one_pow,one_mul]⟩

lemma IsOddRoot.inv {x : ℂ} (h : IsOddRoot x) : IsOddRoot x⁻¹ := by
  obtain ⟨n,hn,hx⟩ := h
  exact ⟨n,hn,by rw [inv_pow,hx,inv_one]⟩

lemma IsOddRoot.not_neg_one {x : ℂ} (h : IsOddRoot x) : x ≠ -1 := by
  obtain ⟨n,hn,hx⟩ := h
  rintro rfl
  rw [hn.neg_one_pow] at hx
  norm_num at hx

lemma cyclo_dim {x : ℂ} {n : ℕ} [NeZero n] (h : IsPrimitiveRoot x n) :
    Module.finrank ℚ ℚ⟮x⟯ = n.totient := by
  rw [adjoin.finrank ((h.isIntegral (NeZero.pos n)).tower_top (A := ℚ)),
    ← h.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat (NeZero.pos n)),
    natDegree_cyclotomic]

lemma odd_field (n : ℕ) (ho : Odd n) :
    ∃ K : IntermediateField ℚ ℂ, I ∉ K ∧ ∀ x : ℂ, x ^ n = 1 → x ∈ K := by
  have : NeZero n := ⟨ho.pos.ne'⟩
  obtain ⟨t,ht⟩ : ∃ t : ℂ, IsPrimitiveRoot t n := ⟨_,isPrimitiveRoot_exp n ho.pos.ne'⟩
  refine ⟨ℚ⟮t⟯,?_,?_⟩
  · intro hi
    have hc : Nat.Coprime 4 n := (Nat.coprime_two_left.mpr ho).pow_left 2
    have hprim : IsPrimitiveRoot (I*t) (4*n) := by
      have he : orderOf (I*t) = 4*n := by
        rw [isPrimitiveRoot_I.eq_orderOf, ht.eq_orderOf] at hc ⊢
        exact (Commute.all I t).orderOf_mul_eq_mul_orderOf_of_coprime hc
      rw [← he]
      exact IsPrimitiveRoot.orderOf _
    have : FiniteDimensional ℚ ℚ⟮t⟯ :=
      adjoin.finiteDimensional ((ht.isIntegral ho.pos).tower_top (A := ℚ))
    have hle : ℚ⟮I*t⟯ ≤ ℚ⟮t⟯ :=
      adjoin_simple_le_iff.mpr (mul_mem hi (mem_adjoin_simple_self ℚ t))
    have hdim := IntermediateField.finrank_le_of_le_right hle
    rw [cyclo_dim hprim, cyclo_dim ht, Nat.totient_mul hc, show Nat.totient 4 = 2 by decide] at hdim
    have := Nat.totient_pos.mpr ho.pos
    omega
  · intro x hx
    obtain ⟨k,_,rfl⟩ := ht.eq_pow_of_pow_eq_one hx
    exact pow_mem (mem_adjoin_simple_self _ _) _

lemma odd_field_four {u v w z : ℂ} (hu : IsOddRoot u) (hv : IsOddRoot v)
    (hw : IsOddRoot w) (hz : IsOddRoot z) :
    ∃ K : IntermediateField ℚ ℂ, I ∉ K ∧ u ∈ K ∧ v ∈ K ∧ w ∈ K ∧ z ∈ K := by
  obtain ⟨a,ha,hu⟩ := hu
  obtain ⟨b,hb,hv⟩ := hv
  obtain ⟨c,hc,hw⟩ := hw
  obtain ⟨d,hd,hz⟩ := hz
  obtain ⟨K,hK,hh⟩ := odd_field _ ((ha.mul hb).mul (hc.mul hd))
  refine ⟨K,hK,hh _ ?_,hh _ ?_,hh _ ?_,hh _ ?_⟩
  · rw [pow_mul, pow_mul u a,hu,one_pow,one_pow]
  · rw [pow_mul,mul_comm a b,pow_mul v b,hv,one_pow,one_pow]
  · rw [mul_comm (a*b),pow_mul,pow_mul w c,hw,one_pow,one_pow]
  · rw [mul_comm (a*b),pow_mul,mul_comm c d,pow_mul z d,hz,one_pow,one_pow]

lemma split_I {K : IntermediateField ℚ ℂ} (hK : I ∉ K) {a b : ℂ}
    (ha : a ∈ K) (hb : b ∈ K) (he : a + I*b = 0) : a = 0 ∧ b = 0 := by
  by_cases h : b = 0
  · simp_all
  have : I = -a / b := (eq_div_iff h).mpr (by linear_combination he)
  exact (hK (this ▸ div_mem (neg_mem ha) hb : I ∈ K)).elim

set_option maxHeartbeats 1000000 in
lemma pentagon_impossible {u v w z : ℂ} (hu : IsOddRoot u) (hv : IsOddRoot v)
    (hw : IsOddRoot w) (hz : IsOddRoot z) (hd : z ≠ w)
    {q : ℚ} {r : ℝ} (hq : q ≠ 0) (hr : r ≠ 0) (hc : (q:ℝ) ≠ r)
    (he : 1-u + I*(q:ℂ)*(v-z) + I*(r:ℂ)*(z-w) = 0) : False := by
  have nu := hu.ne
  have nv := hv.ne
  have nw := hw.ne
  have nz := hz.ne
  have eq := congrArg (starRingEnd ℂ) he
  simp only [map_add,map_mul,map_sub,map_one,map_zero,conj_I,map_ratCast,conj_ofReal,
    hu.star,hv.star,hw.star,hz.star] at eq
  have elim : (1+z*w/u)*(1-u) + I*((q:ℂ)*(1-w/v)*(v-z)) = 0 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (norm := (field_simp; ring)) he - z*w*eq
  obtain ⟨K,hK,h1,h2,h3,h4⟩ := odd_field_four hu hv hw hz
  have hqK : (q:ℂ) ∈ K := by simp
  obtain ⟨ea,eb⟩ := split_I hK (mul_mem (add_mem (one_mem K) (div_mem (mul_mem h4 h3) h1))
    (sub_mem (one_mem K) h1)) (mul_mem (mul_mem hqK (sub_mem (one_mem K) (div_mem h3 h2)))
      (sub_mem h2 h4)) elim
  have hn : 1 + z*w/u ≠ 0 := by
    rw [div_eq_mul_inv,add_comm]
    exact fun e => (((hz.mul hw).mul hu.inv).not_neg_one (eq_neg_of_add_eq_zero_left e))
  have eu := sub_eq_zero.mp ((mul_eq_zero.mp ea).resolve_left hn)
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  have hc' : (q:ℂ) ≠ (r:ℂ) := by exact_mod_cast hc
  rw [← eu] at he
  rcases mul_eq_zero.mp eb with e|e
  · have e' := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hq')
    have ev : v = w := by simpa using (eq_div_iff nv).mp e'
    rw [ev] at he
    apply (mul_ne_zero (mul_ne_zero I_ne_zero (sub_ne_zero.mpr hc')) (sub_ne_zero.mpr hd))
    linear_combination -he
  · rw [e, mul_zero,sub_self,add_zero,zero_add] at he
    exact (mul_ne_zero (mul_ne_zero I_ne_zero hr') (sub_ne_zero.mpr hd)) he

end OddTile

/-! ## Directions modulo odd-order roots of unity -/

noncomputable section
namespace OddTile
open Complex Finset
open scoped Classical ComplexConjugate

def odds : Subgroup ℂˣ where
  carrier := {x | IsOddRoot x.val}
  one_mem' := ⟨1,by decide,pow_one 1⟩
  mul_mem' := fun {_ _} h g => IsOddRoot.mul h g
  inv_mem' := fun {x} hx => by
    change IsOddRoot (↑x⁻¹ : ℂ)
    rw [Units.val_inv_eq_inv_val]
    exact IsOddRoot.inv hx

def G := ℂˣ ⧸ odds
instance : CommGroup G := inferInstanceAs (CommGroup (ℂˣ ⧸ odds))

def qmk : ℂˣ →* G := QuotientGroup.mk' odds
lemma qeq (x : ℂˣ) : qmk x = 1 ↔ x ∈ odds := QuotientGroup.eq_one_iff (N := odds) x
def key (x : ℂ) : G := if hx : x = 0 then 1 else qmk (Units.mk0 x hx)

def m : G := key (-1)
def j : G := key I

lemma noOdd (g : G) (n : ℕ) (ho : Odd n) (he : g^n = 1) : g = 1 := by
  have hh : Function.Surjective qmk := QuotientGroup.mk'_surjective odds
  obtain ⟨x,rfl⟩ := hh g
  rw [← map_pow,qeq] at he
  obtain ⟨k,hk,h⟩ := (show IsOddRoot ((x^n : ℂˣ) : ℂ) from he)
  rw [qeq]
  exact ⟨n*k,ho.mul hk,by rw [pow_mul,← Units.val_pow_eq_pow_val];exact h⟩

lemma key_mul {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : key (x*y) = key x * key y := by
  rw [key,dif_neg (mul_ne_zero hx hy),key,dif_neg hx,key,dif_neg hy,← map_mul]
  exact congrArg (qmk) (Units.ext rfl)

lemma key_one_iff {x : ℂ} (hx : x ≠ 0) : key x = 1 ↔ IsOddRoot x := by
  rw [key,dif_neg hx,qeq]
  rfl

@[simp] lemma key_one : key 1 = 1 := (key_one_iff one_ne_zero).mpr ⟨1,by decide,pow_one 1⟩

lemma key_inv {x : ℂ} (hx : x ≠ 0) : key x⁻¹ = (key x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← key_mul (inv_ne_zero hx) hx,inv_mul_cancel₀ hx,key_one]

lemma key_neg {x : ℂ} (hx : x ≠ 0) : key (-x) = m * key x := by
  rw [← neg_one_mul x, key_mul (by norm_num) hx];rfl

lemma key_conj {x : ℂ} (hx : ‖x‖ = 1) : key (conj x) = (key x)⁻¹ := by
  rw [← Complex.inv_eq_conj hx,key_inv (norm_ne_zero_iff.mp (hx ▸ one_ne_zero))]

lemma key_eq {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    key x = key y ↔ IsOddRoot (x/y) := by
  rw [← key_one_iff (div_ne_zero hx hy),div_eq_mul_inv,key_mul hx (inv_ne_zero hy),key_inv hy,
    ← div_eq_mul_inv,div_eq_one]

lemma m_ne : m ≠ 1 := fun h => IsOddRoot.not_neg_one
  ((key_one_iff (by norm_num : (-1:ℂ) ≠ 0)).mp h) rfl

@[simp] lemma mm : m*m = 1 := by
  rw [m,← key_mul (by norm_num) (by norm_num)]; simp

@[simp] lemma mmx (x : G) : m*(m*x) = x := by rw [← mul_assoc,mm,one_mul]

@[simp] lemma m_inv : m⁻¹ = m := inv_eq_of_mul_eq_one_right mm

@[simp] lemma jj : j*j = m := by
  rw [j, ← key_mul I_ne_zero I_ne_zero,I_mul_I];rfl

lemma j_ne : j ≠ 1 := fun h => m_ne (by rw [← jj,h,one_mul])
lemma j_nm : j ≠ m := fun h => m_ne (by rw [← jj,h,mm])
lemma j_inv : j⁻¹ = m*j := inv_eq_of_mul_eq_one_right (by rw [mul_left_comm,jj,mm])

def valAt (x y : G) : ℝ :=
  (if y = x then 1 else 0) - (if y = m*x then 1 else 0)

lemma mx_eq (x y : G) : m*x = y ↔ x = m*y := by
  constructor
  · intro he; rw [← he,mmx]
  · intro he; rw [he,mmx]

lemma mx_ne (x : G) : m*x ≠ x := fun h => m_ne (mul_right_cancel (h.trans (one_mul x).symm))

lemma valAt_neg (x y : G) : valAt x (m*y) = -valAt x y := by
  unfold valAt
  simp only [mx_eq y x,mul_right_inj,neg_sub]

lemma valAt_left (x y : G) : valAt (m*x) y = -valAt x y := by
  unfold valAt
  rw [mmx,neg_sub]

@[simp] lemma valAt_self (x : G) : valAt x x = 1 := by simp [valAt,(mx_ne x).symm]

lemma valAt_rot (a x y : G) : valAt x (a*y) = valAt (a⁻¹*x) y := by
  unfold valAt
  simp only [← eq_inv_mul_iff_mul_eq,mul_left_comm a⁻¹ m]

lemma valAt_ref (a x y : G) : valAt x (a/y) = valAt (a/x) y := by
  unfold valAt
  have he : ∀ z, a/y = z ↔ y = a/z := fun z => by
    constructor
    · intro h; rw [← h]; simp
    · intro h; rw [h]; simp
  simp only [he,show a/(m*x) = m*(a/x) by simp only [div_eq_mul_inv,mul_inv_rev,m_inv];ac_rfl]

end OddTile
end

/-! ## Exposed vertices and directed edges of finite convex hulls -/

noncomputable section
namespace OddTile
open Finset Complex
open scoped Classical

abbrev Form := ℂ →L[ℝ] ℝ

def D (x : ℂ) : Form := x.re • imCLM - x.im • reCLM

lemma D_val (x y : ℂ) : D x y = x.re*y.im-x.im*y.re := rfl

lemma D_swap (x y : ℂ) : D x y = -D y x := by
  simp only [D_val]; ring

@[simp] lemma D_self (x : ℂ) : D x x = 0 := by rw [D_val]; ring

lemma D_ne {x : ℂ} (hx : x ≠ 0) : D x ≠ 0 := by
  intro h
  have hi := D_val x I
  have hr := D_val x 1
  rw [h] at hi hr
  simp at hi hr
  exact hx (Complex.ext hi.symm hr)

lemma D_form (f : Form) (x y z : ℂ) :
    D x y * f z = D x z * f y - D y z * f x := by
  have e : D x y • z = D x z • y - D y z • x := by
    apply Complex.ext <;> simp only [D_val, smul_re,smul_im,smul_eq_mul,sub_re,sub_im] <;> ring
  simpa only [map_smul,map_sub,smul_eq_mul] using congrArg f e

lemma D_zero {x y : ℂ} (h : D x y = 0) (f g : Form) :
    f x * g y = f y * g x := by
  have he : f x • y = f y • x := by
    apply Complex.ext
    · have hh := D_form f x y I
      rw [h] at hh
      simp [D_val] at hh
      simp only [smul_re,smul_eq_mul]; nlinarith
    · have hh := D_form f x y 1
      rw [h] at hh
      simp [D_val] at hh
      simp only [smul_im,smul_eq_mul]; nlinarith
  simpa only [map_smul,smul_eq_mul] using congrArg g he

lemma D_zero_smul {x y : ℂ} (h : D x y = 0) {f : Form} (hx : f x ≠ 0) :
    y = (f y / f x) • x := by
  apply Complex.ext
  · rw [smul_re,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hx,mul_comm]
    exact D_zero h f reCLM
  · rw [smul_im,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hx,mul_comm]
    exact D_zero h f imCLM

lemma turn_rev (a b c : ℂ) : D (a-b) (c-b) = -D (b-a) (c-a) := by
  simp only [D_val,sub_re,sub_im]; ring

lemma turn_rot (a b c : ℂ) : D (b-a) (c-a) = D (c-b) (a-b) := by
  simp only [D_val,sub_re,sub_im]; ring

lemma hull_le {S : Set ℂ} {f : Form} {u : ℝ} (h : ∀ a ∈ S, f a ≤ u) :
    ∀ a ∈ convexHull ℝ S, f a ≤ u := by
  exact fun _ ha => convexHull_min (t := {x | f x ≤ u}) (fun x hx => h x hx)
    (convex_halfSpace_le f.toLinearMap.isLinear u) ha

lemma hull_face {S T : Set ℂ} {f : Form} {u : ℝ} (hle : ∀ a ∈ S, f a ≤ u)
    (h : ∀ a ∈ S, f a = u → a ∈ T) (hc : Convex ℝ T) {x : ℂ}
    (hx : x ∈ convexHull ℝ S) (he : f x = u) : x ∈ T := by
  let A := {a : ℂ | f a ≤ u ∧ (f a = u → a ∈ T)}
  have ca : Convex ℝ A := by
    rintro a ⟨ha,ea⟩ b ⟨hb,eb⟩ i j hi hj hij
    change f _ ≤ u ∧ (f _ = u → _)
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have hm := congrArg (fun t : ℝ => t * u) hij
    refine ⟨by nlinarith,fun e => ?_⟩
    rcases hi.eq_or_lt with h0|hi
    · subst i; simp at hij; subst j; simp at e ⊢; exact eb e
    rcases hj.eq_or_lt with h0|hj
    · subst j; simp at hij; subst i; simp at e ⊢; exact ea e
    exact hc (ea (by nlinarith)) (eb (by nlinarith)) hi.le hj.le hij
  exact (convexHull_min (s := S) (t := A) (fun x hx => ⟨hle x hx,h x hx⟩) ca hx).2 he

lemma strict_interior {S : Set ℂ} {f : Form} (hf : f ≠ 0) {u : ℝ}
    (hle : ∀ a ∈ S, f a ≤ u) {x : ℂ} (hx : x ∈ interior S) : f x < u := by
  obtain ⟨y,hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra! h
    exact hf (ContinuousLinearMap.ext h)
  obtain ⟨z,hz⟩ : ∃ z, 0 < f z := by
    rcases lt_or_gt_of_ne hy with h|h
    · exact ⟨-y,by rw [map_neg]; linarith⟩
    · exact ⟨y,h⟩
  have ht : Continuous (fun t : ℝ => x+t • z) := by fun_prop
  have hm := (ht.continuousAt (x := 0)).eventually
    (show ∀ᶠ p in nhds (x+(0:ℝ) • z), p ∈ S by simpa using mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨t,ht,ht'⟩ := ((hm.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
    self_mem_nhdsWithin).exists
  have he := hle _ ht
  rw [map_add,map_smul,smul_eq_mul] at he
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos ht' hz)) he

structure Poly where
  V : Finset ℂ
  full : (interior (convexHull ℝ (V : Set ℂ))).Nonempty
  exposed : ∀ a ∈ V, ∃ f : Form, ∀ b ∈ V, b ≠ a → 0 < f (b-a)

namespace Poly

def body (P : Poly) := convexHull ℝ (P.V : Set ℂ)

lemma of_hull {S : Finset ℂ} (hi : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) :
    ∃ P : Poly, P.body = convexHull ℝ (S : Set ℂ) := by
  let A := convexHull ℝ (S : Set ℂ)
  have hc : Convex ℝ A := convex_convexHull _ _
  have hf : (Set.extremePoints ℝ A).Finite := S.finite_toSet.subset extremePoints_convexHull_subset
  have he : convexHull ℝ (hf.toFinset : Set ℂ) = A := by
    rw [Set.Finite.coe_toFinset, ← (hf.isCompact_convexHull ℝ).isClosed.closure_eq]
    exact closure_convexHull_extremePoints (S.finite_toSet.isCompact_convexHull _) hc
  refine ⟨⟨hf.toFinset, he.symm ▸ hi, ?_⟩, he⟩
  intro a ha
  let B := (Set.extremePoints ℝ A) \ {a}
  have hB : B.Finite := hf.sdiff
  have hx : a ∉ convexHull ℝ B := by
    let ai : ↥(Set.extremePoints ℝ A) := ⟨a,hf.mem_toFinset.mp ha⟩
    have hn := convexIndependent_iff_notMem_convexHull_sdiff.mp hc.convexIndependent_extremePoints ai Set.univ
    intro hmem
    refine hn (convexHull_mono (𝕜 := ℝ) (s := B) (t := Subtype.val '' (Set.univ \ {ai})) ?_ hmem)
    rintro b ⟨hb,hn⟩
    exact ⟨⟨b,hb⟩,⟨Set.mem_univ _,fun e => hn (congrArg Subtype.val (show _ = ai from e))⟩,rfl⟩
  obtain ⟨f,u,ha',h⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ B)
    (hB.isCompact_convexHull _).isClosed hx
  refine ⟨f,fun b hb hn => ?_⟩
  rw [map_sub]
  exact sub_pos.mpr (ha'.trans (h _ (subset_convexHull ℝ B ⟨hf.mem_toFinset.mp hb,hn⟩)))

variable {P Q : Poly} {a b c x : ℂ}

lemma mem (ha : a ∈ P.V) : a ∈ P.body := subset_convexHull _ _ ha
lemma convex (P : Poly) : Convex ℝ P.body := convex_convexHull _ _
lemma compact (P : Poly) : IsCompact P.body := P.V.finite_toSet.isCompact_convexHull _

lemma V_off (P : Poly) {f : Form} (hf : f ≠ 0) (u : ℝ) :
    ∃ x ∈ P.V, f x ≠ u := by
  by_contra! h
  obtain ⟨p,hp⟩ := P.full
  have h1 := strict_interior hf (hull_le (S := (P.V : Set ℂ)) (fun a ha => (h a ha).le)) hp
  have h2 := strict_interior (neg_ne_zero.mpr hf)
    (hull_le (S := (P.V : Set ℂ)) (u := -u) (fun a ha => neg_le_neg (h a ha).ge)) hp
  change - f p < -u at h2
  linarith

lemma other (P : Poly) (a : ℂ) : ∃ b ∈ P.V, b ≠ a := by
  obtain ⟨b,hb,h⟩ := P.V_off (f := reCLM)
    (by intro h; have := DFunLike.congr_fun h 1; simp at this) (reCLM a)
  exact ⟨b,hb,fun e => h (congrArg reCLM e)⟩

lemma no_three (ha : a ∈ P.V) (hb : b ∈ P.V) (hc : c ∈ P.V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : D (b-a) (c-a) ≠ 0 := by
  intro e
  obtain ⟨f,hf⟩ := P.exposed a ha
  obtain ⟨g,hg⟩ := P.exposed b hb
  obtain ⟨k,hk⟩ := P.exposed c hc
  have fa := hf b hb hab.symm
  have fb := hf c hc hac.symm
  have aux : ∀ l : Form, l (a-b) > 0 → l (c-b) > 0 → f (c-a) < f (b-a) := by
    intro l hl hl'
    have eq := D_zero e f l
    rw [map_sub] at hl hl'
    rw [map_sub l,map_sub l] at eq
    by_contra! hn
    linarith [mul_pos fa hl', mul_nonneg (sub_nonneg.mpr hn) hl.le]
  have he := aux g (hg a ha hab) (hg c hc hbc.symm)
  have eq := D_zero e f k
  have ka := hk a ha hac
  have kb := hk b hb hbc
  rw [map_sub] at ka kb
  rw [map_sub k,map_sub k] at eq
  linarith [mul_pos fb kb, mul_pos (sub_pos.mpr he) ka]

def Edge (P : Poly) (a b : ℂ) : Prop :=
  a ∈ P.V ∧ b ∈ P.V ∧ a ≠ b ∧ ∀ c ∈ P.V, 0 ≤ D (b-a) (c-a)

lemma Edge.left (h : P.Edge a b) : a ∈ P.V := h.1
lemma Edge.right (h : P.Edge a b) : b ∈ P.V := h.2.1
lemma Edge.ne (h : P.Edge a b) : a ≠ b := h.2.2.1
lemma Edge.side (h : P.Edge a b) (hc : c ∈ P.V) : 0 ≤ D (b-a) (c-a) := h.2.2.2 c hc
lemma Edge.strict (h : P.Edge a b) (hc : c ∈ P.V) (ha : a ≠ c) (hb : b ≠ c) :
    0 < D (b-a) (c-a) :=
  (h.side hc).lt_of_ne (no_three h.left h.right hc h.ne ha hb).symm

lemma Edge.unique (h : P.Edge a b) (g : P.Edge a c) : b = c := by
  by_contra e
  have := h.strict g.right g.ne e
  have he := g.side h.right
  rw [D_swap] at he
  linarith

lemma Edge.unique' (h : P.Edge a b) (g : P.Edge c b) : a = c := by
  by_contra e
  have hp := h.strict g.left e g.ne.symm
  have he := g.side h.left
  rw [turn_rot] at hp he
  rw [D_swap] at he
  linarith

lemma Edge.no_rev (h : P.Edge a b) (g : P.Edge b a) : False := by
  obtain ⟨t,ht,he⟩ := P.V_off (D_ne (sub_ne_zero.mpr h.ne.symm)) (D (b-a) a)
  have hl := h.side ht
  have hr := g.side ht
  rw [turn_rev] at hr
  rw [map_sub] at hl hr
  exact he (by linarith)

lemma both (ha : a ∈ P.V) : (∃ b, P.Edge a b) ∧ (∃ b, P.Edge b a) := by
  obtain ⟨f,h⟩ := P.exposed a ha
  obtain ⟨r,hr,hra⟩ := P.other a
  have hp := h r hr hra
  let s := fun x => D (r-a) (x-a) / f (x-a)
  have hn : (P.V.erase a).Nonempty := ⟨r,mem_erase.mpr ⟨hra,hr⟩⟩
  have aux : ∀ x ∈ P.V, x ≠ a → ∀ y ∈ P.V, y ≠ a → s x ≤ s y →
      0 ≤ D (x-a) (y-a) := by
    intro x hx hxa y hy hya he
    have hi := (div_le_div_iff₀ (h x hx hxa) (h y hy hya)).mp he
    apply nonneg_of_mul_nonneg_left _ hp
    rw [D_form, D_swap (x-a), D_swap (y-a)]
    linarith
  constructor
  · obtain ⟨b,hb,hmin⟩ := exists_min_image _ s hn
    obtain ⟨hne,hb'⟩ := mem_erase.mp hb
    refine ⟨b,ha,hb',hne.symm,fun c hc => ?_⟩
    by_cases e : c = a
    · simp [e]
    exact aux b hb' hne c hc e (hmin c (mem_erase.mpr ⟨e,hc⟩))
  · obtain ⟨b,hb,hmax⟩ := exists_max_image _ s hn
    obtain ⟨hne,hb'⟩ := mem_erase.mp hb
    refine ⟨b,hb',ha,hne,fun c hc => ?_⟩
    rw [turn_rev, D_swap, neg_neg]
    by_cases e : c = a
    · simp [e,D_val]
    exact aux c hc e b hb' hne (hmax c (mem_erase.mpr ⟨e,hc⟩))

def E (P : Poly) := (P.V ×ˢ P.V).filter fun z => P.Edge z.1 z.2

@[simp] lemma inE {e : ℂ × ℂ} : e ∈ P.E ↔ P.Edge e.1 e.2 := by
  simp only [E,mem_filter,mem_product]
  exact ⟨And.right,fun h => ⟨⟨h.left,h.right⟩,h⟩⟩

lemma fst_img (P : Poly) : P.E.image Prod.fst = P.V := by
  ext x
  rw [mem_image]
  exact ⟨by rintro ⟨e,h,rfl⟩; exact (inE.mp h).left, fun hx => by
    obtain ⟨b,hb⟩ := (both hx).1
    exact ⟨(x,b),inE.mpr hb,rfl⟩⟩

lemma snd_img (P : Poly) : P.E.image Prod.snd = P.V := by
  ext x
  rw [mem_image]
  exact ⟨by rintro ⟨e,h,rfl⟩; exact (inE.mp h).right, fun hx => by
    obtain ⟨b,hb⟩ := (both hx).2
    exact ⟨(b,x),inE.mpr hb,rfl⟩⟩

lemma fst_inj (P : Poly) : Set.InjOn Prod.fst (P.E : Set (ℂ × ℂ)) := by
  rintro ⟨a,b⟩ h ⟨c,d⟩ k (e : a = c)
  subst c
  exact Prod.ext rfl ((inE.mp h).unique (inE.mp k))

lemma snd_inj (P : Poly) : Set.InjOn Prod.snd (P.E : Set (ℂ × ℂ)) := by
  rintro ⟨a,b⟩ h ⟨c,d⟩ k (e : b = d)
  subst d
  exact Prod.ext ((inE.mp h).unique' (inE.mp k)) rfl

lemma E_card (P : Poly) : P.E.card = P.V.card := by
  rw [← card_image_of_injOn P.fst_inj,P.fst_img]

lemma telescope (P : Poly) {A : Type} [AddCommGroup A] (f : ℂ → A) :
    ∑ e ∈ P.E, (f e.2 - f e.1) = 0 := by
  rw [sum_sub_distrib,← sum_image P.snd_inj, ← sum_image P.fst_inj, P.snd_img,P.fst_img,sub_self]

end Poly
end OddTile
end

/-! ## Separation and local supporting rays -/

noncomputable section
namespace OddTile
open Finset Complex Filter Set
open scoped Classical Topology

lemma form_ne {f : Form} (hf : f ≠ 0) : ∃ x, f x ≠ 0 := by
  by_contra! h
  exact hf (ContinuousLinearMap.ext h)

lemma kerD {f : Form} (hf : f ≠ 0) {x y : ℂ} (hx : f x = 0) (hy : f y = 0) :
    D x y = 0 := by
  obtain ⟨z,hz⟩ := form_ne hf
  apply (mul_eq_zero.mp _).resolve_right hz
  rw [D_form,hx,hy]; ring

lemma kerMul {d : ℂ} (hd : d ≠ 0) {f g : Form} (hf : f d = 0) (hg : g d = 0)
    (x y : ℂ) : f x * g y = f y * g x := by
  obtain ⟨z,hz⟩ := form_ne (D_ne hd)
  have aux : ∀ t : ℂ, ∀ l : Form, l d = 0 → D d z * l t = D d t * l z :=
    fun t l hl => by rw [D_form, hl,mul_zero,sub_zero]
  apply mul_left_cancel₀ (mul_ne_zero hz hz)
  calc
    _ = D d z*f x*(D d z*g y) := by ring
    _ = D d z*f y*(D d z*g x) := by
      rw [aux _ f hf, aux _ f hf,aux _ g hg,aux _ g hg]; ring
    _ = _ := by ring

lemma seg_lim {S : Set ℂ} (hs : IsClosed S) {x y : ℂ}
    (h : ∀ a : ℝ, 0 < a → a ≤ 1 → x+a • (y-x) ∈ S) : x ∈ S := by
  have hc : Continuous (fun a : ℝ => x+a • (y-x)) := by fun_prop
  have he : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), x+a • (y-x) ∈ S := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with a ha hb
    exact h a ha (le_of_lt hb)
  simpa using hs.mem_of_tendsto (hc.continuousWithinAt (s := Ioi 0) (x := 0)) he

lemma seg_in {S : Set ℂ} (hs : Convex ℝ S) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S)
    {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) : x+a • (y-x) ∈ S := by
  rw [show x+a • (y-x) = (1-a) • x + a • y by module]
  exact hs hx hy (sub_nonneg.mpr hb) ha (by ring)

namespace Poly

variable {P Q : Poly} {x d a b : ℂ} {f : Form}

lemma separation (hd : Disjoint (interior P.body) (interior Q.body))
    (hx : x ∈ P.body) (hy : x ∈ Q.body) :
    ∃ l : Form, l ≠ 0 ∧ (∀ p ∈ P.body, 0 ≤ l (p-x)) ∧ ∀ p ∈ Q.body, l (p-x) ≤ 0 := by
  obtain ⟨l,u,hl,hk⟩ := geometric_hahn_banach_open_open Q.convex.interior isOpen_interior
    P.convex.interior isOpen_interior hd.symm
  have hQ : Q.body ⊆ {z | l z ≤ u} := by
    rw [← Q.compact.isClosed.closure_eq,
      ← Q.convex.closure_interior_eq_closure_of_nonempty_interior Q.full]
    exact closure_minimal (fun z hz => (hl z hz).le) (isClosed_le l.continuous continuous_const)
  have hP : P.body ⊆ {z | u ≤ l z} := by
    rw [← P.compact.isClosed.closure_eq,
      ← P.convex.closure_interior_eq_closure_of_nonempty_interior P.full]
    exact closure_minimal (fun z hz => (hk z hz).le) (isClosed_le continuous_const l.continuous)
  refine ⟨l,?_,fun p hp => ?_,fun p hp => ?_⟩
  · obtain ⟨p,hp⟩ := P.full
    obtain ⟨q,hq⟩ := Q.full
    intro he
    have := (hl q hq).trans (hk p hp)
    simp [he] at this
  · rw [map_sub]; exact sub_nonneg.mpr (le_trans (hQ hy) (hP hp))
  · rw [map_sub]; exact sub_nonpos.mpr (le_trans (hQ hp) (hP hx))

def Touch (P : Poly) (x d : ℂ) : Prop :=
  x ∈ P.body ∧ ∃ t : ℝ, 0 < t ∧ x+t • d ∈ P.body

def Ray (P : Poly) (x d : ℂ) (f : Form) : Prop :=
  P.Touch x d ∧ ∀ y ∈ P.body, 0 ≤ f (y-x)

lemma Touch.le (ht : P.Touch x d) (hs : ∀ p ∈ P.body, 0 ≤ f (p-x)) : 0 ≤ f d := by
  obtain ⟨_,t,h,h'⟩ := ht
  have he := hs _ h'
  rw [add_sub_cancel_left,map_smul,smul_eq_mul] at he
  exact nonneg_of_mul_nonneg_right he h

lemma Ray.strict (ht : P.Ray x d f) (hf : f ≠ 0) : ∃ z ∈ P.body, 0 < f (z-x) := by
  obtain ⟨p,hp⟩ := P.full
  have hs : ∀ y ∈ P.body, (-f) y ≤ -f x := by
    intro y hy
    have hh := ht.2 _ hy
    rw [map_sub] at hh
    exact neg_le_neg (sub_nonneg.mp hh)
  have he := strict_interior (neg_ne_zero.mpr hf) hs hp
  exact ⟨p,interior_subset hp,by rw [map_sub]; exact sub_pos.mpr (neg_lt_neg_iff.mp he)⟩

lemma Touch.divides (hp : P.Touch x d) (hq : Q.Touch x d)
    (hs : Disjoint (interior P.body) (interior Q.body)) :
    ∃ l : Form, l ≠ 0 ∧ l d = 0 ∧ P.Ray x d l ∧ Q.Ray x d (-l) := by
  obtain ⟨l,hne,hl,hk⟩ := separation hs hp.1 hq.1
  have hn : ∀ p ∈ Q.body, 0 ≤ (-l) (p-x) := fun p ph => neg_nonneg.mpr (hk p ph)
  exact ⟨l,hne, le_antisymm (neg_nonneg.mp (hq.le hn)) (hp.le hl),⟨hp,hl⟩,hq,hn⟩

lemma Ray.unique (hp : P.Ray x d f) (hq : Q.Ray x d f)
    (hd : d ≠ 0) (hf : f ≠ 0) (he : f d = 0) :
    ¬Disjoint (interior P.body) (interior Q.body) := by
  intro hs
  obtain ⟨l,hl,hld,pl,ql⟩ := hp.1.divides hq.1 hs
  obtain ⟨z,hz,h1⟩ := hp.strict hf
  obtain ⟨y,hy,h2⟩ := ql.strict (neg_ne_zero.mpr hl)
  change 0 < -l (y-x) at h2
  have h3 := pl.2 z hz
  have h4 := hq.2 y hy
  have hi := kerMul hd he hld (z-x) (y-x)
  nlinarith [mul_pos h1 h2, mul_nonneg h3 h4]

lemma Ray.other (hp : P.Ray x d f) (hq : Q.Touch x d)
    (hs : Disjoint (interior P.body) (interior Q.body))
    (hd : d ≠ 0) (hf : f ≠ 0) (he : f d = 0) : Q.Ray x d (-f) := by
  obtain ⟨l,hl,hld,pl,ql⟩ := hp.1.divides hq hs
  obtain ⟨z,hz,h1⟩ := hp.strict hf
  obtain ⟨w,hw,h2⟩ := pl.strict hl
  have hz' : 0 < l (z-x) := by
    have hi := kerMul hd he hld (z-x) (w-x)
    have := pl.2 z hz
    by_contra! h
    rw [le_antisymm h this,mul_zero] at hi
    exact (mul_pos h1 h2).ne' hi
  refine ⟨hq,fun p ph => neg_nonneg.mpr ?_⟩
  have hi := kerMul hd he hld (z-x) (p-x)
  have hh : l (p-x) ≤ 0 := neg_nonneg.mp (ql.2 p ph)
  exact nonpos_of_mul_nonpos_left (hi ▸ mul_nonpos_of_nonneg_of_nonpos h1.le hh) hz'

end Poly
end OddTile
end

/-! ## Boundary cancellation in a finite tiling -/

noncomputable section
namespace OddTile
open Finset Complex Filter
open scoped Classical Topology

structure Tiling (ι : Type) where
  S : Poly
  T : ι → Poly
  cover : ∀ x, x ∈ S.body ↔ ∃ i, x ∈ (T i).body
  disj : ∀ i j, i ≠ j → Disjoint (interior (T i).body) (interior (T j).body)

namespace Tiling

variable {ι : Type} [Fintype ι] (A : Tiling ι) {x d a b : ℂ} {f : Form}

omit [Fintype ι] in
lemma sub (i : ι) : (A.T i).body ⊆ A.S.body := fun x hx =>
  (A.cover x).mpr ⟨i,hx⟩

omit [Fintype ι] in
lemma sub_touch {i : ι} (h : (A.T i).Touch x d) : A.S.Touch x d := by
  obtain ⟨hx,t,ht,h⟩ := h
  exact ⟨A.sub i hx,t,ht,A.sub i h⟩

lemma limit (x y : ℂ) (B : ι → Prop)
    (h : ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ i, B i ∧ x+a • (y-x) ∈ (A.T i).body) :
    ∃ i, B i ∧ x ∈ (A.T i).body := by
  let U := ⋃ i : Subtype B, (A.T i.val).body
  have hc : IsClosed U := isClosed_iUnion_of_finite (fun i => (A.T i.val).compact.isClosed)
  have hx : x ∈ U := by
    apply seg_lim hc (y := y)
    intro a ha hb
    obtain ⟨i,hb',hi⟩ := h a ha hb
    exact Set.mem_iUnion.mpr ⟨⟨i,hb'⟩,hi⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  exact ⟨i.val,i.property,hi⟩

lemma cover_touch (ht : A.S.Touch x d) (B : ι → Prop)
    (h : ∀ t : ℝ, 0 < t → x+t • d ∈ A.S.body → ∃ i, B i ∧ x+t • d ∈ (A.T i).body) :
    ∃ i, B i ∧ (A.T i).Touch x d := by
  obtain ⟨hx,t,ht,hy⟩ := ht
  obtain ⟨i,⟨hb,r,hr,hi⟩,hx'⟩ := A.limit x (x+t • d)
    (fun i => B i ∧ ∃ r : ℝ, 0 < r ∧ x+r • d ∈ (A.T i).body) (by
      intro a ha ha'
      have hh := seg_in A.S.convex hx hy ha.le ha'
      rw [add_sub_cancel_left,smul_smul] at hh ⊢
      obtain ⟨i,hbi,hmi⟩ := h _ (mul_pos ha ht) hh
      exact ⟨i,⟨hbi,_,mul_pos ha ht,hmi⟩,hmi⟩)
  exact ⟨i,hb,hx',r,hr,hi⟩

lemma tile_touch (ht : A.S.Touch x d) : ∃ i, (A.T i).Touch x d := by
  simpa using A.cover_touch ht (fun _ => True) (by
    intro t _ h
    simpa using (A.cover _).mp h)

lemma tile_ray (hr : A.S.Ray x d f) : ∃ i, (A.T i).Ray x d f := by
  obtain ⟨i,ht⟩ := A.tile_touch hr.1
  exact ⟨i,ht,fun p hp => hr.2 p (A.sub i hp)⟩

lemma opposite (hd : d ≠ 0) (hf : f ≠ 0) (he : f d = 0)
    {i : ι} (h : (A.T i).Ray x d f) (hn : ¬ A.S.Ray x d f) :
    ∃ j, (A.T j).Ray x d (-f) := by
  have ht := A.sub_touch h.1
  have hh : ¬ ∀ y ∈ A.S.body, 0 ≤ f (y-x) := fun k => hn ⟨ht,k⟩
  push Not at hh
  obtain ⟨y,hy,hy'⟩ := hh
  obtain ⟨j,hj,hg⟩ := A.cover_touch ht (fun j => j ≠ i) (by
    intro t _ hp
    apply A.limit (x+t • d) y
    intro a ha ha'
    obtain ⟨k,hk⟩ := (A.cover _).mp (seg_in A.S.convex hp hy ha.le ha')
    refine ⟨k,?_,hk⟩
    rintro rfl
    have hh := h.2 _ hk
    rw [show x+t • d+a • (y-(x+t • d))-x = ((1-a)*t) • d + a • (y-x) by module,
      map_add,map_smul,map_smul,he,smul_zero,zero_add,smul_eq_mul] at hh
    exact (mul_neg_of_pos_of_neg ha hy').not_ge hh)
  exact ⟨j,h.other hg (A.disj i j hj.symm) hd hf he⟩

lemma count_ray (hd : d ≠ 0) (hf : f ≠ 0) (he : f d = 0) :
    (∑ i, if (A.T i).Ray x d f then (1 : ℝ) else 0) =
      if ∃ i, (A.T i).Ray x d f then 1 else 0 := by
  split
  next hex =>
    obtain ⟨i,hi⟩ := hex
    rw [sum_eq_single i, if_pos hi]
    · intro j _ hji
      exact if_neg (fun hj => hi.unique hj hd hf he (A.disj _ _ hji.symm))
    · simp
  next hn =>
    exact sum_eq_zero fun i _ => if_neg (fun h => hn ⟨i,h⟩)

def score (P : Poly) (x d : ℂ) (f : Form) : ℝ :=
  (if P.Ray x d f then 1 else 0) - (if P.Ray x d (-f) then 1 else 0)

lemma balance_ray (x : ℂ) (hd : d ≠ 0) (hf : f ≠ 0) (he : f d = 0) :
    ∑ i, score (A.T i) x d f = score A.S x d f := by
  simp only [score, sum_sub_distrib, A.count_ray hd hf he,
    A.count_ray hd (neg_ne_zero.mpr hf) (by simp [he])]
  by_cases hs : A.S.Ray x d f
  · have hn : ¬∃ i, (A.T i).Ray x d (-f) := by
      rintro ⟨j,hj⟩
      obtain ⟨p,hp,hh⟩ := hj.strict (neg_ne_zero.mpr hf)
      exact (not_lt.mpr (hs.2 p (A.sub j hp))) (neg_pos.mp hh)
    have hn' : ¬A.S.Ray x d (-f) := fun h => hn (A.tile_ray h)
    simp [hs,A.tile_ray hs,hn,hn']
  by_cases ht : A.S.Ray x d (-f)
  · have hn : ¬∃ i, (A.T i).Ray x d f := by
      rintro ⟨j,hj⟩
      obtain ⟨p,hp,hh⟩ := hj.strict hf
      exact (neg_nonneg.mp (ht.2 p (A.sub j hp))).not_gt hh
    simp [hs,ht,A.tile_ray ht,hn]
  have heq : (∃ i, (A.T i).Ray x d f) ↔ ∃ i, (A.T i).Ray x d (-f) := by
    constructor
    · rintro ⟨i,hi⟩
      exact A.opposite hd hf he hi hs
    · rintro ⟨i,hi⟩
      simpa using A.opposite hd (neg_ne_zero.mpr hf) (by simp [he]) hi ht
  simp [hs,ht,heq]

end Tiling
end OddTile
end

/-! ## Recovering complete sides from boundary rays -/

noncomputable section
namespace OddTile
open Complex
open scoped Classical

lemma dual_one {d : ℂ} (hd : d ≠ 0) : ∃ g : Form, g d = 1 := by
  obtain ⟨z,hz⟩ := form_ne (D_ne hd)
  refine ⟨(-D d z)⁻¹ • D z,?_⟩
  rw [smul_apply,smul_eq_mul,D_swap z, inv_mul_cancel₀ (neg_ne_zero.mpr hz)]

lemma D_smul (a : ℝ) (d x : ℂ) : D (a • d) x = a * D d x := by
  rw [D_swap,map_smul,smul_eq_mul,D_swap x]; ring

lemma D_neg (d : ℂ) : D (-d) = -D d := by
  apply ContinuousLinearMap.ext
  intro x
  rw [D_swap,map_neg,D_swap x,neg_apply,neg_neg]

namespace Poly

variable {P : Poly} {x d a b : ℂ} {f : Form}

lemma Ray.endpts (hr : P.Ray x d f) (hd : d ≠ 0) (hf : f ≠ 0) (he : f d = 0) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 < t ∧ x-s • d ∈ P.V ∧ x+t • d ∈ P.V := by
  obtain ⟨g,hg⟩ := dual_one hd
  obtain ⟨hx,r,hr',hy⟩ := hr.1
  have hle : ∀ a ∈ (P.V : Set ℂ), (-f) a ≤ -f x := by
    intro a ha
    have h := hr.2 a (mem ha)
    rw [map_sub] at h
    exact neg_le_neg (sub_nonneg.mp h)
  have hsm : ∀ a : ℂ, (-f) a = -f x → a-x = (g a-g x) • d := by
    intro a ha
    change -f a = -f x at ha
    have h : f (a-x) = 0 := by rw [map_sub, neg_inj.mp ha,sub_self]
    simpa [hg] using D_zero_smul (kerD hf he h) (show g d ≠ 0 by rw [hg]; norm_num)
  have h1 : ∃ a ∈ P.V, (-f) a = -f x ∧ g a ≤ g x := by
    by_contra! hh
    have hi : g x < g x := hull_face (T := {z | g x < g z}) hle
      (fun a ha ea => hh a ha ea) (convex_halfSpace_gt g.toLinearMap.isLinear (g x))
      hx rfl
    exact hi.false
  have h2 : ∃ b ∈ P.V, (-f) b = -f x ∧ g x < g b := by
    by_contra! hh
    have hi : g (x+r • d) ≤ g x := hull_face (T := {z | g z ≤ g x}) hle
      (fun b hb eb => hh b hb eb) (convex_halfSpace_le g.toLinearMap.isLinear (g x))
      hy (by change -f _ = _; rw [map_add,map_smul,he,smul_zero,add_zero])
    rw [map_add,map_smul,hg,smul_eq_mul,mul_one] at hi
    linarith
  obtain ⟨a,ha,ea,hga⟩ := h1
  obtain ⟨b,hb,eb,hgb⟩ := h2
  refine ⟨g x-g a,g b-g x,sub_nonneg.mpr hga,sub_pos.mpr hgb,?_,?_⟩
  · rw [← neg_sub (g a),neg_smul,← hsm a ea]
    simpa using (show x - -(a-x) ∈ P.V by rw [show x - -(a-x) = a by abel]; exact ha)
  · rw [← hsm b eb,add_sub_cancel]; exact hb

lemma Ray.forward (hr : P.Ray x d (D d)) (hd : d ≠ 0) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 < t ∧ P.Edge (x-s • d) (x+t • d) := by
  obtain ⟨s,t,hs,ht,ha,hb⟩ := hr.endpts hd (D_ne hd) (D_self d)
  have eq : x+t • d-(x-s • d) = (s+t) • d := by module
  have hp := add_pos_of_nonneg_of_pos hs ht
  refine ⟨s,t,hs,ht,ha,hb,fun e => ?_,fun y hy => ?_⟩
  · exact smul_ne_zero hp.ne' hd (eq.symm.trans (sub_eq_zero.mpr e.symm))
  rw [eq,D_smul,show y-(x-s • d) = (y-x)+s • d by abel,
    map_add,map_smul,D_self,smul_zero,add_zero]
  exact mul_nonneg hp.le (hr.2 y (mem hy))

lemma Ray.backward (hr : P.Ray x d (-D d)) (hd : d ≠ 0) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 < t ∧ P.Edge (x+t • d) (x-s • d) := by
  obtain ⟨s,t,hs,ht,ha,hb⟩ := hr.endpts hd (neg_ne_zero.mpr (D_ne hd)) (by simp)
  have eq : x-s • d-(x+t • d) = (-(s+t)) • d := by module
  have hp := add_pos_of_nonneg_of_pos hs ht
  refine ⟨s,t,hs,ht,hb,ha,fun e => ?_,fun y hy => ?_⟩
  · exact smul_ne_zero (neg_ne_zero.mpr hp.ne') hd (eq.symm.trans (sub_eq_zero.mpr e.symm))
  rw [eq,D_smul,show y-(x+t • d) = (y-x)-t • d by abel,
    map_sub,map_smul,D_self,smul_zero,sub_zero,neg_mul,← mul_neg]
  exact mul_nonneg hp.le (hr.2 y (mem hy))

lemma Touch.corner (ht : P.Touch x d) (hd : d ≠ 0) (hx : x ∈ P.V) :
    ¬ P.Touch x (-d) := by
  intro h
  obtain ⟨g,hg⟩ := P.exposed x hx
  have hle : ∀ a ∈ (P.V : Set ℂ), (-g) a ≤ -g x := by
    intro a ha
    by_cases e : a = x
    · simp [e]
    change -g a ≤ -g x
    exact neg_le_neg (le_of_lt (sub_pos.mp (by rw [← map_sub]; exact hg a ha e)))
  have hu : ∀ p ∈ P.body, 0 ≤ g (p-x) := by
    intro p hp
    rw [map_sub]
    exact sub_nonneg.mpr (neg_le_neg_iff.mp (hull_le hle p hp))
  have hl := ht.le hu
  have hr := h.le hu
  rw [map_neg] at hr
  obtain ⟨_,t,ht',hp⟩ := ht
  have hm : x+t • d ∈ ({x} : Set ℂ) := hull_face hle (fun a ha e => by
    by_contra hn
    change -g a = -g x at e
    have he := hg a ha hn
    rw [map_sub, neg_inj.mp e,sub_self] at he
    exact he.false) (convex_singleton x) hp (by change -g _ = _; rw [map_add,map_smul,show g d = 0 by linarith,smul_zero,add_zero])
  exact smul_ne_zero ht'.ne' hd (add_eq_left.mp hm)

lemma Ray.at_start (hr : P.Ray x d (D d)) (hd : d ≠ 0) (hx : x ∈ P.V) :
    ∃ t : ℝ, 0 < t ∧ P.Edge x (x+t • d) := by
  obtain ⟨s,t,hs,ht,he⟩ := hr.forward hd
  rcases hs.eq_or_lt with h|h
  · subst s; exact ⟨t,ht,by simpa using he⟩
  exact (hr.1.corner hd hx ⟨hr.1.1,s,h,by rw [smul_neg, ← sub_eq_add_neg]; exact mem he.left⟩).elim

lemma Ray.at_end (hr : P.Ray x d (-D d)) (hd : d ≠ 0) (hx : x ∈ P.V) :
    ∃ t : ℝ, 0 < t ∧ P.Edge (x+t • d) x := by
  obtain ⟨s,t,hs,ht,he⟩ := hr.backward hd
  rcases hs.eq_or_lt with h|h
  · subst s; exact ⟨t,ht,by simpa using he⟩
  exact (hr.1.corner hd hx ⟨hr.1.1,s,h,by rw [smul_neg, ← sub_eq_add_neg]; exact mem he.right⟩).elim

lemma Ray.flat (hr : P.Ray x d f) (hd : d ≠ 0) (hf : f ≠ 0) (he : f d = 0)
    (hx : x ∉ P.V) : P.Ray x (-d) f := by
  obtain ⟨s,t,hs,_,ha,_⟩ := hr.endpts hd hf he
  refine ⟨⟨hr.1.1,s,hs.lt_of_ne ?_,?_⟩,hr.2⟩
  · intro h; subst s; exact hx (by simpa using ha)
  · rw [smul_neg, ← sub_eq_add_neg]; exact mem ha

lemma Edge.half (h : P.Edge a b) {y : ℂ} (hy : y ∈ P.body) :
    0 ≤ D (b-a) (y-a) := by
  rw [map_sub]
  apply sub_nonneg.mpr
  have hh : ∀ c ∈ (P.V : Set ℂ), (-D (b-a)) c ≤ -D (b-a) a := by
    intro c hc
    have hh := h.side hc
    rw [map_sub] at hh
    exact neg_le_neg (sub_nonneg.mp hh)
  exact neg_le_neg_iff.mp (hull_le hh y hy)

lemma Edge.start (h : P.Edge a b) : P.Ray a (b-a) (D (b-a)) :=
  ⟨⟨mem h.left,1,one_pos,by rw [one_smul,add_sub_cancel]; exact mem h.right⟩,fun _ => h.half⟩

lemma Edge.finish (h : P.Edge a b) : P.Ray b (a-b) (-D (a-b)) := by
  refine ⟨⟨mem h.right,1,one_pos,by rw [one_smul,add_sub_cancel]; exact mem h.left⟩,fun p hp => ?_⟩
  change 0 ≤ -D (a-b) (p-b)
  rw [turn_rev,neg_neg]
  exact h.half hp

end Poly
end OddTile
end

/-! ## Endpoint weights and cancellation at flat subdivisions -/

noncomputable section
namespace OddTile
open Complex Finset
open scoped Classical

def dir (z : ℂ) : ℂ := ‖z‖⁻¹ • z

lemma dir_norm {z : ℂ} (h : z ≠ 0) : ‖dir z‖ = 1 := by
  rw [dir,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)

lemma dir_ne {z : ℂ} (h : z ≠ 0) : dir z ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [dir_norm h]; norm_num)

lemma dir_neg (z : ℂ) : dir (-z) = -dir z := by
  rw [dir,norm_neg,smul_neg]; rfl

lemma dir_smul {t : ℝ} (h : 0 < t) (z : ℂ) : dir (t • z) = dir z := by
  rw [dir,norm_smul,Real.norm_eq_abs,abs_of_pos h,mul_inv_rev,smul_smul,
    mul_assoc,inv_mul_cancel₀ h.ne',mul_one]; rfl

lemma len_dir (z : ℂ) : ‖z‖ • dir z = z := by
  by_cases h : z = 0
  · simp [h]
  rw [dir,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]

lemma unit_dir {z : ℂ} (h : ‖z‖ = 1) : dir z = z := by
  rw [dir,h,inv_one,one_smul]

lemma Poly.Touch.normed {P : Poly} {x d : ℂ} (ht : P.Touch x d) (hd : d ≠ 0) :
    P.Touch x (dir d) := by
  obtain ⟨hx,r,hr,hy⟩ := ht
  exact ⟨hx,r*‖d‖,mul_pos hr (norm_pos_iff.mpr hd),by rw [mul_smul,len_dir];exact hy⟩

lemma even_ray {P : Poly} {x d : ℂ} (hd : d ≠ 0) :
    P.Ray x d (D d) ↔ P.Ray x (dir d) (D (dir d)) := by
  have hp := norm_pos_iff.mpr hd
  constructor
  · rintro ⟨ht,h⟩
    refine ⟨ht.normed hd,fun p hy => ?_⟩
    rw [dir,D_smul]; exact mul_nonneg (inv_nonneg.mpr hp.le) (h p hy)
  · rintro ⟨⟨hx,r,hr,hy⟩,h⟩
    refine ⟨⟨hx,r*‖d‖⁻¹,mul_pos hr (inv_pos.mpr hp),by rw [mul_smul]; exact hy⟩,fun p hy => ?_⟩
    have hh := h p hy
    rw [dir,D_smul] at hh
    exact nonneg_of_mul_nonneg_right hh (inv_pos.mpr hp)

lemma neg_ray {P : Poly} {x d : ℂ} (hd : d ≠ 0) :
    P.Ray x d (-D d) ↔ P.Ray x (dir d) (-D (dir d)) := by
  have hp := norm_pos_iff.mpr hd
  constructor
  · rintro ⟨ht,h⟩
    refine ⟨ht.normed hd,fun p hy => ?_⟩
    change 0 ≤ -D (dir d) _
    rw [dir,D_smul,← mul_neg]; exact mul_nonneg (inv_nonneg.mpr hp.le) (h p hy)
  · rintro ⟨⟨hx,r,hr,hy⟩,h⟩
    refine ⟨⟨hx,r*‖d‖⁻¹,mul_pos hr (inv_pos.mpr hp),by rw [mul_smul]; exact hy⟩,fun p hy => ?_⟩
    have hh : 0 ≤ -D (dir d) (p-x) := h p hy
    rw [dir,D_smul,← mul_neg] at hh
    exact nonneg_of_mul_nonneg_right hh (inv_pos.mpr hp)

def offset (W : ℂ → ℂ → ℝ) (e : ℂ × ℂ) : ℝ :=
  W (dir (e.2-e.1)) e.1 - W (dir (e.1-e.2)) e.2

def dirSet (U : Finset ℂ) := ((U ×ˢ U).image fun p => dir (p.2-p.1)).erase 0

lemma dir_mem {U : Finset ℂ} {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) (h : a ≠ b) :
    dir (b-a) ∈ dirSet U :=
  mem_erase.mpr ⟨dir_ne (sub_ne_zero.mpr h.symm), mem_image.mpr
    ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩

lemma dirSet_info {U : Finset ℂ} {d : ℂ} (hd : d ∈ dirSet U) :
    d ≠ 0 ∧ ‖d‖ = 1 ∧ -d ∈ dirSet U := by
  obtain ⟨h,hh⟩ := mem_erase.mp hd
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hh
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have he : b ≠ a := by intro e; subst b; simp [dir] at h
  change dir (b-a) ≠ 0 ∧ ‖dir (b-a)‖ = 1 ∧ -dir (b-a) ∈ dirSet U
  rw [← dir_neg,neg_sub]
  exact ⟨h,dir_norm (sub_ne_zero.mpr he),dir_mem hb ha he⟩

def first (P : Poly) (U : Finset ℂ) (W : ℂ → ℂ → ℝ) (x : ℂ) :=
  ∑ d ∈ dirSet U, if P.Ray x d (D d) then W d x else 0

def lastWt (P : Poly) (U : Finset ℂ) (W : ℂ → ℂ → ℝ) (x : ℂ) :=
  ∑ d ∈ dirSet U, if P.Ray x d (-D d) then W d x else 0

variable {P : Poly} {a b : ℂ} {U : Finset ℂ} (W : ℂ → ℂ → ℝ)

lemma Poly.Edge.weight_out (h : P.Edge a b) (hs : P.V ⊆ U) :
    first P U W a = W (dir (b-a)) a := by
  have hd := sub_ne_zero.mpr h.ne.symm
  rw [first,sum_eq_single (dir (b-a)), if_pos ((even_ray hd).mp h.start)]
  · intro d hm hn
    apply if_neg
    intro hr
    obtain ⟨h1,hu,_⟩ := dirSet_info hm
    obtain ⟨t,ht,he⟩ := hr.at_start h1 h.left
    apply hn
    rw [h.unique he,add_sub_cancel_left,dir_smul ht,unit_dir hu]
  · exact fun hn => (hn (dir_mem (hs h.left) (hs h.right) h.ne)).elim

lemma Poly.Edge.weight_in (h : P.Edge a b) (hs : P.V ⊆ U) :
    lastWt P U W b = W (dir (a-b)) b := by
  have hd := sub_ne_zero.mpr h.ne
  rw [lastWt,sum_eq_single (dir (a-b)), if_pos ((neg_ray hd).mp h.finish)]
  · intro d hm hn
    apply if_neg
    intro hr
    obtain ⟨h1,hu,_⟩ := dirSet_info hm
    obtain ⟨t,ht,he⟩ := hr.at_end h1 h.right
    apply hn
    rw [h.unique' he,add_sub_cancel_left,dir_smul ht,unit_dir hu]
  · exact fun hn => (hn (dir_mem (hs h.right) (hs h.left) h.ne.symm)).elim

lemma off_vertex (he : ∀ d x, W (-d) x = W d x) (ha : a ∉ P.V) :
    first P U W a = lastWt P U W a := by
  refine sum_bij' (fun d _ => -d) (fun d _ => -d)
    (fun _ hd => (dirSet_info hd).2.2) (fun _ hd => (dirSet_info hd).2.2)
    (fun d _ => neg_neg d) (fun d _ => neg_neg d) ?_
  intro d hd
  have hn := (dirSet_info hd).1
  have hh : P.Ray a d (D d) ↔ P.Ray a (-d) (D d) := by
    refine ⟨fun h => h.flat hn (D_ne hn) (D_self d) ha, fun h => ?_⟩
    simpa only [neg_neg] using h.flat (neg_ne_zero.mpr hn) (D_ne hn) (by simp) ha
  rw [D_neg,neg_neg,he,hh]

lemma poly_weight (hs : P.V ⊆ U) (he : ∀ d x, W (-d) x = W d x) :
    ∑ e ∈ P.E, offset W e = ∑ x ∈ U, (first P U W x - lastWt P U W x) := by
  calc
    _ = ∑ e ∈ P.E, (first P U W e.1 - lastWt P U W e.2) := by
      refine sum_congr rfl fun e hm => ?_
      have h := Poly.inE.mp hm
      rw [h.weight_out W hs,h.weight_in W hs]; rfl
    _ = ∑ x ∈ P.V, (first P U W x - lastWt P U W x) := by
      rw [sum_sub_distrib, ← sum_image P.fst_inj, ← sum_image P.snd_inj, P.fst_img,
        P.snd_img, sum_sub_distrib]
    _ = _ := sum_subset hs fun x _ hx => sub_eq_zero.mpr (off_vertex W he hx)

end OddTile
end

/-! ## Signed lengths and the determinant area identity -/

noncomputable section
namespace OddTile
open Complex Finset
open scoped Classical

def along (d : ℂ) : Form := d.re • reCLM + d.im • imCLM

lemma along_neg (d x : ℂ) : along (-d) x = -along d x := by
  change (-d).re*x.re + (-d).im*x.im = -(d.re*x.re+d.im*x.im)
  simp [add_comm]

lemma along_dir (z : ℂ) : along (dir z) z = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  have h1 : along (dir z) (dir z) = 1 := by
    rw [show ∀ d, along d d = ‖d‖ ^ 2 from fun d => by
      rw [Complex.sq_norm]; rfl, dir_norm hz,one_pow]
  calc
    _ = along (dir z) (‖z‖ • dir z) := congrArg (along (dir z)) (len_dir _).symm
    _ = _ := by rw [map_smul,h1,smul_eq_mul,mul_one]

namespace Tiling
variable {ι : Type} [Fintype ι] (A : Tiling ι)

def verts : Finset ℂ := A.S.V ∪ univ.biUnion fun i => (A.T i).V

lemma sverts : A.S.V ⊆ A.verts := subset_union_left

lemma tverts (i : ι) : (A.T i).V ⊆ A.verts := by
  intro x hx
  exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩))

lemma weights (W : ℂ → ℂ → ℝ) (he : ∀ d x, W (-d) x = W d x) :
    ∑ i, ∑ e ∈ (A.T i).E, offset W e = ∑ e ∈ A.S.E, offset W e := by
  rw [poly_weight W A.sverts he]
  simp_rw [fun i => poly_weight W (A.tverts i) he]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [first,lastWt,← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  have hn := (dirSet_info hd).1
  have hh := congrArg (fun t => t * W d x) (A.balance_ray x hn (D_ne hn) (D_self d))
  simpa only [sum_mul,score,sub_mul,ite_mul,one_mul,zero_mul] using hh

lemma lengths (f : ℂ → ℝ) (hf : ∀ d, f (-d) = -f d) :
    ∑ i, ∑ e ∈ (A.T i).E, ‖e.2-e.1‖ * f (dir (e.2-e.1)) =
    ∑ e ∈ A.S.E, ‖e.2-e.1‖ * f (dir (e.2-e.1)) := by
  let W := fun d x => -along d x * f d
  have he : ∀ d x, W (-d) x = W d x := by
    intro d x
    simp [W,hf,along_neg]
  have hi : ∀ e, offset W e = ‖e.2-e.1‖ * f (dir (e.2-e.1)) := by
    rintro ⟨a,b⟩
    change W (dir (b-a)) a - W (dir (a-b)) b = ‖b-a‖ * f (dir (b-a))
    rw [← neg_sub b a,dir_neg,he]
    have hh := along_dir (b-a)
    rw [map_sub] at hh
    dsimp [W]
    rw [← hh]
    ring
  simpa only [hi] using A.weights W he


def area (g : ℂ → ℂ) (P : Poly) := ∑ e ∈ P.E, D (g e.1) (g e.2)

lemma areas (φ : ℝ →+ ℝ) (v : ℂ → ℂ) (hv : ∀ d, v (-d) = -v d)
    (g : ℂ → ℂ) (hg : ∀ P ∈ insert A.S (Set.range A.T), ∀ e ∈ P.E,
      g e.2 - g e.1 = φ ‖e.2-e.1‖ • v (dir (e.2-e.1))) :
    ∑ i, area g (A.T i) = area g A.S := by
  let W := fun d x => -φ (along d x) * D (g x) (v d)
  have he : ∀ d x, W (-d) x = W d x := by
    intro d x
    simp [W,hv,along_neg]
  have hi : ∀ P ∈ insert A.S (Set.range A.T), area g P = ∑ e ∈ P.E, offset W e := by
    intro P hP
    apply sum_congr rfl
    rintro ⟨a,b⟩ hab
    change D (g a) (g b) = W (dir (b-a)) a - W (dir (a-b)) b
    rw [← neg_sub b a,dir_neg,he]
    have hh := along_dir (b-a)
    rw [map_sub] at hh
    have heq : g b - g a = φ ‖b-a‖ • v (dir (b-a)) := hg P hP (a,b) hab
    have h1 := congrArg (D (g a)) heq
    rw [map_sub,D_self,sub_zero,map_smul,smul_eq_mul] at h1
    have h2 := congrArg (D (v (dir (b-a)))) heq
    rw [map_sub,map_smul,D_self,smul_zero,D_swap _ (g b),D_swap _ (g a)] at h2
    dsimp only [W]
    rw [h1,← hh,map_sub,neg_inj.mp (sub_eq_zero.mp h2)]
    ring
  simp_rw [fun i => hi (A.T i) (Set.mem_insert_of_mem _ (Set.mem_range_self _)),
    hi A.S (Set.mem_insert _ _)]
  exact A.weights W he

end Tiling
end OddTile
end

/-! ## Congruences and the induced maps on oriented edges -/

noncomputable section
namespace OddTile
open Complex Finset
open scoped Classical ComplexConjugate

lemma vertex_in_hull {P : Poly} {S : Set ℂ} (hs : convexHull ℝ S = P.body)
    {x : ℂ} (hx : x ∈ P.V) : x ∈ S := by
  obtain ⟨g,hg⟩ := P.exposed x hx
  let f := -g
  have hle : ∀ a ∈ (P.V : Set ℂ), f a ≤ f x := by
    intro a ha
    by_cases he : a = x
    · exact he ▸ le_rfl
    have ht := hg _ ha he
    rw [map_sub] at ht
    exact neg_le_neg (sub_pos.mp ht).le
  have hh : ∀ a ∈ (P.V : Set ℂ), f a = f x → a ∈ ({x} : Set ℂ) := by
    intro a ha h
    change -g a = -g x at h
    by_contra hn
    have he := hg a ha hn
    rw [map_sub,neg_inj.mp h,sub_self] at he
    exact he.false
  by_contra hn
  have hlt : ∀ y ∈ S, f y < f x := by
    intro y hy
    have hm : y ∈ P.body := hs ▸ subset_convexHull ℝ S hy
    exact (hull_le hle _ hm).lt_of_ne fun he =>
      hn ((show y = x from hull_face hle hh (convex_singleton _) hm he) ▸ hy)
  have he : x ∈ convexHull ℝ S := hs.symm ▸ Poly.mem hx
  have : f x < f x := convexHull_min (s := S) (t := {y | f y < f x})
    (fun y hy => hlt _ hy) (convex_halfSpace_lt f.toLinearMap.isLinear _) he
  exact this.false

structure Motion (P Q : Poly) where
  e : ℂ ≃ᵢ ℂ
  a : ℂ
  b : Bool
  unit : ‖a‖ = 1
  verts : ∀ x, e x ∈ Q.V ↔ x ∈ P.V
  diff : ∀ x y, e y - e x = a * (if b then conj (y-x) else y-x)

namespace Motion
variable {P Q : Poly}

lemma exists_of (e : ℂ ≃ᵢ ℂ) (hp : e '' P.body = Q.body) : Nonempty (Motion P Q) := by
  have hm : ∀ (g : ℂ ≃ᵢ ℂ) (R S : Poly), g '' R.body = S.body →
      ∀ y ∈ S.V, g.symm y ∈ R.V := by
    intro g R S h y hy
    have he : convexHull ℝ (g '' (R.V : Set ℂ)) = S.body :=
      ((g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap).image_convexHull _).symm.trans h
    obtain ⟨z,hz,rfl⟩ := vertex_in_hull he hy
    simpa using hz
  have hs : e.symm '' Q.body = P.body := by
    rw [← hp,Set.image_image]
    simp
  have hv : ∀ x, e x ∈ Q.V ↔ x ∈ P.V := fun x =>
    ⟨fun hx => by simpa using hm e P Q hp _ hx,fun hx => hm e.symm Q P hs _ hx⟩
  let l := e.toRealAffineIsometryEquiv.linearIsometryEquiv
  have eq : ∀ x y : ℂ, e y-e x = l (y-x) :=
    fun x y => (e.toRealAffineIsometryEquiv.map_vsub y x).symm
  obtain ⟨a,ha|ha⟩ := linear_isometry_complex l
  · exact ⟨e,a,false,a.norm_coe,hv,fun x y => by rw [eq,ha];rfl⟩
  · exact ⟨e,a,true,a.norm_coe,hv,fun x y => by rw [eq,ha];rfl⟩

variable (M : Motion P Q)

lemma anz : M.a ≠ 0 := norm_ne_zero_iff.mp (by rw [M.unit];norm_num)

lemma imageV : Q.V = P.V.image M.e := by
  ext y
  obtain ⟨x,rfl⟩ := M.e.surjective y
  rw [M.verts,mem_image]
  exact ⟨fun h => ⟨x,h,rfl⟩,by rintro ⟨z,hz,he⟩; exact M.e.injective he ▸ hz⟩

include M in
lemma card : Q.V.card = P.V.card := by
  rw [M.imageV,card_image_of_injective _ M.e.injective]

lemma D_map (x y z : ℂ) :
    D (M.e y-M.e x) (M.e z-M.e x) =
      if M.b then -D (y-x) (z-x) else D (y-x) (z-x) := by
  have h : M.a.re * M.a.re + M.a.im * M.a.im = 1 := by
    change normSq M.a = _
    rw [normSq_eq_norm_sq,M.unit];norm_num
  rw [M.diff,M.diff]
  split <;> simp only [D_val,mul_re,mul_im,conj_re,conj_im]
  · linear_combination -((y-x).re*(z-x).im - (y-x).im*(z-x).re) * h
  · linear_combination ((y-x).re*(z-x).im - (y-x).im*(z-x).re) * h

def act (p : ℂ × ℂ) : ℂ × ℂ := if M.b then (M.e p.2,M.e p.1) else (M.e p.1,M.e p.2)

lemma injective : Function.Injective M.act := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  simp only [act] at he
  split at he <;> simp_all only [Prod.mk.injEq, M.e.injective.eq_iff, and_comm]

lemma edge {x y : ℂ} (h : P.Edge x y) : M.act (x,y) ∈ Q.E := by
  have hx := (M.verts _).mpr h.left
  have hy := (M.verts _).mpr h.right
  have hn := M.e.injective.ne h.ne
  unfold act
  split
  next hb =>
    refine Poly.inE.mpr ⟨hy,hx,hn.symm,?_⟩
    intro z hz
    obtain ⟨w,rfl⟩ := M.e.surjective z
    change 0 ≤ D (M.e x-M.e y) (M.e w-M.e y)
    rw [turn_rev,M.D_map,hb,if_pos rfl,neg_neg]
    exact h.side ((M.verts _).mp hz)
  next hb =>
    refine Poly.inE.mpr ⟨hx,hy,hn,?_⟩
    intro z hz
    obtain ⟨w,rfl⟩ := M.e.surjective z
    change 0 ≤ D (M.e y-M.e x) (M.e w-M.e x)
    rw [M.D_map,if_neg hb]
    exact h.side ((M.verts _).mp hz)

lemma imageE : Q.E = P.E.image M.act := by
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hz
    exact M.edge (Poly.inE.mp hab)
  · rw [card_image_of_injective _ M.injective, P.E_card,Q.E_card,M.card]

lemma sum {A : Type} [AddCommMonoid A] (F : ℂ × ℂ → A) :
    ∑ p ∈ Q.E, F p = ∑ p ∈ P.E, F (M.act p) := by
  rw [M.imageE,sum_image M.injective.injOn]


def rot (z : ℂ) : ℂ := if M.b then -M.a * conj z else M.a * z

lemma step (p : ℂ × ℂ) : (M.act p).2 - (M.act p).1 = M.rot (p.2-p.1) := by
  unfold act rot
  split
  next h =>
    change M.e p.1 - M.e p.2 = _
    rw [← neg_sub (M.e p.2),M.diff,h,if_pos rfl,neg_mul]
  next h =>
    change M.e p.2 - M.e p.1 = _
    rw [M.diff,if_neg h]

lemma rot_norm (z : ℂ) : ‖M.rot z‖ = ‖z‖ := by
  unfold rot
  split <;> simp [M.unit]

lemma rot_smul (r : ℝ) (z : ℂ) : M.rot (r • z) = r • M.rot z := by
  unfold rot
  split <;> simp [Complex.real_smul] <;> ring

end Motion
end OddTile
end

/-! ## Balance of each individual tile -/

noncomputable section
namespace OddTile
open Complex Finset
open scoped Classical ComplexConjugate

def wt (x : G) (d : ℂ) : ℝ := if d = 0 then 0 else valAt x (key d)

lemma wt_neg (x : G) (d : ℂ) : wt x (-d) = -wt x d := by
  by_cases hd : d = 0
  · simp [wt,hd]
  rw [wt,wt,if_neg hd,if_neg (neg_ne_zero.mpr hd),key_neg hd,valAt_neg]

def flux (P : Poly) (x : G) : ℝ :=
  ∑ e ∈ P.E, ‖e.2-e.1‖ * wt x (dir (e.2-e.1))

def balanced (P : Poly) := ∀ x : G, flux P x = 0

lemma flux_finite (P : Poly) : (Function.support (flux P)).Finite := by
  let s := P.E.image fun e => key (dir (e.2-e.1))
  refine (s.finite_toSet.union (s.finite_toSet.image fun t => m*t)).subset ?_
  intro x hx
  by_contra hn
  apply hx
  apply sum_eq_zero
  intro e he
  let d := dir (e.2-e.1)
  have hd : key d ∈ s := mem_image.mpr ⟨e,he,rfl⟩
  have h1 : key d ≠ x := fun h => hn (Or.inl (h ▸ hd))
  have h2 : key d ≠ m*x := fun h => hn (Or.inr ⟨key d,hd,by dsimp only; rw [h,mmx]⟩)
  change ‖_‖ * wt x d = 0
  simp [wt,valAt,h1,h2]

def Motion.coeff {P Q : Poly} (M : Motion P Q) :=
  if M.b then key (-M.a) else (key M.a)⁻¹

lemma Motion.val_rot {P Q : Poly} (M : Motion P Q) (d : ℂ) (hd : ‖d‖ = 1) (x : G) :
    valAt x (key (M.rot d)) = valAt (move M.coeff M.b x) (key d) := by
  have hn := norm_ne_zero_iff.mp (show ‖d‖ ≠ 0 by rw [hd]; norm_num)
  unfold rot move coeff
  split
  next h =>
    have hc : conj d ≠ 0 := by rw [← inv_eq_conj hd]; exact inv_ne_zero hn
    rw [key_mul (neg_ne_zero.mpr M.anz) hc,key_conj hd,← div_eq_mul_inv,valAt_ref]
  next h =>
    rw [key_mul M.anz hn,valAt_rot]

lemma Motion.flux_move {P Q : Poly} (M : Motion P Q) (x : G) :
    flux Q x = flux P (move M.coeff M.b x) := by
  unfold flux
  rw [M.sum]
  apply sum_congr rfl
  intro p hp
  have hn := sub_ne_zero.mpr (Poly.inE.mp hp).ne.symm
  have he : dir (M.rot (p.2-p.1)) = M.rot (dir (p.2-p.1)) := by
    rw [dir,dir,M.rot_norm,M.rot_smul]
  have ht := dir_norm hn
  have ht' : M.rot (dir (p.2-p.1)) ≠ 0 := norm_ne_zero_iff.mp (by rw [M.rot_norm,ht]; simp)
  rw [M.step,M.rot_norm,he,wt,wt,if_neg ht',if_neg (dir_ne hn),M.val_rot _ ht]

namespace Tiling
variable {ι : Type} [Fintype ι] (A : Tiling ι)

lemma all_balanced (ho : Odd (Fintype.card ι)) {P : Poly} (hs : balanced A.S)
    (M : ∀ i, Motion P (A.T i)) : ∀ i, balanced (A.T i) := by
  have h0 : balanced P := by
    apply odd_cancel noOdd (fun i => (M i).coeff) (fun i => (M i).b)
      (fun _ => true) ho (flux P) (flux_finite P)
    intro x
    have h := (A.lengths (wt x) (wt_neg x)).trans (hs x)
    change ∑ i, flux (A.T i) x = 0 at h
    simp_rw [fun i => (M i).flux_move x] at h
    exact h
  intro i x
  rw [(M i).flux_move]
  exact h0 _

end Tiling
end OddTile
end

/-! ## Descending rays at a vertex -/

noncomputable section
namespace OddTile
open Complex Finset
open scoped Classical

lemma exist_generic (V : Finset ℂ) : ∃ h : Form, Set.InjOn h (V : Set ℂ) := by
  let B := (V ×ˢ V).image fun p => (p.1.re - p.2.re)/(p.2.im - p.1.im)
  obtain ⟨t,ht⟩ := B.finite_toSet.exists_notMem
  refine ⟨reCLM + t • imCLM, ?_⟩
  intro a ha b hb e
  change a.re+t*a.im = b.re+t*b.im at e
  by_cases hi : a.im = b.im
  · rw [hi] at e; exact Complex.ext (add_right_cancel e) hi
  exact (ht (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,
    (div_eq_iff (sub_ne_zero.mpr (Ne.symm hi))).mpr (by dsimp;linarith)⟩)).elim

namespace Poly
variable {P : Poly} {x d e : ℂ} {f h : Form}

def Peak (P : Poly) (h : Form) (x : ℂ) : Prop :=
  x ∈ P.V ∧ ∀ y ∈ P.V, h y ≤ h x

def Rim (P : Poly) (x d : ℂ) := P.Ray x d (D d) ∨ P.Ray x d (-D d)

lemma Rim.touch (hr : P.Rim x d) : P.Touch x d := hr.elim And.left And.left

lemma Ray.rim (hr : P.Ray x d f) (hd : d ≠ 0) (hf : f ≠ 0) (he : f d = 0) :
    P.Rim x d := by
  obtain ⟨z,hz,h1⟩ := hr.strict hf
  rcases le_total 0 (D d (z-x)) with hg|hg
  · left; refine ⟨hr.1,fun p hp => ?_⟩
    have hh := kerMul hd he (D_self d) (z-x) (p-x)
    exact nonneg_of_mul_nonneg_right ((mul_nonneg (hr.2 p hp) hg).trans hh.ge) h1
  · right; refine ⟨hr.1,fun p hp => neg_nonneg.mpr ?_⟩
    have hh := kerMul hd he (D_self d) (z-x) (p-x)
    exact nonpos_of_mul_nonpos_right (hh.le.trans (mul_nonpos_of_nonneg_of_nonpos (hr.2 p hp) hg)) h1

lemma Ray.top (hr : P.Ray x d f) (he : f d = 0) (hd : h d < 0) (hlo : h e < 0)
    (hfe : 0 < f e)
    (hsep : ∃ l : Form, l ≠ 0 ∧ l e ≤ 0 ∧ ∀ p ∈ P.body, 0 ≤ l (p-x)) :
    P.Peak h x := by
  have dn : d ≠ 0 := by intro eq; simp [eq] at hd
  have fn : f ≠ 0 := by intro eq; simp [eq] at hfe
  obtain ⟨l,hl,hneg,hle⟩ := hsep
  have hld : 0 < l d := by
    have h1 := hr.1.le hle
    refine h1.lt_of_ne ?_
    intro hz
    obtain ⟨z,hz',hp⟩ := Ray.strict (P := P) ⟨hr.1,hle⟩ hl
    have hh := kerMul dn he hz.symm e (z-x)
    exact (mul_pos hfe hp).not_ge (hh.le.trans (mul_nonpos_of_nonneg_of_nonpos (hr.2 z hz') hneg))
  have hmax : ∀ p ∈ P.body, h (p-x) ≤ 0 := by
    intro p hp
    let k := h d • l - l d • h
    have hk : k d = 0 := by change h d*l d - l d*h d = 0; ring
    have kpos : 0 ≤ k e := by
      change 0 ≤ h d*l e - l d*h e
      exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hld.le hlo.le).trans
        (mul_nonneg_of_nonpos_of_nonpos hd.le hneg))
    have hi := kerMul dn he hk e (p-x)
    have hx : 0 ≤ h d*l (p-x) - l d*h (p-x) :=
      nonneg_of_mul_nonneg_right ((mul_nonneg (hr.2 p hp) kpos).trans hi.ge) hfe
    exact nonpos_of_mul_nonpos_right ((sub_nonneg.mp hx).trans
      (mul_nonpos_of_nonpos_of_nonneg hd.le (hle _ hp))) hld
  refine ⟨?_,fun p hp => sub_nonpos.mp (by rw [← map_sub];exact hmax p (mem hp))⟩
  by_contra hx
  have hh := (hr.flat dn fn he hx).1
  have h' := hh.le (f := -h) (fun p hp => neg_nonneg.mpr (hmax _ hp))
  change 0 ≤ -h (-d) at h'
  rw [map_neg,neg_neg] at h'
  exact hd.not_ge h'

end Poly

namespace Tiling
variable {ι : Type} [Fintype ι] (A : Tiling ι) {x y z d e : ℂ} {f h : Form}

def Bar (x d : ℂ) := ∃ i, (A.T i).Rim x d

omit [Fintype ι] in
lemma Bar.guard {A : Tiling ι} (hr : A.Bar x e) (he : e ≠ 0) (i : ι) (hx : x ∈ (A.T i).body) :
    ∃ l : Form, l ≠ 0 ∧ l e ≤ 0 ∧ ∀ p ∈ (A.T i).body, 0 ≤ l (p-x) := by
  obtain ⟨j,hj⟩ := hr
  by_cases hij : i = j
  · subst j
    rcases hj with hg|hg
    · exact ⟨D e,D_ne he,(D_self _).le,hg.2⟩
    · exact ⟨-D e,neg_ne_zero.mpr (D_ne he),by simp,hg.2⟩
  obtain ⟨l,hl,ha,hb⟩ := Poly.separation (A.disj i j hij) hx hj.touch.1
  exact ⟨l,hl,neg_nonneg.mp (hj.touch.le (f := -l) (fun p hp => neg_nonneg.mpr (hb p hp))),ha⟩

lemma bar_outer (hr : A.S.Rim x d) : A.Bar x d := by
  rcases hr with hr|hr
  · obtain ⟨i,h⟩ := A.tile_ray hr; exact ⟨i,Or.inl h⟩
  · obtain ⟨i,h⟩ := A.tile_ray hr; exact ⟨i,Or.inr h⟩

omit [Fintype ι] in
lemma bar_touch (hr : A.Bar x d) : A.S.Touch x d := by
  obtain ⟨i,h⟩ := hr
  exact A.sub_touch h.touch

lemma front (hr : A.Bar x d) (hg : A.Bar x e) (hd : h d < 0) (he : h e < 0)
    (hp : 0 < D d e) : ∃ i, (A.T i).Ray x d (D d) ∧ (A.T i).Peak h x := by
  have hn : d ≠ 0 := by intro eq; simp [eq] at hd
  have en : e ≠ 0 := by intro eq; simp [eq] at he
  have h1 : ∃ i, (A.T i).Ray x d (D d) := by
    obtain ⟨i,hi⟩ := hr
    rcases hi with hi|hi
    · exact ⟨i,hi⟩
    have hs : ¬A.S.Ray x d (-D d) := by
      intro hs
      exact hp.not_ge (neg_nonneg.mp ((A.bar_touch hg).le hs.2))
    simpa using A.opposite hn (neg_ne_zero.mpr (D_ne hn)) (by simp) hi hs
  obtain ⟨i,hi⟩ := h1
  exact ⟨i,hi,hi.top (D_self _) hd he hp (hg.guard en i hi.1.1)⟩

def Link (x y : ℂ) :=
  ∃ P ∈ insert A.S (Set.range A.T), x ∈ P.body ∧ y ∈ P.body ∧
    ∃ f : Form, f ≠ 0 ∧ f (y-x) = 0 ∧ ∀ p ∈ P.body, 0 ≤ f (p-x)

omit [Fintype ι] in
lemma Link.symm {A : Tiling ι} (h : A.Link x y) : A.Link y x := by
  obtain ⟨P,hP,hx,hy,f,hf,he,hh⟩ := h
  refine ⟨P,hP,hy,hx,f,hf,by rw [← neg_sub y x,map_neg,he,neg_zero],fun p hp => ?_⟩
  rw [show p-y = p-x-(y-x) by abel,map_sub,he,sub_zero]
  exact hh p hp

omit [Fintype ι] in
lemma edge_link {P : Poly} (hp : P ∈ insert A.S (Set.range A.T)) (h : P.Edge x y) :
    A.Link x y :=
  ⟨P,hp,Poly.mem h.left,Poly.mem h.right,D (y-x),D_ne (sub_ne_zero.mpr h.ne.symm),
    D_self _,h.start.2⟩

lemma Link.bar {A : Tiling ι} (h : A.Link x y) (hne : y ≠ x) : A.Bar x (y-x) := by
  obtain ⟨P,hP,hx,hy,f,hf,he,hh⟩ := h
  have hr : P.Ray x (y-x) f := ⟨⟨hx,1,one_pos,by rw [one_smul,add_sub_cancel];exact hy⟩,hh⟩
  have hm := hr.rim (sub_ne_zero.mpr hne) hf he
  rcases hP with rfl|⟨i,rfl⟩
  · exact A.bar_outer hm
  · exact ⟨i,hm⟩

omit [Fintype ι] in
lemma Link.split {A : Tiling ι} (h : A.Link x y) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (he : z-x = r • (y-x)) : A.Link z y := by
  obtain ⟨P,hP,hx,hy,f,hf,h0,hh⟩ := h
  have hz : z ∈ P.body := by
    have := seg_in P.convex hx hy hr hr'
    rwa [← he,add_sub_cancel] at this
  have h1 : f (z-x) = 0 := by rw [he,map_smul,h0,smul_zero]
  have h2 : ∀ p, f (p-z) = f (p-x) := by
    intro p
    rw [show p-z = p-x-(z-x) by abel,map_sub,h1,sub_zero]
  exact ⟨P,hP,hz,hy,f,hf,by rw [h2,h0],fun p hp => by rw [h2];exact hh p hp⟩

omit [Fintype ι] in
lemma Link.collinear {A : Tiling ι} (hy : A.Link x y) (hz : A.Link x z)
    (h1 : h (y-x) < 0) (h2 : h (z-x) < 0) (hc : D (y-x) (z-x) = 0) :
    A.Link y z := by
  rcases le_total (h (y-x)) (h (z-x)) with hle|hle
  · exact (hy.split (div_nonneg_of_nonpos h2.le h1.le)
      ((div_le_one_of_neg h1).mpr hle) (D_zero_smul hc h1.ne)).symm
  · rw [D_swap,neg_eq_zero] at hc
    exact hz.split (div_nonneg_of_nonpos h1.le h2.le)
      ((div_le_one_of_neg h2).mpr hle) (D_zero_smul hc h2.ne)

end Tiling
end OddTile
end

/-! ## Construction of a common potential by increasing height -/

noncomputable section
namespace OddTile
open Complex Finset
open scoped Classical

lemma fan_const (h : Form) (x : ℂ) (B : Finset ℂ) (F : ℂ → ℂ)
    (hl : ∀ y ∈ B, h (y-x) < 0)
    (he : ∀ y ∈ B, ∀ z ∈ B, D (y-x) (z-x) = 0 → F y = F z)
    (hs : ∀ y ∈ B, ∀ z ∈ B, 0 < D (y-x) (z-x) →
      ∃ w ∈ B, 0 < D (y-x) (w-x) ∧ F y = F w) :
    ∃ a, ∀ y ∈ B, F y = a := by
  by_cases hn : B.Nonempty
  · obtain ⟨b,hb⟩ := id hn
    let r := -(b-x)
    have hp : 0 < h r := by dsimp only [r]; rw [map_neg]; exact neg_pos.mpr (hl b hb)
    let s := fun y => D r (y-x) / h (y-x)
    have ht : ∀ y ∈ B, ∀ z ∈ B, s y < s z ↔ 0 < D (y-x) (z-x) := by
      intro y hy z hz
      dsimp only [s]
      rw [
        ← neg_div_neg_eq (D r (y-x)), ← neg_div_neg_eq (D r (z-x)),
        div_lt_div_iff₀ (neg_pos.mpr (hl y hy)) (neg_pos.mpr (hl z hz)),
        ← mul_pos_iff_of_pos_right hp, D_form, D_swap (y-x),D_swap (z-x)]
      constructor <;> intro H <;> linarith
    obtain ⟨a,ha,hmax⟩ := exists_max_image _ s hn
    refine ⟨F a,?_⟩
    by_contra! hn'
    let C := B.filter fun y => F y ≠ F a
    obtain ⟨y,hy,hmy⟩ := exists_max_image C s (by
      obtain ⟨u,hu,hne⟩ := hn'; exact ⟨u,mem_filter.mpr ⟨hu,hne⟩⟩)
    obtain ⟨hy',hne⟩ := mem_filter.mp hy
    have hlt : s y < s a := by
      refine (hmax y hy').lt_of_ne ?_
      intro hh
      apply hne
      apply he y hy' a ha
      apply le_antisymm
      · exact not_lt.mp (mt (ht _ hy' _ ha).mpr hh.not_lt)
      · rw [D_swap]
        exact neg_nonneg.mpr (not_lt.mp (mt (ht _ ha _ hy').mpr hh.symm.not_lt))
    obtain ⟨w,hw,hd,hw'⟩ := hs y hy' a ha ((ht _ hy' _ ha).mp hlt)
    exact ((ht _ hy' _ hw).mpr hd).not_ge (hmy w (mem_filter.mpr ⟨hw,hw' ▸ hne⟩))
  · exact ⟨0,fun y hy => (hn ⟨y,hy⟩).elim⟩

namespace Tiling
variable {ι : Type} [Fintype ι] (A : Tiling ι)
variable (h : Form) (Δ : ℂ → ℂ)
variable (inj : Set.InjOn h (A.verts : Set ℂ))
variable (odd : ∀ w, Δ (-w) = -Δ w)
variable (col : ∀ u v, D u v = 0 → Δ (v-u) = Δ v - Δ u)
variable (closed : ∀ i, ∑ e ∈ (A.T i).E, Δ (e.2-e.1) = 0)

def FitsBelow (g : ℂ → ℂ) (x : ℂ) :=
  ∀ y ∈ A.verts, ∀ z ∈ A.verts, h y < h x → h z < h x →
    A.Link y z → g z - g y = Δ (z-y)

include inj odd closed in
lemma across (x : ℂ) (g : ℂ → ℂ) (hg : A.FitsBelow h Δ g x)
    {i : ι} (hp : (A.T i).Peak h x) {b c : ℂ}
    (hb : (A.T i).Edge x b) (hc : (A.T i).Edge c x) :
    g b - Δ (b-x) = g c - Δ (c-x) := by
  let F := fun e : ℂ × ℂ => (g e.2-g e.1) - Δ (e.2-e.1)
  have hx := A.tverts i hp.1
  have hlt : ∀ p ∈ (A.T i).V, p ≠ x → h p < h x := by
    intro p hm hn
    exact (hp.2 _ hm).lt_of_ne fun e => hn (inj (A.tverts i hm) hx e)
  have hh : ∑ e ∈ ({(x,b),(c,x)} : Finset (ℂ × ℂ)), F e = 0 := by
    have hsub : ({(x,b),(c,x)} : Finset (ℂ × ℂ)) ⊆ (A.T i).E := by
      simp only [insert_subset_iff, singleton_subset_iff,Poly.inE]
      exact ⟨hb,hc⟩
    rw [sum_subset hsub]
    · dsimp only [F]
      rw [sum_sub_distrib, Poly.telescope,closed,sub_zero]
    · rintro ⟨a,d⟩ hm hn
      have hd : (A.T i).Edge a d := Poly.inE.mp hm
      have h1 : a ≠ x := by
        rintro rfl
        exact hn (mem_insert.mpr (Or.inl (Prod.ext rfl (hd.unique hb))))
      have h2 : d ≠ x := by
        rintro rfl
        exact hn (mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext (hd.unique' hc) rfl))))
      exact sub_eq_zero.mpr (hg _ (A.tverts i hd.left) _ (A.tverts i hd.right)
        (hlt _ hd.left h1) (hlt _ hd.right h2)
        (A.edge_link (Set.mem_insert_of_mem _ (Set.mem_range_self _)) hd))
  rw [sum_insert (by simp [hb.ne.symm]),sum_singleton] at hh
  dsimp only [F] at hh
  rw [← neg_sub c x,odd] at hh
  linear_combination (norm := abel) hh

include inj odd col closed in
lemma next_value (x : ℂ) (hx : x ∈ A.verts) (g : ℂ → ℂ) (hg : A.FitsBelow h Δ g x) :
    ∃ a, ∀ y ∈ A.verts, h y < h x → A.Link x y → g y - Δ (y-x) = a := by
  let B := A.verts.filter fun y => h y < h x ∧ A.Link x y
  have h1 : ∀ y ∈ B, h (y-x) < 0 := fun y hy => by
    rw [map_sub]; exact sub_neg.mpr (mem_filter.mp hy).2.1
  let F := fun y => g y - Δ (y-x)
  have h2 : ∀ y ∈ B, ∀ z ∈ B, D (y-x) (z-x) = 0 → F y = F z := by
    intro y hy z hz he
    obtain ⟨my,ly,ey⟩ := mem_filter.mp hy
    obtain ⟨mz,lz,ez⟩ := mem_filter.mp hz
    have eq := hg _ my _ mz ly lz (ey.collinear ez (h1 _ hy) (h1 _ hz) he)
    have he' := col _ _ he
    rw [sub_sub_sub_cancel_right] at he'
    rw [he'] at eq
    dsimp [F]
    linear_combination (norm := abel) -eq
  have h3 : ∀ y ∈ B, ∀ z ∈ B, 0 < D (y-x) (z-x) →
      ∃ w ∈ B, 0 < D (y-x) (w-x) ∧ F y = F w := by
    intro y hy z hz hh
    obtain ⟨my,ly,ey⟩ := mem_filter.mp hy
    obtain ⟨mz,lz,ez⟩ := mem_filter.mp hz
    have yn := ne_of_apply_ne h ly.ne
    have zn := ne_of_apply_ne h lz.ne
    obtain ⟨i,hr,hp⟩ := A.front (ey.bar yn) (ez.bar zn) (h1 _ hy) (h1 _ hz) hh
    obtain ⟨t,ht,hb⟩ := hr.at_start (sub_ne_zero.mpr yn) hp.1
    obtain ⟨c,hc⟩ := (Poly.both hp.1).2
    have hmem : (A.T i) ∈ insert A.S (Set.range A.T) :=
      Set.mem_insert_of_mem _ (Set.mem_range_self _)
    have hb' : x+t • (y-x) ∈ B := by
      exact mem_filter.mpr ⟨A.tverts i hb.right,
        (hp.2 _ hb.right).lt_of_ne (fun e => hb.ne.symm (inj (A.tverts i hb.right) hx e)),
        A.edge_link hmem hb⟩
    have hc' : c ∈ B := by
      exact mem_filter.mpr ⟨A.tverts i hc.left,
        (hp.2 _ hc.left).lt_of_ne (fun e => hc.ne (inj (A.tverts i hc.left) hx e)),
        (A.edge_link hmem hc).symm⟩
    have hpos := hb.strict hc.left hc.ne.symm (fun e => hb.no_rev (e.symm ▸ hc))
    rw [add_sub_cancel_left,D_smul] at hpos
    exact ⟨c,hc',pos_of_mul_pos_right hpos ht.le,
      (h2 _ hy _ hb' (by rw [add_sub_cancel_left,map_smul,D_self,smul_zero])).trans
        (A.across h Δ inj odd closed x g hg hp hb hc)⟩
  obtain ⟨a,ha⟩ := fan_const h x B F h1 h2 h3
  exact ⟨a,fun y hy ly ey => ha y (mem_filter.mpr ⟨hy,ly,ey⟩)⟩


include inj odd col closed in
lemma integrate : ∃ g : ℂ → ℂ, ∀ x ∈ A.verts, ∀ y ∈ A.verts, A.Link x y →
    g y - g x = Δ (y-x) := by
  have haux : ∀ W : Finset ℂ, W ⊆ A.verts →
      (∀ x ∈ W, ∀ y ∈ A.verts, h y < h x → y ∈ W) →
      ∃ g : ℂ → ℂ, ∀ x ∈ W, ∀ y ∈ W, A.Link x y → g y - g x = Δ (y-x) := by
    intro W
    induction W using Finset.strongInductionOn
    · rename_i W ih
      intro hs hdown
      by_cases hn : W.Nonempty
      · obtain ⟨x,hx,hm⟩ := exists_max_image W h hn
        have hlow : ∀ y ∈ W.erase x, h y < h x := by
          intro y hy
          obtain ⟨hne,hy'⟩ := mem_erase.mp hy
          exact (hm y hy').lt_of_ne fun e => hne (inj (hs hy') (hs hx) e)
        have hif : ∀ z ∈ A.verts, h z < h x → z ∈ W.erase x :=
          fun z hz hlt => mem_erase.mpr ⟨ne_of_apply_ne h hlt.ne, hdown x hx z hz hlt⟩
        obtain ⟨g,hg⟩ := ih (W.erase x) (erase_ssubset hx) ((erase_subset _ _).trans hs)
          (fun y hy z hz hlt => hif _ hz (hlt.trans (hlow _ hy)))
        have hfit : A.FitsBelow h Δ g x := fun y hy z hz ly lz =>
          hg _ (hif _ hy ly) _ (hif _ hz lz)
        obtain ⟨a,ha⟩ := A.next_value h Δ inj odd col closed x (hs hx) g hfit
        refine ⟨fun y => if y = x then a else g y, ?_⟩
        intro y hy z hz he
        dsimp only
        by_cases ey : y = x
        · subst y
          by_cases ez : z = x
          · subst z
            have hh := col 0 0 (D_self _)
            simpa using hh.symm
          · rw [if_neg ez,if_pos rfl, ← ha z (hs hz) (hlow z (mem_erase.mpr ⟨ez,hz⟩)) he]
            abel
        · by_cases ez : z = x
          · subst z
            rw [if_pos rfl,if_neg ey,← ha y (hs hy) (hlow y (mem_erase.mpr ⟨ey,hy⟩)) he.symm,
              ← neg_sub y x,odd]
            abel
          · rw [if_neg ey,if_neg ez]
            exact hg _ (mem_erase.mpr ⟨ey,hy⟩) _ (mem_erase.mpr ⟨ez,hz⟩) he
      · exact ⟨0, fun x hx => (hn ⟨x,hx⟩).elim⟩
  exact haux _ (Subset.refl _) (fun _ _ _ hy _ => hy)

end Tiling
end OddTile
end

/-! ## Additive changes of length -/

noncomputable section
namespace OddTile
open Complex Finset
open scoped Classical

def disp (φ : ℝ →+ ℝ) (v : ℂ → ℂ) (z : ℂ) := φ ‖z‖ • v (dir z)

lemma project_col (φ : ℝ →+ ℝ) (v : ℂ → ℂ) (hv : ∀ d, v (-d) = -v d)
    (u w : ℂ) (hc : D u w = 0) :
    disp φ v (w-u) = disp φ v w - disp φ v u := by
  by_cases hu : u = 0
  · simp [hu,disp]
  obtain ⟨g,hg⟩ := dual_one hu
  obtain ⟨t,rfl⟩ : ∃ t : ℝ, w = t • u :=
    ⟨_,D_zero_smul hc (show g u ≠ 0 by simp [hg])⟩
  have hp : ∀ t : ℝ, 0 < t → disp φ v (t • u) = φ (t*‖u‖) • v (dir u) := by
    intro r hr
    rw [disp,norm_smul,Real.norm_eq_abs,abs_of_pos hr,dir_smul hr]
  have hall : ∀ t : ℝ, disp φ v (t • u) = φ (t*‖u‖) • v (dir u) := by
    intro r
    rcases lt_trichotomy r 0 with hr|hr|hr
    · have h1 := hp (-r) (neg_pos.mpr hr)
      rw [neg_smul,neg_mul,map_neg,neg_smul,disp,norm_neg,dir_neg,hv,smul_neg,neg_inj] at h1
      exact h1
    · simp [hr,disp]
    · exact hp _ hr
  rw [show t • u - u = (t-1) • u by module, hall,hall,sub_mul,one_mul,map_sub, sub_smul]
  rfl

namespace Tiling
variable {ι : Type} [Fintype ι] (A : Tiling ι)

lemma project (φ : ℝ →+ ℝ) (v : ℂ → ℂ) (hv : ∀ d, v (-d) = -v d)
    (closed : ∀ i, ∑ e ∈ (A.T i).E, disp φ v (e.2-e.1) = 0) :
    ∃ g : ℂ → ℂ, (∀ P ∈ insert A.S (Set.range A.T), ∀ e ∈ P.E,
      g e.2 - g e.1 = disp φ v (e.2-e.1)) ∧ ∑ i, area g (A.T i) = area g A.S := by
  obtain ⟨h,hh⟩ := exist_generic A.verts
  have ho : ∀ w, disp φ v (-w) = -disp φ v w := fun w => by
    rw [disp,dir_neg,hv,norm_neg,smul_neg]; rfl
  obtain ⟨g,hg⟩ := A.integrate h _ hh ho (project_col φ v hv) closed
  have he : ∀ P ∈ insert A.S (Set.range A.T), ∀ e ∈ P.E,
      g e.2 - g e.1 = disp φ v (e.2-e.1) := by
    intro P hp e he
    have hs : P.V ⊆ A.verts := by
      rcases hp with rfl|⟨i,rfl⟩
      · exact A.sverts
      · exact A.tverts i
    have hh := Poly.inE.mp he
    exact hg _ (hs hh.left) _ (hs hh.right) (A.edge_link hp hh)
  exact ⟨g,he,A.areas φ v hv g he⟩

end Tiling
end OddTile
end

/-! ## Projection onto the two axis classes -/

noncomputable section
namespace OddTile
open Complex Finset
open scoped Classical

def axis (x : G) (z : ℂ) : ℝ := ‖z‖ * wt x (dir z)

def axes (d : ℂ) : ℂ := (wt 1 d : ℂ) + (wt j d : ℂ) * I

lemma axes_odd (d : ℂ) : axes (-d) = -axes d := by
  simp [axes,wt_neg]; ring

lemma wt_cases (x : G) (d : ℂ) : wt x d = 0 ∨ wt x d = 1 ∨ wt x d = -1 := by
  unfold wt valAt
  split_ifs <;> norm_num

lemma axis_scale (φ : ℝ →+ ℝ) (x : G) (z : ℂ) :
    φ (axis x z) = φ ‖z‖ * wt x (dir z) := by
  unfold axis
  rcases wt_cases x (dir z) with he|he|he <;> simp [he]

lemma disp_axes (φ : ℝ →+ ℝ) (z : ℂ) :
    disp φ axes z = (φ (axis 1 z) : ℂ) + (φ (axis j z) : ℂ)*I := by
  rw [axis_scale,axis_scale,disp,axes,Complex.real_smul]
  push_cast
  ring

lemma closed_axes {P : Poly} (hb : balanced P) (φ : ℝ →+ ℝ) :
    ∑ e ∈ P.E, disp φ axes (e.2-e.1) = 0 := by
  simp_rw [disp_axes]
  rw [sum_add_distrib,← sum_mul,← Complex.ofReal_sum,← Complex.ofReal_sum,← map_sum,← map_sum]
  have hh : ∀ x, ∑ e ∈ P.E, axis x (e.2-e.1) = 0 := hb
  rw [hh,hh];simp

def models (g : ℂ → ℂ) (φ : ℝ →+ ℝ) (P : Poly) : Prop :=
  ∀ e ∈ P.E, g e.2 - g e.1 = disp φ axes (e.2-e.1)

lemma models.re {g : ℂ → ℂ} {φ : ℝ →+ ℝ} {P : Poly} (h : models g φ P)
    {a b : ℂ} (he : P.Edge a b) : (g b).re - (g a).re = φ (axis 1 (b-a)) := by
  have hh : g b-g a = disp φ axes (b-a) := h (a,b) (Poly.inE.mpr he)
  rw [← sub_re,hh,disp_axes];simp

lemma models.im {g : ℂ → ℂ} {φ : ℝ →+ ℝ} {P : Poly} (h : models g φ P)
    {a b : ℂ} (he : P.Edge a b) : (g b).im - (g a).im = φ (axis j (b-a)) := by
  have hh : g b-g a = disp φ axes (b-a) := h (a,b) (Poly.inE.mpr he)
  rw [← sub_im,hh,disp_axes];simp

end OddTile
end

/-! ## Extracting a pair of separated sides from nonzero area -/

noncomputable section
namespace OddTile
open Complex Finset
open scoped Classical

def InPair (x y : G) : Prop := y = x ∨ y = m*x

lemma InPair.refl (x : G) : InPair x x := Or.inl rfl
lemma InPair.symm {x y : G} (h : InPair x y) : InPair y x := by
  rcases h with rfl|rfl
  · exact .refl _
  · exact Or.inr (mmx _).symm
lemma InPair.trans {x y z : G} (h : InPair x y) (k : InPair y z) : InPair x z := by
  rcases h with rfl|rfl
  · exact k
  · rcases k with rfl|rfl
    · exact Or.inr rfl
    · exact Or.inl (mmx _)
lemma InPair.mul {x y : G} (h : InPair x y) (c : G) : InPair (c*x) (c*y) := by
  rcases h with rfl|rfl
  · exact .refl _
  · exact Or.inr (mul_left_comm _ _ _)
lemma InPair.inv {x y : G} (h : InPair x y) : InPair x⁻¹ y⁻¹ := by
  rcases h with rfl|rfl
  · exact .refl _
  · exact Or.inr (by rw [mul_inv_rev,m_inv,mul_comm])

lemma InPair.ne : ¬ InPair 1 j := by
  rintro (h|h)
  · exact j_ne h
  · rw [mul_one] at h; exact j_nm h

lemma InPair.jx {x y : G} (h : InPair x y) : InPair (j*x) (j*y) := h.mul j

def tag (z : ℂ) := key (dir z)

lemma axis_val {z : ℂ} (hz : z ≠ 0) (x : G) : axis x z = ‖z‖ * valAt x (tag z) := by
  rw [axis,wt,if_neg (dir_ne hz)]; rfl

lemma axis_self {z : ℂ} (hz : z ≠ 0) : axis (tag z) z = ‖z‖ := by
  rw [axis_val hz,valAt_self,mul_one]

lemma axis_ne_iff {z : ℂ} (hz : z ≠ 0) (x : G) :
    axis x z ≠ 0 ↔ InPair x (tag z) := by
  rw [axis_val hz,mul_ne_zero_iff, and_iff_right (norm_ne_zero_iff.mpr hz)]
  constructor
  · intro h
    by_contra hn
    exact h (by simp [valAt,show tag z ≠ x from fun e => hn (Or.inl e),
      show tag z ≠ m*x from fun e => hn (Or.inr e)])
  · rintro (he|he)
    · rw [he,valAt_self]; norm_num
    · rw [he,valAt_neg,valAt_self];norm_num

lemma axis_pair {z : ℂ} {x : G} (h : axis x z ≠ 0) : InPair x (tag z) := by
  by_cases hz : z = 0
  · simp [hz,axis] at h
  exact (axis_ne_iff hz x).mp h

lemma axis_disjoint {x y : G} (h : ¬ InPair x y) {z : ℂ} (hz : axis x z ≠ 0) :
    axis y z = 0 := by
  by_contra hn
  exact h ((axis_pair hz).trans (axis_pair hn).symm)

lemma opposite_pair {x : G} {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hn : axis x u ≠ 0) (he : axis x u + axis x v = 0) :
    ‖u‖ = ‖v‖ ∧ tag v = m*tag u := by
  have hv' : axis x v ≠ 0 := by intro h; rw [h,add_zero] at he; exact hn he
  have hu' := axis_pair hn
  have hv'' := axis_pair hv'
  rw [axis_val hu,axis_val hv] at he
  have pu := norm_pos_iff.mpr hu
  have pv := norm_pos_iff.mpr hv
  rcases hu' with h1|h1 <;> rcases hv'' with h2|h2 <;>
    simp only [h1,h2,valAt_self,valAt_neg,mmx] at he ⊢ <;>
    constructor <;> first | trivial | linarith

lemma turns {x y : G} (h : (x = 1 ∧ y = j) ∨ (x = j ∧ y = 1)) :
    ¬InPair x y ∧ InPair (j*x) y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [mul_one]; exact ⟨InPair.ne,.refl _⟩
  · rw [jj];exact ⟨fun h => InPair.ne h.symm,Or.inr mm.symm⟩

def part (P : Poly) (x : G) := P.E.filter fun e => axis x (e.2-e.1) ≠ 0

lemma small_axis {P : Poly} (hq : P.V.card ≤ 5) :
    (part P 1).card ≤ 2 ∨ (part P j).card ≤ 2 := by
  have hd : Disjoint (part P 1) (part P j) := by
    rw [Finset.disjoint_left]
    intro e he he'
    exact (mem_filter.mp he').2 (axis_disjoint InPair.ne (mem_filter.mp he).2)
  have hs : part P 1 ∪ part P j ⊆ P.E :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have h := card_le_card hs
  rw [card_union_of_disjoint hd,P.E_card] at h
  omega

variable {P : Poly} {g : ℂ → ℂ}

lemma area_re (hg : models g (AddMonoidHom.id ℝ) P) :
    Tiling.area g P =
      -∑ e ∈ P.E, ((g e.1).im + (g e.2).im) * axis 1 (e.2-e.1) := by
  have ht := P.telescope (fun a => (g a).re * (g a).im)
  rw [eq_neg_iff_add_eq_zero,← ht]
  unfold Tiling.area
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have hh : (g e.2).re-(g e.1).re = axis 1 (e.2-e.1) := hg.re (Poly.inE.mp he)
  rw [← hh,D_val];ring

lemma area_im (hg : models g (AddMonoidHom.id ℝ) P) :
    Tiling.area g P = ∑ e ∈ P.E, ((g e.1).re + (g e.2).re) * axis j (e.2-e.1) := by
  have ht := P.telescope (fun a => (g a).re * (g a).im)
  symm; rw [← sub_eq_zero,← ht]
  unfold Tiling.area
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro e he
  have hh : (g e.2).im-(g e.1).im = axis j (e.2-e.1) := hg.im (Poly.inE.mp he)
  rw [← hh,D_val];ring

structure Pattern (P : Poly) (x y : G) (a b c d : ℂ) : Prop where
  turn : InPair (j*x) y
  ab : P.Edge a b
  cd : P.Edge c d
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  act : axis x (b-a) ≠ 0
  sum : axis x (b-a) + axis x (d-c) = 0
  between : P.Edge b c → axis y (c-b) ≠ 0
  between' : P.Edge d a → axis y (a-d) ≠ 0
  rest : ∀ u v, P.Edge u v → u ≠ a → u ≠ c → axis x (v-u) = 0

lemma select_two (hb : balanced P) {x y : G}
    (ht : (x = 1 ∧ y = j) ∨ (x = j ∧ y = 1)) (hl : (part P x).card ≤ 2)
    (V : ℂ → ℝ) (hV : ∀ a b, P.Edge a b → V b - V a = axis y (b-a))
    (hn : ∑ e ∈ P.E, (V e.1+V e.2)*axis x (e.2-e.1) ≠ 0) :
    ∃ a b c d, Pattern P x y a b c d := by
  have hz : ∑ e ∈ P.E, axis x (e.2-e.1) = 0 := hb x
  have aux : ∀ r : ℝ, ∃ e ∈ P.E, axis x (e.2-e.1) ≠ 0 ∧ V e.1+V e.2 ≠ r := by
    intro r
    by_contra! h
    apply hn
    calc
      _ = ∑ e ∈ P.E, r*axis x (e.2-e.1) := by
        apply sum_congr rfl
        intro e he
        by_cases hs : axis x (e.2-e.1) = 0
        · simp [hs]
        rw [h e he hs]
      _ = 0 := by rw [← mul_sum,hz,mul_zero]
  obtain ⟨⟨a,b⟩,hab,hu,_⟩ := aux 0
  obtain ⟨⟨c,d⟩,hcd,hv,hne⟩ := aux (V a+V b)
  have ha : P.Edge a b := Poly.inE.mp hab
  have hc : P.Edge c d := Poly.inE.mp hcd
  change axis x (b-a) ≠ 0 at hu
  change axis x (d-c) ≠ 0 at hv
  change V c + V d ≠ V a + V b at hne
  have h1 := (sub_eq_zero.mp ((hV a b ha).trans (axis_disjoint (turns ht).1 hu)))
  have h2 := (sub_eq_zero.mp ((hV c d hc).trans (axis_disjoint (turns ht).1 hv)))
  have hac : a ≠ c := fun h => hne (by rw [h1,h2,h])
  have had : a ≠ d := fun h => hne (by rw [h1,h,h2])
  have hbc : b ≠ c := fun h => hne (by rw [← h1,h,h2])
  have hbd : b ≠ d := fun h => hne (by rw [← h1,h,← h2])
  have hsub : ({(a,b),(c,d)} : Finset (ℂ × ℂ)) ⊆ part P x := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨hab,hu⟩,mem_filter.mpr ⟨hcd,hv⟩⟩
  have hEq : part P x = {(a,b),(c,d)} :=
    (eq_of_subset_of_card_le hsub (by simpa [hac] using hl)).symm
  have hsum : ∑ e ∈ part P x, axis x (e.2-e.1) = 0 := by
    refine (sum_subset (filter_subset _ _) ?_).trans hz
    intro e he h
    exact not_ne_iff.mp (fun ne => h (mem_filter.mpr ⟨he,ne⟩))
  rw [hEq,sum_insert (by simp [hac]),sum_singleton] at hsum
  refine ⟨a,b,c,d,(turns ht).2,ha,hc,hac,had,hbc,hbd,hu,hsum,?_,?_,?_⟩
  · intro he h0
    have h3 := (hV _ _ he).trans h0
    exact hne (by linarith)
  · intro he h0
    have h3 := (hV _ _ he).trans h0
    exact hne (by linarith)
  · intro u v he he1 he2
    by_contra h
    have hm : (u,v) ∈ part P x := mem_filter.mpr ⟨Poly.inE.mpr he,h⟩
    simp [hEq,he1,he2] at hm

lemma some_pattern (hb : balanced P) (hq : P.V.card ≤ 5) (hg : models g (AddMonoidHom.id ℝ) P)
    (ha : Tiling.area g P ≠ 0) :
    ∃ x y a b c d, Pattern P x y a b c d := by
  rcases small_axis hq with h|h
  · rw [area_re hg,neg_ne_zero] at ha
    exact ⟨1,j,select_two hb (Or.inl ⟨rfl,rfl⟩) h (fun z => (g z).im)
      (fun _ _ he => hg.im he) ha⟩
  · rw [area_im hg] at ha
    exact ⟨j,1,select_two hb (Or.inr ⟨rfl,rfl⟩) h (fun z => (g z).re)
      (fun _ _ he => hg.re he) ha⟩

end OddTile
end

/-! ## The possible cyclic orders of four or five sides -/

noncomputable section
namespace OddTile
open Complex Finset
open scoped Classical

namespace Pattern
variable {P : Poly} {x y : G} {a b c d : ℂ} (p : Pattern P x y a b c d)

include p in
lemma rev : Pattern P x y c d a b := by
  have hn : axis x (d-c) ≠ 0 := by
    intro he
    exact p.act (by simpa [he] using p.sum)
  exact ⟨p.turn,p.cd,p.ab,p.ac.symm,p.bc.symm,p.ad.symm,p.bd.symm,hn,
    (add_comm _ _).trans p.sum,p.between',p.between,fun u v h hn hm => p.rest u v h hm hn⟩

include p in
lemma short (hq : P.V.card ≤ 5) : P.Edge b c ∨ P.Edge d a := by
  by_contra! h
  obtain ⟨e,he⟩ := (Poly.both p.ab.right).1
  obtain ⟨f,hf⟩ := (Poly.both p.cd.right).1
  have ha : a ≠ e := fun k => p.ab.no_rev (k.symm ▸ he)
  have hd : d ≠ e := by
    rintro rfl
    exact p.bc (he.unique' p.cd)
  have hc : c ≠ e := fun k => h.1 (k.symm ▸ he)
  have hf1 : a ≠ f := fun k => h.2 (k.symm ▸ hf)
  have hf2 : b ≠ f := by
    rintro rfl
    exact p.ad (p.ab.unique' hf)
  have hf3 : c ≠ f := fun k => p.cd.no_rev (k.symm ▸ hf)
  have hef : e ≠ f := fun k => p.bd (he.unique' (k.symm ▸ hf))
  have hs : ({a,b,c,d,e,f} : Finset ℂ) ⊆ P.V := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨p.ab.left,p.ab.right,p.cd.left,p.cd.right,he.right,hf.right⟩
  have hh := (card_le_card hs).trans hq
  simp [p.ab.ne,p.ac,p.ad,p.bc,p.bd,p.cd.ne,ha,hd,hc,hf1,hf2,hf3,he.ne,hf.ne,hef] at hh

include p in
lemma complete (hq : P.V.card ≤ 5) (hbc : P.Edge b c) :
    (P.Edge d a ∧ P.V = {a,b,c,d}) ∨
    (∃ e, P.Edge d e ∧ P.Edge e a ∧ e ∉ ({a,b,c,d} : Finset ℂ) ∧ P.V = {a,b,c,d,e}) := by
  have key : ∀ z ∈ P.V, z ∉ ({a,b,c,d} : Finset ℂ) → P.V = {a,b,c,d,z} := by
    intro z hz hn
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨p.ab.left,p.ab.right,p.cd.left,p.cd.right,hz⟩
    · simp only [mem_insert,mem_singleton,not_or] at hn
      simp [p.ab.ne,p.ac,p.ad,p.bc,p.bd,p.cd.ne,Ne.symm hn.1,Ne.symm hn.2.1,
        Ne.symm hn.2.2.1,Ne.symm hn.2.2.2,hq]
  have out : ∀ z w, P.Edge z w → z ≠ a → z ≠ b → z ≠ c → w ≠ b ∧ w ≠ c ∧ w ≠ d := by
    intro z w hw h1 h2 h3
    exact ⟨fun e => h1 ((show P.Edge z b from e ▸ hw).unique' p.ab),
      fun e => h2 ((show P.Edge z c from e ▸ hw).unique' hbc),
      fun e => h3 ((show P.Edge z d from e ▸ hw).unique' p.cd)⟩
  by_cases h : P.Edge d a
  · refine Or.inl ⟨h,?_⟩
    apply Subset.antisymm
    · intro z hz
      by_contra hn
      have hv := key z hz hn
      simp only [mem_insert,mem_singleton,not_or] at hn
      obtain ⟨w,hw⟩ := (Poly.both hz).1
      have hw1 : w ≠ a := fun e => hn.2.2.2 ((show P.Edge z a from e ▸ hw).unique' h)
      obtain ⟨hw2,hw3,hw4⟩ := out z w hw hn.1 hn.2.1 hn.2.2.1
      have hm := hw.right
      simp [hv,hw1,hw2,hw3,hw4,hw.ne.symm] at hm
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨p.ab.left,p.ab.right,p.cd.left,p.cd.right⟩
  obtain ⟨e,he⟩ := (Poly.both p.cd.right).1
  have h1 : e ≠ a := fun k => h (k ▸ he)
  obtain ⟨h2,h3,h4⟩ := out d e he p.ad.symm p.bd.symm p.cd.ne.symm
  have hn : e ∉ ({a,b,c,d} : Finset ℂ) := by simp [h1,h2,h3,h4]
  have hv := key _ he.right hn
  refine Or.inr ⟨e,he,?_,hn,hv⟩
  obtain ⟨f,hf⟩ := (Poly.both he.right).1
  obtain ⟨hf2,hf3,hf4⟩ := out e f hf h1 h2 h3
  have hm := hf.right
  simp [hv,hf2,hf3,hf4,hf.ne.symm] at hm
  exact hm ▸ hf

include p in
lemma color (hbc : P.Edge b c) :
    ‖b-a‖ = ‖d-c‖ ∧ tag (d-c) = m * tag (b-a) ∧ InPair (j*tag (b-a)) (tag (c-b)) := by
  have hop := opposite_pair (sub_ne_zero.mpr p.ab.ne.symm)
    (sub_ne_zero.mpr p.cd.ne.symm) p.act p.sum
  exact ⟨hop.1,hop.2,(axis_pair p.act).jx.symm.trans (p.turn.trans (axis_pair (p.between hbc)))⟩

end Pattern

lemma edgeSum {P : Poly} {A : Type} [AddCommMonoid A]
    (F : ℂ × ℂ → A) {V : Finset ℂ} (hv : P.V = V)
    (f : ℂ → ℂ) (hf : ∀ a ∈ V, P.Edge a (f a)) :
    ∑ e ∈ P.E, F e = ∑ a ∈ V, F (a,f a) := by
  rw [← hv, ← P.fst_img,sum_image P.fst_inj]
  apply sum_congr rfl
  intro e he
  have h := Poly.inE.mp he
  exact congrArg F (Prod.ext rfl (h.unique (hf _ (hv ▸ h.left))))

lemma ordered_pattern {P : Poly} {g : ℂ → ℂ} (hb : balanced P) (hq : P.V.card ≤ 5)
    (hg : models g (AddMonoidHom.id ℝ) P) (ha : Tiling.area g P ≠ 0) :
    ∃ x y a b c d, Pattern P x y a b c d ∧ P.Edge b c := by
  obtain ⟨x,y,a,b,c,d,p⟩ := some_pattern hb hq hg ha
  rcases p.short hq with h|h
  · exact ⟨x,y,a,b,c,d,p,h⟩
  · exact ⟨x,y,c,d,a,b,p.rev,h⟩


namespace Pattern
variable {P : Poly} {x y : G} {a b c d e : ℂ} (p : Pattern P x y a b c d)
include p

lemma edges4 (hbc : P.Edge b c) (hda : P.Edge d a) (hv : P.V = {a,b,c,d}) :
    P.E = {(a,b),(b,c),(c,d),(d,a)} := by
  symm
  apply eq_of_subset_of_card_le
  · simp only [insert_subset_iff,singleton_subset_iff,Poly.inE]
    exact ⟨p.ab,hbc,p.cd,hda⟩
  rw [P.E_card,hv]
  simp [p.ab.ne,p.ac,p.ad,p.bc,p.bd,p.cd.ne]

lemma sum4 {R : Type} [AddCommMonoid R] (hbc : P.Edge b c) (hda : P.Edge d a)
    (hv : P.V = {a,b,c,d}) (F : ℂ × ℂ → R) :
    ∑ z ∈ P.E, F z = F (a,b) + (F (b,c) + (F (c,d) + F (d,a))) := by
  rw [p.edges4 hbc hda hv]
  simp [p.ab.ne,p.ac,p.ad,p.bc,p.bd,p.cd.ne]

lemma edges5 (hbc : P.Edge b c) (hde : P.Edge d e) (hea : P.Edge e a)
    (hn : e ∉ ({a,b,c,d} : Finset ℂ)) (hv : P.V = {a,b,c,d,e}) :
    P.E = {(a,b),(b,c),(c,d),(d,e),(e,a)} := by
  symm
  apply eq_of_subset_of_card_le
  · simp only [insert_subset_iff,singleton_subset_iff,Poly.inE]
    exact ⟨p.ab,hbc,p.cd,hde,hea⟩
  rw [P.E_card,hv]
  simp only [mem_insert,mem_singleton,not_or] at hn
  simp [p.ab.ne,p.ac,p.ad,p.bc,p.bd,p.cd.ne,hea.ne.symm,Ne.symm hn.2.1,
    Ne.symm hn.2.2.1,hde.ne]

lemma sum5 {R : Type} [AddCommMonoid R] (hbc : P.Edge b c) (hde : P.Edge d e)
    (hea : P.Edge e a) (hn : e ∉ ({a,b,c,d} : Finset ℂ)) (hv : P.V = {a,b,c,d,e})
    (F : ℂ × ℂ → R) :
    ∑ z ∈ P.E, F z = F (a,b) + (F (b,c) + (F (c,d) + (F (d,e) + F (e,a)))) := by
  rw [p.edges5 hbc hde hea hn hv]
  simp only [mem_insert,mem_singleton,not_or] at hn
  simp [p.ab.ne,p.ac,p.ad,p.bc,p.bd,p.cd.ne,hea.ne.symm,Ne.symm hn.2.1,
    Ne.symm hn.2.2.1,hde.ne]

end Pattern
end OddTile
end

/-! ## The other three sides of a pentagon -/

noncomputable section
namespace OddTile
open Complex Finset
open scoped Classical

lemma axis_opp {u w : ℂ} (hu : u ≠ 0) (hw : w ≠ 0) (he : ‖u‖ = ‖w‖)
    (ht : tag w = m*tag u) (x : G) : axis x w = -axis x u := by
  rw [axis_val hu,axis_val hw,he,ht,valAt_neg,mul_neg]

lemma partner {u v w : ℂ} (hu : u ≠ 0)
    (hb : ∀ k, axis k u + axis k v + axis k w = 0) :
    InPair (tag u) (tag v) ∨ InPair (tag u) (tag w) := by
  by_contra! h
  have h1 := hb (tag u)
  have hv : axis (tag u) v = 0 := Classical.byContradiction fun hh => h.1 (axis_pair hh)
  have hw : axis (tag u) w = 0 := Classical.byContradiction fun hh => h.2 (axis_pair hh)
  rw [axis_self hu,hv,hw,add_zero,add_zero] at h1
  exact norm_ne_zero_iff.mpr hu h1

lemma triangle_pair {u v w : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hb : ∀ k, axis k u + axis k v + axis k w = 0) :
    InPair (tag u) (tag v) ∧ InPair (tag u) (tag w) := by
  have h1 := partner hu hb
  have h2 := partner (v := u) (w := w) hv (fun k => by rw [add_comm (axis k v)];exact hb k)
  have h3 := partner (v := u) (w := v) hw (fun k => by
    rw [add_assoc, add_comm];exact hb k)
  rcases h1 with h1|h1
  · exact ⟨h1,h3.elim InPair.symm (fun h => h1.trans h.symm)⟩
  · exact ⟨h2.elim InPair.symm (fun h => h1.trans h.symm),h1⟩

structure Five (P : Poly) (x y : G) (a b c d e : ℂ) : Prop extends Pattern P x y a b c d where
  mid : P.Edge b c
  de : P.Edge d e
  ea : P.Edge e a
  extra : e ∉ ({a,b,c,d} : Finset ℂ)
  vertices : P.V = {a,b,c,d,e}

namespace Five
variable {P : Poly} {x y : G} {a b c d e : ℂ} (p : Five P x y a b c d e)
include p

lemma triple (hb : balanced P) (k : G) :
    axis k (c-b) + axis k (e-d) + axis k (a-e) = 0 := by
  have hh : ∑ z ∈ P.E, axis k (z.2-z.1) = 0 := hb k
  rw [p.sum5 p.mid p.de p.ea p.extra p.vertices] at hh
  dsimp only at hh
  obtain ⟨h1,h2,_⟩ := p.color p.mid
  rw [axis_opp (sub_ne_zero.mpr p.ab.ne.symm) (sub_ne_zero.mpr p.cd.ne.symm) h1 h2] at hh
  linarith

lemma colors (hb : balanced P) :
    InPair (tag (c-b)) (tag (e-d)) ∧ InPair (tag (c-b)) (tag (a-e)) :=
  triangle_pair (sub_ne_zero.mpr p.mid.ne.symm) (sub_ne_zero.mpr p.de.ne.symm)
    (sub_ne_zero.mpr p.ea.ne.symm) (p.triple hb)

end Five

def RationalLen (l : ℝ) := ∃ q : ℚ, (q:ℝ) = l

lemma rat_len {l : ℝ} (h : ∀ φ : ℝ →+ ℝ, φ 1 ≠ 0 → φ l ≠ 0) : RationalLen l := by
  have hm : (1 : ℝ) ∈ Submodule.span ℚ ({l} : Set ℝ) := by
    by_contra hn
    obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem hn
    let t := (algebraMap ℚ ℝ).toAddMonoidHom.comp f.toAddMonoidHom
    have h1 : t 1 ≠ 0 := by
      change algebraMap ℚ ℝ (f 1) ≠ 0
      simpa using hf
    have hl : f l = 0 := hk (Submodule.subset_span (Set.mem_singleton l))
    exact h t h1 (by change algebraMap ℚ ℝ (f l) = _; rw [hl,map_zero])
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp hm
  rw [Rat.smul_def] at hq
  exact ⟨q⁻¹,by rw [Rat.cast_inv]; exact inv_eq_of_mul_eq_one_right hq⟩

lemma RationalLen.div {a b : ℝ} (ha : RationalLen a) (hb : RationalLen b) :
    RationalLen (a/b) := by
  obtain ⟨p,rfl⟩ := ha
  obtain ⟨q,rfl⟩ := hb
  exact ⟨p/q,by push_cast; rfl⟩

lemma RationalLen.axis {z : ℂ} (h : RationalLen ‖z‖) (x : G) :
    RationalLen (OddTile.axis x z) := by
  obtain ⟨q,hq⟩ := h
  unfold OddTile.axis
  rcases wt_cases x (dir z) with e|e|e
  · exact ⟨0,by simp [e]⟩
  · exact ⟨q,by simp [e,hq]⟩
  · exact ⟨-q,by simp [e,hq]⟩

end OddTile
end

/-! ## Vanishing of all congruent areas when a key length is killed -/

noncomputable section
namespace OddTile
open Complex Finset
open scoped Classical ComplexConjugate

lemma axes_tag {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (h : tag u = tag v) :
    axes (dir u) = axes (dir v) := by
  have h1 : ∀ x, wt x (dir u) = wt x (dir v) := by
    intro x
    rw [wt,wt,if_neg (dir_ne hu),if_neg (dir_ne hv)]
    exact congrArg (valAt x) h
  simp only [axes,h1]

lemma axes_opposite {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (h : tag v = m*tag u) :
    axes (dir v) = -axes (dir u) := by
  have hh : tag v = tag (-u) := by rw [h,tag,tag,dir_neg,key_neg (dir_ne hu)]
  rw [axes_tag hv (neg_ne_zero.mpr hu) hh,dir_neg,axes_odd]

lemma disp_opp (φ : ℝ →+ ℝ) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : tag v = m*tag u) (he : ‖u‖ = ‖v‖) :
    disp φ axes v = -disp φ axes u := by
  rw [disp,disp,axes_opposite hu hv h,he,smul_neg]

lemma disp_pair (φ : ℝ →+ ℝ) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hh : InPair (tag u) (tag v)) :
    D (disp φ axes u) (disp φ axes v) = 0 := by
  rw [disp,disp,D_smul,map_smul,smul_eq_mul]
  rcases hh with h|h
  · rw [axes_tag hv hu h,D_self,mul_zero,mul_zero]
  · rw [axes_opposite hu hv h,map_neg,D_self,neg_zero,mul_zero,mul_zero]

namespace Motion

variable {P Q : Poly} (M : Motion P Q) {u v : ℂ}

lemma rot_ne (hu : u ≠ 0) : M.rot u ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [M.rot_norm]; exact norm_ne_zero_iff.mpr hu)

lemma rot_tag (hu : u ≠ 0) : tag (M.rot u) =
    if M.b then key (-M.a) / tag u else key M.a * tag u := by
  have hh : dir (M.rot u) = M.rot (dir u) := by
    rw [dir,dir,M.rot_norm,M.rot_smul]
  rw [tag,hh,rot]
  split
  · have hn : conj (dir u) ≠ 0 := by rw [← inv_eq_conj (dir_norm hu)]; exact inv_ne_zero (dir_ne hu)
    rw [key_mul (neg_ne_zero.mpr M.anz) hn,key_conj (dir_norm hu),div_eq_mul_inv];rfl
  · rw [key_mul M.anz (dir_ne hu)]; rfl

lemma rot_opp (hu : u ≠ 0) (hv : v ≠ 0) (h : tag v = m * tag u) :
    tag (M.rot v) = m*tag (M.rot u) := by
  rw [M.rot_tag hu,M.rot_tag hv,h]
  split
  · simp only [div_eq_mul_inv,mul_inv_rev,m_inv]; ac_rfl
  · exact mul_left_comm _ _ _

lemma rot_pair (hu : u ≠ 0) (hv : v ≠ 0) (h : InPair (tag u) (tag v)) :
    InPair (tag (M.rot u)) (tag (M.rot v)) := by
  rw [M.rot_tag hu,M.rot_tag hv]
  split
  · simp only [div_eq_mul_inv]; exact h.inv.mul _
  · exact h.mul _


lemma pull (φ : ℝ →+ ℝ) (g : ℂ → ℂ) (hg : models g φ Q)
    {a b : ℂ} (h : P.Edge a b) :
    (g ∘ M.e) b - (g ∘ M.e) a = (if M.b then (-1:ℝ) else 1) • disp φ axes (M.rot (b-a)) := by
  have hh := hg _ (M.edge h)
  rw [M.step] at hh
  unfold act at hh
  split at hh
  next he =>
    rw [he,if_pos rfl,neg_one_smul,← hh,neg_sub];rfl
  next he =>
    rw [if_neg he,one_smul];exact hh

lemma area_zero (g : ℂ → ℂ) (h : Tiling.area (g ∘ M.e) P = 0) : Tiling.area g Q = 0 := by
  unfold Tiling.area at *
  rw [M.sum]
  by_cases he : M.b = true
  · simp only [act,if_pos he]
    simp_rw [fun p : ℂ × ℂ => D_swap (g (M.e p.2)) (g (M.e p.1))]
    simp only [Function.comp_apply] at h
    rw [sum_neg_distrib,h,neg_zero]
  · simp only [act,if_neg he]
    exact h

end Motion

namespace Five
variable {P Q : Poly} {x y : G} {a b c d e : ℂ} (p : Five P x y a b c d e)

include p

lemma area_formula (g : ℂ → ℂ) (he : g d-g c = -(g b-g a)) :
    Tiling.area g P = 2*D (g b-g a) (g c-g b) + D (g e-g d) (g a-g e) := by
  unfold Tiling.area
  rw [p.sum5 p.mid p.de p.ea p.extra p.vertices]
  dsimp only
  have hh : g d = -(g b-g a)+g c := sub_eq_iff_eq_add.mp he
  rw [hh]
  simp only [D_val,sub_re,sub_im,add_re,add_im,neg_re,neg_im]
  ring

lemma vanish (hb : balanced P) (M : Motion P Q) (g : ℂ → ℂ) (φ : ℝ →+ ℝ)
    (hg : models g φ Q) (hk : φ ‖b-a‖ = 0 ∨ φ ‖c-b‖ = 0) : Tiling.area g Q = 0 := by
  have hu := sub_ne_zero.mpr p.ab.ne.symm
  have hv := sub_ne_zero.mpr p.cd.ne.symm
  obtain ⟨hl,ht,_⟩ := p.color p.mid
  have he : (g ∘ M.e) d - (g ∘ M.e) c = -((g ∘ M.e) b - (g ∘ M.e) a) := by
    rw [M.pull φ g hg p.ab,M.pull φ g hg p.cd,
      disp_opp φ (M.rot_ne hu) (M.rot_ne hv) (M.rot_opp hu hv ht)
        (by rw [M.rot_norm,M.rot_norm,hl]),smul_neg]
  apply M.area_zero
  rw [p.area_formula _ he,M.pull φ g hg p.ab,M.pull φ g hg p.mid,
    M.pull φ g hg p.de,M.pull φ g hg p.ea]
  have h1 := sub_ne_zero.mpr p.de.ne.symm
  have h2 := sub_ne_zero.mpr p.ea.ne.symm
  have hc := (p.colors hb).1.symm.trans (p.colors hb).2
  have hs := disp_pair φ (M.rot_ne h1) (M.rot_ne h2) (M.rot_pair h1 h2 hc)
  rw [D_smul,D_smul,map_smul,map_smul,hs,smul_zero,mul_zero,add_zero]
  rcases hk with hh|hh
  · rw [disp,M.rot_norm,hh,zero_smul]
    simp [D]
  · simp [disp,M.rot_norm,hh]

end Five
end OddTile
end

/-! ## Normalizing the pentagon and ruling it out -/

noncomputable section
namespace OddTile
open Complex Finset
open scoped Classical

lemma as_odd_root {z d : ℂ} (hz : z ≠ 0) (hd : d ≠ 0) (h : key (dir z) = key d) :
    ∃ u, IsOddRoot u ∧ z = (‖z‖:ℂ)*d*u := by
  refine ⟨_,(key_eq (dir_ne hz) hd).mp h,?_⟩
  rw [mul_assoc,mul_div_cancel₀ _ hd,← Complex.real_smul,len_dir]

lemma as_signed {z d : ℂ} (hz : z ≠ 0) (hd : d ≠ 0) (h : InPair (key d) (tag z)) :
    ∃ u, IsOddRoot u ∧ z = (axis (key d) z : ℂ)*d*u := by
  rw [axis_val hz]
  rcases h with h|h
  · rw [h,valAt_self,mul_one]
    exact as_odd_root hz hd h
  · rw [h,valAt_neg,valAt_self,mul_neg_one,Complex.ofReal_neg,neg_mul,← mul_neg]
    exact as_odd_root hz (neg_ne_zero.mpr hd) (by rw [key_neg hd]; exact h)

lemma root_distinct {Z W d u v : ℂ} {r s : ℝ} (hu : u = (r:ℂ)*d*W) (hv : v = (s:ℂ)*d*Z)
    (hh : D u v ≠ 0) : Z ≠ W := by
  rintro rfl
  apply hh
  rw [hu,hv,mul_assoc,mul_assoc (s:ℂ),← Complex.real_smul,← Complex.real_smul,D_smul,
    map_smul,D_self,smul_zero,mul_zero]

lemma pent_closure {u v w s t : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hs : s ≠ 0) (ht : t ≠ 0) (hd : D s t ≠ 0)
    (he : ‖u‖ = ‖w‖) (how : tag w = m * tag u) (hov : InPair (j*tag u) (tag v))
    (hos : InPair (tag v) (tag s)) (hot : InPair (tag v) (tag t))
    (hb : ∀ k, axis k v + axis k s + axis k t = 0)
    (hclose : u + v + w + s + t = 0)
    (hL : RationalLen ‖u‖) (hM : RationalLen ‖v‖) : False := by
  let A := dir u
  let B := I*A
  have na : A ≠ 0 := dir_ne hu
  have nb : B ≠ 0 := mul_ne_zero I_ne_zero na
  have ha : key B = j*tag u := key_mul I_ne_zero na
  rw [← ha] at hov
  obtain ⟨U,hU,eU⟩ := as_odd_root hw (neg_ne_zero.mpr na)
    (by rw [key_neg na];exact how)
  obtain ⟨V,hV,eV⟩ := as_signed hv nb hov
  obtain ⟨W,hW,eW⟩ := as_signed hs nb (hov.trans hos)
  obtain ⟨Z,hZ,eZ⟩ := as_signed ht nb (hov.trans hot)
  have hzw := root_distinct eW eZ hd
  have nL := norm_ne_zero_iff.mpr hu
  have nv := (axis_ne_iff hv _).mpr hov
  have ns := (axis_ne_iff hs _).mpr (hov.trans hos)
  have nt := (axis_ne_iff ht _).mpr (hov.trans hot)
  obtain ⟨q,hq⟩ := (hM.axis (key B)).div hL
  let r := -axis (key B) s / ‖u‖
  have hn : q ≠ 0 := by
    have hi : (q:ℝ) ≠ 0 := hq.symm ▸ div_ne_zero nv nL
    exact_mod_cast hi
  have hr : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr ns) nL
  have mv : axis (key B) v = (q:ℝ) * ‖u‖ := ((eq_div_iff nL).mp hq).symm
  have ms : axis (key B) s = -r * ‖u‖ := by
    rw [neg_mul]; exact (neg_eq_iff_eq_neg.mp ((eq_div_iff nL).mp (show r = _ from rfl)).symm)
  have mt : axis (key B) t = -((q:ℝ)-r) * ‖u‖ := by
    have ht' := hb (key B)
    rw [mv,ms] at ht'
    linarith
  have hc : (q:ℝ) ≠ r := by intro eq; rw [mt,eq,sub_self,neg_zero,zero_mul] at nt; exact nt rfl
  apply pentagon_impossible hU hV hW hZ hzw hn hr hc
  have eA : u = (‖u‖:ℂ)*A := by rw [← Complex.real_smul];exact (len_dir u).symm
  rw [← he] at eU
  rw [mv] at eV
  rw [ms] at eW
  rw [mt] at eZ
  push_cast at eV eW eZ
  have hsum : (‖u‖:ℂ)*A + (q:ℂ)*‖u‖*B*V + (‖u‖:ℂ)*(-A)*U +
      (-(r:ℂ))*‖u‖*B*W + (-((q:ℂ)-(r:ℂ)))*‖u‖*B*Z = 0 := by
    rw [← eA,← eV,← eU,← eW,← eZ];exact hclose
  apply mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr nL) na)
  dsimp only [B] at hsum
  linear_combination hsum

namespace Five
variable {P : Poly} {x y : G} {a b c d e : ℂ} (p : Five P x y a b c d e)
include p

lemma exclude (hb : balanced P)
    (witness : ∀ φ : ℝ →+ ℝ, φ 1 ≠ 0 → ∃ Q : Poly, Nonempty (Motion P Q) ∧
      ∃ g : ℂ → ℂ, models g φ Q ∧ Tiling.area g Q ≠ 0) : False := by
  have hk : ∀ φ : ℝ →+ ℝ, φ 1 ≠ 0 → φ ‖b-a‖ ≠ 0 ∧ φ ‖c-b‖ ≠ 0 := by
    intro φ h
    obtain ⟨Q,⟨M⟩,g,hg,hn⟩ := witness _ h
    exact ⟨fun he => hn (p.vanish hb M g φ hg (Or.inl he)),
      fun he => hn (p.vanish hb M g φ hg (Or.inr he))⟩
  obtain ⟨h1,h2,h3⟩ := p.color p.mid
  have hp := p.de.strict p.ab.left p.ad.symm p.ea.ne
  have hd : D (e-d) (a-e) ≠ 0 := by
    rw [show a-e = a-d-(e-d) by abel,map_sub,D_self,sub_zero]
    exact hp.ne'
  exact pent_closure (sub_ne_zero.mpr p.ab.ne.symm) (sub_ne_zero.mpr p.mid.ne.symm)
    (sub_ne_zero.mpr p.cd.ne.symm) (sub_ne_zero.mpr p.de.ne.symm) (sub_ne_zero.mpr p.ea.ne.symm)
    hd h1 h2 h3 (p.colors hb).1 (p.colors hb).2 (p.triple hb) (by abel)
    (rat_len fun φ h => (hk φ h).1) (rat_len fun φ h => (hk φ h).2)

end Five
end OddTile
end

/-! ## Extremal parallel sides in a tiling by parallelograms -/

noncomputable section
namespace OddTile
open Complex Finset
open scoped Classical ComplexConjugate

def Axial (z : ℂ) := z.re = 0 ∨ z.im = 0

lemma Axial.shrink {z : ℂ} {t : ℝ} (h : Axial (t • z)) (ht : 0 < t) : Axial z := by
  simpa [Axial,smul_re,smul_im,smul_eq_mul,ht.ne'] using h

def Grid (P : Poly) := ∀ a b, P.Edge a b → Axial (b-a)
def Para (P : Poly) := ∀ a b, P.Edge a b → ∃ c d, P.Edge c d ∧ d-c = -(b-a)

lemma Motion.para {P Q : Poly} (M : Motion P Q) (hp : Para P) : Para Q := by
  intro a b h
  have hm : (a,b) ∈ Q.E := Poly.inE.mpr h
  rw [M.imageE] at hm
  obtain ⟨⟨x,y⟩,hxy,he⟩ := mem_image.mp hm
  obtain ⟨c,d,hcd,heq⟩ := hp _ _ (Poly.inE.mp hxy)
  refine ⟨_,_,Poly.inE.mp (M.edge hcd),?_⟩
  have hh := M.step (x,y)
  rw [he] at hh
  change b-a = M.rot (y-x) at hh
  rw [M.step,hh]
  change M.rot (d-c) = -M.rot (y-x)
  rw [heq]
  unfold rot
  split <;> simp <;> ring

lemma Para.extend {P : Poly} (hp : Para P) {x d : ℂ} (hd : d ≠ 0)
    (hr : P.Ray x d (-D d)) :
    ∃ a b, P.Edge a b ∧ D d a < D d x ∧ ∃ t : ℝ, 0 < t ∧ b-a = t • d := by
  obtain ⟨s,t,hs,ht,he⟩ := hr.backward hd
  obtain ⟨a,b,hab,h⟩ := hp _ _ he
  have hm : x-s • d-(x+t • d) = (-(s+t)) • d := by module
  rw [hm,neg_smul,neg_neg] at h
  have h1 : x+t • d ≠ a := by
    rintro rfl
    have hn := he.unique hab
    rw [← hn, hm,neg_smul] at h
    exact smul_ne_zero (add_pos_of_nonneg_of_pos hs ht).ne' hd (neg_eq_self.mp h)
  have h2 : x-s • d ≠ a := by
    intro e
    rw [← e] at h hab
    have hb : b = x+t • d := by
      calc
        b = (b-(x-s • d)) + (x-s • d) := by abel
        _ = _ := by rw [h]; module
    exact he.no_rev (hb ▸ hab)
  have hpos := he.strict hab.left h1 h2
  rw [hm,D_smul,neg_mul,show a-(x+t • d) = (a-x)-t • d by abel,map_sub,map_smul,
    D_self,smul_zero,sub_zero,map_sub] at hpos
  have hu := add_pos_of_nonneg_of_pos hs ht
  refine ⟨a,b,hab,?_,s+t,hu,h⟩
  by_contra! hh
  exact hpos.not_ge (neg_nonpos.mpr (mul_nonneg hu.le (sub_nonneg.mpr hh)))

lemma Tiling.grid {ι : Type} [Fintype ι] (A : Tiling ι) (hs : Grid A.S)
    (hp : ∀ i, Para (A.T i)) (i : ι) : Grid (A.T i) := by
  intro a b he
  let u := b-a
  let V := A.verts.filter (fun x => ∃ j y, (A.T j).Edge x y ∧ ∃ r : ℝ, 0 < r ∧ y-x = r • u)
  have h0 : V.Nonempty := ⟨a,mem_filter.mpr ⟨A.tverts i he.left,i,b,he,1,one_pos,by rw [one_smul]⟩⟩
  obtain ⟨x,hx,hmin⟩ := exists_min_image V (D u) h0
  obtain ⟨_,j,y,hxy,r,hr,heq⟩ := mem_filter.mp hx
  have hn := sub_ne_zero.mpr hxy.ne.symm
  by_cases h : A.S.Ray x (y-x) (D (y-x))
  · obtain ⟨s,t,hs',ht,hst⟩ := h.forward hn
    have hh := hs _ _ hst
    rw [show x+t • (y-x)-(x-s • (y-x)) = (s+t) • (y-x) by module,heq] at hh
    exact (hh.shrink (add_pos_of_nonneg_of_pos hs' ht)).shrink hr
  obtain ⟨k,hk⟩ := A.opposite hn (D_ne hn) (D_self _) hxy.start h
  obtain ⟨c,d,hcd,hl,t,ht,he'⟩ := (hp k).extend hn hk
  rw [heq,D_smul,D_smul] at hl
  rw [heq,smul_smul] at he'
  have hc : c ∈ V := mem_filter.mpr
    ⟨A.tverts k hcd.left,k,d,hcd,t*r,mul_pos ht hr,he'⟩
  exact ((lt_of_mul_lt_mul_left hl hr.le).not_ge (hmin c hc)).elim

end OddTile
end

/-! ## The quadrilateral is a parallelogram -/

noncomputable section
namespace OddTile
open Complex Finset
open scoped Classical

lemma para_eq {P : Poly} {a b c d : ℂ} (ha : P.Edge a b)
    (hc : P.Edge c d) (hbc : b ≠ c) (had : a ≠ d) (hac : a ≠ c) (_hbd : b ≠ d)
    (h1 : ‖b-a‖ = ‖d-c‖) (h2 : ‖c-b‖ = ‖a-d‖) : a+c = b+d := by
  have hs : 0 < D (c-a) (d-b) := by
    have h3 := ha.strict hc.left hac hbc
    have h4 := hc.strict ha.left hac.symm had.symm
    rw [D_swap] at h3
    rw [turn_rot,turn_rot] at h4
    rw [show d-b = d-a-(b-a) by abel,map_sub]
    linarith
  let z := a+c-(b+d)
  have he : ∀ x : ℂ, ‖x‖ ^ 2 = x.re * x.re + x.im * x.im := by
    intro x; rw [Complex.sq_norm];rfl
  have h3 := congrArg (fun r : ℝ => r^2) h1
  have h4 := congrArg (fun r : ℝ => r^2) h2
  simp only [he,sub_re,sub_im] at h3 h4
  have h5 : along z (c-a) = 0 := by
    change z.re*(c-a).re + z.im*(c-a).im = 0
    simp only [z,sub_re,sub_im,add_re,add_im]
    linarith
  have h6 : along z (d-b) = 0 := by
    change z.re*(d-b).re + z.im*(d-b).im = 0
    simp only [z,sub_re,sub_im,add_re,add_im]
    linarith
  by_contra hn
  have hf : along z ≠ 0 := by
    intro h
    have hz : z ≠ 0 := sub_ne_zero.mpr hn
    have hh : along z z = ‖z‖ ^ 2 := (he z).symm
    rw [h,zero_apply] at hh
    exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)) hh.symm
  exact hs.ne' (kerD hf h5 h6)

namespace Pattern
variable {P : Poly} {x y : G} {a b c d : ℂ} (p : Pattern P x y a b c d)

include p in
lemma para (hb : balanced P) (hbc : P.Edge b c) (hda : P.Edge d a) (hv : P.V = {a,b,c,d}) :
    Para P ∧ a+c = b+d := by
  obtain ⟨h1,h2,_⟩ := p.color hbc
  have h3 : ∑ e ∈ P.E, axis y (e.2-e.1) = 0 := hb y
  rw [p.sum4 hbc hda hv] at h3
  dsimp only at h3
  rw [axis_opp (sub_ne_zero.mpr p.ab.ne.symm) (sub_ne_zero.mpr p.cd.ne.symm) h1 h2] at h3
  have h4 := (opposite_pair (sub_ne_zero.mpr hbc.ne.symm) (sub_ne_zero.mpr hda.ne.symm)
    (p.between hbc) (by linarith)).1
  have h := para_eq p.ab p.cd p.bc p.ad p.ac p.bd h1 h4
  refine ⟨?_,h⟩
  have hd : d-c = -(b-a) := by linear_combination (norm := abel) -h
  have ha : a-d = -(c-b) := by linear_combination (norm := abel) h
  intro u v he
  have hv' : (u,v) ∈ P.E := Poly.inE.mpr he
  rw [p.edges4 hbc hda hv] at hv'
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hv'
  rcases hv' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,_,p.cd,hd⟩
  · exact ⟨_,_,hda,ha⟩
  · exact ⟨_,_,p.ab,by rw [hd,neg_neg]⟩
  · exact ⟨_,_,hbc,by rw [ha,neg_neg]⟩
end Pattern

end OddTile
end

/-! ## Horizontal sections at a vertex -/

noncomputable section
namespace OddTile
open Complex Finset
open scoped Classical

lemma horizontal (h : Form) : ∃ u : ℂ, u ≠ 0 ∧ h u = 0 := by
  by_cases hh : h 1 = 0
  · exact ⟨1,one_ne_zero,hh⟩
  refine ⟨h I • (1 : ℂ) - h 1 • I,?_,?_⟩
  · intro e
    have he := congrArg im e
    simp only [sub_im,smul_im,one_im,I_im,smul_eq_mul,mul_zero,mul_one,zero_sub,zero_im,
      neg_eq_zero] at he
    exact hh he
  · rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; ring

namespace Poly
variable {P Q : Poly} {x d u : ℂ} {h f g : Form}

def Cross (P : Poly) (h : Form) (x : ℂ) :=
  x ∈ P.body ∧ (∃ y ∈ P.body, h y < h x) ∧ ∃ z ∈ P.body, h x < h z

def Supports (P : Poly) (x : ℂ) (f : Form) := f ≠ 0 ∧ ∀ y ∈ P.body, 0 ≤ f (y-x)
def PosSide (P : Poly) (x u : ℂ) := ∃ f, P.Supports x f ∧ 0 < f u

lemma Supports.pos (hs : P.Supports x f) : ∃ z ∈ P.body, 0 < f (z-x) := by
  obtain ⟨p,hp⟩ := P.full
  have hh : ∀ y ∈ P.body, (-f) y ≤ -f x := by
    intro y hy
    have hh := hs.2 _ hy
    rw [map_sub] at hh
    exact neg_le_neg (sub_nonneg.mp hh)
  have he := strict_interior (neg_ne_zero.mpr hs.1) hh hp
  exact ⟨p,interior_subset hp,by rw [map_sub];exact sub_pos.mpr (neg_lt_neg_iff.mp he)⟩

lemma Cross.nz (hc : P.Cross h x) (hs : P.Supports x f) (hn : u ≠ 0) (hu : h u = 0) :
    f u ≠ 0 := by
  intro he
  obtain ⟨z,hz,hf⟩ := hs.pos
  obtain ⟨_,⟨a,ha,hl⟩,b,hb,hg⟩ := hc
  have h1 := kerMul hn he hu (z-x) (a-x)
  have h2 := kerMul hn he hu (z-x) (b-x)
  rw [map_sub h a] at h1
  rw [map_sub h b] at h2
  rcases le_total 0 (h (z-x)) with hm|hm
  · exact (mul_neg_of_pos_of_neg hf (sub_neg.mpr hl)).not_ge
      ((mul_nonneg (hs.2 a ha) hm).trans h1.ge)
  · exact (mul_pos hf (sub_pos.mpr hg)).not_ge
      (h2.le.trans (mul_nonpos_of_nonneg_of_nonpos (hs.2 b hb) hm))

lemma Cross.no_pos (hc : P.Cross h x) (hs : P.Supports x f) (hn : u ≠ 0) (hu : h u = 0)
    (hf : f u < 0) : ¬ P.PosSide x u := by
  rintro ⟨g,hg,hp⟩
  let l := g u • f - f u • g
  have he : ∀ y, l y = g u * f y - f u * g y := fun _ => rfl
  have hh : P.Supports x l := by
    constructor
    · intro h0
      obtain ⟨z,hz,hz'⟩ := hs.pos
      have hz0 := he (z-x)
      rw [h0,zero_apply] at hz0
      exact (sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg hf.le (hg.2 _ hz)).trans_lt
        (mul_pos hp hz'))).ne hz0
    · intro y hy
      rw [he]
      exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hf.le (hg.2 _ hy)).trans
        (mul_nonneg hp.le (hs.2 _ hy)))
  exact hc.nz hh hn hu (by rw [he];ring)

lemma Cross.different (hp : P.Cross h x) (hq : Q.Cross h x)
    (hn : u ≠ 0) (hu : h u = 0)
    (hd : Disjoint (interior P.body) (interior Q.body)) :
    ¬ (P.PosSide x u ↔ Q.PosSide x u) := by
  obtain ⟨l,hl,hlp,hlq⟩ := separation hd hp.1 hq.1
  have sp : P.Supports x l := ⟨hl,hlp⟩
  have sq : Q.Supports x (-l) := ⟨neg_ne_zero.mpr hl,fun a ha => neg_nonneg.mpr (hlq a ha)⟩
  intro he
  rcases lt_or_gt_of_ne (hp.nz sp hn hu) with h|h
  · exact hp.no_pos sp hn hu h (he.mpr ⟨-l,sq,neg_pos.mpr h⟩)
  · exact hq.no_pos sq hn hu (neg_lt_zero.mpr h) (he.mp ⟨l,sp,h⟩)

lemma peak_or {x : ℂ} (hx : x ∈ P.body) (inj : Set.InjOn h (P.V : Set ℂ)) :
    P.Peak h x ∨ ∃ z ∈ P.body, h x < h z := by
  by_cases hh : ∃ z ∈ P.body, h x < h z
  · exact Or.inr hh
  push Not at hh
  have hle : ∀ z ∈ (P.V : Set ℂ), h z ≤ h x := fun z hz => hh z (mem hz)
  have hn : ∃ z ∈ P.V, h z = h x := by
    by_contra! he
    have hi : h x < h x := convexHull_min (s := (P.V : Set ℂ)) (t := {z | h z < h x})
      (fun z hz => (hle z hz).lt_of_ne (he z hz)) (convex_halfSpace_lt h.toLinearMap.isLinear _) hx
    exact hi.false
  obtain ⟨z,hz,he⟩ := hn
  have hm : x ∈ ({z} : Set ℂ) := hull_face hle (fun a ha h' =>
    inj ha hz (h'.trans he.symm)) (convex_singleton z) hx rfl
  exact Or.inl ⟨(show x = z from hm).symm ▸ hz, hle⟩

lemma negInj {V : Set ℂ} (inj : Set.InjOn h V) : Set.InjOn (-h) V :=
  fun _ ha _ hb e => inj ha hb (neg_inj.mp e)

lemma peak_cross (hx : x ∈ P.body) (inj : Set.InjOn h (P.V : Set ℂ)) :
    P.Peak h x ∨ P.Peak (-h) x ∨ P.Cross h x := by
  rcases peak_or hx inj with h|⟨z,hz,hg⟩
  · exact Or.inl h
  rcases peak_or hx (negInj inj) with h|⟨y,hy,hl⟩
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr ⟨hx,⟨y,hy,neg_lt_neg_iff.mp hl⟩,z,hz,hg⟩)

lemma Peak.no_cross (hp : P.Peak h x) : ¬P.Cross h x := by
  rintro ⟨_,_,z,hz,hg⟩
  exact hg.not_ge (hull_le (S := (P.V : Set ℂ)) hp.2 z hz)

lemma Peak.flip (hp : P.Peak (-h) x) : ¬P.Cross h x := by
  rintro ⟨_,⟨z,hz,hl⟩,_⟩
  exact hl.not_ge (neg_le_neg_iff.mp (hull_le (S := (P.V : Set ℂ)) hp.2 z hz))

end Poly
end OddTile
end

/-! ## Local bound on corner incidences -/

noncomputable section
namespace OddTile.Tiling
open Complex Finset
open scoped Classical

variable {ι : Type} [Fintype ι] (A : Tiling ι) {x d : ℂ} {h f : Form} {i j k : ι}

def crossing (h : Form) (x : ℂ) := univ.filter fun i => (A.T i).Cross h x

lemma two (h : Form) (x : ℂ) : (A.crossing h x).card ≤ 2 := by
  obtain ⟨u,hn,hu⟩ := horizontal h
  let c : ι → Bool := fun i => decide ((A.T i).PosSide x u)
  have hi : Set.InjOn c (A.crossing h x : Set ι) := by
    intro i hi j hj he
    by_contra hn'
    have hp : (A.T i).Cross h x := (mem_filter.mp hi).2
    have hq : (A.T j).Cross h x := (mem_filter.mp hj).2
    exact hp.different hq hn hu (A.disj i j hn') (by simpa [c] using he)
  rw [← card_image_of_injOn hi]
  exact (card_le_univ _).trans (by simp)

lemma one (h : Form) (hs : A.S.Supports x f) : (A.crossing h x).card ≤ 1 := by
  obtain ⟨u,hn,hu⟩ := horizontal h
  apply card_le_one.mpr
  intro i hi j hj
  by_contra hne
  have hp : (A.T i).Cross h x := (mem_filter.mp hi).2
  have hq : (A.T j).Cross h x := (mem_filter.mp hj).2
  have hf : ∀ k, (A.T k).Supports x f :=
    fun k => ⟨hs.1,fun y hy => hs.2 y (A.sub k hy)⟩
  apply hp.different hq hn hu (A.disj i j hne)
  rcases lt_or_gt_of_ne (hp.nz (hf i) hn hu) with he|he
  · exact iff_of_false (hp.no_pos (hf i) hn hu he) (hq.no_pos (hf j) hn hu he)
  · exact iff_of_true ⟨f,hf i,he⟩ ⟨f,hf j,he⟩

lemma adj (hr : (A.T i).Ray x d f) (hd : d ≠ 0) (hf : f ≠ 0) (he : f d = 0) :
    A.S.Ray x d f ∨ ∃ j, j ≠ i ∧ (A.T j).Touch x d := by
  by_cases h : A.S.Ray x d f
  · exact Or.inl h
  obtain ⟨j,hj⟩ := A.opposite hd hf he hr h
  refine Or.inr ⟨j,?_,hj.1⟩
  rintro rfl
  obtain ⟨y,hy,hh⟩ := hr.strict hf
  exact hh.not_ge (neg_nonneg.mp (hj.2 y hy))

lemma interior_count (h : Form) (hv : x ∈ (A.T i).V) (hx : x ∉ A.S.V)
    (hall : ∀ j, x ∈ (A.T j).body → (A.T j).Cross h x) : False := by
  obtain ⟨⟨a,ha⟩,b,hb⟩ := Poly.both hv
  have hd := sub_ne_zero.mpr ha.ne.symm
  have he := sub_ne_zero.mpr hb.ne
  have hp := ha.strict hb.left hb.ne.symm (fun e => ha.no_rev (e.symm ▸ hb))
  have hn : ∀ j, x ∈ (A.T j).body → j ∈ A.crossing h x :=
    fun j hj => mem_filter.mpr ⟨mem_univ _,hall j hj⟩
  have hi := hn i (Poly.mem hv)
  have no : ∀ {l : Form}, A.S.Supports x l → ∀ j, j ≠ i → x ∉ (A.T j).body :=
    fun {_} hl j hj ht => hj (card_le_one.mp (A.one h hl) j (hn _ ht) i hi)
  rcases A.adj ha.start hd (D_ne hd) (D_self _) with hs|⟨j,hji,hj⟩
  · rcases A.adj hb.finish he (neg_ne_zero.mpr (D_ne he)) (by simp) with ht|⟨k,hki,hk⟩
    · have f := hs.flat hd (D_ne hd) (D_self _) hx
      have hm : 0 ≤ -D (b-x) (-(a-x)) := f.1.le ht.2
      rw [map_neg,neg_neg,D_swap] at hm
      linarith
    · exact no (l := D (a-x)) ⟨D_ne hd,hs.2⟩ _ hki hk.1
  · rcases A.adj hb.finish he (neg_ne_zero.mpr (D_ne he)) (by simp) with ht|⟨k,hki,hk⟩
    · exact no (l := -D (b-x)) ⟨neg_ne_zero.mpr (D_ne he),ht.2⟩ _ hji hj.1
    have hkj : k ≠ j := by
      rintro rfl
      obtain ⟨l,hl,hlp,hlq⟩ := Poly.separation (A.disj i k hki.symm) (Poly.mem hv) hk.1
      have hln : ∀ p ∈ (A.T k).body, 0 ≤ (-l) (p-x) := fun p pp => neg_nonneg.mpr (hlq p pp)
      exact hp.ne' (kerD hl (le_antisymm (neg_nonneg.mp (hj.le hln)) (ha.start.1.le hlp))
        (le_antisymm (neg_nonneg.mp (hk.le hln)) (hb.finish.1.le hlp)))
    have hsub : ({k,j,i} : Finset ι) ⊆ A.crossing h x := by
      simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨hn k hk.1,hn j hj.1,hi⟩
    have hh := (card_le_card hsub).trans (A.two h x)
    simp [hkj,hki,hji] at hh


def ct (p : Prop) : ℕ := if p then 1 else 0
def extrema (P : Poly) (h : Form) (x : ℂ) := ct (P.Peak h x) + ct (P.Peak (-h) x)

lemma extrema_le (P : Poly) (h : Form) (hi : Set.InjOn h (P.V : Set ℂ)) (x : ℂ) :
    extrema P h x ≤ ct (x ∈ P.V) := by
  unfold extrema ct
  by_cases hp : P.Peak h x
  · have hn : ¬ P.Peak (-h) x := by
      intro hk
      obtain ⟨y,hy,hn⟩ := P.other x
      exact hn (hi hy hp.1 (le_antisymm (hp.2 _ hy) (neg_le_neg_iff.mp (hk.2 _ hy))))
    simp [hp,hp.1,hn]
  by_cases hk : P.Peak (-h) x
  · simp [hp,hk,hk.1]
  simp [hp,hk]

lemma none_ext {P : Poly} (hx : x ∈ P.body) (inj : Set.InjOn h (P.V : Set ℂ))
    (he : extrema P h x = 0) : P.Cross h x := by
  simp [extrema,ct] at he
  exact ((Poly.peak_cross hx inj).resolve_left he.1).resolve_left he.2

lemma local_count (h : Form) (hinj : Set.InjOn h
    (↑(A.S.V ∪ univ.biUnion fun i => (A.T i).V) : Set ℂ)) (x : ℂ) :
    (∑ i, ct (x ∈ (A.T i).V)) + 3*extrema A.S h x ≤
      3*(∑ i, extrema (A.T i) h x) + ct (x ∈ A.S.V) := by
  have hi : ∀ i, Set.InjOn h ((A.T i).V : Set ℂ) := fun i =>
    hinj.mono (fun y hy => mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨i,mem_univ _,hy⟩)))
  have hs : Set.InjOn h (A.S.V : Set ℂ) := hinj.mono (fun y hy => mem_union.mpr (Or.inl hy))
  let C := ∑ i, ct (x ∈ (A.T i).V)
  let E := ∑ i, extrema (A.T i) h x
  change C + _ ≤ 3*E + _
  have hle : C ≤ E + (A.crossing h x).card := by
    have eq : (A.crossing h x).card = ∑ i, ct ((A.T i).Cross h x) := by
      simp [crossing,ct,Finset.sum_boole]
    rw [eq]
    unfold C E
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hx : x ∈ (A.T i).V
    · rcases Poly.peak_cross (Poly.mem hx) (hi i) with hp|hp|hp <;>
        simp [extrema,ct,hp,hx] <;> split_ifs <;> omega
    · simp [ct,hx]
  have bound := A.two h x
  have hl := extrema_le A.S h hs x
  have h01 : ct (x ∈ A.S.V) ≤ 1 := by unfold ct; split <;> omega
  by_cases he : E = 0
  · have hall : ∀ j, x ∈ (A.T j).body → (A.T j).Cross h x := by
      intro j hj
      apply none_ext hj (hi j)
      exact Nat.eq_zero_of_le_zero (le_trans (single_le_sum
        (f := fun i => extrema (A.T i) h x) (fun _ _ => Nat.zero_le _) (mem_univ j)) he.le)
    by_cases hx : x ∈ A.S.V
    · obtain ⟨j,hj⟩ := (A.cover x).mp (Poly.mem hx)
      obtain ⟨_,⟨p,hp,hlt⟩,q,hq,hgt⟩ := hall j hj
      have no : extrema A.S h x = 0 := by
        have hcross : A.S.Cross h x :=
          ⟨Poly.mem hx,⟨p,A.sub j hp,hlt⟩,q,A.sub j hq,hgt⟩
        simp [extrema,ct,show ¬A.S.Peak h x from fun hh => hh.no_cross hcross,
          show ¬A.S.Peak (-h) x from fun hh => hh.flip hcross]
      obtain ⟨a,ha⟩ := (Poly.both hx).1
      have hb := A.one h (f := D (a-x)) ⟨D_ne (sub_ne_zero.mpr ha.ne.symm),ha.start.2⟩
      have hh : ct (x ∈ A.S.V) = 1 := if_pos hx
      omega
    · have hz : C = 0 := sum_eq_zero fun i _ =>
        if_neg fun hv => A.interior_count h (i := i) hv hx hall
      have hh : ct (x ∈ A.S.V) = 0 := if_neg hx
      omega
  by_cases hp : extrema A.S h x = 0
  · omega
  have hzero : (A.crossing h x).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hx',⟨p,hp',hlt⟩,q,hq,hgt⟩ := (show (A.T j).Cross h x from (mem_filter.mp hj).2)
    have hc : A.S.Cross h x := ⟨A.sub j hx',⟨p,A.sub j hp',hlt⟩,q,A.sub j hq,hgt⟩
    apply hp
    simp [extrema,ct,show ¬A.S.Peak h x from fun hh => hh.no_cross hc,
      show ¬A.S.Peak (-h) x from fun hh => hh.flip hc]
  omega

end OddTile.Tiling
end

/-! ## The global bound of five sides -/

noncomputable section
namespace OddTile.Tiling
open Complex Finset
open scoped Classical

lemma ct_peak {P : Poly} {h : Form} {V : Finset ℂ} (hp : P.V ⊆ V)
    (hi : Set.InjOn h (V : Set ℂ)) : ∑ x ∈ V, ct (P.Peak h x) = 1 := by
  obtain ⟨y,hy,_⟩ := P.other 0
  obtain ⟨a,ha,hm⟩ := exists_max_image P.V h ⟨y,hy⟩
  rw [sum_eq_single a]
  · exact if_pos (show P.Peak h a from ⟨ha,hm⟩)
  · intro b hb hn
    exact if_neg fun hh => hn (hi hb (hp ha) (le_antisymm (hm b hh.1) (hh.2 a ha)))
  · exact fun hn => (hn (hp ha)).elim

lemma ct_ext {P : Poly} {h : Form} {V : Finset ℂ} (hp : P.V ⊆ V)
    (hi : Set.InjOn h (V : Set ℂ)) : ∑ x ∈ V, extrema P h x = 2 := by
  unfold extrema
  rw [sum_add_distrib,ct_peak hp hi, ct_peak hp (Poly.negInj hi)]

lemma ct_mem {U V : Finset ℂ} (hs : U ⊆ V) : ∑ x ∈ V, ct (x ∈ U) = U.card := by
  rw [← sum_subset hs (f := fun x => ct (x ∈ U)) (fun x _ hx => if_neg hx)]
  exact (sum_congr rfl (g := fun _ => (1:ℕ)) (fun x hx => if_pos hx)).trans (by simp)

lemma side_bound {ι : Type} [Fintype ι] (A : Tiling ι) (hs : A.S.V.card = 4)
    (q : ℕ) (hq : ∀ i, (A.T i).V.card = q) : q ≤ 5 := by
  obtain ⟨h,hi⟩ := exist_generic A.verts
  have hh := sum_le_sum (s := A.verts) (fun x _ => A.local_count h hi x)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,ct_ext A.sverts hi,ct_mem A.sverts,
    hs,sum_comm,sum_comm (s := A.verts)] at hh
  simp_rw [fun i => ct_ext (A.tverts i) hi,fun i => ct_mem (A.tverts i),hq] at hh
  simp only [sum_const,card_univ,smul_eq_mul] at hh
  by_contra! he
  have hge := Nat.mul_le_mul_left (Fintype.card ι) (show 6 ≤ q by omega)
  omega

end OddTile.Tiling
end

/-! ## Convex hulls of rectangle corners -/

noncomputable section
namespace OddTile
open Complex Finset
open scoped Classical

def cell (p q r s : ℝ) := {z : ℂ | p ≤ z.re ∧ z.re ≤ q ∧ r ≤ z.im ∧ z.im ≤ s}
def corners (p q r s : ℝ) : Finset ℂ := {⟨p,r⟩,⟨q,r⟩,⟨q,s⟩,⟨p,s⟩}

lemma cell_convex (p q r s : ℝ) : Convex ℝ (cell p q r s) := by
  rintro x ⟨h1,h2,h3,h4⟩ y ⟨k1,k2,k3,k4⟩ a b ha hb he
  have h (r u v : ℝ) (h : r ≤ u) (k : r ≤ v) : r ≤ a*u+b*v := by
    rw [← one_mul r,← he,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h ha) (mul_le_mul_of_nonneg_left k hb)
  have k (r u v : ℝ) (h : u ≤ r) (k : v ≤ r) : a*u+b*v ≤ r := by
    rw [← one_mul r,← he,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h ha) (mul_le_mul_of_nonneg_left k hb)
  simp only [cell,Set.mem_ofPred_eq,add_re,add_im,smul_re,smul_im,smul_eq_mul]
  exact ⟨h _ _ _ h1 k1,k _ _ _ h2 k2,h _ _ _ h3 k3,k _ _ _ h4 k4⟩

lemma blend {p q t : ℝ} (hl : p < q) (hp : p ≤ t) (hq : t ≤ q) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b = 1 ∧ a*p+b*q = t := by
  have h := sub_pos.mpr hl
  refine ⟨(q-t)/(q-p),(t-p)/(q-p),div_nonneg (sub_nonneg.mpr hq) h.le,
    div_nonneg (sub_nonneg.mpr hp) h.le,?_,?_⟩
  · field_simp; ring
  · field_simp; ring

lemma cell_hull {p q r s : ℝ} (hp : p < q) (hr : r < s) :
    convexHull ℝ (corners p q r s : Set ℂ) = cell p q r s := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (cell_convex _ _ _ _)
    intro z hz
    simp only [corners,mem_coe,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp [cell,hp.le,hr.le]
  intro z hz
  obtain ⟨hx,hx',hy,hy'⟩ := hz
  obtain ⟨a,b,ha,hb,he,ht⟩ := blend hp hx hx'
  obtain ⟨c,d,hc,hd,hf,hu⟩ := blend hr hy hy'
  let S := convexHull ℝ (corners p q r s : Set ℂ)
  have hS : Convex ℝ S := convex_convexHull _ _
  have hm : ∀ x ∈ corners p q r s, x ∈ S := fun _ hh => subset_convexHull _ _ hh
  have h1 : ∀ y, y = r ∨ y = s → (⟨z.re,y⟩ : ℂ) ∈ S := by
    intro y h
    have h2 : (⟨p,y⟩ : ℂ) ∈ S := hm _ (by rcases h with rfl|rfl <;> simp [corners])
    have h3 : (⟨q,y⟩ : ℂ) ∈ S := hm _ (by rcases h with rfl|rfl <;> simp [corners])
    have hm' := hS h2 h3 ha hb he
    have heq : a • (⟨p,y⟩ : ℂ) + b • (⟨q,y⟩ : ℂ) = (⟨z.re,y⟩ : ℂ) := by
      apply Complex.ext <;> simp only [add_re,add_im,smul_re,smul_im,smul_eq_mul]
      · exact ht
      · rw [← add_mul,he,one_mul]
    rwa [heq] at hm'
  have h2 := hS (h1 _ (Or.inl rfl)) (h1 _ (Or.inr rfl)) hc hd hf
  have heq : c • (⟨z.re,r⟩ : ℂ) + d • (⟨z.re,s⟩ : ℂ) = z := by
    apply Complex.ext <;> simp only [add_re,add_im,smul_re,smul_im,smul_eq_mul]
    · rw [← add_mul,hf,one_mul]
    · exact hu
  rwa [heq] at h2

def Rect (P : Poly) := ∃ p q r s, p < q ∧ r < s ∧ P.body = cell p q r s

lemma rect_set {P : Poly} {p q r s : ℝ} (hp : p ≠ q) (hr : r ≠ s)
    (he : P.V = corners p q r s) : Rect P := by
  have hh : ∀ p q r s, corners p q r s = corners q p r s := by
    intro a b c d
    ext x
    simp only [corners,mem_insert,mem_singleton]
    tauto
  have hv : ∀ p q r s, corners p q r s = corners p q s r := by
    intro a b c d
    ext x
    simp only [corners,mem_insert,mem_singleton]
    tauto
  unfold Rect Poly.body
  rw [he]
  rcases lt_or_gt_of_ne hp with h|h <;> rcases lt_or_gt_of_ne hr with k|k
  · exact ⟨_,_,_,_,h,k,cell_hull h k⟩
  · rw [hv p q r s];exact ⟨_,_,_,_,h,k,cell_hull h k⟩
  · rw [hh p q r s];exact ⟨_,_,_,_,h,k,cell_hull h k⟩
  · rw [hh p q r s,hv q p r s];exact ⟨_,_,_,_,h,k,cell_hull h k⟩

lemma rect_of {P : Poly} {a b c d : ℂ} (hg : Grid P)
    (ha : P.Edge a b) (hd : P.Edge d a) (hbd : b ≠ d)
    (hv : P.V = {a,b,c,d}) (h : a+c=b+d) : Rect P := by
  have ht := ha.strict hd.left hd.ne.symm hbd
  have hr := congrArg re h
  have hi := congrArg im h
  rw [add_re,add_re] at hr
  rw [add_im,add_im] at hi
  have hb := hg _ _ ha
  have hd' := hg _ _ hd
  simp only [Axial,sub_re,sub_im,sub_eq_zero] at hb hd'
  rw [D_val,sub_re,sub_im,sub_re,sub_im] at ht
  have ex : b.re = a.re → d.re = a.re → False := by intro h1 h2; simp [h1,h2] at ht
  have ey : b.im = a.im → d.im = a.im → False := by intro h1 h2; simp [h1,h2] at ht
  have h1 : a.re ≠ c.re := by
    intro e
    rcases hb with h1|h1 <;> rcases hd' with h2|h2
    · exact ex h1 h2.symm
    · exact ex h1 (by linarith)
    · exact ex (by linarith) h2.symm
    · exact ey h1 h2.symm
  have h2 : a.im ≠ c.im := by
    intro e
    rcases hb with h1|h1 <;> rcases hd' with h2|h2
    · exact ex h1 h2.symm
    · exact ey (by linarith) h2.symm
    · exact ey h1 (by linarith)
    · exact ey h1 h2.symm
  apply rect_set h1 h2
  have ha' : (⟨a.re,a.im⟩ : ℂ) = a := rfl
  have hc' : (⟨c.re,c.im⟩ : ℂ) = c := rfl
  rw [hv,corners,ha',hc']
  rcases hb with hb|hb <;> rcases hd' with hd'|hd'
  · exact (h1 (by linarith)).elim
  · have hb' : (⟨a.re,c.im⟩ : ℂ) = b := Complex.ext hb.symm (by dsimp;linarith)
    have hd'' : (⟨c.re,a.im⟩ : ℂ) = d := Complex.ext (by dsimp;linarith) hd'
    rw [hb',hd'']
    ext z
    simp only [mem_insert,mem_singleton]
    tauto
  · have hb' : (⟨c.re,a.im⟩ : ℂ) = b := Complex.ext (by dsimp;linarith) hb.symm
    have hd'' : (⟨a.re,c.im⟩ : ℂ) = d := Complex.ext hd' (by dsimp;linarith)
    rw [hb',hd'']
  · exact (h2 (by linarith)).elim

def sqV : Finset ℂ := {0,1,1+I,I}

lemma sqCorners : corners 0 1 0 1 = sqV := by
  unfold corners sqV
  have he : (⟨1,1⟩ : ℂ) = 1+I := by apply Complex.ext <;> simp
  rw [he];rfl

lemma sqHull : convexHull ℝ (sqV : Set ℂ) = cell 0 1 0 1 := by
  rw [← sqCorners]
  exact cell_hull zero_lt_one zero_lt_one

lemma sqExposed : ∀ a ∈ sqV, ∃ f : Form, ∀ b ∈ sqV, b ≠ a → 0 < f (b-a) := by
  intro a ha
  simp only [sqV,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · use reCLM+imCLM
    intro b hb hn
    simp only [sqV,mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl|rfl|rfl <;> first | contradiction | norm_num
  · use -reCLM+imCLM
    intro b hb hn
    simp only [sqV,mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl|rfl|rfl <;> first | contradiction | norm_num
  · use -reCLM-imCLM
    intro b hb hn
    simp only [sqV,mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl|rfl|rfl <;> first | contradiction | norm_num
  · use reCLM-imCLM
    intro b hb hn
    simp only [sqV,mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl|rfl|rfl <;> first | contradiction | norm_num

lemma square_body (hf : (interior (cell 0 1 0 1)).Nonempty) :
    ∃ S : Poly, S.V = sqV ∧ S.body = cell 0 1 0 1 := by
  exact ⟨⟨sqV,by rw [sqHull];exact hf,sqExposed⟩,rfl,sqHull⟩

end OddTile
end

/-! ## Boundary and area of the unit square -/

noncomputable section
namespace OddTile
open Complex Finset
open scoped Classical

variable {S : Poly}

lemma sq_card (h : S.V = sqV) : S.V.card = 4 := by
  rw [h,sqV]
  norm_num [Complex.ext_iff]

def sqE : Finset (ℂ × ℂ) := {(0,1),(1,1+I),(1+I,I),(I,0)}

lemma square_edges (h : S.V = sqV) : S.E = sqE := by
  symm
  apply eq_of_subset_of_card_le
  · rintro ⟨u,v⟩ he
    simp only [sqE,mem_insert,mem_singleton,Prod.mk.injEq] at he
    rw [Poly.inE,Poly.Edge,h]
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [sqV,Complex.ext_iff,D_val]
    all_goals
      intro z hz
      rcases hz with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> linarith
  rw [S.E_card,sq_card h,sqE]
  norm_num [Complex.ext_iff]

lemma square_grid (h : S.V = sqV) : Grid S := by
  intro u v he
  have hm : (u,v) ∈ S.E := Poly.inE.mpr he
  simp only [square_edges h,sqE,mem_insert,mem_singleton,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Axial]

lemma square_sum (h : S.V = sqV) {R : Type} [AddCommMonoid R] (F : ℂ × ℂ → R) :
    ∑ z ∈ S.E, F z = F (0,1) + (F (1,1+I) + (F (1+I,I) + F (I,0))) := by
  rw [square_edges h,sqE]
  simp [Complex.ext_iff]

lemma square_balance (h : S.V = sqV) : balanced S := by
  intro k
  unfold flux
  rw [square_sum h]
  dsimp only
  rw [sub_zero,add_sub_cancel_left,show I-(1+I) = -1 by abel,zero_sub,norm_neg,norm_neg,
    dir_neg,dir_neg,wt_neg,wt_neg]
  ring

lemma axes_one : axes 1 = 1 := by
  have hn : (1:G) ≠ m*j := fun h => j_nm (by
    have he := congrArg (fun t => m*t) h
    simpa using he.symm)
  have h2 : wt j 1 = 0 := by simp [wt,valAt,j_ne.symm,hn]
  have h1 : wt 1 1 = 1 := by simp [wt]
  simp [axes,h1,h2]

lemma axes_I : axes I = I := by
  have h1 : wt 1 I = 0 := by
    rw [wt,if_neg I_ne_zero]
    change valAt 1 j = 0
    simp [valAt,j_ne,j_nm]
  have h2 : wt j I = 1 := by
    rw [wt,if_neg I_ne_zero];exact valAt_self _
  simp [axes,h1,h2]

lemma square_area (h : S.V = sqV) {g : ℂ → ℂ} {φ : ℝ →+ ℝ} (hg : models g φ S) :
    Tiling.area g S = 2 * (φ 1)^2 := by
  have hh : ∀ a b, (a,b) ∈ sqE → g b-g a = disp φ axes (b-a) :=
    fun a b he => hg (a,b) (by rw [square_edges h];exact he)
  have h1 := hh 0 1 (by simp [sqE])
  have h2 := hh 1 (1+I) (by simp [sqE])
  have h3 := hh I 0 (by simp [sqE])
  rw [sub_zero,disp,norm_one,unit_dir norm_one,axes_one] at h1
  rw [add_sub_cancel_left,disp,norm_I,unit_dir norm_I,axes_I] at h2
  rw [zero_sub,disp,norm_neg,norm_I,dir_neg,unit_dir norm_I,axes_odd,axes_I,smul_neg] at h3
  have h4 : g I = φ 1 • I + g 0 := sub_eq_iff_eq_add.mp (by rw [← neg_sub (g 0),h3,neg_neg])
  unfold Tiling.area
  rw [square_sum h]
  dsimp only
  rw [sub_eq_iff_eq_add.mp h2,sub_eq_iff_eq_add.mp h1,h4]
  simp only [D_val,add_re,add_im,smul_re,smul_im,smul_eq_mul,I_re,I_im,one_re,one_im]
  ring

end OddTile
end

/-! ## Dissections in complex coordinates -/

noncomputable section
namespace OddTile
open Complex Finset
open scoped Classical

namespace Tiling
variable {ι : Type} [Fintype ι] (A : Tiling ι)

lemma contribute (hs : A.S.V = sqV) (hb : ∀ i, balanced (A.T i))
    (φ : ℝ →+ ℝ) (hn : φ 1 ≠ 0) :
    ∃ i, ∃ g : ℂ → ℂ, models g φ (A.T i) ∧ area g (A.T i) ≠ 0 := by
  obtain ⟨g,hg,ha⟩ := A.project φ axes axes_odd (fun i => closed_axes (hb i) φ)
  rw [square_area hs (hg _ (Set.mem_insert _ _))] at ha
  by_contra! h
  have hz : ∑ i, area g (A.T i) = 0 :=
    sum_eq_zero fun i _ => h i g (hg _ (Set.mem_insert_of_mem _ (Set.mem_range_self _)))
  exact (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (pow_ne_zero 2 hn)) (ha.symm.trans hz)

lemma solves (ho : Odd (Fintype.card ι)) (hs : A.S.V = sqV)
    (hm : ∀ i j, Nonempty (Motion (A.T i) (A.T j))) (i₀ : ι) :
    ∃ i, Rect (A.T i) := by
  let M := fun i j => Classical.choice (hm i j)
  have hb := A.all_balanced ho (square_balance hs) (M i₀)
  obtain ⟨i,g,hg,ha⟩ := A.contribute hs hb (AddMonoidHom.id ℝ) one_ne_zero
  have hq := A.side_bound (sq_card hs) (A.T i).V.card (fun j => (M i j).card)
  obtain ⟨x,y,a,b,c,d,p,hmid⟩ := ordered_pattern (hb i) hq hg ha
  rcases p.complete hq hmid with ⟨hda,hv⟩|⟨e,hde,hea,hn,hv⟩
  · obtain ⟨hp,hh⟩ := p.para (hb i) hmid hda hv
    have hgrid := A.grid (square_grid hs) (fun k => (M i k).para hp) i
    exact ⟨i,rect_of hgrid p.ab hda p.bd hv hh⟩
  · let pp : Five (A.T i) x y a b c d e := ⟨p,hmid,hde,hea,hn,hv⟩
    exfalso
    apply pp.exclude (hb i)
    intro φ hφ
    obtain ⟨k,g',hg',ha'⟩ := A.contribute hs hb φ hφ
    exact ⟨_,hm i k,g',hg',ha'⟩

end Tiling
end OddTile
end

/-! ## Comparison with Euclidean coordinates -/

noncomputable section
namespace OddTile
open Complex
open OMA.S_arxiv_2001_03289
open scoped Classical

def plane : E ≃ᵢ ℂ := orthonormalBasisOneI.repr.toIsometryEquiv.symm

lemma plane_inv (z : ℂ) : (plane.symm z) 0 = z.re ∧ (plane.symm z) 1 = z.im := by
  change ((orthonormalBasisOneI.repr z).ofLp 0 = _ ∧ (orthonormalBasisOneI.repr z).ofLp 1 = _)
  rw [orthonormalBasisOneI_repr_apply]
  exact ⟨rfl,rfl⟩

lemma plane_box (w h : ℝ) : plane '' box w h = cell 0 w 0 h := by
  ext z
  change z ∈ plane.toEquiv '' box w h ↔ _
  rw [Set.mem_image_equiv]
  change 0 ≤ (plane.symm z) 0 ∧ (plane.symm z) 0 ≤ w ∧
    0 ≤ (plane.symm z) 1 ∧ (plane.symm z) 1 ≤ h ↔ _
  rw [(plane_inv z).1,(plane_inv z).2]
  rfl

lemma image_int {X Y : Type} [MetricSpace X] [MetricSpace Y] (f : X ≃ᵢ Y) (S : Set X) :
    interior (f '' S) = f '' interior S := (f.toHomeomorph.image_interior S).symm

lemma tile_of {P : Set E} (hp : IsConvexPolygon P) (f : E ≃ᵢ ℂ) :
    ∃ T : Poly, T.body = f '' P := by
  obtain ⟨⟨S,he⟩,hi⟩ := hp
  have hh : f '' P = convexHull ℝ ((S.image f : Finset ℂ) : Set ℂ) := by
    rw [he,Finset.coe_image]
    exact f.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull _
  rw [hh]
  apply Poly.of_hull
  rw [← hh,image_int]
  exact hi.image f

lemma cell_translate (p q r s : ℝ) :
    (IsometryEquiv.addRight (⟨p,r⟩ : ℂ)) '' cell 0 (q-p) 0 (s-r) = cell p q r s := by
  ext z
  constructor
  · rintro ⟨x,⟨h1,h2,h3,h4⟩,rfl⟩
    change x + (⟨p,r⟩ : ℂ) ∈ cell p q r s
    simp only [cell,Set.mem_ofPred_eq,add_re,add_im]
    constructor
    · linarith
    refine ⟨?_,?_,?_⟩ <;> linarith
  · rintro ⟨h1,h2,h3,h4⟩
    refine ⟨z-(⟨p,r⟩ : ℂ),?_,sub_add_cancel _ _⟩
    simp only [cell,Set.mem_ofPred_eq,sub_re,sub_im]
    exact ⟨sub_nonneg.mpr h1,by linarith,sub_nonneg.mpr h3,by linarith⟩

lemma rect_back {P : Set E} {T : Poly} (f : E ≃ᵢ ℂ)
    (ht : T.body = f '' P) (hr : Rect T) : IsRectangle P := by
  obtain ⟨p,q,r,s,h1,h2,hb⟩ := hr
  let t := IsometryEquiv.addRight (⟨p,r⟩ : ℂ)
  refine ⟨(plane.trans t).trans f.symm,q-p,s-r,sub_pos.mpr h1,sub_pos.mpr h2,?_⟩
  have he : ((plane.trans t).trans f.symm) '' box (q-p) (s-r) =
      f.symm '' (t '' (plane '' box (q-p) (s-r))) := by rw [Set.image_image,Set.image_image]; rfl
  rw [he,plane_box,show t '' cell 0 (q-p) 0 (s-r) = _ from cell_translate p q r s,← hb,ht]
  exact (f.toEquiv.symm_image_image _).symm

end OddTile
end

/-! ## Transport of the given dissection -/

noncomputable section
namespace OddTile
open OMA.S_arxiv_2001_03289
open scoped Classical

theorem tiling_main : ∀ n : ℕ, Odd n → 3 ≤ n → ∀ P : Set E, IsConvexPolygon P →
    (∃ f : Fin n → (E ≃ᵢ E),
      (⋃ i, (f i) '' P) = box 1 1 ∧
      ∀ i j, i ≠ j → Disjoint (interior ((f i) '' P)) (interior ((f j) '' P))) →
    IsRectangle P := by
  rintro n ho hn P hp ⟨f,hcover,hd⟩
  let F := fun i => (f i).trans plane
  choose T hT using fun i => tile_of hp (F i)
  have he : ∀ i, (T i).body = plane '' ((f i) '' P) := fun i => by
    rw [hT,Set.image_image];rfl
  have hu : (⋃ i, (T i).body) = cell 0 1 0 1 := by
    simp_rw [he]
    rw [← Set.image_iUnion,hcover,plane_box]
  let i₀ : Fin n := ⟨0,by omega⟩
  have hi : (interior (cell 0 1 0 1)).Nonempty := by
    rw [← hu]
    exact (T i₀).full.mono (interior_mono (Set.subset_iUnion (fun i => (T i).body) i₀))
  obtain ⟨S,hS,hcell⟩ := square_body hi
  have hd' : ∀ i j, i ≠ j → Disjoint (interior (T i).body) (interior (T j).body) := by
    intro i j hij
    rw [he,he,image_int plane,image_int plane]
    exact (Set.disjoint_image_iff plane.injective).mpr (hd i j hij)
  have hc : ∀ z, z ∈ S.body ↔ ∃ i, z ∈ (T i).body := by
    intro z
    rw [hcell,← hu,Set.mem_iUnion]
  let A : Tiling (Fin n) := ⟨S,T,hc,hd'⟩
  have hm : ∀ i j, Nonempty (Motion (T i) (T j)) := by
    intro i j
    apply Motion.exists_of ((F i).symm.trans (F j))
    rw [hT,hT,Set.image_image]
    simp only [IsometryEquiv.trans_apply,IsometryEquiv.symm_apply_apply]
  obtain ⟨i,hr⟩ := A.solves (by simpa using ho) hS hm i₀
  exact rect_back (F i) (hT i) hr

end OddTile
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_03289.main := OddTile.tiling_main
