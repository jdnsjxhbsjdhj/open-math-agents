import OMAReductions.R_oeis_a046932_R1_H2_R1_H2_R1

/-!
# The fourth row of OEIS A046932 for exponents three modulo six

For q = 2^m with m congruent to 3 modulo 6, the nonzero roots of
y^(q^4) = y^q + y generate the units in the degree-fifteen extension.
For q ≥ 512, quotients of coprime degree-seven polynomials whose irreducible
factors have degree at most three give a subgroup index strictly below 31.
All prime divisors of the relevant geometric sum are at least 31.
For q = 8 a binary polynomial computation verifies the exact period.
The twisted Frobenius in the quotient by the long trinomial gives the
upper period, hence a((q^4-1)/(q-1)) = (q^15-1)/(q-1).

Source: https://oeis.org/A046932
-- Credit: @jiyongparkphysics
-/

namespace OMA.R_oeis_a046932_R1_H2_R1_H2_R1_H1_R1

open Polynomial Finset

namespace A046932K4.CountPublic

variable (K : Type*) [Field K] [Fintype K]

theorem exists_pairs (hq : 512 ≤ Fintype.card K) :
    ∃ S : Finset (K[X] × K[X]),
      (∀ z ∈ S, z.1.Monic ∧ z.1.natDegree = 7 ∧ z.2.Monic ∧ z.2.natDegree = 7 ∧
        IsCoprime z.1 z.2 ∧
        (∀ p : K[X], p.Monic → Irreducible p → p ∣ z.1 → p.natDegree ≤ 3) ∧
        (∀ p : K[X], p.Monic → Irreducible p → p ∣ z.2 → p.natDegree ≤ 3)) ∧
      (∑ i ∈ Finset.range 15, (Fintype.card K)^i) < 31 * S.card := by
  classical

  let monics (d : ℕ) : Finset K[X] := by
    classical
    let e := (monicEquivDegreeLT (R := K) d).trans (degreeLTEquiv K d).toEquiv
    exact univ.map (e.symm.toEmbedding.trans (Function.Embedding.subtype _))

  have mem_monics {p : K[X]} {d : ℕ} :
      p ∈ monics d ↔ p.Monic ∧ p.natDegree = d := by
    classical
    unfold monics
    constructor
    · rintro h
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
      exact (((monicEquivDegreeLT (R := K) d).trans (degreeLTEquiv K d).toEquiv).symm i).property
    · intro h
      let e := (monicEquivDegreeLT (R := K) d).trans (degreeLTEquiv K d).toEquiv
      exact Finset.mem_map.mpr ⟨e ⟨p,h⟩, Finset.mem_univ _, by
        change (e.symm (e ⟨p,h⟩)).val = p
        simp⟩

  have card_monics (d : ℕ) :
      (monics d).card = (Fintype.card K)^d := by
    classical
    simp [monics]

  let irreds (d : ℕ) : Finset K[X] := by
    classical exact (monics d).filter Irreducible

  have mem_irreds {p : K[X]} {d : ℕ} :
      p ∈ irreds d ↔ (p.Monic ∧ p.natDegree = d) ∧ Irreducible p := by
    classical simp [irreds, mem_monics]

  have card_irreds_mul (d : ℕ) (hd : 0 < d) :
      (irreds d).card * d ≤ (Fintype.card K)^d := by
    classical
    let P : K[X] := X^(Fintype.card K)^d - X
    have hdeg : P.natDegree = (Fintype.card K)^d :=
      FiniteField.X_pow_card_pow_sub_X_natDegree_eq K hd.ne' Fintype.one_lt_card
    have hP : P ≠ 0 :=
      FiniteField.X_pow_card_pow_sub_X_ne_zero K hd.ne' Fintype.one_lt_card
    have hprod : (∏ f ∈ irreds d, f) ∣ P := by
      apply Finset.prod_dvd_of_coprime (s := fun p : K[X] => p)
      · intro f hf g hg hfg
        obtain ⟨⟨hfm,hfd⟩,hfi⟩ := (mem_irreds).mp hf
        obtain ⟨⟨hgm,hgd⟩,_⟩ := (mem_irreds).mp hg
        apply (hfi.isCoprime_or_dvd g).resolve_right
        intro hdvd
        exact hfg (eq_of_monic_of_dvd_of_natDegree_le hfm hgm hdvd (by omega)).symm
      · intro f hf
        obtain ⟨⟨_,hfd⟩,hfi⟩ := (mem_irreds).mp hf
        simpa [P, Nat.card_eq_fintype_card] using
          (hfi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := d)).mp (hfd ▸ dvd_refl d)
    have h := natDegree_le_of_dvd hprod hP
    rw [hdeg, natDegree_prod_of_monic _ _ (fun f hf => ((mem_irreds).mp hf).1.1)] at h
    simpa [Finset.sum_congr rfl (fun f hf => ((mem_irreds).mp hf).1.2)] using h

  let multiples (p : K[X]) (l : ℕ) : Finset K[X] := by
    classical exact (monics l).image (fun g => p*g)

  have mem_multiples {p f : K[X]} {n d : ℕ} (hp : p.Monic) (hd : p.natDegree = d)
      (hf : f.Monic) (hn : f.natDegree = n) (hpf : p ∣ f) :
      f ∈ multiples p (n-d) := by
    classical
    obtain ⟨g, rfl⟩ := hpf
    have hg := hp.of_mul_monic_left hf
    have h := natDegree_mul hp.ne_zero hg.ne_zero
    exact Finset.mem_image.mpr ⟨g, (mem_monics).mpr ⟨hg,by omega⟩,rfl⟩

  have card_multiples_le (p : K[X]) (l : ℕ) :
      (multiples p l).card ≤ (Fintype.card K)^l := by
    classical exact Finset.card_image_le.trans_eq (card_monics l)

  let forbidden (d : ℕ) : Finset K[X] := by
    classical exact (irreds d).biUnion (fun p => multiples p (7-d))

  have card_forbidden_mul (d : ℕ) (hd : 0<d) (hd' : d≤7) :
      (forbidden d).card * d ≤ (Fintype.card K)^7 := by
    classical
    have h : (forbidden d).card ≤ (irreds d).card * (Fintype.card K)^(7-d) :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun p _ => card_multiples_le p _)
    calc
      _ ≤ ((irreds d).card * (Fintype.card K)^(7-d)) * d := Nat.mul_le_mul_right _ h
      _ = ((irreds d).card * d) * (Fintype.card K)^(7-d) := by ring
      _ ≤ (Fintype.card K)^d * (Fintype.card K)^(7-d) :=
        Nat.mul_le_mul_right _ (card_irreds_mul d hd)
      _ = _ := by rw [←pow_add, Nat.add_sub_of_le hd']

  let smoothSeven : Finset K[X] := by
    classical exact monics 7 \ (forbidden 4 ∪ forbidden 5 ∪ forbidden 6 ∪ forbidden 7)

  have smoothSeven_spec {f : K[X]} (hf : f ∈ smoothSeven) :
      f.Monic ∧ f.natDegree = 7 ∧
      (∀ p : K[X], p.Monic → Irreducible p → p ∣ f → p.natDegree ≤ 3) := by
    classical
    obtain ⟨hf,hno⟩ := Finset.mem_sdiff.mp hf
    obtain ⟨hm,hd⟩ := (mem_monics).mp hf
    refine ⟨hm, hd, ?_⟩
    intro p hp hi hpf
    have hle := natDegree_le_of_dvd hpf hm.ne_zero
    have hx : f ∈ forbidden p.natDegree := by
      apply Finset.mem_biUnion.mpr
      exact ⟨p, (mem_irreds).mpr ⟨⟨hp,rfl⟩,hi⟩, mem_multiples hp rfl hm hd hpf⟩
    by_contra hl
    have hor : p.natDegree = 4 ∨ p.natDegree = 5 ∨ p.natDegree = 6 ∨ p.natDegree = 7 := by omega
    apply hno
    rcases hor with h|h|h|h <;> rw [h] at hx <;> simp [hx]

  have smoothSeven_count : 23 * (Fintype.card K)^7 ≤ 100 * (smoothSeven).card := by
    classical
    have hu := Finset.card_union_le (forbidden 4) (forbidden 5)
    have hv := Finset.card_union_le (forbidden 4 ∪ forbidden 5) (forbidden 6)
    have hw := Finset.card_union_le (forbidden 4 ∪ forbidden 5 ∪ forbidden 6) (forbidden 7)
    have hs : (monics 7).card ≤ (smoothSeven).card +
        (forbidden 4 ∪ forbidden 5 ∪ forbidden 6 ∪ forbidden 7).card :=
      Finset.card_le_card_sdiff_add_card
    rw [card_monics] at hs
    have h4 := card_forbidden_mul 4 (by decide) (by decide)
    have h5 := card_forbidden_mul 5 (by decide) (by decide)
    have h6 := card_forbidden_mul 6 (by decide) (by decide)
    have h7 := card_forbidden_mul 7 (by decide) (by decide)
    omega

  let shared (d : ℕ) : Finset (K[X] × K[X]) := by
    classical exact (monics d).biUnion (fun p => (multiples p (7-d)) ×ˢ (multiples p (7-d)))

  have card_shared (d : ℕ) (hd : 0<d) (hd' : d≤7) :
      (shared d).card ≤ (Fintype.card K)^13 := by
    classical
    let q := Fintype.card K
    have h : (shared d).card ≤ (monics d).card * (q^(7-d)*q^(7-d)) := by
      apply Finset.card_biUnion_le_card_mul
      intro p _
      rw [Finset.card_product]
      exact Nat.mul_le_mul (card_multiples_le p _) (card_multiples_le p _)
    apply h.trans
    rw [card_monics]
    change q^d * (q^(7-d)*q^(7-d)) ≤ q^13
    rw [←pow_add, ←pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

  let pairs : Finset (K[X] × K[X]) := by
    classical exact (smoothSeven ×ˢ smoothSeven) \ ((range 7).biUnion (fun i => shared (i+1)))

  have pairs_count :
      (smoothSeven).card * (smoothSeven).card ≤ (pairs).card + 7*(Fintype.card K)^13 := by
    classical
    have hb : ((range 7).biUnion (fun i => shared (i+1))).card ≤
        (range 7).card * (Fintype.card K)^13 := by
      apply Finset.card_biUnion_le_card_mul
      intro i hi
      exact card_shared (i+1) (by omega) (by simpa using Finset.mem_range.mp hi)
    rw [Finset.card_range] at hb
    have h : (smoothSeven ×ˢ smoothSeven).card ≤ (pairs).card +
        ((range 7).biUnion (fun i => shared (i+1))).card := Finset.card_le_card_sdiff_add_card
    rw [Finset.card_product] at h
    omega

  have pair_coprime {z : K[X] × K[X]} (hz : z ∈ pairs) : IsCoprime z.1 z.2 := by
    classical
    obtain ⟨hpair,hno⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hf,hg⟩ := Finset.mem_product.mp hpair
    obtain ⟨hf, hfd, _⟩ := smoothSeven_spec hf
    obtain ⟨hg, hgd, _⟩ := smoothSeven_spec hg
    apply isCoprime_of_irreducible_dvd (fun h => hf.ne_zero h.1)
    intro p hi hpf hpg
    let a := normalize p
    have ha : a.Monic := monic_normalize hi.ne_zero
    have h1 : a ∣ z.1 := normalize_dvd_iff.mpr hpf
    have h2 : a ∣ z.2 := normalize_dvd_iff.mpr hpg
    have had := natDegree_le_of_dvd h1 hf.ne_zero
    have hap : 0<a.natDegree := ha.natDegree_pos_of_not_isUnit (by
      intro h
      exact hi.not_isUnit ((associated_normalize p).isUnit_iff.mpr h))
    have ha_eq : a.natDegree - 1 + 1 = a.natDegree := by omega
    apply hno
    apply Finset.mem_biUnion.mpr
    refine ⟨a.natDegree-1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [ha_eq]
    apply Finset.mem_biUnion.mpr
    exact ⟨a, (mem_monics).mpr ⟨ha,rfl⟩, Finset.mem_product.mpr
      ⟨mem_multiples ha rfl hf hfd h1,mem_multiples ha rfl hg hgd h2⟩⟩

  refine ⟨pairs, ?_, ?_⟩
  · intro z hz
    obtain ⟨hf,hg⟩ := Finset.mem_product.mp (Finset.mem_sdiff.mp hz).1
    obtain ⟨hf, hfd, hfs⟩ := smoothSeven_spec hf
    obtain ⟨hg, hgd, hgs⟩ := smoothSeven_spec hg
    exact ⟨hf,hfd,hg,hgd,pair_coprime hz,hfs,hgs⟩
  · let q := Fintype.card K
    have hs := Nat.mul_le_mul (smoothSeven_count) (smoothSeven_count)
    have he : (23*q^7)*(23*q^7) = 529*q^14 := by ring
    have he' : (100*(smoothSeven).card)*(100*(smoothSeven).card) =
        10000*((smoothSeven).card*(smoothSeven).card) := by ring
    change (23*q^7)*(23*q^7) ≤ _ at hs
    rw [he,he'] at hs
    have hp : (smoothSeven).card*(smoothSeven).card ≤ (pairs).card + 7*q^13 := pairs_count
    have hq' : 512*q^13 ≤ q^14 := by
      simpa [pow_succ q 13, mul_comm] using Nat.mul_le_mul_right (q^13) hq
    have hpos : 0 < q^13 := pow_pos Fintype.card_pos _
    have hsum : (∑ i ∈ range 14, q^i) ≤ 14*q^13 := by
      calc
        _ ≤ ∑ _i ∈ range 14, q^13 := Finset.sum_le_sum (fun i hi =>
          Nat.pow_le_pow_right Fintype.card_pos (by have := Finset.mem_range.mp hi; omega))
        _ = _ := by simp
    change (∑ i ∈ range 15, q^i) < _
    rw [Finset.sum_range_succ]
    omega

end A046932K4.CountPublic

namespace A046932K4

variable {E : Type*} [Field E]


theorem root_add {φ : E →+* E} {u v : E} (hu : (φ (φ (φ (φ u))) = φ u + u)) (hv : (φ (φ (φ (φ v))) = φ v + v)) :
    (φ (φ (φ (φ (u + v)))) = φ (u + v) + (u + v)) := by

  simp only [map_add, hu, hv]
  ring

theorem root_fixed_mul {φ : E →+* E} {c u : E} (hc : φ c = c) (hu : (φ (φ (φ (φ u))) = φ u + u)) :
    (φ (φ (φ (φ (c * u)))) = φ (c * u) + (c * u)) := by

  simp only [map_mul, hc, hu, mul_add]

theorem root_sq [CharP E 2] {φ : E →+* E} {u : E} (hu : (φ (φ (φ (φ u))) = φ u + u)) : (φ (φ (φ (φ (u ^ 2)))) = φ (u ^ 2) + (u ^ 2)) := by

  simp only [map_pow, hu, CharTwo.add_sq]

private theorem remove_factor (H : Subgroup Eˣ) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hprod : Units.mk0 (u * v) (mul_ne_zero hu hv) ∈ H) (hunit : Units.mk0 u hu ∈ H) :
    Units.mk0 v hv ∈ H := by
  have he : Units.mk0 (u * v) (mul_ne_zero hu hv) = Units.mk0 u hu * Units.mk0 v hv :=
    Units.ext rfl
  exact (H.mul_mem_cancel_left hunit).mp (he ▸ hprod)

/-- Roots and fixed scalars together form a larger additive space whose nonzero
elements lie in the same multiplicative subgroup. -/
theorem translatedRoot_mem [CharP E 2] {φ : E →+* E} (H : Subgroup Eˣ)
    (contains : ∀ (u : E) (hu : u ≠ 0), (φ (φ (φ (φ u))) = φ u + u) → Units.mk0 u hu ∈ H)
    {y u c : E} (hy : y ≠ 0) (hyRoot : (φ (φ (φ (φ y))) = φ y + y)) (huRoot : (φ (φ (φ (φ u))) = φ u + u))
    (hc : φ c = c) (hs : u + c ≠ 0) : Units.mk0 (u + c) hs ∈ H := by
  by_cases hu : u = 0
  · subst u
    have hc0 : c ≠ 0 := by simpa only [zero_add] using hs
    simp only [zero_add]
    apply remove_factor H hy hc0 _ (contains _ _ hyRoot)
    apply contains
    rw [mul_comm]
    exact root_fixed_mul hc hyRoot
  · apply remove_factor H hu hs _ (contains _ _ huRoot)
    apply contains
    rw [show u * (u + c) = u ^ 2 + c * u by ring]
    exact root_add (root_sq huRoot) (root_fixed_mul hc huRoot)

/-- All nonzero cubic, quadratic, linear, and constant values belong to H.
The linear multiplier a*y+b cancels the cubic term in the product. -/
theorem poly3_mem [CharP E 2] {φ : E →+* E} (H : Subgroup Eˣ)
    (contains : ∀ (u : E) (hu : u ≠ 0), (φ (φ (φ (φ u))) = φ u + u) → Units.mk0 u hu ∈ H)
    {y a b c d : E} (hy : y ≠ 0) (hr : (φ (φ (φ (φ y))) = φ y + y)) (hnot : φ y ≠ y)
    (ha : φ a = a) (hb : φ b = b) (hc : φ c = c) (hd : φ d = d)
    (hf : a * y ^ 3 + b * y ^ 2 + c * y + d ≠ 0) :
    Units.mk0 (a * y ^ 3 + b * y ^ 2 + c * y + d) hf ∈ H := by
  by_cases hl : a * y + b = 0
  · have ht : a * φ y + b = 0 := by
      simpa only [map_zero, map_add, map_mul, ha, hb] using congrArg φ hl
    have hab : a = 0 := by
      by_contra h
      exact hnot (mul_left_cancel₀ h (add_right_cancel (ht.trans hl.symm)))
    subst a
    simp only [zero_mul, zero_add] at hl
    subst b
    have hcd : c * y + d ≠ 0 := by simpa only [zero_mul, zero_add] using hf
    simpa only [zero_mul, zero_add] using
      translatedRoot_mem H contains hy hr (root_fixed_mul hc hr) hd hcd
  · have hlin := translatedRoot_mem H contains hy hr (root_fixed_mul ha hr) hb hl
    apply remove_factor H hl hf _ hlin
    let P := a * y ^ 3 + b * y ^ 2 + c * y + d
    have eqn : (a * y + b) * P = (a ^ 2 * (y ^ 2) ^ 2 + (a * c + b ^ 2) * y ^ 2 +
        (a * d + b * c) * y) + b * d := by
      calc
        _ = (a ^ 2 * (y ^ 2) ^ 2 + (a * c + b ^ 2) * y ^ 2 +
          (a * d + b * c) * y) + b * d + 2 * (a * b * y ^ 3) := by dsimp [P]; ring
        _ = _ := by rw [show (2 : E) = 0 from CharTwo.two_eq_zero, zero_mul, add_zero]
    have hn : (a * y + b) * P ≠ 0 := mul_ne_zero hl hf
    have hn' := hn
    rw [eqn] at hn'
    have hr' : (φ (φ (φ (φ (a ^ 2 * (y ^ 2) ^ 2 + (a * c + b ^ 2) * y ^ 2 + (a * d + b * c) * y)))) = φ (a ^ 2 * (y ^ 2) ^ 2 + (a * c + b ^ 2) * y ^ 2 + (a * d + b * c) * y) + (a ^ 2 * (y ^ 2) ^ 2 + (a * c + b ^ 2) * y ^ 2 + (a * d + b * c) * y)) :=
      root_add (root_add
      (root_fixed_mul (by simp only [map_pow, ha]) (root_sq (root_sq hr)))
      (root_fixed_mul (by simp only [map_add, map_mul, map_pow, ha, hb, hc]) (root_sq hr)))
      (root_fixed_mul (by simp only [map_add, map_mul, ha, hb, hc, hd]) hr)
    have hval := translatedRoot_mem H contains hy hr hr' (by simp only [map_mul, hb, hd]) hn'
    have heunit : Units.mk0 ((a * y + b) * P) hn = Units.mk0 _ hn' := Units.ext eqn
    exact heunit.symm ▸ hval

open Polynomial

/-- The subgroup containing the nonzero roots contains every nonzero evaluation
of a degree-at-most-three polynomial at any nonzero root. -/
theorem aeval_le_three_mem (F : Type*) [Field F] [Fintype F] [Algebra F E] [CharP E 2]
    (q : ℕ) (hq : Fintype.card F = q) (H : Subgroup Eˣ)
    (contains : ∀ (u:E) (hu:u≠0), u^(q^4)=u^q+u → Units.mk0 u hu ∈ H)
    (y : E) (hy : y ≠ 0) (hr : y^(q^4)=y^q+y) (P : F[X]) (hd : P.natDegree ≤ 3)
    (hP : aeval y P ≠ 0) : Units.mk0 (aeval y P) hP ∈ H := by
  let φ := (FiniteField.frobeniusAlgHom F E).toRingHom
  have hp (z : E) : φ z = z^q := by change z^(Fintype.card F) = _; rw [hq]
  have root (z : E) : (φ (φ (φ (φ z))) = φ z + z) ↔ z^(q^4)=z^q+z := by

    simp only [hp, ←pow_mul]
    ring_nf
  have hn : φ y ≠ y := by
    intro e
    have e' := (root y).mpr hr
    change φ (φ (φ (φ y))) = φ y + y at e'
    simp only [e] at e'
    exact hy (by linear_combination -e')
  have hfix (x : F) : φ (algebraMap F E x) = algebraMap F E x :=
    (FiniteField.frobeniusAlgHom F E).commutes x
  let c (i : ℕ) := algebraMap F E (P.coeff i)
  have he : aeval y P = c 3 * y^3 + c 2 * y^2 + c 1 * y + c 0 := by
    rw [aeval_eq_sum_range' (n:=4) (by omega) y]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Algebra.smul_def,c]
    ring
  have he' := he ▸ hP
  have h := poly3_mem H (fun u hu hh => contains u hu ((root u).mp hh)) hy ((root y).mpr hr) hn
    (hfix (P.coeff 3)) (hfix (P.coeff 2)) (hfix (P.coeff 1)) (hfix (P.coeff 0)) he'
  exact (show Units.mk0 (aeval y P) hP = Units.mk0 _ he' from Units.ext he).symm ▸ h

end A046932K4

namespace A046932K4
open Polynomial
open scoped Polynomial IntermediateField

theorem rootDegree (F E : Type*) [Field F] [Field E] [Fintype F] [Fintype E]
    [Algebra F E] [CharP E 2] (q : ℕ) (hq : Fintype.card F = q)
    (hr : Module.finrank F E = 15) {y : E} (hy : y ≠ 0) (hy4 : y^(q^4)=y^q+y) :
    (minpoly F y).natDegree = 15 := by
  classical
  let d := (minpoly F y).natDegree
  let K := IntermediateField.adjoin F {y}
  let : Fintype K := Fintype.ofFinite _
  let u : K := ⟨y, IntermediateField.mem_adjoin_simple_self F y⟩
  have hK : Fintype.card K = q^d := by
    rw [Module.card_eq_pow_finrank (K := F), hq]
    exact congrArg (q^·) (IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral y))
  have hp : y^(q^d) = y := by
    have hpow := FiniteField.pow_card u
    rw [hK] at hpow
    exact congrArg (fun (x : K) => (x : E)) hpow
  have hd : d ∣ 15 := hr ▸ minpoly.degree_dvd (Algebra.IsIntegral.isIntegral y)
  have hle : d ≤ 15 := Nat.le_of_dvd (by decide) hd
  have hc : d=1 ∨ d=3 ∨ d=5 ∨ d=15 := by
    generalize d = e at hd hle ⊢
    interval_cases e <;> first | decide | norm_num at hd
  let t (i : ℕ) := y^(q^i)
  have ht (i : ℕ) : (t i)^q = t (i+1) := by simp only [t,pow_succ q i,pow_mul]
  have h4 : t 4 = t 1 + t 0 := by simpa only [t, pow_one, pow_zero] using hy4
  have ha (a b : E) : (a+b)^q = a^q+b^q := by
    rw [←hq]
    exact (FiniteField.frobeniusAlgHom F E).map_add a b
  have h3bad (h3 : t 3 = t 0) : False := by
    have h := congrArg (fun z : E => z^q) h3
    change (t 3)^q = (t 0)^q at h
    simp only [ht] at h
    have hz : t 0 = 0 := by linear_combination h4.symm + h
    exact hy (by simpa [t] using hz)
  rcases hc with h | h | h | h
  · have h1 : t 1 = t 0 := by simpa [h,t] using hp
    have h2 := congrArg (fun z : E => z^q) h1
    change (t 1)^q = (t 0)^q at h2
    simp only [ht] at h2
    have h3 := congrArg (fun z : E => z^q) h2
    change (t 2)^q = (t 1)^q at h3
    simp only [ht] at h3
    exact (h3bad (h3.trans (h2.trans h1))).elim
  · exact (h3bad (by simpa [h,t] using hp)).elim
  · have h5 : t 5 = t 0 := by simpa [h,t] using hp
    have hh := congrArg (fun z : E => z^q) h4
    change (t 4)^q = (t 1 + t 0)^q at hh
    simp only [ha,ht] at hh
    have h2 : t 2 + t 1 = t 0 := hh.symm.trans h5
    have h3 := congrArg (fun z : E => z^q) h2
    change (t 2+t 1)^q = (t 0)^q at h3
    simp only [ha,ht] at h3
    have htwo : t 2 + t 2 = 0 := by
      rw [←two_mul, show (2 : E) = 0 from CharP.cast_eq_zero E 2, zero_mul]
    exact (h3bad (by linear_combination h3 + h2 - htwo)).elim
  · exact h

/-- A degree-fifteen field contains a full-degree root of the linearized quartic. -/
theorem exists_full_degree (F E : Type*) [Field F] [Field E] [Fintype F] [Fintype E]
    [Algebra F E] [CharP E 2] (q : ℕ) (hq : Fintype.card F = q)
    (hE : Fintype.card E = q^15) (hr : Module.finrank F E = 15) :
    ∃ y : E, y ≠ 0 ∧ y^(q^4) = y^q+y ∧ (minpoly F y).natDegree = 15 := by
  classical
  have hq1 : 1 < q := hq ▸ Fintype.one_lt_card
  let C (i : ℕ) : E[X] := X^(q^i)
  let R := C 8+C 7+C 5+C 3+C 2+C 1+C 0
  let P := C 11+R
  have hsmall : R.natDegree ≤ q^8 := by
    have hadd {p s : E[X]} (hp : p.natDegree ≤ q^8) (hs : s.natDegree ≤ q^8) :
        (p+s).natDegree ≤ q^8 := (natDegree_add_le p s).trans (max_le hp hs)
    have c8 (i : ℕ) (hi : i ≤ 8) : (C i).natDegree ≤ q^8 := by
      dsimp only [C]
      rw [natDegree_X_pow]
      exact Nat.pow_le_pow_right (by omega) hi
    exact hadd (hadd (hadd (hadd (hadd (hadd (c8 8 (by decide)) (c8 7 (by decide)))
      (c8 5 (by decide))) (c8 3 (by decide))) (c8 2 (by decide))) (c8 1 (by decide)))
      (c8 0 (by decide))
  have hd : P.natDegree = q^11 := by
    dsimp only [P]
    have hbig : (C 11).natDegree = q^11 := natDegree_X_pow _
    rw [natDegree_add_eq_left_of_natDegree_lt (hbig ▸ hsmall.trans_lt
      (Nat.pow_lt_pow_right hq1 (by decide : 8 < 11))), hbig]
  have hn : P ≠ 0 := by
    intro h
    have hp : 0 < q^11 := pow_pos (by omega) _
    rw [h, natDegree_zero] at hd
    omega
  obtain ⟨z,hz⟩ := P.exists_eval_ne_zero_of_natDegree_lt_card hn (by
    rw [Cardinal.mk_fintype, hd, hE]
    exact_mod_cast (Nat.pow_lt_pow_right hq1 (by decide : 11 < 15)))
  let t (i : ℕ) := z^(q^i)
  let y := t 11+(t 8+t 7+t 5+t 3+t 2+t 1+t 0)
  have hy : y ≠ 0 := by simpa [y,t,P,R,C] using hz
  have ha1 (a b : E) : (a+b)^q=a^q+b^q := by
    rw [←hq]
    exact (FiniteField.frobeniusAlgHom F E).map_add a b
  have ha (r : ℕ) (a b : E) : (a+b)^(q^r)=a^(q^r)+b^(q^r) := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, ha1]
  have ht (i r : ℕ) : (t i)^(q^r)=t (i+r) := by simp only [t,pow_add,pow_mul]
  have hp (r : ℕ) : y^(q^r) = t (11+r)+(t (8+r)+t (7+r)+t (5+r)+t (3+r)+t (2+r)+t (1+r)+t (0+r)) := by
    simp only [y,ha,ht]
  have h15 : t 15 = t 0 := by simp [t,←hE,FiniteField.pow_card]
  have hs (a : E) : a+a=0 := by
    rw [← two_mul,show (2:E) = 0 from CharP.cast_eq_zero E 2,zero_mul]
  have heq : y^(q^4)=y^q+y := by
    have h1 : y^q=t 12+(t 9+t 8+t 6+t 4+t 3+t 2+t 1) := by simpa using hp 1
    rw [hp,h1]
    change t 15+(t 12+t 11+t 9+t 7+t 6+t 5+t 4)=
      (t 12+(t 9+t 8+t 6+t 4+t 3+t 2+t 1))+(t 11+(t 8+t 7+t 5+t 3+t 2+t 1+t 0))
    rw [h15]
    linear_combination -hs (t 8)-hs (t 3)-hs (t 2)-hs (t 1)
  exact ⟨y,hy,heq,rootDegree F E q hq hr hy heq⟩


end A046932K4

namespace A046932.FanoCounting

open Polynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

theorem eq_zero_of_aeval_zero_of_small_degree (y : E) (w : K[X])
    (hw : w.natDegree < (minpoly K y).natDegree) (h : aeval y w = 0) : w = 0 := by
  by_contra hne
  exact (not_le_of_gt hw) (natDegree_le_of_dvd (minpoly.dvd K y h) hne)

/-- A reduced monic fraction of bounded bidegree is determined by its projective
evaluation at an element of degree strictly larger than twice that bound. -/
theorem projective_fraction_unique (y : E) (d : ℕ)
    (hy : d + d < (minpoly K y).natDegree)
    (f g f' g' : K[X]) (c : K)
    (hf : f.Monic) (hg : g.Monic) (hf' : f'.Monic) (hg' : g'.Monic)
    (hfd : f.natDegree ≤ d) (hgd : g.natDegree ≤ d)
    (hfd' : f'.natDegree ≤ d) (hgd' : g'.natDegree ≤ d)
    (hfg : IsCoprime f g) (hfg' : IsCoprime f' g')
    (he : aeval y f / aeval y g =
      algebraMap K E c * (aeval y f' / aeval y g')) :
    f = f' ∧ g = g' ∧ c = 1 := by
  have hg0 : aeval y g ≠ 0 := fun h =>
    hg.ne_zero (eq_zero_of_aeval_zero_of_small_degree y g (by omega) h)
  have hg0' : aeval y g' ≠ 0 := fun h =>
    hg'.ne_zero (eq_zero_of_aeval_zero_of_small_degree y g' (by omega) h)
  have hcross : f * g' = C c * (f' * g) := by
    apply sub_eq_zero.mp
    apply eq_zero_of_aeval_zero_of_small_degree y
    · exact (natDegree_sub_le _ _).trans_lt (max_lt
        ((natDegree_mul_le_of_le hfd hgd').trans_lt hy)
        ((natDegree_C_mul_le _ _).trans_lt ((natDegree_mul_le_of_le hfd' hgd).trans_lt hy)))
    · simp only [map_sub, map_mul, aeval_C, sub_eq_zero]
      field_simp [hg0, hg0'] at he
      simpa [mul_assoc, mul_comm, mul_left_comm] using he
  have hc : c = 1 := by
    have hcoeff := congrArg leadingCoeff hcross
    simpa [Polynomial.leadingCoeff_mul, hf.leadingCoeff, hg.leadingCoeff,
      hf'.leadingCoeff, hg'.leadingCoeff] using hcoeff.symm
  rw [hc, C_1, one_mul] at hcross
  have hdvd : f ∣ f' := hfg.dvd_of_dvd_mul_right (hcross ▸ dvd_mul_right _ _)
  have hdvd' : f' ∣ f := hfg'.dvd_of_dvd_mul_right (hcross.symm ▸ dvd_mul_right _ _)
  have heq : f = f' := eq_of_monic_of_associated hf hf' (associated_of_dvd_dvd hdvd hdvd')
  rw [← heq] at hcross
  exact ⟨heq, (mul_left_cancel₀ hf.ne_zero hcross).symm, hc⟩

end A046932.FanoCounting

namespace A046932K4
open Polynomial
open scoped Polynomial
open UniqueFactorizationMonoid

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- A multiplicative submonoid containing all monic polynomials of degree at most three
contains every monic polynomial whose irreducible factors have degree at most three. -/
theorem smooth_mem (P : Submonoid F[X]) (low : ∀ f : F[X], f.Monic → f.natDegree ≤ 3 → f ∈ P)
    (f : F[X]) (hf : f.Monic)
    (hs : ∀ g : F[X], g.Monic → Irreducible g → g ∣ f → g.natDegree ≤ 3) : f ∈ P := by
  classical
  have eqn : (normalizedFactors f).prod = f :=
    (prod_normalizedFactors_eq hf.ne_zero).trans hf.normalize_eq_self
  rw [←eqn]
  apply P.multiset_prod_mem
  intro g hg
  have hir := irreducible_of_normalized_factor g hg
  have hm := (normalize_eq_self_iff_monic hir.ne_zero).mp (normalize_normalized_factor g hg)
  exact low g hm (hs g hm hir (dvd_of_mem_normalizedFactors hg))

theorem scaled_pair_bound [Fintype F] [Fintype E] (H : Subgroup Eˣ) (y : E)
    (hy : (minpoly F y).natDegree = 15)
    (S : Finset (F[X] × F[X]))
    (pairInfo : ∀ z ∈ S, z.1.Monic ∧ z.1.natDegree = 7 ∧ z.2.Monic ∧
      z.2.natDegree = 7 ∧ IsCoprime z.1 z.2)
    (scalars : ∀ c : Fˣ, Units.map (algebraMap F E).toMonoidHom c ∈ H)
    (inH : ∀ z ∈ S, ∃ u v : H, ((u.val : Eˣ) : E) = aeval y z.1 ∧
      ((v.val : Eˣ) : E) = aeval y z.2) :
    (Fintype.card F - 1) * S.card ≤ Nat.card H := by
  classical
  let U (z : ↥S) := (inH z z.property).choose
  let V (z : ↥S) := (inH z z.property).choose_spec.choose
  have spec (z : ↥S) : (((U z).val : Eˣ) : E) = aeval y z.val.1 ∧
      (((V z).val : Eˣ) : E) = aeval y z.val.2 := (inH z z.property).choose_spec.choose_spec
  let sc (c : Fˣ) : H := ⟨_,scalars c⟩
  let code (x : Fˣ × ↥S) : H := sc x.1 * U x.2 / V x.2
  have inj : Function.Injective code := by
    rintro ⟨c,z⟩ ⟨c',z'⟩ h
    have he := congrArg (fun a : H => ((a.val : Eˣ) : E)) h
    simp only [code, sc, Subgroup.coe_div, Subgroup.coe_mul, Units.val_div_eq_div_val, Units.val_mul, Units.coe_map] at he
    change algebraMap F E (c:F) * (((U z).val : Eˣ) : E) / (((V z).val : Eˣ) : E) =
      algebraMap F E (c':F) * (((U z').val : Eˣ) : E) / (((V z').val : Eˣ) : E) at he
    rw [(spec z).1,(spec z).2,(spec z').1,(spec z').2] at he
    obtain ⟨hf, hfd, hg, hgd, hcop⟩ := pairInfo z z.property
    obtain ⟨hf', hfd', hg', hgd', hcop'⟩ := pairInfo z' z'.property
    have hfrac : aeval y z.val.1 / aeval y z.val.2 =
        algebraMap F E ((c':F)/(c:F)) * (aeval y z'.val.1 / aeval y z'.val.2) := by
      have hscalar : algebraMap F E (c:F) * algebraMap F E ((c':F)/(c:F)) =
          algebraMap F E (c':F) := by
        rw [← map_mul]
        exact congrArg (algebraMap F E) (mul_div_cancel₀ (c':F) c.ne_zero)
      have hc : algebraMap F E (c:F) ≠ 0 := (_root_.map_ne_zero (algebraMap F E)).mpr c.ne_zero
      apply mul_left_cancel₀ hc
      calc
        _ = algebraMap F E (c':F) * (aeval y z'.val.1 / aeval y z'.val.2) := by
          simpa only [mul_div_assoc] using he
        _ = _ := by rw [← mul_assoc, hscalar]
    obtain ⟨h1,h2,hc⟩ := A046932.FanoCounting.projective_fraction_unique y 7
      (by omega) _ _ _ _ _ hf hg hf' hg' (by omega) (by omega) (by omega)
      (by omega) hcop hcop' hfrac
    exact Prod.ext (Units.ext ((div_eq_one_iff_eq c.ne_zero).mp hc).symm)
      (Subtype.ext (Prod.ext h1 h2))
  have h := Nat.card_le_card_of_injective code inj
  simpa [Nat.card_prod,Nat.card_units,Fintype.card_units] using h

theorem index_lt_of_pairs [Fintype F] [Fintype E] (H : Subgroup Eˣ) (n : ℕ)
    (he : Fintype.card E = Fintype.card F ^ 15)
    (h : (Fintype.card F - 1)*n ≤ Nat.card H)
    (size : (∑ i ∈ Finset.range 15, Fintype.card F ^ i) < 31*n) : H.index < 31 := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hgeo : (q-1) * (∑ i ∈ Finset.range 15, q^i) = q^15-1 := by
    rw [Nat.geomSum_eq hq, Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one q 15)]
  by_contra! hn
  have h' := Nat.mul_le_mul hn h
  rw [H.index_mul_card, Nat.card_units, Nat.card_eq_fintype_card, he] at h'
  have hsmall := Nat.mul_lt_mul_of_pos_left size (show 0 < q-1 by omega)
  change (q-1) * (∑ i ∈ Finset.range 15, q^i) < (q-1)*(31*n) at hsmall
  rw [hgeo] at hsmall
  change 31*((q-1)*n) ≤ q^15-1 at h'
  rw [mul_left_comm] at h'
  omega

end A046932K4

namespace A046932K4
open Polynomial
open scoped Polynomial

variable {F E : Type*} [Field F] [Field E] [Fintype F] [Fintype E] [Algebra F E] [CharP E 2]

theorem scalar_dvd_card (H : Subgroup Eˣ)
    (scalars : ∀ c : Fˣ, Units.map (algebraMap F E).toMonoidHom c ∈ H) :
    Fintype.card F - 1 ∣ Nat.card H := by
  let sc := (Units.map (algebraMap F E).toMonoidHom).codRestrict H scalars
  have hi : Function.Injective sc := fun a b h =>
    Units.map_injective (algebraMap F E).injective (congrArg Subtype.val h)
  have h := Subgroup.card_dvd_of_injective sc hi
  rw [Nat.card_units, @Nat.card_eq_fintype_card F _] at h
  exact h

theorem scalars_from_root (H : Subgroup Eˣ) (q : ℕ) (hq : Fintype.card F = q)
    (contains : ∀ (z:E) (hz:z≠0), z^(q^4)=z^q+z → Units.mk0 z hz ∈ H)
    (y : E) (hy : y ≠ 0) (hr : y^(q^4) = y^q+y) (c : Fˣ) :
    Units.map (algebraMap F E).toMonoidHom c ∈ H := by
  have hn : aeval y (C (c : F)) ≠ 0 := by
    rw [aeval_C]
    exact (_root_.map_ne_zero (algebraMap F E)).mpr c.ne_zero
  have h := aeval_le_three_mem F q hq H contains y hy hr (C (c:F)) (by simp) hn
  have e : Units.mk0 (aeval y (C (c:F))) hn = Units.map (algebraMap F E).toMonoidHom c :=
    Units.ext (aeval_C _ _)
  exact e ▸ h

/-- For a degree-fifteen root, the large-field count forces the subgroup index below 31. -/
theorem large_index_lt [CharP F 2] (q : ℕ) (hq : Fintype.card F = q)
    (hbig : 512 ≤ q) (he : Fintype.card E = q^15) (H : Subgroup Eˣ)
    (contains : ∀ (z:E) (hz:z≠0), z^(q^4)=z^q+z → Units.mk0 z hz ∈ H)
    (y : E) (hy : y ≠ 0) (hr : y^(q^4) = y^q+y) (hd : (minpoly F y).natDegree = 15) :
    H.index < 31 := by
  classical
  obtain ⟨S,hS,hsize⟩ := CountPublic.exists_pairs F (by simpa only [hq] using hbig)
  let P : Submonoid F[X] :=
    (H.toSubmonoid.map (Units.coeHom E)).comap (aeval y).toRingHom.toMonoidHom
  have low (f : F[X]) (hm : f.Monic) (hfd : f.natDegree ≤ 3) : f ∈ P := by
    have hn : aeval y f ≠ 0 := fun h => hm.ne_zero
      (A046932.FanoCounting.eq_zero_of_aeval_zero_of_small_degree y f (by omega) h)
    exact ⟨Units.mk0 (aeval y f) hn, aeval_le_three_mem F q hq H contains y hy hr f hfd hn, rfl⟩
  have val (f : F[X]) (hm : f.Monic)
      (hs : ∀ g : F[X], g.Monic → Irreducible g → g ∣ f → g.natDegree ≤ 3) :
      ∃ u : H, ((u.val : Eˣ) : E) = aeval y f := by
    obtain ⟨u,hu,hu'⟩ := smooth_mem P low f hm hs
    exact ⟨⟨u,hu⟩,hu'⟩
  refine index_lt_of_pairs (F:=F) H S.card (by simpa only [hq] using he) ?_ hsize
  refine scaled_pair_bound H y hd S ?_ (scalars_from_root H q hq contains y hy hr) ?_
  · intro z hz
    obtain ⟨h1,h2,h3,h4,h5,_,_⟩ := hS z hz
    exact ⟨h1,h2,h3,h4,h5⟩
  · intro z hz
    obtain ⟨h1,_,h3,_,_,hf,hg⟩ := hS z hz
    obtain ⟨u,hu⟩ := val _ h1 hf
    obtain ⟨v,hv⟩ := val _ h3 hg
    exact ⟨u,v,hu,hv⟩

end A046932K4

namespace A046932K4

/-- Embed the field with 2^m elements and recover relative degree 15 from the cardinalities. -/
theorem over_base {E : Type*} [Field E] [Fintype E] [CharP E 2]
    (m : ℕ) (hm : m ≠ 0) (he : Fintype.card E = (2^m)^15) (P : Prop)
    (go : ∀ (F : Type) [Field F] [Fintype F] [CharP F 2] [Algebra F E],
      Fintype.card F = 2^m → Module.finrank F E = 15 → P) : P := by
  classical
  let F := GaloisField 2 m
  let : Fintype F := Fintype.ofFinite F
  let : Algebra (ZMod 2) E := ZMod.algebra E 2
  have hF : Fintype.card F = 2^m := Fintype.card_eq_nat_card.trans (GaloisField.card 2 m hm)
  have hrF : Module.finrank (ZMod 2) F = m := GaloisField.finrank 2 hm
  have hrE : Module.finrank (ZMod 2) E = m*15 := by
    have h := FiniteField.pow_finrank_eq_card 2 E
    rw [he, ←pow_mul] at h
    exact (Nat.pow_right_injective (by decide : 2 ≤ 2)) h
  obtain ⟨i⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (show Module.finrank (ZMod 2) F ∣ Module.finrank (ZMod 2) E by rw [hrF,hrE]; exact dvd_mul_right _ _)
  let : Algebra F E := i.toRingHom.toAlgebra
  apply go F hF
  have h := Module.card_eq_pow_finrank (K:=F) (V:=E)
  rw [he,hF] at h
  exact (Nat.pow_right_injective (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hm)) h.symm

end A046932K4

namespace A046932K4.Public
open Polynomial
open scoped Polynomial

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem small_periods : OMA.S_oeis_a046932.a 4 = 15 ∧ OMA.S_oeis_a046932.a 585 = 5026338869833 := by
  classical
  let tri (n : ℕ) : (ZMod 2)[X] := X^n+X+1
  let root (n : ℕ) := AdjoinRoot.root (tri n)
  have plusSelf {R : Type} [CommRing R] [Algebra (ZMod 2) R] (a : R) : a+a=0 := by
    have h : (2:R)=0 := by
      simpa only [map_ofNat, map_zero] using congrArg (algebraMap (ZMod 2) R) (show (2:(ZMod 2))=0 by decide)
    rw [← two_mul,h,zero_mul]

  have plusOne {R : Type} [CommRing R] [Algebra (ZMod 2) R] (a : R) : a+1=0 ↔ a=1 := by
    constructor
    · intro e; linear_combination e - plusSelf (1:R)
    · rintro rfl; exact plusSelf _

  have root_rel (n : ℕ) : (root n)^n = root n + 1 := by
    have e := AdjoinRoot.mk_self (f := tri n)
    change AdjoinRoot.mk (tri n) (X^n+X+1) = 0 at e
    simp only [map_add, map_pow, AdjoinRoot.mk_X, map_one] at e
    change (AdjoinRoot.root (tri n))^n = AdjoinRoot.root (tri n) + 1
    linear_combination e - plusSelf (AdjoinRoot.root (tri n)) - plusSelf (1 : AdjoinRoot (tri n))

  have period_eq_order (n : ℕ) : OMA.S_oeis_a046932.a n = orderOf (root n) := by
    classical
    have dv (i : ℕ) : tri n ∣ (X^i+1 : (ZMod 2)[X]) ↔ (root n)^i=1 := by
      rw [← AdjoinRoot.mk_eq_zero]
      simp only [map_add,map_pow,AdjoinRoot.mk_X,map_one,plusOne,root]
    unfold OMA.S_oeis_a046932.a
    change sInf {m : ℕ | 0 < m ∧ tri n ∣ (X^m+1 : (ZMod 2)[X])} = _
    simp_rw [dv]
    let x := root n
    change sInf {m : ℕ | 0 < m ∧ x^m=1} = orderOf x
    by_cases hx : orderOf x=0
    · have he : {m : ℕ | 0 < m ∧ x^m=1} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro m hm
        exact orderOf_eq_zero_iff'.mp hx m hm.1 hm.2
      rw [he,Nat.sInf_empty,hx]
    · have hm : orderOf x ∈ {m : ℕ | 0 < m ∧ x^m=1} := ⟨Nat.pos_of_ne_zero hx,pow_orderOf_eq_one _⟩
      apply le_antisymm (Nat.sInf_le hm)
      have hs := Nat.sInf_mem ⟨_,hm⟩
      exact Nat.le_of_dvd hs.1 (orderOf_dvd_of_pow_eq_one hs.2)

  let add (s t : List Bool) : List Bool :=
    s.foldr (fun h (rec : List Bool → List Bool) u => match u with
      | [] => h :: rec []
      | g::v => (h ^^ g)::rec v) id t
  let shift (s : List Bool) := match s with
    | [] => []
    | h::t => false::h::t
  let square (s : List Bool) := s.foldr (fun h z => h :: shift z) []
  let foldMod (n : ℕ) (l : List Bool) :=
    add (l.take n) (add (l.drop n) (shift (l.drop n)))
  let power (n : ℕ) (s : List Bool) := s.foldr (fun h t =>
    let u := foldMod n (square t)
    if h then foldMod n (shift u) else u) [true]
  let exponent (s : List Bool) := s.foldr (fun h t => 2*t+h.toNat) 0
  let clean (s : List Bool) := s.foldr (fun h t => match t with
    | [] => if h then [true] else []
    | a::b => h::a::b) []
  let bit {R : Type} [Zero R] [One R] (a : Bool) : R := if a then 1 else 0
  let value {R : Type} [CommRing R] (x : R) (s : List Bool) :=
    s.foldr (fun a t => bit a+x*t) 0
  have addN (s : List Bool) : add [] s = s := rfl
  have addRN (s : List Bool) : add s [] = s := by
    induction s with
    | nil => rfl
    | cons h t ih => exact congrArg (h :: ·) ih
  have addC (h g : Bool) (s t : List Bool) :
      add (h::s) (g::t) = (h ^^ g) :: add s t := rfl
  have valueN {R : Type} [CommRing R] (x : R) : value x [] = 0 := rfl
  have valueC {R : Type} [CommRing R] (x : R) (b : Bool) (s : List Bool) :
      value x (b::s) = bit b + x*value x s := rfl
  have sqN : square [] = [] := rfl
  have sqC (b : Bool) (s : List Bool) : square (b::s) = b :: shift (square s) := rfl
  have powN (n : ℕ) : power n [] = [true] := rfl
  have expN : exponent [] = 0 := rfl
  have cleanC (b : Bool) (s : List Bool) : clean (b::s) =
      match clean s with
      | [] => if b then [true] else []
      | h::t => b::h::t := rfl

  have value_add {R : Type} [CommRing R] [Algebra (ZMod 2) R] (x : R) (s t) : value x (add s t) = value x s + value x t := by
    induction s generalizing t with
    | nil => simp [addN,valueN]
    | cons h s ih =>
      cases t with
      | nil => simp [addRN,valueN,valueC]
      | cons g t =>
        simp only [addC,valueC,ih,mul_add]
        have e : (bit (h ^^ g) : R) = bit h + bit g := by
          cases h <;> cases g <;> simp [bit,plusSelf]
        rw [e]; abel

  have value_shift {R : Type} [CommRing R] (x : R) (s) : value x (shift s) = x*value x s := by
    cases s <;> simp [shift,valueN,valueC,bit]

  have value_square {R : Type} [CommRing R] [Algebra (ZMod 2) R] (x : R) (s) : value x (square s) = (value x s)^2 := by
    induction s with
    | nil => simp [sqN,valueN]
    | cons h t ih =>
      simp only [sqC,valueC,value_shift,ih]
      have e : (2:R) = 0 := by simpa only [one_add_one_eq_two] using plusSelf (1:R)
      cases h <;> simp [bit,add_sq,e,mul_pow] <;> ring

  have value_append {R : Type} [CommRing R] (x : R) (a b) :
      value x (a++b) = value x a + x^a.length * value x b := by
    induction a with
    | nil => simp [valueN]
    | cons h t ih => simp only [List.cons_append,valueC,ih,List.length_cons,pow_succ]; ring

  have value_foldMod {R : Type} [CommRing R] [Algebra (ZMod 2) R] (x : R) {n : ℕ} (hx : x^n=x+1) (s : List Bool) :
      value x (foldMod n s) = value x s := by
    by_cases hs : n ≤ s.length
    · have e := value_append x (s.take n) (s.drop n)
      rw [List.take_append_drop,List.length_take,Nat.min_eq_left hs,hx] at e
      change value x (add (s.take n) (add (s.drop n) (shift (s.drop n)))) = value x s
      rw [value_add,value_add,value_shift,e]; ring
    · simp [foldMod,List.take_of_length_le (by omega : s.length ≤ n),
        List.drop_eq_nil_of_le (by omega : s.length ≤ n),value_add,valueN,shift]

  have value_power {R : Type} [CommRing R] [Algebra (ZMod 2) R] (x : R) {n : ℕ} (hx : x^n=x+1) (ds) :
      value x (power n ds) = x^exponent ds := by
    induction ds with
    | nil => simp [powN,valueN,valueC,bit,expN]
    | cons h t ih =>
      cases h
      · change value x (foldMod n (square (power n t))) = x^(2*exponent t+0)
        rw [value_foldMod x hx, value_square, ih, Nat.add_zero, Nat.mul_comm 2 (exponent t), pow_mul]
      · change value x (foldMod n (shift (foldMod n (square (power n t))))) = x^(2*exponent t+1)
        rw [value_foldMod x hx, value_shift, value_foldMod x hx, value_square, ih,
          pow_succ x (2*exponent t), Nat.mul_comm 2 (exponent t), pow_mul]
        exact mul_comm _ _

  have value_clean {R : Type} [CommRing R] (x : R) (s) : value x (clean s) = value x s := by
    induction s with
    | nil => rfl
    | cons h t ih =>
      simp only [cleanC,valueC]
      generalize he : clean t = u at ih ⊢
      cases u with
      | nil => cases h <;> simp [valueN,valueC,bit] at ih ⊢ <;> simp [← ih]
      | cons b c => simp [valueC,← ih]

  let P (l : List Bool) : (ZMod 2)[X] := value (X : (ZMod 2)[X]) l

  have poly_coeff (l : List Bool) (i : ℕ) : (P l).coeff i = bit (l.getD i false) := by
    induction l generalizing i with
    | nil => simp [P,valueN,bit]
    | cons h t ih =>
      change (bit h + X * P t).coeff i = _
      cases i with
      | zero => cases h <;> simp [bit]
      | succ i => cases h <;> simp [bit,coeff_X_mul,coeff_one,ih]

  have value_mk (n : ℕ) (l) : AdjoinRoot.mk (tri n) (P l) = value (root n) l := by
    induction l with
    | nil => simp [P,valueN]
    | cons h t ih =>
      change AdjoinRoot.mk (tri n) (bit h + X*P t) = bit h + root n*value (root n) t
      cases h <;> simp [bit,map_add,map_mul,AdjoinRoot.mk_X,ih,root]

  have modulus_degree {n : ℕ} (hn : 2 ≤ n) : (tri n).degree = n := by
    change ((X^n+X+1 : (ZMod 2)[X])).degree = n
    rw [show (X^n+X+1 : (ZMod 2)[X]) = X^n+(X+1) by ring]
    apply (degree_add_eq_left_of_degree_lt ?_).trans
    · simp
    · rw [← C_1 (R := (ZMod 2)),degree_X_add_C,degree_X_pow]
      exact_mod_cast (show 1 < n by omega)

  have power_ne_one {n : ℕ} (hn : 2 ≤ n) (ds : List Bool) (i : ℕ)
      (hb : (power n ds).length ≤ n)
      (hd : (power n ds).getD i false ≠ (i == 0)) : (root n)^(exponent ds) ≠ 1 := by
    let l := power n ds
    have hp : P l - 1 ≠ 0 := by
      intro e
      have e' := congrArg (fun f : (ZMod 2)[X] => f.coeff i) e
      simp only [coeff_sub,coeff_zero,poly_coeff] at e'
      have hinj : Function.Injective (bit (R:=(ZMod 2))) := by
        intro u v; cases u <;> cases v <;> decide
      apply hd
      apply hinj
      calc
        bit (l.getD i false) = (1 : (ZMod 2)[X]).coeff i := sub_eq_zero.mp e'
        _ = bit (i == 0) := by cases i <;> simp [bit,coeff_one]
    have short : (P l - 1).degree < (tri n).degree := by
      rw [modulus_degree hn,degree_lt_iff_coeff_zero]
      intro j hj
      have hj0 : j ≠ 0 := by omega
      have hlen : l.length ≤ j := le_trans hb hj
      rw [coeff_sub,poly_coeff,List.getD_eq_default _ _ hlen]
      simp [bit,coeff_one,hj0]
    intro he
    apply hp
    apply eq_zero_of_dvd_of_degree_lt _ short
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub,map_one,value_mk,value_power _ (root_rel _) ds,he,sub_self]

  have power_one {n : ℕ} (ds : List Bool) (h : clean (power n ds) = [true]) :
      (root n)^(exponent ds) = 1 := by
    rw [← value_power (root n) (root_rel _) ds,← value_clean,h]
    simp [valueN,valueC,bit]

  constructor
  · rw [period_eq_order]
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · exact power_one (n := 4) [true,true,true,true] (by decide +kernel)
    · intro p hp hd
      have h : p ∈ (15 : ℕ).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp,hd,by decide⟩
      rw [show (15 : ℕ).primeFactors = {3,5} by decide +kernel] at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact power_ne_one (n := 4) (by decide) [true,false,true] 0
          (by decide +kernel) (by decide +kernel)
      · exact power_ne_one (n := 4) (by decide) [true,true] 0
          (by decide +kernel) (by decide +kernel)
  · rw [period_eq_order]
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · exact power_one (n := 585) [true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true] (by decide +kernel)
    · intro p hp hd
      have hfac : p ∣ 31 * (73 * (151 * (631 * 23311))) := hd
      simp only [Nat.Prime.dvd_mul hp] at hfac
      have hprime {b : ℕ} (hb : b.Prime) (h : p ∣ b) : p = b :=
        ((Nat.dvd_prime hb).mp h).resolve_left hp.ne_one
      rcases hfac with h | h | h | h | h
      · have eq := hprime (by decide : Nat.Prime 31) h
        subst p
        exact power_ne_one (n := 585) (by decide) [true,true,true,false,true,false,false,true,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true] 0 (by decide +kernel) (by decide +kernel)
      · have eq := hprime (by decide : Nat.Prime 73) h
        subst p
        exact power_ne_one (n := 585) (by decide) [true,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,true] 0 (by decide +kernel) (by decide +kernel)
      · have eq := hprime (by decide : Nat.Prime 151) h
        subst p
        exact power_ne_one (n := 585) (by decide) [true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true] 0 (by decide +kernel) (by decide +kernel)
      · have eq := hprime (by decide : Nat.Prime 631) h
        subst p
        exact power_ne_one (n := 585) (by decide) [true,true,true,true,true,true,false,false,true,false,false,false,false,false,false,true,false,true,false,true,false,false,true,true,false,true,false,true,true,false,true,true,true] 2 (by decide +kernel) (by decide +kernel)
      · have eq := hprime (by norm_num : Nat.Prime 23311) h
        subst p
        exact power_ne_one (n := 585) (by decide) [true,true,true,false,false,true,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,true,true,false,false,true,true] 1 (by decide +kernel) (by decide +kernel)

theorem a_four : OMA.S_oeis_a046932.a 4 = 15 := small_periods.1

theorem period_585 : OMA.S_oeis_a046932.a 585 = 5026338869833 := small_periods.2


end A046932K4.Public

namespace A046932K4

open OMA.S_oeis_a046932
set_option maxRecDepth 32768 in
private theorem small_residues :
    ∀ p : Fin 31, p.val.Prime → ∀ r : Fin 31,
      (∑ j ∈ Finset.range 15, (8 * r.val^6)^j) % p.val ≠ 0 := by
  decide +kernel

/-- Every prime divisor of the length-15 geometric sum is at least 31 when m = 3 mod 6. -/
theorem prime_ge (m p : ℕ) (hm : m % 6 = 3) (hp : p.Prime)
    (hd : p ∣ ((2^m)^15-1)/(2^m-1)) : 31 ≤ p := by
  by_contra! hsmall
  let t := 2^(m/6)
  have he : (2 : ℕ)^m = 8*t^6 := by
    calc
      2^m = 2^(3+(m/6)*6) := by congr 1 <;> omega
      _ = _ := by rw [pow_add,pow_mul]; rfl
  have hq : 1 < (2:ℕ)^m := one_lt_pow₀ (by decide) (by omega)
  rw [← Nat.geomSum_eq hq 15] at hd
  let r := t % p
  have hr : r < 31 := (Nat.mod_lt t hp.pos).trans hsmall
  apply small_residues ⟨p,hsmall⟩ hp ⟨r,hr⟩
  have hbase : 8*r^6 ≡ 2^m [MOD p] := by
    rw [he]
    exact ((Nat.mod_modEq t p).pow 6).mul_left 8
  exact Eq.trans (Nat.ModEq.sum (s := Finset.range 15) (fun j _ => hbase.pow j))
    (Nat.mod_eq_zero_of_dvd hd)

/-- The scalar-unit contribution removes the factor q−1 from the order of the ambient group. -/
theorem eq_top_of_index_lt {E : Type*} [Field E] [Fintype E] (m : ℕ) (hm : m % 6 = 3)
    (hcard : Fintype.card E = (2^m)^15) (H : Subgroup Eˣ)
    (hscalar : 2^m-1 ∣ Nat.card H) (hindex : H.index < 31) : H = ⊤ := by
  obtain ⟨c,hc⟩ := hscalar
  have hq : 1 < (2 : ℕ)^m := one_lt_pow₀ (by decide) (by omega)
  have he := H.card_mul_index
  rw [Nat.card_units,@Nat.card_eq_fintype_card E _,hcard,hc,Nat.mul_assoc] at he
  have hj : H.index ∣ ((2^m)^15-1)/(2^m-1) := by
    rw [← he, Nat.mul_div_cancel_left _ (by omega)]
    exact dvd_mul_left _ _
  apply Subgroup.index_eq_one.mp
  by_contra h
  have hp := Nat.minFac_prime h
  have hd := Nat.minFac_dvd H.index
  have hmin := prime_ge m H.index.minFac hm hp (hd.trans hj)
  have hpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hle := Nat.le_of_dvd hpos hd
  omega

end A046932K4

namespace A046932K4
open Polynomial OMA.S_oeis_a046932
open scoped Polynomial

private theorem ann_iff (n i : ℕ) :
    (X^n+X+1 : (ZMod 2)[X]) ∣ X^i+1 ↔
    AdjoinRoot.root (X^n+X+1 : (ZMod 2)[X]) ^ i = 1 := by
  rw [← AdjoinRoot.mk_eq_zero]
  simp only [map_add,map_pow,map_one,AdjoinRoot.mk_X]
  have hh : (1 : AdjoinRoot (X^n+X+1 : (ZMod 2)[X])) + 1 = 0 := by
    simpa only [map_add,map_one,map_zero] using
      congrArg (AdjoinRoot.mk (X^n+X+1 : (ZMod 2)[X])) (show (1 : (ZMod 2)[X]) + 1 = 0 by
        simpa only [map_add,map_one,map_zero] using
          congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (1 : ZMod 2) + 1 = 0 by decide))
  constructor
  · intro h; linear_combination h - hh
  · rintro h; rw [h]; exact hh

private theorem period_order (n : ℕ) :
    OMA.S_oeis_a046932.a n = orderOf (AdjoinRoot.root (X^n+X+1 : (ZMod 2)[X])) := by
  classical
  let x := AdjoinRoot.root (X^n+X+1 : (ZMod 2)[X])
  unfold OMA.S_oeis_a046932.a
  simp_rw [ann_iff]
  change sInf {m : ℕ | 0 < m ∧ x^m=1} = orderOf x
  by_cases hx : orderOf x = 0
  · have he : {m : ℕ | 0 < m ∧ x^m=1} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro m hm
      exact orderOf_eq_zero_iff'.mp hx m hm.1 hm.2
    rw [he,Nat.sInf_empty,hx]
  · have hmem : orderOf x ∈ {m : ℕ | 0 < m ∧ x^m=1} := ⟨Nat.pos_of_ne_zero hx,pow_orderOf_eq_one x⟩
    refine le_antisymm (Nat.sInf_le hmem) ?_
    have hs := Nat.sInf_mem ⟨_,hmem⟩
    exact Nat.le_of_dvd hs.1 (orderOf_dvd_of_pow_eq_one hs.2)


private theorem dvd_pow_sub_one (n d : ℕ) :
    (X^n+X+1 : (ZMod 2)[X]) ∣ X^d-1 ↔ a n ∣ d := by
  rw [← AdjoinRoot.mk_eq_zero,period_order,orderOf_dvd_iff_pow_eq_one]
  simp only [map_sub,map_pow,AdjoinRoot.mk_X,map_one,sub_eq_zero]

private theorem divides_field_polynomial {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]
    (n d t : ℕ) (hc : Fintype.card E = d*t+1) (hd : a n ∣ d) :
    ((X^n+X+1 : (ZMod 2)[X])).map (algebraMap (ZMod 2) E) ∣ (X : E[X])^(Fintype.card E)-X := by
  have h := (dvd_pow_sub_one n d).mpr hd
  obtain ⟨g,hg⟩ := h
  have hfirst : ((X^n+X+1 : (ZMod 2)[X])).map (algebraMap (ZMod 2) E) ∣ (X : E[X])^d-1 := by
    refine ⟨g.map (algebraMap (ZMod 2) E), ?_⟩
    have e := congrArg (Polynomial.map (algebraMap (ZMod 2) E)) hg
    simpa only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one,
      Polynomial.map_mul] using e
  apply hfirst.trans
  have hlast : (X^(Fintype.card E)-X : E[X]) = (((X^d)^t)-1)*X := by
    rw [hc,pow_succ,pow_mul,sub_mul,one_mul]
  rw [hlast]
  exact dvd_mul_of_dvd_left (sub_one_dvd_pow_sub_one ((X : E[X])^d) t) X

/-- For q=8 the period is coprime to 7. Each root x therefore has a seventh root inside
its own cyclic group. The additive-root condition puts that seventh root in H. -/
theorem eq_top_eight_of_period {E : Type*} [Field E] [Fintype E] [CharP E 2]
    (hcard : Fintype.card E = 8^15) (hper : a 585 = 5026338869833)
    (H : Subgroup Eˣ) (hscalar : 7 ∣ Nat.card H)
    (contains : ∀ (y : E) (hy : y ≠ 0),
      y^(8^4 : ℕ) = y^8+y → Units.mk0 y hy ∈ H) : H = ⊤ := by
  classical
  let := ZMod.algebra E 2
  let f : E[X] := ((X^585+X+1 : (ZMod 2)[X])).map (algebraMap (ZMod 2) E)
  have hf : f = X^585+X+1 := by simp [f]
  have hf0 : f ≠ 0 := by
    intro h
    have e := congrArg (Polynomial.eval 0) h
    simp [hf] at e
  have hbig0 : (X^(Fintype.card E)-X : E[X]) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero _ Fintype.one_lt_card
  have hf_big : f ∣ X^(Fintype.card E) - X :=
    divides_field_polynomial 585 5026338869833 7 (hcard.trans (by decide)) (by simp [hper])
  have hsplit : f.Splits := by
    apply Polynomial.Splits.of_dvd _ hbig0 hf_big
    simpa using (FiniteField.splits_X_pow_card_sub_X (p:=2) (K:=E))
  have hnod : f.roots.Nodup := by
    have hle := Polynomial.roots.le_of_dvd hbig0 hf_big
    rw [FiniteField.roots_X_pow_card_sub_X] at hle
    exact Multiset.nodup_of_le hle (Finset.univ : Finset E).nodup
  have hnonzero : (X^(Nat.card H)-1 : E[X]) ≠ 0 := by
    intro h
    have e := congrArg (Polynomial.eval 0) h
    simp at e
  have htarget : f ∣ X^(Nat.card H)-1 := by
    apply hsplit.dvd_of_roots_le_roots hf0
    apply (Multiset.le_iff_subset hnod).mpr
    intro x hx
    have hroot : x^585+x+1=0 := by
      have h := (Polynomial.mem_roots hf0).mp hx
      simpa [Polynomial.IsRoot,hf] using h
    have hx0 : x ≠ 0 := by rintro rfl; simp at hroot
    have hxe := OMA.R_oeis_a046932_R1_H2_R1_H2_R1.A046932Period.root_period 585 x hroot
    rw [hper] at hxe
    let y := x^4308290459857
    have hy0 : y ≠ 0 := pow_ne_zero _ hx0
    have hy7 : y^7 = x := by
      change (x^4308290459857)^7=x
      rw [←pow_mul, show 4308290459857*7 = 5026338869833*6+1 by decide,
        pow_succ,pow_mul,hxe,one_pow,one_mul]
    have htwo : (1:E)+1=0 := by
      rw [← Nat.cast_one (R:=E), ← Nat.cast_add]; exact CharP.cast_eq_zero E 2
    have hrel : x^585=x+1 := by linear_combination hroot - (x+1)*htwo
    have hyroot : y^(8^4 : ℕ) = y^8+y := by
      calc
        y^(8^4 : ℕ) = (y^7)^585*y := by rw [←pow_mul y 7 585,←pow_succ y (7*585)]; rfl
        _ = (x+1)*y := by rw [hy7,hrel]
        _ = y^8+y := by rw [←hy7,add_mul,one_mul,←pow_succ]
    have hu : (Units.mk0 y hy0)^7 = Units.mk0 x hx0 := Units.ext (by simpa using hy7)
    have hxmem : Units.mk0 x hx0 ∈ H := hu ▸ H.pow_mem (contains y hy0 hyroot) 7
    let u : H := ⟨Units.mk0 x hx0, hxmem⟩
    have huPow := congrArg (fun z : H => ((z.val : Eˣ) : E)) (pow_card_eq_one' (x:=u))
    have hxPow : x^Nat.card H = 1 := by
      simpa only [Subgroup.coe_pow,Units.val_pow_eq_pow_val,Subgroup.coe_one,Units.val_one,
        u,Subgroup.coe_mk,Units.val_mk0] using huPow
    apply (Polynomial.mem_roots hnonzero).mpr
    simpa only [Polynomial.IsRoot,eval_sub,eval_pow,eval_X,eval_one,sub_eq_zero] using hxPow
  have hsmall : (X^585+X+1 : (ZMod 2)[X]) ∣ X^(Nat.card H)-1 := by
    apply (Polynomial.map_dvd_map' (algebraMap (ZMod 2) E)).mp
    simpa [f] using htarget
  have he := (dvd_pow_sub_one 585 (Nat.card H)).mp hsmall
  rw [hper] at he
  have hc : Nat.card Eˣ = 7*5026338869833 := by
    rw [Nat.card_units,Nat.card_eq_fintype_card,hcard]; decide
  have hfull : Nat.card Eˣ ∣ Nat.card H := by
    rw [hc]
    exact (show Nat.Coprime 7 5026338869833 by decide).mul_dvd_of_dvd_of_dvd hscalar he
  have heq := Nat.dvd_antisymm H.card_subgroup_dvd_card hfull
  have hi := H.card_mul_index
  rw [heq,hc] at hi
  apply Subgroup.index_eq_one.mp
  omega

end A046932K4

namespace A046932K4

/-- The nonzero roots of the linearized trinomial generate the finite-field units
whenever m is three modulo six. -/
theorem generation_mod_six {E : Type*} [Field E] [Fintype E] [CharP E 2]
    (m : ℕ) (hm : m % 6 = 3) (he : Fintype.card E = (2^m)^15)
    (H : Subgroup Eˣ)
    (contains : ∀ (y : E) (hy : y ≠ 0),
      y^((2^m : ℕ)^4) = y^(2^m : ℕ)+y → Units.mk0 y hy ∈ H) : H = ⊤ := by
  classical
  apply over_base (E:=E) m (by omega) he (H = ⊤)
  intro F _ _ _ _ hq hd
  obtain ⟨y,hy,hr,hdeg⟩ := exists_full_degree F E (2^m) hq he hd
  have hscalar : 2^m-1 ∣ Nat.card H := by
    rw [←hq]
    exact scalar_dvd_card (F:=F) H (scalars_from_root H (2^m) hq contains y hy hr)
  by_cases h : m = 3
  · subst m
    exact eq_top_eight_of_period he Public.period_585 H hscalar contains
  · apply eq_top_of_index_lt m hm he H hscalar
    have hbig : 512 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 ≤ m by omega)
    exact large_index_lt (2^m) hq hbig he H contains y hy hr hdeg

end A046932K4

namespace A046932K4
open Polynomial Finset OMA.S_oeis_a046932

/-- The upper period of the fourth row follows from the additive recurrence
of the twisted Frobenius on the quotient by the long trinomial. -/
theorem upper_four_direct (m : ℕ) (hm : 0 < m)
    (order_eq : ∀ n, a n = orderOf (AdjoinRoot.root (X^n+X+1 : (ZMod 2)[X]))) :
    a ((2^(4*m)-1)/(2^m-1)) ∣ (2^(15*m)-1)/(2^m-1) := by
  let q := 2^m
  have hq : 1 < q := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hm.ne'
  let s (j : ℕ) := ∑ i ∈ range j, q^i
  rw [Nat.mul_comm 4 m, Nat.mul_comm 15 m, pow_mul, pow_mul,
      ←Nat.geomSum_eq hq 4, ←Nat.geomSum_eq hq 15, order_eq, orderOf_dvd_iff_pow_eq_one]
  let f := (X^(s 4)+X+1 : (ZMod 2)[X])
  let R := AdjoinRoot f
  let x : R := AdjoinRoot.root f
  let u (j : ℕ) : R := x^(s j)
  change u 15 = 1
  have two : (2:R)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (algebraMap (ZMod 2) R)
      (show (2:ZMod 2)=0 by decide)
  have addpow (z t : R) (i : ℕ) : (z+t)^(2^i)=z^(2^i)+t^(2^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
      linear_combination (z^(2^i)*t^(2^i))*two
  have next (j : ℕ) : u (j+1) = x*(u j)^q := by
    change x^(∑ i ∈ range (j+1), q^i) = x*(x^(s j))^q
    rw [geom_sum_succ, pow_succ, ←pow_mul, Nat.mul_comm (s j) q]
    exact mul_comm _ _
  have h0 : u 0 = 1 := by simp [u,s]
  have h1 : u 1 = x := by rw [show 1 = 0+1 by rfl,next,h0,one_pow,mul_one]
  have h4 : u 4 = x+1 := by
    have hh := AdjoinRoot.mk_self (f:=f)
    change AdjoinRoot.mk f (X^(s 4)+X+1) = 0 at hh
    simp only [map_add,map_pow,AdjoinRoot.mk_X,map_one] at hh
    change u 4 + x + 1 = 0 at hh
    linear_combination hh - (x+1)*two
  have rec4 (i : ℕ) : u (i+4) = u (i+1)+u i := by
    induction i with
    | zero => simpa only [Nat.zero_add,h0,h1] using h4
    | succ i ih =>
      change u ((i+4)+1) = u ((i+1)+1)+u (i+1)
      calc
        _ = x*(u (i+4))^q := next _
        _ = x*((u (i+1))^q+(u i)^q) := by rw [ih,addpow _ _ m]
        _ = _ := by rw [mul_add, ←next (i+1), ←next i]
  rw [←h0]
  linear_combination rec4 0 + rec4 1 + rec4 2 + rec4 3 + rec4 5 + rec4 7 +
    rec4 8 + rec4 11 + (u 1+u 2+u 3+u 8)*two

end A046932K4

namespace A046932K4

/-- The geometric sum is a divisor of the period throughout the fourth-row
family with exponent three modulo six. -/
theorem lower_four_mod_six (m : ℕ) (hm : m % 6 = 3) :
    (2^(15*m)-1)/(2^m-1) ∣ OMA.S_oeis_a046932.a ((2^(4*m)-1)/(2^m-1)) := by
  classical
  let E := GaloisField 2 (m*15)
  let : Fintype E := Fintype.ofFinite _
  have he : Fintype.card E = (2^m)^15 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 (m*15) (by omega), pow_mul]
  rw [Nat.mul_comm 4 m, Nat.mul_comm 15 m, pow_mul, pow_mul]
  apply OMA.R_oeis_a046932_R1_H2_R1_H2_R1.A046932Period.of_kernel_generates_general
    (E:=E) (2^m) 4 15 (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)) he
  exact generation_mod_six m hm he

/-- The registered period has its conjectured value for k = 4 and m = 3 mod 6. -/
theorem exact_four_mod_six (m : ℕ) (hm : m % 6 = 3) :
    OMA.S_oeis_a046932.a ((2^(4*m)-1)/(2^m-1)) = (2^(15*m)-1)/(2^m-1) :=
  Nat.dvd_antisymm (upper_four_direct m (by omega) period_order) (lower_four_mod_six m hm)

end A046932K4

/-- The remaining large-field subgroup-generation question in rows at least five. -/
def H1 : Prop :=
  ∀ k m : ℕ, 5 ≤ k → 2 ≤ m →
    let q := 2^m
    let r := OMA.S_oeis_a046932.a k
    (r-1)^2 < q^3 →
    ∀ H : Subgroup (GaloisField 2 (m*r))ˣ,
      (∀ (y : GaloisField 2 (m*r)) (hy : y ≠ 0),
        y^(q^k) = y^q+y → Units.mk0 y hy ∈ H) → H = ⊤

/-- In row four the remaining exponents are at least three and outside
the residue class three modulo six. The degree of the extension is fifteen. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → m % 6 ≠ 3 →
    let q := 2^m
    ∀ H : Subgroup (GaloisField 2 (m*15))ˣ,
      (∀ (y : GaloisField 2 (m*15)) (hy : y ≠ 0),
        y^(q^4) = y^q+y → Units.mk0 y hy ∈ H) → H = ⊤

theorem main : H1 → H2 → OMA.R_oeis_a046932_R1_H2_R1_H2_R1.H1 := by
  intro hrest hfour k m hk hm
  by_cases hk4 : k = 4
  · subst k
    change (OMA.S_oeis_a046932.a 4-1)^2 < (2^m)^3 →
      ∀ H : Subgroup (GaloisField 2 (m*OMA.S_oeis_a046932.a 4))ˣ,
        (∀ (y : GaloisField 2 (m*OMA.S_oeis_a046932.a 4)) (hy : y ≠ 0),
          y^((2^m : ℕ)^4) = y^(2^m : ℕ)+y → Units.mk0 y hy ∈ H) → H = ⊤
    rw [A046932K4.Public.a_four]
    intro hlarge H hroot
    have hm3 : 3 ≤ m := by
      by_contra! h
      obtain rfl : m = 2 := by omega
      norm_num at hlarge
    by_cases h : m % 6 = 3
    · let E := GaloisField 2 (m*15)
      let : Fintype E := Fintype.ofFinite _
      have hc : Fintype.card E = (2^m)^15 := by
        rw [Fintype.card_eq_nat_card, GaloisField.card 2 (m*15) (by omega), pow_mul]
      exact A046932K4.generation_mod_six m h hc H hroot
    · exact hfour m hm3 h H hroot
  · exact hrest k m (by omega) hm

end OMA.R_oeis_a046932_R1_H2_R1_H2_R1_H1_R1
