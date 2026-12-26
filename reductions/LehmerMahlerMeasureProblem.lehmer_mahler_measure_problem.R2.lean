import FormalConjectures.Wikipedia.LehmerMahlerMeasureProblem
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

-- Reduction LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.R2
-- Credit: @jangsa

/-!
# Lehmer's problem via a finite count of polynomial residues

For a monic irreducible integer polynomial f of degree d, take r to be the bit
length of d and N = Kdr. Let W count the different remainders modulo f of the
d^(2N) polynomials of degree < 2N with coefficients in {0,...,d-1}.

H2 asks whether some fixed K suffices to give W ≥ d^(5d) in every degree d ≥ 2, with
the exclusions below. This is a finite test for each pair (K,d). One need only
factor the nonzero polynomials of degree < N with coefficients in {-1,0,1},
keep their noncyclotomic monic irreducible factors of degree d, then count remainders.
The lemma totient_bound makes the cutoff 2d² for the cyclotomic indices sufficient.

* H1 is proved in packing. It uses an integral resultant to separate evaluations
  at conjugate roots and puts each family of distinct residues into a real grid.
* H2 implies a gap. If there is no short ternary multiple, the binary words already
  give enough residues. For d ≥ 8K+2 the grid costs at most d^(4d), leaving
  d^d ≤ M(f)^(2N). This gives M(f)^(4K) ≥ 2. Bounded degrees follow by finiteness.
* Conversely, a shift g = X^N - 2j gives M(f)^N ≤ (2N+1)^d |Res(f,g)|.
  Compute the index using the Sylvester matrix of f and g, then round using
  the Sylvester matrix of the ternary multiple and g. This gives |Res(f,g)|
  representatives of height at most 4N that are distinct modulo f. Translating
  and expanding in base d gives |Res(f,g)| ≤ W^t whenever 8N < d^t.
  If the Lehmer constant to the kth power exceeds two, take t equal to 16 times
  the bit length of k and K = 6tk. The resulting estimate works for every d ≥ 2.

Theorem gap_iff_count proves equivalence. The uniform lower bound H2 remains open.

Related work on growth and counting by E. Breuillard and P. P. Varjú
* https://arxiv.org/abs/1510.04043
* https://arxiv.org/abs/1810.13363
The proofs here use no entropy or finite-field estimates.
-/

namespace OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R2

open Polynomial LehmerMahlerMeasureProblem
open scoped ComplexConjugate

/-- An upper bound for an arbitrary family of distinct residues in a coefficient box. -/
def H1 : Prop :=
  ∀ (f : ℤ[X]), f.Monic → Irreducible f → 0 < f.natDegree →
    ∀ (L B : ℕ) (S : Finset ℤ[X]),
    (∀ p ∈ S, p.natDegree < L ∧ ∀ i, |p.coeff i| ≤ (B : ℤ)) →
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ f ∣ p - q) →
    (S.card : ℝ) ≤ (4 * (L : ℝ) * B + 2) ^ f.natDegree * mahlerMeasureZ f ^ L

/-- Count the distinct remainders of all words of length 2N over the d digits 0,...,d-1.
Only monic irreducible factors of short signed polynomials enter the test. -/
def H2 : Prop :=
  ∃ K : ℕ, 5 ≤ K ∧ ∀ f : ℤ[X], f.Monic → Irreducible f →
    let d := f.natDegree
    let N := K * (d * (Nat.log 2 d + 1))
    2 ≤ d →
    (∀ t : ℕ, 0 < t → t ≤ 2 * d ^ 2 → f ≠ cyclotomic t ℤ) →
    (∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree < N ∧ (∀ i, |p.coeff i| ≤ 1) ∧ f ∣ p) →
    d ^ (5 * d) ≤ (Finset.univ.image (fun a : Fin (2 * N) → Fin d =>
      (ofFn (2 * N) (fun i => ((a i).val : ℤ))) %ₘ f)).card

/- Integral separation across the conjugates -/

lemma measure_eq (p : ℤ[X]) :
    mahlerMeasureZ p = (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  rfl

lemma roots_card (f : ℤ[X]) : (f.aroots ℂ).card = f.natDegree := by
  rw [aroots_def, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    natDegree_map_eq_of_injective (algebraMap ℤ ℂ).injective_int]

lemma measure_monic {f : ℤ[X]} (hm : f.Monic) :
    mahlerMeasureZ f = ((f.aroots ℂ).map fun z => max 1 ‖z‖).prod := by
  unfold mahlerMeasureZ LehmerMahlerMeasureProblem.mahlerMeasure
  rw [(hm.map _).leadingCoeff, norm_one, one_mul]

lemma cast_resultant (f g : ℤ[X]) :
    (algebraMap ℤ ℂ) (f.resultant g) =
      (algebraMap ℤ ℂ) f.leadingCoeff ^ g.natDegree *
        ((f.aroots ℂ).map fun z => aeval z g).prod := by
  rw [← resultant_map_map, ← natDegree_map_eq_of_injective (algebraMap ℤ ℂ).injective_int (p := f),
    resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _),
    leadingCoeff_map_of_injective (algebraMap ℤ ℂ).injective_int]
  simp only [aroots_def, aeval_def, eval₂_eq_eval_map]

lemma abs_resultant {f : ℤ[X]} (hm : f.Monic) (g : ℤ[X]) :
    |(f.resultant g : ℝ)| = ((f.aroots ℂ).map fun z => ‖aeval z g‖).prod := by
  have hcast := cast_resultant f g
  rw [hm.leadingCoeff, map_one, one_pow, one_mul] at hcast
  have h := congrArg (normHom : ℂ →*₀ ℝ) hcast
  simpa only [map_multiset_prod, eq_intCast, normHom_apply, Complex.norm_intCast, Multiset.map_map,
    Function.comp_def] using h

lemma resultant_ne {f g : ℤ[X]} (hm : f.Monic) (hi : Irreducible f) (h : ¬ f ∣ g) :
    f.resultant g ≠ 0 := by
  let φ := Int.castRingHom ℚ
  have hi' : Irreducible (f.map φ) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi
  have hcop : IsCoprime (f.map φ) (g.map φ) :=
    hi'.coprime_iff_not_dvd.mpr (fun hd =>
      h ((IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast f g hm.isPrimitive).mpr hd))
  have hh := resultant_ne_zero _ _ hcop
  rw [natDegree_map_eq_of_injective φ.injective_int,
    natDegree_map_eq_of_injective φ.injective_int, resultant_map_map] at hh
  exact fun he => hh (by rw [he, map_zero])

/-- Distinct residue classes cannot be less than unit distance apart at every root. -/
lemma separate {f g : ℤ[X]} (hm : f.Monic) (hi : Irreducible f) (hd : 0 < f.natDegree)
    (h : ¬ f ∣ g) : ∃ z ∈ f.aroots ℂ, 1 ≤ ‖aeval z g‖ := by
  have hb : (1 : ℝ) ≤ |(f.resultant g : ℝ)| := by
    exact_mod_cast Int.one_le_abs (resultant_ne hm hi h)
  rw [abs_resultant hm] at hb
  by_contra! hall
  have hn : f.aroots ℂ ≠ 0 := by
    intro h0
    rw [← roots_card f, h0, Multiset.card_zero] at hd
    exact (lt_irrefl 0) hd
  have hpos : ∀ z ∈ f.aroots ℂ, 0 < ‖aeval z g‖ := by
    intro z hz
    refine lt_of_le_of_ne (norm_nonneg _) fun he => ?_
    have hz0 : (0 : ℝ) ∈ (f.aroots ℂ).map (fun w => ‖aeval w g‖) :=
      Multiset.mem_map.mpr ⟨z, hz, he.symm⟩
    exact (not_lt_of_ge hb) (by rw [Multiset.prod_eq_zero hz0]; norm_num)
  have lt := Multiset.prod_map_lt_prod_map hn (fun z => ‖aeval z g‖) (fun _ => (1 : ℝ))
    hpos hall
  rw [Multiset.prod_map_one] at lt
  exact (not_lt_of_ge hb) lt

lemma aeval_conjugate (p : ℤ[X]) (z : ℂ) :
    aeval (conj z) p = conj (aeval z p) := by
  simpa using (p.map_aeval_eq_aeval_map (ψ := conj) (φ := RingHom.id ℤ)
    (by ext; simp) z).symm

lemma conj_mem {f : ℤ[X]} {z : ℂ} (h : z ∈ f.aroots ℂ) :
    conj z ∈ f.aroots ℂ := by
  rw [mem_aroots] at h ⊢
  exact ⟨h.1, by rw [aeval_conjugate, h.2, map_zero]⟩

lemma eval_bound {p : ℤ[X]} {L B : ℕ} (hl : p.natDegree < L)
    (hb : ∀ i, |p.coeff i| ≤ (B : ℤ)) (z : ℂ) :
    ‖aeval z p‖ ≤ (L : ℝ) * B * (max 1 ‖z‖) ^ L := by
  rw [aeval_def, eval₂_eq_eval_map, eval_eq_sum_range' (natDegree_map_le.trans_lt hl)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range L, (B : ℝ) * (max 1 ‖z‖) ^ L := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul, norm_pow, coeff_map, eq_intCast, Complex.norm_intCast]
      have hc : |(p.coeff i : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hb i
      exact mul_le_mul hc ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) i).trans
        (pow_le_pow_right₀ (le_max_left _ _) (Finset.mem_range.mp hi).le))
        (by positivity) (by positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

/- Use one real coordinate per root, with conjugate roots storing complementary coordinates. -/

lemma small_of_coordinates (p : ℤ[X]) (z : ℂ)
    (h : |if z.im < 0 then (aeval z p).im else (aeval z p).re| < 1 / 2)
    (h' : |if (conj z).im < 0 then (aeval (conj z) p).im else
      (aeval (conj z) p).re| < 1 / 2) : ‖aeval z p‖ < 1 := by
  rw [aeval_conjugate, Complex.conj_im, Complex.conj_im, Complex.conj_re] at h'
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  rcases lt_trichotomy z.im 0 with hz | hz | hz
  · rw [if_pos hz] at h
    rw [if_neg (by linarith)] at h'
    linarith
  · have eq : conj z = z := by apply Complex.ext <;> simp [hz]
    have hy := congrArg Complex.im (aeval_conjugate p z)
    rw [eq, Complex.conj_im] at hy
    rw [if_neg hz.not_lt] at h
    rw [show (aeval z p).im = 0 by linarith, abs_zero]
    linarith
  · rw [if_neg hz.not_gt] at h
    rw [if_pos (by linarith), abs_neg] at h'
    linarith

lemma same_cell {x y : ℝ} (h : ⌊2 * x⌋ = ⌊2 * y⌋) : |x - y| < 1 / 2 := by
  have h1 := Int.floor_le (2 * x)
  have h2 := Int.lt_floor_add_one (2 * x)
  rw [h] at h1 h2
  exact abs_lt.mpr ⟨by linarith [Int.lt_floor_add_one (2 * y)], by linarith [Int.floor_le (2 * y)]⟩

lemma cell_count {r : ℝ} (hr : 0 ≤ r) :
    ((Finset.Icc ⌊2 * -r⌋ ⌊2 * r⌋).card : ℝ) ≤ 4 * r + 2 := by
  have hh := Int.floor_mono (show 2 * -r ≤ 2 * r by linarith)
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le (2 * r), Int.lt_floor_add_one (2 * -r)]

/-- A product of intervals, one for each conjugate, suffices even for nonreal roots. -/
lemma packing : H1 := by
  classical
  intro f hm hi hd L B S hb hs
  let m := f.aroots ℂ
  let r : ℂ → ℝ := fun z => L * (B : ℝ) * (max 1 ‖z‖) ^ L
  let coord : ℤ[X] → ℂ → ℝ := fun p z =>
    if z.im < 0 then (aeval z p).im else (aeval z p).re
  let code : ℤ[X] → (m → ℤ) := fun p z => ⌊2 * coord p z.fst⌋
  let box : m → Finset ℤ := fun z => Finset.Icc ⌊2 * -r z.fst⌋ ⌊2 * r z.fst⌋
  have hcard : S.card ≤ (Fintype.piFinset box).card := by
    apply Finset.card_le_card_of_injOn code
    · intro p hp
      apply Fintype.mem_piFinset.mpr
      intro z
      have he : |coord p z.fst| ≤ r z.fst := by
        refine le_trans ?_ (eval_bound (hb p hp).1 (hb p hp).2 z.fst)
        dsimp [coord]
        split
        · exact Complex.abs_im_le_norm _
        · exact Complex.abs_re_le_norm _
      obtain ⟨hl, hu⟩ := abs_le.mp he
      exact Finset.mem_Icc.mpr ⟨Int.floor_mono (by change 2 * -r z.fst ≤ 2 * coord p z.fst
                                                   linarith),
        Int.floor_mono (by change 2 * coord p z.fst ≤ 2 * r z.fst
                           linarith)⟩
    · intro p hp q hq he
      by_contra hn
      obtain ⟨z, hz, hbig⟩ := separate hm hi hd (hs p hp q hq hn)
      have hsmall : ∀ w ∈ m, |coord (p - q) w| < 1 / 2 := by
        intro w hw
        have he' : ⌊2 * coord p w⌋ = ⌊2 * coord q w⌋ :=
          congrFun he (m.mkToType w ⟨0, Multiset.count_pos.mpr hw⟩)
        have hsub : coord (p - q) w = coord p w - coord q w := by
          dsimp [coord]
          split <;> simp
        rw [hsub]
        exact same_cell he'
      exact (not_lt_of_ge hbig) (small_of_coordinates _ z (hsmall z hz)
        (hsmall _ (conj_mem hz)))
  rw [Fintype.card_piFinset] at hcard
  have hc := Nat.cast_le (α := ℝ) |>.mpr hcard
  rw [Nat.cast_prod] at hc
  refine hc.trans ?_
  calc
    _ ≤ ∏ z : m, (4 * (L : ℝ) * B + 2) * (max 1 ‖z.fst‖) ^ L := by
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro z _
      refine (cell_count (show 0 ≤ r z.fst by unfold r; positivity)).trans ?_
      unfold r
      nlinarith [one_le_pow₀ (le_max_left (1 : ℝ) ‖z.fst‖) (n := L)]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Multiset.card_coe,
        Finset.prod_pow, Finset.prod_eq_multiset_prod,
        Multiset.map_univ m (fun z => max 1 ‖z‖), measure_monic hm]
      rw [show m.card = f.natDegree from roots_card f]

/- Remainders of words in a finite alphabet -/

/-- Extract one representative for each distinct remainder. -/
lemma word_representatives {n d : ℕ} (hn : 0 < n) {f : ℤ[X]} (hm : f.Monic) :
    ∃ S : Finset ℤ[X],
      S.card = (Finset.univ.image (fun a : Fin n → Fin d =>
        (ofFn n (fun i => ((a i).val : ℤ))) %ₘ f)).card ∧
      (∀ p ∈ S, p.natDegree < n ∧ ∀ i, |p.coeff i| ≤ (d : ℤ)) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ f ∣ p - q) := by
  let P : (Fin n → Fin d) → ℤ[X] := fun a => ofFn n (fun i => ((a i).val : ℤ))
  let T := Finset.univ.image (fun a => P a %ₘ f)
  have hs : Set.SurjOn (fun p => p %ₘ f) (Set.range P) (↑T : Set ℤ[X]) := by
    intro r hr
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨P a, ⟨a, rfl⟩, rfl⟩
  obtain ⟨S, hS, hi, him⟩ :=
    Finset.exists_subset_injOn_image_eq_of_surjOn (Set.range P) T hs
  refine ⟨S, ?_, ?_, ?_⟩
  · change S.card = T.card
    rw [← him, Finset.card_image_iff.mpr hi]
  · intro p hp
    obtain ⟨a, rfl⟩ := hS hp
    have hd : (P a).natDegree < n := ofFn_natDegree_lt hn _
    refine ⟨hd, fun i => ?_⟩
    by_cases h : i < n
    · rw [show (P a).coeff i = (a ⟨i, h⟩).val from ofFn_coeff_eq_val_of_lt _ h,
        abs_of_nonneg (by positivity)]
      exact_mod_cast (a ⟨i, h⟩).isLt.le
    · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_le (not_lt.mp h)), abs_zero]
      positivity
  · exact fun _ hp _ hq hne hd => hne (hi hp hq (modByMonic_eq_of_dvd_sub hm hd))

lemma split_digits {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (t : ℕ)
    {p : ℤ[X]} (hp : p.natDegree < n)
    (hc : ∀ i, 0 ≤ p.coeff i ∧ p.coeff i < (d : ℤ) ^ (t + 1)) :
    ∃ (a : Fin n → Fin d) (q : ℤ[X]),
      p = ofFn n (fun i => ((a i).val : ℤ)) + C (d : ℤ) * q ∧ q.natDegree < n ∧
      ∀ i, 0 ≤ q.coeff i ∧ q.coeff i < (d : ℤ) ^ t := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hlo (i : ℕ) := Int.emod_nonneg (p.coeff i) hd'.ne'
  have hhi (i : ℕ) := Int.emod_lt_of_pos (p.coeff i) hd'
  let a : Fin n → Fin d := fun i => ⟨(p.coeff i.val % (d : ℤ)).toNat,
    by have := hlo i.val; have := hhi i.val; omega⟩
  let q := ofFn n (fun i : Fin n => p.coeff i.val / (d : ℤ))
  have hq : q.natDegree < n := ofFn_natDegree_lt hn _
  have he (i : ℕ) (hi : i < n) : q.coeff i = p.coeff i / (d : ℤ) :=
    ofFn_coeff_eq_val_of_lt _ hi
  refine ⟨a, q, ?_, hq, ?_⟩
  · ext i
    rw [coeff_add, coeff_C_mul]
    by_cases hi : i < n
    · rw [ofFn_coeff_eq_val_of_lt _ hi, he i hi]
      dsimp [a]
      rw [Int.toNat_of_nonneg (hlo i), Int.emod_add_mul_ediv]
    · have hge := not_lt.mp hi
      rw [coeff_eq_zero_of_natDegree_lt (hp.trans_le hge),
        coeff_eq_zero_of_natDegree_lt ((ofFn_natDegree_lt hn _).trans_le hge),
        coeff_eq_zero_of_natDegree_lt (hq.trans_le hge), mul_zero, add_zero]
  · intro i
    by_cases hi : i < n
    · rw [he i hi]
      exact ⟨Int.ediv_nonneg (hc i).1 hd'.le, (Int.ediv_lt_iff_lt_mul hd').mpr
        (by simpa only [pow_succ] using (hc i).2)⟩
    · rw [coeff_eq_zero_of_natDegree_lt (hq.trans_le (not_lt.mp hi))]
      exact ⟨le_rfl, pow_pos hd' t⟩

/-- Expanding each coefficient in base d turns a polynomial into a sum of t
digit layers. Each layer can be reduced modulo f before recombination. -/
lemma digit_cover {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (f : ℤ[X]) (t : ℕ) :
    ∃ T : Finset ℤ[X],
      T.card ≤ (Finset.univ.image (fun a : Fin n → Fin d =>
        (ofFn n (fun i => ((a i).val : ℤ))) %ₘ f)).card ^ t ∧
      ∀ p : ℤ[X], p.natDegree < n →
        (∀ i, 0 ≤ p.coeff i ∧ p.coeff i < (d : ℤ) ^ t) → p %ₘ f ∈ T := by
  let W := Finset.univ.image (fun a : Fin n → Fin d =>
    (ofFn n (fun i => ((a i).val : ℤ))) %ₘ f)
  induction t with
  | zero =>
    refine ⟨{0}, by simp, fun p _ hc => ?_⟩
    have hp : p = 0 := by
      ext i
      have h := hc i
      rw [pow_zero] at h
      rw [coeff_zero]
      omega
    simp [hp]
  | succ t ih =>
    obtain ⟨T, hT, hcover⟩ := ih
    let combine : ℤ[X] × ℤ[X] → ℤ[X] := fun x => x.2 + ((C (d : ℤ) %ₘ f) * x.1) %ₘ f
    refine ⟨(T ×ˢ W).image combine, ?_, fun p hp hc => ?_⟩
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, pow_succ]
      exact Nat.mul_le_mul_right _ hT
    · obtain ⟨a, q, rfl, hq, hb⟩ := split_digits hn hd t hp hc
      refine Finset.mem_image.mpr ⟨(q %ₘ f, (ofFn n (fun i => ((a i).val : ℤ))) %ₘ f),
        Finset.mem_product.mpr ⟨hcover q hq hb, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩,
        ?_⟩
      rw [add_modByMonic, mul_modByMonic]

/-- A common translation followed by t base-d digit layers covers the entire
signed box of height 4N once 8N < d^t. -/
lemma digit_bound {N d t : ℕ} (hN : 0 < N) (hd : 0 < d) (hsize : 8 * N < d ^ t)
    (f : ℤ[X]) (hm : f.Monic) (S : Finset ℤ[X])
    (hb : ∀ p ∈ S, p.natDegree < 2 * N ∧ ∀ i, |p.coeff i| ≤ ((4 * N : ℕ) : ℤ))
    (hs : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ f ∣ p - q) :
    S.card ≤ (Finset.univ.image (fun a : Fin (2 * N) → Fin d =>
      (ofFn (2 * N) (fun i => ((a i).val : ℤ))) %ₘ f)).card ^ t := by
  have hn : 0 < 2 * N := by omega
  obtain ⟨T, ht, hc⟩ := digit_cover hn hd f t
  let v : ℤ[X] := ofFn (2 * N) (fun _ => ((4 * N : ℕ) : ℤ))
  have hv : v.natDegree < 2 * N := ofFn_natDegree_lt hn _
  apply le_trans _ ht
  apply Finset.card_le_card_of_injOn (fun p => (p + v) %ₘ f)
  · intro p hp
    obtain ⟨hl, hm'⟩ := hb p hp
    have ha := (natDegree_add_le p v).trans_lt (max_lt hl hv)
    apply hc _ ha
    intro i
    by_cases hi : i < 2 * N
    · rw [coeff_add, show v.coeff i = ((4 * N : ℕ) : ℤ) from ofFn_coeff_eq_val_of_lt _ hi]
      have hl' := abs_le.mp (hm' i)
      have hh : (8 : ℤ) * N < (d : ℤ) ^ t := by exact_mod_cast hsize
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (ha.trans_le (not_lt.mp hi))]
      exact ⟨le_rfl, by positivity⟩
  · intro p hp q hq he
    by_contra hne
    apply hs p hp q hq hne
    apply (modByMonic_eq_zero_iff_dvd hm).mp
    rw [sub_modByMonic, sub_eq_zero]
    simpa only [add_modByMonic, add_left_inj] using he

/- In the absence of a short relation, every binary word gives a different residue. -/

lemma binary_words {N : ℕ} (hN : 0 < N) :
    ∃ S : Finset ℤ[X], S.card = 2 ^ N ∧
      ∀ p ∈ S, p.natDegree < N ∧ ∀ i, 0 ≤ p.coeff i ∧ p.coeff i ≤ 1 := by
  let P : (Fin N → Fin 2) → ℤ[X] := fun a => ofFn N (fun i => ((a i).val : ℤ))
  have hc (a : Fin N → Fin 2) (i : ℕ) (hi : i < N) :
      (P a).coeff i = (a ⟨i, hi⟩).val := ofFn_coeff_eq_val_of_lt _ hi
  have hinj : Function.Injective P := by
    intro a b e
    funext i
    apply Fin.ext
    have hh := congrArg (fun p : ℤ[X] => p.coeff i.val) e
    rw [hc a _ i.isLt, hc b _ i.isLt] at hh
    exact_mod_cast hh
  refine ⟨Finset.univ.image P, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    simp
  · intro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    have hdeg : (P a).natDegree < N := ofFn_natDegree_lt hN _
    refine ⟨hdeg, fun i => ?_⟩
    by_cases hi : i < N
    · rw [hc a _ hi]
      have := (a ⟨i, hi⟩).isLt
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_le (not_lt.mp hi))]
      norm_num

/- The bit length r of d satisfies d ≤ 2^r ≤ d² for d ≥ 2. -/

lemma bit_bounds {d : ℕ} (hd : 2 ≤ d) :
    d ^ d ≤ 2 ^ (d * (Nat.log 2 d + 1)) ∧
    2 ^ (d * (Nat.log 2 d + 1)) ≤ (d ^ d) ^ 2 := by
  rw [pow_mul' 2 d, ← pow_mul d d 2, pow_mul' d d 2]
  refine ⟨Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) d).le _, ?_⟩
  apply Nat.pow_le_pow_left
  rw [pow_succ, sq]
  exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega)) hd

lemma length_bound (K d : ℕ) (hd : 8 * K + 2 ≤ d) :
    8 * (K * (d * (Nat.log 2 d + 1))) + 2 ≤ d ^ 3 := by
  have hr : Nat.log 2 d + 1 ≤ d := Nat.log_lt_self _ (by omega)
  calc
    _ ≤ 8 * (K * (d * d)) + 2 := by gcongr
    _ ≤ (8 * K + 2) * d ^ 2 := by nlinarith [show 2 ≤ d by omega]
    _ ≤ d * d ^ 2 := Nat.mul_le_mul_right _ hd
    _ = _ := by ring

lemma word_threshold {d K : ℕ} (hd : 2 ≤ d) (hk : 5 ≤ K) :
    d ^ (5 * d) ≤ 2 ^ (K * (d * (Nat.log 2 d + 1))) := by
  rw [pow_mul' d 5, pow_mul' 2 K]
  exact (Nat.pow_le_pow_left (bit_bounds hd).1 _).trans
    (Nat.pow_le_pow_right (by positivity) hk)

lemma no_short_relation {f : ℤ[X]} {N : ℕ} (hd : 2 ≤ f.natDegree) (hN : 0 < N)
    (h : ¬ ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree < N ∧ (∀ i, |p.coeff i| ≤ 1) ∧ f ∣ p) :
    ∃ S : Finset ℤ[X], 2 ^ N = S.card ∧
      (∀ p ∈ S, p.natDegree < 2 * N ∧ ∀ i, |p.coeff i| ≤ (f.natDegree : ℤ)) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ f ∣ p - q) := by
  obtain ⟨S, hc, hb⟩ := binary_words hN
  refine ⟨S, hc.symm, ?_, ?_⟩
  · intro p hp
    obtain ⟨hl, hp'⟩ := hb p hp
    refine ⟨by omega, fun i => ?_⟩
    rw [abs_of_nonneg (hp' i).1]
    exact (hp' i).2.trans (by omega)
  · intro p hp q hq he hdvd
    obtain ⟨dp, bp⟩ := hb p hp
    obtain ⟨dq, bq⟩ := hb q hq
    apply h
    refine ⟨p - q, sub_ne_zero.mpr he, (natDegree_sub_le _ _).trans_lt (max_lt dp dq),
      fun i => ?_, hdvd⟩
    rw [coeff_sub, abs_le]
    have := bp i
    have := bq i
    omega

lemma box_cost {d N : ℕ} (hd : 2 ≤ d) (hn : 8 * N + 2 ≤ d ^ 3) :
    (4 * ((2 * N : ℕ) : ℝ) * d + 2) ^ d ≤ ((d : ℝ) ^ d) ^ 4 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn' : (8 : ℝ) * N + 2 ≤ (d : ℝ) ^ 3 := by exact_mod_cast hn
  have he : (4 : ℝ) * ((2 * N : ℕ) : ℝ) * d + 2 ≤ (d : ℝ) ^ 4 := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hn' (show 0 ≤ (d : ℝ) by positivity)]
  rw [← pow_mul (d : ℝ) d 4, pow_mul' (d : ℝ) d 4]
  exact pow_le_pow_left₀ (by positivity) he _

lemma gap_from_bounds {d K m : ℕ} {s A M : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hb : 2 ^ m ≤ (d ^ d) ^ 2) (hM : 0 ≤ M)
    (hc : A ≤ ((d : ℝ) ^ d) ^ 4) (hl : (d : ℝ) ^ (5 * d) ≤ s)
    (hu : s ≤ A * M ^ (2 * (K * m))) :
    2 ≤ M ^ (4 * K) := by
  have hh := (hl.trans hu).trans (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [pow_mul' (d : ℝ) 5, show 5 = 4 + 1 from rfl, pow_succ] at hh
  have hh' := le_of_mul_le_mul_left hh (by positivity)
  have ht : (2 : ℝ) ^ m ≤ ((d : ℝ) ^ d) ^ 2 := by exact_mod_cast hb
  have hs := ht.trans (pow_le_pow_left₀ (by positivity) hh' 2)
  rw [← pow_mul M, show 2 * (K * m) * 2 = 4 * K * m by ring, pow_mul M] at hs
  exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) hm.ne').mp hs

/- Reduction to large monic irreducible polynomials.
The bridge to Mathlib and the factor induction follow @LordMike's R1.
Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/reductions/LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.R1.lean
-/

lemma measure_mul (p q : ℤ[X]) :
    mahlerMeasureZ (p * q) = mahlerMeasureZ p * mahlerMeasureZ q := by
  rw [measure_eq, measure_eq, measure_eq, Polynomial.map_mul, mahlerMeasure_mul]

lemma measure_unit {p : ℤ[X]} (hp : IsUnit p) : mahlerMeasureZ p = 1 := by
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hp
  rw [measure_eq, Polynomial.map_C, mahlerMeasure_const]
  rcases Int.isUnit_iff.mp hr with h | h <;> simp [h]

lemma measure_two : mahlerMeasureZ (C 2) = 2 := by
  rw [measure_eq, Polynomial.map_C, mahlerMeasure_const]
  norm_num

lemma large_count (h : H2) :
    ∃ K : ℕ, 5 ≤ K ∧ ∀ f : ℤ[X], f.Monic → Irreducible f → 1 < mahlerMeasureZ f →
    2 ≤ f.natDegree →
    let d := f.natDegree
    let N := K * (d * (Nat.log 2 d + 1))
    ∃ S : Finset ℤ[X], d ^ (5 * d) ≤ S.card ∧
      (∀ p ∈ S, p.natDegree < 2 * N ∧ ∀ i, |p.coeff i| ≤ (d : ℤ)) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ f ∣ p - q) := by
  obtain ⟨K, hk, hKf⟩ := h
  refine ⟨K, hk, ?_⟩
  intro f hm hi hf hd d N
  have hK : 0 < K := by omega
  have hd0 : 0 < d := by unfold d; omega
  have hN : 0 < N := by unfold N; positivity
  by_cases h : ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree < N ∧ (∀ i, |p.coeff i| ≤ 1) ∧ f ∣ p
  · have hlo := hKf f hm hi hd (by
      intro t _ _ ht
      have he : mahlerMeasureZ f = 1 := by
        rw [ht, measure_eq]
        exact cyclotomic_mahlerMeasure_eq_one t
      exact hf.ne he.symm) h
    obtain ⟨S, hs, hb, hp⟩ := word_representatives (n := 2 * N) (d := d) (by omega) hm
    exact ⟨S, hlo.trans_eq hs.symm, hb, hp⟩
  · obtain ⟨S, hs, hb, hp⟩ := no_short_relation hd hN h
    exact ⟨S, (word_threshold hd hk).trans_eq hs, hb, hp⟩

lemma large_gap (h₁ : H1) (h₂ : H2) :
    ∃ μ : ℝ, 1 < μ ∧ ∃ D : ℕ, ∀ f : ℤ[X], f.Monic → Irreducible f →
      1 < mahlerMeasureZ f → D ≤ f.natDegree → μ ≤ mahlerMeasureZ f := by
  obtain ⟨K, hK, hD⟩ := large_count h₂
  have hn : 4 * K ≠ 0 := by omega
  refine ⟨(2 : ℝ) ^ (((4 * K : ℕ) : ℝ)⁻¹), Real.one_lt_rpow (by norm_num) (by positivity),
    8 * K + 2, ?_⟩
  intro f hm hi hf hd
  let d := f.natDegree
  let m := d * (Nat.log 2 d + 1)
  let N := K * m
  have hd2 : 2 ≤ d := by unfold d; omega
  have hd1 : 0 < d := by omega
  have hm' : 0 < m := by unfold m; positivity
  obtain ⟨S, hs, hb, hp⟩ := hD f hm hi hf hd2
  have hu := h₁ f hm hi hd1 (2 * N) d S hb hp
  have hl : (d : ℝ) ^ (5 * d) ≤ (S.card : ℝ) := by exact_mod_cast hs
  have hc := box_cost hd2 (length_bound K d hd)
  have hm0 : 0 ≤ mahlerMeasureZ f := zero_le_one.trans hf.le
  apply (pow_le_pow_iff_left₀ (by positivity) hm0 hn).mp
  rw [Real.rpow_inv_natCast_pow (by norm_num) hn]
  exact gap_from_bounds hd1 hm' (bit_bounds hd2).2 hm0 hc hl hu

/-- Finiteness of bounded-degree integer polynomials of measure at most two supplies
a uniform gap in every bounded range of degrees. The constant two witnesses nonemptiness. -/
lemma bounded_gap (D : ℕ) :
    ∃ μ : ℝ, 1 < μ ∧ μ ≤ 2 ∧ ∀ p : ℤ[X], p.natDegree ≤ D →
      1 < mahlerMeasureZ p → μ ≤ mahlerMeasureZ p := by
  classical
  let T := {p : ℤ[X] | p.natDegree ≤ D ∧ 1 < mahlerMeasureZ p ∧ mahlerMeasureZ p ≤ 2}
  have hT : T.Finite := by
    apply (finite_mahlerMeasure_le D 2).subset
    intro p hp
    refine ⟨hp.1, ?_⟩
    simpa [measure_eq] using hp.2.2
  have h2 : C 2 ∈ hT.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨by simp, by rw [measure_two]; norm_num, measure_two.le⟩
  obtain ⟨q, hq, hmin⟩ := hT.toFinset.exists_min_image mahlerMeasureZ ⟨_, h2⟩
  obtain ⟨_, hl, hu⟩ := hT.mem_toFinset.mp hq
  refine ⟨_, hl, hu, fun p hd hp => ?_⟩
  rcases le_total (mahlerMeasureZ p) 2 with h | h
  · exact hmin p (hT.mem_toFinset.mpr ⟨hd, hp, h⟩)
  · exact hu.trans h

lemma irreducible_gap (h₁ : H1) (h₂ : H2) :
    ∃ μ : ℝ, 1 < μ ∧ ∀ p : ℤ[X], Irreducible p → 1 < mahlerMeasureZ p → μ ≤ mahlerMeasureZ p := by
  obtain ⟨a, ha, D, hD⟩ := large_gap h₁ h₂
  obtain ⟨b, hb, hb2, hB⟩ := bounded_gap D
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro p hi hp
  rcases le_total p.natDegree D with hd | hd
  · exact (min_le_right _ _).trans (hB p hd hp)
  rcases le_or_gt 2 (mahlerMeasureZ p) with hm | hm
  · exact (min_le_right _ _).trans (hb2.trans hm)
  have hlc : |p.leadingCoeff| < 2 := by
    rw [measure_eq] at hm
    have ht := (leadingCoeff_le_mahlerMeasure _).trans_lt hm
    rw [leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int,
      eq_intCast, Complex.norm_intCast] at ht
    exact_mod_cast ht
  have hn : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hi.ne_zero
  apply (min_le_left _ _).trans
  have hpm : p.leadingCoeff = 1 ∨ p.leadingCoeff = -1 := by
    rw [abs_lt] at hlc
    omega
  rcases hpm with hl | hl
  · exact hD p hl hi hp hd
  · have hmon : (-p).Monic := by rw [Monic, leadingCoeff_neg, hl, neg_neg]
    have has : Associated p (-p) := ⟨-1, by simp⟩
    have hneg : mahlerMeasureZ (-p) = mahlerMeasureZ p := by
      rw [← neg_one_mul p, measure_mul, measure_unit (isUnit_one.neg), one_mul]
    rw [← hneg] at hp ⊢
    exact hD _ hmon (has.irreducible hi) hp (by simpa using hd)

lemma gap_of_count (h₁ : H1) (h₂ : H2) : 1 < lehmerConstant := by
  obtain ⟨μ, hμ, hi⟩ := irreducible_gap h₁ h₂
  have hn : {m | ∃ p : ℤ[X], 1 < mahlerMeasureZ p ∧ mahlerMeasureZ p = m}.Nonempty :=
    ⟨2, C 2, by rw [measure_two]; norm_num, measure_two⟩
  apply hμ.trans_le
  apply le_csInf hn
  rintro _ ⟨p, hp, rfl⟩
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => norm_num [measure_eq] at hp
  | unit p hu => simp [measure_unit hu] at hp
  | mul p q hpn hq ih =>
    rw [measure_mul] at hp ⊢
    have hq1 : 1 ≤ mahlerMeasureZ q := by
      rw [measure_eq]
      exact one_le_mahlerMeasure_of_ne_zero hq.ne_zero
    rcases hq1.eq_or_lt with h | h
    · rw [← h, one_mul] at hp ⊢
      exact ih hp
    · have hp1 : 1 ≤ mahlerMeasureZ p := by
        rw [measure_eq]
        exact one_le_mahlerMeasure_of_ne_zero hpn
      exact (hi q hq h).trans (le_mul_of_one_le_right (zero_le_one.trans hq1) hp1)

/- A finite cutoff for the cyclotomic tests. In the Euler product, only the factor
at the prime 2 requires a loss. See also the LTS Wiki entry for Erdős 999.
Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/Erdos999.erdos_999.R1.H1.lean#L2217-L2257
-/

lemma totient_bound (m : ℕ) : m ≤ 2 * m.totient ^ 2 := by
  let P := ∏ p ∈ m.primeFactors, p
  let Q := ∏ p ∈ m.primeFactors, (p - 1)
  have hb : P ≤ 2 * Q ^ 2 := by
    calc
      P ≤ ∏ p ∈ m.primeFactors, (if p = 2 then 2 else 1) * (p - 1) ^ 2 := by
        apply Finset.prod_le_prod'
        intro p hp
        have h := (Nat.prime_of_mem_primeFactors hp).two_le
        split
        · subst p
          decide
        · have h3 : 3 ≤ p := by omega
          have : p - 1 + 1 = p := by omega
          nlinarith [show 2 ≤ p - 1 by omega]
      _ ≤ 2 * Q ^ 2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow,
          Finset.prod_ite_eq' _ _ (fun _ => 2)]
        exact Nat.mul_le_mul_right _ (by split <;> decide)
  rw [Nat.totient_eq_div_primeFactors_mul]
  change m ≤ 2 * (m / P * Q) ^ 2
  calc
    m = m / P * P := (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd m)).symm
    _ ≤ (m / P) ^ 2 * (2 * Q ^ 2) := Nat.mul_le_mul (Nat.le_self_pow (by decide) _) hb
    _ = _ := by ring

lemma measure_gt_one {f : ℤ[X]} (hmon : f.Monic) (hi : Irreducible f) (hd : 2 ≤ f.natDegree)
    (hc : ∀ m : ℕ, 0 < m → m ≤ 2 * f.natDegree ^ 2 → f ≠ cyclotomic m ℤ) :
    1 < mahlerMeasureZ f := by
  have hx : ¬ X ∣ f := by
    intro h
    have he := eq_of_monic_of_associated monic_X hmon (irreducible_X.associated_of_dvd hi h)
    rw [← he, natDegree_X] at hd
    omega
  rw [measure_eq]
  refine (one_le_mahlerMeasure_of_ne_zero hmon.ne_zero).lt_of_ne ?_
  intro he
  have hd' : f.degree ≠ 0 := by
    rw [degree_eq_natDegree hmon.ne_zero]
    exact_mod_cast (show f.natDegree ≠ 0 by omega)
  obtain ⟨m, hpos, hm⟩ := cyclotomic_dvd_of_mahlerMeasure_eq_one he.symm hx hd'
  have heq := eq_of_monic_of_associated (cyclotomic.monic m ℤ) hmon
    ((cyclotomic.irreducible hpos).associated_of_dvd hi hm)
  have hdm := natDegree_le_of_dvd hm hmon.ne_zero
  rw [natDegree_cyclotomic] at hdm
  exact hc m hpos ((totient_bound m).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdm 2))) heq.symm

/- Small representatives modulo (f, g).

The index is computed using the Sylvester matrix of f and g. To bound coefficients
we instead round using the matrix of p and g, where p is a short multiple of f.
This distinction keeps both the degree and the height bounds polynomial in d,
regardless of the height of f.
-/

lemma quotient_card (f g : ℤ[X]) (hr : f.resultant g ≠ 0) :
    Nat.card (ℤ[X]_(f.natDegree + g.natDegree) ⧸
      LinearMap.range (sylvesterMap f g le_rfl le_rfl)) = (f.resultant g).natAbs := by
  let F := sylvesterMap f g (le_refl f.natDegree) (le_refl g.natDegree)
  let b := ((degreeLT.basis ℤ f.natDegree).prod
    (degreeLT.basis ℤ g.natDegree)).reindex finSumFinEquiv
  let c := degreeLT.basis ℤ (f.natDegree + g.natDegree)
  have hinj : Function.Injective F := by
    intro x y he
    apply smul_right_injective _ hr
    have eq (z) : adjSylvester f g (F z) = f.resultant g • z :=
      DFunLike.congr_fun (adjSylvester_comp_sylveserMap f g le_rfl le_rfl) z
    exact (eq x).symm.trans ((congrArg (adjSylvester f g) he).trans (eq y))
  let b' := b.map (LinearEquiv.ofInjective F hinj)
  have mat : c.toMatrix (Subtype.val ∘ b') = f.sylvester g f.natDegree g.natDegree := by
    rw [← toMatrix_sylvesterMap' f g le_rfl le_rfl]
    ext i j
    rw [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
    rfl
  have hc := Submodule.natAbs_det_basis_change c (LinearMap.range F) b'
  rw [Module.Basis.det_apply, mat] at hc
  exact hc.symm

lemma mem_from_lt {n : ℕ} {p : ℤ[X]} (hp : p.natDegree < n) :
    p ∈ degreeLT ℤ n :=
  mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp))

lemma lt_from_mem {n : ℕ} {p : ℤ[X]} (hn : 0 < n) (hp : p ∈ degreeLT ℤ n) :
    p.natDegree < n := by
  by_cases h : p = 0
  · simpa [h] using hn
  · exact (natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp hp)

/-- Membership in (f, g) among polynomials of degree less than deg(f) + deg(g)
already implies membership in the image of the bounded Sylvester map. -/
lemma mem_range_of_dvd {f g : ℤ[X]} (hm : f.Monic) (hd : 0 < f.natDegree)
    (hg : 0 < g.natDegree) (u : ℤ[X]_(f.natDegree + g.natDegree)) (b : ℤ[X])
    (h : f ∣ u.val - g * b) :
    u ∈ LinearMap.range (sylvesterMap f g le_rfl le_rfl) := by
  have hb : (b %ₘ f).natDegree < f.natDegree :=
    natDegree_modByMonic_lt b hm (fun he => hd.ne' (hm.natDegree_eq_zero.mpr he))
  have hv : f ∣ u.val - g * (b %ₘ f) := by
    have eq : u.val - g * (b %ₘ f) = u.val - g * b + f * (g * (b /ₘ f)) := by
      linear_combination -g * (modByMonic_add_div b f)
    rw [eq]
    exact dvd_add h (dvd_mul_right _ _)
  obtain ⟨a, ha⟩ := hv
  have ha' : a.natDegree < g.natDegree := by
    by_cases h0 : a = 0
    · simpa [h0] using hg
    have ht : (f * a).natDegree < f.natDegree + g.natDegree := by
      rw [← ha]
      refine (natDegree_sub_le _ _).trans_lt (max_lt (lt_from_mem (by omega) u.property) ?_)
      exact (natDegree_mul_le).trans_lt (by omega)
    rw [natDegree_mul hm.ne_zero h0] at ht
    omega
  refine ⟨(⟨b %ₘ f, mem_from_lt hb⟩,
    ⟨a, mem_from_lt ha'⟩), ?_⟩
  apply Subtype.ext
  exact (sub_eq_iff_eq_add.mp ha).symm

lemma round_input {n : ℕ} {D : ℤ} (hn : 0 < n) (hD : D ≠ 0) (a : ℤ[X]_n) :
    ∃ b : ℤ[X]_n, ∀ i, |(a.val - D • b.val).coeff i| ≤ |D| := by
  let b := ofFn n (fun i : Fin n => a.val.coeff i.val / D)
  have hb : b.natDegree < n := ofFn_natDegree_lt hn _
  refine ⟨⟨b, mem_from_lt hb⟩, fun i => ?_⟩
  change |(a.val - D • b).coeff i| ≤ |D|
  rw [coeff_sub, coeff_smul, smul_eq_mul]
  by_cases hi : i < n
  · rw [show b.coeff i = a.val.coeff i / D from ofFn_coeff_eq_val_of_lt _ hi,
      ← Int.emod_def, abs_of_nonneg (Int.emod_nonneg _ hD)]
    exact (Int.emod_lt_abs _ hD).le
  · have ha := lt_from_mem hn a.property
    rw [coeff_eq_zero_of_natDegree_lt (ha.trans_le (not_lt.mp hi)),
      coeff_eq_zero_of_natDegree_lt (hb.trans_le (not_lt.mp hi)), mul_zero, sub_zero, abs_zero]
    exact abs_nonneg _

/-- The first convolution has at most 2N terms at the indices of interest.
The second polynomial is a binomial, so only two of its terms contribute. -/
lemma convolution_bound {p g a b : ℤ[X]} {D : ℤ} (hD : 0 ≤ D)
    (hc : ∀ i, |p.coeff i| ≤ 1)
    (hg : ∃ c : ℤ, g = X ^ g.natDegree - C c ∧ 1 + |c| ≤ 2 * (g.natDegree : ℤ))
    (ha : ∀ i, |a.coeff i| ≤ D) (hb : ∀ i, |b.coeff i| ≤ D)
    (i : ℕ) (hi : i < 2 * g.natDegree) :
    |(p * a + g * b).coeff i| ≤ D * ((4 * g.natDegree : ℕ) : ℤ) := by
  have hpa : |(p * a).coeff i| ≤ 2 * (g.natDegree : ℤ) * D := by
    rw [coeff_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ ∈ Finset.HasAntidiagonal.antidiagonal i, D := by
        apply Finset.sum_le_sum
        intro x _
        rw [abs_mul]
        simpa using mul_le_mul (hc x.1) (ha x.2) (abs_nonneg _) zero_le_one
      _ = ((i : ℤ) + 1) * D := by simp [Finset.Nat.card_antidiagonal]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by omega) hD
  have hgb : |(g * b).coeff i| ≤ 2 * (g.natDegree : ℤ) * D := by
    obtain ⟨c, he, hle⟩ := hg
    calc
      _ = |((X ^ g.natDegree - C c) * b).coeff i| := by rw [← he]
      _ ≤ D + |c| * D := by
        rw [sub_mul, coeff_sub, coeff_X_pow_mul', coeff_C_mul]
        apply (abs_sub _ _).trans
        refine add_le_add ?_ ?_
        · split
          · exact hb _
          · rwa [abs_zero]
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
      _ = (1 + |c|) * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hle hD
  rw [coeff_add]
  refine (abs_add_le _ _).trans ((add_le_add hpa hgb).trans ?_)
  push_cast
  exact le_of_eq (by ring)

/-- Round a rational preimage coordinatewise using the adjugate and the integer determinant. -/
lemma small_representative {p g : ℤ[X]} (hp : 0 < p.natDegree)
    (hd : p.natDegree < g.natDegree) (hr : p.resultant g ≠ 0)
    (hc : ∀ i, |p.coeff i| ≤ 1)
    (hg : ∃ c : ℤ, g = X ^ g.natDegree - C c ∧ 1 + |c| ≤ 2 * (g.natDegree : ℤ))
    (u : ℤ[X]_(p.natDegree + g.natDegree)) :
    ∃ (w b : ℤ[X]), p ∣ u.val - w - g * b ∧ w.natDegree < 2 * g.natDegree ∧
      ∀ i, |w.coeff i| ≤ ((4 * g.natDegree : ℕ) : ℤ) := by
  let D := p.resultant g
  let v := adjSylvester p g u
  have hv : p * v.2.val + g * v.1.val = D • u.val :=
    congrArg Subtype.val (DFunLike.congr_fun (sylveserMap_comp_adjSylvester p g le_rfl le_rfl) u)
  obtain ⟨a, ha⟩ := round_input (hp.trans hd) hr v.2
  obtain ⟨b, hb⟩ := round_input hp hr v.1
  let w := u.val - (p * a.val + g * b.val)
  have hw : w ∈ degreeLT ℤ (p.natDegree + g.natDegree) :=
    Submodule.sub_mem _ u.property (sylvesterMap p g le_rfl le_rfl (b, a)).property
  have hw' : w.natDegree < 2 * g.natDegree :=
    (lt_from_mem (by omega) hw).trans (by omega)
  refine ⟨w, b.val, ⟨a.val, by unfold w; ring⟩, hw', fun i => ?_⟩
  by_cases hi : i < 2 * g.natDegree
  · have he : D • w = p * (v.2.val - D • a.val) + g * (v.1.val - D • b.val) := by
      unfold w
      rw [smul_sub, ← hv]
      simp only [smul_eq_C_mul]
      ring
    apply le_of_mul_le_mul_left _ (abs_pos.mpr hr)
    rw [← abs_mul, ← smul_eq_mul, ← coeff_smul, he]
    exact convolution_bound (abs_nonneg _) hc hg ha hb i hi
  · rw [coeff_eq_zero_of_natDegree_lt (hw'.trans_le (not_lt.mp hi)), abs_zero]
    positivity

/-- There are |Res(f,g)| short representatives distinct even after passing to residues
modulo f alone. We only need a height bound on some short multiple of f and on g. -/
lemma representatives {f p g : ℤ[X]} (hm : f.Monic) (hd : 0 < f.natDegree)
    (hp : p ≠ 0) (hfp : f ∣ p) (hpg : p.natDegree < g.natDegree)
    (hr : f.resultant g ≠ 0) (hr' : p.resultant g ≠ 0)
    (hc : ∀ i, |p.coeff i| ≤ 1)
    (hg : ∃ c : ℤ, g = X ^ g.natDegree - C c ∧ 1 + |c| ≤ 2 * (g.natDegree : ℤ)) :
    ∃ S : Finset ℤ[X], S.card = (f.resultant g).natAbs ∧
      (∀ w ∈ S, w.natDegree < 2 * g.natDegree ∧
        ∀ i, |w.coeff i| ≤ ((4 * g.natDegree : ℕ) : ℤ)) ∧
      (∀ w ∈ S, ∀ v ∈ S, w ≠ v → ¬ f ∣ w - v) := by
  classical
  let P := LinearMap.range (sylvesterMap f g (le_refl f.natDegree) (le_refl g.natDegree))
  let Q := ℤ[X]_(f.natDegree + g.natDegree) ⧸ P
  have hcard : Nat.card Q = (f.resultant g).natAbs := quotient_card f g hr
  have : Finite Q := Nat.finite_of_card_ne_zero (hcard ▸ Int.natAbs_ne_zero.mpr hr)
  let := Fintype.ofFinite Q
  have hle := natDegree_le_of_dvd hfp hp
  have hex : ∀ x : Q, ∃ (u : ℤ[X]_(f.natDegree + g.natDegree)) (w b : ℤ[X]),
      Submodule.Quotient.mk u = x ∧ f ∣ u.val - w - g * b ∧
        w.natDegree < 2 * g.natDegree ∧
        ∀ i, |w.coeff i| ≤ ((4 * g.natDegree : ℕ) : ℤ) := by
    intro x
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective P x
    obtain ⟨w, b, hb, hw⟩ := small_representative (hd.trans_le hle) hpg hr' hc hg
      ⟨u.val, degreeLT_mono (Nat.add_le_add_right hle _) u.property⟩
    exact ⟨u, w, b, hu, hfp.trans hb, hw⟩
  choose u w b hw using hex
  have distinguish (x y : Q) (h : f ∣ w x - w y) : x = y := by
    rw [← (hw x).1, ← (hw y).1, Submodule.Quotient.eq]
    apply mem_range_of_dvd hm hd (by omega) _ (b x - b y)
    change f ∣ (u x).val - (u y).val - g * (b x - b y)
    have hv := dvd_add (dvd_sub (hw x).2.1 (hw y).2.1) h
    convert hv using 1
    ring
  refine ⟨Finset.univ.image w, ?_, ?_, ?_⟩
  · have hi : Function.Injective w := fun x y he => distinguish x y (by rw [he, sub_self]; simp)
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hcard
  · intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    exact (hw x).2.2
  · intro v hv r hr hne h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hr
    exact hne (congrArg w (distinguish x y h))

/- Use the separated shifts from @realNgandiLover's R3. Here a single exponent N is
fixed in advance, and the shift simultaneously avoids all roots of the short multiple.
Source: https://github.com/lefttosolve2/open-math-agents/pull/323677
-/

lemma shift_exists (p : ℤ[X]) (N : ℕ) :
    ∃ j : ℕ, j ≤ p.natDegree ∧ ∀ z ∈ p.aroots ℂ, 1 ≤ ‖z ^ N - 2 * (j : ℂ)‖ := by
  classical
  by_contra! h
  have hex (i : Fin (p.natDegree + 1)) := h i.val (by omega)
  choose z hz hsmall using hex
  have hinj : Function.Injective z := by
    intro i j he
    have hi := hsmall i
    rw [he] at hi
    have hh : ‖2 * ((i.val : ℂ) - (j.val : ℂ))‖ < 2 := by
      rw [show 2 * ((i.val : ℂ) - j.val) =
        ((z j) ^ N - 2 * (j.val : ℂ)) - ((z j) ^ N - 2 * (i.val : ℂ)) by ring]
      exact (norm_sub_le _ _).trans_lt (by linarith [hsmall j])
    rw [norm_mul, Complex.norm_ofNat,
      ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at hh
    have ha : |(i.val : ℝ) - j.val| < 1 := by linarith
    have hi' : (i.val : ℝ) < j.val + 1 := by linarith [(abs_lt.mp ha).2]
    have hj' : (j.val : ℝ) < i.val + 1 := by linarith [(abs_lt.mp ha).1]
    have hi'' : i.val < j.val + 1 := by exact_mod_cast hi'
    have hj'' : j.val < i.val + 1 := by exact_mod_cast hj'
    exact Fin.ext (by omega)
  have hcard : (Finset.univ.image z).card ≤ (p.aroots ℂ).toFinset.card := by
    apply Finset.card_le_card
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact Multiset.mem_toFinset.mpr (hz i)
  have hh := hcard.trans (Multiset.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, roots_card] at hh
  omega

lemma res_of_avoid {p g : ℤ[X]} (hp : p ≠ 0)
    (h : ∀ z ∈ p.aroots ℂ, 1 ≤ ‖aeval z g‖) : p.resultant g ≠ 0 := by
  have hh : (algebraMap ℤ ℂ) (p.resultant g) ≠ 0 := by
    rw [cast_resultant]
    refine mul_ne_zero (pow_ne_zero _ ?_) (Multiset.prod_ne_zero ?_)
    · simpa using leadingCoeff_ne_zero.mpr hp
    · intro h0
      obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp h0
      have := h z hz
      norm_num [he] at this
  exact fun he => hh (by rw [he, map_zero])

lemma shift_eval (N j : ℕ) (z : ℂ) :
    aeval z (X ^ N - C (2 * (j : ℤ))) = z ^ N - 2 * (j : ℂ) := by
  rw [map_sub, map_pow, aeval_X, aeval_C]
  simp

lemma shift_bound {N j : ℕ} (hj : j ≤ N) (z : ℂ)
    (h : 1 ≤ ‖z ^ N - 2 * (j : ℂ)‖) :
    (max 1 ‖z‖) ^ N ≤ (2 * (N : ℝ) + 1) * ‖z ^ N - 2 * (j : ℂ)‖ := by
  have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
  have ht := norm_sub_norm_le (z ^ N) (2 * (j : ℂ))
  rw [norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_natCast] at ht
  have hm := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 * N by positivity)
  rcases le_total ‖z‖ 1 with hl | hl
  · rw [max_eq_left hl, one_pow]
    linarith
  · rw [max_eq_right hl]
    linarith

lemma measure_shift {f : ℤ[X]} (hm : f.Monic) {N j : ℕ} (hj : j ≤ N)
    (h : ∀ z ∈ f.aroots ℂ, 1 ≤ ‖z ^ N - 2 * (j : ℂ)‖) :
    mahlerMeasureZ f ^ N ≤
      (2 * (N : ℝ) + 1) ^ f.natDegree * |(f.resultant (X ^ N - C (2 * (j : ℤ))) : ℝ)| := by
  have ht := Multiset.prod_map_le_prod_map₀ (s := f.aroots ℂ)
    (fun z => (max 1 ‖z‖) ^ N)
    (fun z => (2 * (N : ℝ) + 1) * ‖z ^ N - 2 * (j : ℂ)‖)
    (fun _ _ => by positivity) (fun z hz => shift_bound hj z (h z hz))
  rw [Multiset.prod_map_pow, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    roots_card] at ht
  rw [measure_monic hm, abs_resultant hm]
  simpa only [shift_eval] using ht

/-- A lower bound on the number of residues in a box of height 4N. -/
lemma lower_count {f p : ℤ[X]} (hm : f.Monic) (hd : 0 < f.natDegree)
    {N : ℕ} (hp : p ≠ 0) (hN : p.natDegree < N) (hb : ∀ i, |p.coeff i| ≤ 1) (hfp : f ∣ p) :
    ∃ S : Finset ℤ[X],
      mahlerMeasureZ f ^ N ≤ (2 * (N : ℝ) + 1) ^ f.natDegree * S.card ∧
      (∀ w ∈ S, w.natDegree < 2 * N ∧ ∀ i, |w.coeff i| ≤ ((4 * N : ℕ) : ℤ)) ∧
      (∀ w ∈ S, ∀ v ∈ S, w ≠ v → ¬ f ∣ w - v) := by
  obtain ⟨j, hj, hav⟩ := shift_exists p N
  let g : ℤ[X] := X ^ N - C (2 * (j : ℤ))
  have hg : g.natDegree = N := natDegree_X_pow_sub_C
  have hav' : ∀ z ∈ f.aroots ℂ, 1 ≤ ‖z ^ N - 2 * (j : ℂ)‖ := by
    intro z hz
    apply hav
    obtain ⟨q, hq⟩ := hfp
    exact mem_aroots.mpr ⟨hp, by rw [hq, map_mul, (mem_aroots.mp hz).2, zero_mul]⟩
  have hr : f.resultant g ≠ 0 :=
    res_of_avoid hm.ne_zero (by simpa only [g, shift_eval] using hav')
  have hr' : p.resultant g ≠ 0 :=
    res_of_avoid hp (by simpa only [g, shift_eval] using hav)
  obtain ⟨S, hc, hs, he⟩ := representatives hm hd hp hfp (by rwa [hg]) hr hr' hb
    ⟨2 * (j : ℤ), by rw [hg], by rw [hg, abs_of_nonneg (by positivity)]; omega⟩
  rw [hg] at hs
  refine ⟨S, ?_, hs, he⟩
  rw [hc, Nat.cast_natAbs, Int.cast_abs]
  exact measure_shift hm (hj.trans hN.le) hav'

/- Converse. If the gap to the kth power is at least two, it is enough to use
t = 16 times the bit length of k digit layers, with K = 6tk. This deals with
every d ≥ 2, including degrees small compared with k. -/

lemma layer_size {d k : ℕ} (hd : 2 ≤ d) (hk : 0 < k) :
    let t := 16 * (Nat.log 2 k + 1)
    8 * (6 * t * k * (d * (Nat.log 2 d + 1))) < d ^ t := by
  let r := Nat.log 2 k + 1
  have hr : r ≤ k := Nat.log_lt_self _ hk.ne'
  have hr' : Nat.log 2 d + 1 ≤ d := Nat.log_lt_self _ (by omega)
  have hk' : k ≤ d ^ r := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le.trans
    (Nat.pow_le_pow_left hd r)
  have hd' : 0 < d := by omega
  change 8 * (6 * (16 * r) * k * (d * (Nat.log 2 d + 1))) < d ^ (16 * r)
  calc
    _ = 768 * r * k * (d * (Nat.log 2 d + 1)) := by ring
    _ ≤ 768 * d ^ r * d ^ r * (d * d) := by
      have := hr.trans hk'
      gcongr
    _ < d ^ 10 * d ^ r * d ^ r * (d * d) := by
      have hlt : 768 < d ^ 10 := lt_of_lt_of_le (by decide : 768 < 2 ^ 10)
        (Nat.pow_le_pow_left hd _)
      gcongr
    _ = d ^ (10 + r + r + 2) := by
      rw [pow_add d (10 + r + r) 2, pow_add d (10 + r) r, pow_add d 10 r, sq d]
    _ ≤ _ := Nat.pow_le_pow_right hd' (by unfold r; omega)

lemma growth_from_bounds {d k m t : ℕ} {s M : ℝ} (hd : 0 < d) (ht : 0 < t) (hs : 0 ≤ s)
    (hbit : d ^ d ≤ 2 ^ m) (hgap : 2 ≤ M ^ k)
    (hc : 8 * (6 * t * k * m) < d ^ t)
    (hl : M ^ (6 * t * k * m) ≤ (2 * ((6 * t * k * m : ℕ) : ℝ) + 1) ^ d * s ^ t) :
    (d : ℝ) ^ (5 * d) ≤ s := by
  have hb : (d : ℝ) ^ d ≤ 2 ^ m := by exact_mod_cast hbit
  have h₁ : ((d : ℝ) ^ d) ^ (6 * t) ≤ M ^ (6 * t * k * m) := by
    rw [mul_assoc (6 * t) k, pow_mul' M (6 * t), pow_mul M k]
    exact pow_le_pow_left₀ (by positivity)
      (hb.trans (pow_le_pow_left₀ (by norm_num) hgap _)) _
  have ha : (2 * ((6 * t * k * m : ℕ) : ℝ) + 1) ^ d ≤ ((d : ℝ) ^ d) ^ t := by
    rw [← pow_mul (d : ℝ) d t, pow_mul' (d : ℝ) d t]
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (show 2 * (6 * t * k * m) + 1 ≤ d ^ t by omega)
  have h₂ := (h₁.trans hl).trans (mul_le_mul_of_nonneg_right ha (by positivity))
  rw [show 6 * t = t + 5 * t by ring, pow_add, pow_mul] at h₂
  rw [pow_mul' (d : ℝ) 5]
  exact (pow_le_pow_iff_left₀ (by positivity) hs ht.ne').mp
    (le_of_mul_le_mul_left h₂ (by positivity))

lemma count_of_gap (h : 1 < lehmerConstant) : H2 := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt 2 h
  have hk' : 0 < k := Nat.pos_of_ne_zero (by intro he; norm_num [he] at hk)
  let t := 16 * (Nat.log 2 k + 1)
  let K := 6 * t * k
  have ht : 0 < t := by unfold t; positivity
  have hK : 5 ≤ K := by
    have : 0 < t * k := by positivity
    unfold K
    rw [mul_assoc]
    omega
  refine ⟨K, hK, ?_⟩
  intro f hm hi d N hd hc hw
  obtain ⟨p, hp, hN, hb, hfp⟩ := hw
  have hd' : 0 < d := by omega
  have hf : 1 < mahlerMeasureZ f := measure_gt_one hm hi hd hc
  have hle : lehmerConstant ≤ mahlerMeasureZ f := by
    apply csInf_le
    · exact ⟨1, by rintro _ ⟨g, hg, rfl⟩; exact hg.le⟩
    · exact ⟨f, hf, rfl⟩
  obtain ⟨S, hl, hs, he⟩ := lower_count hm hd' hp hN hb hfp
  have hn : 8 * N < d ^ t := layer_size hd hk'
  have hcard := digit_bound (show 0 < N by omega) hd' hn f hm S hs he
  let W := Finset.univ.image (fun a : Fin (2 * N) → Fin d =>
    (ofFn (2 * N) (fun i => ((a i).val : ℤ))) %ₘ f)
  have hw' : (S.card : ℝ) ≤ (W.card : ℝ) ^ t := by exact_mod_cast hcard
  have hM : 2 ≤ mahlerMeasureZ f ^ k := hk.le.trans (pow_le_pow_left₀
    (zero_le_one.trans h.le) hle k)
  have hg := growth_from_bounds hd' ht (show (0 : ℝ) ≤ W.card by positivity)
    (bit_bounds hd).1 hM hn (hl.trans (mul_le_mul_of_nonneg_left hw' (by positivity)))
  exact_mod_cast hg

/-- The open integer counting assertion characterizes the strict Lehmer gap. -/
theorem gap_iff_count : 1 < lehmerConstant ↔ H2 :=
  ⟨count_of_gap, gap_of_count packing⟩

theorem main : H1 → H2 → type_of% @LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem :=
  gap_of_count

end OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R2
