import OMAStatements.S_mo_155720
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finsupp.Interval
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_155720
namespace Proof_S_mo_155720

private lemma mode (n : ℕ) (r : Occ) : r ∈ modes n ↔ energy r = n := by
  rw [modes, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨Finset.mem_Iic.mpr ?_,h⟩⟩
  intro i
  by_cases hi : r i = 0
  · rw [hi]
    exact Nat.zero_le _
  have he : i+1 ≤ n := (Finsupp.le_weight_of_ne_zero' (fun j : ℕ => j+1) hi).trans h.le
  have hr : r i ≤ n := (Finsupp.le_weight (fun j : ℕ => j+1) (Nat.succ_ne_zero i) r).trans h.le
  have hs : Finsupp.single i n ≤ ∑ j ∈ Finset.range n, Finsupp.single j n :=
    Finset.single_le_sum_of_canonicallyOrdered (f := fun j => Finsupp.single j n)
      (Finset.mem_range.mpr he)
  exact hr.trans (Finsupp.single_le_iff.mp hs)

private lemma degreeSplit {u r : Occ} (h : u ≤ r) :
    (r-u).degree + u.degree = r.degree := by
  rw [← map_add, tsub_add_cancel_of_le h]

private lemma cutoff (P : Symbol) (hp : P 0 0 = 0) (n : ℕ) (r s : Occ)
    (h : r.degree + s.degree < n) : power P n r s = 0 := by
  induction n generalizing r s with
  | zero => omega
  | succ n ih =>
    rw [power]
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
    have e := degreeSplit (Finset.mem_Iic.mp hu)
    have f := degreeSplit (Finset.mem_Iic.mp hv)
    by_cases h0 : u.degree = 0 ∧ v.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff u).mp h0.1,(Finsupp.degree_eq_zero_iff v).mp h0.2,hp,zero_mul]
    · rw [ih _ _ (by omega),mul_zero]

private lemma factNZ (r : Occ) : fact r ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

private lemma shrink {r s l : Occ} (hl : l ∈ (Finset.Iic (r ⊓ s)).erase 0) :
    (r-l).degree < r.degree := by
  obtain ⟨hn,h⟩ := Finset.mem_erase.mp hl
  have h1 := degreeSplit (le_inf_iff.mp (Finset.mem_Iic.mp h)).1
  have h2 := mt (Finsupp.degree_eq_zero_iff l).mp hn
  omega

private lemma stable (M : Symbol) (k : ℕ) (r s : Occ) (hk : r.degree ≤ k) :
    solve M (k+1) r s = normal M r s := by
  induction k using Nat.strong_induction_on generalizing r s with
  | h k ih =>
    unfold normal
    simp only [solve,sub_right_inj]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hd := shrink hl
    have aux (t : ℕ) (ht : t ≤ k) (he : (r-l).degree < t) :
        solve M t (r-l) (s-l) = normal M (r-l) (s-l) := by
      cases t with
      | zero => omega
      | succ t => exact ih t (by omega) _ _ (by omega)
    rw [aux k le_rfl (by omega),aux _ hk hd]

private lemma equation (S : Symbol) (r s : Occ) :
    matrixOf S r s / fact s = S r s +
      ∑ l ∈ (Finset.Iic (r ⊓ s)).erase 0, S (r-l) (s-l) / fact l := by
  rw [matrixOf,mul_div_cancel_left₀ _ (factNZ s),← Finset.add_sum_erase _
    (fun l => S (r-l) (s-l) / fact l) (Finset.mem_Iic.mpr (show (0:Occ) ≤ r ⊓ s from bot_le))]
  simp [fact]

private lemma reconstruct (M : Symbol) : matrixOf (normal M) = M := by
  funext r s
  apply (div_left_inj' (factNZ s)).mp
  rw [equation, ← eq_sub_iff_add_eq]
  unfold normal
  rw [solve]
  apply congrArg (fun z => M r s / fact s - z)
  refine Finset.sum_congr rfl fun l hl => ?_
  have hd := shrink hl
  cases he : r.degree with
  | zero => omega
  | succ k =>
    rw [stable M k _ _ (by omega)]
    rfl

private lemma solve_matrix (S : Symbol) (k : ℕ) (r s : Occ) (h : r.degree ≤ k) :
    solve (matrixOf S) (k+1) r s = S r s := by
  induction k generalizing r s with
  | zero =>
    rw [solve]
    dsimp only
    rw [equation,add_sub_assoc]
    have no (l : Occ) (hl : l ∈ (Finset.Iic (r ⊓ s)).erase 0) : False := by
      have := shrink hl
      omega
    rw [Finset.sum_eq_zero (fun l hl => (no l hl).elim),
      Finset.sum_eq_zero (fun l hl => (no l hl).elim)]
    simp
  | succ k ih =>
    rw [solve]
    dsimp only
    rw [equation]
    have e : ∑ l ∈ (Finset.Iic (r ⊓ s)).erase 0,
        solve (matrixOf S) (k+1) (r-l) (s-l) / fact l =
        ∑ l ∈ (Finset.Iic (r ⊓ s)).erase 0, S (r-l) (s-l) / fact l := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have := shrink hl
      rw [ih _ _ (by omega)]
    rw [e,add_sub_cancel_right]

private lemma unit_degree (u : Occ) (hu : u.degree = 1) :
    ∃ i, u = Finsupp.single i 1 := by
  have hn : u ≠ 0 := fun h => by simp [h] at hu
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr
    (mt Finsupp.support_eq_empty.mp hn)
  have h : Finsupp.single i 1 ≤ u :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  have h1 := degreeSplit h
  rw [Finsupp.degree_single,hu] at h1
  have he : u - Finsupp.single i 1 = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
  exact ⟨i,le_antisymm (tsub_eq_zero_iff_le.mp he) h⟩

private lemma unit_sum (p : Occ) (a : Amplitude) (F : Occ → ℂ) :
    ∑ u ∈ Finset.Iic p, (if u.degree = 1 then a (energy u) else 0) * F u =
      ∑ i ∈ p.support, a (i+1) * F (Finsupp.single i 1) := by
  simp_rw [ite_mul,zero_mul,← Finset.sum_filter]
  have e : (Finset.Iic p).filter (fun u => u.degree = 1) =
      p.support.image (fun i => Finsupp.single i 1) := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_Iic,Finset.mem_image,Finsupp.mem_support_iff]
    constructor
    · rintro ⟨hl,hu⟩
      obtain ⟨i,rfl⟩ := unit_degree u hu
      exact ⟨i,Nat.one_le_iff_ne_zero.mp (Finsupp.single_le_iff.mp hl),rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi),Finsupp.degree_single ..⟩
  rw [e,Finset.sum_image]
  · simp [energy,Finsupp.weight_single]
  · intro i _ j _ he
    have h := congrArg energy he
    simpa [energy,Finsupp.weight_single] using h

private lemma lower (a : Amplitude) (p : Occ) {i : ℕ} (hi : i ∈ p.support) :
    a (i+1) * coherent a (p - Finsupp.single i 1) = (p i : ℂ) * coherent a p := by
  let u := p - Finsupp.single i 1
  let D (r : Occ) (j : ℕ) := a (j+1) ^ r j / (Nat.factorial (r j) : ℂ)
  have e : coherent a u = ∏ j ∈ p.support, D u j := by
    refine Finset.prod_subset Finsupp.support_tsub fun j _ h => ?_
    simp [Finsupp.notMem_support_iff.mp h]
  change a (i+1) * coherent a u = (p i : ℂ) * ∏ j ∈ p.support, D p j
  have he : ∏ j ∈ p.support.erase i, D u j = ∏ j ∈ p.support.erase i, D p j := by
    refine Finset.prod_congr rfl fun j h => ?_
    simp [D,u,Finsupp.tsub_apply,Finsupp.single_eq_of_ne (Finset.mem_erase.mp h).1]
  rw [e, ← Finset.mul_prod_erase _ _ hi,← Finset.mul_prod_erase p.support (D p) hi,
    he,← mul_assoc,← mul_assoc]
  congr 1
  have hn := Finsupp.mem_support_iff.mp hi
  simp only [D,u,Finsupp.tsub_apply,Finsupp.single_eq_same]
  cases hp : p i with
  | zero => contradiction
  | succ k =>
    simp only [Nat.succ_sub_one,Nat.factorial_succ,Nat.cast_mul,pow_succ]
    have h0 : ((k+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have h1 : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp

private lemma zeroCut : Finset.Iic (0 : Occ) = {0} := by
  ext u
  simp [← bot_eq_zero]

private lemma purePower (a : Amplitude) (P : Symbol)
    (hp : ∀ r, P r 0 = if r.degree = 1 then a (energy r) else 0)
    (n : ℕ) (r : Occ) :
    power P n r 0 = if r.degree = n then (Nat.factorial n : ℂ) * coherent a r else 0 := by
  induction n generalizing r with
  | zero =>
    by_cases h : r = 0
    · subst r
      simp [power,coherent]
    · simp [power,Finsupp.degree_eq_zero_iff,h]
  | succ n ih =>
    simp only [power,zeroCut,Finset.sum_singleton,tsub_zero,hp]
    rw [unit_sum r a (fun u => power P n (r-u) 0)]
    have deg (i : ℕ) (hi : i ∈ r.support) :
        (r - Finsupp.single i 1).degree + 1 = r.degree := by
      have e := degreeSplit (Finsupp.single_le_iff.mpr
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)))
      rwa [Finsupp.degree_single] at e
    by_cases h : r.degree = n+1
    · rw [if_pos h]
      calc
        _ = ∑ i ∈ r.support, (r i : ℂ) * (Nat.factorial n * coherent a r) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have e := deg i hi
          rw [ih,if_pos (by omega),mul_left_comm,lower a r hi,mul_left_comm]
        _ = _ := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, ← Finsupp.degree_apply, h, Nat.factorial_succ,
            Nat.cast_mul,mul_assoc]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun i hi => ?_
      have e := deg i hi
      rw [ih, if_neg (by omega),mul_zero]

private lemma pureExp (a : Amplitude) (P : Symbol)
    (hp : ∀ r, P r 0 = if r.degree = 1 then a (energy r) else 0)
    (r : Occ) : expSymbol P r 0 = coherent a r := by
  unfold expSymbol
  rw [Finset.sum_eq_single r.degree]
  · rw [purePower a P hp, if_pos rfl,mul_div_cancel_left₀]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  · intro i _ hi
    rw [purePower a P hp,if_neg hi.symm,zero_div]
  · simp

private lemma swap (P : Symbol) (n : ℕ) (r s : Occ) :
    power (fun x y => P y x) n r s = power P n s r := by
  induction n generalizing r s with
  | zero => simp [power,and_comm]
  | succ n ih =>
    simp only [power,ih]
    rw [Finset.sum_comm]

private lemma vac (a b : Amplitude) (P : Symbol)
    (hp : ∀ r, P r 0 = if r.degree = 1 then a (energy r) else 0)
    (hq : ∀ s, P 0 s = if s.degree = 1 then b (energy s) else 0)
    (r : Occ) : vertex P r 0 = coherent a r ∧
      vertex P 0 r = fact r * coherent b r := by
  have e : expSymbol P 0 r = expSymbol (fun x y => P y x) r 0 := by
    simp only [expSymbol,swap,map_zero,zero_add,add_zero]
  have h₀ : r ⊓ (0 : Occ) = 0 := inf_eq_right.mpr bot_le
  have h₁ : (0 : Occ) ⊓ r = 0 := inf_eq_left.mpr bot_le
  have f : fact 0 = 1 := by simp [fact]
  simp only [vertex,matrixOf,h₀,h₁,zeroCut,Finset.sum_singleton,tsub_zero,div_one,f,
    one_mul,pureExp a P hp,e,pureExp b (fun x y => P y x) hq,and_self]

private lemma bareVac (a b : Amplitude) (r : Occ) :
    vertex (bare a b) r 0 = coherent a r ∧
      vertex (bare a b) 0 r = fact r * coherent b r := by
  exact vac a b (bare a b) (fun r => by simp [bare]) (fun r => by simp [bare]) r

private lemma cubicVac (a b : Amplitude) (r : Occ) :
    vertex (cubic a b) r 0 = coherent a r ∧
      vertex (cubic a b) 0 r = fact r * coherent b r := by
  exact vac a b (cubic a b) (fun r => by simp [cubic,bare]) (fun r => by simp [cubic,bare]) r

private lemma vacuum (a b c d : Amplitude) (n : ℕ) :
    radial (cubic a b) (cubic c d) n 0 0 =
      ∑ t ∈ modes n, fact t * coherent b t * coherent c t := by
  unfold radial
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [(cubicVac a b t).2,(cubicVac c d t).1]

private lemma coeff (a x y : ℝ) (i : ℕ) :
    minus a x i * plus (-a) y i =
      (a : ℂ)^2 * Complex.exp (Complex.I * i * ((x : ℂ)-y)) / (i : ℂ) := by
  unfold minus plus
  have e : (Real.sqrt i : ℂ) * (Real.sqrt i : ℂ) = (i : ℂ) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  rw [div_mul_div_comm,e,Complex.ofReal_neg]
  have h : Complex.I * i * ((x : ℂ)-y) =
      Complex.I * i * (x : ℂ) + -Complex.I * i * (y : ℂ) := by ring
  rw [h, Complex.exp_add]
  ring

private lemma physical (a x y : ℝ) (n : ℕ) :
    radial (insertion a x) (insertion (-a) y) n 0 0 = twoPoint a x y n := by
  unfold insertion twoPoint
  rw [vacuum]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold fact coherent
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← coeff a x y (i+1),mul_pow,mul_div_cancel₀]
  · ring
  · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

private noncomputable def ratio (z : ℂ) (r s : Occ) : ℂ := z^(energy r) / z^(energy s)

private lemma ratioMul (z : ℂ) {r s u v : Occ} (hu : u ≤ r) (hv : v ≤ s) :
    ratio z u v * ratio z (r-u) (s-v) = ratio z r s := by
  unfold ratio
  rw [div_mul_div_comm, ← pow_add, ← pow_add, ← map_add,← map_add,
    add_tsub_cancel_of_le hu,add_tsub_cancel_of_le hv]

private lemma charge (z : ℂ) (hz : z ≠ 0) (c d : Amplitude) (r s : Occ) :
    cubic (fun k => z^k * c k) (fun k => d k / z^k) r s =
      ratio z r s * cubic c d r s := by
  unfold cubic
  rw [mul_add]
  congr 1
  · unfold bare
    split
    · rename_i h
      simp [ratio,h.2]
    · split
      · rename_i h
        simp [ratio,h.2,div_eq_mul_inv,mul_comm]
      · simp
  · unfold ratio
    split
    · rename_i h
      dsimp only
      rw [pow_sub₀ z hz h.2.2.le]
      ring
    · split
      · rename_i h
        dsimp only
        rw [pow_sub₀ z hz h.2.2.le]
        field_simp
      · simp

private lemma scalePower (z : ℂ) (P Q : Symbol)
    (h : ∀ r s, P r s = ratio z r s * Q r s) (n : ℕ) (r s : Occ) :
    power P n r s = ratio z r s * power Q n r s := by
  induction n generalizing r s with
  | zero =>
    simp only [power]
    split
    · rename_i he
      simp [ratio,he.1,he.2]
    · simp
  | succ n ih =>
    simp only [power,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    rw [h,ih,mul_mul_mul_comm,ratioMul z (Finset.mem_Iic.mp hu) (Finset.mem_Iic.mp hv)]

private lemma scaleVertex (z : ℂ) (hz : z ≠ 0) (P Q : Symbol)
    (h : ∀ r s, P r s = ratio z r s * Q r s) (r s : Occ) :
    vertex P r s = ratio z r s * vertex Q r s := by
  have he (u v : Occ) : expSymbol P u v = ratio z u v * expSymbol Q u v := by
    unfold expSymbol
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [scalePower z P Q h,mul_div_assoc]
  unfold vertex matrixOf
  rw [mul_left_comm (ratio z r s), Finset.mul_sum (a := ratio z r s)]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain ⟨hr,hs⟩ := le_inf_iff.mp (Finset.mem_Iic.mp hl)
  have hratio := ratioMul z hr hs
  rw [show ratio z l l = 1 by exact div_self (pow_ne_zero _ hz),one_mul] at hratio
  rw [he,hratio,mul_div_assoc]

private lemma shift : RadialShift := by
  intro z hz P c d n r s
  unfold radial
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [scaleVertex z hz _ _ (charge z hz c d),ratio,(mode n t).mp ht,mul_left_comm]


private lemma below (P Q : Symbol) (m : ℤ) (k : ℕ) (r s : Occ) (h : m + (energy s : ℤ) < 0) :
    solve (slice P Q m) k r s = 0 := by
  induction k generalizing r s with
  | zero => rfl
  | succ k ih =>
    simp only [solve,slice,if_pos h,zero_div]
    rw [Finset.sum_eq_zero,sub_zero]
    intro l hl
    have hs := (le_inf_iff.mp (Finset.mem_Iic.mp (Finset.mem_of_mem_erase hl))).2
    have ht : energy (s-l) + energy l = energy s := by
      rw [← map_add,tsub_add_cancel_of_le hs]
    rw [ih _ _ (by omega),zero_div]

private lemma productExpansion : ProductExpansion := by
  intro P Q m r s
  dsimp only
  rw [reconstruct]
  constructor
  · intro h
    exact ⟨if_pos h,below P Q m _ r s h⟩
  · intro n h
    simp [slice,h]

end Proof_S_mo_155720
open Proof_S_mo_155720

theorem OMA.solution : type_of% @OMA.S_mo_155720.main := by
  refine ⟨productExpansion,shift,physical,fun c d => by simp [cubic,bare],mode,cutoff,?_,?_⟩
  · intro M S
    constructor
    · rintro rfl
      funext r s
      exact (solve_matrix S r.degree r s le_rfl).symm
    · rintro rfl
      exact reconstruct _
  · intro c d e f n
    refine ⟨reconstruct _,?_,vacuum c d e f n⟩
    rw [vacuum]
    unfold radial
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [(bareVac c d t).2,(bareVac e f t).1]
