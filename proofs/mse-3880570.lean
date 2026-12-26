import OMAStatements.S_mse_3880570
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

-- Problem: Open questions in algebraic geometry that need insights from computations
-- Upstream: formal-conjectures statements/mse-3880570.lean:0 (declaration OMA.S_mse_3880570.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://math.stackexchange.com/questions/3880570
-- Questions: Pogildiakov (arXiv:1703.08312), Becker and Glass (arXiv:1209.2984).
-- Crux: split off the maximal monic square. Neither the residual degree
-- counts nor the counts for the square roots require polynomial data
-- beyond q. Interpolation gives uniform fibers there. A pair of finite
-- geometric sums bounds the loss to all positive square degrees.

open Polynomial Finset OMA.S_mse_3880570

noncomputable section
namespace Fibers
variable {K : Type} [Field K]

abbrev MD (K : Type) [Field K] (d : ℕ) := {f : K[X] // f.Monic ∧ f.natDegree = d}

def toCoeffs (K : Type) [Field K] (d : ℕ) : MD K d ≃ (Fin d → K) :=
  (monicEquivDegreeLT d).trans (degreeLTEquiv K d).toEquiv

theorem finiteMD [Fintype K] (d : ℕ) : Finite (MD K d) :=
  Finite.of_injective _ (toCoeffs K d).injective

def forget {P : K[X] → Prop} {d : ℕ} (f : Family d P) : MD K d :=
  ⟨f.1, f.2.1, f.2.2.1⟩

theorem inj {P : K[X] → Prop} {d : ℕ} : Function.Injective (forget (P := P) (d := d)) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : MD K d => z.1) h)

instance finiteFamily [Fintype K] (d : ℕ) (P : K[X] → Prop) : Finite (Family d P) := by
  let := finiteMD (K := K) d
  exact Finite.of_injective _ inj

theorem cardMD [Fintype K] (d : ℕ) : Nat.card (MD K d) = Fintype.card K ^ d := by
  rw [Nat.card_congr (toCoeffs K d), Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

theorem bound [Fintype K] (d : ℕ) (P : K[X] → Prop) :
    Nat.card (Family d P) ≤ Fintype.card K ^ d := by
  let := finiteMD (K := K) d
  exact (Nat.card_le_card_of_injective _ inj).trans_eq (cardMD d)

def values (f : K[X]) : K → K := fun a => f.eval a

section Interpolation
variable [Fintype K] [DecidableEq K] {d : ℕ}

def adjust (f : MD K d) (r : K → K) (h : Fintype.card K ≤ d) : MD K d := by
  let L := Lagrange.interpolate (univ : Finset K) id
  have ht : (L (r - values f.1)).degree < f.1.degree := by
    rw [degree_eq_natDegree f.2.1.ne_zero, f.2.2]
    have hi := Lagrange.degree_interpolate_lt (s := univ) (v := id) (r - values f.1) (Set.injOn_id (↑(univ : Finset K) : Set K))
    rw [card_univ] at hi
    exact hi.trans_le (by exact_mod_cast h)
  exact ⟨f.1 + L (r - values f.1), f.2.1.add_of_left ht,
    (natDegree_add_eq_left_of_degree_lt ht).trans f.2.2⟩

theorem adjust_values (f : MD K d) (r : K → K) (h : Fintype.card K ≤ d) :
    values (adjust f r h).1 = r := by
  funext x
  have he := Lagrange.eval_interpolate_at_node (v := id) (r - values f.1)
    (Set.injOn_id (↑(univ : Finset K) : Set K)) (mem_univ x)
  simp only [id_eq] at he
  simp only [values, adjust, eval_add]
  rw [he]
  simp [values]

theorem adjust_inv (f : MD K d) (r : K → K) (h : Fintype.card K ≤ d) :
    adjust (adjust f r h) (values f.1) h = f := by
  apply Subtype.ext
  let L := Lagrange.interpolate (univ : Finset K) id
  change (adjust f r h).1 + L (values f.1 - values (adjust f r h).1) = f.1
  rw [adjust_values, ← neg_sub r, map_neg]
  exact add_neg_cancel_right _ _

def swap (P : (K → K) → Prop) (h : Fintype.card K ≤ d) :
    Family d (fun f => P (values f)) × (K → K) ≃ MD K d × {r : K → K // P r} where
  toFun t := (adjust (forget t.1) t.2 h, ⟨values t.1.1,t.1.2.2.2⟩)
  invFun t := (⟨(adjust t.1 t.2.1 h).1, (adjust t.1 t.2.1 h).2.1,
      (adjust t.1 t.2.1 h).2.2, by change P (values (adjust _ _ _).1); rw [adjust_values]; exact t.2.2⟩, values t.1.1)
  left_inv t := by
    apply Prod.ext
    · exact inj (adjust_inv (forget t.1) t.2 h)
    · exact adjust_values (forget t.1) t.2 h
  right_inv t := by
    apply Prod.ext
    · exact adjust_inv t.1 t.2.1 h
    · exact Subtype.ext (adjust_values t.1 t.2.1 h)

end Interpolation

theorem scale [Fintype K] (P : (K → K) → Prop) {d : ℕ} (h : Fintype.card K ≤ d) :
    Nat.card (Family d (fun f => P (values f))) * Fintype.card K ^ Fintype.card K =
      Fintype.card K ^ d * Nat.card {r : K → K // P r} := by
  classical
  have he := Nat.card_congr (swap P h)
  rw [Nat.card_prod, Nat.card_prod, cardMD, Nat.card_fun, Nat.card_eq_fintype_card (α := K)] at he
  exact he

theorem step [Fintype K] (P : (K → K) → Prop) {d : ℕ} (h : Fintype.card K ≤ d) :
    Nat.card (Family (d+1) (fun f => P (values f))) =
      Fintype.card K * Nat.card (Family d (fun f => P (values f))) := by
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (Fintype.card_pos (α := K)) (Fintype.card K))
  rw [scale P (Nat.le_succ_of_le h), mul_assoc, scale P h, pow_succ']
  exact mul_assoc _ _ _

def shape (c : K) (s : Set K) (v : K → K) :=
  ∀ x : K, v x ≠ 0 ∧ ((∃ y : K, y ^ 2 = c * v x) ↔ x ∈ s)

theorem base [Fintype K] (c : K) (s : Set K) (hc : ∀ y : K, y ^ 2 ≠ c) :
    0 < N c s (Fintype.card K) := by
  classical
  have hc' : c ≠ 0 := by simpa using (hc 0).symm
  have hv : shape c s (fun a => if a ∈ s then c⁻¹ else 1) := by
    intro x
    by_cases h : x ∈ s
    · simp [h, hc']
    · simp [h, hc]
  have hv' : 0 < Nat.card {v : K → K // shape c s v} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨_,hv⟩⟩,inferInstance⟩
  have h := scale (shape c s) le_rfl
  change N c s (Fintype.card K) * _ = _ at h
  by_contra! h0
  rw [Nat.eq_zero_of_le_zero h0, zero_mul] at h
  exact (Nat.mul_pos (pow_pos Fintype.card_pos _) hv').ne h

-- Peel a monic square off a polynomial until no nonunit square divides.
theorem peel (f : K[X]) (hf : f.Monic) :
    ∃ a b : K[X], a.Monic ∧ b.Monic ∧ Squarefree b ∧ f = a^2 * b := by
  classical
  by_cases hs : Squarefree f
  · exact ⟨1, f, monic_one, hf, hs, by simp⟩
  unfold Squarefree at hs
  push Not at hs
  obtain ⟨u,hu,hn⟩ := hs
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp [hf.ne_zero] at hu
  let v := normalize u
  have hv : v.Monic := monic_normalize hu0
  have hd : 0 < v.natDegree := by
    by_contra! h
    have := eq_one_of_monic_natDegree_zero hv (Nat.eq_zero_of_le_zero h)
    exact hn (isUnit_iff_dvd_one.mpr (normalize_dvd_iff.mp (show v ∣ 1 by rw [this])))
  have ht : v ^ 2 ∣ f := by
    have h : v ∣ u := normalize_dvd_iff.mpr (dvd_refl _)
    exact (pow_dvd_pow_of_dvd h 2).trans (by simpa [sq] using hu)
  obtain ⟨w, hw⟩ := ht
  have hm : w.Monic := (hv.pow 2).of_mul_monic_left (hw ▸ hf)
  have he : f.natDegree = 2 * v.natDegree + w.natDegree := by
    rw [hw, natDegree_mul (hv.pow 2).ne_zero hm.ne_zero, natDegree_pow]
  have hwlt : w.natDegree < f.natDegree := by omega
  obtain ⟨a,b,ha,hb,hb',hab⟩ := peel w hm
  exact ⟨v*a, b, hv.mul ha, hb, hb', by rw [hw, hab, mul_pow, mul_assoc]⟩
termination_by f.natDegree

theorem maximal (a : K[X]) {u v : K[X]} (hu : Squarefree u)
    (h : a ^ 2 ∣ v ^ 2 * u) : a ∣ v := by
  classical
  induction a using UniqueFactorizationMonoid.induction_on_prime generalizing v with
  | h₁ => simpa [hu.ne_zero] using h
  | h₂ x hx => exact hx.dvd
  | h₃ a p _ hp ih =>
    have h2 : p * p ∣ v ^ 2 * u :=
      (show p * p ∣ (p * a) ^ 2 by rw [← sq, mul_pow]; exact dvd_mul_right _ _).trans h
    have h1 := hu.dvd_of_squarefree_of_mul_dvd_mul_left h2
    obtain ⟨z,hz⟩ := hp.dvd_of_dvd_pow h1
    rw [hz, mul_pow, mul_pow, mul_assoc, mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)] at h
    rw [hz]
    exact mul_dvd_mul_left _ (ih h)

theorem uniquePair {a b u v : K[X]} (ha : a.Monic) (hb : b.Monic)
    (hu : Squarefree u) (hv : Squarefree v) (h : a^2 * u = b^2 * v) :
    a = b ∧ u = v := by
  have h1 := maximal a (v := b) hv (by rw [← h]; exact dvd_mul_right _ _)
  have h2 := maximal b (v := a) hu (by rw [h]; exact dvd_mul_right _ _)
  have e := eq_of_monic_of_associated ha hb (associated_of_dvd_dvd h1 h2)
  exact ⟨e, mul_left_cancel₀ (ha.pow 2).ne_zero (by rwa [← e] at h)⟩

theorem scaleSquare (a b : K) (h : a ≠ 0) :
    (∃ y, y ^ 2 = a ^ 2 * b) ↔ ∃ z, z ^ 2 = b := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y/a, by rw [div_pow, hy]; field_simp⟩
  · rintro ⟨z,hz⟩
    exact ⟨a*z, by rw [mul_pow,hz]⟩

theorem separate (c : K) (s : Set K) (a b : K[X]) :
    Profile c s (a ^ 2 * b) ↔ (∀ x, a.eval x ≠ 0) ∧ Profile c s b := by
  have he (x : K) : eval x (a ^ 2 * b) = (a.eval x)^2 * b.eval x := by simp
  constructor
  · intro h
    have hu (x : K) : a.eval x ≠ 0 := by
      intro hx
      exact (h x).1 (by simp [he, hx])
    refine ⟨hu, ?_⟩
    intro x
    obtain ⟨h0,h1⟩ := h x
    rw [he, mul_left_comm, scaleSquare _ _ (hu x)] at h1
    exact ⟨fun h2 => h0 (by rw [he,h2,mul_zero]),h1⟩
  · rintro ⟨h0,h1⟩ x
    rw [he, mul_left_comm c, scaleSquare _ _ (h0 x)]
    exact ⟨mul_ne_zero (pow_ne_zero _ (h0 x)) (h1 x).1,(h1 x).2⟩

abbrev Clean (c : K) (s : Set K) (j : ℕ) :=
  Family j (fun f => Profile c s f ∧ Squarefree f)

abbrev Parts (c : K) (s : Set K) (d : ℕ) :=
  Σ i : Fin (d / 2 + 1), Family i.val (fun a : K[X] => ∀ x, a.eval x ≠ 0) ×
    Clean c s (d - 2 * i.val)

def join (c : K) (s : Set K) (d : ℕ) (u : Parts c s d) : Family d (Profile c s) := by
  obtain ⟨i,a,b⟩ := u
  refine ⟨a.1 ^ 2 * b.1,(a.2.1.pow _).mul b.2.1, ?_,
    (separate c s a.1 b.1).mpr ⟨a.2.2.2,b.2.2.2.1⟩⟩
  rw [natDegree_mul (a.2.1.pow 2).ne_zero b.2.1.ne_zero,
    natDegree_pow, a.2.2.1, b.2.2.1]
  omega

theorem join_inj (c : K) (s : Set K) (d : ℕ) : Function.Injective (join c s d) := by
  rintro ⟨i,a,b⟩ ⟨j,u,v⟩ h
  have hm : a.1 ^ 2 * b.1 = u.1 ^ 2 * v.1 := congrArg Subtype.val h
  obtain ⟨ha,hb⟩ := uniquePair a.2.1 u.2.1 b.2.2.2.2 v.2.2.2.2 hm
  have he : i = j := Fin.ext (a.2.2.1.symm.trans ((congrArg natDegree ha).trans u.2.2.1))
  subst j
  have he1 : a = u := Subtype.ext ha
  have he2 : b = v := Subtype.ext hb
  rw [he1,he2]

theorem join_surj (c : K) (s : Set K) (d : ℕ) : Function.Surjective (join c s d) := by
  intro f
  obtain ⟨a,b,ha,hb,hb',h⟩ := peel f.1 f.2.1
  have he := f.2.2.1
  rw [h, natDegree_mul (ha.pow _).ne_zero hb.ne_zero, natDegree_pow] at he
  have hc := f.2.2.2
  rw [h,separate] at hc
  refine ⟨⟨⟨a.natDegree, by omega⟩, ⟨a, ha, rfl, hc.1⟩,
    ⟨b,hb,?_,hc.2,hb'⟩⟩,Subtype.ext h.symm⟩
  dsimp
  omega

theorem unitCount (K : Type) [Field K] : U K 0 = 1 := by
  let T := Family 0 (fun a : K[X] => ∀ x, a.eval x ≠ 0)
  have he (f : T) : f.1 = 1 := eq_one_of_monic_natDegree_zero f.2.1 f.2.2.1
  let hn : Nonempty T := ⟨⟨1,monic_one,natDegree_one,by simp⟩⟩
  let hs : Subsingleton T := ⟨fun f g => Subtype.ext ((he f).trans (he g).symm)⟩
  exact Nat.card_unique (α := T)

theorem triangular [Fintype K] (c : K) (s : Set K) (d : ℕ) :
    S c s d + ∑ j ∈ range (d / 2), U K (j+1) * S c s (d-2*(j+1)) = N c s d := by
  let e := Equiv.ofBijective (join c s d) ⟨join_inj c s d,join_surj c s d⟩
  have h := (Nat.card_congr e).symm
  unfold Parts at h
  rw [Nat.card_sigma] at h
  simp only [Nat.card_prod] at h
  change N c s d = ∑ i : Fin (d / 2 + 1), U K i.val * S c s (d-2*i.val) at h
  rw [h,Fin.sum_univ_eq_sum_range (fun i => U K i * S c s (d-2*i)),sum_range_succ']
  simp [unitCount,add_comm]

-- Geometric series with a strict finite cutoff. Scaling the tail instead
-- of dividing the bound keeps this an argument over the natural numbers.
theorem series (a n : ℕ) (ha : 0 < a) (u : ℕ → ℕ)
    (hu : ∀ i < n, 3^(i+1) * u i ≤ a) : 2 * ∑ i ∈ range n, u i < a := by
  induction n generalizing u with
  | zero => simpa using ha
  | succ n ih =>
    have h0 := hu 0 (Nat.succ_pos n)
    have h1 := ih (fun i => 3 * u (i+1)) (by
      intro i hi
      rw [← mul_assoc, ← pow_succ]
      exact hu _ (Nat.succ_lt_succ hi))
    rw [← Finset.mul_sum] at h1
    rw [sum_range_succ']
    norm_num at h0
    omega

variable [Fintype K]

theorem grow (c : K) (s : Set K) (b m : ℕ) (hb : Fintype.card K ≤ b) :
    N c s (b + m) = Fintype.card K ^ m * N c s b := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : N c s (b+m+1) = Fintype.card K * N c s (b+m) :=
      step (shape c s) (by omega : Fintype.card K ≤ b+m)
    rw [← Nat.add_assoc, hstep, ih, pow_succ', mul_assoc]

theorem leN (c : K) (s : Set K) (d : ℕ) : S c s d ≤ N c s d :=
  Nat.le.intro (triangular c s d)

theorem large (c : K) (s : Set K) (hc : ∀ y : K, y ^ 2 ≠ c)
    (ho : Odd (Fintype.card K)) (d : ℕ) (hd : 3 * Fintype.card K ≤ d) :
    0 < S c s d := by
  let q := Fintype.card K
  change 3*q ≤ d at hd
  have hq : 3 ≤ q := by
    obtain ⟨i,hi⟩ := ho
    have := Fintype.one_lt_card (α := K)
    dsimp [q]
    omega
  have hU (k : ℕ) : U K k ≤ q^k := bound k _
  have hS (k : ℕ) : S c s k ≤ q^k := bound k _
  have hN : q^(d-q) ≤ N c s d := by
    have h := grow c s q (d-q) le_rfl
    rw [Nat.add_sub_of_le (by omega : q ≤ d)] at h
    exact (Nat.le_mul_of_pos_right _ (base c s hc)).trans_eq h.symm
  have hpos : 0 < N c s d := lt_of_lt_of_le (pow_pos (by omega : 0 < q) _) hN
  let u := fun j => U K (j+1) * S c s (d-2*(j+1))
  have small : 2 * ∑ j ∈ range q, u j < N c s d := by
    apply series _ _ hpos
    intro j hj
    let k := j+1
    have hk : k ≤ q := Nat.succ_le_of_lt hj
    have h := grow c s (d-2*k) (2*k) (by change q ≤ _; omega)
    rw [Nat.sub_add_cancel (by omega : 2*k ≤ d)] at h
    calc
      3^k * u j ≤ q^k * (q^k * N c s (d-2*k)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hq _) (Nat.mul_le_mul (hU k) (leN c s _))
      _ = q^(2*k) * N c s (d-2*k) := by rw [← mul_assoc, ← pow_add, two_mul]
      _ = N c s d := h.symm
  have big : 2 * ∑ j ∈ range (d / 2 - q), u (q+j) < N c s d := by
    apply series _ _ hpos
    intro j hj
    let k := q+j+1
    have hk : k ≤ d / 2 := by dsimp [k]; omega
    calc
      3^(j+1) * u (q+j) ≤ q^(j+1) * (q^k * q^(d-2*k)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hq _) (Nat.mul_le_mul (hU k) (hS _))
      _ = q^(d-q) := by
        rw [← pow_add, ← pow_add]
        congr 1
        dsimp [k] at hk ⊢
        omega
      _ ≤ N c s d := hN
  have he := triangular c s d
  change S c s d + ∑ j ∈ range (d/2), u j = N c s d at he
  have hsplit := sum_range_add u q (d/2-q)
  rw [Nat.add_sub_of_le (by omega : q ≤ d/2)] at hsplit
  omega

theorem existsClean (c : K) (s : Set K) (d : ℕ) :
    0 < S c s d ↔ ∃ f : K[X], f.Monic ∧ f.natDegree = d ∧ Profile c s f ∧ Squarefree f := by
  rw [S,Nat.card_pos_iff]
  exact ⟨fun ⟨⟨t⟩,_⟩ => ⟨t.1,t.2⟩, fun ⟨t,h⟩ => ⟨⟨⟨t,h⟩⟩,inferInstance⟩⟩

theorem empty (c : K) (hc : ∀ y : K, y ^ 2 ≠ c) (g : ℕ) :
    PointlessModel c g ↔ 0 < S c ∅ (2*g+2) := by
  rw [existsClean]
  constructor
  · rintro ⟨f,hm,hd,hs,h,_⟩
    refine ⟨f,hm,hd,?_,hs⟩
    intro x
    exact ⟨fun hx => h x 0 (by simp [hx]), fun ⟨y,hy⟩ => (h x y hy).elim,
      fun hx => (Set.notMem_empty x hx).elim⟩
  · rintro ⟨f,hm,hd,h,hs⟩
    exact ⟨f,hm,hd,hs,fun x y hy => Set.notMem_empty x ((h x).2.mp ⟨y,hy⟩),hc⟩

end Fibers
end

theorem OMA.solution : type_of% @OMA.S_mse_3880570.main := by
  intro K _ _ ho c hc
  refine ⟨fun s => ⟨fun d hd => ⟨?_,?_⟩, Fibers.triangular c s, Fibers.existsClean c s,
    Fibers.large c s hc ho⟩, fun g _ => Fibers.empty c hc g, ?_⟩
  · exact Fibers.step (fun r : K → K => ∀ x, r x ≠ 0) hd
  · exact Fibers.step (Fibers.shape c s) hd
  · intro b _
    refine ⟨fun h g hg _ => (Fibers.empty c hc g).mp (h g hg), ?_⟩
    intro h g hg
    apply (Fibers.empty c hc g).mpr
    rcases lt_or_ge (2*g+2) (3*Fintype.card K) with hl | hl
    · exact h g hg hl
    · exact Fibers.large c ∅ hc ho _ hl
