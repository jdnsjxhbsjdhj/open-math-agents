import OMAReductions.R_mo_53609_R1
import Mathlib
-- Credit: @longvvy
-- Reuses the self-contained Cohen-Hormander Primrec real quantifier elimination engine
-- (Sections 0-3: MPoly, UPoly, closeUPolys, buildSignTable, DNF, elimExists/elimForall)
-- from `TarskiExponentialFunctionProblem.isDecidable_completeTheory_real_orderedField.lean`
-- (Credit: @Andyi955).
/-!
# Semidecidability of integral flags (`mo-53609.R1.H2`)
Proves `OMA.R_mo_53609_R1.H2`: existence of an integral flag for a valid polynomial
system is `REPred`, via a `Primrec` algebraic-field witness checker using the
`TarskiProof` Cohen-Hormander quantifier elimination engine and a transcendence-basis
plus `Polynomial.resultant` Eisenstein specialization completeness proof.
-/
namespace TarskiProof
open Primrec (fst snd const)
/- Section 0: Generic Primrec helpers -/
lemma primrec_ite_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {c : α → Bool} {f g : α → β} (hc : Primrec c) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => if c a = true then f a else g a :=
  (Primrec.cond hc hf hg).of_eq fun a => by cases h : c a <;> simp [h]
lemma primrec_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).filter (p a) := by
  have hcond : Primrec₂ fun a b => if p a b = true then some b else none :=
    (primrec_ite_bool hp (Primrec.option_some.comp snd) (const none)).to₂
  have h1 : Primrec fun a => (f a).filterMap (fun b => if p a b = true then some b else none) :=
    Primrec.listFilterMap hf hcond
  refine h1.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    cases p a b <;> simp [ih]
lemma primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).any (p a) := by
  have hstep : Primrec₂ fun a (x : Bool × β) => x.1 || p a x.2 := by
    refine (Primrec.cond (fst.comp snd) (const true)
      (hp.comp fst (snd.comp snd))).of_eq ?_
    rintro ⟨a, ⟨b1, b2⟩⟩
    cases b1 <;> rfl
  have h1 : Primrec fun a => (f a).foldl (fun acc b => acc || p a b) false :=
    Primrec.list_foldl hf (const false) hstep
  refine h1.of_eq fun a => ?_
  have key : ∀ (l : List β) (init : Bool),
      l.foldl (fun acc b => acc || p a b) init = (init || l.any (p a)) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons b t ih =>
      intro init
      simp only [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]
  simpa using key (f a) false
lemma primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).all (p a) := by
  have hstep : Primrec₂ fun a (x : Bool × β) => x.1 && p a x.2 := by
    refine (Primrec.cond (fst.comp snd)
      (hp.comp fst (snd.comp snd)) (const false)).of_eq ?_
    rintro ⟨a, ⟨b1, b2⟩⟩
    cases b1 <;> rfl
  have h1 : Primrec fun a => (f a).foldl (fun acc b => acc && p a b) true :=
    Primrec.list_foldl hf (const true) hstep
  refine h1.of_eq fun a => ?_
  have key : ∀ (l : List β) (init : Bool),
      l.foldl (fun acc b => acc && p a b) init = (init && l.all (p a)) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons b t ih =>
      intro init
      simp only [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]
  simpa using key (f a) true
lemma primrec_iterate {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {x : α → β} {f : α → β → β}
    (hn : Primrec n) (hx : Primrec x) (hf : Primrec₂ f) :
    Primrec fun a => (f a)^[n a] (x a) := by
  have h1 : Primrec fun a => (n a).rec (motive := fun _ => β) (x a) (fun _ ih => f a ih) :=
    Primrec.nat_rec' hn hx (hf.comp fst (snd.comp snd)).to₂
  refine h1.of_eq fun a => ?_
  generalize n a = k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ← ih]
lemma primrec_bool_not : Primrec Bool.not := Primrec.dom_bool Bool.not
lemma primrec_bool_and : Primrec₂ Bool.and := Primrec.dom_bool₂ Bool.and
lemma primrec_bool_or : Primrec₂ Bool.or := Primrec.dom_bool₂ Bool.or
lemma primrec_list_headD {α : Type*} [Primcodable α] (d : α) :
    Primrec fun l : List α => l.headD d := by
  have h1 : Primrec fun l : List α => l.getD 0 d :=
    (Primrec.list_getD d).comp Primrec.id (const 0)
  refine h1.of_eq fun l => ?_
  cases l <;> rfl
lemma primrec_bne {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec₂ (fun a b : α => a != b) :=
  (primrec_bool_not.comp Primrec.beq).to₂
/- Section 1: Signs, IntPair, MPoly, UPoly -/
noncomputable def realSign (x : ℝ) : ℕ :=
  if x = 0 then 0 else if 0 < x then 1 else 2
def negSign (s : ℕ) : ℕ :=
  if s = 1 then 2 else if s = 2 then 1 else 0
lemma primrec_negSign : Primrec negSign :=
  Primrec.ite (Primrec.eq.comp Primrec.id (const 1)) (const 2)
    (Primrec.ite (Primrec.eq.comp Primrec.id (const 2)) (const 1) (const 0))
lemma realSign_eq_zero_iff (x : ℝ) : realSign x = 0 ↔ x = 0 := by
  unfold realSign
  split_ifs <;> simp_all
lemma realSign_eq_one_iff (x : ℝ) : realSign x = 1 ↔ 0 < x := by
  unfold realSign
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [h2]
lemma realSign_eq_two_iff (x : ℝ) : realSign x = 2 ↔ x < 0 := by
  unfold realSign
  split_ifs with h1 h2
  · simp [h1]
  · exact ⟨fun h => (by cases h), fun h => absurd (lt_trans h h2) (lt_irrefl _)⟩
  · constructor
    · intro _; exact lt_of_le_of_ne (not_lt.mp h2) h1
    · intro _; rfl
lemma realSign_lt_three (x : ℝ) : realSign x < 3 := by
  unfold realSign; split_ifs <;> omega
lemma realSign_neg (x : ℝ) : realSign (-x) = negSign (realSign x) := by
  unfold realSign negSign
  rcases lt_trichotomy x 0 with h | rfl | h
  · have h1 : -x ≠ 0 := by linarith
    have h2 : 0 < -x := by linarith
    have h3 : x ≠ 0 := ne_of_lt h
    have h4 : ¬ (0 < x) := not_lt.mpr (le_of_lt h)
    simp [h1, h2, h3, h4]
  · simp
  · have h1 : -x ≠ 0 := by linarith
    have h2 : ¬ (0 < -x) := by linarith
    have h3 : x ≠ 0 := ne_of_gt h
    simp [h1, h2, h3, h]
lemma realSign_mul_pos {a x : ℝ} (ha : 0 < a) : realSign (a * x) = realSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [(realSign_eq_two_iff _).2 (mul_neg_of_pos_of_neg ha hx), (realSign_eq_two_iff _).2 hx]
  · simp [realSign]
  · rw [(realSign_eq_one_iff _).2 (mul_pos ha hx), (realSign_eq_one_iff _).2 hx]
lemma realSign_mul_neg {a x : ℝ} (ha : a < 0) : realSign (a * x) = negSign (realSign x) := by
  have : a * x = (-a) * (-x) := by ring
  rw [this, realSign_mul_pos (by linarith), realSign_neg]
lemma realSign_eq_of_eq_sign {x y : ℝ} (h : realSign x = realSign y) :
    (x = 0 ↔ y = 0) ∧ (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← realSign_eq_zero_iff, ← realSign_eq_zero_iff, h]
  · rw [← realSign_eq_one_iff, ← realSign_eq_one_iff, h]
  · rw [← realSign_eq_two_iff, ← realSign_eq_two_iff, h]
abbrev IntPair := ℕ × ℕ
def addZ (z₁ z₂ : IntPair) : IntPair := (z₁.1 + z₂.1, z₁.2 + z₂.2)
def negZ (z : IntPair) : IntPair := (z.2, z.1)
def mulZ (z₁ z₂ : IntPair) : IntPair :=
  (z₁.1 * z₂.1 + z₁.2 * z₂.2, z₁.1 * z₂.2 + z₁.2 * z₂.1)
def scaleNatZ (k : ℕ) (z : IntPair) : IntPair := (k * z.1, k * z.2)
def signZ (z : IntPair) : ℕ :=
  if z.1 = z.2 then 0 else if z.2 < z.1 then 1 else 2
noncomputable def evalZ (z : IntPair) : ℝ := (z.1 : ℝ) - (z.2 : ℝ)
lemma primrec_addZ : Primrec₂ addZ :=
  (Primrec.pair
    (Primrec.nat_add.comp (fst.comp fst) (fst.comp snd))
    (Primrec.nat_add.comp (snd.comp fst) (snd.comp snd))).to₂
lemma primrec_negZ : Primrec negZ := Primrec.pair snd fst
lemma primrec_mulZ : Primrec₂ mulZ :=
  (Primrec.pair
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (fst.comp fst) (fst.comp snd))
      (Primrec.nat_mul.comp (snd.comp fst) (snd.comp snd)))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (fst.comp fst) (snd.comp snd))
      (Primrec.nat_mul.comp (snd.comp fst) (fst.comp snd)))).to₂
lemma primrec_scaleNatZ : Primrec₂ scaleNatZ :=
  (Primrec.pair
    (Primrec.nat_mul.comp fst (fst.comp snd))
    (Primrec.nat_mul.comp fst (snd.comp snd))).to₂
lemma primrec_signZ : Primrec signZ :=
  Primrec.ite (Primrec.eq.comp fst snd) (const 0)
    (Primrec.ite (Primrec.nat_lt.comp snd fst) (const 1) (const 2))
@[simp] lemma evalZ_add (z₁ z₂ : IntPair) : evalZ (addZ z₁ z₂) = evalZ z₁ + evalZ z₂ := by
  simp [evalZ, addZ]; ring
@[simp] lemma evalZ_neg (z : IntPair) : evalZ (negZ z) = -evalZ z := by
  simp [evalZ, negZ]
@[simp] lemma evalZ_mul (z₁ z₂ : IntPair) : evalZ (mulZ z₁ z₂) = evalZ z₁ * evalZ z₂ := by
  simp [evalZ, mulZ]; ring
@[simp] lemma evalZ_scaleNat (k : ℕ) (z : IntPair) :
    evalZ (scaleNatZ k z) = (k : ℝ) * evalZ z := by
  simp [evalZ, scaleNatZ]; ring
lemma signZ_eq_realSign (z : IntPair) : signZ z = realSign (evalZ z) := by
  unfold signZ realSign evalZ
  by_cases h1 : z.1 = z.2
  · simp [h1]
  · have h1r : (z.1 : ℝ) - (z.2 : ℝ) ≠ 0 := by
      intro h; apply h1; exact Nat.cast_injective (sub_eq_zero.mp h)
    by_cases h2 : z.2 < z.1
    · have h2r : (0 : ℝ) < (z.1 : ℝ) - (z.2 : ℝ) := by
        have : (z.2 : ℝ) < (z.1 : ℝ) := Nat.cast_lt.mpr h2
        linarith
      simp [h1, h2, h1r, h2r]
    · have h2r : ¬ ((0 : ℝ) < (z.1 : ℝ) - (z.2 : ℝ)) := by
        have : (z.1 : ℝ) ≤ (z.2 : ℝ) := Nat.cast_le.mpr (not_lt.mp h2)
        linarith
      simp [h1, h2, h1r, h2r]
/- Multivariate Polynomials `MPoly` -/
abbrev MPoly := List (List ℕ × IntPair)
def addExps (e₁ e₂ : List ℕ) : List ℕ :=
  (List.range (max e₁.length e₂.length)).map fun i => e₁.getD i 0 + e₂.getD i 0
def zeroM : MPoly := []
def oneM : MPoly := [([], (1, 0))]
def varM (v : ℕ) : MPoly := [((List.range (v + 1)).map fun i => if i = v then 1 else 0, (1, 0))]
def addM (p q : MPoly) : MPoly := p ++ q
def negM (p : MPoly) : MPoly := p.map fun t => (t.1, negZ t.2)
def subM (p q : MPoly) : MPoly := addM p (negM q)
def mulM (p q : MPoly) : MPoly :=
  p.flatMap fun t₁ => q.map fun t₂ => (addExps t₁.1 t₂.1, mulZ t₁.2 t₂.2)
def scaleNatM (k : ℕ) (p : MPoly) : MPoly :=
  p.map fun t => (t.1, scaleNatZ k t.2)
def evalZeroZ (p : MPoly) : IntPair :=
  p.foldl (fun acc t => if t.1.all (fun e => e == 0) then addZ acc t.2 else acc) (0, 0)
def evalZeroSign (p : MPoly) : ℕ := signZ (evalZeroZ p)
lemma primrec_addExps : Primrec₂ addExps := by
  unfold addExps
  refine (Primrec.list_map
    (Primrec.list_range.comp
      (Primrec.nat_max.comp (Primrec.list_length.comp fst)
        (Primrec.list_length.comp snd)))
    (Primrec.nat_add.comp
      ((Primrec.list_getD 0).comp (fst.comp fst) snd)
      ((Primrec.list_getD 0).comp (snd.comp fst) snd)).to₂).to₂
lemma primrec_varM : Primrec varM := by
  unfold varM
  have h1 : Primrec fun v : ℕ => (List.range (v + 1)).map (fun i => if i = v then 1 else 0) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (const 1)))
      (Primrec.ite (Primrec.eq.comp snd fst) (const 1)
        (const 0)).to₂
  exact Primrec.list_cons.comp (Primrec.pair h1 (const (1, 0))) (const [])
lemma primrec_addM : Primrec₂ addM := Primrec.list_append
lemma primrec_negM : Primrec negM :=
  Primrec.list_map Primrec.id
    (Primrec.pair (fst.comp snd)
      (primrec_negZ.comp (snd.comp snd))).to₂
lemma primrec_subM : Primrec₂ subM :=
  (primrec_addM.comp fst (primrec_negM.comp snd)).to₂
lemma primrec_mulM : Primrec₂ mulM := by
  unfold mulM
  have hinner : Primrec₂ (fun (x : (MPoly × MPoly) × (List ℕ × IntPair)) (t₂ : List ℕ × IntPair) =>
      (addExps x.2.1 t₂.1, mulZ x.2.2 t₂.2)) :=
    (Primrec.pair
      (primrec_addExps.comp (fst.comp (snd.comp fst))
        (fst.comp snd))
      (primrec_mulZ.comp (snd.comp (snd.comp fst))
        (snd.comp snd))).to₂
  have hmid : Primrec₂ (fun (pq : MPoly × MPoly) (t₁ : List ℕ × IntPair) =>
      pq.2.map fun t₂ => (addExps t₁.1 t₂.1, mulZ t₁.2 t₂.2)) :=
    (Primrec.list_map (snd.comp fst) hinner).to₂
  exact (Primrec.list_flatMap fst hmid).to₂
lemma primrec_scaleNatM : Primrec₂ scaleNatM :=
  (Primrec.list_map snd
    (Primrec.pair (fst.comp snd)
      (primrec_scaleNatZ.comp (fst.comp fst)
        (snd.comp snd))).to₂).to₂
lemma primrec_evalZeroZ : Primrec evalZeroZ := by
  unfold evalZeroZ
  have hall : Primrec fun e : List ℕ => e.all (fun x => x == 0) :=
    primrec_list_all Primrec.id (Primrec.beq.comp snd (const 0)).to₂
  have hstep : Primrec₂ fun (_ : MPoly) (x : IntPair × (List ℕ × IntPair)) =>
      if x.2.1.all (fun e => e == 0) = true then addZ x.1 x.2.2 else x.1 :=
    (primrec_ite_bool (hall.comp (fst.comp (snd.comp snd)))
      (primrec_addZ.comp (fst.comp snd)
        (snd.comp (snd.comp snd)))
      (fst.comp snd)).to₂
  exact Primrec.list_foldl Primrec.id (const (0, 0)) hstep
lemma primrec_evalZeroSign : Primrec evalZeroSign :=
  primrec_signZ.comp primrec_evalZeroZ
noncomputable def evalMon (e : List ℕ) (ρ : ℕ → ℝ) : ℝ :=
  ∏ i ∈ Finset.range e.length, (ρ i) ^ (e.getD i 0)
noncomputable def evalM (p : MPoly) (ρ : ℕ → ℝ) : ℝ :=
  (p.map fun t => evalZ t.2 * evalMon t.1 ρ).sum
@[simp] lemma evalM_nil (ρ : ℕ → ℝ) : evalM [] ρ = 0 := by simp [evalM]
@[simp] lemma evalM_zero (ρ : ℕ → ℝ) : evalM zeroM ρ = 0 := by simp [evalM, zeroM]
@[simp] lemma evalM_one (ρ : ℕ → ℝ) : evalM oneM ρ = 1 := by
  simp [evalM, oneM, evalZ, evalMon]
lemma evalMon_eq_range (e : List ℕ) (ρ : ℕ → ℝ) {M : ℕ} (hM : e.length ≤ M) :
    evalMon e ρ = ∏ i ∈ Finset.range M, (ρ i) ^ (e.getD i 0) := by
  unfold evalMon
  apply Finset.prod_subset (Finset.range_mono hM)
  intro i _ hi
  simp only [Finset.mem_range, not_lt] at hi
  have hget : e.getD i 0 = 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rw [hget, pow_zero]
lemma evalMon_addExps (e₁ e₂ : List ℕ) (ρ : ℕ → ℝ) :
    evalMon (addExps e₁ e₂) ρ = evalMon e₁ ρ * evalMon e₂ ρ := by
  set M := max e₁.length e₂.length
  have hlen : (addExps e₁ e₂).length = M := by simp [addExps, M]
  rw [evalMon_eq_range e₁ ρ (le_max_left _ _), evalMon_eq_range e₂ ρ (le_max_right _ _),
    ← Finset.prod_mul_distrib]
  unfold evalMon
  rw [hlen]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hget : (addExps e₁ e₂).getD i 0 = e₁.getD i 0 + e₂.getD i 0 := by
    simp [addExps, List.getD_eq_getElem?_getD, hi, M]
  rw [hget, pow_add]
@[simp] lemma evalM_var (v : ℕ) (ρ : ℕ → ℝ) : evalM (varM v) ρ = ρ v := by
  simp only [evalM, varM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    evalZ, Nat.cast_one, Nat.cast_zero, sub_zero, one_mul]
  unfold evalMon
  have hlen : ((List.range (v + 1)).map fun i => if i = v then 1 else 0).length = v + 1 := by simp
  rw [hlen, Finset.prod_eq_single v]
  · have hget : ((List.range (v + 1)).map fun i => if i = v then 1 else 0).getD v 0 = 1 := by
      simp [List.getD_eq_getElem?_getD]
    rw [hget, pow_one]
  · intro i hi hiv
    rw [Finset.mem_range] at hi
    have hget : ((List.range (v + 1)).map fun i => if i = v then 1 else 0).getD i 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, hi, hiv]
    rw [hget, pow_zero]
  · intro hv; simp at hv
@[simp] lemma evalM_add (p q : MPoly) (ρ : ℕ → ℝ) :
    evalM (addM p q) ρ = evalM p ρ + evalM q ρ := by
  simp [evalM, addM, List.map_append, List.sum_append]
@[simp] lemma evalM_neg (p : MPoly) (ρ : ℕ → ℝ) :
    evalM (negM p) ρ = -evalM p ρ := by
  induction p with
  | nil => simp [evalM, negM]
  | cons t ts ih =>
    simp only [evalM, negM, List.map_cons, List.sum_cons, evalZ_neg, neg_mul] at ih ⊢
    linarith
@[simp] lemma evalM_sub (p q : MPoly) (ρ : ℕ → ℝ) :
    evalM (subM p q) ρ = evalM p ρ - evalM q ρ := by
  simp [subM, sub_eq_add_neg]
@[simp] lemma evalM_scaleNat (k : ℕ) (p : MPoly) (ρ : ℕ → ℝ) :
    evalM (scaleNatM k p) ρ = (k : ℝ) * evalM p ρ := by
  induction p with
  | nil => simp [evalM, scaleNatM]
  | cons t ts ih =>
    simp only [evalM, scaleNatM, List.map_cons, List.sum_cons, evalZ_scaleNat] at ih ⊢
    linarith
@[simp] lemma evalM_mul (p q : MPoly) (ρ : ℕ → ℝ) :
    evalM (mulM p q) ρ = evalM p ρ * evalM q ρ := by
  have hsingle : ∀ (t₁ : List ℕ × IntPair) (l : MPoly),
      (List.map (fun t => evalZ t.2 * evalMon t.1 ρ)
        (l.map fun t₂ => (addExps t₁.1 t₂.1, mulZ t₁.2 t₂.2))).sum =
      (evalZ t₁.2 * evalMon t₁.1 ρ) * (l.map fun t => evalZ t.2 * evalMon t.1 ρ).sum := by
    intro t₁ l
    induction l with
    | nil => simp
    | cons t₂ ls ihl =>
      simp only [List.map_cons, List.sum_cons, evalZ_mul, evalMon_addExps] at ihl ⊢
      rw [ihl]; ring
  induction p with
  | nil => simp [evalM, mulM]
  | cons t₁ ts ih =>
    simp only [evalM, mulM, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, hsingle t₁ q]; ring
lemma evalMon_zero (e : List ℕ) :
    evalMon e (fun _ => (0 : ℝ)) = if e.all (fun x => x == 0) then 1 else 0 := by
  unfold evalMon
  by_cases hall : e.all (fun x => x == 0) = true
  · rw [if_pos hall]
    apply Finset.prod_eq_one
    intro i hi
    rw [Finset.mem_range] at hi
    rw [List.all_eq_true] at hall
    have h0 : e[i] = 0 := beq_iff_eq.mp (hall e[i] (List.getElem_mem hi))
    have hget : e.getD i 0 = 0 := by simp [List.getD_eq_getElem?_getD, hi, h0]
    rw [hget, pow_zero]
  · rw [if_neg hall]
    have hall' : ¬ ∀ x ∈ e, x = 0 := by
      intro h; apply hall; rw [List.all_eq_true]; intro x hx; exact beq_iff_eq.mpr (h x hx)
    push Not at hall'
    obtain ⟨x, hx, hne⟩ := hall'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hi)
    have hget : e.getD i 0 = e[i] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [hget, zero_pow hne]
lemma evalZ_evalZeroZ (p : MPoly) : evalZ (evalZeroZ p) = evalM p (fun _ => 0) := by
  unfold evalZeroZ
  have key : ∀ (l : MPoly) (init : IntPair),
      evalZ (l.foldl (fun acc t => if t.1.all (fun e => e == 0) then addZ acc t.2 else acc) init) =
        evalZ init + evalM l (fun _ => 0) := by
    intro l
    induction l with
    | nil => intro init; simp [evalM]
    | cons t ts ih =>
      intro init
      simp only [List.foldl_cons, ih, evalM, List.map_cons, List.sum_cons, evalMon_zero]
      split_ifs
      · simp; ring
      · simp
  simpa [evalZ] using key p (0, 0)
lemma evalZeroSign_eq (p : MPoly) : evalZeroSign p = realSign (evalM p (fun _ => 0)) := by
  rw [evalZeroSign, signZ_eq_realSign, evalZ_evalZeroZ]
/- Variable independence and Univariate Polynomials `UPoly` -/
def IndepOf (v : ℕ) (p : MPoly) : Prop := ∀ t ∈ p, t.1.getD v 0 = 0
lemma evalMon_update_of_getD_zero {v : ℕ} {e : List ℕ} (he : e.getD v 0 = 0)
    (ρ : ℕ → ℝ) (x : ℝ) :
    evalMon e (Function.update ρ v x) = evalMon e ρ := by
  unfold evalMon
  apply Finset.prod_congr rfl
  intro i _
  by_cases hiv : i = v
  · subst hiv; rw [he, pow_zero, pow_zero]
  · rw [Function.update_of_ne hiv]
lemma evalM_update_of_indepOf {v : ℕ} {p : MPoly} (hp : IndepOf v p) (ρ : ℕ → ℝ) (x : ℝ) :
    evalM p (Function.update ρ v x) = evalM p ρ := by
  induction p with
  | nil => simp [evalM]
  | cons t ts ih =>
    simp only [evalM, List.map_cons, List.sum_cons] at ih ⊢
    rw [evalMon_update_of_getD_zero (hp t (List.mem_cons_self ..)),
      ih (fun s hs => hp s (List.mem_cons_of_mem _ hs))]
lemma indepOf_zero (v : ℕ) : IndepOf v zeroM := by intro t ht; cases ht
lemma indepOf_add {v : ℕ} {p q : MPoly} (hp : IndepOf v p) (hq : IndepOf v q) :
    IndepOf v (addM p q) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hp t h
  · exact hq t h
lemma indepOf_neg {v : ℕ} {p : MPoly} (hp : IndepOf v p) : IndepOf v (negM p) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact hp s hs
lemma indepOf_scaleNat {v k : ℕ} {p : MPoly} (hp : IndepOf v p) : IndepOf v (scaleNatM k p) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact hp s hs
lemma indepOf_mul {v : ℕ} {p q : MPoly} (hp : IndepOf v p) (hq : IndepOf v q) :
    IndepOf v (mulM p q) := by
  intro t ht
  obtain ⟨t₁, ht₁, ht'⟩ := List.mem_flatMap.mp ht
  obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp ht'
  dsimp only
  have h1 : t₁.1.getD v 0 = 0 := hp t₁ ht₁
  have h2 : t₂.1.getD v 0 = 0 := hq t₂ ht₂
  unfold addExps
  by_cases hv : v < max t₁.1.length t₂.1.length
  · rw [List.getD_eq_getElem _ _ (by simp [hv])]
    simp only [List.getElem_map, List.getElem_range]
    rw [h1, h2]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
abbrev UPoly := List MPoly
def IndepOfU (v : ℕ) (u : UPoly) : Prop := ∀ c ∈ u, IndepOf v c
def degAt (v : ℕ) (p : MPoly) : ℕ :=
  p.foldl (fun acc t => max acc (t.1.getD v 0)) 0
def zeroAt (v : ℕ) (e : List ℕ) : List ℕ :=
  (List.range e.length).map fun i => if i = v then 0 else e.getD i 0
def toUPoly (v : ℕ) (p : MPoly) : UPoly :=
  (List.range (degAt v p + 1)).map fun d =>
    (p.filter fun t => t.1.getD v 0 == d).map fun t => (zeroAt v t.1, t.2)
def lcU (u : UPoly) : MPoly := u.getD (u.length - 1) []
def redU (u : UPoly) : UPoly := (List.range (u.length - 1)).map fun i => u.getD i []
def derivU (u : UPoly) : UPoly :=
  (List.range (u.length - 1)).map fun i => scaleNatM (i + 1) (u.getD (i + 1) [])
def premStep (p q : UPoly) : UPoly :=
  let a := lcU p
  let b := lcU q
  let b2 := mulM b b
  let ba := mulM b a
  let sh := p.length - q.length
  (List.range (p.length - 1)).map fun i =>
    addM (mulM b2 (p.getD i []))
      (negM (if i < sh then [] else mulM ba (q.getD (i - sh) [])))
def prem2 (p q : UPoly) : UPoly :=
  (fun r => premStep r q)^[p.length - q.length + 1] p
lemma primrec_degAt : Primrec₂ degAt := by
  unfold degAt
  have hstep : Primrec₂ (fun (vp : ℕ × MPoly) (x : ℕ × (List ℕ × IntPair)) =>
      max x.1 (x.2.1.getD vp.1 0)) :=
    (Primrec.nat_max.comp (fst.comp snd)
      ((Primrec.list_getD 0).comp (fst.comp (snd.comp snd))
        (fst.comp fst))).to₂
  exact (Primrec.list_foldl snd (const 0) hstep).to₂
lemma primrec_zeroAt : Primrec₂ zeroAt := by
  unfold zeroAt
  have hfn : Primrec₂ (fun (ve : ℕ × List ℕ) (i : ℕ) => if i = ve.1 then 0 else ve.2.getD i 0) :=
    (Primrec.ite (Primrec.eq.comp snd (fst.comp fst)) (const 0)
      ((Primrec.list_getD 0).comp (snd.comp fst) snd)).to₂
  exact (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp snd)) hfn).to₂
lemma primrec_toUPoly : Primrec₂ toUPoly := by
  unfold toUPoly
  have hfilt : Primrec fun x : (ℕ × MPoly) × ℕ =>
      x.1.2.filter (fun t => t.1.getD x.1.1 0 == x.2) :=
    primrec_list_filter (snd.comp fst)
      (Primrec.beq.comp
        ((Primrec.list_getD 0).comp (fst.comp snd)
          (fst.comp (fst.comp fst)))
        (snd.comp fst)).to₂
  have hinner : Primrec₂ (fun (x : (ℕ × MPoly) × ℕ) (t : List ℕ × IntPair) =>
      (zeroAt x.1.1 t.1, t.2)) :=
    (Primrec.pair
      (primrec_zeroAt.comp (fst.comp (fst.comp fst))
        (fst.comp snd))
      (snd.comp snd)).to₂
  exact (Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_add.comp (primrec_degAt.comp fst snd)
      (const 1)))
    (Primrec.list_map hfilt hinner).to₂).to₂
lemma primrec_lcU : Primrec lcU :=
  (Primrec.list_getD []).comp Primrec.id
    (Primrec.nat_sub.comp Primrec.list_length (const 1))
lemma primrec_redU : Primrec redU :=
  Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_sub.comp Primrec.list_length (const 1)))
    ((Primrec.list_getD ([] : MPoly)).comp fst snd).to₂
lemma primrec_derivU : Primrec derivU :=
  Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_sub.comp Primrec.list_length (const 1)))
    (primrec_scaleNatM.comp (Primrec.nat_add.comp snd (const 1))
      ((Primrec.list_getD ([] : MPoly)).comp fst
        (Primrec.nat_add.comp snd (const 1)))).to₂
lemma primrec_premStep : Primrec₂ premStep := by
  unfold premStep
  have ha : Primrec fun x : (UPoly × UPoly) × ℕ => lcU x.1.1 :=
    primrec_lcU.comp (fst.comp fst)
  have hb : Primrec fun x : (UPoly × UPoly) × ℕ => lcU x.1.2 :=
    primrec_lcU.comp (snd.comp fst)
  have hb2 : Primrec fun x : (UPoly × UPoly) × ℕ => mulM (lcU x.1.2) (lcU x.1.2) :=
    primrec_mulM.comp hb hb
  have hba : Primrec fun x : (UPoly × UPoly) × ℕ => mulM (lcU x.1.2) (lcU x.1.1) :=
    primrec_mulM.comp hb ha
  have hsh : Primrec fun x : (UPoly × UPoly) × ℕ => x.1.1.length - x.1.2.length :=
    Primrec.nat_sub.comp (Primrec.list_length.comp (fst.comp fst))
      (Primrec.list_length.comp (snd.comp fst))
  have hterm1 : Primrec fun x : (UPoly × UPoly) × ℕ =>
      mulM (mulM (lcU x.1.2) (lcU x.1.2)) (x.1.1.getD x.2 []) :=
    primrec_mulM.comp hb2 ((Primrec.list_getD ([] : MPoly)).comp (fst.comp fst) snd)
  have hterm2 : Primrec fun x : (UPoly × UPoly) × ℕ =>
      if x.2 < x.1.1.length - x.1.2.length then ([] : MPoly)
      else mulM (mulM (lcU x.1.2) (lcU x.1.1))
        (x.1.2.getD (x.2 - (x.1.1.length - x.1.2.length)) []) :=
    Primrec.ite (Primrec.nat_lt.comp snd hsh) (const ([] : MPoly))
      (primrec_mulM.comp hba
        ((Primrec.list_getD ([] : MPoly)).comp (snd.comp fst)
          (Primrec.nat_sub.comp snd hsh)))
  have hbody : Primrec₂ fun (pq : UPoly × UPoly) (i : ℕ) =>
      addM (mulM (mulM (lcU pq.2) (lcU pq.2)) (pq.1.getD i []))
        (negM (if i < pq.1.length - pq.2.length then ([] : MPoly)
          else mulM (mulM (lcU pq.2) (lcU pq.1)) (pq.2.getD (i - (pq.1.length - pq.2.length)) []))) :=
    (primrec_addM.comp hterm1 (primrec_negM.comp hterm2)).to₂
  exact (Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_sub.comp (Primrec.list_length.comp fst)
      (const 1)))
    hbody).to₂
lemma primrec_prem2 : Primrec₂ prem2 := by
  unfold prem2
  exact (primrec_iterate
    (Primrec.nat_add.comp
      (Primrec.nat_sub.comp (Primrec.list_length.comp fst)
        (Primrec.list_length.comp snd))
      (const 1))
    fst
    (primrec_premStep.comp snd (snd.comp fst)).to₂).to₂
noncomputable def evalU (u : UPoly) (ρ : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range u.length, evalM (u.getD i []) ρ * x ^ i
lemma degAt_ge {v : ℕ} {p : MPoly} {t : List ℕ × IntPair} (ht : t ∈ p) :
    t.1.getD v 0 ≤ degAt v p := by
  unfold degAt
  have key : ∀ (l : MPoly) (init : ℕ),
      init ≤ l.foldl (fun acc s => max acc (s.1.getD v 0)) init ∧
      ∀ s ∈ l, s.1.getD v 0 ≤ l.foldl (fun acc s => max acc (s.1.getD v 0)) init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons a ls ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init (a.1.getD v 0))
      refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact le_trans (le_max_right _ _) h1
      · exact h2 s hs'
  exact (key p 0).2 t ht
lemma getD_zeroAt (v : ℕ) (e : List ℕ) (i : ℕ) :
    (zeroAt v e).getD i 0 = if i = v then 0 else e.getD i 0 := by
  unfold zeroAt
  by_cases hi : i < e.length
  · rw [List.getD_eq_getElem _ _ (by simp [hi])]
    simp [hi]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    rw [List.getD_eq_default e 0 (by omega)]
    split_ifs <;> rfl
lemma evalMon_update_eq_zeroAt (v : ℕ) (e : List ℕ) (ρ : ℕ → ℝ) (x : ℝ) :
    evalMon e (Function.update ρ v x) = evalMon (zeroAt v e) ρ * x ^ (e.getD v 0) := by
  set M := max e.length (v + 1)
  have hze_len : (zeroAt v e).length = e.length := by simp [zeroAt]
  have hle1 : e.length ≤ M := le_max_left _ _
  have hle2 : (zeroAt v e).length ≤ M := by rw [hze_len]; exact hle1
  rw [evalMon_eq_range e _ hle1, evalMon_eq_range (zeroAt v e) ρ hle2]
  have hvM : v ∈ Finset.range M :=
    Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self v) (le_max_right _ _))
  rw [← Finset.mul_prod_erase _ _ hvM, ← Finset.mul_prod_erase _ _ hvM]
  rw [Function.update_self, getD_zeroAt, if_pos rfl, pow_zero, one_mul, mul_comm (x ^ _)]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
  rw [Function.update_of_ne hiv, getD_zeroAt, if_neg hiv]
lemma indepOfU_toUPoly (v : ℕ) (p : MPoly) : IndepOfU v (toUPoly v p) := by
  intro c hc
  unfold toUPoly at hc
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
  intro t ht
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
  rw [getD_zeroAt, if_pos rfl]
lemma evalU_toUPoly (v : ℕ) (p : MPoly) (ρ : ℕ → ℝ) (x : ℝ) :
    evalU (toUPoly v p) ρ x = evalM p (Function.update ρ v x) := by
  unfold evalU toUPoly
  have hlen : ((List.range (degAt v p + 1)).map fun d =>
      (p.filter fun t => t.1.getD v 0 == d).map fun t => (zeroAt v t.1, t.2)).length =
      degAt v p + 1 := by simp
  rw [hlen]
  have hterm : ∀ d ∈ Finset.range (degAt v p + 1),
      evalM (((List.range (degAt v p + 1)).map fun d =>
        (p.filter fun t => t.1.getD v 0 == d).map fun t => (zeroAt v t.1, t.2)).getD d []) ρ * x ^ d =
      ((p.filter fun t => t.1.getD v 0 == d).map
        fun t => evalZ t.2 * evalMon t.1 (Function.update ρ v x)).sum := by
    intro d hd
    rw [Finset.mem_range] at hd
    have hget : ((List.range (degAt v p + 1)).map fun d =>
        (p.filter fun t => t.1.getD v 0 == d).map fun t => (zeroAt v t.1, t.2)).getD d [] =
        (p.filter fun t => t.1.getD v 0 == d).map fun t => (zeroAt v t.1, t.2) := by
      rw [List.getD_eq_getElem _ _ (by simp [hd])]; simp [hd]
    rw [hget]
    unfold evalM
    have hfilt : ∀ l : MPoly, (∀ t ∈ l, t.1.getD v 0 = d) →
        (List.map (fun t => evalZ t.2 * evalMon t.1 ρ)
          (l.map fun t => (zeroAt v t.1, t.2))).sum * x ^ d =
        (l.map fun t => evalZ t.2 * evalMon t.1 (Function.update ρ v x)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons, add_mul]
        rw [ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))]
        have htd := hl t (List.mem_cons_self ..)
        rw [evalMon_update_eq_zeroAt v t.1 ρ x, htd]; ring
    exact hfilt _ (fun t ht => beq_iff_eq.mp (List.mem_filter.mp ht).2)
  rw [Finset.sum_congr rfl hterm]
  have hsum_all : ∀ (l : MPoly), (∀ t ∈ l, t.1.getD v 0 ≤ degAt v p) →
      ∑ d ∈ Finset.range (degAt v p + 1),
        ((l.filter fun t => t.1.getD v 0 == d).map
          fun t => evalZ t.2 * evalMon t.1 (Function.update ρ v x)).sum =
      evalM l (Function.update ρ v x) := by
    intro l hl
    induction l with
    | nil => simp [evalM]
    | cons t ts ih =>
      simp only [List.filter_cons, evalM, List.map_cons, List.sum_cons] at ih ⊢
      have hsplit : ∀ d,
          ((if (t.1.getD v 0 == d) = true then t :: ts.filter (fun s => s.1.getD v 0 == d)
            else ts.filter (fun s => s.1.getD v 0 == d)).map
              fun s => evalZ s.2 * evalMon s.1 (Function.update ρ v x)).sum =
          (if t.1.getD v 0 = d then evalZ t.2 * evalMon t.1 (Function.update ρ v x) else 0) +
          ((ts.filter fun s => s.1.getD v 0 == d).map
            fun s => evalZ s.2 * evalMon s.1 (Function.update ρ v x)).sum := by
        intro d
        by_cases hd : t.1.getD v 0 = d
        · rw [if_pos (beq_iff_eq.mpr hd), if_pos hd, List.map_cons, List.sum_cons]
        · rw [if_neg (by intro h; exact hd (beq_iff_eq.mp h)), if_neg hd, zero_add]
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))]
      congr 1
      rw [Finset.sum_ite_eq]
      rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (hl t (List.mem_cons_self ..))))]
  exact hsum_all p (fun t ht => degAt_ge ht)
lemma indepOfU_lcU {v : ℕ} {u : UPoly} (hu : IndepOfU v u) : IndepOf v (lcU u) := by
  unfold lcU
  by_cases h : u.length - 1 < u.length
  · rw [List.getD_eq_getElem _ _ h]; exact hu _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (not_lt.mp h)]; exact indepOf_zero v
lemma indepOfU_redU {v : ℕ} {u : UPoly} (hu : IndepOfU v u) : IndepOfU v (redU u) := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
  rw [List.mem_range] at hi
  have hil : i < u.length := by omega
  rw [List.getD_eq_getElem _ _ hil]
  exact hu _ (List.getElem_mem hil)
lemma indepOfU_derivU {v : ℕ} {u : UPoly} (hu : IndepOfU v u) : IndepOfU v (derivU u) := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
  rw [List.mem_range] at hi
  have hil : i + 1 < u.length := by omega
  rw [List.getD_eq_getElem _ _ hil]
  exact indepOf_scaleNat (hu _ (List.getElem_mem hil))
lemma indepOfU_premStep {v : ℕ} {p q : UPoly} (hp : IndepOfU v p) (hq : IndepOfU v q) :
    IndepOfU v (premStep p q) := by
  intro c hc
  unfold premStep at hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  have hlp := indepOfU_lcU hp
  have hlq := indepOfU_lcU hq
  have get_ind : ∀ (w : UPoly), IndepOfU v w → ∀ j, IndepOf v (w.getD j []) := by
    intro w hw j
    by_cases hj : j < w.length
    · rw [List.getD_eq_getElem _ _ hj]; exact hw _ (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (not_lt.mp hj)]; exact indepOf_zero v
  refine indepOf_add (indepOf_mul (indepOf_mul hlq hlq) (get_ind p hp i)) (indepOf_neg ?_)
  split_ifs
  · exact indepOf_zero v
  · exact indepOf_mul (indepOf_mul hlq hlp) (get_ind q hq _)
lemma indepOfU_prem2 {v : ℕ} {p q : UPoly} (hp : IndepOfU v p) (hq : IndepOfU v q) :
    IndepOfU v (prem2 p q) := by
  unfold prem2
  generalize p.length - q.length + 1 = k
  induction k generalizing p with
  | zero => exact hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact indepOfU_premStep (ih hp) hq
lemma length_redU (u : UPoly) : (redU u).length = u.length - 1 := by simp [redU]
lemma length_derivU (u : UPoly) : (derivU u).length = u.length - 1 := by simp [derivU]
lemma length_premStep (p q : UPoly) : (premStep p q).length = p.length - 1 := by simp [premStep]
lemma length_prem2 {p q : UPoly} (hq : 2 ≤ q.length) (hpq : q.length ≤ p.length) :
    (prem2 p q).length = q.length - 1 := by
  unfold prem2
  have key : ∀ (k : ℕ) (r : UPoly), k ≤ r.length →
      ((fun w => premStep w q)^[k] r).length = r.length - k := by
    intro k
    induction k with
    | zero => intro r _; simp
    | succ k ih =>
      intro r hr
      rw [Function.iterate_succ_apply', length_premStep, ih r (by omega)]
      omega
  rw [key (p.length - q.length + 1) p (by omega)]
  omega
lemma evalU_eq_const {u : UPoly} (hu : u.length ≤ 1) (ρ : ℕ → ℝ) (x : ℝ) :
    evalU u ρ x = evalM (u.getD 0 []) ρ := by
  unfold evalU
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with h0 | h1
  · rw [h0, List.length_eq_zero_iff.mp h0]; simp
  · rw [h1]; simp
lemma evalU_redU_of_lc_zero {u : UPoly} (hu : 1 ≤ u.length) {ρ : ℕ → ℝ}
    (hlc : evalM (lcU u) ρ = 0) (x : ℝ) :
    evalU (redU u) ρ x = evalU u ρ x := by
  unfold evalU
  rw [length_redU]
  have hsplit : u.length = (u.length - 1) + 1 := by omega
  conv_rhs => rw [hsplit, Finset.sum_range_succ]
  have hlast : evalM (u.getD (u.length - 1) []) ρ = 0 := hlc
  rw [hlast, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hget : (redU u).getD i [] = u.getD i [] := by
    rw [redU, List.getD_eq_getElem _ _ (by simp [hi])]; simp [hi]
  rw [hget]
lemma hasDerivAt_evalU (u : UPoly) (ρ : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (fun t => evalU u ρ t) (evalU (derivU u) ρ x) x := by
  unfold evalU
  have h1 : HasDerivAt (fun t => ∑ i ∈ Finset.range u.length, evalM (u.getD i []) ρ * t ^ i)
      (∑ i ∈ Finset.range u.length, evalM (u.getD i []) ρ * (i * x ^ (i - 1))) x := by
    apply HasDerivAt.fun_sum
    intro i _
    exact (hasDerivAt_pow i x).const_mul (evalM (u.getD i []) ρ)
  convert h1 using 1
  rw [length_derivU]
  cases hlen : u.length with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel, Finset.sum_range_succ', Nat.cast_zero, zero_mul, mul_zero,
      add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hget : (derivU u).getD i [] = scaleNatM (i + 1) (u.getD (i + 1) []) := by
      rw [derivU, List.getD_eq_getElem _ _ (by simp [hlen, hi])]; simp [hlen, hi]
    rw [hget, evalM_scaleNat]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
lemma continuous_evalU (u : UPoly) (ρ : ℕ → ℝ) : Continuous (fun t => evalU u ρ t) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_evalU u ρ x).continuousAt
lemma evalU_premStep {p q : UPoly} (hq : 1 ≤ q.length) (hpq : q.length ≤ p.length)
    (ρ : ℕ → ℝ) (x : ℝ) :
    evalU (premStep p q) ρ x =
      (evalM (lcU q) ρ) ^ 2 * evalU p ρ x -
      evalM (lcU q) ρ * evalM (lcU p) ρ * x ^ (p.length - q.length) * evalU q ρ x := by
  set a := evalM (lcU p) ρ
  set b := evalM (lcU q) ρ
  set sh := p.length - q.length
  set np := p.length - 1
  set nq := q.length - 1
  have hp_eq : p.length = np + 1 := by omega
  have hq_eq : q.length = nq + 1 := by omega
  have hlen : (premStep p q).length = np := length_premStep p q
  unfold evalU
  rw [hlen]
  have hstep_sum :
      ∑ i ∈ Finset.range np, evalM ((premStep p q).getD i []) ρ * x ^ i =
      ∑ i ∈ Finset.range np,
        (b ^ 2 * evalM (p.getD i []) ρ * x ^ i -
         (if i < sh then 0 else b * a * evalM (q.getD (i - sh) []) ρ * x ^ i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hget : (premStep p q).getD i [] =
        addM (mulM (mulM (lcU q) (lcU q)) (p.getD i []))
          (negM (if i < sh then [] else mulM (mulM (lcU q) (lcU p)) (q.getD (i - sh) []))) := by
      rw [premStep, List.getD_eq_getElem _ _ (by simp [hi, np])]
      simp [hi, np, sh]
    rw [hget, evalM_add, evalM_mul, evalM_mul, evalM_neg]
    split_ifs
    · simp only [evalM_nil]; dsimp only [b]; ring
    · rw [evalM_mul, evalM_mul]; dsimp only [a, b]; ring
  rw [hstep_sum, Finset.sum_sub_distrib]
  have hsum_p :
      ∑ i ∈ Finset.range np, b ^ 2 * evalM (p.getD i []) ρ * x ^ i =
      b ^ 2 * (∑ i ∈ Finset.range p.length, evalM (p.getD i []) ρ * x ^ i) -
        b ^ 2 * a * x ^ np := by
    have hsp : ∑ i ∈ Finset.range p.length, evalM (p.getD i []) ρ * x ^ i =
        (∑ i ∈ Finset.range np, evalM (p.getD i []) ρ * x ^ i) + a * x ^ np := by
      rw [hp_eq, Finset.sum_range_succ]; rfl
    rw [hsp]
    have h1 : ∑ i ∈ Finset.range np, b ^ 2 * evalM (p.getD i []) ρ * x ^ i =
        b ^ 2 * ∑ i ∈ Finset.range np, evalM (p.getD i []) ρ * x ^ i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [h1]; ring
  have hsum_q :
      ∑ i ∈ Finset.range np,
        (if i < sh then (0 : ℝ) else b * a * evalM (q.getD (i - sh) []) ρ * x ^ i) =
      b * a * x ^ sh * (∑ j ∈ Finset.range q.length, evalM (q.getD j []) ρ * x ^ j) -
        b ^ 2 * a * x ^ np := by
    have hshift : np = sh + nq := by omega
    rw [hshift, Finset.sum_range_add]
    have hleft : ∑ i ∈ Finset.range sh,
        (if i < sh then (0 : ℝ) else b * a * evalM (q.getD (i - sh) []) ρ * x ^ i) = 0 := by
      apply Finset.sum_eq_zero; intro i hi; rw [if_pos (Finset.mem_range.mp hi)]
    rw [hleft, zero_add]
    have hright : ∑ j ∈ Finset.range nq,
        (if sh + j < sh then (0 : ℝ)
         else b * a * evalM (q.getD (sh + j - sh) []) ρ * x ^ (sh + j)) =
        b * a * x ^ sh * ∑ j ∈ Finset.range nq, evalM (q.getD j []) ρ * x ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [if_neg (by omega), Nat.add_sub_cancel_left, pow_add]; ring
    rw [hright]
    have hsq : ∑ j ∈ Finset.range q.length, evalM (q.getD j []) ρ * x ^ j =
        (∑ j ∈ Finset.range nq, evalM (q.getD j []) ρ * x ^ j) + b * x ^ nq := by
      rw [hq_eq, Finset.sum_range_succ]; rfl
    rw [hsq]
    calc b * a * x ^ sh * ∑ j ∈ Finset.range nq, evalM (q.getD j []) ρ * x ^ j
        = b * a * x ^ sh * ((∑ j ∈ Finset.range nq, evalM (q.getD j []) ρ * x ^ j) + b * x ^ nq) -
          b ^ 2 * a * (x ^ sh * x ^ nq) := by ring
      _ = b * a * x ^ sh * ((∑ j ∈ Finset.range nq, evalM (q.getD j []) ρ * x ^ j) + b * x ^ nq) -
          b ^ 2 * a * x ^ (sh + nq) := by rw [← pow_add]
  rw [hsum_p, hsum_q]; ring
lemma evalU_prem2_root {p q : UPoly} (hq : 2 ≤ q.length) (hpq : q.length ≤ p.length)
    {ρ : ℕ → ℝ} (hlq : evalM (lcU q) ρ ≠ 0) {r : ℝ} (hr : evalU q ρ r = 0) :
    realSign (evalU (prem2 p q) ρ r) = realSign (evalU p ρ r) := by
  unfold prem2
  have key : ∀ (k : ℕ) (u : UPoly), q.length ≤ u.length - k + 1 →
      realSign (evalU ((fun w => premStep w q)^[k] u) ρ r) = realSign (evalU u ρ r) := by
    intro k
    induction k with
    | zero => intro u _; rfl
    | succ k ih =>
      intro u hu
      have hlen_k : ((fun w => premStep w q)^[k] u).length = u.length - k := by
        have hlen : ∀ (m : ℕ) (w : UPoly), m ≤ w.length →
            ((fun z => premStep z q)^[m] w).length = w.length - m := by
          intro m; induction m with
          | zero => intro w _; simp
          | succ m ihm =>
            intro w hw; rw [Function.iterate_succ_apply', length_premStep, ihm w (by omega)]; omega
        exact hlen k u (by omega)
      rw [Function.iterate_succ_apply',
        evalU_premStep (by omega) (by rw [hlen_k]; omega) ρ r, hr, mul_zero, sub_zero,
        realSign_mul_pos (sq_pos_of_ne_zero hlq)]
      exact ih u (by omega)
  exact key (p.length - q.length + 1) p (by omega)
lemma evalU_sign_atTop {u : UPoly} (hu : 2 ≤ u.length) {ρ : ℕ → ℝ}
    (hlc : evalM (lcU u) ρ ≠ 0) :
    ∃ M : ℝ, ∀ x : ℝ, M < x → realSign (evalU u ρ x) = realSign (evalM (lcU u) ρ) := by
  set d := u.length - 1
  have hd : 1 ≤ d := by omega
  set c := evalM (lcU u) ρ
  set B := ∑ i ∈ Finset.range d, |evalM (u.getD i []) ρ|
  refine ⟨max 1 (B / |c| + 1), fun x hx => ?_⟩
  have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hxB : B / |c| + 1 < x := lt_of_le_of_lt (le_max_right _ _) hx
  have hc_pos : 0 < |c| := abs_pos.mpr hlc
  have hdom : |∑ i ∈ Finset.range d, evalM (u.getD i []) ρ * x ^ i| < |c * x ^ d| := by
    calc |∑ i ∈ Finset.range d, evalM (u.getD i []) ρ * x ^ i|
        ≤ ∑ i ∈ Finset.range d, |evalM (u.getD i []) ρ * x ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range d, |evalM (u.getD i []) ρ| * x ^ (d - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul, abs_pow, abs_of_pos hx0]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (le_of_lt hx1) (by rw [Finset.mem_range] at hi; omega))
            (abs_nonneg _)
      _ = B * x ^ (d - 1) := by rw [← Finset.sum_mul]
      _ < |c| * x * x ^ (d - 1) := by
          have hBx : B < |c| * x := by
            have : B / |c| < x := by linarith
            exact (div_lt_iff₀ hc_pos).mp this |> fun h => by linarith
          exact mul_lt_mul_of_pos_right hBx (pow_pos hx0 _)
      _ = |c * x ^ d| := by
          rw [abs_mul, abs_pow, abs_of_pos hx0, mul_assoc, ← pow_succ']
          congr 2; omega
  have hsplit : evalU u ρ x =
      (∑ i ∈ Finset.range d, evalM (u.getD i []) ρ * x ^ i) + c * x ^ d := by
    unfold evalU
    have hlen : u.length = d + 1 := by omega
    rw [hlen, Finset.sum_range_succ]; rfl
  rw [hsplit]
  set rest := ∑ i ∈ Finset.range d, evalM (u.getD i []) ρ * x ^ i
  rcases lt_or_gt_of_ne hlc with hcn | hcp
  · have hlead : c * x ^ d < 0 := mul_neg_of_neg_of_pos hcn (pow_pos hx0 _)
    rw [abs_of_neg hlead] at hdom
    have htot : rest + c * x ^ d < 0 := by linarith [le_abs_self rest]
    rw [(realSign_eq_two_iff _).2 htot, (realSign_eq_two_iff _).2 hcn]
  · have hlead : 0 < c * x ^ d := mul_pos hcp (pow_pos hx0 _)
    rw [abs_of_pos hlead] at hdom
    have htot : 0 < rest + c * x ^ d := by linarith [neg_abs_le rest]
    rw [(realSign_eq_one_iff _).2 htot, (realSign_eq_one_iff _).2 hcp]
def negInfSign (len s : ℕ) : ℕ :=
  if (len - 1) % 2 = 0 then s else negSign s
lemma primrec_negInfSign : Primrec₂ negInfSign :=
  (Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_sub.comp fst (const 1))
      (const 2)) (const 0))
    snd (primrec_negSign.comp snd)).to₂
lemma evalU_sign_atBot {u : UPoly} (hu : 2 ≤ u.length) {ρ : ℕ → ℝ}
    (hlc : evalM (lcU u) ρ ≠ 0) :
    ∃ M : ℝ, ∀ x : ℝ, x < -M →
      realSign (evalU u ρ x) = negInfSign u.length (realSign (evalM (lcU u) ρ)) := by
  set d := u.length - 1
  have hd : 1 ≤ d := by omega
  set c := evalM (lcU u) ρ
  set B := ∑ i ∈ Finset.range d, |evalM (u.getD i []) ρ|
  refine ⟨max 1 (B / |c| + 1), fun x hx => ?_⟩
  set y := -x
  have hy : max 1 (B / |c| + 1) < y := by linarith
  have hy1 : 1 < y := lt_of_le_of_lt (le_max_left _ _) hy
  have hy0 : 0 < y := by linarith
  have hc_pos : 0 < |c| := abs_pos.mpr hlc
  have hdom : |∑ i ∈ Finset.range d, evalM (u.getD i []) ρ * x ^ i| < |c * x ^ d| := by
    calc |∑ i ∈ Finset.range d, evalM (u.getD i []) ρ * x ^ i|
        ≤ ∑ i ∈ Finset.range d, |evalM (u.getD i []) ρ * x ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range d, |evalM (u.getD i []) ρ| * y ^ (d - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul, abs_pow, show |x| = y from abs_of_neg (by linarith)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (le_of_lt hy1) (by rw [Finset.mem_range] at hi; omega))
            (abs_nonneg _)
      _ = B * y ^ (d - 1) := by rw [← Finset.sum_mul]
      _ < |c| * y * y ^ (d - 1) := by
          have hBy : B < |c| * y := by
            have : B / |c| < y := by linarith [le_max_right (1 : ℝ) (B / |c| + 1)]
            exact (div_lt_iff₀ hc_pos).mp this |> fun h => by linarith
          exact mul_lt_mul_of_pos_right hBy (pow_pos hy0 _)
      _ = |c * x ^ d| := by
          rw [abs_mul, abs_pow, show |x| = y from abs_of_neg (by linarith), mul_assoc, ← pow_succ']
          congr 2; omega
  have hsplit : evalU u ρ x =
      (∑ i ∈ Finset.range d, evalM (u.getD i []) ρ * x ^ i) + c * x ^ d := by
    unfold evalU
    have hlen : u.length = d + 1 := by omega
    rw [hlen, Finset.sum_range_succ]; rfl
  rw [hsplit]
  set rest := ∑ i ∈ Finset.range d, evalM (u.getD i []) ρ * x ^ i
  have hx_pow : x ^ d = (-1 : ℝ) ^ d * y ^ d := by
    rw [← mul_pow]; congr 1; simp [y]
  unfold negInfSign
  by_cases hev : d % 2 = 0
  · rw [if_pos hev]
    have hneg1 : (-1 : ℝ) ^ d = 1 := Even.neg_one_pow (Nat.even_iff.mpr hev)
    have hxd_pos : 0 < x ^ d := by rw [hx_pow, hneg1, one_mul]; exact pow_pos hy0 _
    rcases lt_or_gt_of_ne hlc with hcn | hcp
    · have hlead : c * x ^ d < 0 := mul_neg_of_neg_of_pos hcn hxd_pos
      rw [abs_of_neg hlead] at hdom
      rw [(realSign_eq_two_iff _).2 (by linarith [le_abs_self rest]), (realSign_eq_two_iff _).2 hcn]
    · have hlead : 0 < c * x ^ d := mul_pos hcp hxd_pos
      rw [abs_of_pos hlead] at hdom
      rw [(realSign_eq_one_iff _).2 (by linarith [neg_abs_le rest]), (realSign_eq_one_iff _).2 hcp]
  · rw [if_neg hev]
    have hodd : Odd d := Nat.odd_iff.mpr (by omega)
    have hneg1 : (-1 : ℝ) ^ d = -1 := Odd.neg_one_pow hodd
    have hxd_neg : x ^ d < 0 := by rw [hx_pow, hneg1, neg_one_mul]; linarith [pow_pos hy0 d]
    rcases lt_or_gt_of_ne hlc with hcn | hcp
    · have hlead : 0 < c * x ^ d := mul_pos_of_neg_of_neg hcn hxd_neg
      rw [abs_of_pos hlead] at hdom
      rw [(realSign_eq_one_iff _).2 (by linarith [neg_abs_le rest]), (realSign_eq_two_iff _).2 hcn]
      rfl
    · have hlead : c * x ^ d < 0 := mul_neg_of_pos_of_neg hcp hxd_neg
      rw [abs_of_neg hlead] at hdom
      rw [(realSign_eq_two_iff _).2 (by linarith [le_abs_self rest]), (realSign_eq_one_iff _).2 hcp]
      rfl
/- Monotonicity and Root Uniqueness on Open Intervals -/
lemma evalU_strictMono_or_strictAnti {u : UPoly} {ρ : ℕ → ℝ} {I : Set ℝ}
    (hconv : Convex ℝ I) (hnd : ∀ x ∈ I, evalU (derivU u) ρ x ≠ 0) :
    StrictMonoOn (fun x => evalU u ρ x) I ∨ StrictAntiOn (fun x => evalU u ρ x) I := by
  have hcont : ContinuousOn (fun x => evalU (derivU u) ρ x) I :=
    (continuous_evalU (derivU u) ρ).continuousOn
  by_cases hpos : ∃ x₀ ∈ I, 0 < evalU (derivU u) ρ x₀
  · left
    obtain ⟨x₀, hx₀, hpx₀⟩ := hpos
    have hall : ∀ x ∈ I, 0 < evalU (derivU u) ρ x := by
      intro x hx
      by_contra hle
      push Not at hle
      have hlt : evalU (derivU u) ρ x < 0 := lt_of_le_of_ne hle (hnd x hx)
      have h0 : (0 : ℝ) ∈ (fun t => evalU (derivU u) ρ t) '' I :=
        hconv.isPreconnected.image _ hcont |>.Icc_subset
          ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩ ⟨le_of_lt hlt, le_of_lt hpx₀⟩
      obtain ⟨c, hcI, hc0⟩ := h0
      exact hnd c hcI hc0
    exact strictMonoOn_of_deriv_pos hconv (continuous_evalU u ρ).continuousOn
      (fun x hx => by
        rw [(hasDerivAt_evalU u ρ x).deriv]
        exact hall x (interior_subset hx))
  · right
    push Not at hpos
    have hall : ∀ x ∈ I, evalU (derivU u) ρ x < 0 := fun x hx =>
      lt_of_le_of_ne (hpos x hx) (hnd x hx)
    exact strictAntiOn_of_deriv_neg hconv (continuous_evalU u ρ).continuousOn
      (fun x hx => by
        rw [(hasDerivAt_evalU u ρ x).deriv]
        exact hall x (interior_subset hx))
lemma evalU_deriv_ne_zero_of_lc_ne_zero {u : UPoly} (hu : 2 ≤ u.length)
    {ρ : ℕ → ℝ} (hlc : evalM (lcU u) ρ ≠ 0) :
    ∃ x : ℝ, evalU (derivU u) ρ x ≠ 0 := by
  by_contra hall
  push Not at hall
  set P : Polynomial ℝ := ∑ i ∈ Finset.range (u.length - 1),
      Polynomial.C (evalM ((derivU u).getD i []) ρ) * Polynomial.X ^ i
  have hpoly : ∀ x : ℝ, P.eval x = 0 := by
    intro x
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    simpa [evalU, length_derivU] using hall x
  have hP0 : P = 0 := Polynomial.funext fun x => by rw [hpoly x, Polynomial.eval_zero]
  have hcoeff := congrArg (fun Q : Polynomial ℝ => Q.coeff (u.length - 2)) hP0
  simp only [Polynomial.coeff_zero, P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow] at hcoeff
  rw [Finset.sum_eq_single (u.length - 2)] at hcoeff
  · simp only [↓reduceIte, mul_one] at hcoeff
    have hidx : u.length - 2 < u.length - 1 := by omega
    have hget : (derivU u).getD (u.length - 2) [] =
        scaleNatM (u.length - 1) (u.getD (u.length - 1) []) := by
      rw [derivU, List.getD_eq_getElem _ _ (by simp [hidx])]
      simp [hidx, show u.length - 2 + 1 = u.length - 1 by omega]
    rw [hget, evalM_scaleNat] at hcoeff
    have hne : ((u.length - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_ne_zero hne hlc) hcoeff
  · intro i _ hi; simp [hi.symm]
  · intro h; simp at h; omega
/- Section 2: Cohen-Hormander Closure and Sign Table Lifting -/
def maxLen (L : List UPoly) : ℕ :=
  L.foldl (fun acc u => max acc u.length) 0
lemma primrec_maxLen : Primrec maxLen :=
  Primrec.list_foldl Primrec.id (const 0)
    (Primrec.nat_max.comp (fst.comp snd)
      (Primrec.list_length.comp (snd.comp snd))).to₂
def closeStep (k : ℕ) (CL : List UPoly) : List UPoly :=
  let Ck := CL.filter (fun u => u.length == k)
  let Cgt := CL.filter (fun u => decide (k < u.length))
  let added1 := Ck.flatMap (fun p => [ [lcU p], redU p, derivU p ])
  let added2 := Ck.flatMap (fun p => Ck.map (fun q => prem2 p q))
  let added3 := Cgt.flatMap (fun p => Ck.map (fun q => prem2 p q))
  CL ++ added1 ++ added2 ++ added3
lemma primrec_closeStep : Primrec₂ closeStep := by
  unfold closeStep
  have hCk : Primrec fun x : ℕ × List UPoly => x.2.filter (fun u => u.length == x.1) :=
    primrec_list_filter snd
      (Primrec.beq.comp (Primrec.list_length.comp snd)
        (fst.comp fst)).to₂
  have hCgt : Primrec fun x : ℕ × List UPoly => x.2.filter (fun u => decide (x.1 < u.length)) :=
    primrec_list_filter snd
      ((Primrec.nat_lt.comp (fst.comp fst)
        (Primrec.list_length.comp snd)).decide).to₂
  have h1fn : Primrec₂ fun (_ : ℕ × List UPoly) (p : UPoly) => [ [lcU p], redU p, derivU p ] :=
    (Primrec.list_cons.comp
      (Primrec.list_cons.comp (primrec_lcU.comp snd) (const ([] : UPoly)))
      (Primrec.list_cons.comp (primrec_redU.comp snd)
        (Primrec.list_cons.comp (primrec_derivU.comp snd) (const [])))).to₂
  have hadded1 : Primrec fun x : ℕ × List UPoly =>
      (x.2.filter (fun u => u.length == x.1)).flatMap (fun p => [ [lcU p], redU p, derivU p ]) :=
    Primrec.list_flatMap hCk h1fn
  have hpremMap : Primrec₂ (fun (a : (ℕ × List UPoly) × UPoly) (q : UPoly) => prem2 a.2 q) :=
    (primrec_prem2.comp (snd.comp fst) snd).to₂
  have hadded2 : Primrec fun x : ℕ × List UPoly =>
      (x.2.filter (fun u => u.length == x.1)).flatMap
        (fun p => (x.2.filter (fun u => u.length == x.1)).map (fun q => prem2 p q)) :=
    Primrec.list_flatMap hCk (Primrec.list_map (hCk.comp fst) hpremMap).to₂
  have hadded3 : Primrec fun x : ℕ × List UPoly =>
      (x.2.filter (fun u => decide (x.1 < u.length))).flatMap
        (fun p => (x.2.filter (fun u => u.length == x.1)).map (fun q => prem2 p q)) :=
    Primrec.list_flatMap hCgt (Primrec.list_map (hCk.comp fst) hpremMap).to₂
  exact (Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp snd hadded1) hadded2) hadded3).to₂
def closeUPolys (L : List UPoly) : List UPoly :=
  let D := maxLen L
  D.rec (motive := fun _ => List UPoly) L (fun m acc =>
    if 2 ≤ D - m then closeStep (D - m) acc else acc)
lemma primrec_closeUPolys : Primrec closeUPolys := by
  unfold closeUPolys
  have hstep : Primrec₂ fun (L : List UPoly) (ma : ℕ × List UPoly) =>
      if 2 ≤ maxLen L - ma.1 then closeStep (maxLen L - ma.1) ma.2 else ma.2 :=
    (Primrec.ite
      (Primrec.nat_le.comp (const 2)
        (Primrec.nat_sub.comp (primrec_maxLen.comp fst) (fst.comp snd)))
      (primrec_closeStep.comp
        (Primrec.nat_sub.comp (primrec_maxLen.comp fst) (fst.comp snd))
        (snd.comp snd))
      (snd.comp snd)).to₂
  exact Primrec.nat_rec' primrec_maxLen Primrec.id hstep
def oppSign (a b : ℕ) : Bool :=
  (a == 1 && b == 2) || (a == 2 && b == 1)
lemma primrec_oppSign : Primrec₂ oppSign := by
  unfold oppSign
  exact (primrec_bool_or.comp
    (primrec_bool_and.comp (Primrec.beq.comp fst (const 1))
      (Primrec.beq.comp snd (const 2)))
    (primrec_bool_and.comp (Primrec.beq.comp fst (const 2))
      (Primrec.beq.comp snd (const 1)))).to₂
/- Lifting helpers packed cleanly over `Ctx := (List UPoly × ℕ) × List (List ℕ)` -/
abbrev LiftCtx := (List UPoly × ℕ) × List (List ℕ)
def ctxLprev (c : LiftCtx) : List UPoly := c.1.1.filter (fun u => decide (u.length < c.1.2))
def ctxLcurr (c : LiftCtx) : List UPoly := c.1.1.filter (fun u => decide (u.length ≤ c.1.2))
def ctxRow0 (c : LiftCtx) : List ℕ := c.2.getD 0 []
def ctxNumRoots (c : LiftCtx) : ℕ := c.2.length / 2
def lookupPrev (c : LiftCtx) (row : List ℕ) (u : UPoly) : ℕ :=
  row.getD ((ctxLprev c).findIdx (fun w => decide (w = u))) 0
def witnessRoot (c : LiftCtx) (j : ℕ) : UPoly :=
  let rRow := c.2.getD (2 * j + 1) []
  let row0 := ctxRow0 c
  ((ctxLprev c).filter (fun q =>
    decide (2 ≤ q.length) && (lookupPrev c row0 [lcU q] != 0) &&
      (lookupPrev c rRow q == 0))).headD []
def signAtRoot (c : LiftCtx) (j : ℕ) (p : UPoly) : ℕ :=
  let rRow := c.2.getD (2 * j + 1) []
  if p.length < c.1.2 then lookupPrev c rRow p
  else if lookupPrev c (ctxRow0 c) [lcU p] = 0 then lookupPrev c rRow (redU p)
  else lookupPrev c rRow (prem2 p (witnessRoot c j))
def rootRowNew (c : LiftCtx) (j : ℕ) : List ℕ :=
  (ctxLcurr c).map (signAtRoot c j)
def sL (c : LiftCtx) (j : ℕ) (p : UPoly) : ℕ :=
  if j = 0 then negInfSign c.1.2 (lookupPrev c (ctxRow0 c) [lcU p])
  else signAtRoot c (j - 1) p
def sR (c : LiftCtx) (j : ℕ) (p : UPoly) : ℕ :=
  if j = ctxNumRoots c then lookupPrev c (ctxRow0 c) [lcU p]
  else signAtRoot c j p
def isActive (c : LiftCtx) (j : ℕ) (p : UPoly) : Bool :=
  (p.length == c.1.2) && (lookupPrev c (ctxRow0 c) [lcU p] != 0) &&
    oppSign (sL c j p) (sR c j p)
def activeList (c : LiftCtx) (j : ℕ) : List UPoly :=
  (ctxLcurr c).filter (isActive c j)
def ltRoot (c : LiftCtx) (j : ℕ) (p₁ p₂ : UPoly) : Bool :=
  lookupPrev c (c.2.getD (2 * j) []) (prem2 p₁ p₂) == sR c j p₁
def rootRank (c : LiftCtx) (j : ℕ) (p : UPoly) : ℕ :=
  ((activeList c j).filter (fun q => ltRoot c j q p)).length
def activeRanks (c : LiftCtx) (j : ℕ) : List ℕ :=
  let act := activeList c j
  (List.range act.length).filter (fun r => act.any (fun p => rootRank c j p == r))
def signOnSubInt (c : LiftCtx) (j u : ℕ) (p : UPoly) : ℕ :=
  let iRow := c.2.getD (2 * j) []
  if p.length < c.1.2 then lookupPrev c iRow p
  else if lookupPrev c (ctxRow0 c) [lcU p] = 0 then lookupPrev c iRow (redU p)
  else if !(oppSign (sL c j p) (sR c j p)) then
    if sL c j p != 0 then sL c j p else sR c j p
  else if u = 0 then sL c j p
  else if rootRank c j p ≤ (activeRanks c j).getD (u - 1) 0 then sR c j p
  else sL c j p
def signAtNewRoot (c : LiftCtx) (j u : ℕ) (p : UPoly) : ℕ :=
  let iRow := c.2.getD (2 * j) []
  if p.length < c.1.2 then lookupPrev c iRow p
  else if lookupPrev c (ctxRow0 c) [lcU p] = 0 then lookupPrev c iRow (redU p)
  else if !(oppSign (sL c j p) (sR c j p)) then
    if sL c j p != 0 then sL c j p else sR c j p
  else
    let rk := rootRank c j p
    let target := (activeRanks c j).getD u 0
    if rk < target then sR c j p else if rk = target then 0 else sL c j p
def expandInterval (c : LiftCtx) (j : ℕ) : List (List ℕ) :=
  let ranks := activeRanks c j
  (List.range ranks.length).flatMap (fun u =>
    [(ctxLcurr c).map (signOnSubInt c j u), (ctxLcurr c).map (signAtNewRoot c j u)]) ++
    [(ctxLcurr c).map (signOnSubInt c j ranks.length)]
def liftTable (CL : List UPoly) (k : ℕ) (M : List (List ℕ)) : List (List ℕ) :=
  let c : LiftCtx := ((CL, k), M)
  (List.range (ctxNumRoots c)).flatMap (fun j => expandInterval c j ++ [rootRowNew c j]) ++
    expandInterval c (ctxNumRoots c)
def buildSignTable (CL : List UPoly) (σ : List ℕ) : List (List ℕ) :=
  let D := maxLen CL
  (D - 1).rec (motive := fun _ => List (List ℕ)) [σ] (fun m acc => liftTable CL (m + 2) acc)
/- Primrec proofs for liftTable and buildSignTable -/
lemma primrec_ctxLprev : Primrec ctxLprev :=
  primrec_list_filter (fst.comp fst)
    ((Primrec.nat_lt.comp (Primrec.list_length.comp snd)
      (snd.comp (fst.comp fst))).decide).to₂
lemma primrec_ctxLcurr : Primrec ctxLcurr :=
  primrec_list_filter (fst.comp fst)
    ((Primrec.nat_le.comp (Primrec.list_length.comp snd)
      (snd.comp (fst.comp fst))).decide).to₂
lemma primrec_ctxRow0 : Primrec ctxRow0 :=
  (Primrec.list_getD ([] : List ℕ)).comp snd (const 0)
lemma primrec_ctxNumRoots : Primrec ctxNumRoots :=
  Primrec.nat_div.comp (Primrec.list_length.comp snd) (const 2)
lemma primrec_lookupPrev_gen {α : Type*} [Primcodable α]
    {fc : α → LiftCtx} {frow : α → List ℕ} {fu : α → UPoly}
    (hfc : Primrec fc) (hfrow : Primrec frow) (hfu : Primrec fu) :
    Primrec fun a => lookupPrev (fc a) (frow a) (fu a) := by
  unfold lookupPrev
  have hidx : Primrec fun a => (ctxLprev (fc a)).findIdx (fun w => decide (w = fu a)) :=
    Primrec.list_findIdx (primrec_ctxLprev.comp hfc)
      ((Primrec.eq.comp snd (hfu.comp fst)).decide).to₂
  exact (Primrec.list_getD 0).comp hfrow hidx
lemma primrec_witnessRoot_gen {α : Type*} [Primcodable α]
    {fc : α → LiftCtx} {fj : α → ℕ}
    (hfc : Primrec fc) (hfj : Primrec fj) :
    Primrec fun a => witnessRoot (fc a) (fj a) := by
  unfold witnessRoot
  have hrRow : Primrec fun a => (fc a).2.getD (2 * fj a + 1) [] :=
    (Primrec.list_getD ([] : List ℕ)).comp (snd.comp hfc)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (const 2) hfj) (const 1))
  have hlcSing : Primrec fun q : UPoly => [lcU q] :=
    Primrec.list_cons.comp primrec_lcU (const ([] : UPoly))
  have hp : Primrec₂ fun a (q : UPoly) =>
      decide (2 ≤ q.length) && (lookupPrev (fc a) (ctxRow0 (fc a)) [lcU q] != 0) &&
        (lookupPrev (fc a) ((fc a).2.getD (2 * fj a + 1) []) q == 0) :=
    (primrec_bool_and.comp
      (primrec_bool_and.comp
        ((Primrec.nat_le.comp (const 2) (Primrec.list_length.comp snd)).decide)
        (primrec_bne.comp
          (primrec_lookupPrev_gen (hfc.comp fst)
            (primrec_ctxRow0.comp (hfc.comp fst)) (hlcSing.comp snd))
          (const 0)))
      (Primrec.beq.comp
        (primrec_lookupPrev_gen (hfc.comp fst) (hrRow.comp fst) snd)
        (const 0))).to₂
  exact (primrec_list_headD ([] : UPoly)).comp
    (primrec_list_filter (primrec_ctxLprev.comp hfc) hp)
lemma primrec_signAtRoot_gen {α : Type*} [Primcodable α]
    {fc : α → LiftCtx} {fj : α → ℕ} {fp : α → UPoly}
    (hfc : Primrec fc) (hfj : Primrec fj) (hfp : Primrec fp) :
    Primrec fun a => signAtRoot (fc a) (fj a) (fp a) := by
  unfold signAtRoot
  have hrRow : Primrec fun a => (fc a).2.getD (2 * fj a + 1) [] :=
    (Primrec.list_getD ([] : List ℕ)).comp (snd.comp hfc)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (const 2) hfj) (const 1))
  have hlcSing : Primrec fun a => [lcU (fp a)] :=
    Primrec.list_cons.comp (primrec_lcU.comp hfp) (const ([] : UPoly))
  exact Primrec.ite
    (Primrec.nat_lt.comp (Primrec.list_length.comp hfp)
      (snd.comp (fst.comp hfc)))
    (primrec_lookupPrev_gen hfc hrRow hfp)
    (Primrec.ite
      (Primrec.eq.comp (primrec_lookupPrev_gen hfc (primrec_ctxRow0.comp hfc) hlcSing)
        (const 0))
      (primrec_lookupPrev_gen hfc hrRow (primrec_redU.comp hfp))
      (primrec_lookupPrev_gen hfc hrRow (primrec_prem2.comp hfp (primrec_witnessRoot_gen hfc hfj))))
lemma primrec_rootRowNew_gen {α : Type*} [Primcodable α]
    {fc : α → LiftCtx} {fj : α → ℕ}
    (hfc : Primrec fc) (hfj : Primrec fj) :
    Primrec fun a => rootRowNew (fc a) (fj a) :=
  Primrec.list_map (primrec_ctxLcurr.comp hfc)
    (primrec_signAtRoot_gen (hfc.comp fst) (hfj.comp fst) snd).to₂
lemma primrec_sL_gen {α : Type*} [Primcodable α]
    {fc : α → LiftCtx} {fj : α → ℕ} {fp : α → UPoly}
    (hfc : Primrec fc) (hfj : Primrec fj) (hfp : Primrec fp) :
    Primrec fun a => sL (fc a) (fj a) (fp a) := by
  unfold sL
  have hlcSing : Primrec fun a => [lcU (fp a)] :=
    Primrec.list_cons.comp (primrec_lcU.comp hfp) (const ([] : UPoly))
  exact Primrec.ite
    (Primrec.eq.comp hfj (const 0))
    (primrec_negInfSign.comp
      (snd.comp (fst.comp hfc))
      (primrec_lookupPrev_gen hfc (primrec_ctxRow0.comp hfc) hlcSing))
    (primrec_signAtRoot_gen hfc (Primrec.nat_sub.comp hfj (const 1)) hfp)
lemma primrec_sR_gen {α : Type*} [Primcodable α]
    {fc : α → LiftCtx} {fj : α → ℕ} {fp : α → UPoly}
    (hfc : Primrec fc) (hfj : Primrec fj) (hfp : Primrec fp) :
    Primrec fun a => sR (fc a) (fj a) (fp a) := by
  unfold sR
  have hlcSing : Primrec fun a => [lcU (fp a)] :=
    Primrec.list_cons.comp (primrec_lcU.comp hfp) (const ([] : UPoly))
  exact Primrec.ite
    (Primrec.eq.comp hfj (primrec_ctxNumRoots.comp hfc))
    (primrec_lookupPrev_gen hfc (primrec_ctxRow0.comp hfc) hlcSing)
    (primrec_signAtRoot_gen hfc hfj hfp)
lemma primrec_isActive_gen {α : Type*} [Primcodable α]
    {fc : α → LiftCtx} {fj : α → ℕ} {fp : α → UPoly}
    (hfc : Primrec fc) (hfj : Primrec fj) (hfp : Primrec fp) :
    Primrec fun a => isActive (fc a) (fj a) (fp a) := by
  unfold isActive
  have hlcSing : Primrec fun a => [lcU (fp a)] :=
    Primrec.list_cons.comp (primrec_lcU.comp hfp) (const ([] : UPoly))
  exact primrec_bool_and.comp
    (primrec_bool_and.comp
      (Primrec.beq.comp (Primrec.list_length.comp hfp)
        (snd.comp (fst.comp hfc)))
      (primrec_bne.comp (primrec_lookupPrev_gen hfc (primrec_ctxRow0.comp hfc) hlcSing)
        (const 0)))
    (primrec_oppSign.comp (primrec_sL_gen hfc hfj hfp) (primrec_sR_gen hfc hfj hfp))
lemma primrec_activeList_gen {α : Type*} [Primcodable α]
    {fc : α → LiftCtx} {fj : α → ℕ}
    (hfc : Primrec fc) (hfj : Primrec fj) :
    Primrec fun a => activeList (fc a) (fj a) :=
  primrec_list_filter (primrec_ctxLcurr.comp hfc)
    (primrec_isActive_gen (hfc.comp fst) (hfj.comp fst) snd).to₂
lemma primrec_ltRoot_gen {α : Type*} [Primcodable α]
    {fc : α → LiftCtx} {fj : α → ℕ} {fp₁ fp₂ : α → UPoly}
    (hfc : Primrec fc) (hfj : Primrec fj) (hfp₁ : Primrec fp₁) (hfp₂ : Primrec fp₂) :
    Primrec fun a => ltRoot (fc a) (fj a) (fp₁ a) (fp₂ a) := by
  unfold ltRoot
  have hiRow : Primrec fun a => (fc a).2.getD (2 * fj a) [] :=
    (Primrec.list_getD ([] : List ℕ)).comp (snd.comp hfc)
      (Primrec.nat_mul.comp (const 2) hfj)
  exact Primrec.beq.comp
    (primrec_lookupPrev_gen hfc hiRow (primrec_prem2.comp hfp₁ hfp₂))
    (primrec_sR_gen hfc hfj hfp₁)
lemma primrec_rootRank_gen {α : Type*} [Primcodable α]
    {fc : α → LiftCtx} {fj : α → ℕ} {fp : α → UPoly}
    (hfc : Primrec fc) (hfj : Primrec fj) (hfp : Primrec fp) :
    Primrec fun a => rootRank (fc a) (fj a) (fp a) := by
  unfold rootRank
  exact Primrec.list_length.comp
    (primrec_list_filter (primrec_activeList_gen hfc hfj)
      (primrec_ltRoot_gen (hfc.comp fst) (hfj.comp fst)
        snd (hfp.comp fst)).to₂)
lemma primrec_activeRanks_gen {α : Type*} [Primcodable α]
    {fc : α → LiftCtx} {fj : α → ℕ}
    (hfc : Primrec fc) (hfj : Primrec fj) :
    Primrec fun a => activeRanks (fc a) (fj a) := by
  unfold activeRanks
  have hact := primrec_activeList_gen hfc hfj
  have hany : Primrec₂ fun a (r : ℕ) =>
      (activeList (fc a) (fj a)).any (fun p => rootRank (fc a) (fj a) p == r) :=
    (primrec_list_any (hact.comp fst)
      (Primrec.beq.comp
        (primrec_rootRank_gen (hfc.comp (fst.comp fst))
          (hfj.comp (fst.comp fst)) snd)
        (snd.comp fst)).to₂).to₂
  exact primrec_list_filter (Primrec.list_range.comp (Primrec.list_length.comp hact)) hany
lemma primrec_signOnSubInt_gen {α : Type*} [Primcodable α]
    {fc : α → LiftCtx} {fj fu : α → ℕ} {fp : α → UPoly}
    (hfc : Primrec fc) (hfj : Primrec fj) (hfu : Primrec fu) (hfp : Primrec fp) :
    Primrec fun a => signOnSubInt (fc a) (fj a) (fu a) (fp a) := by
  unfold signOnSubInt
  have hiRow : Primrec fun a => (fc a).2.getD (2 * fj a) [] :=
    (Primrec.list_getD ([] : List ℕ)).comp (snd.comp hfc)
      (Primrec.nat_mul.comp (const 2) hfj)
  have hlcSing : Primrec fun a => [lcU (fp a)] :=
    Primrec.list_cons.comp (primrec_lcU.comp hfp) (const ([] : UPoly))
  have hsL := primrec_sL_gen hfc hfj hfp
  have hsR := primrec_sR_gen hfc hfj hfp
  have hopp := primrec_oppSign.comp hsL hsR
  have hbranch_nonopp := primrec_ite_bool (primrec_bne.comp hsL (const 0)) hsL hsR
  have hbranch_act := Primrec.ite (Primrec.eq.comp hfu (const 0)) hsL
    (Primrec.ite
      (Primrec.nat_le.comp (primrec_rootRank_gen hfc hfj hfp)
        ((Primrec.list_getD 0).comp (primrec_activeRanks_gen hfc hfj)
          (Primrec.nat_sub.comp hfu (const 1))))
      hsR hsL)
  have hbranch_lc := primrec_ite_bool (primrec_bool_not.comp hopp) hbranch_nonopp hbranch_act
  exact Primrec.ite
    (Primrec.nat_lt.comp (Primrec.list_length.comp hfp) (snd.comp (fst.comp hfc)))
    (primrec_lookupPrev_gen hfc hiRow hfp)
    (Primrec.ite
      (Primrec.eq.comp (primrec_lookupPrev_gen hfc (primrec_ctxRow0.comp hfc) hlcSing)
        (const 0))
      (primrec_lookupPrev_gen hfc hiRow (primrec_redU.comp hfp))
      hbranch_lc)
lemma primrec_signAtNewRoot_gen {α : Type*} [Primcodable α]
    {fc : α → LiftCtx} {fj fu : α → ℕ} {fp : α → UPoly}
    (hfc : Primrec fc) (hfj : Primrec fj) (hfu : Primrec fu) (hfp : Primrec fp) :
    Primrec fun a => signAtNewRoot (fc a) (fj a) (fu a) (fp a) := by
  unfold signAtNewRoot
  have hiRow : Primrec fun a => (fc a).2.getD (2 * fj a) [] :=
    (Primrec.list_getD ([] : List ℕ)).comp (snd.comp hfc)
      (Primrec.nat_mul.comp (const 2) hfj)
  have hlcSing : Primrec fun a => [lcU (fp a)] :=
    Primrec.list_cons.comp (primrec_lcU.comp hfp) (const ([] : UPoly))
  have hsL := primrec_sL_gen hfc hfj hfp
  have hsR := primrec_sR_gen hfc hfj hfp
  have hopp := primrec_oppSign.comp hsL hsR
  have hbranch_nonopp := primrec_ite_bool (primrec_bne.comp hsL (const 0)) hsL hsR
  have hrk := primrec_rootRank_gen hfc hfj hfp
  have htgt := (Primrec.list_getD 0).comp (primrec_activeRanks_gen hfc hfj) hfu
  have hbranch_act := Primrec.ite (Primrec.nat_lt.comp hrk htgt) hsR
    (Primrec.ite (Primrec.eq.comp hrk htgt) (const 0) hsL)
  have hbranch_lc := primrec_ite_bool (primrec_bool_not.comp hopp) hbranch_nonopp hbranch_act
  exact Primrec.ite
    (Primrec.nat_lt.comp (Primrec.list_length.comp hfp) (snd.comp (fst.comp hfc)))
    (primrec_lookupPrev_gen hfc hiRow hfp)
    (Primrec.ite
      (Primrec.eq.comp (primrec_lookupPrev_gen hfc (primrec_ctxRow0.comp hfc) hlcSing)
        (const 0))
      (primrec_lookupPrev_gen hfc hiRow (primrec_redU.comp hfp))
      hbranch_lc)
lemma primrec_expandInterval_gen {α : Type*} [Primcodable α]
    {fc : α → LiftCtx} {fj : α → ℕ}
    (hfc : Primrec fc) (hfj : Primrec fj) :
    Primrec fun a => expandInterval (fc a) (fj a) := by
  unfold expandInterval
  have hrlen : Primrec fun a => (activeRanks (fc a) (fj a)).length :=
    Primrec.list_length.comp (primrec_activeRanks_gen hfc hfj)
  have hsub : Primrec fun x : α × ℕ =>
      (ctxLcurr (fc x.1)).map (signOnSubInt (fc x.1) (fj x.1) x.2) :=
    Primrec.list_map (primrec_ctxLcurr.comp (hfc.comp fst))
      (primrec_signOnSubInt_gen (hfc.comp (fst.comp fst))
        (hfj.comp (fst.comp fst))
        (snd.comp fst) snd).to₂
  have hnr : Primrec fun x : α × ℕ =>
      (ctxLcurr (fc x.1)).map (signAtNewRoot (fc x.1) (fj x.1) x.2) :=
    Primrec.list_map (primrec_ctxLcurr.comp (hfc.comp fst))
      (primrec_signAtNewRoot_gen (hfc.comp (fst.comp fst))
        (hfj.comp (fst.comp fst))
        (snd.comp fst) snd).to₂
  have hpair : Primrec₂ fun a (u : ℕ) =>
      [(ctxLcurr (fc a)).map (signOnSubInt (fc a) (fj a) u),
       (ctxLcurr (fc a)).map (signAtNewRoot (fc a) (fj a) u)] :=
    (Primrec.list_cons.comp hsub (Primrec.list_cons.comp hnr (const []))).to₂
  exact Primrec.list_append.comp
    (Primrec.list_flatMap (Primrec.list_range.comp hrlen) hpair)
    (Primrec.list_cons.comp (hsub.comp (Primrec.pair Primrec.id hrlen))
      (const []))
lemma primrec_liftTable_gen {α : Type*} [Primcodable α]
    {fCL : α → List UPoly} {fk : α → ℕ} {fM : α → List (List ℕ)}
    (hfCL : Primrec fCL) (hfk : Primrec fk) (hfM : Primrec fM) :
    Primrec fun a => liftTable (fCL a) (fk a) (fM a) := by
  unfold liftTable
  have hfc : Primrec fun a => ((fCL a, fk a), fM a) :=
    Primrec.pair (Primrec.pair hfCL hfk) hfM
  have hmid : Primrec₂ fun a (j : ℕ) =>
      expandInterval ((fCL a, fk a), fM a) j ++ [rootRowNew ((fCL a, fk a), fM a) j] :=
    (Primrec.list_append.comp
      (primrec_expandInterval_gen (hfc.comp fst) snd)
      (Primrec.list_cons.comp (primrec_rootRowNew_gen (hfc.comp fst) snd)
        (const []))).to₂
  exact Primrec.list_append.comp
    (Primrec.list_flatMap (Primrec.list_range.comp (primrec_ctxNumRoots.comp hfc)) hmid)
    (primrec_expandInterval_gen hfc (primrec_ctxNumRoots.comp hfc))
lemma primrec_buildSignTable : Primrec₂ buildSignTable := by
  unfold buildSignTable
  have hstep : Primrec₂ fun (x : List UPoly × List ℕ) (ma : ℕ × List (List ℕ)) =>
      liftTable x.1 (ma.1 + 2) ma.2 :=
    (primrec_liftTable_gen (fst.comp fst)
      (Primrec.nat_add.comp (fst.comp snd) (const 2))
      (snd.comp snd)).to₂
  exact (Primrec.nat_rec'
    (Primrec.nat_sub.comp (primrec_maxLen.comp fst) (const 1))
    (Primrec.list_cons.comp snd (const []))
    hstep).to₂
/- Section 2B: Correctness of closeUPolys, liftTable, and buildSignTable -/
lemma le_maxLen {u : UPoly} {L : List UPoly} (hu : u ∈ L) : u.length ≤ maxLen L := by
  unfold maxLen
  have key : ∀ (l : List UPoly) (init : ℕ),
      init ≤ l.foldl (fun acc w => max acc w.length) init ∧
      ∀ w ∈ l, w.length ≤ l.foldl (fun acc w => max acc w.length) init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons a ls ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init a.length)
      refine ⟨le_trans (le_max_left _ _) h1, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact le_trans (le_max_right _ _) h1
      · exact h2 w hw'
  exact (key L 0).2 u hu
structure IsClosed (CL : List UPoly) : Prop where
  mem_lc : ∀ p ∈ CL, 2 ≤ p.length → [lcU p] ∈ CL
  mem_red : ∀ p ∈ CL, 2 ≤ p.length → redU p ∈ CL
  mem_deriv : ∀ p ∈ CL, 2 ≤ p.length → derivU p ∈ CL
  mem_prem2 : ∀ p ∈ CL, ∀ q ∈ CL, 2 ≤ q.length → q.length ≤ p.length → prem2 p q ∈ CL
lemma mem_closeStep_of_mem {k : ℕ} {CL : List UPoly} {u : UPoly} (hu : u ∈ CL) :
    u ∈ closeStep k CL := by
  unfold closeStep
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu))
lemma closeStep_new_lt {k : ℕ} (hk : 2 ≤ k) {CL : List UPoly} {u : UPoly}
    (hu : u ∈ closeStep k CL) (hnot : u ∉ CL) : u.length < k := by
  unfold closeStep at hu
  rcases List.mem_append.mp hu with h12 | h3
  · rcases List.mem_append.mp h12 with h01 | h2
    · rcases List.mem_append.mp h01 with h0 | h1
      · exact absurd h0 hnot
      · obtain ⟨p, hp, hu'⟩ := List.mem_flatMap.mp h1
        have hplen : p.length = k := beq_iff_eq.mp (List.mem_filter.mp hp).2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
        rcases hu' with rfl | rfl | rfl
        · simp; omega
        · rw [length_redU, hplen]; omega
        · rw [length_derivU, hplen]; omega
    · obtain ⟨p, hp, hu'⟩ := List.mem_flatMap.mp h2
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu'
      have hplen : p.length = k := beq_iff_eq.mp (List.mem_filter.mp hp).2
      have hqlen : q.length = k := beq_iff_eq.mp (List.mem_filter.mp hq).2
      rw [length_prem2 (by omega) (by omega)]; omega
  · obtain ⟨p, hp, hu'⟩ := List.mem_flatMap.mp h3
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu'
    have hplen : k < p.length := of_decide_eq_true (List.mem_filter.mp hp).2
    have hqlen : q.length = k := beq_iff_eq.mp (List.mem_filter.mp hq).2
    rw [length_prem2 (by omega) (by omega)]; omega
lemma indepOfU_closeStep {v k : ℕ} {CL : List UPoly} (h : ∀ u ∈ CL, IndepOfU v u) :
    ∀ u ∈ closeStep k CL, IndepOfU v u := by
  intro u hu
  unfold closeStep at hu
  rcases List.mem_append.mp hu with h12 | h3
  · rcases List.mem_append.mp h12 with h01 | h2
    · rcases List.mem_append.mp h01 with h0 | h1
      · exact h u h0
      · obtain ⟨p, hp, hu'⟩ := List.mem_flatMap.mp h1
        have hpCL : p ∈ CL := (List.mem_filter.mp hp).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
        rcases hu' with rfl | rfl | rfl
        · intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact indepOfU_lcU (h p hpCL)
        · exact indepOfU_redU (h p hpCL)
        · exact indepOfU_derivU (h p hpCL)
    · obtain ⟨p, hp, hu'⟩ := List.mem_flatMap.mp h2
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu'
      exact indepOfU_prem2 (h p (List.mem_filter.mp hp).1) (h q (List.mem_filter.mp hq).1)
  · obtain ⟨p, hp, hu'⟩ := List.mem_flatMap.mp h3
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu'
    exact indepOfU_prem2 (h p (List.mem_filter.mp hp).1) (h q (List.mem_filter.mp hq).1)
lemma closeUPolys_spec (v : ℕ) (L : List UPoly) :
    (∀ u ∈ L, u ∈ closeUPolys L) ∧
    (∀ u ∈ closeUPolys L, u.length ≤ maxLen L) ∧
    IsClosed (closeUPolys L) ∧
    ((∀ u ∈ L, IndepOfU v u) → ∀ u ∈ closeUPolys L, IndepOfU v u) := by
  set D := maxLen L
  let F : ℕ → List UPoly := fun n =>
    n.rec (motive := fun _ => List UPoly) L (fun m acc =>
      if 2 ≤ D - m then closeStep (D - m) acc else acc)
  have hF : ∀ n, n ≤ D →
      (∀ u ∈ L, u ∈ F n) ∧
      (∀ u ∈ F n, u.length ≤ D) ∧
      (∀ p ∈ F n, max 2 (D - n + 1) ≤ p.length →
        [lcU p] ∈ F n ∧ redU p ∈ F n ∧ derivU p ∈ F n) ∧
      (∀ p ∈ F n, ∀ q ∈ F n, max 2 (D - n + 1) ≤ q.length → q.length ≤ p.length →
        prem2 p q ∈ F n) ∧
      ((∀ u ∈ L, IndepOfU v u) → ∀ u ∈ F n, IndepOfU v u) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun _ h => h, fun u hu => le_maxLen hu, ?_, ?_, fun h => h⟩
      · intro p hp hge
        have hle : p.length ≤ D := le_maxLen hp
        omega
      · intro p _ q hq hge _
        have hle : q.length ≤ D := le_maxLen hq
        omega
    | succ n ih =>
      intro hn
      obtain ⟨hsub, hlen, h1, h2, hind⟩ := ih (by omega)
      have hFn : F (n + 1) = if 2 ≤ D - n then closeStep (D - n) (F n) else F n := rfl
      by_cases hk : 2 ≤ D - n
      · rw [hFn, if_pos hk]
        set k := D - n
        have hsub' : ∀ u ∈ F n, u ∈ closeStep k (F n) := fun u hu => mem_closeStep_of_mem hu
        have hlen' : ∀ u ∈ closeStep k (F n), u.length ≤ D := by
          intro u hu
          by_cases hu' : u ∈ F n
          · exact hlen u hu'
          · have hlt := closeStep_new_lt hk hu hu'
            omega
        have hge_old : ∀ u ∈ closeStep k (F n), k ≤ u.length → u ∈ F n := by
          intro u hu hge
          by_contra hnot
          have hlt := closeStep_new_lt hk hu hnot
          omega
        refine ⟨fun u hu => hsub' u (hsub u hu), hlen', ?_, ?_,
          fun hL => indepOfU_closeStep (hind hL)⟩
        · intro p hp hge
          have hp_old : p ∈ F n := hge_old p hp (by omega)
          by_cases hpk : p.length = k
          · have hpCk : p ∈ (F n).filter (fun u => u.length == k) :=
              List.mem_filter.mpr ⟨hp_old, beq_iff_eq.mpr hpk⟩
            unfold closeStep
            have hin1 : ∀ w ∈ [ [lcU p], redU p, derivU p ],
                w ∈ ((F n).filter (fun u => u.length == k)).flatMap
                  (fun p => [ [lcU p], redU p, derivU p ]) := fun w hw =>
              List.mem_flatMap.mpr ⟨p, hpCk, hw⟩
            refine ⟨?_, ?_, ?_⟩
            · exact List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ (hin1 _ (by simp))))
            · exact List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ (hin1 _ (by simp))))
            · exact List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ (hin1 _ (by simp))))
          · have hge' : max 2 (D - n + 1) ≤ p.length := by omega
            obtain ⟨ha, hb, hc⟩ := h1 p hp_old hge'
            exact ⟨hsub' _ ha, hsub' _ hb, hsub' _ hc⟩
        · intro p hp q hq hge hpq
          have hp_old : p ∈ F n := hge_old p hp (by omega)
          have hq_old : q ∈ F n := hge_old q hq (by omega)
          by_cases hqk : q.length = k
          · have hqCk : q ∈ (F n).filter (fun u => u.length == k) :=
              List.mem_filter.mpr ⟨hq_old, beq_iff_eq.mpr hqk⟩
            unfold closeStep
            by_cases hpk : p.length = k
            · have hpCk : p ∈ (F n).filter (fun u => u.length == k) :=
                List.mem_filter.mpr ⟨hp_old, beq_iff_eq.mpr hpk⟩
              exact List.mem_append_left _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨p, hpCk, List.mem_map.mpr ⟨q, hqCk, rfl⟩⟩))
            · have hpCgt : p ∈ (F n).filter (fun u => decide (k < u.length)) :=
                List.mem_filter.mpr ⟨hp_old, decide_eq_true (by omega)⟩
              exact List.mem_append_right _
                (List.mem_flatMap.mpr ⟨p, hpCgt, List.mem_map.mpr ⟨q, hqCk, rfl⟩⟩)
          · exact hsub' _ (h2 p hp_old q hq_old (by omega) hpq)
      · rw [hFn, if_neg hk]
        refine ⟨hsub, hlen, ?_, ?_, hind⟩
        · intro p hp hge
          exact h1 p hp (by omega)
        · intro p hp q hq hge hpq
          exact h2 p hp q hq (by omega) hpq
  obtain ⟨hsub, hlen, h1, h2, hind⟩ := hF D le_rfl
  refine ⟨hsub, hlen, ⟨?_, ?_, ?_, ?_⟩, hind⟩
  · intro p hp hge; exact (h1 p hp (by omega)).1
  · intro p hp hge; exact (h1 p hp (by omega)).2.1
  · intro p hp hge; exact (h1 p hp (by omega)).2.2
  · intro p hp q hq hge hpq; exact h2 p hp q hq (by omega) hpq
/- Sign Table Invariant -/
structure IsSignTable (L : List UPoly) (ρ : ℕ → ℝ) (roots : List ℝ) (M : List (List ℕ)) : Prop where
  roots_sorted : roots.Pairwise (· < ·)
  roots_complete : ∀ p ∈ L, (∃ x, evalU p ρ x ≠ 0) → ∀ x, evalU p ρ x = 0 → x ∈ roots
  roots_sound : ∀ r ∈ roots, ∃ p ∈ L, (∃ x, evalU p ρ x ≠ 0) ∧ evalU p ρ r = 0
  rows_len : M.length = 2 * roots.length + 1
  row_width : ∀ row ∈ M, row.length = L.length
  at_root : ∀ (j : ℕ) (hj : j < roots.length) (i : ℕ) (hi : i < L.length),
    (M.getD (2 * j + 1) []).getD i 0 = realSign (evalU (L[i]'hi) ρ (roots[j]'hj))
  on_interval : ∀ (j : ℕ) (hj : j ≤ roots.length) (x : ℝ),
    (∀ (h : 0 < j), roots[j - 1]'(by omega) < x) →
    (∀ (h : j < roots.length), x < roots[j]'h) →
    ∀ (i : ℕ) (hi : i < L.length),
      (M.getD (2 * j) []).getD i 0 = realSign (evalU (L[i]'hi) ρ x)
lemma pairwise_lt_getElem {rs : List ℝ} (hs : rs.Pairwise (· < ·))
    {i j : ℕ} (hi : i < rs.length) (hj : j < rs.length) (hij : i < j) :
    rs[i]'hi < rs[j]'hj :=
  (List.pairwise_iff_getElem.mp hs) i j hi hj hij
lemma pairwise_lt_iff {rs : List ℝ} (hs : rs.Pairwise (· < ·))
    {i j : ℕ} (hi : i < rs.length) (hj : j < rs.length) :
    rs[i]'hi < rs[j]'hj ↔ i < j := by
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hji
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (pairwise_lt_getElem hs hj hi hji)
  · exact pairwise_lt_getElem hs hi hj
lemma exists_in_interval (rs : List ℝ) (hs : rs.Pairwise (· < ·)) (j : ℕ) (hj : j ≤ rs.length) :
    ∃ x : ℝ, (∀ (h : 0 < j), rs[j - 1]'(by omega) < x) ∧
      (∀ (h : j < rs.length), x < rs[j]'h) := by
  by_cases h0 : j = 0
  · subst h0
    by_cases he : rs.length = 0
    · exact ⟨0, fun h => by omega, fun h => by omega⟩
    · refine ⟨rs[0]'(by omega) - 1, fun h => by omega, fun h => ?_⟩
      linarith
  · by_cases hend : j = rs.length
    · subst hend
      refine ⟨rs[rs.length - 1]'(by omega) + 1, fun h => ?_, fun h => by omega⟩
      linarith
    · have hlt : rs[j - 1]'(by omega) < rs[j]'(by omega) :=
        pairwise_lt_getElem hs (by omega) (by omega) (by omega)
      refine ⟨(rs[j - 1]'(by omega) + rs[j]'(by omega)) / 2, fun _ => ?_, fun _ => ?_⟩
      · linarith
      · linarith
lemma findIdx_eq_spec {α : Type*} [DecidableEq α] {L : List α} {a : α} (ha : a ∈ L) :
    L.findIdx (fun w => decide (w = a)) < L.length ∧
    L[L.findIdx (fun w => decide (w = a))]'(List.findIdx_lt_length.mpr ⟨a, ha, decide_eq_true rfl⟩) = a := by
  have hlt : L.findIdx (fun w => decide (w = a)) < L.length :=
    List.findIdx_lt_length.mpr ⟨a, ha, decide_eq_true rfl⟩
  have hsat := List.findIdx_getElem (w := hlt)
  exact ⟨hlt, of_decide_eq_true hsat⟩
lemma lookupPrev_at_root {c : LiftCtx} {ρ : ℕ → ℝ} {roots : List ℝ}
    (hM : IsSignTable (ctxLprev c) ρ roots c.2)
    {j : ℕ} (hj : j < roots.length) {u : UPoly} (hu : u ∈ ctxLprev c) :
    lookupPrev c (c.2.getD (2 * j + 1) []) u = realSign (evalU u ρ (roots[j]'hj)) := by
  unfold lookupPrev
  obtain ⟨hlt, heq⟩ := findIdx_eq_spec hu
  rw [hM.at_root j hj _ hlt, heq]
lemma lookupPrev_on_interval {c : LiftCtx} {ρ : ℕ → ℝ} {roots : List ℝ}
    (hM : IsSignTable (ctxLprev c) ρ roots c.2)
    {j : ℕ} (hj : j ≤ roots.length) {x : ℝ}
    (hxL : ∀ (h : 0 < j), roots[j - 1]'(by omega) < x)
    (hxR : ∀ (h : j < roots.length), x < roots[j]'h)
    {u : UPoly} (hu : u ∈ ctxLprev c) :
    lookupPrev c (c.2.getD (2 * j) []) u = realSign (evalU u ρ x) := by
  unfold lookupPrev
  obtain ⟨hlt, heq⟩ := findIdx_eq_spec hu
  rw [hM.on_interval j hj x hxL hxR _ hlt, heq]
lemma lookupPrev_row0_const {c : LiftCtx} {ρ : ℕ → ℝ} {roots : List ℝ}
    (hM : IsSignTable (ctxLprev c) ρ roots c.2)
    {mp : MPoly} (hmp : [mp] ∈ ctxLprev c) :
    lookupPrev c (ctxRow0 c) [mp] = realSign (evalM mp ρ) := by
  obtain ⟨x, hxL, hxR⟩ := exists_in_interval roots hM.roots_sorted 0 (Nat.zero_le _)
  have h := lookupPrev_on_interval hM (Nat.zero_le _) hxL hxR hmp
  simpa [ctxRow0, evalU] using h
lemma getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
    List.getElem_append_left hi, ← List.getD_eq_getElem _ _ hi]
lemma getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  by_cases h : i < (l₁ ++ l₂).length
  · rw [List.getD_eq_getElem _ _ h, List.getElem_append_right hi,
      ← List.getD_eq_getElem _ _ (by rw [List.length_append] at h; omega)]
  · rw [List.getD_eq_default _ _ (not_lt.mp h),
      List.getD_eq_default _ _ (by rw [List.length_append] at h; omega)]
lemma witnessRoot_spec {CL : List UPoly} {k : ℕ} {M : List (List ℕ)} {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j < roots.length) :
    witnessRoot ((CL, k), M) j ∈ ctxLprev ((CL, k), M) ∧
    2 ≤ (witnessRoot ((CL, k), M) j).length ∧
    evalM (lcU (witnessRoot ((CL, k), M) j)) ρ ≠ 0 ∧
    evalU (witnessRoot ((CL, k), M) j) ρ (roots[j]'hj) = 0 := by
  set c : LiftCtx := ((CL, k), M)
  have hck : c.1.2 = k := rfl
  have hfilt_ne : ((ctxLprev c).filter (fun q =>
      decide (2 ≤ q.length) && (lookupPrev c (ctxRow0 c) [lcU q] != 0) &&
        (lookupPrev c (c.2.getD (2 * j + 1) []) q == 0))) ≠ [] := by
    have hex : ∃ n, ∃ q ∈ ctxLprev c, q.length = n ∧ (∃ x, evalU q ρ x ≠ 0) ∧
        evalU q ρ (roots[j]'hj) = 0 := by
      obtain ⟨q, hq, hnz, hroot⟩ := hM.roots_sound (roots[j]'hj) (List.getElem_mem hj)
      exact ⟨q.length, q, hq, rfl, hnz, hroot⟩
    classical
    let n₀ := Nat.find hex
    obtain ⟨q, hq, hqlen, hnz, hroot⟩ := Nat.find_spec hex
    have hq2 : 2 ≤ q.length := by
      by_contra hlt
      push Not at hlt
      obtain ⟨x, hx⟩ := hnz
      have h1 : evalU q ρ x = evalM (q.getD 0 []) ρ := evalU_eq_const (by omega) ρ x
      have h2 : evalU q ρ (roots[j]'hj) = evalM (q.getD 0 []) ρ :=
        evalU_eq_const (by omega) ρ (roots[j]'hj)
      rw [h1, ← h2, hroot] at hx
      exact hx rfl
    have hqCL : q ∈ CL := (List.mem_filter.mp hq).1
    have hqlt : q.length < k := of_decide_eq_true (List.mem_filter.mp hq).2
    have hlc_ne : evalM (lcU q) ρ ≠ 0 := by
      intro hlc0
      have hredCL : redU q ∈ CL := hCL.mem_red q hqCL hq2
      have hred_prev : redU q ∈ ctxLprev c :=
        List.mem_filter.mpr ⟨hredCL, decide_eq_true (by rw [length_redU, hck]; omega)⟩
      have hred_eq : ∀ x, evalU (redU q) ρ x = evalU q ρ x :=
        evalU_redU_of_lc_zero (by omega) hlc0
      have hless : (redU q).length < n₀ := by rw [length_redU]; omega
      exact Nat.find_min hex hless ⟨redU q, hred_prev, rfl,
        by obtain ⟨x, hx⟩ := hnz; exact ⟨x, by rw [hred_eq]; exact hx⟩,
        by rw [hred_eq]; exact hroot⟩
    have hlc_prev : [lcU q] ∈ ctxLprev c :=
      List.mem_filter.mpr ⟨hCL.mem_lc q hqCL hq2, decide_eq_true (by simp [hck]; omega)⟩
    have hq_in : q ∈ (ctxLprev c).filter (fun q =>
        decide (2 ≤ q.length) && (lookupPrev c (ctxRow0 c) [lcU q] != 0) &&
          (lookupPrev c (c.2.getD (2 * j + 1) []) q == 0)) := by
      rw [List.mem_filter]
      refine ⟨hq, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
      refine ⟨⟨hq2, ?_⟩, ?_⟩
      · rw [lookupPrev_row0_const hM hlc_prev]
        intro h0; exact hlc_ne ((realSign_eq_zero_iff _).mp h0)
      · rw [lookupPrev_at_root hM hj hq, hroot, realSign_eq_zero_iff]
    exact List.ne_nil_of_mem hq_in
  unfold witnessRoot
  dsimp only
  set flist := (ctxLprev c).filter (fun q =>
      decide (2 ≤ q.length) && (lookupPrev c (ctxRow0 c) [lcU q] != 0) &&
        (lookupPrev c (c.2.getD (2 * j + 1) []) q == 0))
  have hmem : flist.headD [] ∈ flist := by
    cases hf : flist with
    | nil => exact absurd hf hfilt_ne
    | cons q rest => exact List.mem_cons_self ..
  obtain ⟨hqprev, hqpred⟩ := List.mem_filter.mp hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hqpred
  obtain ⟨⟨hq2, hlc_s⟩, hroot_s⟩ := hqpred
  have hqCL : flist.headD [] ∈ CL := (List.mem_filter.mp hqprev).1
  have hlc_prev : [lcU (flist.headD [])] ∈ ctxLprev c :=
    List.mem_filter.mpr ⟨hCL.mem_lc _ hqCL hq2, decide_eq_true (by simp [hck]; omega)⟩
  rw [lookupPrev_row0_const hM hlc_prev] at hlc_s
  rw [lookupPrev_at_root hM hj hqprev] at hroot_s
  exact ⟨hqprev, hq2, fun h => hlc_s ((realSign_eq_zero_iff _).mpr h),
    (realSign_eq_zero_iff _).mp hroot_s⟩
lemma signAtRoot_spec {CL : List UPoly} {k : ℕ} {M : List (List ℕ)} {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j < roots.length) {p : UPoly} (hp : p ∈ ctxLcurr ((CL, k), M)) :
    signAtRoot ((CL, k), M) j p = realSign (evalU p ρ (roots[j]'hj)) := by
  set c : LiftCtx := ((CL, k), M)
  have hck : c.1.2 = k := rfl
  have hpCL : p ∈ CL := (List.mem_filter.mp hp).1
  have hple : p.length ≤ k := of_decide_eq_true (List.mem_filter.mp hp).2
  unfold signAtRoot
  by_cases hlt : p.length < k
  · rw [if_pos hlt]
    have hp_prev : p ∈ ctxLprev c := List.mem_filter.mpr ⟨hpCL, decide_eq_true (by rw [hck]; exact hlt)⟩
    exact lookupPrev_at_root hM hj hp_prev
  · rw [if_neg hlt]
    have hpeq : p.length = k := by omega
    have hlc_prev : [lcU p] ∈ ctxLprev c :=
      List.mem_filter.mpr ⟨hCL.mem_lc p hpCL (by omega), decide_eq_true (by simp [hck]; omega)⟩
    rw [lookupPrev_row0_const hM hlc_prev]
    by_cases hlc0 : realSign (evalM (lcU p) ρ) = 0
    · rw [if_pos hlc0]
      have hred_prev : redU p ∈ ctxLprev c :=
        List.mem_filter.mpr ⟨hCL.mem_red p hpCL (by omega),
          decide_eq_true (by rw [length_redU, hck]; omega)⟩
      rw [lookupPrev_at_root hM hj hred_prev,
        evalU_redU_of_lc_zero (by omega) ((realSign_eq_zero_iff _).mp hlc0)]
    · rw [if_neg hlc0]
      obtain ⟨hq_prev, hq2, hqlc, hqroot⟩ := witnessRoot_spec hCL hk hM hj
      have hqw : witnessRoot ((CL, k), M) j = witnessRoot c j := rfl
      rw [hqw] at hq_prev hq2 hqlc hqroot
      have hqCL : witnessRoot c j ∈ CL := (List.mem_filter.mp hq_prev).1
      have hqlt : (witnessRoot c j).length < k := of_decide_eq_true (List.mem_filter.mp hq_prev).2
      have hprem_prev : prem2 p (witnessRoot c j) ∈ ctxLprev c :=
        List.mem_filter.mpr ⟨hCL.mem_prem2 p hpCL _ hqCL hq2 (by omega),
          decide_eq_true (by rw [length_prem2 hq2 (by omega), hck]; omega)⟩
      rw [lookupPrev_at_root hM hj hprem_prev, evalU_prem2_root hq2 (by omega) hqlc hqroot]
lemma oppSign_iff (a b : ℕ) : oppSign a b = true ↔ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
  unfold oppSign
  simp [Bool.or_eq_true, Bool.and_eq_true]
def OpenInt (roots : List ℝ) (j : ℕ) : Set ℝ :=
  {x : ℝ | (∀ (h : 0 < j), roots.getD (j - 1) 0 < x) ∧
           (∀ (h : j < roots.length), x < roots[j]'h)}
def ClosedInt (roots : List ℝ) (j : ℕ) : Set ℝ :=
  {x : ℝ | (∀ (h : 0 < j), roots.getD (j - 1) 0 ≤ x) ∧
           (∀ (h : j < roots.length), x ≤ roots[j]'h)}
lemma openInt_left {roots : List ℝ} {j : ℕ} (hj : j ≤ roots.length) {x : ℝ}
    (hx : x ∈ OpenInt roots j) (h : 0 < j) : roots[j - 1]'(by omega) < x := by
  have := hx.1 h
  rwa [List.getD_eq_getElem _ _ (by omega)] at this
lemma openInt_mk {roots : List ℝ} {j : ℕ} (hj : j ≤ roots.length) {x : ℝ}
    (hL : ∀ (h : 0 < j), roots[j - 1]'(by omega) < x)
    (hR : ∀ (h : j < roots.length), x < roots[j]'h) : x ∈ OpenInt roots j :=
  ⟨fun h => by rw [List.getD_eq_getElem _ _ (by omega)]; exact hL h, hR⟩
lemma openInt_convex (roots : List ℝ) (j : ℕ) : Convex ℝ (OpenInt roots j) := by
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := hx.1 h; have h2 := hy.1 h
    have hlt : a * roots.getD (j - 1) 0 + b * roots.getD (j - 1) 0 < a * x + b * y := by
      rcases eq_or_lt_of_le ha with rfl | hap
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · nlinarith
    have heq : a * roots.getD (j - 1) 0 + b * roots.getD (j - 1) 0 = roots.getD (j - 1) 0 := by
      rw [← add_mul, hab, one_mul]
    linarith
  · have h1 := hx.2 h; have h2 := hy.2 h
    have hlt : a * x + b * y < a * roots[j]'h + b * roots[j]'h := by
      rcases eq_or_lt_of_le ha with rfl | hap
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · nlinarith
    have heq : a * roots[j]'h + b * roots[j]'h = roots[j]'h := by
      rw [← add_mul, hab, one_mul]
    linarith
lemma closedInt_convex (roots : List ℝ) (j : ℕ) : Convex ℝ (ClosedInt roots j) := by
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := hx.1 h; have h2 := hy.1 h
    have heq : a * roots.getD (j - 1) 0 + b * roots.getD (j - 1) 0 = roots.getD (j - 1) 0 := by
      rw [← add_mul, hab, one_mul]
    nlinarith
  · have h1 := hx.2 h; have h2 := hy.2 h
    have heq : a * roots[j]'h + b * roots[j]'h = roots[j]'h := by
      rw [← add_mul, hab, one_mul]
    nlinarith
lemma interior_closedInt_subset_openInt (roots : List ℝ) (j : ℕ) :
    interior (ClosedInt roots j) ⊆ OpenInt roots j := by
  intro x hx
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨ε, hε, hball⟩ := hx
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hmem : x - ε / 2 ∈ ClosedInt roots j :=
      hball (by rw [Metric.mem_ball, Real.dist_eq]; rw [show x - ε / 2 - x = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
    linarith [hmem.1 h]
  · have hmem : x + ε / 2 ∈ ClosedInt roots j :=
      hball (by rw [Metric.mem_ball, Real.dist_eq]; rw [show x + ε / 2 - x = ε / 2 by ring, abs_of_pos (by linarith)]; linarith)
    linarith [hmem.2 h]
lemma evalU_strictMono_or_strictAnti_closedInt {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length) {p : UPoly} (hp : p ∈ ctxLcurr ((CL, k), M))
    (hpeq : p.length = k) (hlc : evalM (lcU p) ρ ≠ 0) :
    StrictMonoOn (fun x => evalU p ρ x) (ClosedInt roots j) ∨
    StrictAntiOn (fun x => evalU p ρ x) (ClosedInt roots j) := by
  have hpCL : p ∈ CL := (List.mem_filter.mp hp).1
  have hdp_prev : derivU p ∈ ctxLprev ((CL, k), M) :=
    List.mem_filter.mpr ⟨hCL.mem_deriv p hpCL (by omega),
      decide_eq_true (by rw [length_derivU]; dsimp only; omega)⟩
  have hdp_nz : ∃ x, evalU (derivU p) ρ x ≠ 0 :=
    evalU_deriv_ne_zero_of_lc_ne_zero (by omega) hlc
  have hnd : ∀ x ∈ OpenInt roots j, evalU (derivU p) ρ x ≠ 0 := by
    intro x hx h0
    have hmem := hM.roots_complete (derivU p) hdp_prev hdp_nz x h0
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hmem
    by_cases hmj : m < j
    · have h1 := openInt_left hj hx (by omega)
      have h2 : roots[m]'hm ≤ roots[j - 1]'(by omega) := by
        rcases eq_or_lt_of_le (show m ≤ j - 1 by omega) with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (pairwise_lt_getElem hM.roots_sorted hm (by omega) hlt)
      linarith
    · have h1 := hx.2 (by omega)
      have h2 : roots[j]'(by omega) ≤ roots[m]'hm := by
        rcases eq_or_lt_of_le (show j ≤ m by omega) with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (pairwise_lt_getElem hM.roots_sorted (by omega) hm hlt)
      linarith
  have hcont_d : ContinuousOn (fun x => evalU (derivU p) ρ x) (OpenInt roots j) :=
    (continuous_evalU (derivU p) ρ).continuousOn
  have hconv_o := openInt_convex roots j
  have hconv_c := closedInt_convex roots j
  have hinter := interior_closedInt_subset_openInt roots j
  by_cases hpos : ∃ x₀ ∈ OpenInt roots j, 0 < evalU (derivU p) ρ x₀
  · left
    obtain ⟨x₀, hx₀, hpx₀⟩ := hpos
    have hall : ∀ x ∈ OpenInt roots j, 0 < evalU (derivU p) ρ x := by
      intro x hx
      by_contra hle
      push Not at hle
      have hlt : evalU (derivU p) ρ x < 0 := lt_of_le_of_ne hle (hnd x hx)
      have h0 : (0 : ℝ) ∈ (fun t => evalU (derivU p) ρ t) '' OpenInt roots j :=
        hconv_o.isPreconnected.image _ hcont_d |>.Icc_subset
          ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩ ⟨le_of_lt hlt, le_of_lt hpx₀⟩
      obtain ⟨c, hcI, hc0⟩ := h0
      exact hnd c hcI hc0
    exact strictMonoOn_of_deriv_pos hconv_c (continuous_evalU p ρ).continuousOn
      (fun x hx => by rw [(hasDerivAt_evalU p ρ x).deriv]; exact hall x (hinter hx))
  · right
    push Not at hpos
    have hall : ∀ x ∈ OpenInt roots j, evalU (derivU p) ρ x < 0 := fun x hx =>
      lt_of_le_of_ne (hpos x hx) (hnd x hx)
    exact strictAntiOn_of_deriv_neg hconv_c (continuous_evalU p ρ).continuousOn
      (fun x hx => by rw [(hasDerivAt_evalU p ρ x).deriv]; exact hall x (hinter hx))
lemma exists_near_left_endpoint {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length) {p : UPoly} (hp : p ∈ ctxLcurr ((CL, k), M))
    (hpeq : p.length = k) (hlc : evalM (lcU p) ρ ≠ 0)
    (hsL_ne : sL ((CL, k), M) j p ≠ 0) :
    ∀ y ∈ OpenInt roots j, ∃ x ∈ OpenInt roots j, x < y ∧
      realSign (evalU p ρ x) = sL ((CL, k), M) j p := by
  set c : LiftCtx := ((CL, k), M)
  have hck : c.1.2 = k := rfl
  have hpCL : p ∈ CL := (List.mem_filter.mp hp).1
  have hlc_prev : [lcU p] ∈ ctxLprev c :=
    List.mem_filter.mpr ⟨hCL.mem_lc p hpCL (by omega), decide_eq_true (by simp [hck]; omega)⟩
  intro y hy
  by_cases hj0 : j = 0
  · subst hj0
    obtain ⟨B, hB⟩ := evalU_sign_atBot (u := p) (by omega) hlc
    refine ⟨min (y - 1) (-B - 1), ?_, lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
    · exact openInt_mk hj (fun h => by omega)
        (fun h => lt_trans (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (hy.2 h))
    · rw [hB _ (lt_of_le_of_lt (min_le_right _ _) (by linarith))]
      simp only [sL, ↓reduceIte, lookupPrev_row0_const hM hlc_prev, hck, hpeq]
  · have hpos_j : 0 < j := by omega
    set a := roots[j - 1]'(by omega)
    have hay : a < y := openInt_left hj hy hpos_j
    have hsa : realSign (evalU p ρ a) = sL c j p := by
      simp only [sL, if_neg hj0]
      exact (signAtRoot_spec hCL hk hM (j := j - 1) (by omega) hp).symm
    have hfa_ne : evalU p ρ a ≠ 0 := by
      intro h0; apply hsL_ne; rw [← hsa, h0, realSign_eq_zero_iff]
    have hcont : ContinuousAt (fun t => evalU p ρ t) a := (continuous_evalU p ρ).continuousAt
    have hnhds : {t : ℝ | realSign (evalU p ρ t) = realSign (evalU p ρ a)} ∈ nhds a := by
      rcases lt_or_gt_of_ne hfa_ne with hneg | hpos
      · have h1 : {t : ℝ | evalU p ρ t < 0} ∈ nhds a := hcont.preimage_mem_nhds (Iio_mem_nhds hneg)
        filter_upwards [h1] with t ht
        rw [(realSign_eq_two_iff _).2 ht, (realSign_eq_two_iff _).2 hneg]
      · have h1 : {t : ℝ | 0 < evalU p ρ t} ∈ nhds a := hcont.preimage_mem_nhds (Ioi_mem_nhds hpos)
        filter_upwards [h1] with t ht
        rw [(realSign_eq_one_iff _).2 ht, (realSign_eq_one_iff _).2 hpos]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    set x := a + min (δ / 2) ((y - a) / 2)
    have hx_gt : a < x := by
      have : 0 < min (δ / 2) ((y - a) / 2) := lt_min (by linarith) (by linarith)
      linarith
    have hx_lt : x < y := by
      have : min (δ / 2) ((y - a) / 2) ≤ (y - a) / 2 := min_le_right _ _
      linarith
    have hx_ball : x ∈ Metric.ball a δ := by
      rw [Metric.mem_ball, Real.dist_eq, show x - a = min (δ / 2) ((y - a) / 2) by ring,
        abs_of_pos (lt_min (by linarith) (by linarith))]
      linarith [min_le_left (δ / 2) ((y - a) / 2)]
    refine ⟨x, openInt_mk hj (fun _ => hx_gt) (fun h => lt_trans hx_lt (hy.2 h)), hx_lt, ?_⟩
    rw [← hsa]
    exact hball hx_ball
lemma exists_near_right_endpoint {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length) {p : UPoly} (hp : p ∈ ctxLcurr ((CL, k), M))
    (hpeq : p.length = k) (hlc : evalM (lcU p) ρ ≠ 0)
    (hsR_ne : sR ((CL, k), M) j p ≠ 0) :
    ∀ y ∈ OpenInt roots j, ∃ x ∈ OpenInt roots j, y < x ∧
      realSign (evalU p ρ x) = sR ((CL, k), M) j p := by
  set c : LiftCtx := ((CL, k), M)
  have hck : c.1.2 = k := rfl
  have hpCL : p ∈ CL := (List.mem_filter.mp hp).1
  have hlc_prev : [lcU p] ∈ ctxLprev c :=
    List.mem_filter.mpr ⟨hCL.mem_lc p hpCL (by omega), decide_eq_true (by simp [hck]; omega)⟩
  have hnr : ctxNumRoots c = roots.length := by
    unfold ctxNumRoots; rw [hM.rows_len]; omega
  intro y hy
  by_cases hjend : j = roots.length
  · subst hjend
    obtain ⟨B, hB⟩ := evalU_sign_atTop (u := p) (by omega) hlc
    refine ⟨max (y + 1) (B + 1), ?_, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
    · exact openInt_mk hj
        (fun h => lt_trans (openInt_left hj hy h) (lt_of_lt_of_le (by linarith) (le_max_left _ _)))
        (fun h => by omega)
    · rw [hB _ (lt_of_lt_of_le (by linarith) (le_max_right _ _))]
      simp only [sR, hnr, ↓reduceIte, lookupPrev_row0_const hM hlc_prev]
  · have hlt_j : j < roots.length := by omega
    set b := roots[j]'hlt_j
    have hyb : y < b := hy.2 hlt_j
    have hsb : realSign (evalU p ρ b) = sR c j p := by
      simp only [sR, hnr, if_neg hjend]
      exact (signAtRoot_spec hCL hk hM hlt_j hp).symm
    have hfb_ne : evalU p ρ b ≠ 0 := by
      intro h0; apply hsR_ne; rw [← hsb, h0, realSign_eq_zero_iff]
    have hcont : ContinuousAt (fun t => evalU p ρ t) b := (continuous_evalU p ρ).continuousAt
    have hnhds : {t : ℝ | realSign (evalU p ρ t) = realSign (evalU p ρ b)} ∈ nhds b := by
      rcases lt_or_gt_of_ne hfb_ne with hneg | hpos
      · have h1 : {t : ℝ | evalU p ρ t < 0} ∈ nhds b := hcont.preimage_mem_nhds (Iio_mem_nhds hneg)
        filter_upwards [h1] with t ht
        rw [(realSign_eq_two_iff _).2 ht, (realSign_eq_two_iff _).2 hneg]
      · have h1 : {t : ℝ | 0 < evalU p ρ t} ∈ nhds b := hcont.preimage_mem_nhds (Ioi_mem_nhds hpos)
        filter_upwards [h1] with t ht
        rw [(realSign_eq_one_iff _).2 ht, (realSign_eq_one_iff _).2 hpos]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    set x := b - min (δ / 2) ((b - y) / 2)
    have hx_lt : x < b := by
      have : 0 < min (δ / 2) ((b - y) / 2) := lt_min (by linarith) (by linarith)
      linarith
    have hx_gt : y < x := by
      have : min (δ / 2) ((b - y) / 2) ≤ (b - y) / 2 := min_le_right _ _
      linarith
    have hx_ball : x ∈ Metric.ball b δ := by
      rw [Metric.mem_ball, Real.dist_eq, show x - b = -(min (δ / 2) ((b - y) / 2)) by ring,
        abs_neg, abs_of_pos (lt_min (by linarith) (by linarith))]
      linarith [min_le_left (δ / 2) ((b - y) / 2)]
    refine ⟨x, openInt_mk hj (fun h => lt_trans (openInt_left hj hy h) hx_gt) (fun _ => hx_lt), hx_gt, ?_⟩
    rw [← hsb]
    exact hball hx_ball
lemma active_unique_root {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length) {p : UPoly} (hp : p ∈ ctxLcurr ((CL, k), M))
    (hpeq : p.length = k) (hlc : evalM (lcU p) ρ ≠ 0)
    (hopp : oppSign (sL ((CL, k), M) j p) (sR ((CL, k), M) j p) = true) :
    ∃ α ∈ OpenInt roots j, evalU p ρ α = 0 ∧
      (∀ x ∈ OpenInt roots j, x < α → realSign (evalU p ρ x) = sL ((CL, k), M) j p) ∧
      (∀ x ∈ OpenInt roots j, α < x → realSign (evalU p ρ x) = sR ((CL, k), M) j p) := by
  set c : LiftCtx := ((CL, k), M)
  have hopp' := (oppSign_iff _ _).mp hopp
  have hsL_ne : sL c j p ≠ 0 := by rcases hopp' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hsR_ne : sR c j p ≠ 0 := by rcases hopp' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  obtain ⟨y₀, hy₀L, hy₀R⟩ := exists_in_interval roots hM.roots_sorted j hj
  have hy₀ : y₀ ∈ OpenInt roots j := openInt_mk hj hy₀L hy₀R
  obtain ⟨xL, hxL, hxLy, hsignL⟩ := exists_near_left_endpoint hCL hk hM hj hp hpeq hlc hsL_ne y₀ hy₀
  obtain ⟨xR, hxR, hyxR, hsignR⟩ := exists_near_right_endpoint hCL hk hM hj hp hpeq hlc hsR_ne y₀ hy₀
  have hxLR : xL < xR := lt_trans hxLy hyxR
  have hmono_or_anti := evalU_strictMono_or_strictAnti_closedInt hCL hk hM hj hp hpeq hlc
  have hopen_sub : OpenInt roots j ⊆ ClosedInt roots j :=
    fun z hz => ⟨fun h => le_of_lt (hz.1 h), fun h => le_of_lt (hz.2 h)⟩
  rcases hopp' with ⟨hL1, hR2⟩ | ⟨hL2, hR1⟩
  · have hfL : 0 < evalU p ρ xL := (realSign_eq_one_iff _).mp (hsignL.trans hL1)
    have hfR : evalU p ρ xR < 0 := (realSign_eq_two_iff _).mp (hsignR.trans hR2)
    have hanti : StrictAntiOn (fun x => evalU p ρ x) (ClosedInt roots j) := by
      rcases hmono_or_anti with hmono | hanti
      · have := hmono (hopen_sub hxL) (hopen_sub hxR) hxLR; linarith
      · exact hanti
    have h0mem : (0 : ℝ) ∈ (fun t => evalU p ρ t) '' Set.Icc xL xR :=
      intermediate_value_Icc' (le_of_lt hxLR) (continuous_evalU p ρ).continuousOn ⟨le_of_lt hfR, le_of_lt hfL⟩
    obtain ⟨α, ⟨hLα, hαR⟩, hα0⟩ := h0mem
    have hαI : α ∈ OpenInt roots j :=
      ⟨fun h => lt_of_lt_of_le (hxL.1 h) hLα, fun h => lt_of_le_of_lt hαR (hxR.2 h)⟩
    refine ⟨α, hαI, hα0, fun x hx hxα => ?_, fun x hx hαx => ?_⟩
    · have hgt : 0 < evalU p ρ x := by
        rw [← hα0]; exact hanti (hopen_sub hx) (hopen_sub hαI) hxα
      rw [(realSign_eq_one_iff _).2 hgt, hL1]
    · have hlt : evalU p ρ x < 0 := by
        rw [← hα0]; exact hanti (hopen_sub hαI) (hopen_sub hx) hαx
      rw [(realSign_eq_two_iff _).2 hlt, hR2]
  · have hfL : evalU p ρ xL < 0 := (realSign_eq_two_iff _).mp (hsignL.trans hL2)
    have hfR : 0 < evalU p ρ xR := (realSign_eq_one_iff _).mp (hsignR.trans hR1)
    have hmono : StrictMonoOn (fun x => evalU p ρ x) (ClosedInt roots j) := by
      rcases hmono_or_anti with hmono | hanti
      · exact hmono
      · have := hanti (hopen_sub hxL) (hopen_sub hxR) hxLR; linarith
    have h0mem : (0 : ℝ) ∈ (fun t => evalU p ρ t) '' Set.Icc xL xR :=
      intermediate_value_Icc (le_of_lt hxLR) (continuous_evalU p ρ).continuousOn ⟨le_of_lt hfL, le_of_lt hfR⟩
    obtain ⟨α, ⟨hLα, hαR⟩, hα0⟩ := h0mem
    have hαI : α ∈ OpenInt roots j :=
      ⟨fun h => lt_of_lt_of_le (hxL.1 h) hLα, fun h => lt_of_le_of_lt hαR (hxR.2 h)⟩
    refine ⟨α, hαI, hα0, fun x hx hxα => ?_, fun x hx hαx => ?_⟩
    · have hlt : evalU p ρ x < 0 := by
        rw [← hα0]; exact hmono (hopen_sub hx) (hopen_sub hαI) hxα
      rw [(realSign_eq_two_iff _).2 hlt, hL2]
    · have hgt : 0 < evalU p ρ x := by
        rw [← hα0]; exact hmono (hopen_sub hαI) (hopen_sub hx) hαx
      rw [(realSign_eq_one_iff _).2 hgt, hR1]
lemma nonactive_constant_sign {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length) {p : UPoly} (hp : p ∈ ctxLcurr ((CL, k), M))
    (hpeq : p.length = k) (hlc : evalM (lcU p) ρ ≠ 0)
    (hnopp : oppSign (sL ((CL, k), M) j p) (sR ((CL, k), M) j p) = false) :
    ∀ x ∈ OpenInt roots j,
      realSign (evalU p ρ x) =
        (if (sL ((CL, k), M) j p != 0) = true then sL ((CL, k), M) j p else sR ((CL, k), M) j p) ∧
      evalU p ρ x ≠ 0 := by
  set c : LiftCtx := ((CL, k), M)
  have hck : c.1.2 = k := rfl
  have hpCL : p ∈ CL := (List.mem_filter.mp hp).1
  have hlc_prev : [lcU p] ∈ ctxLprev c :=
    List.mem_filter.mpr ⟨hCL.mem_lc p hpCL (by omega), decide_eq_true (by simp [hck]; omega)⟩
  have hnr : ctxNumRoots c = roots.length := by
    unfold ctxNumRoots; rw [hM.rows_len]; omega
  have hmono_or_anti := evalU_strictMono_or_strictAnti_closedInt hCL hk hM hj hp hpeq hlc
  have hopen_sub : OpenInt roots j ⊆ ClosedInt roots j :=
    fun z hz => ⟨fun h => le_of_lt (hz.1 h), fun h => le_of_lt (hz.2 h)⟩
  have hno_root : ∀ α ∈ OpenInt roots j, evalU p ρ α ≠ 0 := by
    intro α hα hα0
    have hsL_eq : ∀ s : ℕ, (∀ x ∈ OpenInt roots j, x < α → realSign (evalU p ρ x) = s) →
        s = 1 ∨ s = 2 → sL c j p = s := by
      intro s hs _
      by_cases hj0 : j = 0
      · subst hj0
        obtain ⟨B, hB⟩ := evalU_sign_atBot (u := p) (by omega) hlc
        set x := min (α - 1) (-B - 1)
        have hxI : x ∈ OpenInt roots 0 :=
          openInt_mk hj (fun h => by omega)
            (fun h => lt_trans (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (hα.2 h))
        have hxα : x < α := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have h1 := hs x hxI hxα
        have h2 := hB x (lt_of_le_of_lt (min_le_right _ _) (by linarith))
        simp only [sL, ↓reduceIte, lookupPrev_row0_const hM hlc_prev, hck, ← hpeq]
        rw [← h2, h1]
      · have hpos_j : 0 < j := by omega
        set a := roots[j - 1]'(by omega)
        have haC : a ∈ ClosedInt roots j :=
          ⟨fun _ => by rw [List.getD_eq_getElem _ _ (by omega)],
           fun h => le_of_lt (pairwise_lt_getElem hM.roots_sorted (by omega) h (by omega))⟩
        have haα : a < α := openInt_left hj hα hpos_j
        have hsa : sL c j p = realSign (evalU p ρ a) := by
          simp only [sL, if_neg hj0]
          exact signAtRoot_spec hCL hk hM (j := j - 1) (by omega) hp
        rw [hsa]
        set x := (a + α) / 2
        have hax : a < x := by dsimp only [x]; linarith
        have hxα : x < α := by dsimp only [x]; linarith
        have hxI : x ∈ OpenInt roots j :=
          openInt_mk hj (fun _ => hax) (fun h => lt_trans hxα (hα.2 h))
        have hxs := hs x hxI hxα
        rcases hmono_or_anti with hmono | hanti
        · have hfx : evalU p ρ x < 0 := by rw [← hα0]; exact hmono (hopen_sub hxI) (hopen_sub hα) hxα
          have hfa : evalU p ρ a < 0 := lt_trans (hmono haC (hopen_sub hxI) hax) hfx
          rw [(realSign_eq_two_iff _).2 hfa, ← hxs, (realSign_eq_two_iff _).2 hfx]
        · have hfx : 0 < evalU p ρ x := by rw [← hα0]; exact hanti (hopen_sub hxI) (hopen_sub hα) hxα
          have hfa : 0 < evalU p ρ a := lt_trans hfx (hanti haC (hopen_sub hxI) hax)
          rw [(realSign_eq_one_iff _).2 hfa, ← hxs, (realSign_eq_one_iff _).2 hfx]
    have hsR_eq : ∀ s : ℕ, (∀ x ∈ OpenInt roots j, α < x → realSign (evalU p ρ x) = s) →
        s = 1 ∨ s = 2 → sR c j p = s := by
      intro s hs _
      by_cases hjend : j = roots.length
      · subst hjend
        obtain ⟨B, hB⟩ := evalU_sign_atTop (u := p) (by omega) hlc
        set x := max (α + 1) (B + 1)
        have hxI : x ∈ OpenInt roots roots.length :=
          openInt_mk hj
            (fun h => lt_trans (openInt_left hj hα h) (lt_of_lt_of_le (by linarith) (le_max_left _ _)))
            (fun h => by omega)
        have hαx : α < x := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have h1 := hs x hxI hαx
        have h2 := hB x (lt_of_lt_of_le (by linarith) (le_max_right _ _))
        simp only [sR, hnr, ↓reduceIte, lookupPrev_row0_const hM hlc_prev]
        rw [← h2, h1]
      · have hlt_j : j < roots.length := by omega
        set b := roots[j]'hlt_j
        have hbC : b ∈ ClosedInt roots j :=
          ⟨fun h => by rw [List.getD_eq_getElem _ _ (by omega)]; exact le_of_lt (pairwise_lt_getElem hM.roots_sorted (by omega) hlt_j (by omega)),
           fun _ => le_rfl⟩
        have hαb : α < b := hα.2 hlt_j
        have hsb : sR c j p = realSign (evalU p ρ b) := by
          simp only [sR, hnr, if_neg hjend]
          exact signAtRoot_spec hCL hk hM hlt_j hp
        rw [hsb]
        set x := (α + b) / 2
        have hαx : α < x := by dsimp only [x]; linarith
        have hxb : x < b := by dsimp only [x]; linarith
        have hxI : x ∈ OpenInt roots j :=
          openInt_mk hj (fun h => lt_trans (openInt_left hj hα h) hαx) (fun _ => hxb)
        have hxs := hs x hxI hαx
        rcases hmono_or_anti with hmono | hanti
        · have hfx : 0 < evalU p ρ x := by rw [← hα0]; exact hmono (hopen_sub hα) (hopen_sub hxI) hαx
          have hfb : 0 < evalU p ρ b := lt_trans hfx (hmono (hopen_sub hxI) hbC hxb)
          rw [(realSign_eq_one_iff _).2 hfb, ← hxs, (realSign_eq_one_iff _).2 hfx]
        · have hfx : evalU p ρ x < 0 := by rw [← hα0]; exact hanti (hopen_sub hα) (hopen_sub hxI) hαx
          have hfb : evalU p ρ b < 0 := lt_trans (hanti (hopen_sub hxI) hbC hxb) hfx
          rw [(realSign_eq_two_iff _).2 hfb, ← hxs, (realSign_eq_two_iff _).2 hfx]
    rcases hmono_or_anti with hmono | hanti
    · have hL2 : sL c j p = 2 := hsL_eq 2 (fun x hx hxα =>
        (realSign_eq_two_iff _).2 (by rw [← hα0]; exact hmono (hopen_sub hx) (hopen_sub hα) hxα)) (Or.inr rfl)
      have hR1 : sR c j p = 1 := hsR_eq 1 (fun x hx hαx =>
        (realSign_eq_one_iff _).2 (by rw [← hα0]; exact hmono (hopen_sub hα) (hopen_sub hx) hαx)) (Or.inl rfl)
      have : oppSign (sL c j p) (sR c j p) = true := (oppSign_iff _ _).2 (Or.inr ⟨hL2, hR1⟩)
      rw [hnopp] at this; cases this
    · have hL1 : sL c j p = 1 := hsL_eq 1 (fun x hx hxα =>
        (realSign_eq_one_iff _).2 (by rw [← hα0]; exact hanti (hopen_sub hx) (hopen_sub hα) hxα)) (Or.inl rfl)
      have hR2 : sR c j p = 2 := hsR_eq 2 (fun x hx hαx =>
        (realSign_eq_two_iff _).2 (by rw [← hα0]; exact hanti (hopen_sub hα) (hopen_sub hx) hαx)) (Or.inr rfl)
      have : oppSign (sL c j p) (sR c j p) = true := (oppSign_iff _ _).2 (Or.inl ⟨hL1, hR2⟩)
      rw [hnopp] at this; cases this
  have hconst_sign : ∀ x y : ℝ, x ∈ OpenInt roots j → y ∈ OpenInt roots j →
      realSign (evalU p ρ x) = realSign (evalU p ρ y) := by
    intro x y hx hy
    have hfx := hno_root x hx
    have hfy := hno_root y hy
    rcases lt_or_gt_of_ne hfx with hxn | hxp
    · rcases lt_or_gt_of_ne hfy with hyn | hyp
      · rw [(realSign_eq_two_iff _).2 hxn, (realSign_eq_two_iff _).2 hyn]
      · exfalso
        have h0 : (0 : ℝ) ∈ (fun t => evalU p ρ t) '' OpenInt roots j :=
          (openInt_convex roots j).isPreconnected.image _ (continuous_evalU p ρ).continuousOn
            |>.Icc_subset ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨le_of_lt hxn, le_of_lt hyp⟩
        obtain ⟨z, hz, hz0⟩ := h0
        exact hno_root z hz hz0
    · rcases lt_or_gt_of_ne hfy with hyn | hyp
      · exfalso
        have h0 : (0 : ℝ) ∈ (fun t => evalU p ρ t) '' OpenInt roots j :=
          (openInt_convex roots j).isPreconnected.image _ (continuous_evalU p ρ).continuousOn
            |>.Icc_subset ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ ⟨le_of_lt hyn, le_of_lt hxp⟩
        obtain ⟨z, hz, hz0⟩ := h0
        exact hno_root z hz hz0
      · rw [(realSign_eq_one_iff _).2 hxp, (realSign_eq_one_iff _).2 hyp]
  intro x hx
  refine ⟨?_, hno_root x hx⟩
  by_cases hsL : sL c j p = 0
  · have hcond : (sL c j p != 0) = false := by simp [hsL]
    rw [if_neg (by simp [hcond])]
    have hsR_ne : sR c j p ≠ 0 := by
      intro hsR
      have hj0 : j ≠ 0 := by
        intro h0; subst h0
        simp only [sL, ↓reduceIte, lookupPrev_row0_const hM hlc_prev] at hsL
        unfold negInfSign at hsL
        split_ifs at hsL
        · exact hlc ((realSign_eq_zero_iff _).mp hsL)
        · unfold negSign at hsL
          rcases lt_or_gt_of_ne hlc with hcn | hcp
          · rw [(realSign_eq_two_iff _).2 hcn] at hsL; simp at hsL
          · rw [(realSign_eq_one_iff _).2 hcp] at hsL; simp at hsL
      have hjend : j ≠ roots.length := by
        intro hend; subst hend
        simp only [sR, hnr, ↓reduceIte, lookupPrev_row0_const hM hlc_prev] at hsR
        exact hlc ((realSign_eq_zero_iff _).mp hsR)
      have ha0 : evalU p ρ (roots[j - 1]'(by omega)) = 0 := by
        simp only [sL, if_neg hj0] at hsL
        rw [signAtRoot_spec hCL hk hM (j := j - 1) (by omega) hp] at hsL
        exact (realSign_eq_zero_iff _).mp hsL
      have hb0 : evalU p ρ (roots[j]'(by omega)) = 0 := by
        simp only [sR, hnr, if_neg hjend] at hsR
        rw [signAtRoot_spec hCL hk hM (by omega) hp] at hsR
        exact (realSign_eq_zero_iff _).mp hsR
      have hab : roots[j - 1]'(by omega) < roots[j]'(by omega) :=
        pairwise_lt_getElem hM.roots_sorted (by omega) (by omega) (by omega)
      have haC : roots[j - 1]'(by omega) ∈ ClosedInt roots j :=
        ⟨fun _ => by rw [List.getD_eq_getElem _ _ (by omega)],
         fun h => le_of_lt (pairwise_lt_getElem hM.roots_sorted (by omega) h (by omega))⟩
      have hbC : roots[j]'(by omega) ∈ ClosedInt roots j :=
        ⟨fun h => by rw [List.getD_eq_getElem _ _ (by omega)]; exact le_of_lt (pairwise_lt_getElem hM.roots_sorted (by omega) (by omega) (by omega)),
         fun _ => le_rfl⟩
      rcases hmono_or_anti with hmono | hanti
      · have := hmono haC hbC hab; linarith
      · have := hanti haC hbC hab; linarith
    obtain ⟨y, hy, _, hyR⟩ := exists_near_right_endpoint hCL hk hM hj hp hpeq hlc hsR_ne x hx
    rw [hconst_sign x y hx hy, hyR]
  · have hcond : (sL c j p != 0) = true := bne_iff_ne.mpr hsL
    rw [if_pos hcond]
    obtain ⟨y, hy, _, hyL⟩ := exists_near_left_endpoint hCL hk hM hj hp hpeq hlc hsL x hx
    rw [hconst_sign x y hx hy, hyL]
/- Extracting the unique root of an active polynomial and proving expandInterval & liftTable -/
noncomputable def activeRoot (c : LiftCtx) (ρ : ℕ → ℝ) (roots : List ℝ) (j : ℕ) (p : UPoly) : ℝ :=
  Classical.epsilon (fun α : ℝ => α ∈ OpenInt roots j ∧ evalU p ρ α = 0)
lemma activeRoot_spec {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length) {p : UPoly} (hp : p ∈ activeList ((CL, k), M) j) :
    activeRoot ((CL, k), M) ρ roots j p ∈ OpenInt roots j ∧
    evalU p ρ (activeRoot ((CL, k), M) ρ roots j p) = 0 ∧
      (∀ x ∈ OpenInt roots j, x < activeRoot ((CL, k), M) ρ roots j p →
        realSign (evalU p ρ x) = sL ((CL, k), M) j p) ∧
      (∀ x ∈ OpenInt roots j, activeRoot ((CL, k), M) ρ roots j p < x →
        realSign (evalU p ρ x) = sR ((CL, k), M) j p) := by
  set c : LiftCtx := ((CL, k), M)
  have hck : c.1.2 = k := rfl
  set α := activeRoot c ρ roots j p
  have hp_mem : p ∈ ctxLcurr c := (List.mem_filter.mp hp).1
  have hp_act : isActive c j p = true := (List.mem_filter.mp hp).2
  unfold isActive at hp_act
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, hck] at hp_act
  obtain ⟨⟨hpeq, hlc_s⟩, hopp⟩ := hp_act
  have hpCL : p ∈ CL := (List.mem_filter.mp hp_mem).1
  have hlc_prev : [lcU p] ∈ ctxLprev c :=
    List.mem_filter.mpr ⟨hCL.mem_lc p hpCL (by omega), decide_eq_true (by simp [hck]; omega)⟩
  rw [lookupPrev_row0_const hM hlc_prev] at hlc_s
  have hlc : evalM (lcU p) ρ ≠ 0 := fun h => hlc_s ((realSign_eq_zero_iff _).mpr h)
  obtain ⟨α₀, hα₀I, hα₀0, hL, hR⟩ := active_unique_root hCL hk hM hj hp_mem hpeq hlc hopp
  have hex : ∃ β : ℝ, β ∈ OpenInt roots j ∧ evalU p ρ β = 0 := ⟨α₀, hα₀I, hα₀0⟩
  have hspec : α ∈ OpenInt roots j ∧ evalU p ρ α = 0 := Classical.epsilon_spec hex
  have heq : α = α₀ := by
    have hopp' := (oppSign_iff _ _).mp hopp
    have hsL_c : sL ((CL, k), M) j p = sL c j p := rfl
    have hsR_c : sR ((CL, k), M) j p = sR c j p := rfl
    rcases lt_trichotomy α α₀ with hlt | heq | hgt
    · have hs := hL α hspec.1 hlt
      rw [hspec.2, (realSign_eq_zero_iff _).2 rfl, hsL_c] at hs
      rcases hopp' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    · exact heq
    · have hs := hR α hspec.1 hgt
      rw [hspec.2, (realSign_eq_zero_iff _).2 rfl, hsR_c] at hs
      rcases hopp' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  change α ∈ OpenInt roots j ∧ evalU p ρ α = 0 ∧
    (∀ x ∈ OpenInt roots j, x < α → realSign (evalU p ρ x) = sL c j p) ∧
    (∀ x ∈ OpenInt roots j, α < x → realSign (evalU p ρ x) = sR c j p)
  rw [heq]
  exact ⟨hα₀I, hα₀0, hL, hR⟩
lemma ltRoot_iff {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length)
    {p₁ p₂ : UPoly} (hp₁ : p₁ ∈ activeList ((CL, k), M) j) (hp₂ : p₂ ∈ activeList ((CL, k), M) j) :
    ltRoot ((CL, k), M) j p₁ p₂ = true ↔
      activeRoot ((CL, k), M) ρ roots j p₁ < activeRoot ((CL, k), M) ρ roots j p₂ := by
  set c : LiftCtx := ((CL, k), M)
  have hck : c.1.2 = k := rfl
  obtain ⟨hα₁I, hα₁0, hL₁, hR₁⟩ := activeRoot_spec hCL hk hM hj hp₁
  obtain ⟨hα₂I, hα₂0, _, _⟩ := activeRoot_spec hCL hk hM hj hp₂
  have hact₁ := (List.mem_filter.mp hp₁).2
  have hact₂ := (List.mem_filter.mp hp₂).2
  unfold isActive at hact₁ hact₂
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, hck] at hact₁ hact₂
  have hp₁CL : p₁ ∈ CL := (List.mem_filter.mp (List.mem_filter.mp hp₁).1).1
  have hp₂CL : p₂ ∈ CL := (List.mem_filter.mp (List.mem_filter.mp hp₂).1).1
  have hlc₂_prev : [lcU p₂] ∈ ctxLprev c :=
    List.mem_filter.mpr ⟨hCL.mem_lc p₂ hp₂CL (by omega), decide_eq_true (by simp [hck]; omega)⟩
  have hlc₂ : evalM (lcU p₂) ρ ≠ 0 := by
    intro h0; exact hact₂.1.2 (by rw [lookupPrev_row0_const hM hlc₂_prev, h0, realSign_eq_zero_iff])
  have hprem_prev : prem2 p₁ p₂ ∈ ctxLprev c :=
    List.mem_filter.mpr ⟨hCL.mem_prem2 p₁ hp₁CL p₂ hp₂CL (by omega) (by omega),
      decide_eq_true (by rw [length_prem2 (by omega) (by omega), hck]; omega)⟩
  unfold ltRoot
  rw [beq_iff_eq, lookupPrev_on_interval hM hj (openInt_left hj hα₂I) hα₂I.2 hprem_prev,
    evalU_prem2_root (by omega) (by omega) hlc₂ hα₂0]
  have hopp₁ := (oppSign_iff _ _).mp hact₁.2
  have hsL_c : sL ((CL, k), M) j p₁ = sL c j p₁ := rfl
  have hsR_c : sR ((CL, k), M) j p₁ = sR c j p₁ := rfl
  constructor
  · intro hsign
    rcases lt_trichotomy (activeRoot c ρ roots j p₁) (activeRoot c ρ roots j p₂) with hlt | heq | hgt
    · exact hlt
    · rw [← heq, hα₁0, (realSign_eq_zero_iff _).2 rfl, hsR_c] at hsign
      rcases hopp₁ with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    · rw [hL₁ _ hα₂I hgt, hsL_c, hsR_c] at hsign
      rcases hopp₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · intro hlt
    exact hR₁ _ hα₂I hlt
lemma rootRank_lt_iff {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length)
    {p₁ p₂ : UPoly} (hp₁ : p₁ ∈ activeList ((CL, k), M) j) (hp₂ : p₂ ∈ activeList ((CL, k), M) j) :
    (rootRank ((CL, k), M) j p₁ < rootRank ((CL, k), M) j p₂ ↔
      activeRoot ((CL, k), M) ρ roots j p₁ < activeRoot ((CL, k), M) ρ roots j p₂) ∧
    (rootRank ((CL, k), M) j p₁ = rootRank ((CL, k), M) j p₂ ↔
      activeRoot ((CL, k), M) ρ roots j p₁ = activeRoot ((CL, k), M) ρ roots j p₂) := by
  set c : LiftCtx := ((CL, k), M)
  set act := activeList c j
  have hlt_imp : ∀ a b, a ∈ act → b ∈ act →
      activeRoot c ρ roots j a < activeRoot c ρ roots j b →
      rootRank c j a < rootRank c j b := by
    intro a b ha hb hab
    unfold rootRank
    have hsub : ∀ l : List UPoly, (∀ q ∈ l, q ∈ act) →
        (l.filter (fun q => ltRoot c j q a)).length ≤ (l.filter (fun q => ltRoot c j q b)).length ∧
        (a ∈ l → (l.filter (fun q => ltRoot c j q a)).length < (l.filter (fun q => ltRoot c j q b)).length) := by
      intro l
      induction l with
      | nil => intro _; exact ⟨le_rfl, fun h => (by cases h)⟩
      | cons q ls ih =>
        intro hl
        obtain ⟨hle, hlt⟩ := ih (fun w hw => hl w (List.mem_cons_of_mem _ hw))
        have hq : q ∈ act := hl q (List.mem_cons_self ..)
        simp only [List.filter_cons]
        by_cases hqa : ltRoot c j q a = true
        · have hqab : activeRoot c ρ roots j q < activeRoot c ρ roots j b :=
            lt_trans ((ltRoot_iff hCL hk hM hj hq ha).mp hqa) hab
          have hqb : ltRoot c j q b = true := (ltRoot_iff hCL hk hM hj hq hb).mpr hqab
          rw [if_pos hqa, if_pos hqb, List.length_cons, List.length_cons]
          refine ⟨Nat.add_le_add_right hle 1, fun ha' => ?_⟩
          rcases List.mem_cons.mp ha' with rfl | hmem
          · exact absurd ((ltRoot_iff hCL hk hM hj ha ha).mp hqa) (lt_irrefl _)
          · exact Nat.add_lt_add_right (hlt hmem) 1
        · rw [if_neg hqa]
          by_cases hqb : ltRoot c j q b = true
          · rw [if_pos hqb, List.length_cons]
            exact ⟨Nat.le_succ_of_le hle, fun _ => Nat.lt_succ_of_le hle⟩
          · rw [if_neg hqb]
            refine ⟨hle, fun ha' => ?_⟩
            rcases List.mem_cons.mp ha' with rfl | hmem
            · exact absurd ((ltRoot_iff hCL hk hM hj ha hb).mpr hab) hqb
            · exact hlt hmem
    exact (hsub act (fun _ h => h)).2 ha
  have heq_imp : activeRoot c ρ roots j p₁ = activeRoot c ρ roots j p₂ →
      rootRank c j p₁ = rootRank c j p₂ := by
    intro heq
    unfold rootRank
    congr 1
    apply List.filter_congr
    intro q hq
    rw [Bool.eq_iff_iff, ltRoot_iff hCL hk hM hj hq hp₁, ltRoot_iff hCL hk hM hj hq hp₂, heq]
  constructor
  · constructor
    · intro hlt
      rcases lt_trichotomy (activeRoot c ρ roots j p₁) (activeRoot c ρ roots j p₂) with h | h | h
      · exact h
      · rw [heq_imp h] at hlt; omega
      · have := hlt_imp p₂ p₁ hp₂ hp₁ h; omega
    · exact hlt_imp p₁ p₂ hp₁ hp₂
  · constructor
    · intro heq
      rcases lt_trichotomy (activeRoot c ρ roots j p₁) (activeRoot c ρ roots j p₂) with h | h | h
      · have := hlt_imp p₁ p₂ hp₁ hp₂ h; omega
      · exact h
      · have := hlt_imp p₂ p₁ hp₂ hp₁ h; omega
    · exact heq_imp
lemma rootRank_lt_length {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length)
    {p : UPoly} (hp : p ∈ activeList ((CL, k), M) j) :
    rootRank ((CL, k), M) j p < (activeList ((CL, k), M) j).length := by
  set c : LiftCtx := ((CL, k), M)
  unfold rootRank
  have hnot : ltRoot c j p p = false := by
    by_contra h
    have h' : ltRoot c j p p = true := by cases hlt : ltRoot c j p p <;> simp_all
    exact lt_irrefl _ ((ltRoot_iff hCL hk hM hj hp hp).mp h')
  have key : ∀ l : List UPoly, p ∈ l → (l.filter (fun q => ltRoot c j q p)).length < l.length := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons q ls ih =>
      intro hmem
      simp only [List.filter_cons, List.length_cons]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · rw [hnot]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      · split_ifs
        · rw [List.length_cons]; exact Nat.add_lt_add_right (ih hmem') 1
        · exact Nat.lt_succ_of_le (le_of_lt (ih hmem'))
  exact key (activeList c j) hp
noncomputable def newRootsInterval (c : LiftCtx) (ρ : ℕ → ℝ) (roots : List ℝ) (j : ℕ) : List ℝ :=
  (activeRanks c j).map fun r =>
    activeRoot c ρ roots j (((activeList c j).filter (fun p => rootRank c j p == r)).headD [])
lemma activeRanks_pairwise_lt (c : LiftCtx) (j : ℕ) : (activeRanks c j).Pairwise (· < ·) := by
  unfold activeRanks
  exact List.Pairwise.filter _ List.pairwise_lt_range
lemma newRootsInterval_length (c : LiftCtx) (ρ : ℕ → ℝ) (roots : List ℝ) (j : ℕ) :
    (newRootsInterval c ρ roots j).length = (activeRanks c j).length := by
  simp [newRootsInterval]
lemma newRootsInterval_spec {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length) :
    (newRootsInterval ((CL, k), M) ρ roots j).length = (activeRanks ((CL, k), M) j).length ∧
    (newRootsInterval ((CL, k), M) ρ roots j).Pairwise (· < ·) ∧
    (∀ x ∈ newRootsInterval ((CL, k), M) ρ roots j, x ∈ OpenInt roots j) ∧
    (∀ u (hu : u < (newRootsInterval ((CL, k), M) ρ roots j).length),
      ∃ p ∈ activeList ((CL, k), M) j,
        rootRank ((CL, k), M) j p = (activeRanks ((CL, k), M) j)[u]'(by rwa [← newRootsInterval_length]) ∧
        activeRoot ((CL, k), M) ρ roots j p = (newRootsInterval ((CL, k), M) ρ roots j)[u]'hu) ∧
    (∀ p ∈ activeList ((CL, k), M) j,
      ∃ u, ∃ hu : u < (newRootsInterval ((CL, k), M) ρ roots j).length,
        (activeRanks ((CL, k), M) j)[u]'(by rwa [← newRootsInterval_length]) = rootRank ((CL, k), M) j p ∧
        (newRootsInterval ((CL, k), M) ρ roots j)[u]'hu = activeRoot ((CL, k), M) ρ roots j p) := by
  set c : LiftCtx := ((CL, k), M)
  set nr := newRootsInterval c ρ roots j
  set rks := activeRanks c j
  have hlen : nr.length = rks.length := newRootsInterval_length c ρ roots j
  have hrep : ∀ r ∈ rks,
      let p := ((activeList c j).filter (fun p => rootRank c j p == r)).headD []
      p ∈ activeList c j ∧ rootRank c j p = r := by
    intro r hr
    have hany := (List.mem_filter.mp hr).2
    rw [List.any_eq_true] at hany
    obtain ⟨p₀, hp₀, hr₀⟩ := hany
    have hne : ((activeList c j).filter (fun p => rootRank c j p == r)) ≠ [] :=
      List.ne_nil_of_mem (List.mem_filter.mpr ⟨hp₀, hr₀⟩)
    cases hf : ((activeList c j).filter (fun p => rootRank c j p == r)) with
    | nil => exact absurd hf hne
    | cons p rest =>
      simp only [List.headD_cons]
      have hpmem : p ∈ (activeList c j).filter (fun p => rootRank c j p == r) := by
        rw [hf]; exact List.mem_cons_self ..
      exact ⟨(List.mem_filter.mp hpmem).1, beq_iff_eq.mp (List.mem_filter.mp hpmem).2⟩
  have hsorted : nr.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro u₁ u₂ hu₁ hu₂ hlt
    have hu₁' : u₁ < rks.length := by omega
    have hu₂' : u₂ < rks.length := by omega
    simp only [nr, newRootsInterval, List.getElem_map]
    obtain ⟨hp₁, hrk₁⟩ := hrep rks[u₁] (List.getElem_mem hu₁')
    obtain ⟨hp₂, hrk₂⟩ := hrep rks[u₂] (List.getElem_mem hu₂')
    rw [← (rootRank_lt_iff hCL hk hM hj hp₁ hp₂).1, hrk₁, hrk₂]
    exact (List.pairwise_iff_getElem.mp (activeRanks_pairwise_lt c j)) u₁ u₂ hu₁' hu₂' hlt
  have hinI : ∀ x ∈ nr, x ∈ OpenInt roots j := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hp, _⟩ := hrep r hr
    exact (activeRoot_spec hCL hk hM hj hp).1
  have hforU : ∀ u (hu : u < nr.length), ∃ p ∈ activeList c j,
      rootRank c j p = rks[u]'(by omega) ∧ activeRoot c ρ roots j p = nr[u]'hu := by
    intro u hu
    have hu' : u < rks.length := by omega
    obtain ⟨hp, hrk⟩ := hrep rks[u] (List.getElem_mem hu')
    refine ⟨_, hp, hrk, ?_⟩
    simp [nr, newRootsInterval, rks]
  have hforP : ∀ p ∈ activeList c j, ∃ u, ∃ hu : u < nr.length,
      rks[u]'(by omega) = rootRank c j p ∧ nr[u]'hu = activeRoot c ρ roots j p := by
    intro p hp
    have hrk_mem : rootRank c j p ∈ rks := by
      unfold rks activeRanks
      rw [List.mem_filter, List.mem_range, List.any_eq_true]
      exact ⟨rootRank_lt_length hCL hk hM hj hp, ⟨p, hp, beq_iff_eq.mpr rfl⟩⟩
    obtain ⟨u, hu', hrku⟩ := List.getElem_of_mem hrk_mem
    have hu : u < nr.length := by omega
    obtain ⟨q, hq, hrkq, hαq⟩ := hforU u hu
    refine ⟨u, hu, hrku, ?_⟩
    rw [← hαq]
    exact (rootRank_lt_iff hCL hk hM hj hq hp).2.mp (hrkq.trans hrku)
  exact ⟨hlen, hsorted, hinI, hforU, hforP⟩
lemma expandInterval_spec {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M)
    {j : ℕ} (hj : j ≤ roots.length) :
    (expandInterval ((CL, k), M) j).length = 2 * (newRootsInterval ((CL, k), M) ρ roots j).length + 1 ∧
    (∀ row ∈ expandInterval ((CL, k), M) j, row.length = (ctxLcurr ((CL, k), M)).length) ∧
    (∀ u (hu : u < (newRootsInterval ((CL, k), M) ρ roots j).length) (i : ℕ)
      (hi : i < (ctxLcurr ((CL, k), M)).length),
      ((expandInterval ((CL, k), M) j).getD (2 * u + 1) []).getD i 0 =
        realSign (evalU ((ctxLcurr ((CL, k), M))[i]'hi) ρ ((newRootsInterval ((CL, k), M) ρ roots j)[u]'hu))) ∧
    (∀ u (hu : u ≤ (newRootsInterval ((CL, k), M) ρ roots j).length) (x : ℝ), x ∈ OpenInt roots j →
      (∀ (h : 0 < u), (newRootsInterval ((CL, k), M) ρ roots j)[u - 1]'(by omega) < x) →
      (∀ (h : u < (newRootsInterval ((CL, k), M) ρ roots j).length),
        x < (newRootsInterval ((CL, k), M) ρ roots j)[u]'h) →
      ∀ (i : ℕ) (hi : i < (ctxLcurr ((CL, k), M)).length),
        ((expandInterval ((CL, k), M) j).getD (2 * u) []).getD i 0 =
          realSign (evalU ((ctxLcurr ((CL, k), M))[i]'hi) ρ x)) := by
  set c : LiftCtx := ((CL, k), M)
  have hck : c.1.2 = k := rfl
  set nr := newRootsInterval c ρ roots j
  set rows := expandInterval c j
  obtain ⟨hnr_len', hnr_sorted', hnr_inI', hforU', hforP'⟩ := newRootsInterval_spec hCL hk hM hj
  set rks := activeRanks c j
  have hnr_len : nr.length = rks.length := hnr_len'
  have hnr_sorted : nr.Pairwise (· < ·) := hnr_sorted'
  have hnr_inI : ∀ x ∈ nr, x ∈ OpenInt roots j := hnr_inI'
  have hforU : ∀ u (hu : u < nr.length), ∃ p ∈ activeList c j,
      rootRank c j p = rks[u]'(by omega) ∧ activeRoot c ρ roots j p = nr[u]'hu := hforU'
  have hforP : ∀ p ∈ activeList c j, ∃ u, ∃ hu : u < nr.length,
      rks[u]'(by omega) = rootRank c j p ∧ nr[u]'hu = activeRoot c ρ roots j p := hforP'
  have hflat_len : ∀ n (f : ℕ → List (List ℕ)), (∀ u < n, (f u).length = 2) →
      ((List.range n).flatMap f).length = 2 * n := by
    intro n f hf
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
        ih (fun u hu => hf u (by omega)), hf n (Nat.lt_succ_self n)]
      omega
  have hflat_get : ∀ n (f : ℕ → List (List ℕ)), (∀ u < n, (f u).length = 2) →
      ∀ u (hu : u < n),
        (((List.range n).flatMap f).getD (2 * u) [] = (f u).getD 0 []) ∧
        (((List.range n).flatMap f).getD (2 * u + 1) [] = (f u).getD 1 []) := by
    intro n f hf
    induction n with
    | zero => intro u hu; omega
    | succ n ih =>
      intro u hu
      have hlen_pre : ((List.range n).flatMap f).length = 2 * n :=
        hflat_len n f (fun m hm => hf m (by omega))
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      by_cases hun : u < n
      · obtain ⟨h0, h1⟩ := ih (fun m hm => hf m (by omega)) u hun
        exact ⟨by rw [getD_append_left _ _ _ (by omega), h0],
               by rw [getD_append_left _ _ _ (by omega), h1]⟩
      · have h_eq : u = n := by omega
        subst h_eq
        exact ⟨by rw [getD_append_right _ _ _ (by omega), hlen_pre, Nat.sub_self],
               by rw [getD_append_right _ _ _ (by omega), hlen_pre, show 2 * u + 1 - 2 * u = 1 by omega]⟩
  set f : ℕ → List (List ℕ) := fun u =>
    [(ctxLcurr c).map (signOnSubInt c j u), (ctxLcurr c).map (signAtNewRoot c j u)]
  have hf2 : ∀ u < rks.length, (f u).length = 2 := fun _ _ => rfl
  have hrows_len : rows.length = 2 * nr.length + 1 := by
    unfold rows expandInterval
    rw [List.length_append, hflat_len rks.length f hf2, List.length_singleton, hnr_len]
  have hrows_width : ∀ row ∈ rows, row.length = (ctxLcurr c).length := by
    intro row hrow
    unfold rows expandInterval at hrow
    rcases List.mem_append.mp hrow with h1 | h2
    · obtain ⟨u, _, hrow'⟩ := List.mem_flatMap.mp h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow'
      rcases hrow' with rfl | rfl <;> simp
    · simp only [List.mem_singleton] at h2; subst h2; simp
  have hget_odd : ∀ u (hu : u < nr.length),
      rows.getD (2 * u + 1) [] = (ctxLcurr c).map (signAtNewRoot c j u) := by
    intro u hu
    have hu' : u < rks.length := by omega
    have hfl : ((List.range rks.length).flatMap f).length = 2 * rks.length := hflat_len _ f hf2
    change ((List.range rks.length).flatMap f ++ [(ctxLcurr c).map (signOnSubInt c j rks.length)]).getD (2 * u + 1) [] = _
    rw [getD_append_left _ _ _ (by omega), (hflat_get rks.length f hf2 u hu').2]
    rfl
  have hget_even : ∀ u (hu : u ≤ nr.length),
      rows.getD (2 * u) [] = (ctxLcurr c).map (signOnSubInt c j u) := by
    intro u hu
    have hfl : ((List.range rks.length).flatMap f).length = 2 * rks.length := hflat_len _ f hf2
    change ((List.range rks.length).flatMap f ++ [(ctxLcurr c).map (signOnSubInt c j rks.length)]).getD (2 * u) [] = _
    by_cases hlt : u < rks.length
    · rw [getD_append_left _ _ _ (by omega), (hflat_get rks.length f hf2 u hlt).1]
      rfl
    · have hueq : u = rks.length := by omega
      subst hueq
      rw [getD_append_right _ _ _ (by omega), hfl, Nat.sub_self]
      rfl
  have hcommon : ∀ (x : ℝ) (hx : x ∈ OpenInt roots j) (p : UPoly) (hp : p ∈ ctxLcurr c),
      (p.length < k → lookupPrev c (c.2.getD (2 * j) []) p = realSign (evalU p ρ x)) ∧
      (¬ p.length < k → lookupPrev c (ctxRow0 c) [lcU p] = 0 →
        lookupPrev c (c.2.getD (2 * j) []) (redU p) = realSign (evalU p ρ x)) ∧
      (¬ p.length < k → lookupPrev c (ctxRow0 c) [lcU p] ≠ 0 →
        oppSign (sL c j p) (sR c j p) = false →
        (if (sL c j p != 0) = true then sL c j p else sR c j p) = realSign (evalU p ρ x)) := by
    intro x hx p hp
    have hpCL : p ∈ CL := (List.mem_filter.mp hp).1
    have hple : p.length ≤ k := of_decide_eq_true (List.mem_filter.mp hp).2
    refine ⟨?_, ?_, ?_⟩
    · intro hlt
      exact lookupPrev_on_interval hM hj (openInt_left hj hx) hx.2
        (List.mem_filter.mpr ⟨hpCL, decide_eq_true (by rw [hck]; exact hlt)⟩)
    · intro hge hlc0
      have hpeq : p.length = k := by omega
      have hlc_prev : [lcU p] ∈ ctxLprev c :=
        List.mem_filter.mpr ⟨hCL.mem_lc p hpCL (by omega), decide_eq_true (by simp [hck]; omega)⟩
      rw [lookupPrev_row0_const hM hlc_prev] at hlc0
      have hred_prev : redU p ∈ ctxLprev c :=
        List.mem_filter.mpr ⟨hCL.mem_red p hpCL (by omega),
          decide_eq_true (by rw [length_redU, hck]; omega)⟩
      rw [lookupPrev_on_interval hM hj (openInt_left hj hx) hx.2 hred_prev,
        evalU_redU_of_lc_zero (by omega) ((realSign_eq_zero_iff _).mp hlc0)]
    · intro hge hlc_ne hnopp
      have hpeq : p.length = k := by omega
      have hlc_prev : [lcU p] ∈ ctxLprev c :=
        List.mem_filter.mpr ⟨hCL.mem_lc p hpCL (by omega), decide_eq_true (by simp [hck]; omega)⟩
      rw [lookupPrev_row0_const hM hlc_prev] at hlc_ne
      have hlc : evalM (lcU p) ρ ≠ 0 := fun h => hlc_ne ((realSign_eq_zero_iff _).mpr h)
      exact (nonactive_constant_sign hCL hk hM hj hp hpeq hlc hnopp x hx).1.symm
  refine ⟨hrows_len, hrows_width, ?_, ?_⟩
  · intro u hu i hi
    change (rows.getD (2 * u + 1) []).getD i 0 = realSign (evalU ((ctxLcurr c)[i]'hi) ρ (nr[u]'hu))
    rw [hget_odd u hu, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map]
    set p := (ctxLcurr c)[i]'hi
    have hp : p ∈ ctxLcurr c := List.getElem_mem hi
    have hnrI : nr[u]'hu ∈ OpenInt roots j := hnr_inI _ (List.getElem_mem hu)
    obtain ⟨hc1, hc2, hc3⟩ := hcommon (nr[u]'hu) hnrI p hp
    unfold signAtNewRoot
    by_cases hlt : p.length < k
    · rw [if_pos (by rw [hck]; exact hlt)]; exact hc1 hlt
    · rw [if_neg (by rw [hck]; exact hlt)]
      by_cases hlc0 : lookupPrev c (ctxRow0 c) [lcU p] = 0
      · rw [if_pos hlc0]; exact hc2 hlt hlc0
      · rw [if_neg hlc0]
        by_cases hopp : oppSign (sL c j p) (sR c j p) = true
        · rw [if_neg (by simp [hopp])]
          have hp_act : p ∈ activeList c j := by
            rw [activeList, List.mem_filter]
            have hple : p.length ≤ k := of_decide_eq_true (List.mem_filter.mp hp).2
            refine ⟨hp, ?_⟩
            unfold isActive
            simp [hck, show p.length = k by omega, hlc0, hopp]
          obtain ⟨q, hq_act, hqrk, hqα⟩ := hforU u hu
          have htarget : rks.getD u 0 = rks[u]'(by omega) :=
            List.getD_eq_getElem _ _ (by omega)
          dsimp only
          change (if rootRank c j p < rks.getD u 0 then sR c j p
            else if rootRank c j p = rks.getD u 0 then 0 else sL c j p) =
            realSign (evalU p ρ (nr[u]'hu))
          rw [htarget, ← hqrk, ← hqα]
          obtain ⟨_, hαp0, hLp, hRp⟩ := activeRoot_spec hCL hk hM hj hp_act
          obtain ⟨hαqI, _, _, _⟩ := activeRoot_spec hCL hk hM hj hq_act
          obtain ⟨hrk_lt, hrk_eq⟩ := rootRank_lt_iff hCL hk hM hj hp_act hq_act
          by_cases h1 : rootRank c j p < rootRank c j q
          · rw [if_pos h1]
            exact (hRp _ hαqI (hrk_lt.mp h1)).symm
          · rw [if_neg h1]
            by_cases h2 : rootRank c j p = rootRank c j q
            · rw [if_pos h2, ← hrk_eq.mp h2, hαp0, (realSign_eq_zero_iff _).2 rfl]
            · rw [if_neg h2]
              have h3 : activeRoot c ρ roots j q < activeRoot c ρ roots j p :=
                (rootRank_lt_iff hCL hk hM hj hq_act hp_act).1.mp (by change rootRank c j q < rootRank c j p; omega)
              exact (hLp _ hαqI h3).symm
        · have hnopp : oppSign (sL c j p) (sR c j p) = false := by
            cases h : oppSign (sL c j p) (sR c j p) <;> simp_all
          rw [if_pos (by simp [hnopp])]
          exact hc3 hlt hlc0 hnopp
  · intro u hu x hx hxL hxR i hi
    change (rows.getD (2 * u) []).getD i 0 = realSign (evalU ((ctxLcurr c)[i]'hi) ρ x)
    rw [hget_even u hu, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map]
    set p := (ctxLcurr c)[i]'hi
    have hp : p ∈ ctxLcurr c := List.getElem_mem hi
    obtain ⟨hc1, hc2, hc3⟩ := hcommon x hx p hp
    unfold signOnSubInt
    by_cases hlt : p.length < k
    · rw [if_pos (by rw [hck]; exact hlt)]; exact hc1 hlt
    · rw [if_neg (by rw [hck]; exact hlt)]
      by_cases hlc0 : lookupPrev c (ctxRow0 c) [lcU p] = 0
      · rw [if_pos hlc0]; exact hc2 hlt hlc0
      · rw [if_neg hlc0]
        by_cases hopp : oppSign (sL c j p) (sR c j p) = true
        · rw [if_neg (by simp [hopp])]
          have hp_act : p ∈ activeList c j := by
            rw [activeList, List.mem_filter]
            have hple : p.length ≤ k := of_decide_eq_true (List.mem_filter.mp hp).2
            refine ⟨hp, ?_⟩
            unfold isActive
            simp [hck, show p.length = k by omega, hlc0, hopp]
          obtain ⟨_, _, hLp, hRp⟩ := activeRoot_spec hCL hk hM hj hp_act
          obtain ⟨up, hup, hrkup, hαup⟩ := hforP p hp_act
          by_cases hu0 : u = 0
          · subst hu0
            rw [if_pos rfl]
            have hx_lt_nr0 : x < nr[0]'(by omega) := hxR (by omega)
            have hnr0_le : nr[0]'(by omega) ≤ nr[up]'hup := by
              rcases Nat.eq_zero_or_pos up with rfl | hpos
              · exact le_rfl
              · exact le_of_lt (pairwise_lt_getElem hnr_sorted (by omega) hup hpos)
            rw [hαup] at hnr0_le
            exact (hLp x hx (lt_of_lt_of_le hx_lt_nr0 hnr0_le)).symm
          · rw [if_neg hu0]
            have htarget : rks.getD (u - 1) 0 = rks[u - 1]'(by omega) :=
              List.getD_eq_getElem _ _ (by omega)
            have hrks_pw : rks.Pairwise (· < ·) := activeRanks_pairwise_lt c j
            change (if rootRank c j p ≤ rks.getD (u - 1) 0 then sR c j p else sL c j p) =
              realSign (evalU p ρ x)
            rw [htarget, ← hrkup]
            by_cases hle : rks[up]'(by omega) ≤ rks[u - 1]'(by omega)
            · rw [if_pos hle]
              have hup_le : up ≤ u - 1 := by
                by_contra hgt; push Not at hgt
                have := (List.pairwise_iff_getElem.mp hrks_pw)
                  (u - 1) up (by omega) (by omega) hgt
                omega
              have hα_le : nr[up]'hup ≤ nr[u - 1]'(by omega) := by
                rcases eq_or_lt_of_le hup_le with rfl | hlt'
                · exact le_rfl
                · exact le_of_lt (pairwise_lt_getElem hnr_sorted hup (by omega) hlt')
              have hx_gt : nr[u - 1]'(by omega) < x := hxL (by omega)
              rw [hαup] at hα_le
              exact (hRp x hx (lt_of_le_of_lt hα_le hx_gt)).symm
            · rw [if_neg hle]
              have hu_le_up : u ≤ up := by
                by_contra hlt'; push Not at hlt'
                have hup_le : up ≤ u - 1 := by omega
                rcases eq_or_lt_of_le hup_le with rfl | hlt''
                · exact hle le_rfl
                · exact hle (le_of_lt ((List.pairwise_iff_getElem.mp hrks_pw)
                    up (u - 1) (by omega) (by omega) hlt''))
              have hx_lt : x < nr[u]'(by omega) := hxR (by omega)
              have hnr_le : nr[u]'(by omega) ≤ nr[up]'hup := by
                rcases eq_or_lt_of_le hu_le_up with rfl | hlt'
                · exact le_rfl
                · exact le_of_lt (pairwise_lt_getElem hnr_sorted (by omega) hup hlt')
              rw [hαup] at hnr_le
              exact (hLp x hx (lt_of_lt_of_le hx_lt hnr_le)).symm
        · have hnopp : oppSign (sL c j p) (sR c j p) = false := by
            cases h : oppSign (sL c j p) (sR c j p) <;> simp_all
          rw [if_pos (by simp [hnopp])]
          exact hc3 hlt hlc0 hnopp
/- Stitch all expanded intervals and old roots together into liftTable_spec -/
lemma stitch_sign_table {L : List UPoly} {ρ : ℕ → ℝ}
    {oldRoots : List ℝ} (hold_sorted : oldRoots.Pairwise (· < ·))
    {newR : ℕ → List ℝ} {expM : ℕ → List (List ℕ)} {oldRow : ℕ → List ℕ}
    (hnew_sorted : ∀ j ≤ oldRoots.length, (newR j).Pairwise (· < ·))
    (hnew_inI : ∀ j ≤ oldRoots.length, ∀ x ∈ newR j, x ∈ OpenInt oldRoots j)
    (hexp_len : ∀ j ≤ oldRoots.length, (expM j).length = 2 * (newR j).length + 1)
    (hexp_w : ∀ j ≤ oldRoots.length, ∀ row ∈ expM j, row.length = L.length)
    (hold_w : ∀ j < oldRoots.length, (oldRow j).length = L.length)
    (hexp_root : ∀ j ≤ oldRoots.length, ∀ u (hu : u < (newR j).length) i (hi : i < L.length),
      ((expM j).getD (2 * u + 1) []).getD i 0 = realSign (evalU (L[i]'hi) ρ ((newR j)[u]'hu)))
    (hexp_int : ∀ j ≤ oldRoots.length, ∀ u (hu : u ≤ (newR j).length) (x : ℝ),
      x ∈ OpenInt oldRoots j →
      (∀ (h : 0 < u), (newR j)[u - 1]'(by omega) < x) →
      (∀ (h : u < (newR j).length), x < (newR j)[u]'h) →
      ∀ i (hi : i < L.length), ((expM j).getD (2 * u) []).getD i 0 = realSign (evalU (L[i]'hi) ρ x))
    (hold_root : ∀ j (hj : j < oldRoots.length) i (hi : i < L.length),
      (oldRow j).getD i 0 = realSign (evalU (L[i]'hi) ρ (oldRoots[j]'hj)))
    (hcomp : ∀ p ∈ L, (∃ x, evalU p ρ x ≠ 0) → ∀ x, evalU p ρ x = 0 →
      x ∈ oldRoots ∨ ∃ j ≤ oldRoots.length, x ∈ newR j)
    (hsound_old : ∀ r ∈ oldRoots, ∃ p ∈ L, (∃ x, evalU p ρ x ≠ 0) ∧ evalU p ρ r = 0)
    (hsound_new : ∀ j ≤ oldRoots.length, ∀ r ∈ newR j,
      ∃ p ∈ L, (∃ x, evalU p ρ x ≠ 0) ∧ evalU p ρ r = 0) :
    let allR := (List.range oldRoots.length).flatMap
      (fun j => newR j ++ [oldRoots.getD j 0]) ++ newR oldRoots.length
    let allM := (List.range oldRoots.length).flatMap
      (fun j => expM j ++ [oldRow j]) ++ expM oldRoots.length
    IsSignTable L ρ allR allM := by
  intro allR allM
  -- Helper: prefix up to k ≤ oldRoots.length
  let prefR : ℕ → List ℝ := fun m =>
    (List.range m).flatMap (fun j => newR j ++ [oldRoots.getD j 0])
  let prefM : ℕ → List (List ℕ) := fun m =>
    (List.range m).flatMap (fun j => expM j ++ [oldRow j])
  have hpref : ∀ m, (hm : m ≤ oldRoots.length) →
      (prefR m).Pairwise (· < ·) ∧
      (∀ x ∈ prefR m, ∀ (hm : m < oldRoots.length), x < oldRoots[m]'hm) ∧
      (∀ x ∈ prefR m, ∀ y ∈ newR m, x < y) ∧
      (prefM m).length = 2 * (prefR m).length ∧
      (∀ row ∈ prefM m, row.length = L.length) ∧
      (∀ r ∈ prefR m, ∃ p ∈ L, (∃ x, evalU p ρ x ≠ 0) ∧ evalU p ρ r = 0) ∧
      (∀ (j : ℕ) (hj : j < (prefR m).length) (i : ℕ) (hi : i < L.length),
        ((prefM m).getD (2 * j + 1) []).getD i 0 =
          realSign (evalU (L[i]'hi) ρ ((prefR m)[j]'hj))) ∧
      (∀ (j : ℕ) (hj : j < (prefR m).length) (x : ℝ),
        (∀ (h : 0 < j), (prefR m)[j - 1]'(by omega) < x) →
        x < (prefR m)[j]'hj →
        ∀ (i : ℕ) (hi : i < L.length),
          ((prefM m).getD (2 * j) []).getD i 0 = realSign (evalU (L[i]'hi) ρ x)) ∧
      (∀ (x : ℝ), x ∈ prefR m ↔
        (∃ j, ∃ (_ : j < m), x = oldRoots[j]'(by omega) ∨ x ∈ newR j)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨List.Pairwise.nil, fun _ h => (by cases h), fun _ h => (by cases h),
        rfl, fun _ h => (by cases h), fun _ h => (by cases h),
        fun _ h => by simp [prefR] at h, fun _ h => by simp [prefR] at h,
        fun _ => by simp [prefR]⟩
    | succ m ih =>
      intro hm
      obtain ⟨hsort, hlt_old, hlt_new, hlenM, hwM, hsound, hat_r, hon_i, hmem⟩ := ih (by omega)
      have hR_eq : prefR (m + 1) = prefR m ++ (newR m ++ [oldRoots[m]'(by omega)]) := by
        simp only [prefR, List.range_succ, List.flatMap_append, List.flatMap_singleton]
        rw [List.getD_eq_getElem _ _ (by omega)]
      have hM_eq : prefM (m + 1) = prefM m ++ (expM m ++ [oldRow m]) := by
        simp only [prefM, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hnr_lt_old : ∀ y ∈ newR m, y < oldRoots[m]'(by omega) :=
        fun y hy => (hnew_inI m (by omega) y hy).2 (by omega)
      have hsort_tail : (newR m ++ [oldRoots[m]'(by omega)]).Pairwise (· < ·) := by
        rw [List.pairwise_append]
        exact ⟨hnew_sorted m (by omega), List.pairwise_singleton _ _,
          fun y hy z hz => by simp only [List.mem_singleton] at hz; subst hz; exact hnr_lt_old y hy⟩
      have hsort' : (prefR (m + 1)).Pairwise (· < ·) := by
        rw [hR_eq, List.pairwise_append]
        refine ⟨hsort, hsort_tail, fun x hx y hy => ?_⟩
        rcases List.mem_append.mp hy with hy1 | hy2
        · exact hlt_new x hx y hy1
        · simp only [List.mem_singleton] at hy2; subst hy2; exact hlt_old x hx (by omega)
      have hlt_old' : ∀ x ∈ prefR (m + 1), ∀ (hm' : m + 1 < oldRoots.length),
          x < oldRoots[m + 1]'hm' := by
        intro x hx hm'
        have hstep : oldRoots[m]'(by omega) < oldRoots[m + 1]'hm' :=
          pairwise_lt_getElem hold_sorted (by omega) hm' (by omega)
        rw [hR_eq] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact lt_trans (hlt_old x h1 (by omega)) hstep
        · rcases List.mem_append.mp h2 with h2a | h2b
          · exact lt_trans (hnr_lt_old x h2a) hstep
          · simp only [List.mem_singleton] at h2b; subst h2b; exact hstep
      have hlt_new' : ∀ x ∈ prefR (m + 1), ∀ y ∈ newR (m + 1), x < y := by
        intro x hx y hy
        have hy_gt : oldRoots[m]'(by omega) < y := openInt_left hm (hnew_inI (m + 1) hm y hy) (by omega)
        rw [hR_eq] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact lt_trans (hlt_old x h1 (by omega)) hy_gt
        · rcases List.mem_append.mp h2 with h2a | h2b
          · exact lt_trans (hnr_lt_old x h2a) hy_gt
          · simp only [List.mem_singleton] at h2b; subst h2b; exact hy_gt
      have hlenM' : (prefM (m + 1)).length = 2 * (prefR (m + 1)).length := by
        rw [hM_eq, hR_eq, List.length_append, List.length_append, List.length_append,
          List.length_append, List.length_singleton, List.length_singleton,
          hlenM, hexp_len m (by omega)]
        omega
      have hwM' : ∀ row ∈ prefM (m + 1), row.length = L.length := by
        intro row hrow
        rw [hM_eq] at hrow
        rcases List.mem_append.mp hrow with h1 | h2
        · exact hwM row h1
        · rcases List.mem_append.mp h2 with h2a | h2b
          · exact hexp_w m (by omega) row h2a
          · simp only [List.mem_singleton] at h2b; subst h2b; exact hold_w m (by omega)
      have hsound' : ∀ r ∈ prefR (m + 1), ∃ p ∈ L, (∃ x, evalU p ρ x ≠ 0) ∧ evalU p ρ r = 0 := by
        intro r hr
        rw [hR_eq] at hr
        rcases List.mem_append.mp hr with h1 | h2
        · exact hsound r h1
        · rcases List.mem_append.mp h2 with h2a | h2b
          · exact hsound_new m (by omega) r h2a
          · simp only [List.mem_singleton] at h2b; subst h2b
            exact hsound_old _ (List.getElem_mem (by omega))
      have hmem' : ∀ x, x ∈ prefR (m + 1) ↔
          ∃ j, ∃ (_ : j < m + 1), x = oldRoots[j]'(by omega) ∨ x ∈ newR j := by
        intro x
        rw [hR_eq, List.mem_append, List.mem_append, List.mem_singleton, hmem]
        constructor
        · rintro (⟨j, hj, h⟩ | (h | rfl))
          · exact ⟨j, by omega, h⟩
          · exact ⟨m, Nat.lt_succ_self m, Or.inr h⟩
          · exact ⟨m, Nat.lt_succ_self m, Or.inl rfl⟩
        · rintro ⟨j, hj, h⟩
          by_cases hjm : j < m
          · exact Or.inl ⟨j, hjm, h⟩
          · have : j = m := by omega
            subst this
            rcases h with rfl | h
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl h)
      -- Helper for last element of prefR m when m > 0:
      have hlast_pref : ∀ (hpos : 0 < m), ∃ hne : 0 < (prefR m).length,
          (prefR m)[(prefR m).length - 1]'(by omega) = oldRoots[m - 1]'(by omega) := by
        intro hpos
        have hm' : m = (m - 1) + 1 := by omega
        have hEq : prefR m = prefR (m - 1) ++ (newR (m - 1) ++ [oldRoots[m - 1]'(by omega)]) := by
          conv_lhs => rw [hm']
          simp only [prefR, List.range_succ, List.flatMap_append, List.flatMap_singleton]
          rw [List.getD_eq_getElem _ _ (by omega)]
        have hlen_pos : 0 < (prefR m).length := by rw [hEq]; simp
        refine ⟨hlen_pos, ?_⟩
        have hidx : (prefR m).length - 1 = (prefR (m - 1)).length + (newR (m - 1)).length := by
          rw [hEq]; simp
        have hge1 : (prefR (m - 1)).length ≤ (prefR m).length - 1 := by omega
        have hge1 : (prefR (m - 1)).length ≤ (prefR m).length - 1 := by omega
        have hcast : (prefR m)[(prefR m).length - 1]'(by omega) =
            (prefR (m - 1) ++ (newR (m - 1) ++ [oldRoots[m - 1]'(by omega)]))[(prefR m).length - 1]'(by rw [← hEq]; omega) := by
          congr 1
        rw [hcast, List.getElem_append_right hge1]
        have hsub : (prefR m).length - 1 - (prefR (m - 1)).length = (newR (m - 1)).length := by omega
        simp [hsub]
      -- Now verify hat_r' and hon_i':
      set P := (prefR m).length
      set N := (newR m).length
      have hlenR' : (prefR (m + 1)).length = P + N + 1 := by
        rw [hR_eq]; simp [P, N]; omega
      have hgetR_lt : ∀ j (hj : j < P), (prefR (m + 1))[j]'(by omega) = (prefR m)[j]'hj := by
        intro j hj
        have h1 : (prefR (m + 1)).getD j 0 = (prefR m).getD j 0 := by
          rw [hR_eq, getD_append_left _ _ _ hj]
        rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj] at h1
      have hgetR_mid : ∀ u (hu : u < N),
          (prefR (m + 1))[P + u]'(by omega) = (newR m)[u]'hu := by
        intro u hu
        have h1 : (prefR (m + 1)).getD (P + u) 0 = (newR m).getD u 0 := by
          rw [hR_eq, getD_append_right _ _ _ (by omega), show P + u - P = u by omega,
            getD_append_left _ _ _ hu]
        rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hu] at h1
      have hgetR_end : (prefR (m + 1))[P + N]'(by omega) = oldRoots[m]'(by omega) := by
        have h1 : (prefR (m + 1)).getD (P + N) 0 = oldRoots[m]'(by omega) := by
          rw [hR_eq, getD_append_right _ _ _ (by omega), show P + N - P = N by omega,
            getD_append_right _ _ _ (le_refl N), Nat.sub_self]; rfl
        rwa [List.getD_eq_getElem _ _ (by omega)] at h1
      have hgetM_lt : ∀ t (ht : t < 2 * P), (prefM (m + 1)).getD t [] = (prefM m).getD t [] := by
        intro t ht
        rw [hM_eq, getD_append_left _ _ _ (by omega)]
      have hgetM_mid : ∀ t (ht : t < 2 * N + 1),
          (prefM (m + 1)).getD (2 * P + t) [] = (expM m).getD t [] := by
        intro t ht
        have hexp_l := hexp_len m (by omega)
        rw [hM_eq, getD_append_right _ _ _ (by omega), hlenM,
          show 2 * P + t - 2 * P = t by omega, getD_append_left _ _ _ (by omega)]
      have hgetM_end : (prefM (m + 1)).getD (2 * (P + N) + 1) [] = oldRow m := by
        have hexp_l := hexp_len m (by omega)
        rw [hM_eq, getD_append_right _ _ _ (by omega), hlenM,
          show 2 * (P + N) + 1 - 2 * P = 2 * N + 1 by omega,
          getD_append_right _ _ _ (by omega), hexp_l, Nat.sub_self]; rfl
      refine ⟨hsort', hlt_old', hlt_new', hlenM', hwM', hsound', ?_, ?_, hmem'⟩
      · intro j hj i hi
        by_cases hjP : j < P
        · rw [hgetM_lt (2 * j + 1) (by omega), hgetR_lt j hjP]
          exact hat_r j hjP i hi
        · by_cases hjPN : j < P + N
          · set u := j - P
            have hj_eq : j = P + u := by omega
            have hu : u < N := by omega
            have h2j : 2 * j + 1 = 2 * P + (2 * u + 1) := by omega
            rw [h2j, hgetM_mid (2 * u + 1) (by omega)]
            have hr_eq : (prefR (m + 1))[j]'hj = (newR m)[u]'hu := by
              have h1 : (prefR (m + 1))[j]'hj = (prefR (m + 1))[P + u]'(by omega) := by congr 1
              rw [h1]; exact hgetR_mid u hu
            rw [hr_eq]
            exact hexp_root m (by omega) u hu i hi
          · have hjeq : j = P + N := by omega
            have h2j : 2 * j + 1 = 2 * (P + N) + 1 := by omega
            rw [h2j, hgetM_end]
            have hr_eq : (prefR (m + 1))[j]'hj = oldRoots[m]'(by omega) := by
              have h1 : (prefR (m + 1))[j]'hj = (prefR (m + 1))[P + N]'(by omega) := by congr 1
              rw [h1]; exact hgetR_end
            rw [hr_eq]
            exact hold_root m (by omega) i hi
      · intro j hj x hxL hxR i hi
        by_cases hjP : j < P
        · rw [hgetM_lt (2 * j) (by omega)]
          apply hon_i j hjP x
          · intro hpos
            have := hxL hpos
            rwa [hgetR_lt (j - 1) (by omega)] at this
          · rwa [hgetR_lt j hjP] at hxR
        · set u := j - P
          have hj_eq : j = P + u := by omega
          have hu : u ≤ N := by omega
          have hx_inI : x ∈ OpenInt oldRoots m := by
            apply openInt_mk (by omega)
            · intro hm_pos
              obtain ⟨hPpos, hlast⟩ := hlast_pref hm_pos
              have hlt1 : (prefR (m + 1))[P - 1]'(by omega) ≤ (prefR (m + 1))[j - 1]'(by omega) := by
                rcases eq_or_lt_of_le (show P - 1 ≤ j - 1 by omega) with heq | hlt
                · simp [heq]
                · exact le_of_lt (pairwise_lt_getElem hsort' (by omega) (by omega) hlt)
              have hlt2 : (prefR (m + 1))[j - 1]'(by omega) < x := hxL (by omega)
              rw [hgetR_lt (P - 1) (by omega), hlast] at hlt1
              linarith
            · intro _
              have hle1 : (prefR (m + 1))[j]'hj ≤ (prefR (m + 1))[P + N]'(by omega) := by
                rcases eq_or_lt_of_le (show j ≤ P + N by omega) with heq | hlt
                · simp [heq]
                · exact le_of_lt (pairwise_lt_getElem hsort' hj (by omega) hlt)
              rw [hgetR_end] at hle1
              linarith
          have h2j : 2 * j = 2 * P + 2 * u := by omega
          rw [h2j, hgetM_mid (2 * u) (by omega)]
          apply hexp_int m (by omega) u hu x hx_inI
          · intro hu_pos
            have := hxL (by omega)
            have hidx : j - 1 = P + (u - 1) := by omega
            have hr_eq : (prefR (m + 1))[j - 1]'(by omega) = (newR m)[u - 1]'(by omega) := by
              have h1 : (prefR (m + 1))[j - 1]'(by omega) = (prefR (m + 1))[P + (u - 1)]'(by omega) := by
                congr 1
              rw [h1]; exact hgetR_mid (u - 1) (by omega)
            rwa [hr_eq] at this
          · intro hu_lt
            have hr_eq : (prefR (m + 1))[j]'hj = (newR m)[u]'hu_lt := by
              have h1 : (prefR (m + 1))[j]'hj = (prefR (m + 1))[P + u]'(by omega) := by congr 1
              rw [h1]; exact hgetR_mid u hu_lt
            rwa [hr_eq] at hxR
  -- Now append the final interval m = oldRoots.length!
  set M₀ := oldRoots.length
  obtain ⟨hsort, _, hlt_new, hlenM, hwM, hsound, hat_r, hon_i, hmem⟩ := hpref M₀ le_rfl
  set P := (prefR M₀).length
  set N := (newR M₀).length
  have hallR_eq : allR = prefR M₀ ++ newR M₀ := rfl
  have hallM_eq : allM = prefM M₀ ++ expM M₀ := rfl
  have hsort_all : allR.Pairwise (· < ·) := by
    rw [hallR_eq, List.pairwise_append]
    exact ⟨hsort, hnew_sorted M₀ le_rfl, hlt_new⟩
  have hrows_len : allM.length = 2 * allR.length + 1 := by
    rw [hallM_eq, hallR_eq, List.length_append, List.length_append, hlenM, hexp_len M₀ le_rfl]
    omega
  have hrow_w : ∀ row ∈ allM, row.length = L.length := by
    intro row hrow
    rw [hallM_eq] at hrow
    rcases List.mem_append.mp hrow with h1 | h2
    · exact hwM row h1
    · exact hexp_w M₀ le_rfl row h2
  have hcomp_all : ∀ p ∈ L, (∃ x, evalU p ρ x ≠ 0) → ∀ x, evalU p ρ x = 0 → x ∈ allR := by
    intro p hp hnz x hx
    rw [hallR_eq, List.mem_append, hmem]
    rcases hcomp p hp hnz x hx with hold | ⟨j, hj, hnew⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hold
      exact Or.inl ⟨j, hj, Or.inl rfl⟩
    · by_cases hjm : j < M₀
      · exact Or.inl ⟨j, hjm, Or.inr hnew⟩
      · have : j = M₀ := by omega
        subst this; exact Or.inr hnew
  have hsound_all : ∀ r ∈ allR, ∃ p ∈ L, (∃ x, evalU p ρ x ≠ 0) ∧ evalU p ρ r = 0 := by
    intro r hr
    rw [hallR_eq] at hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact hsound r h1
    · exact hsound_new M₀ le_rfl r h2
  have hlast_M0 : ∀ (hpos : 0 < M₀), ∃ hne : 0 < P,
      (prefR M₀)[P - 1]'(by omega) = oldRoots[M₀ - 1]'(by omega) := by
    intro hpos
    have hm' : M₀ = (M₀ - 1) + 1 := by omega
    have hEq : prefR M₀ = prefR (M₀ - 1) ++ (newR (M₀ - 1) ++ [oldRoots[M₀ - 1]'(by omega)]) := by
      conv_lhs => rw [hm']
      simp only [prefR, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [List.getD_eq_getElem _ _ (by omega)]
    have hlen_pos : 0 < P := by dsimp only [P]; rw [hEq]; simp
    refine ⟨hlen_pos, ?_⟩
    have hidx : P - 1 = (prefR (M₀ - 1)).length + (newR (M₀ - 1)).length := by
      dsimp only [P]; rw [hEq]; simp
    have hge1 : (prefR (M₀ - 1)).length ≤ P - 1 := by omega
    have hcast : (prefR M₀)[P - 1]'(by omega) =
        (prefR (M₀ - 1) ++ (newR (M₀ - 1) ++ [oldRoots[M₀ - 1]'(by omega)]))[P - 1]'(by rw [← hEq]; omega) := by
      congr 1
    rw [hcast, List.getElem_append_right hge1]
    have hsub : P - 1 - (prefR (M₀ - 1)).length = (newR (M₀ - 1)).length := by omega
    simp [hsub]
  have hallR_get_lt : ∀ j (hj : j < P), allR[j]'(by rw [hallR_eq, List.length_append]; omega) = (prefR M₀)[j]'hj := by
    intro j hj
    have h1 : allR.getD j 0 = (prefR M₀).getD j 0 := by rw [hallR_eq, getD_append_left _ _ _ hj]
    rwa [List.getD_eq_getElem _ _ (by rw [hallR_eq, List.length_append]; omega),
      List.getD_eq_getElem _ _ hj] at h1
  have hallR_get_ge : ∀ j (hj : P ≤ j) (hj' : j < P + N),
      allR[j]'(by rw [hallR_eq, List.length_append]; omega) = (newR M₀)[j - P]'(by omega) := by
    intro j hj hj'
    have h1 : allR.getD j 0 = (newR M₀).getD (j - P) 0 := by
      rw [hallR_eq, getD_append_right _ _ _ hj]
    rwa [List.getD_eq_getElem _ _ (by rw [hallR_eq, List.length_append]; omega),
      List.getD_eq_getElem _ _ (by omega)] at h1
  refine ⟨hsort_all, hcomp_all, hsound_all, hrows_len, hrow_w, ?_, ?_⟩
  · intro j hj i hi
    have hj_len : allR.length = P + N := by rw [hallR_eq, List.length_append]
    by_cases hjP : j < P
    · have hgetM : allM.getD (2 * j + 1) [] = (prefM M₀).getD (2 * j + 1) [] := by
        rw [hallM_eq, getD_append_left _ _ _ (by omega)]
      rw [hgetM, hallR_get_lt j hjP]
      exact hat_r j hjP i hi
    · set u := j - P
      have hu : u < N := by omega
      have hgetM : allM.getD (2 * j + 1) [] = (expM M₀).getD (2 * u + 1) [] := by
        rw [hallM_eq, getD_append_right _ _ _ (by omega), hlenM,
          show 2 * j + 1 - 2 * P = 2 * u + 1 by omega]
      rw [hgetM, hallR_get_ge j (by omega) (by omega)]
      exact hexp_root M₀ le_rfl u hu i hi
  · intro j hj x hxL hxR i hi
    have hj_len : allR.length = P + N := by rw [hallR_eq, List.length_append]
    by_cases hjP : j < P
    · have hgetM : allM.getD (2 * j) [] = (prefM M₀).getD (2 * j) [] := by
        rw [hallM_eq, getD_append_left _ _ _ (by omega)]
      rw [hgetM]
      apply hon_i j hjP x
      · intro hpos
        have := hxL hpos
        rwa [hallR_get_lt (j - 1) (by omega)] at this
      · have := hxR (by omega)
        rwa [hallR_get_lt j hjP] at this
    · set u := j - P
      have hu : u ≤ N := by omega
      have hgetM : allM.getD (2 * j) [] = (expM M₀).getD (2 * u) [] := by
        rw [hallM_eq, getD_append_right _ _ _ (by omega), hlenM,
          show 2 * j - 2 * P = 2 * u by omega]
      rw [hgetM]
      have hx_inI : x ∈ OpenInt oldRoots M₀ := by
        apply openInt_mk le_rfl
        · intro hpos
          obtain ⟨hPpos, hlast⟩ := hlast_M0 hpos
          have hle1 : allR[P - 1]'(by omega) ≤ allR[j - 1]'(by omega) := by
            rcases eq_or_lt_of_le (show P - 1 ≤ j - 1 by omega) with heq | hlt
            · simp [heq]
            · exact le_of_lt (pairwise_lt_getElem hsort_all (by omega) (by omega) hlt)
          have hlt2 : allR[j - 1]'(by omega) < x := hxL (by omega)
          rw [hallR_get_lt (P - 1) (by omega), hlast] at hle1
          linarith
        · intro h; omega
      apply hexp_int M₀ le_rfl u hu x hx_inI
      · intro hpos
        have := hxL (by omega)
        rw [hallR_get_ge (j - 1) (by omega) (by omega)] at this
        have hsub : j - 1 - P = u - 1 := by omega
        have heq : (newR M₀)[j - 1 - P]'(by omega) = (newR M₀)[u - 1]'(by omega) := by congr 1
        rwa [heq] at this
      · intro hlt
        have := hxR (by omega)
        rwa [hallR_get_ge j (by omega) (by omega)] at this
lemma liftTable_spec {CL : List UPoly} {k : ℕ} {M : List (List ℕ)}
    {ρ : ℕ → ℝ} {roots : List ℝ}
    (hCL : IsClosed CL) (hk : 2 ≤ k)
    (hM : IsSignTable (ctxLprev ((CL, k), M)) ρ roots M) :
    ∃ roots' : List ℝ, IsSignTable (ctxLcurr ((CL, k), M)) ρ roots' (liftTable CL k M) := by
  set c : LiftCtx := ((CL, k), M)
  have hck : c.1.2 = k := rfl
  have hnr : ctxNumRoots c = roots.length := by
    unfold ctxNumRoots; rw [hM.rows_len]; omega
  refine ⟨(List.range roots.length).flatMap
      (fun j => newRootsInterval c ρ roots j ++ [roots.getD j 0]) ++
      newRootsInterval c ρ roots roots.length, ?_⟩
  unfold liftTable
  change IsSignTable (ctxLcurr c) ρ _
    ((List.range (ctxNumRoots c)).flatMap (fun j => expandInterval c j ++ [rootRowNew c j]) ++
      expandInterval c (ctxNumRoots c))
  rw [hnr]
  apply stitch_sign_table hM.roots_sorted
    (newR := newRootsInterval c ρ roots)
    (expM := expandInterval c)
    (oldRow := rootRowNew c)
  · intro j hj; exact (newRootsInterval_spec hCL hk hM hj).2.1
  · intro j hj; exact (newRootsInterval_spec hCL hk hM hj).2.2.1
  · intro j hj; exact (expandInterval_spec hCL hk hM hj).1
  · intro j hj; exact (expandInterval_spec hCL hk hM hj).2.1
  · intro j _; simp [rootRowNew]
  · intro j hj; exact (expandInterval_spec hCL hk hM hj).2.2.1
  · intro j hj; exact (expandInterval_spec hCL hk hM hj).2.2.2
  · intro j hj i hi
    simp only [rootRowNew]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
    exact signAtRoot_spec hCL hk hM hj (List.getElem_mem hi)
  · intro p hp hnz x hx
    by_cases hmem : x ∈ roots
    · exact Or.inl hmem
    · right
      set j := (roots.filter (fun r => decide (r < x))).length
      have hj : j ≤ roots.length := List.length_filter_le _ _
      have hfilt_prefix : ∀ (rs : List ℝ), rs.Pairwise (· < ·) → x ∉ rs →
          let m := (rs.filter (fun r => decide (r < x))).length
          (∀ i (hi : i < rs.length), i < m → rs[i]'hi < x) ∧
          (∀ i (hi : i < rs.length), m ≤ i → x < rs[i]'hi) := by
        intro rs hrs hxnot
        induction rs with
        | nil => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
        | cons r ts ih =>
          have hts := (List.pairwise_cons.mp hrs).2
          have hrall := (List.pairwise_cons.mp hrs).1
          have hxts : x ∉ ts := fun h => hxnot (List.mem_cons_of_mem _ h)
          have hxr : r ≠ x := fun h => hxnot (h ▸ List.mem_cons_self ..)
          obtain ⟨ihL, ihR⟩ := ih hts hxts
          rcases lt_or_gt_of_ne hxr with hlt | hgt
          · have hm_eq : ((r :: ts).filter (fun w => decide (w < x))).length =
                (ts.filter (fun w => decide (w < x))).length + 1 := by
              simp [List.filter_cons, hlt]
            constructor
            · intro i hi him
              rw [hm_eq] at him
              cases i with
              | zero => exact hlt
              | succ i' => exact ihL i' (by simpa using hi) (by omega)
            · intro i hi him
              rw [hm_eq] at him
              cases i with
              | zero => omega
              | succ i' => exact ihR i' (by simpa using hi) (by omega)
          · have hm_eq : ((r :: ts).filter (fun w => decide (w < x))).length = 0 := by
              have hnone : ts.filter (fun w => decide (w < x)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro w hw
                simp [not_lt.mpr (le_of_lt (lt_trans hgt (hrall w hw)))]
              simp [List.filter_cons, not_lt.mpr (le_of_lt hgt), hnone]
            constructor
            · intro i _ him; rw [hm_eq] at him; omega
            · intro i hi _
              cases i with
              | zero => exact hgt
              | succ i' => exact lt_trans hgt (hrall _ (List.getElem_mem (by simpa using hi)))
      obtain ⟨hL, hR⟩ := hfilt_prefix roots hM.roots_sorted hmem
      have hxI : x ∈ OpenInt roots j :=
        openInt_mk hj (fun h => hL (j - 1) (by omega) (by omega)) (fun h => hR j h le_rfl)
      refine ⟨j, hj, ?_⟩
      have hpCL : p ∈ CL := (List.mem_filter.mp hp).1
      have hple : p.length ≤ k := of_decide_eq_true (List.mem_filter.mp hp).2
      by_cases hplt : p.length < k
      · exfalso
        exact hmem (hM.roots_complete p
          (List.mem_filter.mpr ⟨hpCL, decide_eq_true (by rw [hck]; exact hplt)⟩) hnz x hx)
      · have hpeq : p.length = k := by omega
        by_cases hlc0 : evalM (lcU p) ρ = 0
        · exfalso
          have hred_prev : redU p ∈ ctxLprev c :=
            List.mem_filter.mpr ⟨hCL.mem_red p hpCL (by omega),
              decide_eq_true (by rw [length_redU, hck]; omega)⟩
          have heq := evalU_redU_of_lc_zero (u := p) (by omega) hlc0
          exact hmem (hM.roots_complete (redU p) hred_prev
            (by obtain ⟨y, hy⟩ := hnz; exact ⟨y, by rw [heq]; exact hy⟩)
            x (by rw [heq]; exact hx))
        · by_cases hopp : oppSign (sL c j p) (sR c j p) = true
          · have hp_act : p ∈ activeList c j := by
              rw [activeList, List.mem_filter]
              have hlc_prev : [lcU p] ∈ ctxLprev c :=
                List.mem_filter.mpr ⟨hCL.mem_lc p hpCL (by omega),
                  decide_eq_true (by simp [hck]; omega)⟩
              refine ⟨hp, ?_⟩
              unfold isActive
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, hck]
              refine ⟨⟨hpeq, ?_⟩, hopp⟩
              rw [lookupPrev_row0_const hM hlc_prev]
              intro h0; exact hlc0 ((realSign_eq_zero_iff _).mp h0)
            obtain ⟨u, hu, _, hαu⟩ := (newRootsInterval_spec hCL hk hM hj).2.2.2.2 p hp_act
            obtain ⟨_, _, hLp, hRp⟩ := activeRoot_spec hCL hk hM hj hp_act
            have hx_eq : x = activeRoot c ρ roots j p := by
              have hsL_c : sL ((CL, k), M) j p = sL c j p := rfl
              have hsR_c : sR ((CL, k), M) j p = sR c j p := rfl
              rcases lt_trichotomy x (activeRoot c ρ roots j p) with hlt | heq | hgt
              · have hs := hLp x hxI hlt
                rw [hx, (realSign_eq_zero_iff _).2 rfl, hsL_c] at hs
                rcases (oppSign_iff _ _).mp hopp with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
              · exact heq
              · have hs := hRp x hxI hgt
                rw [hx, (realSign_eq_zero_iff _).2 rfl, hsR_c] at hs
                rcases (oppSign_iff _ _).mp hopp with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
            rw [hx_eq, ← hαu]
            exact List.getElem_mem hu
          · exfalso
            have hnopp : oppSign (sL c j p) (sR c j p) = false := by
              cases h : oppSign (sL c j p) (sR c j p) <;> simp_all
            exact (nonactive_constant_sign hCL hk hM hj hp hpeq hlc0 hnopp x hxI).2 hx
  · intro r hr
    obtain ⟨p, hp_prev, hnz, hroot⟩ := hM.roots_sound r hr
    have hpCL : p ∈ CL := (List.mem_filter.mp hp_prev).1
    have hplt : p.length < k := of_decide_eq_true (List.mem_filter.mp hp_prev).2
    exact ⟨p, List.mem_filter.mpr ⟨hpCL, decide_eq_true (by rw [hck]; omega)⟩, hnz, hroot⟩
  · intro j hj r hr
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨p, hp_act, _, hαp⟩ := (newRootsInterval_spec hCL hk hM hj).2.2.2.1 u hu
    obtain ⟨_, hroot, _, _⟩ := activeRoot_spec hCL hk hM hj hp_act
    have hp_curr : p ∈ ctxLcurr c := (List.mem_filter.mp hp_act).1
    have hact := (List.mem_filter.mp hp_act).2
    unfold isActive at hact
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, hck] at hact
    have hpCL : p ∈ CL := (List.mem_filter.mp hp_curr).1
    have hlc_prev : [lcU p] ∈ ctxLprev c :=
      List.mem_filter.mpr ⟨hCL.mem_lc p hpCL (by omega), decide_eq_true (by simp [hck]; omega)⟩
    have hlc : evalM (lcU p) ρ ≠ 0 := by
      intro h0; exact hact.1.2 (by rw [lookupPrev_row0_const hM hlc_prev, h0, realSign_eq_zero_iff])
    obtain ⟨B, hB⟩ := evalU_sign_atTop (u := p) (by omega) hlc
    refine ⟨p, hp_curr, ⟨B + 1, ?_⟩, hαp ▸ hroot⟩
    intro h0
    have hs := hB (B + 1) (by linarith)
    rw [h0, (realSign_eq_zero_iff _).2 rfl] at hs
    exact hlc ((realSign_eq_zero_iff _).mp hs.symm)
lemma buildSignTable_spec {CL : List UPoly} (hCL : IsClosed CL) (ρ : ℕ → ℝ) :
    let consts := CL.filter (fun u => decide (u.length ≤ 1))
    let σ := consts.map (fun u => realSign (evalM (u.getD 0 []) ρ))
    ∃ roots : List ℝ, IsSignTable CL ρ roots (buildSignTable CL σ) := by
  intro consts σ
  have hstep : ∀ n : ℕ,
      ∃ roots : List ℝ,
        IsSignTable (CL.filter (fun u => decide (u.length ≤ n + 1))) ρ roots
          (n.rec (motive := fun _ => List (List ℕ)) [σ] (fun m acc => liftTable CL (m + 2) acc)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨[], ⟨List.Pairwise.nil, ?_, fun _ h => (by cases h), rfl, ?_, fun _ h => (by cases h), ?_⟩⟩
      · intro p hp hnz x hx
        have hle : p.length ≤ 1 := of_decide_eq_true (List.mem_filter.mp hp).2
        obtain ⟨y, hy⟩ := hnz
        rw [evalU_eq_const hle ρ y, ← evalU_eq_const hle ρ x, hx] at hy
        exact absurd rfl hy
      · intro row hrow
        change row ∈ [σ] at hrow
        simp only [List.mem_singleton] at hrow
        subst hrow
        simp only [σ, consts, List.length_map]
      · intro j hj x _ _ i hi
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0
        change ([σ].getD (2 * 0) []).getD i 0 = _
        simp only [Nat.mul_zero, List.getD_cons_zero]
        have hi' : i < consts.length := hi
        rw [List.getD_eq_getElem _ _ (by simp [σ, hi'])]
        simp only [σ, List.getElem_map]
        have hle : consts[i].length ≤ 1 :=
          of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hi')).2
        rw [evalU_eq_const hle ρ x]
    | succ n ih =>
      obtain ⟨roots, hM⟩ := ih
      have hprev_eq : ctxLprev ((CL, n + 2),
          n.rec (motive := fun _ => List (List ℕ)) [σ] (fun m acc => liftTable CL (m + 2) acc)) =
          CL.filter (fun u => decide (u.length ≤ n + 1)) := by
        unfold ctxLprev
        apply List.filter_congr
        intro u _
        simp only [decide_eq_decide]
        omega
      rw [← hprev_eq] at hM
      obtain ⟨roots', hM'⟩ := liftTable_spec hCL (by omega) hM
      exact ⟨roots', hM'⟩
  obtain ⟨roots, hM⟩ := hstep (maxLen CL - 1)
  have hfilt_all : CL.filter (fun u => decide (u.length ≤ (maxLen CL - 1) + 1)) = CL := by
    rw [List.filter_eq_self]
    intro u hu
    have hle := le_maxLen hu
    exact decide_eq_true (by omega)
  rw [hfilt_all] at hM
  exact ⟨roots, hM⟩
/- Section 3: DNF Operations, Quantifier Elimination, and Correctness -/
abbrev Lit := MPoly × ℕ
abbrev Clause := List Lit
abbrev DNF := List Clause
def evalLit (l : Lit) (ρ : ℕ → ℝ) : Prop := realSign (evalM l.1 ρ) = l.2
def evalClause (c : Clause) (ρ : ℕ → ℝ) : Prop := ∀ l ∈ c, evalLit l ρ
def evalDNF (d : DNF) (ρ : ℕ → ℝ) : Prop := ∃ c ∈ d, evalClause c ρ
def botDNF : DNF := []
def topDNF : DNF := [ [] ]
def eq0DNF (p : MPoly) : DNF := [ [(p, 0)] ]
def le0DNF (p : MPoly) : DNF := [ [(p, 0)], [(p, 2)] ]
def orDNF (d₁ d₂ : DNF) : DNF := d₁ ++ d₂
def andDNF (d₁ d₂ : DNF) : DNF := d₁.flatMap fun c₁ => d₂.map fun c₂ => c₁ ++ c₂
def notLit (l : Lit) : DNF :=
  if l.2 = 0 then [ [(l.1, 1)], [(l.1, 2)] ]
  else if l.2 = 1 then [ [(l.1, 0)], [(l.1, 2)] ]
  else if l.2 = 2 then [ [(l.1, 0)], [(l.1, 1)] ]
  else [ [] ]
def notClause (c : Clause) : DNF :=
  c.foldl (fun acc l => orDNF acc (notLit l)) []
def notDNF (d : DNF) : DNF :=
  d.foldl (fun acc c => andDNF acc (notClause c)) [ [] ]
def impDNF (d₁ d₂ : DNF) : DNF := orDNF (notDNF d₁) d₂
def allSigns (n : ℕ) : List (List ℕ) :=
  n.rec (motive := fun _ => List (List ℕ)) [ [] ]
    (fun _ acc => acc.flatMap fun s => [0 :: s, 1 :: s, 2 :: s])
def evalDNFRow (v : ℕ) (CL : List UPoly) (row : List ℕ) (d : DNF) : Bool :=
  d.any fun c => c.all fun l =>
    row.getD (CL.findIdx (fun w => decide (w = toUPoly v l.1))) 0 == l.2
def elimExists (v : ℕ) (d : DNF) : DNF :=
  let polys := d.flatten.map (fun l => toUPoly v l.1)
  let CL := closeUPolys polys
  let consts := (CL.filter (fun u => decide (u.length ≤ 1))).map (fun u => u.getD 0 [])
  let good := (allSigns consts.length).filter (fun σ =>
    (buildSignTable CL σ).any (fun row => evalDNFRow v CL row d))
  good.map (fun σ => (List.range consts.length).map (fun i => (consts.getD i [], σ.getD i 0)))
def elimForall (v : ℕ) (d : DNF) : DNF := notDNF (elimExists v (notDNF d))
def evalClosedDNF (d : DNF) : Bool :=
  d.any fun c => c.all fun l => evalZeroSign l.1 == l.2
/- Primrec proofs for DNF and QE (using opaque-domain style) -/
lemma primrec_eq0DNF : Primrec eq0DNF :=
  Primrec.list_cons.comp
    (Primrec.list_cons.comp (Primrec.pair Primrec.id (const 0)) (const []))
    (const [])
lemma primrec_le0DNF : Primrec le0DNF :=
  Primrec.list_cons.comp
    (Primrec.list_cons.comp (Primrec.pair Primrec.id (const 0)) (const []))
    (Primrec.list_cons.comp
      (Primrec.list_cons.comp (Primrec.pair Primrec.id (const 2)) (const []))
      (const []))
lemma primrec_orDNF : Primrec₂ orDNF := Primrec.list_append
lemma primrec_andDNF : Primrec₂ andDNF := by
  unfold andDNF
  have hinner : Primrec₂ fun (x : (DNF × DNF) × Clause) (c₂ : Clause) => x.2 ++ c₂ :=
    (Primrec.list_append.comp (snd.comp fst) snd).to₂
  have hmid : Primrec₂ fun (dd : DNF × DNF) (c₁ : Clause) => dd.2.map (fun c₂ => c₁ ++ c₂) :=
    (Primrec.list_map (snd.comp fst) hinner).to₂
  exact (Primrec.list_flatMap fst hmid).to₂
lemma primrec_notLit : Primrec notLit := by
  unfold notLit
  have mkPair : ∀ s₁ s₂ : ℕ, Primrec fun l : Lit => [ [(l.1, s₁)], [(l.1, s₂)] ] := fun s₁ s₂ =>
    Primrec.list_cons.comp
      (Primrec.list_cons.comp (Primrec.pair fst (const s₁)) (const []))
      (Primrec.list_cons.comp
        (Primrec.list_cons.comp (Primrec.pair fst (const s₂)) (const []))
        (const []))
  exact Primrec.ite (Primrec.eq.comp snd (const 0)) (mkPair 1 2)
    (Primrec.ite (Primrec.eq.comp snd (const 1)) (mkPair 0 2)
      (Primrec.ite (Primrec.eq.comp snd (const 2)) (mkPair 0 1)
        (const ([ [] ] : DNF))))
lemma primrec_notClause : Primrec notClause := by
  unfold notClause
  exact Primrec.list_foldl Primrec.id (const [])
    (primrec_orDNF.comp (fst.comp snd)
      (primrec_notLit.comp (snd.comp snd))).to₂
lemma primrec_notDNF : Primrec notDNF := by
  unfold notDNF
  exact Primrec.list_foldl Primrec.id (const ([ [] ] : DNF))
    (primrec_andDNF.comp (fst.comp snd)
      (primrec_notClause.comp (snd.comp snd))).to₂
lemma primrec_impDNF : Primrec₂ impDNF :=
  (primrec_orDNF.comp (primrec_notDNF.comp fst) snd).to₂
lemma primrec_allSigns : Primrec allSigns := by
  unfold allSigns
  have hcons : ∀ k : ℕ, Primrec fun s : List ℕ => k :: s := fun k =>
    Primrec.list_cons.comp (const k) Primrec.id
  have h3 : Primrec₂ fun (_ : ℕ × (ℕ × List (List ℕ))) (s : List ℕ) => [0 :: s, 1 :: s, 2 :: s] :=
    (Primrec.list_cons.comp ((hcons 0).comp snd)
      (Primrec.list_cons.comp ((hcons 1).comp snd)
        (Primrec.list_cons.comp ((hcons 2).comp snd) (const [])))).to₂
  exact Primrec.nat_rec' Primrec.id (const ([ [] ] : List (List ℕ)))
    (Primrec.list_flatMap (snd.comp snd) h3).to₂
lemma primrec_evalDNFRow_gen {α : Type*} [Primcodable α]
    {fv : α → ℕ} {fCL : α → List UPoly} {frow : α → List ℕ} {fd : α → DNF}
    (hfv : Primrec fv) (hfCL : Primrec fCL) (hfrow : Primrec frow) (hfd : Primrec fd) :
    Primrec fun a => evalDNFRow (fv a) (fCL a) (frow a) (fd a) := by
  unfold evalDNFRow
  have hlit : Primrec₂ fun (ac : α × Clause) (l : Lit) =>
      (frow ac.1).getD ((fCL ac.1).findIdx (fun w => decide (w = toUPoly (fv ac.1) l.1))) 0 == l.2 :=
    (Primrec.beq.comp
      ((Primrec.list_getD 0).comp (hfrow.comp (fst.comp fst))
        (Primrec.list_findIdx (hfCL.comp (fst.comp fst))
          ((Primrec.eq.comp snd
            (primrec_toUPoly.comp (hfv.comp (fst.comp (fst.comp fst)))
              (fst.comp (snd.comp fst)))).decide).to₂))
      (snd.comp snd)).to₂
  exact primrec_list_any hfd (primrec_list_all snd hlit).to₂
lemma primrec_elimExists_gen {α : Type*} [Primcodable α]
    {fv : α → ℕ} {fd : α → DNF} (hfv : Primrec fv) (hfd : Primrec fd) :
    Primrec fun a => elimExists (fv a) (fd a) := by
  unfold elimExists
  have hpolys : Primrec fun a => (fd a).flatten.map (fun l => toUPoly (fv a) l.1) :=
    Primrec.list_map (Primrec.list_flatten.comp hfd)
      (primrec_toUPoly.comp (hfv.comp fst) (fst.comp snd)).to₂
  have hCL : Primrec fun a => closeUPolys ((fd a).flatten.map (fun l => toUPoly (fv a) l.1)) :=
    primrec_closeUPolys.comp hpolys
  have hconstsU : Primrec fun a =>
      (closeUPolys ((fd a).flatten.map (fun l => toUPoly (fv a) l.1))).filter
        (fun u => decide (u.length ≤ 1)) :=
    primrec_list_filter hCL
      ((Primrec.nat_le.comp (Primrec.list_length.comp snd) (const 1)).decide).to₂
  have hconsts : Primrec fun a =>
      ((closeUPolys ((fd a).flatten.map (fun l => toUPoly (fv a) l.1))).filter
        (fun u => decide (u.length ≤ 1))).map (fun u => u.getD 0 []) :=
    Primrec.list_map hconstsU
      ((Primrec.list_getD ([] : MPoly)).comp snd (const 0)).to₂
  have htest : Primrec₂ fun a (σ : List ℕ) =>
      (buildSignTable (closeUPolys ((fd a).flatten.map (fun l => toUPoly (fv a) l.1))) σ).any
        (fun row => evalDNFRow (fv a)
          (closeUPolys ((fd a).flatten.map (fun l => toUPoly (fv a) l.1))) row (fd a)) :=
    (primrec_list_any (primrec_buildSignTable.comp (hCL.comp fst) snd)
      (primrec_evalDNFRow_gen (hfv.comp (fst.comp fst))
        (hCL.comp (fst.comp fst)) snd
        (hfd.comp (fst.comp fst))).to₂).to₂
  have hgood : Primrec fun a =>
      (allSigns ((closeUPolys ((fd a).flatten.map (fun l => toUPoly (fv a) l.1))).filter
          (fun u => decide (u.length ≤ 1)) |>.map (fun u => u.getD 0 [])).length).filter
        (fun σ => (buildSignTable (closeUPolys ((fd a).flatten.map (fun l => toUPoly (fv a) l.1))) σ).any
          (fun row => evalDNFRow (fv a)
            (closeUPolys ((fd a).flatten.map (fun l => toUPoly (fv a) l.1))) row (fd a))) :=
    primrec_list_filter (primrec_allSigns.comp (Primrec.list_length.comp hconsts)) htest
  have hclause : Primrec₂ fun a (σ : List ℕ) =>
      (List.range ((closeUPolys ((fd a).flatten.map (fun l => toUPoly (fv a) l.1))).filter
          (fun u => decide (u.length ≤ 1)) |>.map (fun u => u.getD 0 [])).length).map
        (fun i => (((closeUPolys ((fd a).flatten.map (fun l => toUPoly (fv a) l.1))).filter
          (fun u => decide (u.length ≤ 1)) |>.map (fun u => u.getD 0 [])).getD i [], σ.getD i 0)) :=
    (Primrec.list_map
      (Primrec.list_range.comp (Primrec.list_length.comp (hconsts.comp fst)))
      (Primrec.pair
        ((Primrec.list_getD ([] : MPoly)).comp (hconsts.comp (fst.comp fst)) snd)
        ((Primrec.list_getD 0).comp (snd.comp fst) snd)).to₂).to₂
  exact Primrec.list_map hgood hclause
lemma primrec_elimForall_gen {α : Type*} [Primcodable α]
    {fv : α → ℕ} {fd : α → DNF} (hfv : Primrec fv) (hfd : Primrec fd) :
    Primrec fun a => elimForall (fv a) (fd a) :=
  primrec_notDNF.comp (primrec_elimExists_gen hfv (primrec_notDNF.comp hfd))
lemma primrec_evalClosedDNF : Primrec evalClosedDNF := by
  unfold evalClosedDNF
  exact primrec_list_any Primrec.id
    (primrec_list_all snd
      (Primrec.beq.comp (primrec_evalZeroSign.comp (fst.comp snd))
        (snd.comp snd)).to₂).to₂
/- Semantics of DNF connectives and Quantifier Elimination -/
lemma evalDNF_bot (ρ : ℕ → ℝ) : evalDNF botDNF ρ ↔ False := by simp [evalDNF, botDNF]
lemma evalDNF_top (ρ : ℕ → ℝ) : evalDNF topDNF ρ ↔ True := by
  simp [evalDNF, topDNF, evalClause]
lemma evalDNF_eq0 (p : MPoly) (ρ : ℕ → ℝ) : evalDNF (eq0DNF p) ρ ↔ evalM p ρ = 0 := by
  simp [evalDNF, eq0DNF, evalClause, evalLit, realSign_eq_zero_iff]
lemma evalDNF_le0 (p : MPoly) (ρ : ℕ → ℝ) : evalDNF (le0DNF p) ρ ↔ evalM p ρ ≤ 0 := by
  simp only [evalDNF, le0DNF, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, evalClause, List.mem_singleton, forall_eq, evalLit, realSign_eq_zero_iff,
    realSign_eq_two_iff]
  constructor
  · rintro (h | h) <;> linarith
  · intro h; rcases eq_or_lt_of_le h with h0 | hlt
    · exact Or.inl h0
    · exact Or.inr hlt
lemma evalDNF_or (d₁ d₂ : DNF) (ρ : ℕ → ℝ) :
    evalDNF (orDNF d₁ d₂) ρ ↔ evalDNF d₁ ρ ∨ evalDNF d₂ ρ := by
  simp only [evalDNF, orDNF, List.mem_append]
  constructor
  · rintro ⟨c, hc | hc, h⟩
    · exact Or.inl ⟨c, hc, h⟩
    · exact Or.inr ⟨c, hc, h⟩
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · exact ⟨c, Or.inl hc, h⟩
    · exact ⟨c, Or.inr hc, h⟩
lemma evalDNF_and (d₁ d₂ : DNF) (ρ : ℕ → ℝ) :
    evalDNF (andDNF d₁ d₂) ρ ↔ evalDNF d₁ ρ ∧ evalDNF d₂ ρ := by
  simp only [evalDNF, andDNF, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨c, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hc⟩
    exact ⟨⟨c₁, hc₁, fun l hl => hc l (List.mem_append_left _ hl)⟩,
           ⟨c₂, hc₂, fun l hl => hc l (List.mem_append_right _ hl)⟩⟩
  · rintro ⟨⟨c₁, hc₁, h₁⟩, ⟨c₂, hc₂, h₂⟩⟩
    refine ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun l hl => ?_⟩
    rcases List.mem_append.mp hl with h | h
    · exact h₁ l h
    · exact h₂ l h
lemma evalDNF_notLit (l : Lit) (ρ : ℕ → ℝ) : evalDNF (notLit l) ρ ↔ ¬ evalLit l ρ := by
  unfold notLit evalLit
  have hlt := realSign_lt_three (evalM l.1 ρ)
  by_cases h0 : l.2 = 0
  · rw [if_pos h0, h0]
    simp only [evalDNF, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, evalClause, List.mem_singleton, forall_eq, evalLit]
    omega
  · rw [if_neg h0]
    by_cases h1 : l.2 = 1
    · rw [if_pos h1, h1]
      simp only [evalDNF, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, evalClause, List.mem_singleton, forall_eq, evalLit]
      omega
    · rw [if_neg h1]
      by_cases h2 : l.2 = 2
      · rw [if_pos h2, h2]
        simp only [evalDNF, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, evalClause, List.mem_singleton, forall_eq, evalLit]
        omega
      · rw [if_neg h2]
        simp only [evalDNF, List.mem_singleton, exists_eq_left, evalClause, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, true_iff]
        omega
lemma evalDNF_notClause (c : Clause) (ρ : ℕ → ℝ) : evalDNF (notClause c) ρ ↔ ¬ evalClause c ρ := by
  unfold notClause
  have key : ∀ (l : Clause) (init : DNF),
      evalDNF (l.foldl (fun acc x => orDNF acc (notLit x)) init) ρ ↔
        evalDNF init ρ ∨ ¬ evalClause l ρ := by
    intro l
    induction l with
    | nil => intro init; simp [evalClause]
    | cons x xs ih =>
      intro init
      rw [List.foldl_cons, ih, evalDNF_or, evalDNF_notLit]
      simp only [evalClause, List.mem_cons, forall_eq_or_imp, not_and_or, or_assoc]
  simpa [evalDNF] using key c []
lemma evalDNF_not (d : DNF) (ρ : ℕ → ℝ) : evalDNF (notDNF d) ρ ↔ ¬ evalDNF d ρ := by
  unfold notDNF
  have key : ∀ (l : DNF) (init : DNF),
      evalDNF (l.foldl (fun acc c => andDNF acc (notClause c)) init) ρ ↔
        evalDNF init ρ ∧ ¬ evalDNF l ρ := by
    intro l
    induction l with
    | nil => intro init; simp [evalDNF]
    | cons c cs ih =>
      intro init
      rw [List.foldl_cons, ih, evalDNF_and, evalDNF_notClause]
      simp only [evalDNF, List.mem_cons, exists_eq_or_imp, not_or, and_assoc]
  simpa [evalDNF, evalClause] using key d [ [] ]
lemma evalDNF_imp (d₁ d₂ : DNF) (ρ : ℕ → ℝ) :
    evalDNF (impDNF d₁ d₂) ρ ↔ (evalDNF d₁ ρ → evalDNF d₂ ρ) := by
  rw [impDNF, evalDNF_or, evalDNF_not, imp_iff_not_or]
lemma mem_allSigns_iff (n : ℕ) (σ : List ℕ) :
    σ ∈ allSigns n ↔ σ.length = n ∧ ∀ s ∈ σ, s < 3 := by
  induction n generalizing σ with
  | zero =>
    change σ ∈ [ [] ] ↔ _
    simp only [List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => (by cases h)⟩
    · rintro ⟨h0, _⟩; exact List.length_eq_zero_iff.mp h0
  | succ n ih =>
    change σ ∈ (allSigns n).flatMap (fun s => [0 :: s, 1 :: s, 2 :: s]) ↔ _
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨s, hs, hσ⟩
      obtain ⟨hslen, hsbnd⟩ := (ih s).mp hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl | rfl <;>
        refine ⟨by simp [hslen], fun a ha => ?_⟩ <;>
        rcases List.mem_cons.mp ha with rfl | ha' <;> first | omega | exact hsbnd a ha'
    · rintro ⟨hσlen, hσbnd⟩
      cases σ with
      | nil => simp at hσlen
      | cons a s =>
        have ha3 : a < 3 := hσbnd a (List.mem_cons_self ..)
        have hs : s ∈ allSigns n := (ih s).mpr ⟨by simpa using hσlen,
          fun b hb => hσbnd b (List.mem_cons_of_mem _ hb)⟩
        refine ⟨s, hs, ?_⟩
        have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
lemma evalDNF_elimExists (v : ℕ) (d : DNF) (ρ : ℕ → ℝ) :
    evalDNF (elimExists v d) ρ ↔ ∃ x : ℝ, evalDNF d (Function.update ρ v x) := by
  set polys := d.flatten.map (fun l => toUPoly v l.1)
  set CL := closeUPolys polys
  set constsU := CL.filter (fun u => decide (u.length ≤ 1))
  set consts := constsU.map (fun u => u.getD 0 [])
  set σ_ρ := constsU.map (fun u => realSign (evalM (u.getD 0 []) ρ))
  obtain ⟨hsubCL, _, hCL_closed, _⟩ := closeUPolys_spec v polys
  have hσ_len : σ_ρ.length = consts.length := by simp [σ_ρ, consts]
  have hσ_mem : σ_ρ ∈ allSigns consts.length := by
    rw [mem_allSigns_iff]
    refine ⟨hσ_len, fun s hs => ?_⟩
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hs
    exact realSign_lt_three _
  -- Step 1: A clause built from σ holds at ρ iff σ = σ_ρ
  have hclause_iff : ∀ σ ∈ allSigns consts.length,
      evalClause ((List.range consts.length).map (fun i => (consts.getD i [], σ.getD i 0))) ρ ↔
      σ = σ_ρ := by
    intro σ hσ
    obtain ⟨hσl, _⟩ := (mem_allSigns_iff _ _).mp hσ
    constructor
    · intro hcl
      apply List.ext_getElem (by omega)
      intro i hi1 hi2
      have hi : i < consts.length := by omega
      have hlit := hcl (consts.getD i [], σ.getD i 0)
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      unfold evalLit at hlit
      have h1 : σ.getD i 0 = σ[i]'hi1 := List.getD_eq_getElem _ _ hi1
      have h2 : consts.getD i [] = (constsU[i]'(by simpa [consts] using hi)).getD 0 [] := by
        rw [List.getD_eq_getElem _ _ hi]; simp [consts]
      rw [h1, h2] at hlit
      simp only [σ_ρ, List.getElem_map]
      exact hlit.symm
    · rintro rfl l hl
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
      rw [List.mem_range] at hi
      unfold evalLit
      have h1 : σ_ρ.getD i 0 = realSign (evalM ((constsU[i]'(by simpa [consts] using hi)).getD 0 []) ρ) := by
        rw [List.getD_eq_getElem _ _ (by omega)]; simp [σ_ρ]
      have h2 : consts.getD i [] = (constsU[i]'(by simpa [consts] using hi)).getD 0 [] := by
        rw [List.getD_eq_getElem _ _ hi]; simp [consts]
      rw [h1, h2]
  -- Step 2: Simplify LHS to existence of a row in buildSignTable CL σ_ρ satisfying evalDNFRow
  have hlhs : evalDNF (elimExists v d) ρ ↔
      (buildSignTable CL σ_ρ).any (fun row => evalDNFRow v CL row d) = true := by
    unfold elimExists evalDNF
    change (∃ cl ∈ ((allSigns consts.length).filter (fun σ =>
        (buildSignTable CL σ).any (fun row => evalDNFRow v CL row d))).map
        (fun σ => (List.range consts.length).map (fun i => (consts.getD i [], σ.getD i 0))),
      evalClause cl ρ) ↔ _
    constructor
    · rintro ⟨cl, hcl_mem, hcl⟩
      obtain ⟨σ, hσ_filt, rfl⟩ := List.mem_map.mp hcl_mem
      obtain ⟨hσ_all, hσ_ok⟩ := List.mem_filter.mp hσ_filt
      have heq := (hclause_iff σ hσ_all).mp hcl
      rwa [heq] at hσ_ok
    · intro hok
      refine ⟨(List.range consts.length).map (fun i => (consts.getD i [], σ_ρ.getD i 0)),
        List.mem_map.mpr ⟨σ_ρ, List.mem_filter.mpr ⟨hσ_mem, hok⟩, rfl⟩,
        (hclause_iff σ_ρ hσ_mem).mpr rfl⟩
  rw [hlhs]
  -- Step 3: Use buildSignTable_spec to match rows with real points x : ℝ!
  obtain ⟨roots, hM⟩ := buildSignTable_spec hCL_closed ρ
  set M := buildSignTable CL σ_ρ
  have hrow_match : ∀ (row : List ℕ) (x : ℝ),
      (∀ (i : ℕ) (hi : i < CL.length), row.getD i 0 = realSign (evalU (CL[i]'hi) ρ x)) →
      (evalDNFRow v CL row d = true ↔ evalDNF d (Function.update ρ v x)) := by
    intro row x hrow
    unfold evalDNFRow evalDNF
    rw [List.any_eq_true]
    constructor
    · rintro ⟨c, hc, hall⟩
      rw [List.all_eq_true] at hall
      refine ⟨c, hc, fun l hl => ?_⟩
      have hu_in : toUPoly v l.1 ∈ CL :=
        hsubCL _ (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩)
      obtain ⟨hlt, heq⟩ := findIdx_eq_spec hu_in
      have hsat := beq_iff_eq.mp (hall l hl)
      rw [hrow _ hlt, heq, evalU_toUPoly] at hsat
      exact hsat
    · rintro ⟨c, hc, hcl⟩
      refine ⟨c, hc, ?_⟩
      rw [List.all_eq_true]
      intro l hl
      have hu_in : toUPoly v l.1 ∈ CL :=
        hsubCL _ (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩)
      obtain ⟨hlt, heq⟩ := findIdx_eq_spec hu_in
      rw [beq_iff_eq, hrow _ hlt, heq, evalU_toUPoly]
      exact hcl l hl
  rw [List.any_eq_true]
  constructor
  · rintro ⟨row, hrow_mem, hok⟩
    obtain ⟨rIdx, hrIdx, rfl⟩ := List.getElem_of_mem hrow_mem
    have hget : M[rIdx]'hrIdx = M.getD rIdx [] := (List.getD_eq_getElem _ _ hrIdx).symm
    rw [hget] at hok
    by_cases hev : rIdx % 2 = 0
    · set j := rIdx / 2
      have hrIdx_eq : rIdx = 2 * j := by omega
      have hj : j ≤ roots.length := by have := hM.rows_len; omega
      obtain ⟨x, hxL, hxR⟩ := exists_in_interval roots hM.roots_sorted j hj
      refine ⟨x, (hrow_match (M.getD rIdx []) x ?_).mp hok⟩
      rw [hrIdx_eq]
      exact hM.on_interval j hj x hxL hxR
    · set j := rIdx / 2
      have hrIdx_eq : rIdx = 2 * j + 1 := by omega
      have hj : j < roots.length := by have := hM.rows_len; omega
      refine ⟨roots[j]'hj, (hrow_match (M.getD rIdx []) (roots[j]'hj) ?_).mp hok⟩
      rw [hrIdx_eq]
      exact hM.at_root j hj
  · rintro ⟨x, hx⟩
    by_cases hmem : x ∈ roots
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
      have hrIdx : 2 * j + 1 < M.length := by rw [hM.rows_len]; omega
      refine ⟨M[2 * j + 1]'hrIdx, List.getElem_mem hrIdx, ?_⟩
      rw [← List.getD_eq_getElem _ [] hrIdx]
      exact (hrow_match _ _ (hM.at_root j hj)).mpr hx
    · set j := (roots.filter (fun r => decide (r < x))).length
      have hj : j ≤ roots.length := List.length_filter_le _ _
      have hfilt_prefix : ∀ (rs : List ℝ), rs.Pairwise (· < ·) → x ∉ rs →
          let m := (rs.filter (fun r => decide (r < x))).length
          (∀ i (hi : i < rs.length), i < m → rs[i]'hi < x) ∧
          (∀ i (hi : i < rs.length), m ≤ i → x < rs[i]'hi) := by
        intro rs hrs hxnot
        induction rs with
        | nil => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
        | cons r ts ih =>
          have hts := (List.pairwise_cons.mp hrs).2
          have hrall := (List.pairwise_cons.mp hrs).1
          have hxts : x ∉ ts := fun h => hxnot (List.mem_cons_of_mem _ h)
          have hxr : r ≠ x := fun h => hxnot (h ▸ List.mem_cons_self ..)
          obtain ⟨ihL, ihR⟩ := ih hts hxts
          rcases lt_or_gt_of_ne hxr with hlt | hgt
          · have hm_eq : ((r :: ts).filter (fun w => decide (w < x))).length =
                (ts.filter (fun w => decide (w < x))).length + 1 := by simp [hlt]
            constructor
            · intro i hi him; rw [hm_eq] at him
              cases i with
              | zero => exact hlt
              | succ i' => exact ihL i' (by simpa using hi) (by omega)
            · intro i hi him; rw [hm_eq] at him
              cases i with
              | zero => omega
              | succ i' => exact ihR i' (by simpa using hi) (by omega)
          · have hm_eq : ((r :: ts).filter (fun w => decide (w < x))).length = 0 := by
              have hnone : ts.filter (fun w => decide (w < x)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro w hw; simp [not_lt.mpr (le_of_lt (lt_trans hgt (hrall w hw)))]
              simp [not_lt.mpr (le_of_lt hgt), hnone]
            constructor
            · intro i _ him; rw [hm_eq] at him; omega
            · intro i hi _
              cases i with
              | zero => exact hgt
              | succ i' => exact lt_trans hgt (hrall _ (List.getElem_mem (by simpa using hi)))
      obtain ⟨hL, hR⟩ := hfilt_prefix roots hM.roots_sorted hmem
      have hrIdx : 2 * j < M.length := by rw [hM.rows_len]; omega
      refine ⟨M[2 * j]'hrIdx, List.getElem_mem hrIdx, ?_⟩
      rw [← List.getD_eq_getElem _ [] hrIdx]
      exact (hrow_match _ _ (hM.on_interval j hj x
        (fun h => hL (j - 1) (by omega) (by omega)) (fun h => hR j h le_rfl))).mpr hx
lemma evalDNF_elimForall (v : ℕ) (d : DNF) (ρ : ℕ → ℝ) :
    evalDNF (elimForall v d) ρ ↔ ∀ x : ℝ, evalDNF d (Function.update ρ v x) := by
  unfold elimForall
  rw [evalDNF_not, evalDNF_elimExists]
  simp only [evalDNF_not, not_exists, not_not]
lemma evalClosedDNF_iff (d : DNF) :
    evalClosedDNF d = true ↔ evalDNF d (fun _ => 0) := by
  unfold evalClosedDNF evalDNF
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, hc, hall⟩
    rw [List.all_eq_true] at hall
    refine ⟨c, hc, fun l hl => ?_⟩
    have h := beq_iff_eq.mp (hall l hl)
    rwa [evalZeroSign_eq] at h
  · rintro ⟨c, hc, hcl⟩
    refine ⟨c, hc, List.all_eq_true.mpr fun l hl => ?_⟩
    rw [beq_iff_eq, evalZeroSign_eq]
    exact hcl l hl
end TarskiProof
namespace Mo53609Part4
open scoped BigOperators Polynomial
open IntermediateField (adjoin subset_adjoin finiteDimensional_adjoin equivOfEq fg_adjoin_of_finite adjoin_induction mem_adjoin_simple_self adjoin_simple_le_iff adjoin_simple_toSubalgebra_of_isAlgebraic coe_mul)
/-! ### 1. Saturated annihilator sublattice → unimodular basis `U ∈ GL_n(ℤ)` -/
theorem exists_unimodular_ann_basis {n k : ℕ}
    (v₀ : Fin k → Fin n → ℝ) (c₀ : Fin n → ℝ)
    (h_int : ∀ l : Fin n → ℤ, (∀ i, ∑ j, (l j : ℝ) * v₀ i j = 0) →
      ∃ z : ℤ, ∑ j, (l j : ℝ) * c₀ j = (z : ℝ)) :
    ∃ (r : ℕ) (U Uinv : Matrix (Fin n) (Fin n) ℤ) (z : Fin r → ℤ) (hrn : r ≤ n),
      U * Uinv = 1 ∧
      (∀ a : Fin r, ∀ i : Fin k, ∑ j : Fin n, (U ⟨a.val, by omega⟩ j : ℝ) * v₀ i j = 0) ∧
      (∀ a : Fin r, ∑ j : Fin n, (U ⟨a.val, by omega⟩ j : ℝ) * c₀ j = (z a : ℝ)) ∧
      (∀ l : Fin n → ℤ, (∀ i : Fin k, ∑ j : Fin n, (l j : ℝ) * v₀ i j = 0) →
        ∃ w : Fin r → ℤ, ∀ j : Fin n, l j = ∑ a : Fin r, w a * U ⟨a.val, by omega⟩ j) := by
  let φ : (Fin n → ℤ) →ₗ[ℤ] (Fin k → ℝ) :=
    { toFun := fun l i => ∑ j : Fin n, (l j : ℝ) * v₀ i j
      map_add' := fun l₁ l₂ => funext fun i => by
        simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun m l => funext fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum,
          RingHom.id_apply, zsmul_eq_mul] }
  let Λ : Submodule ℤ (Fin n → ℤ) := LinearMap.ker φ
  let Q := (Fin n → ℤ) ⧸ Λ
  have hQ_tf : Module.IsTorsionFree ℤ Q := by
    constructor
    intro m hm q₁ q₂ hq
    have hsub : m • (q₁ - q₂) = 0 := by rw [smul_sub, sub_eq_zero]; exact hq
    refine sub_eq_zero.mp ?_
    induction hqdiff : q₁ - q₂ using Quotient.inductionOn' with
    | h l =>
      rw [hqdiff] at hsub
      change Λ.mkQ (m • l) = 0 at hsub
      rw [show Λ.mkQ (m • l) = Submodule.Quotient.mk (m • l) from rfl,
          Submodule.Quotient.mk_eq_zero] at hsub
      change Λ.mkQ l = 0
      rw [show Λ.mkQ l = Submodule.Quotient.mk l from rfl,
          Submodule.Quotient.mk_eq_zero]
      show φ l = 0
      funext i
      have hi := congrFun hsub i
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
        Int.cast_mul, mul_assoc, ← Finset.mul_sum, Pi.zero_apply, mul_eq_zero] at hi ⊢
      have hm0 : m ≠ 0 := by
        intro h0; subst h0
        have := hm.left (by simp : (0 : ℤ) * 0 = 0 * 1)
        exact zero_ne_one this
      exact hi.resolve_left (Int.cast_ne_zero.mpr hm0)
  haveI : Module.IsTorsionFree ℤ Q := hQ_tf
  obtain ⟨r, ⟨eΛ⟩⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Λ)
  obtain ⟨s, ⟨eQ⟩⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Q)
  let bΛ : Fin r → (Fin n → ℤ) := fun a => (eΛ.symm (Finsupp.single a 1)).val
  let bQ : Fin s → (Fin n → ℤ) := fun t => Quotient.out (eQ.symm (Finsupp.single t 1))
  have hmkQ : ∀ t : Fin s, Λ.mkQ (bQ t) = eQ.symm (Finsupp.single t 1) :=
    fun t => Quotient.out_eq _
  have hli : LinearIndependent ℤ (Sum.elim bΛ bQ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgQ : ∑ t : Fin s, g (Sum.inr t) • (eQ.symm (Finsupp.single t 1)) = 0 := by
      have h1 := congrArg (Submodule.mkQ Λ) hg
      rw [Fintype.sum_sum_type, map_add, map_sum, map_sum] at h1
      simp only [map_smul, map_zero, Sum.elim_inl, Sum.elim_inr] at h1
      have hleft : ∑ a : Fin r, g (Sum.inl a) • Λ.mkQ (bΛ a) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          have hmem : bΛ a ∈ Λ := (eΛ.symm (Finsupp.single a 1)).property
          rw [show Λ.mkQ (bΛ a) = 0 from (Submodule.Quotient.mk_eq_zero Λ).mpr hmem, smul_zero]
      rw [hleft, zero_add] at h1
      simpa only [hmkQ] using h1
    have hgr : ∀ t : Fin s, g (Sum.inr t) = 0 := by
      intro t
      have := congrArg (fun x => eQ x t) hgQ
      simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply, map_zero,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finsupp.coe_zero, Pi.zero_apply] at this
      exact this
    have hgL : ∑ a : Fin r, g (Sum.inl a) • eΛ.symm (Finsupp.single a 1) = 0 := by
      apply Subtype.ext
      rw [Fintype.sum_sum_type] at hg
      have hright : ∑ t : Fin s, g (Sum.inr t) • bQ t = 0 :=
        Finset.sum_eq_zero fun t _ => by rw [hgr t, zero_smul]
      simp only [Sum.elim_inl, Sum.elim_inr, hright, add_zero] at hg
      simpa [bΛ] using hg
    have hgl : ∀ a : Fin r, g (Sum.inl a) = 0 := by
      intro a
      have := congrArg (fun x => eΛ x a) hgL
      simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply, map_zero,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finsupp.coe_zero, Pi.zero_apply] at this
      exact this
    intro x; cases x with | inl a => exact hgl a | inr t => exact hgr t
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range (Sum.elim bΛ bQ)) := by
    intro l _
    let wQ := eQ (Λ.mkQ l)
    let l' : Fin n → ℤ := l - ∑ t : Fin s, wQ t • bQ t
    have hl'_mem : l' ∈ Λ := by
      rw [← Submodule.Quotient.mk_eq_zero Λ]
      change Λ.mkQ l' = 0
      simp only [l', map_sub, map_sum, map_smul]
      apply sub_eq_zero.mpr
      apply eQ.injective
      rw [map_sum]
      ext t
      simp only [Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, hmkQ,
        LinearEquiv.apply_symm_apply, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    let wL := eΛ ⟨l', hl'_mem⟩
    have hl'_eq : l' = ∑ a : Fin r, wL a • bΛ a := by
      have h1 : (⟨l', hl'_mem⟩ : Λ) = ∑ a : Fin r, wL a • eΛ.symm (Finsupp.single a 1) := by
        apply eΛ.injective
        rw [map_sum]
        ext a
        simp only [Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
          LinearEquiv.apply_symm_apply, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rfl
      simpa [bΛ] using congrArg Subtype.val h1
    have hl_eq : l = (∑ a : Fin r, wL a • bΛ a) + (∑ t : Fin s, wQ t • bQ t) := by
      rw [← hl'_eq]; simp [l']
    rw [hl_eq]
    refine add_mem
      (sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩))
      (sum_mem fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr t, rfl⟩))
  let b : Module.Basis (Fin r ⊕ Fin s) ℤ (Fin n → ℤ) := Module.Basis.mk hli hspan
  have hcard : r + s = n := by
    have h1 := Module.finrank_eq_card_basis b
    simp only [Fintype.card_sum, Fintype.card_fin, Module.finrank_fin_fun] at h1
    exact h1.symm
  have hrn : r ≤ n := by omega
  let eqv : Fin n ≃ Fin r ⊕ Fin s :=
    (finCongr hcard.symm).trans finSumFinEquiv.symm
  have heqv_inl : ∀ a : Fin r, eqv ⟨a.val, by omega⟩ = Sum.inl a := by
    intro a
    apply finSumFinEquiv.injective
    simp only [eqv, Equiv.trans_apply, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
    exact Fin.ext rfl
  let b' : Module.Basis (Fin n) ℤ (Fin n → ℤ) := b.reindex eqv.symm
  let U : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => b' i j
  let Uinv : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => b'.repr (Pi.single i 1) j
  have hUinvU : Uinv * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, U, Uinv, Matrix.one_apply]
    have hrep := congrFun (b'.sum_repr (Pi.single i (1 : ℤ))) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hrep
    rw [hrep]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hUUinv : U * Uinv = 1 := mul_eq_one_comm.mp hUinvU
  have hU_mem : ∀ a : Fin r, ∀ i : Fin k, ∑ j : Fin n, (U ⟨a.val, by omega⟩ j : ℝ) * v₀ i j = 0 := by
    intro a i
    have hb : U ⟨a.val, by omega⟩ = bΛ a := by
      funext j; simp [U, b', heqv_inl, b]
    rw [hb]
    exact congrFun (eΛ.symm (Finsupp.single a 1)).property i
  have hz_ex : ∀ a : Fin r, ∃ za : ℤ, ∑ j : Fin n, (U ⟨a.val, by omega⟩ j : ℝ) * c₀ j = (za : ℝ) :=
    fun a => h_int (U ⟨a.val, by omega⟩) (hU_mem a)
  choose z hz using hz_ex
  refine ⟨r, U, Uinv, z, hrn, hUUinv, hU_mem, hz, ?_⟩
  intro l hl
  have hl_mem : l ∈ Λ := funext hl
  let w := eΛ ⟨l, hl_mem⟩
  refine ⟨fun a => w a, fun j => ?_⟩
  have h1 : (⟨l, hl_mem⟩ : Λ) = ∑ a : Fin r, w a • eΛ.symm (Finsupp.single a 1) := by
    apply eΛ.injective
    rw [map_sum]
    ext a
    simp only [Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
      LinearEquiv.apply_symm_apply, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have h2 := congrFun (congrArg Subtype.val h1) j
  have h2' : l j = ∑ a : Fin r, w a * bΛ a j := by
    simpa [bΛ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h2
  rw [h2']
  refine Finset.sum_congr rfl fun a _ => ?_
  have hb : U ⟨a.val, by omega⟩ j = bΛ a j := by simp [U, b', heqv_inl, b]
  rw [hb]
/-! ### 2. High-degree real algebraic number in an arbitrary open interval (Eisenstein) -/
private lemma irred_X_pow_sub_two_Z {p : ℕ} (hp : p.Prime) :
    Irreducible (Polynomial.X ^ p - Polynomial.C (2 : ℤ)) := by
  have hp_pos : 0 < p := hp.pos
  set f : ℤ[X] := Polynomial.X ^ p - Polynomial.C (2 : ℤ)
  have hf_deg : f.natDegree = p := by
    have hdeg : (Polynomial.C (2 : ℤ)).natDegree < (Polynomial.X ^ p : ℤ[X]).natDegree := by
      simp [hp_pos]
    rw [show f = Polynomial.X ^ p - Polynomial.C (2 : ℤ) from rfl,
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg, Polynomial.natDegree_X_pow]
  have hf_monic : f.Monic := by
    refine (Polynomial.monic_X_pow p).sub_of_left ?_
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hp_pos)
  have hP_prime : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  refine Polynomial.irreducible_of_eisenstein_criterion hP_prime ?_ ?_ ?_ ?_ hf_monic.isPrimitive
  · rw [Polynomial.leadingCoeff, hf_deg]
    rw [show f.coeff p = 1 by
      simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte,
        Polynomial.coeff_C, if_neg hp.ne_zero, sub_zero]]
    rw [Ideal.mem_span_singleton]
    omega
  · intro k hk
    rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero, hf_deg] at hk
    have hk_lt : k < p := by exact_mod_cast hk
    rw [Ideal.mem_span_singleton]
    simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg (ne_of_lt hk_lt),
      Polynomial.coeff_C, zero_sub]
    split_ifs <;> omega
  · rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero, hf_deg]
    exact_mod_cast hp_pos
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg hp.ne_zero.symm,
      Polynomial.coeff_C_zero, zero_sub]
    omega
theorem exists_high_deg_real_in_ball (L : IntermediateField ℚ ℝ) [FiniteDimensional ℚ L]
    (D : ℕ) (u δ : ℝ) (hδ : 0 < δ) :
    ∃ α : ℝ, |α - u| < δ ∧ IsAlgebraic ℚ α ∧
      ∀ q : L[X], q ≠ 0 → q.natDegree ≤ D → Polynomial.aeval α q ≠ 0 := by
  have hdL_pos : 0 < Module.finrank ℚ L := Module.finrank_pos
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (D * Module.finrank ℚ L + 1)
  set fZ : ℤ[X] := Polynomial.X ^ p - Polynomial.C (2 : ℤ)
  set fQ : ℚ[X] := Polynomial.X ^ p - Polynomial.C (2 : ℚ)
  have hfZ_map : fZ.map (algebraMap ℤ ℚ) = fQ := by
    dsimp only [fZ, fQ]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    simp
  have hfZ_monic : fZ.Monic := by
    refine (Polynomial.monic_X_pow p).sub_of_left ?_
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hp_prime.pos)
  have hfQ_irr : Irreducible fQ := by
    rw [← hfZ_map]
    exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := ℚ) hfZ_monic.isPrimitive).mp (irred_X_pow_sub_two_Z hp_prime)
  have hfQ_monic : fQ.Monic := hfZ_map ▸ hfZ_monic.map (algebraMap ℤ ℚ)
  let β : ℝ := (2 : ℝ) ^ ((1 : ℝ) / p)
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos (by norm_num) _
  have hβ_pow : β ^ p = 2 := by
    dsimp [β]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    rw [one_div_mul_cancel hp0, Real.rpow_one]
  have hβ_root : Polynomial.aeval β fQ = 0 := by
    simp [fQ, hβ_pow]
  have hβ_min : minpoly ℚ β = fQ :=
    (minpoly.eq_of_irreducible_of_monic hfQ_irr hβ_root hfQ_monic).symm
  have hβ_int : IsIntegral ℚ β := ⟨fQ, hfQ_monic, hβ_root⟩
  let Qβ : IntermediateField ℚ ℝ := adjoin ℚ {β}
  have hβ_deg : Module.finrank ℚ Qβ = p := by
    rw [adjoin.finrank hβ_int, hβ_min]
    have hdeg : (Polynomial.C (2 : ℚ)).natDegree < (Polynomial.X ^ p : ℚ[X]).natDegree := by
      simp [hp_prime.pos]
    rw [show fQ = Polynomial.X ^ p - Polynomial.C (2 : ℚ) from rfl,
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg, Polynomial.natDegree_X_pow]
  let Lβ : IntermediateField L ℝ := adjoin L {β}
  have hβ_int_L : IsIntegral L β := IsIntegral.tower_top hβ_int
  have hQβ_le : Qβ ≤ Lβ.restrictScalars ℚ := by
    intro y hy
    induction hy using adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff.mp hz]
      exact mem_adjoin_simple_self L β
    | algebraMap r => exact algebraMap_mem (Lβ.restrictScalars ℚ) r
    | add a b _ _ ha hb => exact add_mem ha hb
    | inv a _ ha => exact inv_mem ha
    | mul a b _ _ ha hb => exact mul_mem ha hb
  have hdim_M : D < Module.finrank L Lβ := by
    have : FiniteDimensional L Lβ := adjoin.finiteDimensional hβ_int_L
    have : FiniteDimensional ℚ Lβ := Module.Finite.trans L Lβ
    have : FiniteDimensional ℚ Qβ := adjoin.finiteDimensional hβ_int
    have htower : Module.finrank ℚ L * Module.finrank L Lβ = Module.finrank ℚ Lβ :=
      Module.finrank_mul_finrank ℚ L Lβ
    have hge : p ≤ Module.finrank ℚ Lβ := by
      rw [← hβ_deg]
      letI : Algebra Qβ (Lβ.restrictScalars ℚ) := (IntermediateField.inclusion hQβ_le).toAlgebra
      have : IsScalarTower ℚ Qβ (Lβ.restrictScalars ℚ) := IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact Nat.le_of_dvd Module.finrank_pos
        ⟨Module.finrank Qβ (Lβ.restrictScalars ℚ), (Module.finrank_mul_finrank ℚ Qβ (Lβ.restrictScalars ℚ)).symm⟩
    nlinarith
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * β / δ)
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < 2 * β / δ := by positivity
    exact_mod_cast (this.trans hN_gt)
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hβN_lt : β / (N : ℝ) < δ / 2 := by
    rw [div_lt_div_iff₀ hN_rpos (by norm_num : (0 : ℝ) < 2)]
    have := (div_lt_iff₀ hδ).mp hN_gt
    linarith
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show u - δ / 2 < u + δ / 2 by linarith)
  let α : ℝ := (q : ℝ) + β / (N : ℝ)
  have hα_ball : |α - u| < δ := by
    rw [abs_lt]
    constructor <;> linarith [div_pos hβ_pos hN_rpos]
  have hα_alg : IsAlgebraic ℚ α := by
    have hq_int : IsIntegral ℚ (q : ℝ) := isIntegral_algebraMap
    have hN_int : IsIntegral ℚ ((N : ℝ)⁻¹) := by
      have : ((N : ℝ)⁻¹) = algebraMap ℚ ℝ (N : ℚ)⁻¹ := by simp
      rw [this]; exact isIntegral_algebraMap
    have hdiv_int : IsIntegral ℚ (β / (N : ℝ)) := by
      rw [div_eq_mul_inv]; exact hβ_int.mul hN_int
    exact (hq_int.add hdiv_int).isAlgebraic
  have hα_int_L : IsIntegral L α := IsIntegral.tower_top hα_alg.isIntegral
  have hadj_eq : adjoin L {α} = Lβ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      have hqL : (q : ℝ) ∈ Lβ := algebraMap_mem Lβ (⟨(q : ℝ), algebraMap_mem L q⟩ : L)
      have hNL : ((N : ℝ)) ∈ Lβ := algebraMap_mem Lβ (⟨(N : ℝ), algebraMap_mem L (N : ℚ)⟩ : L)
      have hβL : β ∈ Lβ := mem_adjoin_simple_self L β
      exact add_mem hqL (div_mem hβL hNL)
    · rw [adjoin_simple_le_iff]
      have hqL : (q : ℝ) ∈ adjoin L {α} :=
        algebraMap_mem _ (⟨(q : ℝ), algebraMap_mem L q⟩ : L)
      have hNL : ((N : ℝ)) ∈ adjoin L {α} :=
        algebraMap_mem _ (⟨(N : ℝ), algebraMap_mem L (N : ℚ)⟩ : L)
      have hαL : α ∈ adjoin L {α} :=
        mem_adjoin_simple_self L α
      have hβeq : β = (N : ℝ) * (α - (q : ℝ)) := by
        dsimp [α]; field_simp [ne_of_gt hN_rpos]; ring
      rw [hβeq]
      exact mul_mem hNL (sub_mem hαL hqL)
  have hmin_deg : D < (minpoly L α).natDegree := by
    rw [← adjoin.finrank hα_int_L, hadj_eq]
    exact hdim_M
  refine ⟨α, hα_ball, hα_alg, fun r hr0 hrdeg hzero => ?_⟩
  have hdvd : minpoly L α ∣ r := minpoly.dvd L α hzero
  have hle := Polynomial.natDegree_le_of_dvd hdvd hr0
  omega
/-! ### 3. Nonvanishing of bounded-degree `MvPolynomial` at a high-degree tower point -/
private lemma fin_set_image_succ_eq {m : ℕ} (w : Fin (m + 1) → ℝ) :
    (fun i : Fin m => w i.succ) '' Set.univ = w '' {t : Fin (m + 1) | 0 < t.val} := by
  ext x
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i.succ, Nat.succ_pos i.val, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t.val - 1, by omega⟩, ?_⟩
    congr 1; exact Fin.ext (Nat.sub_add_cancel ht)
private lemma eval₂_finSuccEquiv_eq {m : ℕ} (w : Fin (m + 1) → ℝ) (p : MvPolynomial (Fin (m + 1)) ℚ) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) w p =
      Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) (fun i : Fin m => w i.succ))
        (w 0) (MvPolynomial.finSuccEquiv ℚ m p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂_C]
  | add a b iha ihb => simp [iha, ihb]
  | mul_X a j ih =>
    cases j using Fin.cases with
    | zero =>
      rw [MvPolynomial.eval₂_mul, map_mul, Polynomial.eval₂_mul, MvPolynomial.finSuccEquiv_X_zero,
          Polynomial.eval₂_X, MvPolynomial.eval₂_X, ih]
    | succ i =>
      rw [MvPolynomial.eval₂_mul, map_mul, Polynomial.eval₂_mul, MvPolynomial.finSuccEquiv_X_succ,
          Polynomial.eval₂_C, MvPolynomial.eval₂_X, MvPolynomial.eval₂Hom_X', ih]
private lemma aeval_map_equivOfEq {S₁ S₂ : Set ℝ} (h : S₁ = S₂) (x : ℝ)
    (q : (adjoin ℚ S₁)[X]) :
    let e := (equivOfEq (congrArg (adjoin ℚ) h)).toRingEquiv
    Polynomial.aeval x (q.map e.toRingHom) = Polynomial.aeval x q := by
  subst h
  simp [Polynomial.aeval_def]
theorem mvPoly_eval_ne_zero_of_high_deg {m D : ℕ}
    (w : Fin m → ℝ)
    (hw : ∀ s : Fin m,
      ∀ q : (adjoin ℚ (w '' {t : Fin m | s.val < t.val}))[X],
        q ≠ 0 → q.natDegree ≤ D → Polynomial.aeval (w s) q ≠ 0)
    (p : MvPolynomial (Fin m) ℚ) (hp0 : p ≠ 0)
    (hdeg : ∀ s : Fin m, p.degreeOf s ≤ D) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) w p ≠ 0 := by
  induction m with
  | zero =>
    have hp_eq : p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
      ext e
      have he : e = 0 := Subsingleton.elim _ _
      subst he; simp [MvPolynomial.constantCoeff_eq]
    rw [hp_eq] at hp0 ⊢
    have hc0 : MvPolynomial.constantCoeff p ≠ 0 := fun h => hp0 (by simp [h])
    simpa [MvPolynomial.eval₂_C] using hc0
  | succ m ih =>
    let w' : Fin m → ℝ := fun i => w i.succ
    let L : IntermediateField ℚ ℝ := adjoin ℚ (w '' {t : Fin (m + 1) | 0 < t.val})
    have hw' : ∀ s : Fin m,
        ∀ q : (adjoin ℚ (w' '' {t : Fin m | s.val < t.val}))[X],
          q ≠ 0 → q.natDegree ≤ D → Polynomial.aeval (w' s) q ≠ 0 := by
      intro s q hq0 hqdeg
      have hset : w' '' {t : Fin m | s.val < t.val} =
          w '' {t : Fin (m + 1) | s.succ.val < t.val} := by
        ext x
        simp only [Set.mem_image, Set.mem_ofPred_eq, w']
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨t.succ, Nat.succ_lt_succ ht, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          have ht1 : 1 ≤ t.val := by have : s.val + 1 < t.val := ht; omega
          refine ⟨⟨t.val - 1, by have := t.isLt; omega⟩, ?_, ?_⟩
          · change s.val < t.val - 1; have : s.val + 1 < t.val := ht; omega
          · congr 1; exact Fin.ext (Nat.sub_add_cancel ht1)
      let e := (equivOfEq (congrArg (adjoin ℚ) hset)).toRingEquiv
      have hq_map_ne : q.map e.toRingHom ≠ 0 :=
        (Polynomial.map_ne_zero_iff e.injective).mpr hq0
      have hq_map_deg : (q.map e.toRingHom).natDegree ≤ D :=
        Polynomial.natDegree_map_le.trans hqdeg
      have hne := hw s.succ (q.map e.toRingHom) hq_map_ne hq_map_deg
      rwa [aeval_map_equivOfEq hset] at hne
    let P : (MvPolynomial (Fin m) ℚ)[X] := MvPolynomial.finSuccEquiv ℚ m p
    have hP0 : P ≠ 0 := fun h => hp0 ((MvPolynomial.finSuccEquiv ℚ m).injective (by simpa [P] using h))
    have hPdeg : P.natDegree ≤ D := by
      rw [show P.natDegree = p.degreeOf 0 from MvPolynomial.natDegree_finSuccEquiv p]
      exact hdeg 0
    have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hlc_deg : ∀ s : Fin m, P.leadingCoeff.degreeOf s ≤ D := fun s =>
      (MvPolynomial.degreeOf_coeff_finSuccEquiv p s P.natDegree).trans (hdeg s.succ)
    have hlc_eval : MvPolynomial.eval₂ (algebraMap ℚ ℝ) w' P.leadingCoeff ≠ 0 :=
      ih w' hw' P.leadingCoeff hlc_ne hlc_deg
    let ψ : MvPolynomial (Fin m) ℚ →+* L :=
      MvPolynomial.eval₂Hom (algebraMap ℚ L) (fun i => ⟨w' i,
        subset_adjoin ℚ _ ⟨i.succ, Nat.succ_pos i.val, rfl⟩⟩)
    have hψ_coe : ∀ r : MvPolynomial (Fin m) ℚ,
        (ψ r : ℝ) = MvPolynomial.eval₂ (algebraMap ℚ ℝ) w' r := by
      intro r
      change (algebraMap L ℝ) (MvPolynomial.eval₂ (algebraMap ℚ L) _ r) = _
      rw [MvPolynomial.hom_eval₂]
      rfl
    let Q : L[X] := P.map ψ
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have hc := congrArg (fun f : L[X] => (f.coeff P.natDegree : ℝ)) hQ0
      simp only [Q, Polynomial.coeff_map, Polynomial.coeff_zero, ZeroMemClass.coe_zero,
        hψ_coe] at hc
      exact hlc_eval hc
    have hQ_deg : Q.natDegree ≤ D := Polynomial.natDegree_map_le.trans hPdeg
    have hQ_ne_eval : Polynomial.aeval (w 0) Q ≠ 0 := hw 0 Q hQ_ne hQ_deg
    intro hzero
    apply hQ_ne_eval
    have hpeq : MvPolynomial.eval₂ (algebraMap ℚ ℝ) w p = Polynomial.aeval (w 0) Q := by
      rw [eval₂_finSuccEquiv_eq w p]
      simp only [Q, P, Polynomial.aeval_def, Polynomial.eval₂_map]
      congr 1
      refine MvPolynomial.ringHom_ext (fun q => by simp [ψ]) fun r => ?_
      change MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun i => w i.succ) (MvPolynomial.X r) =
        ((ψ (MvPolynomial.X r) : L) : ℝ)
      exact (hψ_coe (MvPolynomial.X r)).symm
    rw [← hpeq]; exact hzero
/-! ### 4. Constructing a tower point `w*` in a box avoiding all nonzero degree-`≤ D` polynomials -/
theorem exists_high_deg_point_in_box {m D : ℕ}
    (u : Fin m → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ w : Fin m → ℝ,
      (∀ s : Fin m, |w s - u s| < δ) ∧
      (∀ s : Fin m, IsAlgebraic ℚ (w s)) ∧
      (∀ s : Fin m,
        ∀ q : (adjoin ℚ (w '' {t : Fin m | s.val < t.val}))[X],
          q ≠ 0 → q.natDegree ≤ D → Polynomial.aeval (w s) q ≠ 0) := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  | succ m ih =>
    obtain ⟨w', hw'_ball, hw'_alg, hw'_deg⟩ := ih (fun i => u i.succ)
    let L : IntermediateField ℚ ℝ := adjoin ℚ (Set.range w')
    haveI : FiniteDimensional ℚ L :=
      finiteDimensional_adjoin fun x hx => by
        obtain ⟨i, rfl⟩ := hx; exact (hw'_alg i).isIntegral
    obtain ⟨α, hα_ball, hα_alg, hα_deg⟩ := exists_high_deg_real_in_ball L D (u 0) δ hδ
    let w : Fin (m + 1) → ℝ := Fin.cons α w'
    have hS0 : w '' {t : Fin (m + 1) | 0 < t.val} = Set.range w' := by
      rw [← fin_set_image_succ_eq w]
      simp [w]
    refine ⟨w, ?_, ?_, ?_⟩
    · intro s; cases s using Fin.cases with
      | zero => exact hα_ball
      | succ i => exact hw'_ball i
    · intro s; cases s using Fin.cases with
      | zero => exact hα_alg
      | succ i => exact hw'_alg i
    · intro s q hq0 hqdeg
      cases s using Fin.cases with
      | zero =>
        let e := (equivOfEq (congrArg (adjoin ℚ) hS0)).toRingEquiv
        have hq'0 : q.map e.toRingHom ≠ 0 := (Polynomial.map_ne_zero_iff e.injective).mpr hq0
        have hq'deg : (q.map e.toRingHom).natDegree ≤ D := Polynomial.natDegree_map_le.trans hqdeg
        intro hz
        apply hα_deg (q.map e.toRingHom) hq'0 hq'deg
        have heq : Polynomial.aeval α (q.map e.toRingHom) = Polynomial.aeval α q := by
          change Polynomial.eval₂ (algebraMap _ ℝ) α (q.map e.toRingHom) =
            Polynomial.eval₂ (algebraMap _ ℝ) α q
          erw [Polynomial.eval₂_map]
          rfl
        exact heq.trans (by simpa [w] using hz)
      | succ i =>
        have hset : w '' {t : Fin (m + 1) | i.succ.val < t.val} =
            w' '' {t : Fin m | i.val < t.val} := by
          ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨t, ht, rfl⟩
            have ht1 : 1 ≤ t.val := by have : i.val + 1 < t.val := ht; omega
            let t' : Fin m := ⟨t.val - 1, by have := t.isLt; omega⟩
            refine ⟨t', ?_, ?_⟩
            · change i.val < t.val - 1; have : i.val + 1 < t.val := ht; omega
            · have hsucc : t'.succ = t := Fin.ext (Nat.sub_add_cancel ht1)
              have hw_eq : w t = w' t' := by
                have hc : ∀ k : Fin m, w k.succ = w' k := fun k => by
                  simpa [w] using (Fin.cons_succ (α := fun _ : Fin (m + 1) => ℝ) α w' k)
                rw [← hsucc]; exact hc t'
              exact hw_eq.symm
          · rintro ⟨t, ht, rfl⟩
            refine ⟨t.succ, Nat.succ_lt_succ ht, ?_⟩
            simpa [w] using (Fin.cons_succ (α := fun _ : Fin (m + 1) => ℝ) α w' t)
        let e := (equivOfEq (congrArg (adjoin ℚ) hset)).toRingEquiv
        have hq'0 : q.map e.toRingHom ≠ 0 := (Polynomial.map_ne_zero_iff e.injective).mpr hq0
        have hq'deg : (q.map e.toRingHom).natDegree ≤ D := Polynomial.natDegree_map_le.trans hqdeg
        intro hz
        apply hw'_deg i (q.map e.toRingHom) hq'0 hq'deg
        have heq := aeval_map_equivOfEq hset (w' i) q
        exact heq.trans (by simpa [w, Fin.cons_succ] using hz)
/-! ### 5. Algebraic realization preserving all nonzero `ℤ`-linear relations on `v₀` -/
private lemma exists_denom_clearing_mv {m : ℕ} (u : Fin m → ℝ)
    (E : IntermediateField ℚ ℝ)
    (hE : E = adjoin ℚ (Set.range u))
    (x : E) :
    ∃ (num den : MvPolynomial (Fin m) ℚ),
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) u den ≠ 0 ∧
      (x : ℝ) = MvPolynomial.eval₂ (algebraMap ℚ ℝ) u num /
                MvPolynomial.eval₂ (algebraMap ℚ ℝ) u den := by
  rcases x with ⟨xv, hx⟩
  have hx_mem : xv ∈ adjoin ℚ (Set.range u) := hE ▸ hx
  change ∃ (num den : MvPolynomial (Fin m) ℚ),
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) u den ≠ 0 ∧
      xv = MvPolynomial.eval₂ (algebraMap ℚ ℝ) u num /
           MvPolynomial.eval₂ (algebraMap ℚ ℝ) u den
  induction hx_mem using adjoin_induction with
  | mem y hy =>
    obtain ⟨s, rfl⟩ := hy
    exact ⟨MvPolynomial.X s, 1, by simp, by simp⟩
  | algebraMap r =>
    exact ⟨MvPolynomial.C r, 1, by simp, by simp⟩
  | add a b ha' hb' ha hb =>
    obtain ⟨na, da, hda, ea⟩ := ha (hE.symm ▸ ha')
    obtain ⟨nb, db, hdb, eb⟩ := hb (hE.symm ▸ hb')
    refine ⟨na * db + nb * da, da * db, by simp [hda, hdb], ?_⟩
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_mul, ea, eb]
    field_simp [hda, hdb]
  | inv a ha' ha =>
    obtain ⟨na, da, hda, ea⟩ := ha (hE.symm ▸ ha')
    by_cases hna : MvPolynomial.eval₂ (algebraMap ℚ ℝ) u na = 0
    · have ha0 : a = 0 := by rw [ea, hna, zero_div]
      exact ⟨0, 1, by simp, by simp [ha0]⟩
    · exact ⟨da, na, hna, by rw [ea, inv_div]⟩
  | mul a b ha' hb' ha hb =>
    obtain ⟨na, da, hda, ea⟩ := ha (hE.symm ▸ ha')
    obtain ⟨nb, db, hdb, eb⟩ := hb (hE.symm ▸ hb')
    exact ⟨na * nb, da * db, by simp [hda, hdb], by simp [ea, eb, div_mul_div_comm]⟩
private lemma mvPoly_continuous_eval₂ {m : ℕ} (P : MvPolynomial (Fin m) ℚ) :
    Continuous fun w : Fin m → ℝ => MvPolynomial.eval₂ (algebraMap ℚ ℝ) w P := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa [MvPolynomial.eval₂_C] using continuous_const
  | add a b iha ihb => simp only [MvPolynomial.eval₂_add]; exact iha.add ihb
  | mul_X a s ih => simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact ih.mul (continuous_apply s)
private lemma poly_eval_wy_cont {m : ℕ} (P : (MvPolynomial (Fin m) ℚ)[X]) :
    Continuous fun p : (Fin m → ℝ) × ℝ =>
      Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) p.1) p.2 P := by
  induction P using Polynomial.induction_on with
  | C c =>
    have hfun : (fun p : (Fin m → ℝ) × ℝ =>
        Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) p.1) p.2 (Polynomial.C c)) =
      (fun p : (Fin m → ℝ) × ℝ => MvPolynomial.eval₂ (algebraMap ℚ ℝ) p.1 c) :=
      funext fun p => by rw [Polynomial.eval₂_C]; rfl
    rw [hfun]
    exact (mvPoly_continuous_eval₂ c).comp continuous_fst
  | add a b iha ihb =>
    simp only [Polynomial.eval₂_add]
    exact iha.add ihb
  | monomial n c _ =>
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      MvPolynomial.coe_eval₂Hom]
    exact ((mvPoly_continuous_eval₂ c).comp continuous_fst).mul (continuous_snd.pow (n + 1))
private lemma exists_box_of_pos {m : ℕ} {u : Fin m → ℝ} {γ : ℝ}
    {F : (Fin m → ℝ) × ℝ → ℝ} (hcont : Continuous F) (hpos : 0 < F (u, γ)) :
    ∃ r : ℝ, 0 < r ∧ ∀ (w : Fin m → ℝ) (y : ℝ),
      (∀ s : Fin m, |w s - u s| < r) → |y - γ| ≤ r → 0 < F (w, y) := by
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (F (u, γ)) hpos
  refine ⟨ε / 2, by linarith, fun w y hw hy => ?_⟩
  have hdist : dist (w, y) (u, γ) < ε := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [dist_pi_lt_iff hε]
      intro s; rw [Real.dist_eq]; linarith [hw s]
    · rw [Real.dist_eq]; linarith
  have h := hball hdist
  rw [Real.dist_eq] at h
  linarith [(abs_lt.mp h).1]
-- Homogenization of `P : MvPolynomial (Fin N) ℤ` evaluated at `(g i / h)`
private noncomputable def clearMvAtPoly {m N : ℕ}
    (h : MvPolynomial (Fin m) ℚ) (g : Fin N → (MvPolynomial (Fin m) ℚ)[X])
    (P : MvPolynomial (Fin N) ℤ) : (MvPolynomial (Fin m) ℚ)[X] :=
  ∑ e ∈ P.support,
    Polynomial.C (MvPolynomial.C ((MvPolynomial.coeff e P : ℤ) : ℚ) * h ^ (P.totalDegree - e.sum fun _ k => k)) *
      ∏ i : Fin N, (g i) ^ (e i)
private lemma eval_clearMvAtPoly {m N : ℕ}
    (h : MvPolynomial (Fin m) ℚ) (g : Fin N → (MvPolynomial (Fin m) ℚ)[X])
    (P : MvPolynomial (Fin N) ℤ) (w : Fin m → ℝ) (y : ℝ)
    (hw : MvPolynomial.eval₂ (algebraMap ℚ ℝ) w h ≠ 0) :
    let ev := MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) w
    Polynomial.eval₂ ev y (clearMvAtPoly h g P) =
      (ev h) ^ P.totalDegree *
        MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => Polynomial.eval₂ ev y (g i) / ev h) P := by
  intro ev
  unfold clearMvAtPoly
  rw [Polynomial.eval₂_finsetSum]
  rw [MvPolynomial.eval₂_eq']
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hle : (e.sum fun _ k => k) ≤ P.totalDegree := by
    unfold MvPolynomial.totalDegree
    exact Finset.le_sup (f := fun s : Fin N →₀ ℕ => s.sum fun _ k => k) he
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, map_mul, map_pow,
    Polynomial.eval₂_finset_prod, Polynomial.eval₂_pow, div_pow, Int.coe_castRingHom]
  have hprod_sum : ∏ i : Fin N, (ev h) ^ (e i) = (ev h) ^ (e.sum fun _ k => k) := by
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    simp [Finsupp.sum_fintype]
  have hsplit : (ev h) ^ P.totalDegree =
      (ev h) ^ (P.totalDegree - e.sum fun _ k => k) * (ev h) ^ (e.sum fun _ k => k) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [Finset.prod_div_distrib, hprod_sum, hsplit]
  have hne : (ev h) ^ (e.sum fun _ k => k) ≠ 0 := pow_ne_zero _ hw
  simp only [ev, MvPolynomial.eval₂Hom_C, eq_ratCast, Rat.cast_intCast]
  field_simp [hne]
private theorem exists_rat_chart {N : ℕ} (ρ₀ : Fin N → ℝ) :
    ∃ (m : ℕ) (u : Fin m → ℝ) (γ : ℝ)
      (h : MvPolynomial (Fin m) ℚ)
      (f : (MvPolynomial (Fin m) ℚ)[X])
      (g : Fin N → (MvPolynomial (Fin m) ℚ)[X])
      (df : ℕ)
      (E : IntermediateField ℚ ℝ)
      (φ : MvPolynomial (Fin m) ℚ →+* E)
      (f₀ : E[X]),
      (∀ r, (algebraMap E ℝ) (φ r) = MvPolynomial.eval₂ (algebraMap ℚ ℝ) u r) ∧
      Function.Injective φ ∧
      f₀.Monic ∧ Irreducible f₀ ∧ f₀.natDegree = df ∧
      Polynomial.eval₂ (algebraMap E ℝ) γ f₀ = 0 ∧
      f.map φ = Polynomial.C (φ h) * f₀ ∧
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) u h ≠ 0 ∧
      (∀ i : Fin N,
        Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) γ (g i) =
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) u h * ρ₀ i) ∧
      f.coeff df = h ∧
      f.natDegree ≤ df ∧
      Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) γ f = 0 ∧
      Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) γ f.derivative ≠ 0 ∧
      (∀ P : MvPolynomial (Fin N) ℤ,
        MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ₀ P = 0 →
        ∃ (dP : MvPolynomial (Fin m) ℚ) (QP : (MvPolynomial (Fin m) ℚ)[X]),
          MvPolynomial.eval₂ (algebraMap ℚ ℝ) u dP ≠ 0 ∧
          Polynomial.C dP * clearMvAtPoly h g P = f * QP) := by
  let F : IntermediateField ℚ ℝ := adjoin ℚ (Set.range ρ₀)
  haveI : FinTrdeg ℚ F := by
    have hfg : F.FG := fg_adjoin_of_finite (Set.finite_range ρ₀)
    have htop : (⊤ : IntermediateField ℚ F).FG := by
      have hsub : ∀ (x : ℝ) (hx : x ∈ F),
          (⟨x, hx⟩ : F) ∈ adjoin ℚ (Set.range fun i : Fin N =>
            (⟨ρ₀ i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : F)) := by
        intro x hx
        induction hx using adjoin_induction with
        | mem y hy =>
          obtain ⟨i, rfl⟩ := hy
          exact subset_adjoin ℚ _ ⟨i, rfl⟩
        | algebraMap r => exact algebraMap_mem _ r
        | add a b _ _ ha hb => exact add_mem ha hb
        | inv a _ ha => exact inv_mem ha
        | mul a b _ _ ha hb => exact mul_mem ha hb
      have : (⊤ : IntermediateField ℚ F) =
          adjoin ℚ (Set.range fun i : Fin N =>
            (⟨ρ₀ i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : F)) :=
        le_antisymm (fun ⟨x, hx⟩ _ => hsub x hx) le_top
      rw [this]
      exact fg_adjoin_of_finite (Set.finite_range _)
    exact ⟨⟨⊤, htop, inferInstance⟩⟩
  obtain ⟨sB, hsB⟩ := exists_finset_isTranscendenceBasis ℚ F
  let m := sB.card
  let eB : Fin m ≃ sB := sB.equivFin.symm
  let uF : Fin m → F := fun s => (eB s).val
  let u : Fin m → ℝ := fun s => (uF s).val
  have hu_ind : AlgebraicIndependent ℚ u := by
    have h1 : AlgebraicIndependent ℚ uF := hsB.1.comp eB eB.injective
    refine algebraicIndependent_iff.mpr fun p hp => ?_
    apply algebraicIndependent_iff.mp h1 p
    apply Subtype.ext
    have hp' : MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun s => (uF s).val) p = 0 := hp
    have hmap : (F.val.toRingHom (MvPolynomial.eval₂ (algebraMap ℚ F) uF p)) = 0 := by
      rw [MvPolynomial.hom_eval₂]; exact hp'
    simpa [MvPolynomial.aeval_def] using hmap
  let E : IntermediateField ℚ ℝ := adjoin ℚ (Set.range u)
  let EF : IntermediateField ℚ F := adjoin ℚ (Set.range uF)
  have hEF_alg : Algebra.IsAlgebraic EF F := by
    have hrng : Set.range uF = (sB : Set F) := by
      ext x; simp only [Set.mem_range, uF]
      constructor
      · rintro ⟨s, rfl⟩; exact (eB s).property
      · intro hx; exact ⟨eB.symm ⟨x, hx⟩, by simp⟩
    have hEq' : adjoin ℚ (Set.range ((↑) : sB → F)) = EF := by
      dsimp [EF]; congr 1; rw [Subtype.range_coe, ← hrng]
    have halg : Algebra.IsAlgebraic (adjoin ℚ (Set.range ((↑) : sB → F))) F :=
      hsB.isAlgebraic_field
    exact ⟨fun x => by
      obtain ⟨p, hp0, hpz⟩ := halg.isAlgebraic x
      let e := (equivOfEq hEq').toRingEquiv
      refine ⟨p.map e.toRingHom, (Polynomial.map_ne_zero_iff e.injective).mpr hp0, ?_⟩
      have : Polynomial.aeval x (p.map e.toRingHom) = Polynomial.aeval x p := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap EF F).comp e.toRingHom =
            algebraMap (adjoin ℚ (Set.range ((↑) : sB → F))) F :=
          RingHom.ext fun _ => rfl
        rw [hcomp]; rfl
      exact this.trans hpz⟩
  haveI : FiniteDimensional EF F := by
    let gens : Set F := Set.range fun i : Fin N =>
      (⟨ρ₀ i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : F)
    have hgen : adjoin EF gens = ⊤ := by
      apply le_antisymm le_top
      intro x _
      rcases x with ⟨x, hx⟩
      induction hx using adjoin_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact subset_adjoin EF gens ⟨i, rfl⟩
      | algebraMap r => exact algebraMap_mem _ (algebraMap ℚ EF r)
      | add a b _ _ ha hb => exact add_mem (ha trivial) (hb trivial)
      | inv a _ ha => exact inv_mem (ha trivial)
      | mul a b _ _ ha hb => exact mul_mem (ha trivial) (hb trivial)
    have hfd : FiniteDimensional EF (adjoin EF gens) :=
      finiteDimensional_adjoin fun x _ => (hEF_alg.isAlgebraic x).isIntegral
    haveI := hfd
    let eTop : (adjoin EF gens) ≃ₗ[EF] F :=
      (equivOfEq hgen).toLinearEquiv.trans IntermediateField.topEquiv.toLinearEquiv
    exact eTop.finiteDimensional
  haveI : Algebra.IsSeparable EF F := inferInstance
  obtain ⟨γF, hγF⟩ := Field.exists_primitive_element EF F
  let γ : ℝ := γF.val
  let eE_to : EF →+* E :=
    { toFun := fun x => ⟨x.val.val, by
        rcases x with ⟨x, hx⟩
        induction hx using adjoin_induction with
        | mem y hy => obtain ⟨s, rfl⟩ := hy; exact subset_adjoin ℚ _ ⟨s, rfl⟩
        | algebraMap r => exact algebraMap_mem E r
        | add a b _ _ ha hb => exact add_mem ha hb
        | inv a _ ha => exact inv_mem ha
        | mul a b _ _ ha hb => exact mul_mem ha hb⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let eE_inv : E →+* EF :=
    { toFun := fun x => ⟨⟨x.val, by
        rcases x with ⟨x, hx⟩
        induction hx using adjoin_induction with
        | mem y hy => obtain ⟨s, rfl⟩ := hy; exact (uF s).property
        | algebraMap r => exact algebraMap_mem F r
        | add a b _ _ ha hb => exact add_mem ha hb
        | inv a _ ha => exact inv_mem ha
        | mul a b _ _ ha hb => exact mul_mem ha hb⟩, by
        rcases x with ⟨x, hx⟩
        induction hx using adjoin_induction with
        | mem y hy => obtain ⟨s, rfl⟩ := hy; exact subset_adjoin ℚ _ ⟨s, rfl⟩
        | algebraMap r => exact algebraMap_mem EF r
        | add a b _ _ ha hb => exact add_mem ha hb
        | inv a _ ha => exact inv_mem ha
        | mul a b _ _ ha hb => exact mul_mem ha hb⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let eE : EF ≃+* E :=
    { toFun := eE_to
      invFun := eE_inv
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let f₀ : E[X] := (minpoly EF γF).map eE.toRingHom
  have hf₀_monic : f₀.Monic := (minpoly.monic (Algebra.IsSeparable.isIntegral EF γF)).map _
  have hf₀_irr : Irreducible f₀ :=
    MulEquiv.irreducible_iff (Polynomial.mapEquiv eE).toMulEquiv |>.mpr
      (minpoly.irreducible (Algebra.IsSeparable.isIntegral EF γF))
  have hf₀_root : Polynomial.aeval γ f₀ = 0 := by
    have h0 := minpoly.aeval EF γF
    have h0' : (minpoly EF γF).eval₂ (algebraMap EF F) γF = 0 := h0
    have hval := congrArg (fun z : F => z.val) h0'
    rw [show (0 : F).val = 0 from rfl] at hval
    have hhom : F.val.toRingHom ((minpoly EF γF).eval₂ (algebraMap EF F) γF) =
        (minpoly EF γF).eval₂ (F.val.toRingHom.comp (algebraMap EF F)) γ := by
      rw [Polynomial.hom_eval₂]; rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hhom.symm.trans hval
  have hf₀_deriv : Polynomial.aeval γ f₀.derivative ≠ 0 := by
    have hcop : IsCoprime f₀ f₀.derivative := hf₀_irr.separable
    intro h0
    obtain ⟨a, b, hab⟩ := hcop
    have hev := congrArg (Polynomial.aeval γ) hab
    simp [hf₀_root, h0] at hev
  -- Express every ρ₀ i as qE i (γ)
  have hgen_poly : ∀ i : Fin N, ∃ q : E[X], Polynomial.aeval γ q = ρ₀ i := by
    intro i
    let xF : F := ⟨ρ₀ i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    have hx_mem : xF ∈ Algebra.adjoin EF {γF} := by
      have h1 : xF ∈ (adjoin EF {γF}).toSubalgebra := by
        show xF ∈ adjoin EF {γF}; rw [hγF]; trivial
      rw [adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsSeparable.isIntegral EF γF).isAlgebraic] at h1
      exact h1
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx_mem
    obtain ⟨qEF, hqEF⟩ := hx_mem
    refine ⟨qEF.map eE.toRingHom, ?_⟩
    have hhom : F.val.toRingHom (Polynomial.eval₂ (algebraMap EF F) γF qEF) =
        Polynomial.eval₂ (F.val.toRingHom.comp (algebraMap EF F)) γ qEF := by
      rw [Polynomial.hom_eval₂]; rfl
    have hval : (Polynomial.eval₂ (algebraMap EF F) γF qEF).val = ρ₀ i :=
      congrArg (fun z : F => z.val) hqEF
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hhom.symm.trans hval
  choose qE hqE using hgen_poly
  -- Helper: clear denominators of any r : E[X]
  have clear_one : ∀ r : E[X],
      ∃ (d : MvPolynomial (Fin m) ℚ) (P : (MvPolynomial (Fin m) ℚ)[X]),
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) u d ≠ 0 ∧
        P.natDegree ≤ r.natDegree ∧
        ∀ t : ℕ, MvPolynomial.eval₂ (algebraMap ℚ ℝ) u (P.coeff t) =
          MvPolynomial.eval₂ (algebraMap ℚ ℝ) u d * (r.coeff t : ℝ) := by
    intro r
    have hc : ∀ t : Fin (r.natDegree + 1),
        ∃ (num den : MvPolynomial (Fin m) ℚ),
          MvPolynomial.eval₂ (algebraMap ℚ ℝ) u den ≠ 0 ∧
          (r.coeff t.val : ℝ) = MvPolynomial.eval₂ (algebraMap ℚ ℝ) u num /
                                MvPolynomial.eval₂ (algebraMap ℚ ℝ) u den :=
      fun t => exists_denom_clearing_mv u E rfl (r.coeff t.val)
    choose num den hden hnum using hc
    let d : MvPolynomial (Fin m) ℚ := ∏ t : Fin (r.natDegree + 1), den t
    have hd_ne : MvPolynomial.eval₂ (algebraMap ℚ ℝ) u d ≠ 0 := by
      have hmp : MvPolynomial.eval₂ (algebraMap ℚ ℝ) u d =
          ∏ t : Fin (r.natDegree + 1), MvPolynomial.eval₂ (algebraMap ℚ ℝ) u (den t) :=
        map_prod (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) _ _
      rw [hmp]
      exact Finset.prod_ne_zero_iff.mpr fun t _ => hden t
    let P : (MvPolynomial (Fin m) ℚ)[X] :=
      ∑ t : Fin (r.natDegree + 1),
        Polynomial.C (num t * ∏ s ∈ Finset.univ.erase t, den s) * Polynomial.X ^ t.val
    refine ⟨d, P, hd_ne, ?_, ?_⟩
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      exact Finset.sup_le fun t _ =>
        (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_X_pow t.val).le.trans (Nat.lt_succ_iff.mp t.isLt))
    · intro t
      by_cases ht : t < r.natDegree + 1
      · have hcoeff : P.coeff t = num ⟨t, ht⟩ * ∏ s ∈ Finset.univ.erase ⟨t, ht⟩, den s := by
          simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single ⟨t, ht⟩]
          · simp
          · intro b _ hb; simp [show t ≠ b.val from fun h => hb (Fin.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hcoeff, hnum ⟨t, ht⟩]
        have hprod := Finset.mul_prod_erase Finset.univ
          (fun s => MvPolynomial.eval₂ (algebraMap ℚ ℝ) u (den s)) (Finset.mem_univ ⟨t, ht⟩)
        simp only [d, MvPolynomial.eval₂_mul]
        rw [show MvPolynomial.eval₂ (algebraMap ℚ ℝ) u (∏ s : Fin (r.natDegree + 1), den s) =
            ∏ s : Fin (r.natDegree + 1), MvPolynomial.eval₂ (algebraMap ℚ ℝ) u (den s) from
          map_prod (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) _ _]
        rw [show MvPolynomial.eval₂ (algebraMap ℚ ℝ) u (∏ s ∈ Finset.univ.erase ⟨t, ht⟩, den s) =
            ∏ s ∈ Finset.univ.erase ⟨t, ht⟩, MvPolynomial.eval₂ (algebraMap ℚ ℝ) u (den s) from
          map_prod (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) _ _]
        rw [← hprod]
        have hdt := hden ⟨t, ht⟩
        field_simp [hdt]
      · have hcoeff : P.coeff t = 0 := by
          simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [show t ≠ b.val by have := b.isLt; omega]
        rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
  obtain ⟨df₀, Pf₀, hdf₀_ne, hPf₀_deg, hPf₀_eq⟩ := clear_one f₀
  have hclear_q : ∀ i : Fin N, ∃ (d : MvPolynomial (Fin m) ℚ) (P : (MvPolynomial (Fin m) ℚ)[X]),
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) u d ≠ 0 ∧
      P.natDegree ≤ (qE i).natDegree ∧
      ∀ t : ℕ, MvPolynomial.eval₂ (algebraMap ℚ ℝ) u (P.coeff t) =
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) u d * ((qE i).coeff t : ℝ) :=
    fun i => clear_one (qE i)
  choose dq Pq hdq_ne hPq_deg hPq_eq using hclear_q
  let h : MvPolynomial (Fin m) ℚ := df₀ * ∏ i : Fin N, dq i
  have hh_ne : MvPolynomial.eval₂ (algebraMap ℚ ℝ) u h ≠ 0 := by
    have h1 : MvPolynomial.eval₂ (algebraMap ℚ ℝ) u h =
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) u df₀ *
          ∏ i : Fin N, MvPolynomial.eval₂ (algebraMap ℚ ℝ) u (dq i) := by
      dsimp [h]
      rw [MvPolynomial.eval₂_mul]
      exact congrArg _ (map_prod (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) _ _)
    rw [h1]
    exact mul_ne_zero hdf₀_ne (Finset.prod_ne_zero_iff.mpr fun i _ => hdq_ne i)
  let f : (MvPolynomial (Fin m) ℚ)[X] := Polynomial.C (∏ i : Fin N, dq i) * Pf₀
  let g : Fin N → (MvPolynomial (Fin m) ℚ)[X] := fun i =>
    Polynomial.C (df₀ * ∏ j ∈ Finset.univ.erase i, dq j) * Pq i
  -- Ring hom φ : MvPolynomial (Fin m) ℚ →+* E (injective by algebraic independence of u!)
  let φ : MvPolynomial (Fin m) ℚ →+* E :=
    MvPolynomial.eval₂Hom (algebraMap ℚ E) (fun s => ⟨u s, subset_adjoin ℚ _ ⟨s, rfl⟩⟩)
  have hφ_coe : ∀ r : MvPolynomial (Fin m) ℚ,
      (φ r : ℝ) = MvPolynomial.eval₂ (algebraMap ℚ ℝ) u r := by
    intro r
    change (algebraMap E ℝ) (MvPolynomial.eval₂ (algebraMap ℚ E) _ r) = _
    rw [MvPolynomial.hom_eval₂]; rfl
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    apply algebraicIndependent_iff.mp hu_ind r
    rw [MvPolynomial.aeval_def, ← hφ_coe r, hr]; rfl
  have hφ_comp : (algebraMap E ℝ).comp φ = MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u :=
    RingHom.ext fun r => hφ_coe r
  have hf_map : f.map φ = Polynomial.C (φ h) * f₀ := by
    ext t
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    simp only [Polynomial.coeff_C_mul, map_mul, coe_mul, hφ_coe, hPf₀_eq]
    dsimp [h]; rw [MvPolynomial.eval₂_mul]; ring
  have hg_eval : ∀ i : Fin N,
      Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) γ (g i) =
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) u h * ρ₀ i := by
    intro i
    have hmap : (g i).map φ = Polynomial.C (φ h) * qE i := by
      ext t
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      simp only [Polynomial.coeff_C_mul, map_mul, coe_mul, hφ_coe, hPq_eq]
      have hprod : MvPolynomial.eval₂ (algebraMap ℚ ℝ) u (dq i) *
          MvPolynomial.eval₂ (algebraMap ℚ ℝ) u (∏ j ∈ Finset.univ.erase i, dq j) =
          MvPolynomial.eval₂ (algebraMap ℚ ℝ) u (∏ j : Fin N, dq j) := by
        have h1 := Finset.mul_prod_erase Finset.univ dq (Finset.mem_univ i)
        have h2 := congrArg (MvPolynomial.eval₂ (algebraMap ℚ ℝ) u) h1
        simpa only [MvPolynomial.eval₂_mul] using h2
      dsimp [h]; simp only [MvPolynomial.eval₂_mul]
      rw [← hprod]; ring
    have := congrArg (Polynomial.aeval γ) hmap
    simp only [Polynomial.aeval_def, Polynomial.eval₂_map, hφ_comp, map_mul, Polynomial.eval₂_C] at this
    rw [this, show (algebraMap E ℝ) (φ h) = MvPolynomial.eval₂ (algebraMap ℚ ℝ) u h from hφ_coe h,
        show Polynomial.eval₂ (algebraMap E ℝ) γ (qE i) = ρ₀ i from hqE i]
  let df := f₀.natDegree
  have hf_coeff_df : f.coeff df = h := by
    apply hφ_inj
    have := congrArg (fun p : E[X] => p.coeff df) hf_map
    have hlc : f₀.coeff df = 1 := hf₀_monic.leadingCoeff
    simpa [Polynomial.coeff_map, Polynomial.coeff_C_mul, hlc] using this
  have hf_deg_le : f.natDegree ≤ df :=
    (Polynomial.natDegree_C_mul_le _ _).trans hPf₀_deg
  have hf_eval_0 : Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) γ f = 0 := by
    have := congrArg (Polynomial.aeval γ) hf_map
    simp only [Polynomial.aeval_def, Polynomial.eval₂_map, hφ_comp, map_mul, Polynomial.eval₂_C,
      show Polynomial.eval₂ (algebraMap E ℝ) γ f₀ = 0 from hf₀_root, mul_zero] at this
    exact this
  have hf_deriv_ne : Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) γ f.derivative ≠ 0 := by
    have := congrArg (fun p : E[X] => Polynomial.aeval γ p.derivative) hf_map
    simp only [Polynomial.derivative_map, Polynomial.derivative_C_mul, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_def, Polynomial.eval₂_map, hφ_comp] at this
    rw [this, Polynomial.eval₂_C, show (algebraMap E ℝ) (φ h) = MvPolynomial.eval₂ (algebraMap ℚ ℝ) u h from hφ_coe h]
    exact mul_ne_zero hh_ne hf₀_deriv
  have heq_cert : ∀ P : MvPolynomial (Fin N) ℤ,
      MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ₀ P = 0 →
      ∃ (dP : MvPolynomial (Fin m) ℚ) (QP : (MvPolynomial (Fin m) ℚ)[X]),
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) u dP ≠ 0 ∧
        Polynomial.C dP * clearMvAtPoly h g P = f * QP := by
    intro P hP0
    have hPt0 : Polynomial.aeval γ ((clearMvAtPoly h g P).map φ) = 0 := by
      have h1 : Polynomial.aeval γ ((clearMvAtPoly h g P).map φ) =
          Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) γ (clearMvAtPoly h g P) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ_comp]
      rw [h1, eval_clearMvAtPoly h g P u γ hh_ne]
      have hdiv : (fun i => Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) γ (g i) /
          MvPolynomial.eval₂ (algebraMap ℚ ℝ) u h) = ρ₀ := by
        funext i; rw [hg_eval i]; exact mul_div_cancel_left₀ _ hh_ne
      simp [hdiv, hP0]
    have hdvd : f₀ ∣ (clearMvAtPoly h g P).map φ := by
      have : minpoly E γ ∣ (clearMvAtPoly h g P).map φ := minpoly.dvd E γ hPt0
      rwa [show minpoly E γ = f₀ from
        (minpoly.eq_of_irreducible_of_monic hf₀_irr hf₀_root hf₀_monic).symm] at this
    obtain ⟨Q₀, hQ₀⟩ := hdvd
    obtain ⟨dQ, PQ, hdQ_ne, _, hPQ_eq⟩ := clear_one Q₀
    have hPQ_map : PQ.map φ = Polynomial.C (φ dQ) * Q₀ := by
      ext t
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      simp only [coe_mul, hφ_coe, hPQ_eq]
    refine ⟨h * dQ, PQ, by simp [hh_ne, hdQ_ne], ?_⟩
    apply Polynomial.map_injective φ hφ_inj
    simp only [Polynomial.map_mul, Polynomial.map_C, hf_map, hPQ_map, map_mul, hQ₀]
    ring
  exact ⟨m, u, γ, h, f, g, df, E, φ, f₀, hφ_coe, hφ_inj, hf₀_monic, hf₀_irr, rfl,
    hf₀_root, hf_map, hh_ne, hg_eval, hf_coeff_df, hf_deg_le, hf_eval_0, hf_deriv_ne, heq_cert⟩
private lemma degreeOf_resultant_le {m df dA dw : ℕ}
    (f A : (MvPolynomial (Fin m) ℚ)[X])
    (hf : ∀ t s, (f.coeff t).degreeOf s ≤ dw)
    (hA : ∀ t s, (A.coeff t).degreeOf s ≤ dw)
    (s : Fin m) :
    (Polynomial.resultant f A df dA).degreeOf s ≤ (df + dA) * dw := by
  unfold Polynomial.resultant
  rw [Matrix.det_apply]
  refine (MvPolynomial.degreeOf_sum_le s _ _).trans ?_
  refine Finset.sup_le fun σ _ => ?_
  have hterm : (∑ x : Fin (df + dA),
      (Polynomial.sylvester f A df dA (σ x) x).degreeOf s) ≤ (df + dA) * dw := by
    calc ∑ x : Fin (df + dA), (Polynomial.sylvester f A df dA (σ x) x).degreeOf s
        ≤ ∑ _x : Fin (df + dA), dw := by
          refine Finset.sum_le_sum fun x _ => ?_
          unfold Polynomial.sylvester
          simp only [Matrix.of_apply]
          induction x using Fin.addCases with
          | left j₁ =>
            simp only [Fin.addCases_left]
            split_ifs
            · exact hA _ s
            · rw [MvPolynomial.degreeOf_zero]; exact Nat.zero_le _
          | right j₁ =>
            simp only [Fin.addCases_right]
            split_ifs
            · exact hf _ s
            · rw [MvPolynomial.degreeOf_zero]; exact Nat.zero_le _
      _ = (df + dA) * dw := by simp
  have hprod : (∏ x : Fin (df + dA), Polynomial.sylvester f A df dA (σ x) x).degreeOf s ≤ (df + dA) * dw :=
    (MvPolynomial.degreeOf_prod_le s _ _).trans hterm
  rw [Units.smul_def, zsmul_eq_mul]
  have hsign_eq : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) ℚ) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℚ) := by
    change ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) ℚ) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℚ)
    rw [map_intCast]
  refine (MvPolynomial.degreeOf_mul_le s _ _).trans ?_
  rw [hsign_eq, MvPolynomial.degreeOf_C, zero_add]
  exact hprod
theorem exists_real_algebraic_clause_point {N k n : ℕ}
    (C : List (MvPolynomial (Fin N) ℤ × ℕ))
    (ρ₀ : Fin N → ℝ)
    (hC : ∀ l ∈ C,
      (l.2 = 0 ∧ MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ₀ l.1 = 0) ∨
      (l.2 = 1 ∧ 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ₀ l.1) ∨
      (l.2 = 2 ∧ MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ₀ l.1 < 0))
    (vIdx : Fin k → Fin n → Fin N) :
    ∃ ρ : Fin N → ℝ,
      (∀ i : Fin N, IsAlgebraic ℚ (ρ i)) ∧
      (∀ l ∈ C,
        (l.2 = 0 ∧ MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ l.1 = 0) ∨
        (l.2 = 1 ∧ 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ l.1) ∨
        (l.2 = 2 ∧ MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ l.1 < 0)) ∧
      (∀ (a : Fin n → ℤ) (i : Fin k),
        (∑ j : Fin n, (a j : ℝ) * ρ₀ (vIdx i j)) ≠ 0 →
        (∑ j : Fin n, (a j : ℝ) * ρ (vIdx i j)) ≠ 0) := by
  obtain ⟨m, u, γ, h, f, g, df, E, φ, f₀, hφ_coe, hφ_inj, hf₀_monic, hf₀_irr, hf₀_deg,
    hf₀_root, hf_map, hh_ne, hg_eval, hf_coeff_df, hf_deg_le, hf_eval_0, hf_deriv_ne, heq_cert⟩ :=
    exists_rat_chart ρ₀
  have hφ_comp : (algebraMap E ℝ).comp φ = MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u :=
    RingHom.ext fun r => hφ_coe r
  -- Build open box around (u, γ) using 1D IVT on f
  let sgn : ℝ := if 0 < Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) γ f.derivative
    then 1 else -1
  have hsgn_pos : 0 < sgn * Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) γ f.derivative := by
    dsimp [sgn]; split_ifs with hp
    · linarith
    · push Not at hp; linarith [lt_of_le_of_ne hp hf_deriv_ne]
  have hderiv_cont : Continuous fun y : ℝ =>
      sgn * Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) y f.derivative :=
    continuous_const.mul ((poly_eval_wy_cont f.derivative).comp (continuous_const.prodMk continuous_id))
  obtain ⟨η₀, hη₀_pos, hη₀_d⟩ := exists_box_of_pos (u := u) (γ := γ)
    (F := fun p => sgn * Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) p.2 f.derivative)
    ((poly_eval_wy_cont f.derivative).comp (continuous_const.prodMk continuous_snd) |>.const_mul sgn)
    hsgn_pos
  have hf_lo_neg : sgn * Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) (γ - η₀) f < 0 := by
    let φy : ℝ → ℝ := fun y => sgn * Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) y f
    have hsm : StrictMonoOn φy (Set.Icc (γ - η₀) (γ + η₀)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
      · exact ((poly_eval_wy_cont f).comp (continuous_const.prodMk continuous_id) |>.const_mul sgn).continuousOn
      · intro y hy
        rw [interior_Icc] at hy
        have hd : HasDerivAt φy
            (sgn * Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) y f.derivative) y := by
          have h1 := Polynomial.hasDerivAt (f.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u)) y
          rw [Polynomial.derivative_map] at h1
          simpa [φy, Polynomial.eval_map] using h1.const_mul sgn
        rw [hd.deriv]
        exact hη₀_d u y (fun _ => by simp [hη₀_pos]) (by rw [abs_le]; constructor <;> linarith [hy.1, hy.2])
    have h0 : φy γ = 0 := by simp [φy, hf_eval_0]
    exact h0 ▸ hsm ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hf_hi_pos : 0 < sgn * Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) (γ + η₀) f := by
    let φy : ℝ → ℝ := fun y => sgn * Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) y f
    have hsm : StrictMonoOn φy (Set.Icc (γ - η₀) (γ + η₀)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
      · exact ((poly_eval_wy_cont f).comp (continuous_const.prodMk continuous_id) |>.const_mul sgn).continuousOn
      · intro y hy
        rw [interior_Icc] at hy
        have hd : HasDerivAt φy
            (sgn * Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) y f.derivative) y := by
          have h1 := Polynomial.hasDerivAt (f.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u)) y
          rw [Polynomial.derivative_map] at h1
          simpa [φy, Polynomial.eval_map] using h1.const_mul sgn
        rw [hd.deriv]
        exact hη₀_d u y (fun _ => by simp [hη₀_pos]) (by rw [abs_le]; constructor <;> linarith [hy.1, hy.2])
    have h0 : φy γ = 0 := by simp [φy, hf_eval_0]
    exact h0 ▸ hsm ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  -- Collect all open conditions into one finite list
  have heq_certs : ∀ l ∈ C, l.2 = 0 →
      ∃ (dP : MvPolynomial (Fin m) ℚ) (QP : (MvPolynomial (Fin m) ℚ)[X]),
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) u dP ≠ 0 ∧
        Polynomial.C dP * clearMvAtPoly h g l.1 = f * QP := by
    intro l hl h0
    rcases hC l hl with ⟨_, hP0⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
    · exact heq_cert l.1 hP0
    · omega
    · omega
  let eqLits := C.filter fun l => decide (l.2 = 0)
  have hdp_all : ∀ l ∈ eqLits, ∃ dP QP,
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) u dP ≠ 0 ∧
      Polynomial.C dP * clearMvAtPoly h g l.1 = f * QP := by
    intro l hl
    have hm := List.mem_filter.mp hl
    exact heq_certs l hm.1 (of_decide_eq_true hm.2)
  let eqConds : List ((Fin m → ℝ) × ℝ → ℝ) :=
    eqLits.attach.map fun ⟨l, hl⟩ =>
      let dP := (hdp_all l hl).choose
      fun p => (MvPolynomial.eval₂ (algebraMap ℚ ℝ) p.1 dP) ^ 2
  let strictLits := C.filter fun l => decide (l.2 ≠ 0)
  let strictConds : List ((Fin m → ℝ) × ℝ → ℝ) :=
    strictLits.map fun l =>
      let s := if l.2 = 1 then (1 : ℝ) else -1
      fun p => s * MvPolynomial.eval₂ (Int.castRingHom ℝ)
        (fun i => Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) p.1) p.2 (g i) /
                  MvPolynomial.eval₂ (algebraMap ℚ ℝ) p.1 h) l.1
  -- Strict inequalities radius r₅ first, THEN η := min η₀ r₅, THEN IVT on [γ - η, γ + η]!
  have hpt_h : ∃ r > 0, ∀ w : Fin m → ℝ, (∀ s, |w s - u s| < r) →
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) w h ≠ 0 := by
    obtain ⟨r, hr, hpos⟩ := exists_box_of_pos (u := u) (γ := γ)
      (F := fun p => (MvPolynomial.eval₂ (algebraMap ℚ ℝ) p.1 h) ^ 2)
      (((mvPoly_continuous_eval₂ h).comp continuous_fst).pow 2)
      (by positivity [hh_ne])
    exact ⟨r, hr, fun w hw => by
      have := hpos w γ hw (by simp [le_of_lt hr]); intro hz; simp [hz] at this⟩
  have hbox_nz : ∀ (P : MvPolynomial (Fin m) ℚ),
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) u P ≠ 0 →
      ∃ r > 0, ∀ w : Fin m → ℝ, (∀ s, |w s - u s| < r) →
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) w P ≠ 0 := by
    intro P hP
    obtain ⟨r, hr, hpos⟩ := exists_box_of_pos (u := u) (γ := γ)
      (F := fun p => (MvPolynomial.eval₂ (algebraMap ℚ ℝ) p.1 P) ^ 2)
      (((mvPoly_continuous_eval₂ P).comp continuous_fst).pow 2)
      (sq_pos_of_ne_zero hP)
    exact ⟨r, hr, fun w hw hz => by
      have := hpos w γ hw (by simp [le_of_lt hr])
      simp [hz] at this⟩
  have hpt_eq : ∀ (ls : List (MvPolynomial (Fin N) ℤ × ℕ)),
      (∀ l ∈ ls, l ∈ eqLits) →
      ∃ r > 0, ∀ l ∈ ls, ∀ (hl : l ∈ eqLits) (w : Fin m → ℝ),
        (∀ s, |w s - u s| < r) →
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) w (hdp_all l hl).choose ≠ 0 := by
    intro ls
    induction ls with
    | nil => intro _; exact ⟨1, one_pos, fun _ h => nomatch h⟩
    | cons a as ih =>
      intro hsub
      have ha : a ∈ eqLits := hsub a (List.mem_cons_self ..)
      obtain ⟨r₁, hr₁, h₁⟩ := hbox_nz (hdp_all a ha).choose (hdp_all a ha).choose_spec.choose_spec.1
      obtain ⟨r₂, hr₂, h₂⟩ := ih (fun l hl => hsub l (List.mem_cons_of_mem a hl))
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun l hl hlE w hw => ?_⟩
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact h₁ w (fun s => (hw s).trans_le (min_le_left _ _))
      · exact h₂ l hl' hlE w (fun s => (hw s).trans_le (min_le_right _ _))
  have hpt_str : ∀ (ls : List (MvPolynomial (Fin N) ℤ × ℕ)),
      (∀ l ∈ ls, l ∈ C ∧ l.2 ≠ 0) →
      ∃ r > 0, ∀ l ∈ ls, ∀ (w : Fin m → ℝ) (y : ℝ),
        (∀ s, |w s - u s| < r) → |y - γ| ≤ r →
        let ρwy := fun i => Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) w) y (g i) /
          MvPolynomial.eval₂ (algebraMap ℚ ℝ) w h
        (l.2 = 1 ∧ 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) ρwy l.1) ∨
        (l.2 = 2 ∧ MvPolynomial.eval₂ (Int.castRingHom ℝ) ρwy l.1 < 0) := by
    intro ls
    induction ls with
    | nil => intro _; exact ⟨1, one_pos, fun _ h => nomatch h⟩
    | cons a as ih =>
      intro hsub
      obtain ⟨haC, haNe⟩ := hsub a (List.mem_cons_self ..)
      let ρf : (Fin m → ℝ) × ℝ → Fin N → ℝ := fun p i =>
        Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) p.1) p.2 (g i) /
          MvPolynomial.eval₂ (algebraMap ℚ ℝ) p.1 h
      have hρf_cont : ∀ i, ContinuousAt (fun p => ρf p i) (u, γ) := fun i =>
        ((poly_eval_wy_cont (g i)).continuousAt).div
          ((mvPoly_continuous_eval₂ h).comp continuous_fst).continuousAt hh_ne
      have hρf_u : ρf (u, γ) = ρ₀ := by
        funext i; dsimp [ρf]; rw [hg_eval i]; exact mul_div_cancel_left₀ _ hh_ne
      have hF_cont : ContinuousAt (fun p => MvPolynomial.eval₂ (Int.castRingHom ℝ) (ρf p) a.1) (u, γ) := by
        rw [show (fun p => MvPolynomial.eval₂ (Int.castRingHom ℝ) (ρf p) a.1) =
            fun p => ∑ e ∈ a.1.support, ((MvPolynomial.coeff e a.1 : ℤ) : ℝ) * ∏ i : Fin N, (ρf p i) ^ (e i) from
          funext fun p => by
            rw [MvPolynomial.eval₂_eq']
            refine Finset.sum_congr rfl fun e _ => ?_
            simp]
        refine tendsto_finset_sum _ fun e _ => ContinuousAt.mul continuousAt_const ?_
        exact tendsto_finset_prod _ fun i _ => (hρf_cont i).pow (e i)
      have hsign_a : (a.2 = 1 ∧ 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ₀ a.1) ∨
          (a.2 = 2 ∧ MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ₀ a.1 < 0) := by
        rcases hC a haC with ⟨h0, _⟩ | h1 | h2
        · exact absurd h0 haNe
        · exact Or.inl h1
        · exact Or.inr h2
      have h₁ : ∃ r₁ > 0, ∀ (w : Fin m → ℝ) (y : ℝ),
          (∀ s, |w s - u s| < r₁) → |y - γ| ≤ r₁ →
          (a.2 = 1 ∧ 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) (ρf (w, y)) a.1) ∨
          (a.2 = 2 ∧ MvPolynomial.eval₂ (Int.castRingHom ℝ) (ρf (w, y)) a.1 < 0) := by
        rcases hsign_a with ⟨ha1, hpos⟩ | ⟨ha2, hneg⟩
        · obtain ⟨ε, hε, hb⟩ := Metric.continuousAt_iff.mp hF_cont
            (MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ₀ a.1) hpos
          refine ⟨ε / 2, by linarith, fun w y hw hy => Or.inl ⟨ha1, ?_⟩⟩
          have hdist : dist (w, y) (u, γ) < ε := by
            rw [Prod.dist_eq, max_lt_iff]
            exact ⟨(dist_pi_lt_iff hε).mpr fun s => by rw [Real.dist_eq]; linarith [hw s],
                   by rw [Real.dist_eq]; linarith⟩
          have := hb hdist; rw [Real.dist_eq, hρf_u] at this; linarith [(abs_lt.mp this).1]
        · obtain ⟨ε, hε, hb⟩ := Metric.continuousAt_iff.mp hF_cont
            (-MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ₀ a.1) (by linarith)
          refine ⟨ε / 2, by linarith, fun w y hw hy => Or.inr ⟨ha2, ?_⟩⟩
          have hdist : dist (w, y) (u, γ) < ε := by
            rw [Prod.dist_eq, max_lt_iff]
            exact ⟨(dist_pi_lt_iff hε).mpr fun s => by rw [Real.dist_eq]; linarith [hw s],
                   by rw [Real.dist_eq]; linarith⟩
          have := hb hdist; rw [Real.dist_eq, hρf_u] at this; linarith [(abs_lt.mp this).2]
      obtain ⟨r₁, hr₁, h₁'⟩ := h₁
      obtain ⟨r₂, hr₂, h₂'⟩ := ih (fun l hl => hsub l (List.mem_cons_of_mem a hl))
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun l hl w y hw hy => ?_⟩
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact h₁' w y (fun s => (hw s).trans_le (min_le_left _ _)) (hy.trans (min_le_left _ _))
      · exact h₂' l hl' w y (fun s => (hw s).trans_le (min_le_right _ _)) (hy.trans (min_le_right _ _))
  obtain ⟨r₁, hr₁, h₁⟩ := hpt_h
  obtain ⟨r₄, hr₄, h₄⟩ := hpt_eq eqLits (fun _ hl => hl)
  obtain ⟨r₅, hr₅, h₅⟩ := hpt_str strictLits (fun l hl =>
    ⟨(List.mem_filter.mp hl).1, of_decide_eq_true (List.mem_filter.mp hl).2⟩)
  let η : ℝ := min η₀ r₅
  have hη_pos : 0 < η := lt_min hη₀_pos hr₅
  have hsm : StrictMonoOn
      (fun y => sgn * Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) y f)
      (Set.Icc (γ - η₀) (γ + η₀)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · exact ((poly_eval_wy_cont f).comp (continuous_const.prodMk continuous_id) |>.const_mul sgn).continuousOn
    · intro y hy
      rw [interior_Icc] at hy
      have hd : HasDerivAt
          (fun y => sgn * Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) y f)
          (sgn * Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) y f.derivative) y := by
        have h1 := Polynomial.hasDerivAt (f.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u)) y
        rw [Polynomial.derivative_map] at h1
        simpa [Polynomial.eval_map] using h1.const_mul sgn
      rw [hd.deriv]
      exact hη₀_d u y (fun _ => by simp [hη₀_pos]) (by rw [abs_le]; constructor <;> linarith [hy.1, hy.2])
  have hf_lo_η : sgn * Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) (γ - η) f < 0 := by
    have h0 : sgn * Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) γ f = 0 := by simp [hf_eval_0]
    exact h0 ▸ hsm ⟨by linarith [min_le_left η₀ r₅], by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  have hf_hi_η : 0 < sgn * Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) (γ + η) f := by
    have h0 : sgn * Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) γ f = 0 := by simp [hf_eval_0]
    exact h0 ▸ hsm ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith [min_le_left η₀ r₅]⟩ (by linarith)
  obtain ⟨r₂, hr₂, h₂⟩ := exists_box_of_pos (u := u) (γ := γ)
    (F := fun p => -(sgn * Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) p.1) (γ - η) f))
    (((poly_eval_wy_cont f).comp (continuous_fst.prodMk continuous_const)).const_mul sgn |>.neg)
    (by linarith)
  obtain ⟨r₃, hr₃, h₃⟩ := exists_box_of_pos (u := u) (γ := γ)
    (F := fun p => sgn * Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) p.1) (γ + η) f)
    (((poly_eval_wy_cont f).comp (continuous_fst.prodMk continuous_const)).const_mul sgn)
    hf_hi_η
  let δ := min r₁ (min r₂ (min r₃ (min r₄ r₅)))
  have hδ_pos : 0 < δ := lt_min hr₁ (lt_min hr₂ (lt_min hr₃ (lt_min hr₄ hr₅)))
  let dA : ℕ := Finset.univ.sup fun i : Fin N => (g i).natDegree
  let dw : ℕ := max
    (Finset.univ.sup fun t : Fin (df + 1) => Finset.univ.sup fun s : Fin m => (f.coeff t.val).degreeOf s)
    (Finset.univ.sup fun i : Fin N => Finset.univ.sup fun t : Fin (dA + 1) =>
      Finset.univ.sup fun s : Fin m => ((g i).coeff t.val).degreeOf s)
  let D : ℕ := (df + dA) * dw
  obtain ⟨w, hw_ball, hw_alg, hw_deg⟩ := exists_high_deg_point_in_box (D := D) u δ hδ_pos
  have hh_w_ne : MvPolynomial.eval₂ (algebraMap ℚ ℝ) w h ≠ 0 :=
    h₁ w fun s => (hw_ball s).trans_le (min_le_left _ _)
  have hlo_w : sgn * Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) w) (γ - η) f < 0 := by
    have := h₂ w γ (fun s => (hw_ball s).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      (by simp [le_of_lt hr₂])
    linarith
  have hhi_w : 0 < sgn * Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) w) (γ + η) f :=
    h₃ w γ (fun s => (hw_ball s).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (by simp [le_of_lt hr₃])
  have hcont_fw : ContinuousOn
      (fun y => sgn * Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) w) y f)
      (Set.Icc (γ - η) (γ + η)) :=
    ((poly_eval_wy_cont f).comp (continuous_const.prodMk continuous_id) |>.const_mul sgn).continuousOn
  obtain ⟨y, hy_mem, hy_zero⟩ := intermediate_value_Icc (by linarith : γ - η ≤ γ + η) hcont_fw
    ⟨le_of_lt hlo_w, le_of_lt hhi_w⟩
  have hf_wy_zero : Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) w) y f = 0 := by
    have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
    exact (mul_eq_zero.mp hy_zero).resolve_left hsgn_ne
  let ρ : Fin N → ℝ := fun i =>
    Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) w) y (g i) /
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) w h
  have hy_alg : IsAlgebraic ℚ y := by
    let Lw : IntermediateField ℚ ℝ := adjoin ℚ (Set.range w)
    have : FiniteDimensional ℚ Lw :=
      finiteDimensional_adjoin fun x hx => by
        obtain ⟨s, rfl⟩ := hx; exact (hw_alg s).isIntegral
    let ψw : MvPolynomial (Fin m) ℚ →+* Lw :=
      MvPolynomial.eval₂Hom (algebraMap ℚ Lw) fun s =>
        ⟨w s, subset_adjoin ℚ _ ⟨s, rfl⟩⟩
    have hψw_coe : ∀ r : MvPolynomial (Fin m) ℚ,
        (ψw r : ℝ) = MvPolynomial.eval₂ (algebraMap ℚ ℝ) w r := fun r => by
      change (algebraMap Lw ℝ) (MvPolynomial.eval₂ (algebraMap ℚ Lw) _ r) = _
      rw [MvPolynomial.hom_eval₂]; rfl
    have hfw_ne : f.map ψw ≠ 0 := by
      intro hz
      have hc := congrArg (fun q : Lw[X] => (q.coeff df : ℝ)) hz
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero, ZeroMemClass.coe_zero,
        hψw_coe, hf_coeff_df] at hc
      exact hh_w_ne hc
    have hfw_root : Polynomial.aeval y (f.map ψw) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      rw [show (algebraMap Lw ℝ).comp ψw = MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) w from
        RingHom.ext fun r => hψw_coe r]
      exact hf_wy_zero
    have hy_int_Lw : IsIntegral Lw y := isAlgebraic_iff_isIntegral.mp ⟨f.map ψw, hfw_ne, hfw_root⟩
    exact (isIntegral_trans (R := ℚ) (A := Lw) y hy_int_Lw).isAlgebraic
  have hρ_alg : ∀ i : Fin N, IsAlgebraic ℚ (ρ i) := by
    intro i
    let Lw : IntermediateField ℚ ℝ := adjoin ℚ (Set.range w ∪ {y})
    have : FiniteDimensional ℚ Lw :=
      finiteDimensional_adjoin fun x hx => by
        rcases hx with ⟨s, rfl⟩ | rfl
        · exact (hw_alg s).isIntegral
        · exact hy_alg.isIntegral
    have hmv_mem : ∀ c : MvPolynomial (Fin m) ℚ,
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) w c ∈ Lw := by
      intro c; induction c using MvPolynomial.induction_on with
      | C q => simpa using algebraMap_mem Lw q
      | add a b iha ihb => rw [MvPolynomial.eval₂_add]; exact add_mem iha ihb
      | mul_X a s ih =>
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
        exact mul_mem ih (subset_adjoin ℚ _ (Or.inl ⟨s, rfl⟩))
    have hy_mem_Lw : y ∈ Lw := subset_adjoin ℚ _ (Set.mem_union_right _ rfl)
    have hnum : Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) w) y (g i) ∈ Lw := by
      rw [Polynomial.eval₂_eq_sum_range]
      exact sum_mem fun t _ => mul_mem (hmv_mem ((g i).coeff t)) (pow_mem hy_mem_Lw t)
    have hρ_mem : ρ i ∈ Lw := div_mem hnum (hmv_mem h)
    exact ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨ρ i, hρ_mem⟩ : Lw)).map Lw.val).isAlgebraic
  have hC_ρ : ∀ l ∈ C,
      (l.2 = 0 ∧ MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ l.1 = 0) ∨
      (l.2 = 1 ∧ 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ l.1) ∨
      (l.2 = 2 ∧ MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ l.1 < 0) := by
    intro l hl
    by_cases h0 : l.2 = 0
    · left
      refine ⟨h0, ?_⟩
      have hlE : l ∈ eqLits := List.mem_filter.mpr ⟨hl, decide_eq_true h0⟩
      obtain ⟨QP, _, hQP⟩ := (hdp_all l hlE).choose_spec
      have hdP_w_ne : MvPolynomial.eval₂ (algebraMap ℚ ℝ) w (hdp_all l hlE).choose ≠ 0 :=
        h₄ l hlE hlE w fun s => (hw_ball s).trans_le
          ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have hev := congrArg (Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) w) y) hQP
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, hf_wy_zero, zero_mul] at hev
      have hPt_zero : Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) w) y
          (clearMvAtPoly h g l.1) = 0 :=
        (mul_eq_zero.mp hev).resolve_left hdP_w_ne
      rw [eval_clearMvAtPoly h g l.1 w y hh_w_ne] at hPt_zero
      exact (mul_eq_zero.mp hPt_zero).resolve_left (pow_ne_zero _ hh_w_ne)
    · right
      have hlS : l ∈ strictLits := List.mem_filter.mpr ⟨hl, decide_eq_true h0⟩
      have hle5 : δ ≤ r₅ := (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
      exact h₅ l hlS w y (fun s => (hw_ball s).trans_le hle5)
        ((by rw [abs_le]; constructor <;> linarith [hy_mem.1, hy_mem.2] : |y - γ| ≤ η).trans (min_le_right _ _))
  have hpres : ∀ (a : Fin n → ℤ) (i : Fin k),
      (∑ j : Fin n, (a j : ℝ) * ρ₀ (vIdx i j)) ≠ 0 →
      (∑ j : Fin n, (a j : ℝ) * ρ (vIdx i j)) ≠ 0 := by
    intro a i hne0
    let A : (MvPolynomial (Fin m) ℚ)[X] :=
      ∑ j : Fin n, Polynomial.C (MvPolynomial.C (a j : ℚ)) * g (vIdx i j)
    let R : MvPolynomial (Fin m) ℚ := Polynomial.resultant f A df dA
    have hA_deg : A.natDegree ≤ dA := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le _, fun j _ =>
        (Polynomial.natDegree_C_mul_le _ _).trans
          (Finset.le_sup (f := fun i' : Fin N => (g i').natDegree) (Finset.mem_univ (vIdx i j)))⟩
    have hg_coeff_le : ∀ (idx : Fin N) (t : ℕ) (s : Fin m), ((g idx).coeff t).degreeOf s ≤ dw := by
      intro idx t s
      by_cases ht : t < dA + 1
      · let F1 : Fin m → ℕ := fun s' => ((g idx).coeff t).degreeOf s'
        have h1 : F1 s ≤ Finset.univ.sup F1 := Finset.le_sup (Finset.mem_univ s)
        let F2 : Fin (dA + 1) → ℕ := fun t' => Finset.univ.sup fun s' : Fin m => ((g idx).coeff t'.val).degreeOf s'
        have h2 : F2 ⟨t, ht⟩ ≤ Finset.univ.sup F2 := Finset.le_sup (Finset.mem_univ (⟨t, ht⟩ : Fin (dA + 1)))
        let F3 : Fin N → ℕ := fun i' => Finset.univ.sup fun t' : Fin (dA + 1) => Finset.univ.sup fun s' : Fin m => ((g i').coeff t'.val).degreeOf s'
        have h3 : F3 idx ≤ Finset.univ.sup F3 := Finset.le_sup (Finset.mem_univ idx)
        exact le_trans h1 (le_trans h2 (le_trans h3 (le_max_right _ _)))
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
            have : (g idx).natDegree ≤ dA := Finset.le_sup (f := fun i' : Fin N => (g i').natDegree) (Finset.mem_univ idx)
            omega), MvPolynomial.degreeOf_zero]
        exact Nat.zero_le _
    have hA_coeff_deg : ∀ t s, (A.coeff t).degreeOf s ≤ dw := by
      intro t s
      rw [Polynomial.finsetSum_coeff]
      refine (MvPolynomial.degreeOf_sum_le s _ _).trans ?_
      refine Finset.sup_le fun j _ => ?_
      rw [Polynomial.coeff_C_mul]
      refine (MvPolynomial.degreeOf_mul_le s _ _).trans ?_
      rw [MvPolynomial.degreeOf_C, zero_add]
      exact hg_coeff_le (vIdx i j) t s
    have hf_coeff_deg : ∀ t s, (f.coeff t).degreeOf s ≤ dw := by
      intro t s
      by_cases ht : t < df + 1
      · let G1 : Fin m → ℕ := fun s' => (f.coeff t).degreeOf s'
        have h1 : G1 s ≤ Finset.univ.sup G1 := Finset.le_sup (Finset.mem_univ s)
        let G2 : Fin (df + 1) → ℕ := fun t' => Finset.univ.sup fun s' : Fin m => (f.coeff t'.val).degreeOf s'
        have h2 : G2 ⟨t, ht⟩ ≤ Finset.univ.sup G2 := Finset.le_sup (Finset.mem_univ (⟨t, ht⟩ : Fin (df + 1)))
        exact le_trans h1 (le_trans h2 (le_max_left _ _))
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), MvPolynomial.degreeOf_zero]
        exact Nat.zero_le _
    have hR_deg : ∀ s : Fin m, R.degreeOf s ≤ D :=
      degreeOf_resultant_le f A hf_coeff_deg hA_coeff_deg
    have hR_ne0 : R ≠ 0 := by
      intro hR0
      have hmap0 := congrArg φ hR0
      rw [map_zero] at hmap0
      rw [show R = Polynomial.resultant f A df dA from rfl, ← Polynomial.resultant_map_map] at hmap0
      have hAu_ne : Polynomial.aeval γ (A.map φ) ≠ 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map,
            show (algebraMap E ℝ).comp φ = MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u from
              RingHom.ext fun r => hφ_coe r]
        have : Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) u) γ A =
            MvPolynomial.eval₂ (algebraMap ℚ ℝ) u h * ∑ j : Fin n, (a j : ℝ) * ρ₀ (vIdx i j) := by
          simp only [A, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            hg_eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, eq_ratCast, Rat.cast_intCast, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [this]
        exact mul_ne_zero hh_ne hne0
      have hcop : IsCoprime f₀ (A.map φ) := by
        refine (Irreducible.coprime_iff_not_dvd hf₀_irr).mpr fun hdvd => hAu_ne ?_
        obtain ⟨q, hq⟩ := hdvd
        rw [hq, map_mul, Polynomial.aeval_def, hf₀_root, zero_mul]
      have hfmap_cop : IsCoprime (f.map φ) (A.map φ) := by
        rw [hf_map]
        have hu_unit : IsUnit (Polynomial.C (φ h)) :=
          Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hz => hh_ne (by rw [← hφ_coe, hz, map_zero])))
        exact (isCoprime_mul_unit_left_left hu_unit _ _).mpr hcop
      have hf_deg_eq : (f.map φ).natDegree = df := by
        rw [hf_map, Polynomial.natDegree_C_mul (fun hz => hh_ne (by rw [← hφ_coe, hz, map_zero]))]
        exact hf₀_deg
      have hres_ne : Polynomial.resultant (f.map φ) (A.map φ) df (A.map φ).natDegree ≠ 0 := by
        rw [← hf_deg_eq]
        exact Polynomial.resultant_ne_zero _ _ hfmap_cop
      have hA_deg_le : (A.map φ).natDegree ≤ dA := Polynomial.natDegree_map_le.trans hA_deg
      rw [show dA = (A.map φ).natDegree + (dA - (A.map φ).natDegree) by omega,
          Polynomial.resultant_add_right_deg (f.map φ) (A.map φ) df (A.map φ).natDegree
            (dA - (A.map φ).natDegree) le_rfl] at hmap0
      have hlc_ne : (f.map φ).coeff df ≠ 0 := by
        rw [Polynomial.coeff_map, hf_coeff_df]
        exact fun hz => hh_ne (by rw [← hφ_coe, hz, map_zero])
      exact (mul_eq_zero.mp hmap0).elim (pow_ne_zero _ hlc_ne) hres_ne
    have hRw_ne : MvPolynomial.eval₂ (algebraMap ℚ ℝ) w R ≠ 0 :=
      mvPoly_eval_ne_zero_of_high_deg w hw_deg R hR_ne0 hR_deg
    intro hzero
    apply hRw_ne
    let evw : MvPolynomial (Fin m) ℚ →+* ℝ := MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) w
    change evw (Polynomial.resultant f A df dA) = 0
    rw [← Polynomial.resultant_map_map]
    have hAw_zero : (A.map evw).eval y = 0 := by
      rw [Polynomial.eval_map]
      simp only [A, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        evw, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, eq_ratCast, Rat.cast_intCast]
      have : (∑ j : Fin n, (a j : ℝ) * Polynomial.eval₂ evw y (g (vIdx i j))) =
          evw h * ∑ j : Fin n, (a j : ℝ) * ρ (vIdx i j) := by
        have hh_w_ne' : evw h ≠ 0 := hh_w_ne
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        change (a j : ℝ) * Polynomial.eval₂ evw y (g (vIdx i j)) =
          evw h * ((a j : ℝ) * (Polynomial.eval₂ evw y (g (vIdx i j)) / evw h))
        rw [mul_left_comm, mul_div_cancel₀ _ hh_w_ne']
      rw [this, hzero, mul_zero]
    have hfw_zero : (f.map evw).eval y = 0 := by rw [Polynomial.eval_map]; exact hf_wy_zero
    have hdf_pos : 0 < df := by
      by_contra h0
      have : df = 0 := by omega
      have h1 : f₀ = 1 := by
        have hdeg0 : f₀.natDegree = 0 := hf₀_deg.trans this
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, ← hdeg0, ← Polynomial.leadingCoeff,
            hf₀_monic.leadingCoeff, map_one]
      simp [h1] at hf₀_root
    by_cases hAw0 : A.map evw = 0
    · rw [hAw0, Polynomial.resultant_zero_right, zero_pow hdf_pos.ne', zero_mul]
    · have hA_deg_le : (A.map evw).natDegree ≤ dA := Polynomial.natDegree_map_le.trans hA_deg
      have hf_deg_eq : (f.map evw).natDegree = df := by
        refine le_antisymm (Polynomial.natDegree_map_le.trans hf_deg_le) ?_
        refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.coeff_map, hf_coeff_df]; exact hh_w_ne
      rw [show dA = (A.map evw).natDegree + (dA - (A.map evw).natDegree) by omega,
          Polynomial.resultant_add_right_deg (f.map evw) (A.map evw) df (A.map evw).natDegree
            (dA - (A.map evw).natDegree) le_rfl]
      have hnot_cop : ¬ IsCoprime (f.map evw) (A.map evw) := by
        rintro ⟨u₁, u₂, hu⟩
        have := congrArg (Polynomial.eval y) hu
        simp [hfw_zero, hAw_zero] at this
      have hres0 : Polynomial.resultant (f.map evw) (A.map evw) df (A.map evw).natDegree = 0 := by
        rw [← hf_deg_eq]
        exact (Polynomial.resultant_eq_zero_iff).mpr ⟨Or.inr hAw0, hnot_cop⟩
      rw [hres0, mul_zero]
  exact ⟨ρ, hρ_alg, hC_ρ, hpres⟩
/-! ### 6. Final primitive element (monic integer minpoly + isolating interval + cleared coeffs) -/
theorem algebraic_family_to_monic_primitive_element {N : ℕ} (ρ : Fin N → ℝ)
    (hρ : ∀ i : Fin N, IsAlgebraic ℚ (ρ i)) :
    ∃ (P : ℤ[X]) (α : ℝ) (lo hi : ℤ × ℕ) (D : ℕ) (ps : Fin N → ℤ[X]),
      P.Monic ∧ 1 ≤ P.natDegree ∧
      Irreducible (P.map (Int.castRingHom ℚ)) ∧
      0 < lo.2 ∧ 0 < hi.2 ∧
      ((lo.1 : ℝ) / (lo.2 : ℝ) < α ∧ α < (hi.1 : ℝ) / (hi.2 : ℝ) ∧
        (P.map (Int.castRingHom ℝ)).eval α = 0) ∧
      (∀ x : ℝ, (lo.1 : ℝ) / (lo.2 : ℝ) < x → x < (hi.1 : ℝ) / (hi.2 : ℝ) →
        (P.map (Int.castRingHom ℝ)).eval x = 0 → x = α) ∧
      0 < D ∧
      (∀ i : Fin N, (ps i).natDegree < P.natDegree ∧
        ρ i = ((ps i).map (Int.castRingHom ℝ)).eval α / (D : ℝ)) := by
  let K : IntermediateField ℚ ℝ := adjoin ℚ (Set.range ρ)
  have : FiniteDimensional ℚ K :=
    finiteDimensional_adjoin fun x hx => by
      obtain ⟨i, rfl⟩ := hx; exact (hρ i).isIntegral
  have : Algebra.IsSeparable ℚ K := inferInstance
  obtain ⟨αK, hαK⟩ := Field.exists_primitive_element ℚ K
  let α₀ : ℝ := αK.val
  have hα₀_int : IsIntegral ℚ α₀ :=
    (Algebra.IsIntegral.isIntegral (R := ℚ) αK).map K.val
  let p₀ : ℚ[X] := minpoly ℚ α₀
  have hp₀_monic : p₀.Monic := minpoly.monic hα₀_int
  have hp₀_irr : Irreducible p₀ := minpoly.irreducible hα₀_int
  have hp₀_deg_pos : 1 ≤ p₀.natDegree := Nat.succ_le_of_lt (minpoly.natDegree_pos hα₀_int)
  let D₀ : ℕ := ∏ t : Fin p₀.natDegree, (p₀.coeff t.val).den
  have hD₀_pos : 0 < D₀ := Finset.prod_pos fun t _ => (p₀.coeff t.val).pos
  have hD₀_rpos : (0 : ℝ) < D₀ := Nat.cast_pos.mpr hD₀_pos
  have hD₀_qne : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD₀_pos.ne'
  let α : ℝ := (D₀ : ℝ) * α₀
  let P : ℤ[X] := Polynomial.X ^ p₀.natDegree +
    ∑ t : Fin p₀.natDegree,
      Polynomial.C ((p₀.coeff t.val).num *
        ((D₀ / (p₀.coeff t.val).den : ℕ) : ℤ) *
        (D₀ : ℤ) ^ (p₀.natDegree - 1 - t.val)) * Polynomial.X ^ t.val
  have hP_deg : P.natDegree = p₀.natDegree := by
    have hlt : (∑ t : Fin p₀.natDegree,
        Polynomial.C ((p₀.coeff t.val).num * ((D₀ / (p₀.coeff t.val).den : ℕ) : ℤ) *
          (D₀ : ℤ) ^ (p₀.natDegree - 1 - t.val)) * Polynomial.X ^ t.val).natDegree < p₀.natDegree := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      exact (Finset.sup_lt_iff (show (⊥ : ℕ) < p₀.natDegree by change 0 < p₀.natDegree; omega)).mpr fun t _ =>
        lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
          (lt_of_le_of_lt (Polynomial.natDegree_X_pow t.val).le t.isLt)
    rw [show P = Polynomial.X ^ p₀.natDegree + _ from rfl,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa [Polynomial.natDegree_X_pow] using hlt),
        Polynomial.natDegree_X_pow]
  have hP_monic : P.Monic := by
    refine (Polynomial.monic_X_pow p₀.natDegree).add_of_left ?_
    have hlt : (∑ t : Fin p₀.natDegree,
        Polynomial.C ((p₀.coeff t.val).num * ((D₀ / (p₀.coeff t.val).den : ℕ) : ℤ) *
          (D₀ : ℤ) ^ (p₀.natDegree - 1 - t.val)) * Polynomial.X ^ t.val).degree <
        (p₀.natDegree : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro t _
      refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
      exact WithBot.coe_lt_coe.mpr t.isLt
    simpa [Polynomial.degree_X_pow] using hlt
  have hP_map_eq : P.map (Int.castRingHom ℚ) =
      Polynomial.C ((D₀ : ℚ) ^ p₀.natDegree) * p₀.comp (Polynomial.C (D₀ : ℚ)⁻¹ * Polynomial.X) := by
    ext t
    simp only [Polynomial.coeff_map, Int.coe_castRingHom]
    by_cases hlt : t < p₀.natDegree
    · have hcoeffP : P.coeff t = (p₀.coeff t).num * ((D₀ / (p₀.coeff t).den : ℕ) : ℤ) *
          (D₀ : ℤ) ^ (p₀.natDegree - 1 - t) := by
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (ne_of_lt hlt),
          zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, mul_ite, mul_one, mul_zero]
        have heq_f : ∀ b : Fin p₀.natDegree,
            (if t = b.val then (p₀.coeff b.val).num * ((D₀ / (p₀.coeff b.val).den : ℕ) : ℤ) *
              (D₀ : ℤ) ^ (p₀.natDegree - 1 - b.val) else 0) =
            if b = ⟨t, hlt⟩ then (p₀.coeff b.val).num * ((D₀ / (p₀.coeff b.val).den : ℕ) : ℤ) *
              (D₀ : ℤ) ^ (p₀.natDegree - 1 - b.val) else 0 := by
          intro b; by_cases h : b = ⟨t, hlt⟩
          · subst h; simp
          · have hne : t ≠ b.val := fun he => h (Fin.ext he.symm)
            simp [h, hne]
        simp_rw [heq_f]
        simp
      rw [hcoeffP]
      have hdvd : (p₀.coeff t).den ∣ D₀ := by
        show (p₀.coeff t).den ∣ ∏ s : Fin p₀.natDegree, (p₀.coeff s.val).den
        exact Finset.dvd_prod_of_mem (fun s : Fin p₀.natDegree => (p₀.coeff s.val).den) (Finset.mem_univ ⟨t, hlt⟩)
      have hdiv_eq : ((D₀ / (p₀.coeff t).den : ℕ) : ℚ) = (D₀ : ℚ) / ((p₀.coeff t).den : ℚ) := by
        rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (p₀.coeff t).pos.ne')]
      have hpow_eq : (D₀ : ℚ) ^ p₀.natDegree * (D₀ : ℚ)⁻¹ ^ t =
          (D₀ : ℚ) * (D₀ : ℚ) ^ (p₀.natDegree - 1 - t) := by
        have hsum : t + (1 + (p₀.natDegree - 1 - t)) = p₀.natDegree := by omega
        calc (D₀ : ℚ) ^ p₀.natDegree * (D₀ : ℚ)⁻¹ ^ t
            = (D₀ : ℚ) ^ (t + (1 + (p₀.natDegree - 1 - t))) * (D₀ : ℚ)⁻¹ ^ t := by rw [hsum]
          _ = ((D₀ : ℚ) ^ t * (D₀ : ℚ)⁻¹ ^ t) * ((D₀ : ℚ) * (D₀ : ℚ) ^ (p₀.natDegree - 1 - t)) := by
              rw [pow_add, pow_add, pow_one]; ring
          _ = (D₀ : ℚ) * (D₀ : ℚ) ^ (p₀.natDegree - 1 - t) := by
              rw [← mul_pow, mul_inv_cancel₀ hD₀_qne, one_pow, one_mul]
      have hcomp_coeff : (p₀.comp (Polynomial.C (D₀ : ℚ)⁻¹ * Polynomial.X)).coeff t =
          p₀.coeff t * (D₀ : ℚ)⁻¹ ^ t := by
        rw [Polynomial.comp_eq_aeval, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
        simp only [Polynomial.finsetSum_coeff, Polynomial.algebraMap_eq, mul_pow,
          ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single t]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
      rw [Polynomial.coeff_C_mul, hcomp_coeff, mul_left_comm, hpow_eq]
      have hcast : ((((p₀.coeff t).num * ((D₀ / (p₀.coeff t).den : ℕ) : ℤ) *
          (D₀ : ℤ) ^ (p₀.natDegree - 1 - t)) : ℤ) : ℚ) =
          ((p₀.coeff t).num : ℚ) * ((D₀ / (p₀.coeff t).den : ℕ) : ℚ) *
          (D₀ : ℚ) ^ (p₀.natDegree - 1 - t) := by push_cast; rfl
      have hrat : p₀.coeff t = ((p₀.coeff t).num : ℚ) / ((p₀.coeff t).den : ℚ) :=
        (Rat.num_div_den (p₀.coeff t)).symm
      rw [hcast, hdiv_eq]
      nth_rw 3 [hrat]
      ring
    · by_cases heq : t = p₀.natDegree
      · subst heq
        have hcoeffP : P.coeff p₀.natDegree = 1 := by
          simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, ↓reduceIte,
            Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, mul_ite, mul_one, mul_zero]
          have hsum0 : (∑ b : Fin p₀.natDegree,
              if p₀.natDegree = b.val then (p₀.coeff b.val).num *
                ((D₀ / (p₀.coeff b.val).den : ℕ) : ℤ) * (D₀ : ℤ) ^ (p₀.natDegree - 1 - b.val) else 0) = 0 :=
            Finset.sum_eq_zero fun b _ => by simp [ne_of_gt b.isLt]
          rw [hsum0, add_zero]
        rw [hcoeffP, Int.cast_one, Polynomial.coeff_C_mul]
        have hcomp_coeff : (p₀.comp (Polynomial.C (D₀ : ℚ)⁻¹ * Polynomial.X)).coeff p₀.natDegree =
            p₀.leadingCoeff * (D₀ : ℚ)⁻¹ ^ p₀.natDegree := by
          rw [Polynomial.comp_eq_aeval, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
          simp only [Polynomial.finsetSum_coeff, Polynomial.algebraMap_eq, mul_pow,
            ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single p₀.natDegree]
          · simp [Polynomial.coeff_natDegree]
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
        rw [hcomp_coeff, hp₀_monic.leadingCoeff, one_mul, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hD₀_qne)]
      · have hgt : p₀.natDegree < t := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero, Polynomial.coeff_C_mul]
        have hcomp_deg : (p₀.comp (Polynomial.C (D₀ : ℚ)⁻¹ * Polynomial.X)).natDegree ≤ p₀.natDegree :=
          (Polynomial.natDegree_comp_le).trans (by
            have : (Polynomial.C (D₀ : ℚ)⁻¹ * Polynomial.X).natDegree ≤ 1 :=
              (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
            nlinarith)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hcomp_deg hgt), mul_zero]
  have hP_irr : Irreducible (P.map (Int.castRingHom ℚ)) := by
    let σ : ℚ[X] ≃+* ℚ[X] :=
      { toFun := fun q => q.comp (Polynomial.C (D₀ : ℚ)⁻¹ * Polynomial.X)
        invFun := fun q => q.comp (Polynomial.C (D₀ : ℚ) * Polynomial.X)
        left_inv := fun q => by
          simp only [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
            ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hD₀_qne, Polynomial.C_1, one_mul,
            Polynomial.comp_X]
        right_inv := fun q => by
          simp only [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
            ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hD₀_qne, Polynomial.C_1, one_mul,
            Polynomial.comp_X]
        map_mul' := fun _ _ => Polynomial.mul_comp _ _ _
        map_add' := fun _ _ => Polynomial.add_comp }
    have hirr' : Irreducible (p₀.comp (Polynomial.C (D₀ : ℚ)⁻¹ * Polynomial.X)) :=
      MulEquiv.irreducible_iff σ.toMulEquiv |>.mpr hp₀_irr
    rw [hP_map_eq]
    have hu : IsUnit (Polynomial.C ((D₀ : ℚ) ^ p₀.natDegree)) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hD₀_qne))
    exact (associated_unit_mul_left _ _ hu).irreducible_iff.mpr hirr'
  have hP_root : (P.map (Int.castRingHom ℝ)).eval α = 0 := by
    have hcomp : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
      RingHom.ext fun _ => by simp
    have h1 : (P.map (Int.castRingHom ℝ)).eval α =
        Polynomial.aeval α (P.map (Int.castRingHom ℚ)) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, Polynomial.eval_map]
    rw [h1, hP_map_eq]
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_comp, Polynomial.aeval_X]
    have hD0α : ((D₀ : ℝ)⁻¹) * α = α₀ := by dsimp [α]; field_simp [ne_of_gt hD₀_rpos]
    rw [show (algebraMap ℚ ℝ (D₀ : ℚ)⁻¹) * α = α₀ by simpa using hD0α,
        minpoly.aeval ℚ α₀, mul_zero]
  have hPr_ne : P.map (Int.castRingHom ℝ) ≠ 0 := (hP_monic.map _).ne_zero
  obtain ⟨ε, hε_pos, hε_sep⟩ : ∃ ε : ℝ, 0 < ε ∧
      ∀ x : ℝ, (P.map (Int.castRingHom ℝ)).eval x = 0 → |x - α| < ε → x = α := by
    let S := (P.map (Int.castRingHom ℝ)).roots.toFinset.erase α
    by_cases hS : S.Nonempty
    · let ε := S.inf' hS fun x => |x - α|
      have hε : 0 < ε := by
        rw [Finset.lt_inf'_iff]; intro x hx
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hx))
      refine ⟨ε, hε, fun x hx hlt => ?_⟩
      by_contra hne
      have hmem : x ∈ S := Finset.mem_erase.mpr
        ⟨hne, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPr_ne).mpr hx)⟩
      exact not_le_of_gt hlt (Finset.inf'_le (fun y => |y - α|) hmem)
    · refine ⟨1, one_pos, fun x hx _ => ?_⟩
      by_contra hne
      exact hS ⟨x, Finset.mem_erase.mpr
        ⟨hne, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPr_ne).mpr hx)⟩⟩
  obtain ⟨ql, hql_lo, hql_hi⟩ := exists_rat_btwn (show α - ε < α by linarith)
  obtain ⟨qh, hqh_lo, hqh_hi⟩ := exists_rat_btwn (show α < α + ε by linarith)
  let lo : ℤ × ℕ := (ql.num, ql.den)
  let hi : ℤ × ℕ := (qh.num, qh.den)
  have hlo_eq : (lo.1 : ℝ) / (lo.2 : ℝ) = (ql : ℝ) := by simp [lo, Rat.cast_def]
  have hhi_eq : (hi.1 : ℝ) / (hi.2 : ℝ) = (qh : ℝ) := by simp [hi, Rat.cast_def]
  have hρ_poly : ∀ i : Fin N, ∃ q : ℚ[X], q.natDegree < P.natDegree ∧ Polynomial.aeval α q = ρ i := by
    intro i
    have hα_int : IsIntegral ℚ α := ⟨P.map (Int.castRingHom ℚ), hP_monic.map _, by
      change Polynomial.eval₂ (algebraMap ℚ ℝ) α (P.map (Int.castRingHom ℚ)) = 0
      rw [Polynomial.eval₂_map,
          show (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ from RingHom.ext fun _ => by simp]
      simpa [Polynomial.eval_map] using hP_root⟩
    have hmin_eq : minpoly ℚ α = P.map (Int.castRingHom ℚ) :=
      (minpoly.eq_of_irreducible_of_monic hP_irr
        (by
          rw [Polynomial.aeval_def, Polynomial.eval₂_map,
              show (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ from RingHom.ext fun _ => by simp]
          simpa [Polynomial.eval_map] using hP_root)
        (hP_monic.map _)).symm
    have hρ_mem : ρ i ∈ Algebra.adjoin ℚ {α} := by
      have h1 : (⟨ρ i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : K) ∈
          adjoin ℚ {αK} := by rw [hαK]; trivial
      have h2 : ρ i ∈ adjoin ℚ {α₀} := by
        have hsub : ∀ z : K, z ∈ adjoin ℚ {αK} →
            z.val ∈ adjoin ℚ {α₀} := by
          intro z hz
          induction hz using adjoin_induction with
          | mem y hy =>
            rw [Set.mem_singleton_iff.mp hy]; exact mem_adjoin_simple_self ℚ α₀
          | algebraMap r => exact algebraMap_mem _ r
          | add a b _ _ ha hb => exact add_mem ha hb
          | inv a _ ha => exact inv_mem ha
          | mul a b _ _ ha hb => exact mul_mem ha hb
        exact hsub _ h1
      have h3 : ρ i ∈ adjoin ℚ {α} := by
        have hle : adjoin ℚ {α₀} ≤ adjoin ℚ {α} := by
          rw [adjoin_simple_le_iff]
          have : α₀ = α / (D₀ : ℝ) := by dsimp [α]; field_simp [ne_of_gt hD₀_rpos]
          rw [this]
          exact div_mem (mem_adjoin_simple_self ℚ α) (algebraMap_mem _ (D₀ : ℚ))
        exact hle h2
      have h3' : ρ i ∈ (adjoin ℚ {α}).toSubalgebra := h3
      rwa [adjoin_simple_toSubalgebra_of_isAlgebraic hα_int.isAlgebraic] at h3'
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hρ_mem
    obtain ⟨q₀, hq₀⟩ := hρ_mem
    let q := q₀ %ₘ (minpoly ℚ α)
    have hq_ev : Polynomial.aeval α q = ρ i := by
      have := Polynomial.modByMonic_add_div q₀ (minpoly ℚ α)
      have hev := congrArg (Polynomial.aeval α) this
      rw [map_add, map_mul, minpoly.aeval ℚ α, zero_mul, add_zero] at hev
      exact hev.trans hq₀
    have hq_deg : q.natDegree < P.natDegree := by
      have h1 : q.degree < (minpoly ℚ α).degree :=
        Polynomial.degree_modByMonic_lt q₀ (minpoly.monic hα_int)
      rw [hmin_eq, Polynomial.degree_eq_natDegree (hP_monic.map _).ne_zero,
          Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at h1
      by_cases hq0 : q = 0
      · simp [hq0, hP_deg]; omega
      · rw [Polynomial.degree_eq_natDegree hq0] at h1
        exact WithBot.coe_lt_coe.mp h1
    exact ⟨q, hq_deg, hq_ev⟩
  choose qQ hqQ_deg hqQ_ev using hρ_poly
  let D : ℕ := ∏ i : Fin N, ∏ t : Fin P.natDegree, ((qQ i).coeff t.val).den
  have hD_pos : 0 < D := Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.pos _
  let ps : Fin N → ℤ[X] := fun i =>
    ∑ t : Fin P.natDegree,
      Polynomial.C (((qQ i).coeff t.val).num * ((D / ((qQ i).coeff t.val).den : ℕ) : ℤ)) *
        Polynomial.X ^ t.val
  refine ⟨P, α, lo, hi, D, ps, hP_monic, by omega, hP_irr, ql.pos, qh.pos,
    ⟨hlo_eq ▸ hql_hi, hhi_eq ▸ hqh_lo, hP_root⟩,
    fun x hxl hxh hxr => hε_sep x hxr (by
      rw [hlo_eq] at hxl; rw [hhi_eq] at hxh
      rw [abs_lt]; constructor <;> linarith),
    hD_pos, fun i => ⟨?_, ?_⟩⟩
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    exact (Finset.sup_lt_iff (show (⊥ : ℕ) < P.natDegree by change 0 < P.natDegree; omega)).mpr
      fun t _ => lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
        (lt_of_le_of_lt (Polynomial.natDegree_X_pow t.val).le t.isLt)
  · have hDrne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    rw [eq_div_iff hDrne, ← hqQ_ev i, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    have hdeg_le : (qQ i).natDegree + 1 ≤ P.natDegree := hqQ_deg i
    simp only [ps, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Int.coe_castRingHom]
    have hsum_eq : ∑ x ∈ Finset.range ((qQ i).natDegree + 1), algebraMap ℚ ℝ ((qQ i).coeff x) * α ^ x =
        ∑ t : Fin P.natDegree, (((qQ i).coeff t.val : ℝ)) * α ^ t.val := by
      rw [Fin.sum_univ_eq_sum_range (fun t => (((qQ i).coeff t : ℝ)) * α ^ t) P.natDegree]
      refine Finset.sum_subset (Finset.range_mono hdeg_le) fun t _ ht => ?_
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Finset.mem_range] using ht)]
    rw [hsum_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hdvd : ((qQ i).coeff t.val).den ∣ D :=
      dvd_trans
        (Finset.dvd_prod_of_mem (fun s : Fin P.natDegree => ((qQ i).coeff s.val).den) (Finset.mem_univ t))
        (Finset.dvd_prod_of_mem (fun j : Fin N => ∏ s : Fin P.natDegree, ((qQ j).coeff s.val).den) (Finset.mem_univ i))
    have hdiv_eq : ((D / ((qQ i).coeff t.val).den : ℕ) : ℝ) =
        (D : ℝ) / (((qQ i).coeff t.val).den : ℝ) := by
      rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Rat.pos _).ne')]
    have hcast : (((((qQ i).coeff t.val).num * ((D / ((qQ i).coeff t.val).den : ℕ) : ℤ)) : ℤ) : ℝ) =
        (((qQ i).coeff t.val).num : ℝ) * ((D / ((qQ i).coeff t.val).den : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hdiv_eq, show (((qQ i).coeff t.val : ℚ) : ℝ) =
      (((qQ i).coeff t.val).num : ℝ) / (((qQ i).coeff t.val).den : ℝ) by rw [Rat.cast_def]]
    ring
/-! ### 7. Invertible `(n - r) × (n - r)` integer minor via `Matrix.mul_adjugate` -/
private lemma exists_li_indices {α : Type*} [Fintype α] {V : Type*}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (f : α → V) (k : ℕ) (hk : k ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range f))) :
    ∃ idx : Fin k → α, LinearIndependent ℚ (fun i => f (idx i)) := by
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℚ (Set.range f)
  letI : Fintype s := ((Set.finite_range f).subset hs_sub).fintype
  have hs_card : k ≤ Fintype.card s := by
    have hdim := finrank_span_eq_card hs_li
    rw [Subtype.range_coe, hs_span] at hdim
    exact hk.trans_eq hdim
  let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  have hch : ∀ x : s, ∃ a : α, f a = x.val := fun x => hs_sub x.property
  choose g hg using hch
  refine ⟨fun i => g (e.symm (Fin.castLE hs_card i)), ?_⟩
  have h1 : (fun i : Fin k => f (g (e.symm (Fin.castLE hs_card i)))) =
      fun i => (e.symm (Fin.castLE hs_card i)).val := funext fun _ => hg _
  rw [h1]
  exact hs_li.comp (fun i => e.symm (Fin.castLE hs_card i))
    (e.symm.injective.comp (Fin.castLE_injective _))
theorem exists_invertible_minor_int {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (hrn : r ≤ n)
    (hker : Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (M.map (Int.castRingHom ℚ)))) ≤ r) :
    ∃ (rows : Fin (n - r) → Fin m) (cols : Fin (n - r) → Fin n)
      (DS : ℕ) (Sinv : Matrix (Fin (n - r)) (Fin (n - r)) ℤ),
      0 < DS ∧
      (Matrix.of fun i j : Fin (n - r) => M (rows i) (cols j)) * Sinv = (DS : ℤ) • 1 := by
  let Mq : Matrix (Fin m) (Fin n) ℚ := M.map (Int.castRingHom ℚ)
  have hrank_ge : n - r ≤ Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin Mq)) := by
    have hrn_eq := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Mq)
    rw [Module.finrank_fin_fun] at hrn_eq
    have hker' : Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin Mq)) ≤ r := hker
    omega
  have hrow_rank : n - r ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range Mq)) := by
    have h2 : Mq.transpose.rank = Mq.rank := Matrix.rank_transpose Mq
    have h3 : Mq.transpose.rank = Module.finrank ℚ (Submodule.span ℚ (Set.range Mq)) := by
      rw [Matrix.rank_eq_finrank_span_cols Mq.transpose]; rfl
    have h1 : Mq.rank = Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin Mq)) := rfl
    omega
  obtain ⟨rows, hrows_li⟩ := exists_li_indices Mq (n - r) hrow_rank
  let Rq : Matrix (Fin (n - r)) (Fin n) ℚ := Matrix.of fun i j => Mq (rows i) j
  have hcol_span : Submodule.span ℚ (Set.range Rq.transpose) = ⊤ := by
    have hsurj : Function.Surjective (Matrix.mulVecLin Rq) := by
      have hker0 : LinearMap.ker (Matrix.mulVecLin Rq.transpose) = ⊥ := by
        ext g; simp only [LinearMap.mem_ker, Submodule.mem_bot]
        constructor
        · intro hg
          have hlin : ∑ i : Fin (n - r), g i • Mq (rows i) = 0 := by
            funext j; have := congrFun hg j
            simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Rq, mul_comm] using this
          exact funext (Fintype.linearIndependent_iff.mp hrows_li g hlin)
        · rintro rfl; simp
      have hrn' := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Rq.transpose)
      rw [hker0, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn'
      have h1 : Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin Rq)) = n - r := by
        have := Matrix.rank_transpose Rq
        simpa [Matrix.rank] using this.symm.trans hrn'
      exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
        (by rw [h1, Module.finrank_fin_fun]))
    apply eq_top_iff.mpr; intro y _
    obtain ⟨z, hz⟩ := hsurj y
    rw [show y = ∑ j : Fin n, z j • Rq.transpose j by
      funext i; have := congrFun hz i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using this.symm]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨cols, hcols_li⟩ := exists_li_indices Rq.transpose (n - r)
    (by rw [hcol_span, finrank_top, Module.finrank_fin_fun])
  let S : Matrix (Fin (n - r)) (Fin (n - r)) ℤ := Matrix.of fun i j => M (rows i) (cols j)
  have hSdet_ne : S.det ≠ 0 := by
    intro h0
    have hSq : (S.map (Int.castRingHom ℚ)).det = 0 := by
      change ((Int.castRingHom ℚ).mapMatrix S).det = 0
      rw [← RingHom.map_det, h0, map_zero]
    obtain ⟨v, hv0, hvz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hSq
    have hlin : ∑ j : Fin (n - r), v j • Rq.transpose (cols j) = 0 := by
      funext i; have := congrFun hvz i
      simpa [Matrix.mulVec, dotProduct, S, Rq, Mq, mul_comm] using this
    exact hv0 (funext (Fintype.linearIndependent_iff.mp hcols_li v hlin))
  let DS : ℕ := S.det.natAbs
  have hDS_pos : 0 < DS := Int.natAbs_pos.mpr hSdet_ne
  let sgn : ℤ := if 0 < S.det then 1 else -1
  let Sinv : Matrix (Fin (n - r)) (Fin (n - r)) ℤ := sgn • S.adjugate
  refine ⟨rows, cols, DS, Sinv, hDS_pos, ?_⟩
  rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
  have hsgn_det : sgn * S.det = (DS : ℤ) := by
    dsimp [sgn, DS]; split_ifs with hp
    · simp [Int.natAbs_of_nonneg (le_of_lt hp)]
    · have hn : S.det < 0 := lt_of_le_of_ne (not_lt.mp hp) hSdet_ne
      simp [Int.ofNat_natAbs_of_nonpos (le_of_lt hn)]
  rw [hsgn_det]
end Mo53609Part4
section Mo53609H2
open Primrec (fst snd const)
open OMA.S_mo_53609 TarskiProof
open scoped BigOperators Polynomial
/-! ### Part 1: Primitive-recursive integer pair, list, and matrix combinators -/
private def ipZero : IntPair := (0, 0)
private def ipOne : IntPair := (1, 0)
private def evalIP (a : IntPair) : ℤ := (a.1 : ℤ) - (a.2 : ℤ)
@[simp] private lemma evalZ_eq_cast_evalIP (a : IntPair) : evalZ a = (evalIP a : ℝ) := by
  simp [evalZ, evalIP]
private def ipAdd (a b : IntPair) : IntPair := (a.1 + b.1, a.2 + b.2)
private def ipNeg (a : IntPair) : IntPair := (a.2, a.1)
private def ipSub (a b : IntPair) : IntPair := ipAdd a (ipNeg b)
private def ipMul (a b : IntPair) : IntPair :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def ipEq (a b : IntPair) : Bool := decide (a.1 + b.2 = b.1 + a.2)
private def ipAbs (a : IntPair) : ℕ := (a.1 - a.2) + (a.2 - a.1)
@[simp] private lemma evalIP_zero : evalIP ipZero = 0 := by simp [evalIP, ipZero]
@[simp] private lemma evalIP_one : evalIP ipOne = 1 := by simp [evalIP, ipOne]
@[simp] private lemma evalIP_add (a b : IntPair) : evalIP (ipAdd a b) = evalIP a + evalIP b := by
  simp [evalIP, ipAdd]; ring
@[simp] private lemma evalIP_neg (a : IntPair) : evalIP (ipNeg a) = -evalIP a := by
  simp [evalIP, ipNeg]
@[simp] private lemma evalIP_sub (a b : IntPair) : evalIP (ipSub a b) = evalIP a - evalIP b := by
  simp [ipSub, sub_eq_add_neg]
@[simp] private lemma evalIP_mul (a b : IntPair) : evalIP (ipMul a b) = evalIP a * evalIP b := by
  simp [evalIP, ipMul]; ring
@[simp] private lemma ipEq_iff (a b : IntPair) : ipEq a b = true ↔ evalIP a = evalIP b := by
  simp only [ipEq, decide_eq_true_eq, evalIP]
  omega
@[simp] private lemma ipAbs_eq (a : IntPair) : (ipAbs a : ℤ) = |evalIP a| := by
  simp only [ipAbs, evalIP]
  by_cases h : a.2 ≤ a.1
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_neg (by omega)]; omega
private def intToIP (z : ℤ) : IntPair :=
  match z with
  | Int.ofNat n => (n, 0)
  | Int.negSucc n => (0, n + 1)
@[simp] private lemma evalIP_intToIP (z : ℤ) : evalIP (intToIP z) = z := by
  cases z with
  | ofNat n => simp [intToIP, evalIP]
  | negSucc n => simp [intToIP, evalIP]; omega
private lemma evalZ_intToIP (z : ℤ) : evalZ (intToIP z) = (z : ℝ) := by
  rw [evalZ_eq_cast_evalIP, evalIP_intToIP]
private lemma primrec_ipAdd : Primrec₂ ipAdd :=
  (Primrec.pair
    (Primrec.nat_add.comp (fst.comp fst) (fst.comp snd))
    (Primrec.nat_add.comp (snd.comp fst) (snd.comp snd))).to₂
private lemma primrec_ipNeg : Primrec ipNeg :=
  Primrec.pair snd fst
private lemma primrec_ipSub : Primrec₂ ipSub :=
  (primrec_ipAdd.comp fst (primrec_ipNeg.comp snd)).to₂
private lemma primrec_ipMul : Primrec₂ ipMul :=
  (Primrec.pair
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (fst.comp fst) (fst.comp snd))
      (Primrec.nat_mul.comp (snd.comp fst) (snd.comp snd)))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (fst.comp fst) (snd.comp snd))
      (Primrec.nat_mul.comp (snd.comp fst) (fst.comp snd)))).to₂
private lemma primrec_ipEq : Primrec₂ ipEq :=
  ((Primrec.eq.comp
    (Primrec.nat_add.comp (fst.comp fst) (snd.comp snd))
    (Primrec.nat_add.comp (fst.comp snd) (snd.comp fst))).decide).to₂
private lemma primrec_ipAbs : Primrec ipAbs :=
  Primrec.nat_add.comp
    (Primrec.nat_sub.comp fst snd)
    (Primrec.nat_sub.comp snd fst)
private lemma primrec_intToIP : Primrec intToIP := by
  have henc : Primrec (Encodable.encode : ℤ → ℕ) := Primrec.encode
  have hev : Primrec fun z : ℤ => decide (Encodable.encode z % 2 = 0) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp henc (const 2)) (const 0)).decide
  have hhalf : Primrec fun z : ℤ => Encodable.encode z / 2 :=
    Primrec.nat_div.comp henc (const 2)
  refine (Primrec.cond hev
    (Primrec.pair hhalf (const 0))
    (Primrec.pair (const 0) (Primrec.nat_add.comp hhalf (const 1)))).of_eq fun z => ?_
  cases z with
  | ofNat n =>
    have hc : Encodable.encode (n : ℤ) = 2 * n := rfl
    simp [intToIP, hc]
  | negSucc n =>
    have hc : Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp [intToIP, hc, hdiv]
private lemma primrec_decide_nat_lt : Primrec₂ fun a b : ℕ => decide (a < b) :=
  (Primrec.nat_lt.decide).to₂
private lemma primrec_decide_nat_le : Primrec₂ fun a b : ℕ => decide (a ≤ b) :=
  (Primrec.nat_le.decide).to₂
private lemma primrec_all_gen {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β → Bool}
    (hf : Primrec f) (hg : Primrec₂ g) : Primrec fun a => (f a).all (g a) := by
  have hstep : Primrec₂ fun a (bx : Bool × β) => bx.1 && g a bx.2 :=
    (Primrec.and.comp (fst.comp snd)
      (hg.comp fst (snd.comp snd))).to₂
  refine (Primrec.list_foldl hf (const true) hstep).of_eq fun a => ?_
  have hfl : ∀ (l : List β) (acc : Bool),
      l.foldl (fun b x => b && g a x) acc = (acc && l.all (g a)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]
  simp [hfl]
private lemma primrec_any_gen {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β → Bool}
    (hf : Primrec f) (hg : Primrec₂ g) : Primrec fun a => (f a).any (g a) := by
  have hstep : Primrec₂ fun a (bx : Bool × β) => bx.1 || g a bx.2 :=
    (Primrec.or.comp (fst.comp snd)
      (hg.comp fst (snd.comp snd))).to₂
  refine (Primrec.list_foldl hf (const false) hstep).of_eq fun a => ?_
  have hfl : ∀ (l : List β) (acc : Bool),
      l.foldl (fun b x => b || g a x) acc = (acc || l.any (g a)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]
  simp [hfl]
private lemma primrec_flatMap_gen {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → β → List γ}
    (hf : Primrec f) (hg : Primrec₂ g) : Primrec fun a => (f a).flatMap (g a) := by
  have hstep : Primrec₂ fun a (bx : List γ × β) => bx.1 ++ g a bx.2 :=
    (Primrec.list_append.comp (fst.comp snd)
      (hg.comp fst (snd.comp snd))).to₂
  refine (Primrec.list_foldl hf (const ([] : List γ)) hstep).of_eq fun a => ?_
  have hfl : ∀ (l : List β) (acc : List γ),
      l.foldl (fun b x => b ++ g a x) acc = acc ++ l.flatMap (g a) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]
  simp [hfl]
private lemma primrec_list_concat {α : Type*} [Primcodable α] :
    Primrec₂ fun (l : List α) (x : α) => l ++ [x] :=
  (Primrec.list_append.comp fst
    (Primrec.list_cons.comp snd (const ([] : List α)))).to₂
private def natPow (a b : ℕ) : ℕ :=
  b.rec 1 (fun _ acc => acc * a)
private lemma primrec_natPow : Primrec₂ natPow :=
  (Primrec.nat_rec' snd (const 1)
    (Primrec.nat_mul.comp (snd.comp snd) (fst.comp fst)).to₂).to₂
@[simp] private lemma natPow_eq (a b : ℕ) : natPow a b = a ^ b := by
  induction b with
  | zero => rfl
  | succ b ih => change natPow a b * a = a ^ (b + 1); rw [ih, pow_succ]
private def listSumIP (l : List IntPair) : IntPair := l.foldl ipAdd ipZero
private lemma primrec_listSumIP : Primrec listSumIP :=
  Primrec.list_foldl Primrec.id (const ipZero)
    (primrec_ipAdd.comp (fst.comp snd) (snd.comp snd)).to₂
@[simp] private lemma evalIP_listSumIP (l : List IntPair) :
    evalIP (listSumIP l) = (l.map evalIP).sum := by
  unfold listSumIP
  have hfl : ∀ (xs : List IntPair) (acc : IntPair),
      evalIP (xs.foldl ipAdd acc) = evalIP acc + (xs.map evalIP).sum := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalIP_add]
      ring
  simp [hfl]
private lemma list_range_sum_eq {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ((List.range m).map f).sum = ∑ i : Fin m, f i.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih, Fin.sum_univ_castSucc]
    simp
private lemma list_range_prod_eq {α : Type*} [CommMonoid α] (m : ℕ) (f : ℕ → α) :
    ((List.range m).map f).prod = ∏ i : Fin m, f i.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, ih, Fin.prod_univ_castSucc]
    simp
private def isScaleIdMatMul (A B : List (List IntPair)) (n s : ℕ) : Bool :=
  (List.range n).all fun i =>
    (List.range n).all fun j =>
      ipEq
        (listSumIP ((List.range n).map fun t =>
          ipMul ((A.getD i []).getD t ipZero) ((B.getD t []).getD j ipZero)))
        (if i = j then (s, 0) else ipZero)
private lemma primrec_isScaleIdMatMul :
    Primrec fun x : List (List IntPair) × List (List IntPair) × ℕ × ℕ =>
      isScaleIdMatMul x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold isScaleIdMatMul
  let T := List (List IntPair) × List (List IntPair) × ℕ × ℕ
  have hA : Primrec fun x : T => x.1 := fst
  have hB : Primrec fun x : T => x.2.1 := fst.comp snd
  have hn : Primrec fun x : T => x.2.2.1 := fst.comp (snd.comp snd)
  have hs : Primrec fun x : T => x.2.2.2 := snd.comp (snd.comp snd)
  have hinner : Primrec₂ fun (x : T) (i : ℕ) =>
      (List.range x.2.2.1).all fun j =>
        ipEq
          (listSumIP ((List.range x.2.2.1).map fun t =>
            ipMul ((x.1.getD i []).getD t ipZero) ((x.2.1.getD t []).getD j ipZero)))
          (if i = j then (x.2.2.2, 0) else ipZero) := by
    have hsum : Primrec fun p : (T × ℕ) × ℕ =>
        listSumIP ((List.range p.1.1.2.2.1).map fun t =>
          ipMul ((p.1.1.1.getD p.1.2 []).getD t ipZero)
                ((p.1.1.2.1.getD t []).getD p.2 ipZero)) :=
      primrec_listSumIP.comp (Primrec.list_map
        (Primrec.list_range.comp (hn.comp (fst.comp fst)))
        (Primrec.to₂ (primrec_ipMul.comp
          ((Primrec.list_getD ipZero).comp
            ((Primrec.list_getD []).comp
              (hA.comp (fst.comp (fst.comp fst)))
              (snd.comp (fst.comp fst)))
            snd)
          ((Primrec.list_getD ipZero).comp
            ((Primrec.list_getD []).comp
              (hB.comp (fst.comp (fst.comp fst)))
              snd)
            (snd.comp fst)))))
    have hrhs : Primrec fun p : (T × ℕ) × ℕ =>
        if p.1.2 = p.2 then (p.1.1.2.2.2, 0) else ipZero :=
      Primrec.ite
        (Primrec.eq.comp (snd.comp fst) snd)
        (Primrec.pair (hs.comp (fst.comp fst)) (const 0))
        (const ipZero)
    exact Primrec.to₂ (primrec_all_gen (α := T × ℕ) (β := ℕ)
      (Primrec.list_range.comp (hn.comp fst))
      (Primrec.to₂ (primrec_ipEq.comp hsum hrhs)))
  exact primrec_all_gen (α := T) (β := ℕ) (Primrec.list_range.comp hn) hinner
private lemma isScaleIdMatMul_iff (A B : List (List IntPair)) (n s : ℕ) :
    isScaleIdMatMul A B n s = true ↔
      (Matrix.of fun i j : Fin n => evalIP ((A.getD i.val []).getD j.val ipZero)) *
      (Matrix.of fun i j : Fin n => evalIP ((B.getD i.val []).getD j.val ipZero)) =
        (s : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  unfold isScaleIdMatMul
  simp only [List.all_eq_true, List.mem_range, ipEq_iff, evalIP_listSumIP, List.map_map]
  constructor
  · intro h
    ext i j
    have hij := h i.val i.isLt j.val j.isLt
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    change (∑ t : Fin n, evalIP ((A.getD i.val []).getD t.val ipZero) *
      evalIP ((B.getD t.val []).getD j.val ipZero)) = _
    rw [← list_range_sum_eq n (fun t => evalIP ((A.getD i.val []).getD t ipZero) *
      evalIP ((B.getD t []).getD j.val ipZero))]
    have hfun : (evalIP ∘ fun t =>
        ipMul ((A.getD i.val []).getD t ipZero) ((B.getD t []).getD j.val ipZero)) =
      (fun t => evalIP ((A.getD i.val []).getD t ipZero) * evalIP ((B.getD t []).getD j.val ipZero)) :=
      funext fun _ => evalIP_mul _ _
    rw [hfun] at hij
    rw [hij]
    by_cases heq : i = j
    · subst heq; simp [evalIP]
    · have hne : i.val ≠ j.val := fun hv => heq (Fin.ext hv)
      simp [heq, hne, evalIP, ipZero]
  · intro h i hi j hj
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M ⟨i, hi⟩ ⟨j, hj⟩) h
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Fin.mk.injEq] at hij
    have hfun : (evalIP ∘ fun t =>
        ipMul ((A.getD i []).getD t ipZero) ((B.getD t []).getD j ipZero)) =
      (fun t => evalIP ((A.getD i []).getD t ipZero) * evalIP ((B.getD t []).getD j ipZero)) :=
      funext fun _ => evalIP_mul _ _
    rw [hfun, list_range_sum_eq, hij]
    by_cases heq : i = j <;> simp [heq, evalIP, ipZero]
/-! ### Part 2: Monic integer polynomials & bounded irreducibility test -/
private noncomputable def toPolyZ (p : List IntPair) : ℤ[X] :=
  p.foldr (fun c acc => Polynomial.C (evalIP c) + Polynomial.X * acc) 0
@[simp] private lemma coeff_toPolyZ (p : List IntPair) (i : ℕ) :
    (toPolyZ p).coeff i = evalIP (p.getD i ipZero) := by
  induction p generalizing i with
  | nil => simp [toPolyZ]
  | cons a ps ih =>
    cases i with
    | zero => simp [toPolyZ]
    | succ i =>
      simp only [toPolyZ, List.foldr_cons, Polynomial.coeff_add, Polynomial.coeff_C_succ,
        zero_add, Polynomial.coeff_X_mul, List.getD_cons_succ]
      exact ih i
private lemma natDegree_toPolyZ_le (p : List IntPair) :
    (toPolyZ p).natDegree ≤ p.length - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_toPolyZ]
  have hge : p.length ≤ i := by
    by_cases h0 : p.length = 0 <;> omega
  rw [List.getD_eq_default _ _ hge, evalIP_zero]
private lemma toPolyZ_concat_one_monic (pTail : List IntPair) :
    (toPolyZ (pTail ++ [ipOne])).Monic := by
  have hdeg : (toPolyZ (pTail ++ [ipOne])).natDegree = pTail.length := by
    refine le_antisymm ?_ ?_
    · have := natDegree_toPolyZ_le (pTail ++ [ipOne])
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at this
      exact this
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [coeff_toPolyZ, List.getD_eq_getElem _ _ (by simp)]
      have h : (pTail ++ [ipOne])[pTail.length]'(by simp) = ipOne := by simp
      rw [h, evalIP_one]
      exact one_ne_zero
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, coeff_toPolyZ,
      List.getD_eq_getElem _ _ (by simp)]
  simp
private lemma toPolyZ_concat_one_natDegree (pTail : List IntPair) :
    (toPolyZ (pTail ++ [ipOne])).natDegree = pTail.length := by
  refine le_antisymm ?_ ?_
  · have := natDegree_toPolyZ_le (pTail ++ [ipOne])
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at this
    exact this
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_toPolyZ, List.getD_eq_getElem _ _ (by simp)]
    simp
private def polyMulIP (p q : List IntPair) : List IntPair :=
  (List.range (p.length + q.length)).map fun k =>
    listSumIP ((List.range (k + 1)).map fun i =>
      ipMul (p.getD i ipZero) (q.getD (k - i) ipZero))
private lemma primrec_polyMulIP : Primrec₂ polyMulIP := by
  unfold polyMulIP
  refine Primrec.to₂ (Primrec.list_map
    (Primrec.list_range.comp
      (Primrec.nat_add.comp (Primrec.list_length.comp fst)
        (Primrec.list_length.comp snd)))
    (Primrec.to₂ (primrec_listSumIP.comp (Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_add.comp snd (const 1)))
      (Primrec.to₂ (primrec_ipMul.comp
        ((Primrec.list_getD ipZero).comp (fst.comp (fst.comp fst))
          snd)
        ((Primrec.list_getD ipZero).comp (snd.comp (fst.comp fst))
          (Primrec.nat_sub.comp (snd.comp fst) snd))))))))
private lemma toPolyZ_polyMulIP (p q : List IntPair) :
    toPolyZ (polyMulIP p q) = toPolyZ p * toPolyZ q := by
  ext k
  rw [coeff_toPolyZ, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (toPolyZ p).coeff i * (toPolyZ q).coeff j) k]
  unfold polyMulIP
  by_cases hk : k < p.length + q.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    simp only [List.getElem_map, List.getElem_range, evalIP_listSumIP, List.map_map]
    have hfun : (evalIP ∘ fun i => ipMul (p.getD i ipZero) (q.getD (k - i) ipZero)) =
      (fun i => (toPolyZ p).coeff i * (toPolyZ q).coeff (k - i)) :=
      funext fun i => by simp [coeff_toPolyZ]
    rw [hfun]
    rw [list_range_sum_eq (k + 1) (fun i => (toPolyZ p).coeff i * (toPolyZ q).coeff (k - i))]
    exact Fin.sum_univ_eq_sum_range (fun i => (toPolyZ p).coeff i * (toPolyZ q).coeff (k - i)) (k + 1)
  · rw [List.getD_eq_default _ _ (by simp; omega), evalIP_zero]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [coeff_toPolyZ]
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hip : i < p.length
    · have hkq : q.length ≤ k - i := by omega
      rw [List.getD_eq_default q _ hkq, evalIP_zero, mul_zero]
    · rw [List.getD_eq_default p _ (by omega), evalIP_zero, zero_mul]
private def polyEqIP (p q : List IntPair) : Bool :=
  (List.range (p.length + q.length)).all fun i =>
    ipEq (p.getD i ipZero) (q.getD i ipZero)
private lemma primrec_polyEqIP : Primrec₂ polyEqIP := by
  unfold polyEqIP
  exact (primrec_all_gen
    (Primrec.list_range.comp
      (Primrec.nat_add.comp (Primrec.list_length.comp fst)
        (Primrec.list_length.comp snd)))
    (primrec_ipEq.comp
      ((Primrec.list_getD ipZero).comp (fst.comp fst) snd)
      ((Primrec.list_getD ipZero).comp (snd.comp fst) snd)).to₂).to₂
private lemma polyEqIP_iff (p q : List IntPair) :
    polyEqIP p q = true ↔ toPolyZ p = toPolyZ q := by
  unfold polyEqIP
  simp only [List.all_eq_true, List.mem_range, ipEq_iff]
  constructor
  · intro h
    ext i
    simp only [coeff_toPolyZ]
    by_cases hi : i < p.length + q.length
    · exact h i hi
    · rw [List.getD_eq_default p _ (by omega), List.getD_eq_default q _ (by omega)]
  · intro h i _
    have := congrArg (fun f : ℤ[X] => f.coeff i) h
    simpa [coeff_toPolyZ] using this
private def canonIPs (M : ℕ) : List IntPair :=
  (List.range (M + 1)).map (fun k => (k, 0)) ++ (List.range M).map (fun k => (0, k + 1))
private lemma primrec_canonIPs : Primrec canonIPs :=
  Primrec.list_append.comp
    (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (const 1)))
      (Primrec.pair snd (const 0)).to₂)
    (Primrec.list_map (Primrec.list_range.comp Primrec.id)
      (Primrec.pair (const 0) (Primrec.nat_add.comp snd (const 1))).to₂)
private lemma mem_canonIPs_of_abs_le {M : ℕ} {z : ℤ} (hz : |z| ≤ M) :
    intToIP z ∈ canonIPs M := by
  unfold canonIPs
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, abs_of_nonneg (Int.natCast_nonneg n)] at hz
    have hn : n ≤ M := by exact_mod_cast hz
    refine List.mem_append_left _ (List.mem_map.mpr ⟨n, List.mem_range.mpr (by omega), ?_⟩)
    rfl
  | negSucc n =>
    have habs : |Int.negSucc n| = (n + 1 : ℤ) := by
      rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by omega)]
    rw [habs] at hz
    have hn : n < M := by omega
    refine List.mem_append_right _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, ?_⟩)
    rfl
private def allIPLists (M : ℕ) : ℕ → List (List IntPair)
  | 0 => [[]]
  | k + 1 => (canonIPs M).flatMap fun c => (allIPLists M k).map (c :: ·)
private lemma primrec_allIPLists : Primrec₂ allIPLists := by
  have hstep : Primrec₂ fun (Mk : ℕ × ℕ) (pl : ℕ × List (List IntPair)) =>
      (canonIPs Mk.1).flatMap fun c => pl.2.map (c :: ·) :=
    (primrec_flatMap_gen (primrec_canonIPs.comp (fst.comp fst))
      (Primrec.list_map (snd.comp (snd.comp fst))
        (Primrec.list_cons.comp (snd.comp fst) snd).to₂).to₂).to₂
  have h : Primrec (Function.uncurry allIPLists) :=
    (Primrec.nat_rec' snd (const ([[]] : List (List IntPair))) hstep).of_eq fun ⟨M, k⟩ => by
      induction k with
      | zero => rfl
      | succ k ih => simp [allIPLists, ih]
  exact h.to₂
private lemma mem_allIPLists_iff (M k : ℕ) (l : List IntPair) :
    l ∈ allIPLists M k ↔ l.length = k ∧ ∀ c ∈ l, c ∈ canonIPs M := by
  induction k generalizing l with
  | zero =>
    cases l <;> simp [allIPLists]
  | succ k ih =>
    cases l with
    | nil => simp [allIPLists]
    | cons a as =>
      simp only [allIPLists, List.mem_flatMap, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.succ.injEq, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨c, hc, xs, hxs, rfl, rfl⟩
        obtain ⟨hl, hall⟩ := (ih xs).mp hxs
        exact ⟨hl, hc, hall⟩
      · rintro ⟨hl, ha, hall⟩
        exact ⟨a, ha, as, (ih as).mpr ⟨hl, hall⟩, rfl, rfl⟩
private def polyRootBound (pTail : List IntPair) : ℕ :=
  1 + pTail.foldl (fun acc c => acc + ipAbs c) 0
private lemma primrec_polyRootBound : Primrec polyRootBound :=
  Primrec.nat_add.comp (const 1)
    (Primrec.list_foldl Primrec.id (const 0)
      (Primrec.nat_add.comp (fst.comp snd)
        (primrec_ipAbs.comp (snd.comp snd))).to₂)
private lemma polyRootBound_eq (pTail : List IntPair) :
    polyRootBound pTail = 1 + (pTail.map ipAbs).sum := by
  unfold polyRootBound
  have hfl : ∀ (l : List IntPair) (acc : ℕ),
      l.foldl (fun a c => a + ipAbs c) acc = acc + (l.map ipAbs).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  simp [hfl]
private def monicIrredBool (pTail : List IntPair) : Bool :=
  let d := pTail.length
  let p := pTail ++ [ipOne]
  let M := natPow (1 + polyRootBound pTail) d
  decide (1 ≤ d) &&
    (List.range d).all fun aDeg =>
      if aDeg = 0 then true
      else
        !((allIPLists M aDeg).any fun aTail =>
          (allIPLists M (d - aDeg)).any fun bTail =>
            polyEqIP (polyMulIP (aTail ++ [ipOne]) (bTail ++ [ipOne])) p)
private lemma primrec_monicIrredBool : Primrec monicIrredBool := by
  unfold monicIrredBool
  have hd : Primrec fun pTail : List IntPair => pTail.length := Primrec.list_length
  have hp : Primrec fun pTail : List IntPair => pTail ++ [ipOne] :=
    primrec_list_concat.comp Primrec.id (const ipOne)
  have hM : Primrec fun pTail : List IntPair => natPow (1 + polyRootBound pTail) pTail.length :=
    primrec_natPow.comp (Primrec.nat_add.comp (const 1) primrec_polyRootBound) hd
  have hinner2 : Primrec₂ fun (pa : (List IntPair × ℕ) × List IntPair) (bTail : List IntPair) =>
      polyEqIP (polyMulIP (pa.2 ++ [ipOne]) (bTail ++ [ipOne])) (pa.1.1 ++ [ipOne]) :=
    Primrec.to₂ (primrec_polyEqIP.comp
      (primrec_polyMulIP.comp
        (primrec_list_concat.comp (snd.comp fst) (const ipOne))
        (primrec_list_concat.comp snd (const ipOne)))
      (hp.comp (fst.comp (fst.comp fst))))
  have hinner1 : Primrec₂ fun (pD : List IntPair × ℕ) (aTail : List IntPair) =>
      (allIPLists (natPow (1 + polyRootBound pD.1) pD.1.length) (pD.1.length - pD.2)).any fun bTail =>
        polyEqIP (polyMulIP (aTail ++ [ipOne]) (bTail ++ [ipOne])) (pD.1 ++ [ipOne]) :=
    Primrec.to₂ (primrec_any_gen (α := (List IntPair × ℕ) × List IntPair) (β := List IntPair)
      (primrec_allIPLists.comp (hM.comp (fst.comp fst))
        (Primrec.nat_sub.comp (hd.comp (fst.comp fst))
          (snd.comp fst)))
      hinner2)
  have hinner0 : Primrec₂ fun (pTail : List IntPair) (aDeg : ℕ) =>
      if aDeg = 0 then true
      else
        !((allIPLists (natPow (1 + polyRootBound pTail) pTail.length) aDeg).any fun aTail =>
          (allIPLists (natPow (1 + polyRootBound pTail) pTail.length) (pTail.length - aDeg)).any fun bTail =>
            polyEqIP (polyMulIP (aTail ++ [ipOne]) (bTail ++ [ipOne])) (pTail ++ [ipOne])) :=
    Primrec.to₂ (Primrec.ite (Primrec.eq.comp snd (const 0))
      (const true)
      (Primrec.not.comp (primrec_any_gen (α := List IntPair × ℕ) (β := List IntPair)
        (primrec_allIPLists.comp (hM.comp fst) snd)
        hinner1)))
  exact Primrec.and.comp
    (primrec_decide_nat_le.comp (const 1) hd)
    (primrec_all_gen (α := List IntPair) (β := ℕ) (Primrec.list_range.comp hd) hinner0)
/- Cauchy bound + monic factor coefficient bound over ℂ -/
private lemma complex_root_norm_le_bound {pTail : List IntPair} {z : ℂ}
    (hz : ((toPolyZ (pTail ++ [ipOne])).map (Int.castRingHom ℂ)).eval z = 0) :
    ‖z‖ ≤ (polyRootBound pTail : ℝ) := by
  set d := pTail.length
  set R : ℝ := (polyRootBound pTail : ℝ)
  have hR_eq : R = 1 + ((pTail.map ipAbs).sum : ℝ) := by
    simp [R, polyRootBound_eq]
  have hsum_nn : (0 : ℝ) ≤ ((pTail.map ipAbs).sum : ℝ) := Nat.cast_nonneg _
  by_cases hle : ‖z‖ ≤ 1
  · linarith
  · push Not at hle
    have hz0 : (0 : ℝ) < ‖z‖ := by linarith
    set P := (toPolyZ (pTail ++ [ipOne])).map (Int.castRingHom ℂ)
    have hPdeg : P.natDegree = d := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, toPolyZ_concat_one_natDegree]
    have hPlc : P.coeff d = 1 := by
      simp only [P, Polynomial.coeff_map, Int.coe_castRingHom, coeff_toPolyZ]
      rw [List.getD_eq_getElem _ _ (by simp [d])]
      simp [d]
    have heval : P.eval z = z ^ d + ∑ i ∈ Finset.range d, P.coeff i * z ^ i := by
      rw [Polynomial.eval_eq_sum_range, hPdeg, Finset.sum_range_succ, hPlc, one_mul, add_comm]
    rw [heval] at hz
    have hzd : z ^ d = -(∑ i ∈ Finset.range d, P.coeff i * z ^ i) := eq_neg_of_add_eq_zero_left hz
    have hnorm : ‖z‖ ^ d ≤ ∑ i ∈ Finset.range d, ‖P.coeff i‖ * ‖z‖ ^ i := by
      calc ‖z‖ ^ d = ‖z ^ d‖ := (norm_pow z d).symm
        _ = ‖∑ i ∈ Finset.range d, P.coeff i * z ^ i‖ := by rw [hzd, norm_neg]
        _ ≤ ∑ i ∈ Finset.range d, ‖P.coeff i * z ^ i‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.range d, ‖P.coeff i‖ * ‖z‖ ^ i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [norm_mul, norm_pow]
    have hcoeff_sum : ∑ i ∈ Finset.range d, ‖P.coeff i‖ = ((pTail.map ipAbs).sum : ℝ) := by
      rw [show (∑ i ∈ Finset.range d, ‖P.coeff i‖) = ((List.range d).map fun i => ‖P.coeff i‖).sum by
        rw [list_range_sum_eq d (fun i => ‖P.coeff i‖)]
        exact (Fin.sum_univ_eq_sum_range (fun i => ‖P.coeff i‖) d).symm]
      have : ((List.range d).map fun i => ‖P.coeff i‖) =
          (pTail.map fun c => (ipAbs c : ℝ)) := by
        refine List.ext_getElem (by simp [d]) fun i hi _ => ?_
        have hid : i < pTail.length := by simpa [d] using hi
        simp only [List.getElem_map, List.getElem_range, P, Polynomial.coeff_map,
          Int.coe_castRingHom, coeff_toPolyZ]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hid]
        rw [Complex.norm_intCast]
        exact_mod_cast (ipAbs_eq pTail[i]).symm
      rw [this]
      have hcast : ∀ l : List IntPair,
          (l.map fun c => (ipAbs c : ℝ)).sum = ((l.map ipAbs).sum : ℝ) := by
        intro l; induction l with
        | nil => simp
        | cons a as ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
      exact hcast pTail
    have hbound : ∑ i ∈ Finset.range d, ‖P.coeff i‖ * ‖z‖ ^ i ≤
        ((pTail.map ipAbs).sum : ℝ) * ‖z‖ ^ (d - 1) := by
      calc ∑ i ∈ Finset.range d, ‖P.coeff i‖ * ‖z‖ ^ i
          ≤ ∑ i ∈ Finset.range d, ‖P.coeff i‖ * ‖z‖ ^ (d - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have : i ≤ d - 1 := by
              have := Finset.mem_range.mp hi; omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_of_lt hle) this) (norm_nonneg _)
        _ = (∑ i ∈ Finset.range d, ‖P.coeff i‖) * ‖z‖ ^ (d - 1) := (Finset.sum_mul _ _ _).symm
        _ = ((pTail.map ipAbs).sum : ℝ) * ‖z‖ ^ (d - 1) := by rw [hcoeff_sum]
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      simp [hd0] at hz
    have hpow : ‖z‖ ^ d = ‖z‖ * ‖z‖ ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
    have hle_sum : ‖z‖ ≤ ((pTail.map ipAbs).sum : ℝ) := by
      have := hnorm.trans hbound
      rw [hpow] at this
      exact le_of_mul_le_mul_right this (pow_pos hz0 _)
    linarith
private lemma norm_coeff_le_of_prod_X_sub_C {R : ℝ} (hR : 0 ≤ R) (rs : List ℂ)
    (hrs : ∀ r ∈ rs, ‖r‖ ≤ R) (k : ℕ) :
    ‖(rs.map fun r => Polynomial.X - Polynomial.C r).prod.coeff k‖ ≤ (1 + R) ^ rs.length := by
  induction rs generalizing k with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    set Q := (rs.map fun x => Polynomial.X - Polynomial.C x).prod
    have hQ : ∀ j, ‖Q.coeff j‖ ≤ (1 + R) ^ rs.length := fun j =>
      ih (fun x hx => hrs x (List.mem_cons_of_mem r hx)) j
    have hr : ‖r‖ ≤ R := hrs r (List.mem_cons_self ..)
    have hmul : ((Polynomial.X - Polynomial.C r) * Q).coeff k =
        (Polynomial.X * Q).coeff k - r * Q.coeff k := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rw [hmul]
    have hXQ : ‖(Polynomial.X * Q).coeff k‖ ≤ (1 + R) ^ rs.length := by
      cases k with
      | zero => simp; positivity
      | succ k => rw [Polynomial.coeff_X_mul]; exact hQ k
    calc ‖(Polynomial.X * Q).coeff k - r * Q.coeff k‖
        ≤ ‖(Polynomial.X * Q).coeff k‖ + ‖r * Q.coeff k‖ := norm_sub_le _ _
      _ = ‖(Polynomial.X * Q).coeff k‖ + ‖r‖ * ‖Q.coeff k‖ := by rw [norm_mul]
      _ ≤ (1 + R) ^ rs.length + R * (1 + R) ^ rs.length := by
            gcongr
            · exact hQ k
      _ = (1 + R) * (1 + R) ^ rs.length := by ring
private lemma monic_dvd_coeff_bound {pTail : List IntPair} {A : ℤ[X]}
    (hA : A.Monic) (hdvd : A ∣ toPolyZ (pTail ++ [ipOne])) (k : ℕ) :
    |A.coeff k| ≤ ((1 + polyRootBound pTail) ^ pTail.length : ℕ) := by
  set P := toPolyZ (pTail ++ [ipOne])
  set R : ℝ := (polyRootBound pTail : ℝ)
  have hR : 0 ≤ R := Nat.cast_nonneg _
  set AC : ℂ[X] := A.map (Int.castRingHom ℂ)
  set PC : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hAC_monic : AC.Monic := hA.map _
  have hAC_dvd : AC ∣ PC := Polynomial.map_dvd _ hdvd
  have hsplit : AC.Splits := IsAlgClosed.splits AC
  have hAC_eq : AC = (AC.roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
    have := hsplit.eq_prod_roots
    simpa [hAC_monic.leadingCoeff] using this
  have hlen : AC.roots.card = AC.natDegree := by
    rw [Polynomial.Splits.natDegree_eq_card_roots hsplit]
  have hdeg_le : AC.natDegree ≤ pTail.length := by
    have hPne : PC ≠ 0 := (toPolyZ_concat_one_monic pTail).map (Int.castRingHom ℂ) |>.ne_zero
    have h1 := Polynomial.natDegree_le_of_dvd hAC_dvd hPne
    have hPdeg_c : PC.natDegree = pTail.length := by
      change ((toPolyZ (pTail ++ [ipOne])).map (Int.castRingHom ℂ)).natDegree = pTail.length
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
          toPolyZ_concat_one_natDegree]
    exact hPdeg_c ▸ h1
  obtain ⟨rs, hrs_eq⟩ : ∃ rs : List ℂ, Multiset.ofList rs = AC.roots :=
    Quot.exists_rep AC.roots
  have hrs_bound : ∀ r ∈ rs, ‖r‖ ≤ R := by
    intro r hr
    have hrm : r ∈ AC.roots := by rw [← hrs_eq]; exact hr
    have hAr : AC.eval r = 0 := (Polynomial.mem_roots hAC_monic.ne_zero).mp hrm
    obtain ⟨QC, hQC⟩ := hAC_dvd
    have hPr : PC.eval r = 0 := by rw [hQC, Polynomial.eval_mul, hAr, zero_mul]
    exact complex_root_norm_le_bound hPr
  have hAC_prod : AC = (rs.map fun r => Polynomial.X - Polynomial.C r).prod := by
    rw [hAC_eq, ← hrs_eq]
    rfl
  have hcoeff : ‖AC.coeff k‖ ≤ (1 + R) ^ rs.length := by
    rw [hAC_prod]
    exact norm_coeff_le_of_prod_X_sub_C hR rs hrs_bound k
  have hlen_rs : rs.length ≤ pTail.length := by
    have : rs.length = AC.roots.card := by rw [← hrs_eq]; rfl
    omega
  have hreal : (|A.coeff k| : ℝ) ≤ (((1 + polyRootBound pTail) ^ pTail.length : ℕ) : ℝ) := by
    have h1 : ‖AC.coeff k‖ = (|A.coeff k| : ℝ) := by
      simp [AC, Complex.norm_intCast]
    rw [← h1]
    calc ‖AC.coeff k‖ ≤ (1 + R) ^ rs.length := hcoeff
      _ ≤ (1 + R) ^ pTail.length := pow_le_pow_right₀ (by linarith) hlen_rs
      _ = (((1 + polyRootBound pTail) ^ pTail.length : ℕ) : ℝ) := by push_cast [R]; rfl
  exact_mod_cast hreal
private lemma monic_to_list (A : ℤ[X]) (M : ℕ)
    (hA : A.Monic) (hbound : ∀ k, |A.coeff k| ≤ M) :
    ∃ aTail ∈ allIPLists M A.natDegree, toPolyZ (aTail ++ [ipOne]) = A := by
  let aTail := (List.range A.natDegree).map fun k => intToIP (A.coeff k)
  refine ⟨aTail, ?_, ?_⟩
  · rw [mem_allIPLists_iff]
    refine ⟨by simp [aTail], fun c hc => ?_⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
    exact mem_canonIPs_of_abs_le (hbound k)
  · ext k
    rw [coeff_toPolyZ]
    by_cases hk : k < A.natDegree
    · rw [List.getD_eq_getElem _ _ (by simp [aTail]; omega),
          List.getElem_append_left (by simp [aTail]; exact hk)]
      simp [aTail]
    · by_cases heq : k = A.natDegree
      · subst heq
        rw [List.getD_eq_getElem _ _ (by simp [aTail])]
        have : (aTail ++ [ipOne])[A.natDegree]'(by simp [aTail]) = ipOne := by simp [aTail]
        rw [this, evalIP_one, ← Polynomial.leadingCoeff, hA.leadingCoeff]
      · have hgt : A.natDegree < k := by omega
        rw [List.getD_eq_default _ _ (by simp [aTail]; omega), evalIP_zero,
            Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
private lemma monicIrredBool_sound {pTail : List IntPair}
    (h : monicIrredBool pTail = true) :
    1 ≤ pTail.length ∧ Irreducible ((toPolyZ (pTail ++ [ipOne])).map (Int.castRingHom ℚ)) := by
  set P := toPolyZ (pTail ++ [ipOne])
  set d := pTail.length
  set M := natPow (1 + polyRootBound pTail) d
  have hPmonic : P.Monic := toPolyZ_concat_one_monic pTail
  have hPprim : P.IsPrimitive := hPmonic.isPrimitive
  have hPdeg : P.natDegree = d := toPolyZ_concat_one_natDegree pTail
  unfold monicIrredBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, ?_⟩
  have hcast_eq : (Int.castRingHom ℚ) = algebraMap ℤ ℚ := rfl
  rw [hcast_eq, ← Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hPprim]
  by_contra hred
  have hnotunit : ¬ IsUnit P := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨A₀, B₀, hmul₀, hA₀nu, hB₀nu⟩ : ∃ A₀ B₀ : ℤ[X], P = A₀ * B₀ ∧ ¬ IsUnit A₀ ∧ ¬ IsUnit B₀ := by
    by_contra hall
    push Not at hall
    exact hred ⟨hnotunit, fun a b hab => by
      by_cases ha : IsUnit a
      · left; exact ha
      · right; exact hall a b hab ha⟩
  -- Normalize leading coefficients to be monic (since P.leadingCoeff = 1 = lc A₀ * lc B₀)
  have hlc : A₀.leadingCoeff * B₀.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hmul₀, hPmonic.leadingCoeff]
  have hA₀lc : A₀.leadingCoeff = 1 ∨ A₀.leadingCoeff = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hlc
  obtain ⟨A, B, hmul, hAmonic, hBmonic, hAnu, hBnu⟩ :
      ∃ A B : ℤ[X], P = A * B ∧ A.Monic ∧ B.Monic ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
    rcases hA₀lc with h1 | hm1
    · refine ⟨A₀, B₀, hmul₀, h1, ?_, hA₀nu, hB₀nu⟩
      rw [h1, one_mul] at hlc; exact hlc
    · refine ⟨-A₀, -B₀, by rw [neg_mul_neg, hmul₀], ?_, ?_, ?_, ?_⟩
      · show (-A₀).leadingCoeff = 1; rw [Polynomial.leadingCoeff_neg, hm1]; rfl
      · show (-B₀).leadingCoeff = 1
        rw [hm1, neg_one_mul] at hlc
        rw [Polynomial.leadingCoeff_neg]; omega
      · intro hu; exact hA₀nu (by simpa using hu.neg)
      · intro hu; exact hB₀nu (by simpa using hu.neg)
  have hAdeg_pos : 1 ≤ A.natDegree := by
    by_contra h0
    have hdeg0 : A.natDegree = 0 := by omega
    have hA1 : A = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, ← hdeg0, ← Polynomial.leadingCoeff, hAmonic, map_one]
    exact hAnu (hA1 ▸ isUnit_one)
  have hBdeg_pos : 1 ≤ B.natDegree := by
    by_contra h0
    have hdeg0 : B.natDegree = 0 := by omega
    have hB1 : B = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, ← hdeg0, ← Polynomial.leadingCoeff, hBmonic, map_one]
    exact hBnu (hB1 ▸ isUnit_one)
  have hsum_deg : A.natDegree + B.natDegree = d := by
    rw [← Polynomial.natDegree_mul hAmonic.ne_zero hBmonic.ne_zero, ← hmul, hPdeg]
  have hAbound : ∀ k, |A.coeff k| ≤ M := fun k => by
    simpa [M, natPow_eq] using monic_dvd_coeff_bound hAmonic ⟨B, hmul⟩ k
  have hBbound : ∀ k, |B.coeff k| ≤ M := fun k => by
    simpa [M, natPow_eq] using monic_dvd_coeff_bound hBmonic ⟨A, mul_comm A B ▸ hmul⟩ k
  obtain ⟨aTail, haMem, haEq⟩ := monic_to_list A M hAmonic hAbound
  obtain ⟨bTail, hbMem, hbEq⟩ := monic_to_list B M hBmonic hBbound
  have hcheck := h.2 A.natDegree (by omega)
  have hne0 : A.natDegree ≠ 0 := by omega
  rw [if_neg hne0] at hcheck
  simp only [Bool.not_eq_true', List.any_eq_false] at hcheck
  have hBmem' : bTail ∈ allIPLists M (d - A.natDegree) := by
    rwa [show d - A.natDegree = B.natDegree by omega]
  have hbad1 := hcheck aTail haMem
  simp only [Bool.eq_false_iff, List.any_eq_true, not_exists, not_and] at hbad1
  have hbad : polyEqIP (polyMulIP (aTail ++ [ipOne]) (bTail ++ [ipOne])) (pTail ++ [ipOne]) = false :=
    Bool.eq_false_iff.mpr fun ht => hbad1 bTail hBmem' ht
  have htrue : polyEqIP (polyMulIP (aTail ++ [ipOne]) (bTail ++ [ipOne])) (pTail ++ [ipOne]) = true := by
    rw [polyEqIP_iff, toPolyZ_polyMulIP, haEq, hbEq, ← hmul]
  rw [htrue] at hbad
  exact Bool.false_ne_true hbad.symm
/-! ### Part 3: Witness type, TarskiProof formulas, checker, and soundness -/
private abbrev Witness :=
  ℕ × List IntPair × RationalCode × RationalCode × ℕ ×
  List (List (List IntPair)) × List (List IntPair) ×
  ℕ × List (List IntPair) × List (List IntPair) × List IntPair ×
  List ℕ × List ℕ × ℕ × List (List IntPair)
-- Accessors for Witness tuple
private def wK (w : Witness) := w.1
private def wPTail (w : Witness) := w.2.1
private def wLo (w : Witness) := w.2.2.1
private def wHi (w : Witness) := w.2.2.2.1
private def wD (w : Witness) := w.2.2.2.2.1
private def wVP (w : Witness) := w.2.2.2.2.2.1
private def wCP (w : Witness) := w.2.2.2.2.2.2.1
private def wR (w : Witness) := w.2.2.2.2.2.2.2.1
private def wU (w : Witness) := w.2.2.2.2.2.2.2.2.1
private def wUinv (w : Witness) := w.2.2.2.2.2.2.2.2.2.1
private def wZ (w : Witness) := w.2.2.2.2.2.2.2.2.2.2.1
private def wRows (w : Witness) := w.2.2.2.2.2.2.2.2.2.2.2.1
private def wCols (w : Witness) := w.2.2.2.2.2.2.2.2.2.2.2.2.1
private def wDS (w : Witness) := w.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private def wSinv (w : Witness) := w.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private def constNatM (m : ℕ) : MPoly := [([], (m, 0))]
private def constIPM (c : IntPair) : MPoly := [([], c)]
private lemma primrec_constNatM : Primrec constNatM :=
  Primrec.list_cons.comp
    (Primrec.pair (const []) (Primrec.pair Primrec.id (const 0)))
    (const [])
private lemma primrec_constIPM : Primrec constIPM :=
  Primrec.list_cons.comp (Primrec.pair (const []) Primrec.id) (const [])
@[simp] private lemma evalM_constNatM (m : ℕ) (ρ : ℕ → ℝ) :
    evalM (constNatM m) ρ = (m : ℝ) := by
  simp [constNatM, evalM, evalMon, evalZ]
@[simp] private lemma evalM_constIPM (c : IntPair) (ρ : ℕ → ℝ) :
    evalM (constIPM c) ρ = (evalIP c : ℝ) := by
  simp [constIPM, evalM, evalMon, evalZ_eq_cast_evalIP]
private def powM (p : MPoly) (k : ℕ) : MPoly :=
  k.rec oneM (fun _ acc => mulM acc p)
private lemma primrec_powM : Primrec₂ powM :=
  (Primrec.nat_rec' snd (const oneM)
    (primrec_mulM.comp (snd.comp snd) (fst.comp fst)).to₂).to₂
@[simp] private lemma evalM_powM (p : MPoly) (k : ℕ) (ρ : ℕ → ℝ) :
    evalM (powM p k) ρ = evalM p ρ ^ k := by
  induction k with
  | zero => simp [powM, evalM_one]
  | succ k ih =>
    change evalM (mulM (powM p k) p) ρ = evalM p ρ ^ (k + 1)
    rw [evalM_mul, ih, pow_succ]
private def prodPowM (offset : ℕ) (exps : List ℕ) : MPoly :=
  (List.range exps.length).foldl
    (fun acc i => mulM acc (powM (varM (offset + i)) (exps.getD i 0))) oneM
private lemma primrec_prodPowM : Primrec₂ prodPowM := by
  unfold prodPowM
  have hstep : Primrec₂ fun (oe : ℕ × List ℕ) (ai : MPoly × ℕ) =>
      mulM ai.1 (powM (varM (oe.1 + ai.2)) (oe.2.getD ai.2 0)) :=
    (primrec_mulM.comp (fst.comp snd)
      (primrec_powM.comp
        (primrec_varM.comp (Primrec.nat_add.comp (fst.comp fst)
          (snd.comp snd)))
        ((Primrec.list_getD 0).comp (snd.comp fst)
          (snd.comp snd)))).to₂
  exact (Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.list_length.comp snd))
    (const oneM) hstep).to₂
private lemma evalM_prodPowM (offset : ℕ) (exps : List ℕ) (ρ : ℕ → ℝ) :
    evalM (prodPowM offset exps) ρ =
      ∏ i : Fin exps.length, ρ (offset + i.val) ^ (exps.getD i.val 0) := by
  unfold prodPowM
  have hfl : ∀ (l : List ℕ) (acc : MPoly),
      evalM (l.foldl (fun a i => mulM a (powM (varM (offset + i)) (exps.getD i 0))) acc) ρ =
        evalM acc ρ * (l.map fun i => ρ (offset + i) ^ (exps.getD i 0)).prod := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons h t ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, evalM_mul, evalM_powM, evalM_var]
      ring
  rw [hfl, evalM_one, one_mul]
  exact list_range_prod_eq exps.length (fun i => ρ (offset + i) ^ (exps.getD i 0))
private def hornerIP (v : ℕ) (coeffs : List IntPair) : MPoly :=
  coeffs.foldr (fun c acc => addM (constIPM c) (mulM (varM v) acc)) zeroM
private lemma primrec_hornerIP : Primrec₂ hornerIP := by
  have hstep : Primrec₂ fun (vc : ℕ × List IntPair) (ac : MPoly × IntPair) =>
      addM (constIPM ac.2) (mulM (varM vc.1) ac.1) :=
    (primrec_addM.comp (primrec_constIPM.comp (snd.comp snd))
      (primrec_mulM.comp (primrec_varM.comp (fst.comp fst))
        (fst.comp snd))).to₂
  have hrev : Primrec fun vc : ℕ × List IntPair => vc.2.reverse :=
    Primrec.list_reverse.comp snd
  have hfl : Primrec fun vc : ℕ × List IntPair =>
      vc.2.reverse.foldl (fun acc c => addM (constIPM c) (mulM (varM vc.1) acc)) zeroM :=
    Primrec.list_foldl hrev (const zeroM) hstep
  unfold hornerIP
  exact (hfl.of_eq fun vc => (List.foldr_eq_foldl_reverse
    (f := fun c acc => addM (constIPM c) (mulM (varM vc.1) acc))
    (b := zeroM) (l := vc.2)).symm).to₂
@[simp] private lemma evalM_hornerIP (v : ℕ) (coeffs : List IntPair) (ρ : ℕ → ℝ) :
    evalM (hornerIP v coeffs) ρ = ((toPolyZ coeffs).map (Int.castRingHom ℝ)).eval (ρ v) := by
  unfold hornerIP toPolyZ
  induction coeffs with
  | nil => simp [evalM_zero]
  | cons c cs ih =>
    simp only [List.foldr_cons, evalM_add, evalM_constIPM, evalM_mul, evalM_var, ih,
      Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
      Int.coe_castRingHom, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X]
private def hornerZ (v : ℕ) (coeffs : List ℤ) : MPoly :=
  hornerIP v (coeffs.map intToIP)
private lemma primrec_hornerZ : Primrec₂ hornerZ :=
  (primrec_hornerIP.comp fst
    (Primrec.list_map snd (primrec_intToIP.comp snd).to₂)).to₂
@[simp] private lemma evalM_hornerZ (v : ℕ) (coeffs : List ℤ) (ρ : ℕ → ℝ) :
    evalM (hornerZ v coeffs) ρ = coeffs.foldr (fun c y => (c : ℝ) + ρ v * y) 0 := by
  unfold hornerZ hornerIP
  induction coeffs with
  | nil => simp [evalM_zero]
  | cons c cs ih =>
    simp only [List.map_cons, List.foldr_cons, evalM_add, evalM_constIPM, evalM_mul,
      evalM_var, evalIP_intToIP]
    exact congrArg ((c : ℝ) + ρ v * ·) ih
private def lt0DNF (p : MPoly) : DNF := [[(p, 2)]]
private lemma primrec_lt0DNF : Primrec lt0DNF :=
  Primrec.list_cons.comp
    (Primrec.list_cons.comp (Primrec.pair Primrec.id (const 2)) (const []))
    (const [])
@[simp] private lemma evalDNF_lt0 (p : MPoly) (ρ : ℕ → ℝ) :
    evalDNF (lt0DNF p) ρ ↔ evalM p ρ < 0 := by
  simp only [lt0DNF, evalDNF, List.mem_singleton, exists_eq_left, evalClause, forall_eq,
    evalLit, realSign_eq_two_iff]
private def sumM (ps : List MPoly) : MPoly := ps.foldl addM zeroM
private lemma primrec_sumM : Primrec sumM :=
  Primrec.list_foldl Primrec.id (const zeroM)
    (primrec_addM.comp (fst.comp snd) (snd.comp snd)).to₂
@[simp] private lemma evalM_sumM (ps : List MPoly) (ρ : ℕ → ℝ) :
    evalM (sumM ps) ρ = (ps.map fun p => evalM p ρ).sum := by
  unfold sumM
  have hfl : ∀ (l : List MPoly) (acc : MPoly),
      evalM (l.foldl addM acc) ρ = evalM acc ρ + (l.map fun p => evalM p ρ).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons p ps ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalM_add]
      ring
  simp [hfl]
private def allAndDNF (ds : List DNF) : DNF := ds.foldl andDNF topDNF
private lemma primrec_allAndDNF : Primrec allAndDNF :=
  Primrec.list_foldl Primrec.id (const topDNF)
    (primrec_andDNF.comp (fst.comp snd) (snd.comp snd)).to₂
@[simp] private lemma evalDNF_allAndDNF (ds : List DNF) (ρ : ℕ → ℝ) :
    evalDNF (allAndDNF ds) ρ ↔ ∀ d ∈ ds, evalDNF d ρ := by
  unfold allAndDNF
  have hfl : ∀ (l : List DNF) (acc : DNF),
      evalDNF (l.foldl andDNF acc) ρ ↔ evalDNF acc ρ ∧ ∀ d ∈ l, evalDNF d ρ := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons d ds ih =>
      intro acc
      simp only [List.foldl_cons, ih, evalDNF_and, List.mem_cons, forall_eq_or_imp, and_assoc]
  simp [hfl, evalDNF_top]
private def existsRangeDNF (start : ℕ) : ℕ → DNF → DNF
  | 0, d => d
  | m + 1, d => elimExists (start + m) (existsRangeDNF start m d)
private def forallRangeDNF (start : ℕ) : ℕ → DNF → DNF
  | 0, d => d
  | m + 1, d => elimForall (start + m) (forallRangeDNF start m d)
private lemma primrec_existsRangeDNF :
    Primrec fun x : ℕ × ℕ × DNF => existsRangeDNF x.1 x.2.1 x.2.2 := by
  have hstep : Primrec₂ fun (x : ℕ × ℕ × DNF) (pd : ℕ × DNF) =>
      elimExists (x.1 + pd.1) pd.2 :=
    (primrec_elimExists_gen
      (Primrec.nat_add.comp (fst.comp fst) (fst.comp snd))
      (snd.comp snd)).to₂
  refine (Primrec.nat_rec' (fst.comp snd) (snd.comp snd) hstep).of_eq ?_
  rintro ⟨s, m, d⟩
  induction m with
  | zero => rfl
  | succ m ih => simp [existsRangeDNF, ih]
private lemma primrec_forallRangeDNF :
    Primrec fun x : ℕ × ℕ × DNF => forallRangeDNF x.1 x.2.1 x.2.2 := by
  have hstep : Primrec₂ fun (x : ℕ × ℕ × DNF) (pd : ℕ × DNF) =>
      elimForall (x.1 + pd.1) pd.2 :=
    (primrec_elimForall_gen
      (Primrec.nat_add.comp (fst.comp fst) (fst.comp snd))
      (snd.comp snd)).to₂
  refine (Primrec.nat_rec' (fst.comp snd) (snd.comp snd) hstep).of_eq ?_
  rintro ⟨s, m, d⟩
  induction m with
  | zero => rfl
  | succ m ih => simp [forallRangeDNF, ih]
private lemma evalDNF_existsRangeDNF (start m : ℕ) (d : DNF) (ρ : ℕ → ℝ) :
    evalDNF (existsRangeDNF start m d) ρ ↔
      ∃ ρ' : ℕ → ℝ, (∀ k, k < start ∨ start + m ≤ k → ρ' k = ρ k) ∧ evalDNF d ρ' := by
  induction m generalizing ρ with
  | zero =>
    simp only [existsRangeDNF, add_zero]
    constructor
    · intro h; exact ⟨ρ, fun _ _ => rfl, h⟩
    · rintro ⟨ρ', hρ', hd⟩
      have heq : ρ' = ρ := funext fun k => hρ' k (by omega)
      rwa [← heq]
  | succ m ih =>
    simp only [existsRangeDNF, evalDNF_elimExists, ih]
    constructor
    · rintro ⟨x, ρ', hρ', hd⟩
      refine ⟨ρ', fun k hk => ?_, hd⟩
      have h1 := hρ' k (by omega)
      rw [h1, Function.update_of_ne (by omega)]
    · rintro ⟨ρ', hρ', hd⟩
      refine ⟨ρ' (start + m), ρ', fun k hk => ?_, hd⟩
      by_cases hkm : k = start + m
      · subst hkm; simp
      · rw [Function.update_of_ne hkm]
        exact hρ' k (by omega)
private lemma evalDNF_forallRangeDNF (start m : ℕ) (d : DNF) (ρ : ℕ → ℝ) :
    evalDNF (forallRangeDNF start m d) ρ ↔
      ∀ ρ' : ℕ → ℝ, (∀ k, k < start ∨ start + m ≤ k → ρ' k = ρ k) → evalDNF d ρ' := by
  induction m generalizing ρ with
  | zero =>
    simp only [forallRangeDNF, add_zero]
    constructor
    · intro h ρ' hρ'
      have heq : ρ' = ρ := funext fun k => hρ' k (by omega)
      rwa [heq]
    · intro h; exact h ρ (fun _ _ => rfl)
  | succ m ih =>
    simp only [forallRangeDNF, evalDNF_elimForall, ih]
    constructor
    · intro h ρ' hρ'
      apply h (ρ' (start + m)) ρ'
      intro k hk
      by_cases hkm : k = start + m
      · subst hkm; simp
      · rw [Function.update_of_ne hkm]
        exact hρ' k (by omega)
    · intro h x ρ' hρ'
      apply h ρ'
      intro k hk
      rw [hρ' k (by omega), Function.update_of_ne (by omega)]
/- Root & system validity formulas -/
private def isRootDNF (v : ℕ) (a : RealAlgebraicCode) : DNF :=
  andDNF
    (lt0DNF (subM (hornerZ 0 [a.2.1.1]) (mulM (constNatM a.2.1.2) (varM v))))
    (andDNF
      (lt0DNF (subM (mulM (constNatM a.2.2.2) (varM v)) (hornerZ 0 [a.2.2.1])))
      (eq0DNF (hornerZ v a.1)))
private lemma primrec_isRootDNF : Primrec₂ isRootDNF := by
  unfold isRootDNF
  have hlo : Primrec fun p : ℕ × RealAlgebraicCode =>
      lt0DNF (subM (hornerZ 0 [p.2.2.1.1]) (mulM (constNatM p.2.2.1.2) (varM p.1))) :=
    primrec_lt0DNF.comp (primrec_subM.comp
      (primrec_hornerZ.comp (const 0)
        (Primrec.list_cons.comp
          (fst.comp (fst.comp (snd.comp snd)))
          (const [])))
      (primrec_mulM.comp
        (primrec_constNatM.comp
          (snd.comp (fst.comp (snd.comp snd))))
        (primrec_varM.comp fst)))
  have hhi : Primrec fun p : ℕ × RealAlgebraicCode =>
      lt0DNF (subM (mulM (constNatM p.2.2.2.2) (varM p.1)) (hornerZ 0 [p.2.2.2.1])) :=
    primrec_lt0DNF.comp (primrec_subM.comp
      (primrec_mulM.comp
        (primrec_constNatM.comp
          (snd.comp (snd.comp (snd.comp snd))))
        (primrec_varM.comp fst))
      (primrec_hornerZ.comp (const 0)
        (Primrec.list_cons.comp
          (fst.comp (snd.comp (snd.comp snd)))
          (const []))))
  have heq : Primrec fun p : ℕ × RealAlgebraicCode => eq0DNF (hornerZ p.1 p.2.1) :=
    primrec_eq0DNF.comp (primrec_hornerZ.comp fst (fst.comp snd))
  exact (primrec_andDNF.comp hlo (primrec_andDNF.comp hhi heq)).to₂
private lemma evalM_hornerZ_singleton (v : ℕ) (z : ℤ) (ρ : ℕ → ℝ) :
    evalM (hornerZ v [z]) ρ = (z : ℝ) := by
  rw [evalM_hornerZ]; simp
private lemma evalDNF_isRootDNF (v : ℕ) (a : RealAlgebraicCode) (ρ : ℕ → ℝ)
    (hd1 : 0 < a.2.1.2) (hd2 : 0 < a.2.2.2) :
    evalDNF (isRootDNF v a) ρ ↔ IsRootInInterval a (ρ v) := by
  have h1 : (0 : ℝ) < a.2.1.2 := Nat.cast_pos.mpr hd1
  have h2 : (0 : ℝ) < a.2.2.2 := Nat.cast_pos.mpr hd2
  have hdo : ∀ (z : ℤ), (List.foldr (fun c y => c + y * ρ 0) (0 : ℝ) (do let x ← [z]; pure (x : ℝ))) = (z : ℝ) := by
    intro z; simp
  have hdo' : ∀ (zs : List ℤ),
      (List.foldr (fun c y => c + y * ρ v) (0 : ℝ) (do let x ← zs; pure (x : ℝ))) =
      zs.foldr (fun c y => (c : ℝ) + ρ v * y) 0 := by
    intro zs; induction zs with
    | nil => simp
    | cons z zs ih => simp [ih, mul_comm]
  simp only [isRootDNF, evalDNF_and, evalDNF_lt0, evalDNF_eq0, evalM_sub, evalM_mul,
    evalM_constNatM, evalM_var, evalM_hornerZ, IsRootInInterval, rationalValue,
    hdo, hdo', sub_lt_zero, div_lt_iff₀ h1, lt_div_iff₀ h2, mul_comm]
private def uniqueRootDNF (a : RealAlgebraicCode) : DNF :=
  elimExists 0 (andDNF (isRootDNF 0 a)
    (elimForall 1 (impDNF (isRootDNF 1 a) (eq0DNF (subM (varM 1) (varM 0))))))
private lemma primrec_uniqueRootDNF : Primrec uniqueRootDNF := by
  unfold uniqueRootDNF
  exact primrec_elimExists_gen (const 0)
    (primrec_andDNF.comp
      (primrec_isRootDNF.comp (const 0) Primrec.id)
      (primrec_elimForall_gen (const 1)
        (primrec_impDNF.comp
          (primrec_isRootDNF.comp (const 1) Primrec.id)
          (const (eq0DNF (subM (varM 1) (varM 0)))))))
private def validCoeffBool (a : RealAlgebraicCode) : Bool :=
  decide (0 < a.2.1.2) && decide (0 < a.2.2.2) && evalClosedDNF (uniqueRootDNF a)
private lemma primrec_validCoeffBool : Primrec validCoeffBool :=
  Primrec.and.comp
    (Primrec.and.comp
      (primrec_decide_nat_lt.comp (const 0)
        (snd.comp (fst.comp snd)))
      (primrec_decide_nat_lt.comp (const 0)
        (snd.comp (snd.comp snd))))
    (primrec_evalClosedDNF.comp primrec_uniqueRootDNF)
private lemma validCoeffBool_iff (a : RealAlgebraicCode) :
    validCoeffBool a = true ↔ ValidCoefficient a := by
  unfold validCoeffBool ValidCoefficient
  simp only [Bool.and_eq_true, decide_eq_true_eq, evalClosedDNF_iff, and_assoc]
  refine and_congr_right fun hd1 => and_congr_right fun hd2 => ?_
  unfold uniqueRootDNF
  simp only [evalDNF_elimExists, evalDNF_and, evalDNF_elimForall, evalDNF_imp, evalDNF_eq0,
    evalM_sub, evalM_var]
  constructor
  · rintro ⟨x, hx, huniq⟩
    refine ⟨x, ?_, fun y hy => ?_⟩
    · have := (evalDNF_isRootDNF 0 a (Function.update (fun _ => 0) 0 x) hd1 hd2).mp hx
      simpa using this
    · let ρ₁ : ℕ → ℝ := Function.update (Function.update (fun _ => (0 : ℝ)) 0 x) 1 y
      have hupd : ρ₁ 1 = y := by simp [ρ₁]
      have hupd0 : ρ₁ 0 = x := by simp [ρ₁]
      have hrt : evalDNF (isRootDNF 1 a) ρ₁ := by
        rw [evalDNF_isRootDNF _ _ _ hd1 hd2, hupd]; exact hy
      have h1 := huniq y
      change evalDNF (isRootDNF 1 a) ρ₁ → ρ₁ 1 - ρ₁ 0 = 0 at h1
      have h2 := h1 hrt
      rw [hupd, hupd0] at h2
      linarith
  · rintro ⟨x, hx, huniq⟩
    refine ⟨x, ?_, fun y => ?_⟩
    · rw [evalDNF_isRootDNF _ _ _ hd1 hd2]; simpa using hx
    · intro hy
      rw [evalDNF_isRootDNF _ _ _ hd1 hd2] at hy
      simp only [Function.update_self, Function.update_of_ne (show (0 : ℕ) ≠ 1 by omega)] at hy ⊢
      rw [huniq y hy, sub_self]
private def validSystemBool (input : SystemCode) : Bool :=
  input.2.all fun p => p.all fun term =>
    decide (term.1.length = input.1) && validCoeffBool term.2
private lemma primrec_validSystemBool : Primrec validSystemBool :=
  primrec_all_gen snd
    (primrec_all_gen snd
      (Primrec.and.comp
        ((Primrec.eq.comp (Primrec.list_length.comp (fst.comp snd))
          (fst.comp (fst.comp fst))).decide)
        (primrec_validCoeffBool.comp (snd.comp snd))).to₂).to₂
private lemma validSystemBool_iff (input : SystemCode) :
    validSystemBool input = true ↔ ValidSystem input := by
  unfold validSystemBool ValidSystem
  simp [List.all_eq_true, validCoeffBool_iff]
private def countTerms (ps : List PolynomialCode) : ℕ :=
  ps.foldl (fun acc p => acc + p.length) 0
private lemma primrec_countTerms : Primrec countTerms :=
  Primrec.list_foldl Primrec.id (const 0)
    (Primrec.nat_add.comp (fst.comp snd)
      (Primrec.list_length.comp (snd.comp snd))).to₂
private lemma countTerms_nil : countTerms [] = 0 := rfl
private lemma countTerms_cons (p : PolynomialCode) (ps : List PolynomialCode) :
    countTerms (p :: ps) = p.length + countTerms ps := by
  unfold countTerms
  have hfl : ∀ (l : List PolynomialCode) (acc : ℕ),
      l.foldl (fun a q => a + q.length) acc = acc + (l.map List.length).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons q qs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  simp only [List.foldl_cons, zero_add, hfl]
  simp [hfl]
-- Flatten all coefficients of `input.2` in order
private def allCoeffs (ps : List PolynomialCode) : List RealAlgebraicCode :=
  ps.flatMap fun p => p.map Prod.snd
private lemma length_allCoeffs (ps : List PolynomialCode) :
    (allCoeffs ps).length = countTerms ps := by
  induction ps with
  | nil => simp [allCoeffs, countTerms_nil]
  | cons p ps ih =>
    simp only [allCoeffs, List.flatMap_cons, List.length_append, List.length_map, countTerms_cons]
    exact congrArg (p.length + ·) ih
private def polyTermsDNF (xOff cOff : ℕ) (p : PolynomialCode) : MPoly :=
  sumM ((List.range p.length).map fun j =>
    mulM (varM (cOff + j)) (prodPowM xOff (p.getD j ([], ([], (0, 1), (1, 1)))).1))
private lemma primrec_polyTermsDNF :
    Primrec fun t : ℕ × ℕ × PolynomialCode => polyTermsDNF t.1 t.2.1 t.2.2 := by
  unfold polyTermsDNF
  refine primrec_sumM.comp (Primrec.list_map
    (Primrec.list_range.comp (Primrec.list_length.comp (snd.comp snd))) ?_)
  refine (primrec_mulM.comp
    (primrec_varM.comp (Primrec.nat_add.comp (fst.comp (snd.comp fst))
      snd))
    (primrec_prodPowM.comp (fst.comp fst)
      (fst.comp ((Primrec.list_getD ([], ([], (0, 1), (1, 1)))).comp
        (snd.comp (snd.comp fst)) snd)))).to₂
private def systemRootsAt (cOff : ℕ) (ps : List PolynomialCode) : DNF :=
  (ps.foldl (fun (acc : DNF × ℕ) p =>
    (andDNF acc.1 (allAndDNF ((List.range p.length).map fun j =>
      isRootDNF (acc.2 + j) (p.getD j ([], ([], (0, 1), (1, 1)))).2)),
     acc.2 + p.length)) (topDNF, cOff)).1
private def systemEqsAt (xOff cOff : ℕ) (ps : List PolynomialCode) : DNF :=
  (ps.foldl (fun (acc : DNF × ℕ) p =>
    (andDNF acc.1 (eq0DNF (polyTermsDNF xOff acc.2 p)),
     acc.2 + p.length)) (topDNF, cOff)).1
private lemma primrec_systemRootsAt : Primrec₂ systemRootsAt := by
  unfold systemRootsAt
  have hstep : Primrec₂ fun (_ : ℕ × List PolynomialCode) (ap : (DNF × ℕ) × PolynomialCode) =>
      (andDNF ap.1.1 (allAndDNF ((List.range ap.2.length).map fun j =>
        isRootDNF (ap.1.2 + j) (ap.2.getD j ([], ([], (0, 1), (1, 1)))).2)),
       ap.1.2 + ap.2.length) := by
    have hd : Primrec fun q : (ℕ × List PolynomialCode) × ((DNF × ℕ) × PolynomialCode) =>
        allAndDNF ((List.range q.2.2.length).map fun j =>
          isRootDNF (q.2.1.2 + j) (q.2.2.getD j ([], ([], (0, 1), (1, 1)))).2) :=
      primrec_allAndDNF.comp (Primrec.list_map
        (Primrec.list_range.comp (Primrec.list_length.comp (snd.comp snd)))
        (primrec_isRootDNF.comp
          (Primrec.nat_add.comp
            (snd.comp (fst.comp (snd.comp fst)))
            snd)
          (snd.comp ((Primrec.list_getD ([], ([], (0, 1), (1, 1)))).comp
            (snd.comp (snd.comp fst)) snd))).to₂)
    exact (Primrec.pair
      (primrec_andDNF.comp (fst.comp (fst.comp snd)) hd)
      (Primrec.nat_add.comp
        (snd.comp (fst.comp snd))
        (Primrec.list_length.comp (snd.comp snd)))).to₂
  exact (fst.comp (Primrec.list_foldl snd
    (Primrec.pair (const topDNF) fst) hstep)).to₂
private lemma primrec_systemEqsAt :
    Primrec fun t : ℕ × ℕ × List PolynomialCode => systemEqsAt t.1 t.2.1 t.2.2 := by
  unfold systemEqsAt
  have hstep : Primrec₂ fun (t : ℕ × ℕ × List PolynomialCode) (ap : (DNF × ℕ) × PolynomialCode) =>
      (andDNF ap.1.1 (eq0DNF (polyTermsDNF t.1 ap.1.2 ap.2)),
       ap.1.2 + ap.2.length) :=
    (Primrec.pair
      (primrec_andDNF.comp (fst.comp (fst.comp snd))
        (primrec_eq0DNF.comp (primrec_polyTermsDNF.comp
          (Primrec.pair (fst.comp fst)
            (Primrec.pair (snd.comp (fst.comp snd))
              (snd.comp snd))))))
      (Primrec.nat_add.comp
        (snd.comp (fst.comp snd))
        (Primrec.list_length.comp (snd.comp snd)))).to₂
  exact fst.comp (Primrec.list_foldl (snd.comp snd)
    (Primrec.pair (const topDNF) (fst.comp snd)) hstep)
private lemma evalDNF_systemRootsAt_iff (cOff : ℕ) (ps : List PolynomialCode) (ρ : ℕ → ℝ)
    (hvalid : ∀ p ∈ ps, ∀ term ∈ p, ValidCoefficient term.2) :
    evalDNF (systemRootsAt cOff ps) ρ ↔
      ∀ j : Fin (allCoeffs ps).length, ρ (cOff + j.val) = coefficientValue ((allCoeffs ps)[j]) := by
  unfold systemRootsAt
  have hfl : ∀ (qs : List PolynomialCode) (acc : DNF) (off : ℕ),
      (∀ q ∈ qs, ∀ term ∈ q, ValidCoefficient term.2) →
      (evalDNF (qs.foldl (fun (a : DNF × ℕ) p =>
          (andDNF a.1 (allAndDNF ((List.range p.length).map fun j =>
            isRootDNF (a.2 + j) (p.getD j ([], ([], (0, 1), (1, 1)))).2)),
           a.2 + p.length)) (acc, off)).1 ρ ↔
        evalDNF acc ρ ∧
          ∀ j : Fin (allCoeffs qs).length,
            ρ (off + j.val) = coefficientValue ((allCoeffs qs)[j])) := by
    intro qs
    induction qs with
    | nil =>
      intro acc off _
      simp only [List.foldl_nil, allCoeffs, List.flatMap_nil, List.length_nil]
      exact ⟨fun h => ⟨h, fun j => j.elim0⟩, fun h => h.1⟩
    | cons p qs ih =>
      intro acc off hv
      have hvp : ∀ term ∈ p, ValidCoefficient term.2 := hv p (List.mem_cons_self ..)
      have hvqs : ∀ q ∈ qs, ∀ term ∈ q, ValidCoefficient term.2 :=
        fun q hq => hv q (List.mem_cons_of_mem p hq)
      simp only [List.foldl_cons]
      rw [ih _ _ hvqs, evalDNF_and, evalDNF_allAndDNF]
      constructor
      · rintro ⟨⟨hacc, hp⟩, hqs⟩
        refine ⟨hacc, fun j => ?_⟩
        have hlen_p : (p.map Prod.snd).length = p.length := List.length_map _
        by_cases hj : j.val < p.length
        · have hmem : isRootDNF (off + j.val) (p.getD j.val ([], ([], (0, 1), (1, 1)))).2 ∈
              (List.range p.length).map fun i =>
                isRootDNF (off + i) (p.getD i ([], ([], (0, 1), (1, 1)))).2 :=
            List.mem_map.mpr ⟨j.val, List.mem_range.mpr hj, rfl⟩
          have hrt := hp _ hmem
          rw [List.getD_eq_getElem _ _ hj] at hrt
          have hcv := hvp p[j.val] (List.getElem_mem hj)
          have hrt' := (evalDNF_isRootDNF _ _ _ hcv.1 hcv.2.1).mp hrt
          have helem : (allCoeffs (p :: qs))[j.val]'j.isLt = p[j.val].2 := by
            simp only [allCoeffs, List.flatMap_cons]
            rw [List.getElem_append_left (by simp; omega)]
            simp
          have hfin : (allCoeffs (p :: qs))[j] = p[j.val].2 := by
            simpa only [Fin.getElem_fin] using helem
          rw [hfin]
          unfold coefficientValue
          have hex : ∃ x, IsRootInInterval p[j.val].2 x := ⟨ρ (off + j.val), hrt'⟩
          rw [dif_pos hex]
          exact hcv.2.2.unique hrt' (Classical.choose_spec hex)
        · have hjp : p.length ≤ j.val := by omega
          have hjq : j.val - p.length < (allCoeffs qs).length := by
            have := j.isLt
            simp only [allCoeffs, List.flatMap_cons, List.length_append, List.length_map] at this
            change j.val - p.length < (qs.flatMap fun q => q.map Prod.snd).length
            omega
          have hq := hqs ⟨j.val - p.length, hjq⟩
          have helem : (allCoeffs (p :: qs))[j.val]'j.isLt = (allCoeffs qs)[j.val - p.length]'hjq := by
            simp only [allCoeffs, List.flatMap_cons]
            rw [List.getElem_append_right (by simp; omega)]
            simp [allCoeffs]
          have hfin : (allCoeffs (p :: qs))[j] = (allCoeffs qs)[j.val - p.length]'hjq := by
            simpa only [Fin.getElem_fin] using helem
          rw [hfin]
          have hidx : off + p.length + (j.val - p.length) = off + j.val := by omega
          rwa [hidx] at hq
      · rintro ⟨hacc, hall⟩
        refine ⟨⟨hacc, fun d hd => ?_⟩, fun j => ?_⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
          have hil : i < p.length := List.mem_range.mp hi
          rw [List.getD_eq_getElem _ _ hil]
          have hcv := hvp p[i] (List.getElem_mem hil)
          rw [evalDNF_isRootDNF _ _ _ hcv.1 hcv.2.1]
          have hj : i < (allCoeffs (p :: qs)).length := by
            simp only [allCoeffs, List.flatMap_cons, List.length_append, List.length_map]; omega
          have h1 := hall ⟨i, hj⟩
          have helem : (allCoeffs (p :: qs))[i]'hj = p[i].2 := by
            simp only [allCoeffs, List.flatMap_cons]
            rw [List.getElem_append_left (by simp; omega)]
            simp
          have h1' : ρ (off + i) = coefficientValue ((allCoeffs (p :: qs))[i]'hj) := by
            simpa using h1
          have h1'' : ρ (off + i) = coefficientValue p[i].2 :=
            h1'.trans (congrArg coefficientValue helem)
          rw [h1'']
          unfold coefficientValue
          have hex : ∃ x, IsRootInInterval p[i].2 x := hcv.2.2.exists
          rw [dif_pos hex]
          exact Classical.choose_spec hex
        · have hj : p.length + j.val < (allCoeffs (p :: qs)).length := by
            have := j.isLt
            simp only [allCoeffs, List.flatMap_cons, List.length_append, List.length_map]
            change p.length + j.val < p.length + (allCoeffs qs).length
            omega
          have h1 := hall ⟨p.length + j.val, hj⟩
          have helem : (allCoeffs (p :: qs))[p.length + j.val]'hj = (allCoeffs qs)[j.val]'j.isLt := by
            simp only [allCoeffs, List.flatMap_cons]
            rw [List.getElem_append_right (by simp)]
            simp [allCoeffs]
          have h1' : ρ (off + (p.length + j.val)) =
              coefficientValue ((allCoeffs (p :: qs))[p.length + j.val]'hj) := by
            simpa using h1
          rw [add_assoc]
          exact h1'.trans (congrArg coefficientValue helem)
  simpa [evalDNF_top] using hfl ps topDNF cOff hvalid
private lemma evalDNF_systemEqsAt_iff (n xOff cOff : ℕ) (ps : List PolynomialCode) (ρ : ℕ → ℝ)
    (hlen : ∀ p ∈ ps, ∀ term ∈ p, term.1.length = n)
    (hcoeff : ∀ j : Fin (allCoeffs ps).length, ρ (cOff + j.val) = coefficientValue ((allCoeffs ps)[j])) :
    evalDNF (systemEqsAt xOff cOff ps) ρ ↔
      ∀ p ∈ ps, evaluate p (fun i : Fin n => ρ (xOff + i.val)) = 0 := by
  unfold systemEqsAt
  have hfl : ∀ (qs : List PolynomialCode) (acc : DNF) (off : ℕ),
      (∀ q ∈ qs, ∀ term ∈ q, term.1.length = n) →
      (∀ j : Fin (allCoeffs qs).length, ρ (off + j.val) = coefficientValue ((allCoeffs qs)[j])) →
      (evalDNF (qs.foldl (fun (a : DNF × ℕ) p =>
          (andDNF a.1 (eq0DNF (polyTermsDNF xOff a.2 p)), a.2 + p.length)) (acc, off)).1 ρ ↔
        evalDNF acc ρ ∧ ∀ q ∈ qs, evaluate q (fun i : Fin n => ρ (xOff + i.val)) = 0) := by
    intro qs
    induction qs with
    | nil => intro acc off _ _; simp
    | cons p qs ih =>
      intro acc off hl hc
      have hlp : ∀ term ∈ p, term.1.length = n := hl p (List.mem_cons_self ..)
      have hlqs : ∀ q ∈ qs, ∀ term ∈ q, term.1.length = n :=
        fun q hq => hl q (List.mem_cons_of_mem p hq)
      have hcp : ∀ j : Fin p.length, ρ (off + j.val) = coefficientValue (p[j].2) := by
        intro j
        have hj : j.val < (allCoeffs (p :: qs)).length := by
          simp only [allCoeffs, List.flatMap_cons, List.length_append, List.length_map]; omega
        have h1 := hc ⟨j.val, hj⟩
        have helem : (allCoeffs (p :: qs))[j.val]'hj = p[j.val].2 := by
          simp only [allCoeffs, List.flatMap_cons]
          rw [List.getElem_append_left (by simp)]
          simp
        have h1' : ρ (off + j.val) = coefficientValue ((allCoeffs (p :: qs))[j.val]'hj) := h1
        exact h1'.trans (congrArg coefficientValue helem)
      have hcqs : ∀ j : Fin (allCoeffs qs).length,
          ρ (off + p.length + j.val) = coefficientValue ((allCoeffs qs)[j]) := by
        intro j
        have hj : p.length + j.val < (allCoeffs (p :: qs)).length := by
          have := j.isLt
          simp only [allCoeffs, List.flatMap_cons, List.length_append, List.length_map]
          change p.length + j.val < p.length + (allCoeffs qs).length
          omega
        have h1 := hc ⟨p.length + j.val, hj⟩
        have helem : (allCoeffs (p :: qs))[p.length + j.val]'hj = (allCoeffs qs)[j.val]'j.isLt := by
          simp only [allCoeffs, List.flatMap_cons]
          rw [List.getElem_append_right (by simp)]
          simp [allCoeffs]
        have h1' : ρ (off + (p.length + j.val)) =
            coefficientValue ((allCoeffs (p :: qs))[p.length + j.val]'hj) := h1
        rw [add_assoc]
        exact h1'.trans (congrArg coefficientValue helem)
      simp only [List.foldl_cons]
      rw [ih _ _ hlqs hcqs, evalDNF_and, evalDNF_eq0]
      have hpeq : evalM (polyTermsDNF xOff off p) ρ =
          evaluate p (fun i : Fin n => ρ (xOff + i.val)) := by
        unfold polyTermsDNF evaluate
        rw [evalM_sumM, List.map_map]
        congr 1
        refine List.ext_getElem (by simp) fun j hj _ => ?_
        have hjp : j < p.length := by simpa using hj
        simp only [List.getElem_map, List.getElem_range, Function.comp_apply, evalM_mul,
          evalM_var, evalM_prodPowM]
        rw [List.getD_eq_getElem _ _ hjp, hcp ⟨j, hjp⟩]
        congr 1
        have htlen : p[j].1.length = n := hlp p[j] (List.getElem_mem hjp)
        have hcast := Fin.prod_congr' (fun i : Fin p[j].1.length => ρ (xOff + i.val) ^ p[j].1.getD i.val 0) htlen.symm
        rw [← hcast]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [List.getD_eq_getElem?_getD]
      rw [hpeq]
      simp only [List.mem_cons, forall_eq_or_imp, and_assoc]
  simpa [evalDNF_top] using hfl ps topDNF cOff hlen hcoeff
/- Flag formulas parameterized by arbitrary `MPoly` arrays for `v` and `c` -/
private def flagBodyDNF (n k cOff TVar xOff tOff : ℕ) (ps : List PolynomialCode)
    (vM : List (List MPoly)) (cM : List MPoly) (dScale : MPoly) : DNF :=
  let eqs := systemEqsAt xOff cOff ps
  let approxSum := sumM ((List.range n).map fun l =>
    let diff := subM (subM (mulM dScale (varM (xOff + l))) (cM.getD l zeroM))
      (sumM ((List.range k).map fun i => mulM (varM (tOff + i)) ((vM.getD i []).getD l zeroM)))
    mulM diff diff)
  let approxDNF := lt0DNF (subM (mulM approxSum (mulM (varM TVar) (varM TVar)))
    (mulM dScale dScale))
  let tGtDNF := allAndDNF ((List.range k).map fun i =>
    lt0DNF (subM (varM TVar) (varM (tOff + i))))
  let tGapDNF := allAndDNF ((List.range k).map fun i =>
    if i + 1 < k then
      lt0DNF (subM (mulM (varM TVar) (varM (tOff + (i + 1)))) (varM (tOff + i)))
    else topDNF)
  andDNF eqs (andDNF approxDNF (andDNF tGtDNF tGapDNF))
private def flagQuantDNF (n k cOff TVar xOff tOff : ℕ) (ps : List PolynomialCode)
    (vM : List (List MPoly)) (cM : List MPoly) (dScale : MPoly) : DNF :=
  let body := flagBodyDNF n k cOff TVar xOff tOff ps vM cM dScale
  let orthoDNF := allAndDNF ((List.range k).map fun i =>
    allAndDNF ((List.range k).map fun j =>
      let dot := sumM ((List.range n).map fun l =>
        mulM ((vM.getD i []).getD l zeroM) ((vM.getD j []).getD l zeroM))
      eq0DNF (subM dot (if i = j then mulM dScale dScale else zeroM))))
  let perpDNF := allAndDNF ((List.range k).map fun i =>
    let dot := sumM ((List.range n).map fun l =>
      mulM ((vM.getD i []).getD l zeroM) (cM.getD l zeroM))
    eq0DNF dot)
  let inner := existsRangeDNF xOff n (existsRangeDNF tOff k body)
  let forallT := forallRangeDNF TVar 1 (impDNF (lt0DNF (subM oneM (varM TVar))) inner)
  andDNF orthoDNF (andDNF perpDNF forallT)
-- Primrec for flagBodyDNF and flagQuantDNF (balanced pair tree avoids deep whnf unfolding)
private abbrev FlagArgs :=
  ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (List PolynomialCode × (List (List MPoly) × (List MPoly × MPoly))))
private abbrev FlagArgsFlat :=
  ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List PolynomialCode × List (List MPoly) × List MPoly × MPoly
private def packFlag (a : FlagArgsFlat) : FlagArgs :=
  (((a.1, a.2.1), (a.2.2.1, a.2.2.2.1)),
   ((a.2.2.2.2.1, a.2.2.2.2.2.1),
    (a.2.2.2.2.2.2.1, (a.2.2.2.2.2.2.2.1, (a.2.2.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.2.2)))))
private lemma primrec_packFlag : Primrec packFlag := by
  unfold packFlag
  refine Primrec.pair
    (Primrec.pair (Primrec.pair fst (fst.comp snd))
      (Primrec.pair (fst.comp (snd.comp snd))
        (fst.comp (snd.comp (snd.comp snd))))) ?_
  have r4 : Primrec fun a : FlagArgsFlat => a.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp snd))
  have r6 : Primrec fun a : FlagArgsFlat => a.2.2.2.2.2.2 :=
    snd.comp (snd.comp r4)
  exact Primrec.pair
    (Primrec.pair (fst.comp r4) (fst.comp (snd.comp r4)))
    (Primrec.pair (fst.comp r6) (snd.comp r6))
private lemma primrec_flagBodyDNF_aux :
    Primrec fun a : FlagArgs =>
      flagBodyDNF a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2.1.1 a.2.1.2
        a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 := by
  have hn : Primrec fun a : FlagArgs => a.1.1.1 := fst.comp (fst.comp fst)
  have hk : Primrec fun a : FlagArgs => a.1.1.2 := snd.comp (fst.comp fst)
  have hcOff : Primrec fun a : FlagArgs => a.1.2.1 := fst.comp (snd.comp fst)
  have hTVar : Primrec fun a : FlagArgs => a.1.2.2 := snd.comp (snd.comp fst)
  have hxOff : Primrec fun a : FlagArgs => a.2.1.1 := fst.comp (fst.comp snd)
  have htOff : Primrec fun a : FlagArgs => a.2.1.2 := snd.comp (fst.comp snd)
  have hps : Primrec fun a : FlagArgs => a.2.2.1 := fst.comp (snd.comp snd)
  have hvc : Primrec fun a : FlagArgs => a.2.2.2 := snd.comp (snd.comp snd)
  have hvM : Primrec fun a : FlagArgs => a.2.2.2.1 := fst.comp hvc
  have hcM : Primrec fun a : FlagArgs => a.2.2.2.2.1 := fst.comp (snd.comp hvc)
  have hdS : Primrec fun a : FlagArgs => a.2.2.2.2.2 := snd.comp (snd.comp hvc)
  have heqs := primrec_systemEqsAt.comp (Primrec.pair hxOff (Primrec.pair hcOff hps))
  have hinnerSum : Primrec₂ fun (a : FlagArgs) (l : ℕ) =>
      sumM ((List.range a.1.1.2).map fun i =>
        mulM (varM (a.2.1.2 + i)) ((a.2.2.2.1.getD i []).getD l zeroM)) :=
    (primrec_sumM.comp (Primrec.list_map
      (Primrec.list_range.comp (hk.comp fst))
      (Primrec.to₂ (primrec_mulM.comp
        (primrec_varM.comp (Primrec.nat_add.comp (htOff.comp (fst.comp fst)) snd))
        ((Primrec.list_getD zeroM).comp
          ((Primrec.list_getD []).comp (hvM.comp (fst.comp fst)) snd)
          (snd.comp fst)))))).to₂
  have hdiff : Primrec₂ fun (a : FlagArgs) (l : ℕ) =>
      subM (subM (mulM a.2.2.2.2.2 (varM (a.2.1.1 + l))) (a.2.2.2.2.1.getD l zeroM))
        (sumM ((List.range a.1.1.2).map fun i =>
          mulM (varM (a.2.1.2 + i)) ((a.2.2.2.1.getD i []).getD l zeroM))) :=
    (primrec_subM.comp
      (primrec_subM.comp
        (primrec_mulM.comp (hdS.comp fst)
          (primrec_varM.comp (Primrec.nat_add.comp (hxOff.comp fst) snd)))
        ((Primrec.list_getD zeroM).comp (hcM.comp fst) snd))
      hinnerSum).to₂
  have happroxSum := primrec_sumM.comp (Primrec.list_map
    (Primrec.list_range.comp hn) (Primrec.to₂ (primrec_mulM.comp hdiff hdiff)))
  have happrox := primrec_lt0DNF.comp (primrec_subM.comp
    (primrec_mulM.comp happroxSum (primrec_mulM.comp (primrec_varM.comp hTVar) (primrec_varM.comp hTVar)))
    (primrec_mulM.comp hdS hdS))
  have htGt := primrec_allAndDNF.comp (Primrec.list_map
    (Primrec.list_range.comp hk)
    (Primrec.to₂ (primrec_lt0DNF.comp (primrec_subM.comp
      (primrec_varM.comp (hTVar.comp fst))
      (primrec_varM.comp (Primrec.nat_add.comp (htOff.comp fst) snd))))))
  have htGap := primrec_allAndDNF.comp (Primrec.list_map
    (Primrec.list_range.comp hk)
    (Primrec.to₂ (Primrec.ite
      (Primrec.nat_lt.comp (Primrec.nat_add.comp snd (const 1)) (hk.comp fst))
      (primrec_lt0DNF.comp (primrec_subM.comp
        (primrec_mulM.comp
          (primrec_varM.comp (hTVar.comp fst))
          (primrec_varM.comp (Primrec.nat_add.comp (htOff.comp fst)
            (Primrec.nat_add.comp snd (const 1)))))
        (primrec_varM.comp (Primrec.nat_add.comp (htOff.comp fst) snd))))
      (const topDNF))))
  exact primrec_andDNF.comp heqs (primrec_andDNF.comp happrox (primrec_andDNF.comp htGt htGap))
private lemma primrec_flagQuantDNF_aux :
    Primrec fun a : FlagArgs =>
      flagQuantDNF a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2.1.1 a.2.1.2
        a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 := by
  have hn : Primrec fun a : FlagArgs => a.1.1.1 := fst.comp (fst.comp fst)
  have hk : Primrec fun a : FlagArgs => a.1.1.2 := snd.comp (fst.comp fst)
  have hTVar : Primrec fun a : FlagArgs => a.1.2.2 := snd.comp (snd.comp fst)
  have hxOff : Primrec fun a : FlagArgs => a.2.1.1 := fst.comp (fst.comp snd)
  have htOff : Primrec fun a : FlagArgs => a.2.1.2 := snd.comp (fst.comp snd)
  have hvc : Primrec fun a : FlagArgs => a.2.2.2 := snd.comp (snd.comp snd)
  have hvM : Primrec fun a : FlagArgs => a.2.2.2.1 := fst.comp hvc
  have hcM : Primrec fun a : FlagArgs => a.2.2.2.2.1 := fst.comp (snd.comp hvc)
  have hdS : Primrec fun a : FlagArgs => a.2.2.2.2.2 := snd.comp (snd.comp hvc)
  have hdotVV : Primrec₂ fun (p : FlagArgs × ℕ) (j : ℕ) =>
      sumM ((List.range p.1.1.1.1).map fun l =>
        mulM ((p.1.2.2.2.1.getD p.2 []).getD l zeroM)
             ((p.1.2.2.2.1.getD j []).getD l zeroM)) :=
    (primrec_sumM.comp (Primrec.list_map
      (Primrec.list_range.comp (hn.comp (fst.comp fst)))
      (Primrec.to₂ (primrec_mulM.comp
        ((Primrec.list_getD zeroM).comp
          ((Primrec.list_getD []).comp (hvM.comp (fst.comp (fst.comp fst)))
            (snd.comp (fst.comp fst)))
          snd)
        ((Primrec.list_getD zeroM).comp
          ((Primrec.list_getD []).comp (hvM.comp (fst.comp (fst.comp fst)))
            (snd.comp fst))
          snd))))).to₂
  have hortho := primrec_allAndDNF.comp (Primrec.list_map (Primrec.list_range.comp hk)
    (Primrec.to₂ (primrec_allAndDNF.comp (Primrec.list_map
      (Primrec.list_range.comp (hk.comp fst))
      (Primrec.to₂ (primrec_eq0DNF.comp (primrec_subM.comp hdotVV
        (Primrec.ite
          (Primrec.eq.comp (snd.comp fst) snd)
          (primrec_mulM.comp (hdS.comp (fst.comp fst))
            (hdS.comp (fst.comp fst)))
          (const zeroM)))))))))
  have hperp := primrec_allAndDNF.comp (Primrec.list_map (Primrec.list_range.comp hk)
    (Primrec.to₂ (primrec_eq0DNF.comp (primrec_sumM.comp (Primrec.list_map
      (Primrec.list_range.comp (hn.comp fst))
      (Primrec.to₂ (primrec_mulM.comp
        ((Primrec.list_getD zeroM).comp
          ((Primrec.list_getD []).comp (hvM.comp (fst.comp fst))
            (snd.comp fst))
          snd)
        ((Primrec.list_getD zeroM).comp (hcM.comp (fst.comp fst))
          snd))))))))
  have hinner := primrec_existsRangeDNF.comp (Primrec.pair hxOff (Primrec.pair hn
    (primrec_existsRangeDNF.comp (Primrec.pair htOff (Primrec.pair hk primrec_flagBodyDNF_aux)))))
  have hforallT := primrec_forallRangeDNF.comp (Primrec.pair hTVar (Primrec.pair (const 1)
    (primrec_impDNF.comp
      (primrec_lt0DNF.comp (primrec_subM.comp (const oneM) (primrec_varM.comp hTVar)))
      hinner)))
  exact primrec_andDNF.comp hortho (primrec_andDNF.comp hperp hforallT)
private lemma primrec_flagQuantDNF :
    Primrec fun a : FlagArgsFlat =>
      flagQuantDNF a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1
        a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.2 :=
  (primrec_flagQuantDNF_aux.comp primrec_packFlag).of_eq fun _ => rfl
/- Variable-bound invariance for `MPoly` and `DNF` -/
private def VarsLtM (k : ℕ) (p : MPoly) : Prop :=
  ∀ t ∈ p, ∀ i : ℕ, k ≤ i → t.1.getD i 0 = 0
private def VarsLtDNF (k : ℕ) (d : DNF) : Prop :=
  ∀ c ∈ d, ∀ l ∈ c, VarsLtM k l.1
private lemma evalM_congr_lt {k : ℕ} {p : MPoly} (hp : VarsLtM k p) {ρ₁ ρ₂ : ℕ → ℝ}
    (h : ∀ i < k, ρ₁ i = ρ₂ i) : evalM p ρ₁ = evalM p ρ₂ := by
  unfold evalM
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have hmon : evalMon t.1 ρ₁ = evalMon t.1 ρ₂ := by
    unfold evalMon
    congr 1
    funext i
    by_cases hik : i < k
    · rw [h i hik]
    · rw [hp t ht i (by omega), pow_zero, pow_zero]
  exact congrArg (evalZ t.2 * ·) hmon
private lemma evalDNF_congr_lt {k : ℕ} {d : DNF} (hd : VarsLtDNF k d) {ρ₁ ρ₂ : ℕ → ℝ}
    (h : ∀ i < k, ρ₁ i = ρ₂ i) : evalDNF d ρ₁ ↔ evalDNF d ρ₂ := by
  unfold evalDNF evalClause evalLit
  refine exists_congr fun c => and_congr_right fun hc => forall₂_congr fun l hl => ?_
  rw [evalM_congr_lt (hd c hc l hl) h]
private lemma varsLtM_zero (k : ℕ) : VarsLtM k zeroM := fun _ h => by simp [zeroM] at h
private lemma varsLtM_one (k : ℕ) : VarsLtM k oneM := by
  intro t ht i _; simp [oneM] at ht; subst ht; simp
private lemma varsLtM_constNat (k m : ℕ) : VarsLtM k (constNatM m) := by
  intro t ht i _; simp [constNatM] at ht; subst ht; simp
private lemma varsLtM_constIP (k : ℕ) (c : IntPair) : VarsLtM k (constIPM c) := by
  intro t ht i _; simp [constIPM] at ht; subst ht; simp
private lemma varsLtM_var {k v : ℕ} (hv : v < k) : VarsLtM k (varM v) := by
  intro t ht i hi
  simp only [varM, List.mem_singleton] at ht
  subst ht
  simp only [List.getD_eq_getElem?_getD]
  have hne : v ≠ i := by omega
  by_cases hlt : i < v + 1
  · simp [List.getElem?_map, List.getElem?_range hlt, hne.symm]
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl
private lemma varsLtM_add {k : ℕ} {p q : MPoly} (hp : VarsLtM k p) (hq : VarsLtM k q) :
    VarsLtM k (addM p q) := fun t ht => (List.mem_append.mp ht).elim (hp t) (hq t)
private lemma varsLtM_neg {k : ℕ} {p : MPoly} (hp : VarsLtM k p) : VarsLtM k (negM p) := by
  intro t ht i hi
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact hp s hs i hi
private lemma varsLtM_sub {k : ℕ} {p q : MPoly} (hp : VarsLtM k p) (hq : VarsLtM k q) :
    VarsLtM k (subM p q) := varsLtM_add hp (varsLtM_neg hq)
private lemma varsLtM_mul {k : ℕ} {p q : MPoly} (hp : VarsLtM k p) (hq : VarsLtM k q) :
    VarsLtM k (mulM p q) := by
  intro t ht i hi
  simp only [mulM, List.mem_flatMap, List.mem_map] at ht
  rcases ht with ⟨a, ha, b, hb, rfl⟩
  have ha0 := hp a ha i hi
  have hb0 := hq b hb i hi
  have : ∀ (e₁ e₂ : List ℕ), e₁.getD i 0 = 0 → e₂.getD i 0 = 0 → (addExps e₁ e₂).getD i 0 = 0 := by
    intro e₁ e₂ h1 h2
    unfold addExps
    by_cases hlt : i < max e₁.length e₂.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
      simp only [List.getElem_map, List.getElem_range]
      rw [h1, h2, add_zero]
    · rw [List.getD_eq_default _ _ (by simp; omega)]
  exact this a.1 b.1 ha0 hb0
private lemma varsLtM_hornerIP {k v : ℕ} (hv : v < k) (cs : List IntPair) :
    VarsLtM k (hornerIP v cs) := by
  unfold hornerIP
  induction cs with
  | nil => exact varsLtM_zero k
  | cons c cs ih => exact varsLtM_add (varsLtM_constIP k c) (varsLtM_mul (varsLtM_var hv) ih)
private lemma varsLtM_sumM {k : ℕ} {ps : List MPoly} (hps : ∀ p ∈ ps, VarsLtM k p) :
    VarsLtM k (sumM ps) := by
  unfold sumM
  have hfl : ∀ (l : List MPoly) (acc : MPoly),
      VarsLtM k acc → (∀ p ∈ l, VarsLtM k p) → VarsLtM k (l.foldl addM acc) := by
    intro l
    induction l with
    | nil => intro acc ha _; exact ha
    | cons p ps ih =>
      intro acc ha hps
      exact ih _ (varsLtM_add ha (hps p (List.mem_cons_self ..)))
        (fun q hq => hps q (List.mem_cons_of_mem p hq))
  exact hfl ps zeroM (varsLtM_zero k) hps
private lemma varsLtM_powM {k : ℕ} {p : MPoly} (hp : VarsLtM k p) (m : ℕ) :
    VarsLtM k (powM p m) := by
  induction m with
  | zero => exact varsLtM_one k
  | succ m ih => exact varsLtM_mul ih hp
private lemma varsLtM_prodPowM {k offset : ℕ} {exps : List ℕ}
    (h : offset + exps.length ≤ k) : VarsLtM k (prodPowM offset exps) := by
  unfold prodPowM
  have hfl : ∀ (l : List ℕ) (acc : MPoly),
      VarsLtM k acc → (∀ i ∈ l, offset + i < k) →
      VarsLtM k (l.foldl (fun a i => mulM a (powM (varM (offset + i)) (exps.getD i 0))) acc) := by
    intro l
    induction l with
    | nil => intro acc ha _; exact ha
    | cons i is ih =>
      intro acc ha his
      exact ih _ (varsLtM_mul ha (varsLtM_powM (varsLtM_var (his i (List.mem_cons_self ..))) _))
        (fun j hj => his j (List.mem_cons_of_mem i hj))
  exact hfl _ oneM (varsLtM_one k) fun i hi => by
    have := List.mem_range.mp hi; omega
private lemma varsLtM_polyTermsDNF {k n xOff cOff : ℕ} {p : PolynomialCode}
    (hx : xOff + n ≤ k) (hc : cOff + p.length ≤ k)
    (hl : ∀ term ∈ p, term.1.length = n) :
    VarsLtM k (polyTermsDNF xOff cOff p) := by
  refine varsLtM_sumM fun q hq => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  have hjp : j < p.length := List.mem_range.mp hj
  rw [List.getD_eq_getElem _ _ hjp]
  exact varsLtM_mul (varsLtM_var (by omega))
    (varsLtM_prodPowM (by rw [hl p[j] (List.getElem_mem hjp)]; exact hx))
private lemma varsLtDNF_top (k : ℕ) : VarsLtDNF k topDNF := fun _ hc _ hl => by
  simp [topDNF] at hc; subst hc; simp at hl
private lemma varsLtDNF_eq0 {k : ℕ} {p : MPoly} (hp : VarsLtM k p) : VarsLtDNF k (eq0DNF p) := by
  intro c hc l hl; simp [eq0DNF] at hc; subst hc; simp at hl; subst hl; exact hp
private lemma varsLtDNF_lt0 {k : ℕ} {p : MPoly} (hp : VarsLtM k p) : VarsLtDNF k (lt0DNF p) := by
  intro c hc l hl; simp [lt0DNF] at hc; subst hc; simp at hl; subst hl; exact hp
private lemma varsLtDNF_and {k : ℕ} {d₁ d₂ : DNF} (h₁ : VarsLtDNF k d₁) (h₂ : VarsLtDNF k d₂) :
    VarsLtDNF k (andDNF d₁ d₂) := by
  intro c hc l hl
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := by simpa [andDNF, List.mem_flatMap, List.mem_map] using hc
  exact (List.mem_append.mp hl).elim (h₁ c₁ hc₁ l) (h₂ c₂ hc₂ l)
private lemma varsLtDNF_allAnd {k : ℕ} {ds : List DNF} (hds : ∀ d ∈ ds, VarsLtDNF k d) :
    VarsLtDNF k (allAndDNF ds) := by
  unfold allAndDNF
  have hfl : ∀ (l : List DNF) (acc : DNF),
      VarsLtDNF k acc → (∀ d ∈ l, VarsLtDNF k d) → VarsLtDNF k (l.foldl andDNF acc) := by
    intro l
    induction l with
    | nil => intro acc ha _; exact ha
    | cons d ds ih =>
      intro acc ha hds
      exact ih _ (varsLtDNF_and ha (hds d (List.mem_cons_self ..)))
        (fun e he => hds e (List.mem_cons_of_mem d he))
  exact hfl ds topDNF (varsLtDNF_top k) hds
private lemma varsLtDNF_systemEqsAt {k n xOff cOff : ℕ} {ps : List PolynomialCode}
    (hx : xOff + n ≤ k) (hc : cOff + countTerms ps ≤ k)
    (hl : ∀ p ∈ ps, ∀ term ∈ p, term.1.length = n) :
    VarsLtDNF k (systemEqsAt xOff cOff ps) := by
  unfold systemEqsAt
  have hfl : ∀ (qs : List PolynomialCode) (acc : DNF) (off : ℕ),
      VarsLtDNF k acc → off + countTerms qs ≤ k →
      (∀ q ∈ qs, ∀ term ∈ q, term.1.length = n) →
      VarsLtDNF k (qs.foldl (fun (a : DNF × ℕ) p =>
        (andDNF a.1 (eq0DNF (polyTermsDNF xOff a.2 p)), a.2 + p.length)) (acc, off)).1 := by
    intro qs
    induction qs with
    | nil => intro acc off ha _ _; exact ha
    | cons p qs ih =>
      intro acc off ha hck hlq
      rw [countTerms_cons] at hck
      exact ih _ _ (varsLtDNF_and ha (varsLtDNF_eq0
        (varsLtM_polyTermsDNF hx (by omega) (hlq p (List.mem_cons_self ..)))))
        (by omega) (fun q hq => hlq q (List.mem_cons_of_mem p hq))
  exact hfl ps topDNF cOff (varsLtDNF_top k) hc hl
private lemma evalDNF_flagQuantDNF_iff
    (n k cOff TVar xOff tOff : ℕ) (ps : List PolynomialCode)
    (vM : List (List MPoly)) (cM : List MPoly) (dScale : MPoly) (ρ : ℕ → ℝ)
    (hdPos : 0 < evalM dScale ρ)
    (hdisj_c : cOff + countTerms ps ≤ TVar)
    (hdisj_Tx : TVar + 1 ≤ xOff)
    (hdisj_xt : xOff + n ≤ tOff)
    (hv_lt : ∀ i < k, ∀ l < n, VarsLtM TVar ((vM.getD i []).getD l zeroM))
    (hc_lt : ∀ l < n, VarsLtM TVar (cM.getD l zeroM))
    (hd_lt : VarsLtM TVar dScale)
    (hlen : ∀ p ∈ ps, ∀ term ∈ p, term.1.length = n)
    (hcoeff : ∀ j : Fin (allCoeffs ps).length, ρ (cOff + j.val) = coefficientValue ((allCoeffs ps)[j])) :
    let v : Fin k → Fin n → ℝ := fun i l => evalM ((vM.getD i.val []).getD l.val zeroM) ρ / evalM dScale ρ
    let c : Fin n → ℝ := fun l => evalM (cM.getD l.val zeroM) ρ / evalM dScale ρ
    evalDNF (flagQuantDNF n k cOff TVar xOff tOff ps vM cM dScale) ρ ↔
      (∀ i j, (∑ l, v i l * v j l) = if i = j then 1 else 0) ∧
      (∀ i, ∑ l, v i l * c l = 0) ∧
      (∀ T : ℝ, 1 < T →
        ∃ (x : Fin n → ℝ) (t : Fin k → ℝ),
          (∀ p ∈ ps, evaluate p x = 0) ∧
          (∑ l, (x l - c l - ∑ i, t i * v i l) ^ 2) < (1 / T) ^ 2 ∧
          (∀ i, T < t i) ∧
          ∀ i j, i.val + 1 = j.val → T * t j < t i) := by
  set D : ℝ := evalM dScale ρ
  have hDne : D ≠ 0 := ne_of_gt hdPos
  have hD2pos : 0 < D ^ 2 := by positivity
  intro v c
  unfold flagQuantDNF
  simp only [evalDNF_and, evalDNF_allAndDNF, evalDNF_eq0, evalDNF_forallRangeDNF,
    evalDNF_existsRangeDNF, evalDNF_imp, evalDNF_lt0, evalM_sub, evalM_mul, evalM_one,
    evalM_var, evalM_sumM, List.mem_map, List.mem_range]
  refine and_congr ?_ (and_congr ?_ ?_)
  · -- orthonormality
    constructor
    · intro h i j
      have hi' := h _ ⟨i.val, i.isLt, rfl⟩
      rw [evalDNF_allAndDNF] at hi'
      have hij := hi' _ (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)
      simp only [evalDNF_eq0, evalM_sub, evalM_sumM, List.map_map] at hij
      have hfun : ((fun p => evalM p ρ) ∘ fun l =>
          mulM ((vM.getD i.val []).getD l zeroM) ((vM.getD j.val []).getD l zeroM)) =
        (fun l => evalM ((vM.getD i.val []).getD l zeroM) ρ * evalM ((vM.getD j.val []).getD l zeroM) ρ) :=
        funext fun _ => evalM_mul _ _ ρ
      rw [hfun] at hij
      rw [list_range_sum_eq] at hij
      have hdot : (∑ l : Fin n, v i l * v j l) =
          (∑ l : Fin n, evalM ((vM.getD i.val []).getD l.val zeroM) ρ *
            evalM ((vM.getD j.val []).getD l.val zeroM) ρ) / D ^ 2 := by
        simp only [v, div_mul_div_comm, ← Finset.sum_div, sq]
      rw [hdot]
      by_cases heq : i = j
      · subst heq
        simp only [↓reduceIte, evalM_mul] at hij ⊢
        rw [sub_eq_zero] at hij; rw [hij, ← sq]; exact div_self (ne_of_gt hD2pos)
      · have hne : i.val ≠ j.val := fun hv => heq (Fin.ext hv)
        simp only [heq, hne, ↓reduceIte, evalM_zero, sub_zero] at hij ⊢
        rw [hij, zero_div]
    · intro h d₁ hd₁
      obtain ⟨i, hi, rfl⟩ := hd₁
      rw [evalDNF_allAndDNF]
      intro d₂ hd₂
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd₂
      have hj' : j < k := List.mem_range.mp hj
      have hij := h ⟨i, hi⟩ ⟨j, hj'⟩
      simp only [evalDNF_eq0, evalM_sub, evalM_sumM, List.map_map]
      have hfun : ((fun p => evalM p ρ) ∘ fun l =>
          mulM ((vM.getD i []).getD l zeroM) ((vM.getD j []).getD l zeroM)) =
        (fun l => evalM ((vM.getD i []).getD l zeroM) ρ * evalM ((vM.getD j []).getD l zeroM) ρ) :=
        funext fun _ => evalM_mul _ _ ρ
      rw [hfun]
      rw [list_range_sum_eq]
      have hdot : (∑ l : Fin n, evalM ((vM.getD i []).getD l.val zeroM) ρ *
            evalM ((vM.getD j []).getD l.val zeroM) ρ) =
          D ^ 2 * ∑ l : Fin n, v ⟨i, hi⟩ l * v ⟨j, hj'⟩ l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [v]; field_simp [hDne]
      rw [hdot, hij]
      by_cases heq : i = j
      · subst heq; simp only [↓reduceIte, evalM_mul, mul_one, sq]; ring
      · have hne : (⟨i, hi⟩ : Fin k) ≠ ⟨j, hj'⟩ := fun h => heq (congrArg Fin.val h)
        simp [heq, hne, evalM_zero]
  · -- orthogonality c ⊥ v
    constructor
    · intro h i
      have hi := h _ ⟨i.val, i.isLt, rfl⟩
      simp only [evalDNF_eq0, evalM_sumM, List.map_map] at hi
      have hfun : ((fun p => evalM p ρ) ∘ fun l =>
          mulM ((vM.getD i.val []).getD l zeroM) (cM.getD l zeroM)) =
        (fun l => evalM ((vM.getD i.val []).getD l zeroM) ρ * evalM (cM.getD l zeroM) ρ) :=
        funext fun _ => evalM_mul _ _ ρ
      rw [hfun] at hi
      rw [list_range_sum_eq] at hi
      have hdot : (∑ l : Fin n, v i l * c l) =
          (∑ l : Fin n, evalM ((vM.getD i.val []).getD l.val zeroM) ρ *
            evalM (cM.getD l.val zeroM) ρ) / D ^ 2 := by
        simp only [v, c, div_mul_div_comm, ← Finset.sum_div, sq]
      rw [hdot, hi, zero_div]
    · intro h d₁ hd₁
      obtain ⟨i, hi, rfl⟩ := hd₁
      have h0 := h ⟨i, hi⟩
      simp only [evalDNF_eq0, evalM_sumM, List.map_map]
      have hfun : ((fun p => evalM p ρ) ∘ fun l =>
          mulM ((vM.getD i []).getD l zeroM) (cM.getD l zeroM)) =
        (fun l => evalM ((vM.getD i []).getD l zeroM) ρ * evalM (cM.getD l zeroM) ρ) :=
        funext fun _ => evalM_mul _ _ ρ
      rw [hfun]
      rw [list_range_sum_eq]
      have hdot : (∑ l : Fin n, evalM ((vM.getD i []).getD l.val zeroM) ρ *
            evalM (cM.getD l.val zeroM) ρ) =
          D ^ 2 * ∑ l : Fin n, v ⟨i, hi⟩ l * c l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [v, c]; field_simp [hDne]
      rw [hdot, h0, mul_zero]
  · -- flag approximation
    have hbody_iff : ∀ (ρ' : ℕ → ℝ),
        (∀ m, m < TVar → ρ' m = ρ m) →
        (evalDNF (flagBodyDNF n k cOff TVar xOff tOff ps vM cM dScale) ρ' ↔
          let T := ρ' TVar
          let x : Fin n → ℝ := fun l => ρ' (xOff + l.val)
          let t : Fin k → ℝ := fun i => ρ' (tOff + i.val)
          (∀ p ∈ ps, evaluate p x = 0) ∧
          (∑ l, (x l - c l - ∑ i, t i * v i l) ^ 2) * T ^ 2 < 1 ∧
          (∀ i, T < t i) ∧
          ∀ i j, i.val + 1 = j.val → T * t j < t i) := by
      intro ρ' hagree
      have hv_eq : ∀ i < k, ∀ l < n, evalM ((vM.getD i []).getD l zeroM) ρ' =
          evalM ((vM.getD i []).getD l zeroM) ρ :=
        fun i hi l hl => evalM_congr_lt (hv_lt i hi l hl) hagree
      have hc_eq : ∀ l < n, evalM (cM.getD l zeroM) ρ' = evalM (cM.getD l zeroM) ρ :=
        fun l hl => evalM_congr_lt (hc_lt l hl) hagree
      have hd_eq : evalM dScale ρ' = D := evalM_congr_lt hd_lt hagree
      have hcoeff' : ∀ j : Fin (allCoeffs ps).length,
          ρ' (cOff + j.val) = coefficientValue ((allCoeffs ps)[j]) := by
        intro j
        have hlt : cOff + j.val < TVar := by
          have hj : j.val < countTerms ps := j.isLt.trans_eq (length_allCoeffs ps)
          omega
        rw [hagree _ hlt]
        exact hcoeff j
      unfold flagBodyDNF
      simp only [evalDNF_and, evalDNF_lt0, evalDNF_allAndDNF, evalM_sub, evalM_mul,
        evalM_var, evalM_sumM, hd_eq, List.mem_map, List.mem_range]
      refine and_congr (evalDNF_systemEqsAt_iff n xOff cOff ps ρ' hlen hcoeff')
        (and_congr ?_ (and_congr ?_ ?_))
      · -- approx bound
        have hsum_eq :
            ((List.range n).map fun l =>
              evalM (mulM
                (subM (subM (mulM dScale (varM (xOff + l))) (cM.getD l zeroM))
                  (sumM ((List.range k).map fun i => mulM (varM (tOff + i)) ((vM.getD i []).getD l zeroM))))
                (subM (subM (mulM dScale (varM (xOff + l))) (cM.getD l zeroM))
                  (sumM ((List.range k).map fun i => mulM (varM (tOff + i)) ((vM.getD i []).getD l zeroM))))) ρ').sum =
            D ^ 2 * ∑ l : Fin n,
              (ρ' (xOff + l.val) - c l - ∑ i : Fin k, ρ' (tOff + i.val) * v i l) ^ 2 := by
          have hmap : ((List.range n).map fun l =>
              evalM (mulM
                (subM (subM (mulM dScale (varM (xOff + l))) (cM.getD l zeroM))
                  (sumM ((List.range k).map fun i => mulM (varM (tOff + i)) ((vM.getD i []).getD l zeroM))))
                (subM (subM (mulM dScale (varM (xOff + l))) (cM.getD l zeroM))
                  (sumM ((List.range k).map fun i => mulM (varM (tOff + i)) ((vM.getD i []).getD l zeroM))))) ρ') =
            ((List.range n).map fun l =>
              D ^ 2 * (ρ' (xOff + l) - evalM (cM.getD l zeroM) ρ / D -
                ∑ i : Fin k, ρ' (tOff + i.val) *
                  (evalM ((vM.getD i.val []).getD l zeroM) ρ / D)) ^ 2) := by
            refine List.map_congr_left fun l hl => ?_
            have hln : l < n := List.mem_range.mp hl
            have hinner : ((List.range k).map fun x =>
                evalM (mulM (varM (tOff + x)) ((vM.getD x []).getD l zeroM)) ρ').sum =
                D * ∑ i : Fin k, ρ' (tOff + i.val) *
                  (evalM ((vM.getD i.val []).getD l zeroM) ρ / D) := by
              have hmap_in : ((List.range k).map fun x =>
                  evalM (mulM (varM (tOff + x)) ((vM.getD x []).getD l zeroM)) ρ') =
                ((List.range k).map fun x =>
                  ρ' (tOff + x) * evalM ((vM.getD x []).getD l zeroM) ρ') :=
                List.map_congr_left fun x _ => by simp [evalM_mul, evalM_var]
              rw [hmap_in, list_range_sum_eq k _, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hv_eq i.val i.isLt l hln, mul_left_comm, mul_div_cancel₀ _ hDne]
            rw [evalM_mul, evalM_sub, evalM_sub, evalM_mul, hd_eq, evalM_var, hc_eq l hln, evalM_sumM, List.map_map]
            change (D * ρ' (xOff + l) - evalM (cM.getD l zeroM) ρ -
                ((List.range k).map fun x =>
                  evalM (mulM (varM (tOff + x)) ((vM.getD x []).getD l zeroM)) ρ').sum) *
              (D * ρ' (xOff + l) - evalM (cM.getD l zeroM) ρ -
                ((List.range k).map fun x =>
                  evalM (mulM (varM (tOff + x)) ((vM.getD x []).getD l zeroM)) ρ').sum) = _
            rw [hinner]
            have : (D * ρ' (xOff + l) - evalM (cM.getD l zeroM) ρ -
                D * ∑ i : Fin k, ρ' (tOff + i.val) *
                  (evalM ((vM.getD i.val []).getD l zeroM) ρ / D)) =
                D * (ρ' (xOff + l) - evalM (cM.getD l zeroM) ρ / D -
                  ∑ i : Fin k, ρ' (tOff + i.val) *
                    (evalM ((vM.getD i.val []).getD l zeroM) ρ / D)) := by
              field_simp [hDne]
            rw [this]; ring
          rw [hmap, list_range_sum_eq, ← Finset.mul_sum]
        rw [List.map_map]
        change ((List.range n).map (fun l =>
              evalM (mulM
                (subM (subM (mulM dScale (varM (xOff + l))) (cM.getD l zeroM))
                  (sumM ((List.range k).map fun i => mulM (varM (tOff + i)) ((vM.getD i []).getD l zeroM))))
                (subM (subM (mulM dScale (varM (xOff + l))) (cM.getD l zeroM))
                  (sumM ((List.range k).map fun i => mulM (varM (tOff + i)) ((vM.getD i []).getD l zeroM))))) ρ')).sum *
            (ρ' TVar * ρ' TVar) - D * D < 0 ↔ _
        rw [hsum_eq]
        constructor
        · intro h
          have h' : D ^ 2 * ((∑ l : Fin n, (ρ' (xOff + l.val) - c l -
              ∑ i : Fin k, ρ' (tOff + i.val) * v i l) ^ 2) * ρ' TVar ^ 2 - 1) < 0 := by
            nlinarith [h, sq (ρ' TVar), sq D]
          have := neg_of_mul_neg_right h' (le_of_lt hD2pos)
          linarith
        · intro h
          have h' : D ^ 2 * ((∑ l : Fin n, (ρ' (xOff + l.val) - c l -
              ∑ i : Fin k, ρ' (tOff + i.val) * v i l) ^ 2) * ρ' TVar ^ 2 - 1) < 0 :=
            mul_neg_of_pos_of_neg hD2pos (by linarith)
          nlinarith [h', sq (ρ' TVar), sq D]
      · -- T < t_i
        constructor
        · intro h i
          have hi := h _ ⟨i.val, i.isLt, rfl⟩
          simp only [evalDNF_lt0, evalM_sub, evalM_var] at hi
          linarith
        · intro h d₁ hd₁
          obtain ⟨i, hi, rfl⟩ := hd₁
          simp only [evalDNF_lt0, evalM_sub, evalM_var]
          linarith [h ⟨i, hi⟩]
      · -- T * t_j < t_i
        constructor
        · intro h i j hij
          have hi := h _ ⟨i.val, i.isLt, rfl⟩
          have hlt : i.val + 1 < k := by rw [hij]; exact j.isLt
          rw [if_pos hlt] at hi
          simp only [evalDNF_lt0, evalM_sub, evalM_mul, evalM_var] at hi
          have heq : j.val = i.val + 1 := hij.symm
          rw [heq]; linarith
        · intro h d₁ hd₁
          obtain ⟨i, hi, rfl⟩ := hd₁
          by_cases hlt : i + 1 < k
          · rw [if_pos hlt]
            simp only [evalDNF_lt0, evalM_sub, evalM_mul, evalM_var]
            linarith [h ⟨i, hi⟩ ⟨i + 1, hlt⟩ rfl]
          · rw [if_neg hlt]; exact (evalDNF_top _).mpr trivial
    constructor
    · intro h T hT
      have hTpos : 0 < T := by linarith
      obtain ⟨ρ₂, hρ₂, ρ₃, hρ₃, hb⟩ := h (Function.update ρ TVar T)
        (fun m hm => by
          rcases hm with hm | hm
          · exact Function.update_of_ne (by omega) _ _
          · exact Function.update_of_ne (by omega) _ _)
        (by simp; linarith)
      have hagree : ∀ m < TVar, ρ₃ m = ρ m := by
        intro m hm
        rw [hρ₃ m (by omega), hρ₂ m (by omega), Function.update_of_ne (by omega)]
      have hTVar : ρ₃ TVar = T := by
        rw [hρ₃ TVar (by omega), hρ₂ TVar (by omega), Function.update_self]
      rw [hbody_iff ρ₃ hagree, hTVar] at hb
      refine ⟨fun l => ρ₃ (xOff + l.val), fun i => ρ₃ (tOff + i.val), hb.1, ?_, hb.2.2.1, hb.2.2.2⟩
      have hT2 : 0 < T ^ 2 := by positivity
      have h1 : (∑ l, (ρ₃ (xOff + l.val) - c l - ∑ i, ρ₃ (tOff + i.val) * v i l) ^ 2) < 1 / T ^ 2 :=
        (lt_div_iff₀ hT2).mpr hb.2.1
      simpa [one_div, inv_pow] using h1
    · intro h ρ₁ hρ₁ hTlt
      have hT : 1 < ρ₁ TVar := by linarith
      have hTpos : 0 < ρ₁ TVar := by linarith
      obtain ⟨x, t, heqs, happr, htGt, htGap⟩ := h (ρ₁ TVar) hT
      let ρ₂ : ℕ → ℝ := fun m =>
        if hm : xOff ≤ m ∧ m < xOff + n then x ⟨m - xOff, by omega⟩ else ρ₁ m
      let ρ₃ : ℕ → ℝ := fun m =>
        if hm : tOff ≤ m ∧ m < tOff + k then t ⟨m - tOff, by omega⟩ else ρ₂ m
      refine ⟨ρ₂, fun m hm => by simp [ρ₂]; omega, ρ₃, fun m hm => by simp [ρ₃]; omega, ?_⟩
      have hagree : ∀ m < TVar, ρ₃ m = ρ m := by
        intro m hm
        have h1 : ρ₃ m = ρ₂ m := by simp [ρ₃]; omega
        have h2 : ρ₂ m = ρ₁ m := by simp [ρ₂]; omega
        rw [h1, h2, hρ₁ m (by omega)]
      have hTVar : ρ₃ TVar = ρ₁ TVar := by
        have h1 : ρ₃ TVar = ρ₂ TVar := by simp [ρ₃]; omega
        have h2 : ρ₂ TVar = ρ₁ TVar := by simp [ρ₂]; omega
        rw [h1, h2]
      have hx_eq : (fun l : Fin n => ρ₃ (xOff + l.val)) = x := funext fun l => by
        have h1 : ρ₃ (xOff + l.val) = ρ₂ (xOff + l.val) := by
          simp [ρ₃]; omega
        rw [h1]; simp [ρ₂, l.isLt]
      have ht_eq : (fun i : Fin k => ρ₃ (tOff + i.val)) = t := funext fun i => by
        simp [ρ₃, i.isLt]
      rw [hbody_iff ρ₃ hagree, hTVar, hx_eq, ht_eq]
      refine ⟨heqs, ?_, htGt, htGap⟩
      have hT2 : 0 < (ρ₁ TVar) ^ 2 := by positivity
      have h1 : (∑ l, (x l - c l - ∑ i, t i * v i l) ^ 2) < 1 / (ρ₁ TVar) ^ 2 := by
        simpa [one_div, inv_pow] using happr
      exact (lt_div_iff₀ hT2).mp h1
/- Witness checker `checkWitness` -/
private def getIP2 (U : List (List IntPair)) (a j : ℕ) : IntPair := (U.getD a []).getD j ipZero
private def getIP3 (V : List (List (List IntPair))) (i j t : ℕ) : IntPair :=
  ((V.getD i []).getD j []).getD t ipZero
private lemma primrec_getIP2 :
    Primrec fun x : List (List IntPair) × (ℕ × ℕ) => getIP2 x.1 x.2.1 x.2.2 :=
  (Primrec.list_getD ipZero).comp
    ((Primrec.list_getD []).comp fst (fst.comp snd))
    (snd.comp snd)
private lemma primrec_getIP3 :
    Primrec fun x : List (List (List IntPair)) × (ℕ × ℕ × ℕ) => getIP3 x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  (Primrec.list_getD ipZero).comp
    ((Primrec.list_getD []).comp
      ((Primrec.list_getD []).comp fst (fst.comp snd))
      (fst.comp (snd.comp snd)))
    (snd.comp (snd.comp snd))
private def annVRow (n : ℕ) (U : List (List IntPair)) (V : List (List (List IntPair)))
    (a i t : ℕ) : Bool :=
  ipEq (listSumIP ((List.range n).map fun j => ipMul (getIP2 U a j) (getIP3 V i j t))) ipZero
private lemma primrec_annVRow :
    Primrec fun x : (ℕ × List (List IntPair) × List (List (List IntPair))) × (ℕ × ℕ × ℕ) =>
      annVRow x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold annVRow
  let X := (ℕ × List (List IntPair) × List (List (List IntPair))) × (ℕ × ℕ × ℕ)
  have hN : Primrec fun x : X => x.1.1 := fst.comp fst
  have hU : Primrec fun x : X => x.1.2.1 := fst.comp (snd.comp fst)
  have hV : Primrec fun x : X => x.1.2.2 := snd.comp (snd.comp fst)
  have hA : Primrec fun x : X => x.2.1 := fst.comp snd
  have hI : Primrec fun x : X => x.2.2.1 := fst.comp (snd.comp snd)
  have hT : Primrec fun x : X => x.2.2.2 := snd.comp (snd.comp snd)
  have hstep : Primrec₂ fun (x : X) (j : ℕ) =>
      ipMul (getIP2 x.1.2.1 x.2.1 j) (getIP3 x.1.2.2 x.2.2.1 j x.2.2.2) :=
    Primrec.to₂ (primrec_ipMul.comp
      (primrec_getIP2.comp (Primrec.pair (hU.comp fst)
        (Primrec.pair (hA.comp fst) snd)))
      (primrec_getIP3.comp (Primrec.pair (hV.comp fst)
        (Primrec.pair (hI.comp fst) (Primrec.pair snd (hT.comp fst))))))
  exact primrec_ipEq.comp (primrec_listSumIP.comp (Primrec.list_map (Primrec.list_range.comp hN) hstep))
    (const ipZero)
private def annVBool (n r k d : ℕ) (U : List (List IntPair))
    (vP : List (List (List IntPair))) : Bool :=
  (List.range r).all fun a =>
    (List.range k).all fun i =>
      (List.range d).all fun t => annVRow n U vP a i t
private lemma primrec_all_range_nat {α : Type*} [Primcodable α]
    {n : α → ℕ} {p : α × ℕ → Bool}
    (hn : Primrec n) (hp : Primrec p) :
    Primrec fun a => (List.range (n a)).all fun i => p (a, i) := by
  have hstep : Primrec₂ fun (a : α) (bx : Bool × ℕ) => bx.1 && p (a, bx.2) :=
    (Primrec.and.comp (fst.comp snd)
      (hp.comp (Primrec.pair fst (snd.comp snd)))).to₂
  refine (Primrec.list_foldl (Primrec.list_range.comp hn) (const true) hstep).of_eq fun a => ?_
  have hfl : ∀ (l : List ℕ) (acc : Bool),
      l.foldl (fun b x => b && p (a, x)) acc = (acc && l.all fun x => p (a, x)) := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp only [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]
  simp [hfl]
private def annVForI (n d : ℕ) (U : List (List IntPair)) (V : List (List (List IntPair)))
    (a i : ℕ) : Bool :=
  (List.range d).all fun t => annVRow n U V a i t
private lemma primrec_annVForI :
    Primrec fun x : ((ℕ × ℕ) × List (List IntPair) × List (List (List IntPair))) × (ℕ × ℕ) =>
      annVForI x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1 x.2.2 := by
  unfold annVForI
  exact primrec_all_range_nat
    (snd.comp (fst.comp fst))
    (primrec_annVRow.comp (Primrec.pair
      (Primrec.pair (fst.comp (fst.comp (fst.comp fst)))
        (snd.comp (fst.comp fst)))
      (Primrec.pair (fst.comp (snd.comp fst))
        (Primrec.pair (snd.comp (snd.comp fst)) snd))))
private def annVForA (n k d : ℕ) (U : List (List IntPair)) (V : List (List (List IntPair)))
    (a : ℕ) : Bool :=
  (List.range k).all fun i => annVForI n d U V a i
private lemma primrec_annVForA :
    Primrec fun x : ((ℕ × ℕ × ℕ) × List (List IntPair) × List (List (List IntPair))) × ℕ =>
      annVForA x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1 x.1.2.2 x.2 := by
  let A := ((ℕ × ℕ × ℕ) × List (List IntPair) × List (List (List IntPair))) × ℕ
  let f : A → List ℕ := fun x => List.range x.1.1.2.1
  let g : A → ℕ → Bool := fun x i => annVForI x.1.1.1 x.1.1.2.2 x.1.2.1 x.1.2.2 x.2 i
  have hf : Primrec f :=
    Primrec.list_range.comp (fst.comp (snd.comp (fst.comp fst)))
  have hg : Primrec₂ g := by
    have h1 : Primrec fun y : A × ℕ => y.1.1.1.1 :=
      fst.comp (fst.comp (fst.comp fst))
    have h2 : Primrec fun y : A × ℕ => y.1.1.1.2.2 :=
      snd.comp (snd.comp (fst.comp (fst.comp fst)))
    have h3 : Primrec fun y : A × ℕ => y.1.1.2 :=
      snd.comp (fst.comp fst)
    have h4 : Primrec fun y : A × ℕ => y.1.2 :=
      snd.comp fst
    have h5 : Primrec fun y : A × ℕ =>
        ((y.1.1.1.1, y.1.1.1.2.2), y.1.1.2) := Primrec.pair (Primrec.pair h1 h2) h3
    have h6 : Primrec fun y : A × ℕ => (y.1.2, y.2) := Primrec.pair h4 snd
    exact (primrec_annVForI.comp (Primrec.pair h5 h6)).to₂
  exact primrec_all_gen hf hg
private lemma primrec_annVBool :
    Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (List (List IntPair) × List (List (List IntPair))) =>
      annVBool q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1 q.2.2 := by
  change Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (List (List IntPair) × List (List (List IntPair))) =>
    (List.range q.1.1.2).all fun a => annVForA q.1.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 a
  exact primrec_all_range_nat
    (snd.comp (fst.comp fst))
    (primrec_annVForA.comp (Primrec.pair
      (Primrec.pair
        (Primrec.pair (fst.comp (fst.comp (fst.comp fst)))
          (Primrec.pair (fst.comp (snd.comp (fst.comp fst)))
            (snd.comp (snd.comp (fst.comp fst)))))
        (snd.comp fst))
      snd))
private def ipDotRow (u c : List (List IntPair)) (a t j : ℕ) : IntPair :=
  ipMul (getIP2 u a j) (getIP2 c j t)
private lemma primrec_ipDotRow :
    Primrec fun p : (List (List IntPair) × List (List IntPair)) × ((ℕ × ℕ) × ℕ) =>
      ipDotRow p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2 := by
  let P := (List (List IntPair) × List (List IntPair)) × ((ℕ × ℕ) × ℕ)
  have hL : Primrec fun p : P => getIP2 p.1.1 p.2.1.1 p.2.2 :=
    primrec_getIP2.comp (Primrec.pair (fst.comp fst)
      (Primrec.pair (fst.comp (fst.comp snd)) (snd.comp snd)))
  have hR : Primrec fun p : P => getIP2 p.1.2 p.2.2 p.2.1.2 :=
    primrec_getIP2.comp (Primrec.pair (snd.comp fst)
      (Primrec.pair (snd.comp snd) (snd.comp (fst.comp snd))))
  exact primrec_ipMul.comp hL hR
private def ipDot (n : ℕ) (U cP : List (List IntPair)) (a t : ℕ) : IntPair :=
  listSumIP ((List.range n).map fun j => ipDotRow U cP a t j)
private lemma primrec_ipDot :
    Primrec fun x : (ℕ × List (List IntPair) × List (List IntPair)) × (ℕ × ℕ) =>
      ipDot x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2 := by
  let X := (ℕ × List (List IntPair) × List (List IntPair)) × (ℕ × ℕ)
  let f : X → List ℕ := fun x => List.range x.1.1
  let g : X → ℕ → IntPair := fun x j => ipDotRow x.1.2.1 x.1.2.2 x.2.1 x.2.2 j
  have hf : Primrec f := Primrec.list_range.comp (fst.comp fst)
  have hg : Primrec₂ g :=
    (primrec_ipDotRow.comp (Primrec.pair
      (snd.comp (fst.comp fst))
      (Primrec.pair (snd.comp fst) snd))).to₂
  exact primrec_listSumIP.comp (Primrec.list_map hf hg)
private def annCRHS (D : ℕ) (z : List IntPair) (a t : ℕ) : IntPair :=
  if t = 0 then ipMul (D, 0) (z.getD a ipZero) else ipZero
private lemma primrec_annCRHS :
    Primrec fun x : (ℕ × List IntPair) × (ℕ × ℕ) => annCRHS x.1.1 x.1.2 x.2.1 x.2.2 := by
  unfold annCRHS
  exact Primrec.ite
    (Primrec.eq.comp (snd.comp snd) (const 0))
    (primrec_ipMul.comp
      (Primrec.pair (fst.comp fst) (const 0))
      ((Primrec.list_getD ipZero).comp (snd.comp fst) (fst.comp snd)))
    (const ipZero)
private def annCRow (n D : ℕ) (U cP : List (List IntPair)) (z : List IntPair) (a t : ℕ) : Bool :=
  ipEq (ipDot n U cP a t) (annCRHS D z a t)
private lemma primrec_ipEq_pair : Primrec fun q : IntPair × IntPair => ipEq q.1 q.2 :=
  primrec_ipEq
private lemma primrec_annCRow :
    Primrec fun p : (ℕ × List (List IntPair) × List (List IntPair)) × (ℕ × List IntPair) × (ℕ × ℕ) =>
      annCRow p.1.1 p.2.1.1 p.1.2.1 p.1.2.2 p.2.1.2 p.2.2.1 p.2.2.2 := by
  unfold annCRow
  have hL : Primrec fun p : (ℕ × List (List IntPair) × List (List IntPair)) × (ℕ × List IntPair) × (ℕ × ℕ) =>
      ipDot p.1.1 p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2 :=
    (primrec_ipDot.comp (Primrec.pair fst (snd.comp snd))).of_eq fun _ => rfl
  have hR : Primrec fun p : (ℕ × List (List IntPair) × List (List IntPair)) × (ℕ × List IntPair) × (ℕ × ℕ) =>
      annCRHS p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 :=
    (primrec_annCRHS.comp snd).of_eq fun _ => rfl
  exact Primrec.comp primrec_ipEq_pair (Primrec.pair hL hR)
private def annCBool (n r d D : ℕ) (U cP : List (List IntPair)) (z : List IntPair) : Bool :=
  (List.range r).all fun a => (List.range d).all fun t => annCRow n D U cP z a t
private def annCForA (n d D : ℕ) (U cP : List (List IntPair)) (z : List IntPair) (a : ℕ) : Bool :=
  (List.range d).all fun t => annCRow n D U cP z a t
private lemma primrec_annCForA :
    Primrec fun x : ((ℕ × ℕ × ℕ) × (List (List IntPair) × List (List IntPair)) × List IntPair) × ℕ =>
      annCForA x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1.1 x.1.2.1.2 x.1.2.2 x.2 := by
  let A := ((ℕ × ℕ × ℕ) × (List (List IntPair) × List (List IntPair)) × List IntPair) × ℕ
  let f : A → List ℕ := fun x => List.range x.1.1.2.1
  let g : A → ℕ → Bool := fun x t => annCRow x.1.1.1 x.1.1.2.2 x.1.2.1.1 x.1.2.1.2 x.1.2.2 x.2 t
  have hf : Primrec f :=
    Primrec.list_range.comp (fst.comp (snd.comp (fst.comp fst)))
  have hg : Primrec₂ g := by
    have h1 : Primrec fun y : A × ℕ => (y.1.1.1.1, y.1.1.2.1) :=
      Primrec.pair (fst.comp (fst.comp (fst.comp fst)))
        (fst.comp (snd.comp (fst.comp fst)))
    have h2 : Primrec fun y : A × ℕ => (y.1.1.1.2.2, y.1.1.2.2) :=
      Primrec.pair (snd.comp (snd.comp (fst.comp (fst.comp fst))))
        (snd.comp (snd.comp (fst.comp fst)))
    have h3 : Primrec fun y : A × ℕ => (y.1.2, y.2) :=
      Primrec.pair (snd.comp fst) snd
    exact (primrec_annCRow.comp (Primrec.pair h1 (Primrec.pair h2 h3))).to₂
  exact primrec_all_gen hf hg
private lemma primrec_annCBool :
    Primrec fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × ((List (List IntPair) × List (List IntPair)) × List IntPair) =>
      annCBool x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 x.2.2 := by
  change Primrec fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × ((List (List IntPair) × List (List IntPair)) × List IntPair) =>
    (List.range x.1.1.2).all fun a => annCForA x.1.1.1 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 x.2.2 a
  exact primrec_all_range_nat
    (snd.comp (fst.comp fst))
    (primrec_annCForA.comp (Primrec.pair
      (Primrec.pair
        (Primrec.pair (fst.comp (fst.comp (fst.comp fst)))
          (Primrec.pair (fst.comp (snd.comp (fst.comp fst)))
            (snd.comp (snd.comp (fst.comp fst)))))
        (snd.comp fst))
      snd))
private def checkWitness (input : SystemCode) (w : Witness) : Bool :=
  let n := input.1
  let m₀ := countTerms input.2
  let k := wK w
  let pTail := wPTail w
  let d := pTail.length
  let lo := wLo w
  let hi := wHi w
  let D := wD w
  let vP := wVP w
  let cP := wCP w
  let r := wR w
  let U := wU w
  let Uinv := wUinv w
  let z := wZ w
  let rows := wRows w
  let cols := wCols w
  let DS := wDS w
  let Sinv := wSinv w
  let P := pTail ++ [ipOne]
  let aCode : RealAlgebraicCode := (P.map evalIP, lo, hi)
  let cOff := 1
  let TVar := 1 + m₀
  let xOff := TVar + 1
  let tOff := xOff + n
  let vM : List (List MPoly) := (List.range k).map fun i =>
    (List.range n).map fun l => hornerIP 0 ((vP.getD i []).getD l [])
  let cM : List MPoly := (List.range n).map fun l => hornerIP 0 (cP.getD l [])
  let dScale := constNatM D
  let closed := forallRangeDNF 0 (1 + m₀)
    (impDNF (andDNF (isRootDNF 0 aCode) (systemRootsAt cOff input.2))
      (flagQuantDNF n k cOff TVar xOff tOff input.2 vM cM dScale))
  let Mentry := fun (row col : ℕ) =>
    ((vP.getD (row / d) []).getD col []).getD (row % d) ipZero
  let Smat := (List.range (n - r)).map fun i =>
    (List.range (n - r)).map fun j =>
      Mentry (rows.getD i 0) (cols.getD j 0)
  let annV := annVBool n r k d U vP
  let annC := annCBool n r d D U cP z
  let rowsOk := rows.all fun rw => decide (rw < k * d)
  let colsOk := cols.all fun cl => decide (cl < n)
  let vpLenOk := (List.range k).all fun i => (List.range n).all fun j =>
    decide (((vP.getD i []).getD j []).length ≤ d)
  let cpLenOk := (List.range n).all fun j => decide ((cP.getD j []).length ≤ d)
  validSystemBool input &&
  decide (k ≤ n) &&
  decide (r ≤ n) &&
  decide (0 < D) &&
  decide (0 < DS) &&
  validCoeffBool aCode &&
  monicIrredBool pTail &&
  isScaleIdMatMul U Uinv n 1 &&
  annV &&
  annC &&
  decide (n - r ≤ k * d) &&
  vpLenOk &&
  cpLenOk &&
  rowsOk &&
  colsOk &&
  isScaleIdMatMul Smat Sinv (n - r) DS &&
  evalClosedDNF closed
-- Primrec proof for `checkWitness`
private lemma primrec_checkWitness : Primrec₂ checkWitness := by
  let S := SystemCode × Witness
  have hIn : Primrec fun s : S => s.1 := fst
  have hW : Primrec fun s : S => s.2 := snd
  have hn : Primrec fun s : S => s.1.1 := fst.comp hIn
  have hps : Primrec fun s : S => s.1.2 := snd.comp hIn
  have hm0 : Primrec fun s : S => countTerms s.1.2 := primrec_countTerms.comp hps
  have hk : Primrec fun s : S => wK s.2 := fst.comp hW
  have hpT : Primrec fun s : S => wPTail s.2 := fst.comp (snd.comp hW)
  have hd : Primrec fun s : S => (wPTail s.2).length := Primrec.list_length.comp hpT
  have hlo : Primrec fun s : S => wLo s.2 := fst.comp (snd.comp (snd.comp hW))
  have hhi : Primrec fun s : S => wHi s.2 := fst.comp (snd.comp (snd.comp (snd.comp hW)))
  have hD : Primrec fun s : S => wD s.2 := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp hW))))
  have hvP : Primrec fun s : S => wVP s.2 := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hW)))))
  have hcP : Primrec fun s : S => wCP s.2 := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hW))))))
  have hr : Primrec fun s : S => wR s.2 := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hW)))))))
  have hU : Primrec fun s : S => wU s.2 := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hW))))))))
  have hUi : Primrec fun s : S => wUinv s.2 := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hW)))))))))
  have hz : Primrec fun s : S => wZ s.2 := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hW))))))))))
  have hrows : Primrec fun s : S => wRows s.2 := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hW)))))))))))
  have hcols : Primrec fun s : S => wCols s.2 := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hW))))))))))))
  have hDS : Primrec fun s : S => wDS s.2 := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hW)))))))))))))
  have hSi : Primrec fun s : S => wSinv s.2 := snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hW)))))))))))))
  have hevalIP : Primrec evalIP :=
    Primrec.encode_iff.mp (by
      -- int_sub via nat_sub / cond on Nat
      have hcmp : Primrec fun a : IntPair => decide (a.2 ≤ a.1) :=
        primrec_decide_nat_le.comp snd fst
      refine (Primrec.cond hcmp
        (Primrec.nat_mul.comp (const 2) (Primrec.nat_sub.comp fst snd))
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (const 2)
            (Primrec.nat_sub.comp (Primrec.nat_sub.comp snd fst) (const 1)))
          (const 1))).of_eq fun a => ?_
      unfold evalIP
      by_cases h : a.2 ≤ a.1
      · have htrue : decide (a.2 ≤ a.1) = true := decide_eq_true h
        simp only [htrue, Bool.cond_true]
        have heq : (a.1 : ℤ) - (a.2 : ℤ) = Int.ofNat (a.1 - a.2) := (Int.ofNat_sub h).symm
        rw [heq]; rfl
      · have hfalse : decide (a.2 ≤ a.1) = false := decide_eq_false h
        simp only [hfalse, Bool.cond_false]
        have hlt : a.1 < a.2 := by omega
        have heq : (a.1 : ℤ) - (a.2 : ℤ) = Int.negSucc (a.2 - a.1 - 1) := by
          rw [Int.negSucc_eq]; omega
        rw [heq]; rfl)
  have haCode : Primrec fun s : S =>
      (((wPTail s.2 ++ [ipOne]).map evalIP, wLo s.2, wHi s.2) : RealAlgebraicCode) :=
    Primrec.pair
      (Primrec.list_map (primrec_list_concat.comp hpT (const ipOne))
        (hevalIP.comp snd).to₂)
      (Primrec.pair hlo hhi)
  have hTVar : Primrec fun s : S => 1 + countTerms s.1.2 :=
    Primrec.nat_add.comp (const 1) hm0
  have hxOff : Primrec fun s : S => 1 + countTerms s.1.2 + 1 :=
    Primrec.nat_add.comp hTVar (const 1)
  have htOff : Primrec fun s : S => 1 + countTerms s.1.2 + 1 + s.1.1 :=
    Primrec.nat_add.comp hxOff hn
  have hvM : Primrec fun s : S => (List.range (wK s.2)).map fun i =>
      (List.range s.1.1).map fun l => hornerIP 0 (((wVP s.2).getD i []).getD l []) :=
    Primrec.list_map (Primrec.list_range.comp hk)
      (Primrec.list_map (Primrec.list_range.comp (hn.comp fst))
        (primrec_hornerIP.comp (const 0)
          ((Primrec.list_getD []).comp
            ((Primrec.list_getD []).comp (hvP.comp (fst.comp fst))
              (snd.comp fst))
            snd)).to₂).to₂
  have hcM : Primrec fun s : S => (List.range s.1.1).map fun l =>
      hornerIP 0 ((wCP s.2).getD l []) :=
    Primrec.list_map (Primrec.list_range.comp hn)
      (primrec_hornerIP.comp (const 0)
        ((Primrec.list_getD []).comp (hcP.comp fst) snd)).to₂
  have hdS : Primrec fun s : S => constNatM (wD s.2) := primrec_constNatM.comp hD
  have hclosed := primrec_forallRangeDNF.comp (Primrec.pair (const 0) (Primrec.pair hTVar
    (primrec_impDNF.comp
      (primrec_andDNF.comp
        (primrec_isRootDNF.comp (const 0) haCode)
        (primrec_systemRootsAt.comp (const 1) hps))
      (primrec_flagQuantDNF.comp
        (Primrec.pair hn (Primrec.pair hk (Primrec.pair (const 1)
          (Primrec.pair hTVar (Primrec.pair hxOff (Primrec.pair htOff
            (Primrec.pair hps (Primrec.pair hvM (Primrec.pair hcM hdS)))))))))))))
  have hSmat : Primrec fun s : S =>
      (List.range (s.1.1 - wR s.2)).map fun i =>
        (List.range (s.1.1 - wR s.2)).map fun j =>
          (((wVP s.2).getD ((wRows s.2).getD i 0 / (wPTail s.2).length) []).getD
            ((wCols s.2).getD j 0) []).getD
            ((wRows s.2).getD i 0 % (wPTail s.2).length) ipZero := by
    have hnr := Primrec.nat_sub.comp hn hr
    have hentry : Primrec₂ fun (si : S × ℕ) (j : ℕ) =>
        (((wVP si.1.2).getD ((wRows si.1.2).getD si.2 0 / (wPTail si.1.2).length) []).getD
          ((wCols si.1.2).getD j 0) []).getD
          ((wRows si.1.2).getD si.2 0 % (wPTail si.1.2).length) ipZero := by
      let SIJ := (S × ℕ) × ℕ
      have hri : Primrec fun p : SIJ => (wRows p.1.1.2).getD p.1.2 0 :=
        (Primrec.list_getD 0).comp (hrows.comp (fst.comp fst))
          (snd.comp fst)
      have hcj : Primrec fun p : SIJ => (wCols p.1.1.2).getD p.2 0 :=
        (Primrec.list_getD 0).comp (hcols.comp (fst.comp fst)) snd
      have hd' : Primrec fun p : SIJ => (wPTail p.1.1.2).length :=
        hd.comp (fst.comp fst)
      exact Primrec.to₂ ((Primrec.list_getD ipZero).comp
        ((Primrec.list_getD []).comp
          ((Primrec.list_getD []).comp (hvP.comp (fst.comp fst))
            (Primrec.nat_div.comp hri hd'))
          hcj)
        (Primrec.nat_mod.comp hri hd'))
    exact Primrec.list_map (Primrec.list_range.comp hnr)
      (Primrec.to₂ (Primrec.list_map (Primrec.list_range.comp (hnr.comp fst)) hentry))
  have hannV : Primrec fun s : S => annVBool s.1.1 (wR s.2) (wK s.2) (wPTail s.2).length (wU s.2) (wVP s.2) :=
    primrec_annVBool.comp (Primrec.pair (Primrec.pair (Primrec.pair hn hr) (Primrec.pair hk hd))
      (Primrec.pair hU hvP))
  have hannC : Primrec fun s : S =>
      annCBool s.1.1 (wR s.2) (wPTail s.2).length (wD s.2) (wU s.2) (wCP s.2) (wZ s.2) :=
    primrec_annCBool.comp (Primrec.pair (Primrec.pair (Primrec.pair hn hr) (Primrec.pair hd hD))
      (Primrec.pair (Primrec.pair hU hcP) hz))
  have hvpLenOk := primrec_all_gen (Primrec.list_range.comp hk)
    (primrec_all_gen (Primrec.list_range.comp (hn.comp fst))
      (primrec_decide_nat_le.comp
        (Primrec.list_length.comp
          ((Primrec.list_getD []).comp
            ((Primrec.list_getD []).comp (hvP.comp (fst.comp fst))
              (snd.comp fst))
            snd))
        (hd.comp (fst.comp fst))).to₂).to₂
  have hcpLenOk := primrec_all_gen (Primrec.list_range.comp hn)
    (primrec_decide_nat_le.comp
      (Primrec.list_length.comp ((Primrec.list_getD []).comp (hcP.comp fst) snd))
      (hd.comp fst)).to₂
  have hrowsOk := primrec_all_gen hrows
    (primrec_decide_nat_lt.comp snd
      (Primrec.nat_mul.comp (hk.comp fst) (hd.comp fst))).to₂
  have hcolsOk := primrec_all_gen hcols
    (primrec_decide_nat_lt.comp snd (hn.comp fst)).to₂
  have hcheck : Primrec (Function.uncurry checkWitness) := by
    unfold Function.uncurry checkWitness
    refine Primrec.and.comp ?_ (primrec_evalClosedDNF.comp hclosed)
    refine Primrec.and.comp ?_ (primrec_isScaleIdMatMul.comp
      (Primrec.pair hSmat (Primrec.pair hSi (Primrec.pair (Primrec.nat_sub.comp hn hr) hDS))))
    refine Primrec.and.comp ?_ hcolsOk
    refine Primrec.and.comp ?_ hrowsOk
    refine Primrec.and.comp ?_ hcpLenOk
    refine Primrec.and.comp ?_ hvpLenOk
    refine Primrec.and.comp ?_ (primrec_decide_nat_le.comp (Primrec.nat_sub.comp hn hr) (Primrec.nat_mul.comp hk hd))
    refine Primrec.and.comp ?_ hannC
    refine Primrec.and.comp ?_ hannV
    refine Primrec.and.comp ?_ (primrec_isScaleIdMatMul.comp
      (Primrec.pair hU (Primrec.pair hUi (Primrec.pair hn (const 1)))))
    refine Primrec.and.comp ?_ (primrec_monicIrredBool.comp hpT)
    refine Primrec.and.comp ?_ (primrec_validCoeffBool.comp haCode)
    refine Primrec.and.comp ?_ (primrec_decide_nat_lt.comp (const 0) hDS)
    refine Primrec.and.comp ?_ (primrec_decide_nat_lt.comp (const 0) hD)
    refine Primrec.and.comp ?_ (primrec_decide_nat_le.comp hr hn)
    exact Primrec.and.comp (primrec_validSystemBool.comp hIn) (primrec_decide_nat_le.comp hk hn)
  exact hcheck.to₂
/- Soundness of `checkWitness` -/
private lemma poly_eq_zero_of_aeval_zero {P : ℤ[X]} {α : ℝ} {d : ℕ}
    (hmonic : P.Monic) (hdeg : P.natDegree = d)
    (hirr : Irreducible (P.map (Int.castRingHom ℚ)))
    (hroot : (P.map (Int.castRingHom ℝ)).eval α = 0)
    (q : ℚ[X]) (hqdeg : q.natDegree < d)
    (hzero : Polynomial.aeval α q = 0) :
    q = 0 := by
  set Pq : ℚ[X] := P.map (Int.castRingHom ℚ)
  have hPq_monic : Pq.Monic := hmonic.map _
  have hPq_deg : Pq.natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hPq_root : Polynomial.aeval α Pq = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
      RingHom.ext fun _ => by simp
    rw [hcomp]
    simpa [Polynomial.eval_map] using hroot
  have hmin : minpoly ℚ α = Pq := (minpoly.eq_of_irreducible_of_monic hirr hPq_root hPq_monic).symm
  have hdvd : Pq ∣ q := by
    rw [← hmin]
    exact minpoly.dvd ℚ α hzero
  by_contra hq0
  have := Polynomial.natDegree_le_of_dvd hdvd hq0
  omega
private lemma unimodular_ker_span {n k d r : ℕ}
    (U Uinv : Matrix (Fin n) (Fin n) ℤ) (hU : U * Uinv = 1)
    (M : Matrix (Fin (k * d)) (Fin n) ℚ)
    (rows : Fin (n - r) → Fin (k * d)) (cols : Fin (n - r) → Fin n)
    (Sinv : Matrix (Fin (n - r)) (Fin (n - r)) ℤ) (DS : ℕ) (hDS : 0 < DS)
    (hS : (Matrix.of fun i j : Fin (n - r) => M (rows i) (cols j)) *
          (Sinv.map (Int.castRingHom ℚ)) = (DS : ℚ) • 1)
    (hr : r ≤ n)
    (hann : ∀ a : Fin r, M.mulVec (fun j => (U ⟨a.val, by omega⟩ j : ℚ)) = 0)
    (l : Fin n → ℤ)
    (hl : M.mulVec (fun j => (l j : ℚ)) = 0) :
    ∃ w : Fin r → ℤ, ∀ j : Fin n, l j = ∑ a : Fin r, w a * U ⟨a.val, by omega⟩ j := by
  have hUiU : Uinv * U = 1 := mul_eq_one_comm.mp hU
  let wAll : Fin n → ℤ := fun a => ∑ j : Fin n, l j * Uinv j a
  have hl_eq : ∀ j : Fin n, l j = ∑ a : Fin n, wAll a * U a j := by
    intro j
    calc l j = ∑ t : Fin n, l t * (1 : Matrix (Fin n) (Fin n) ℤ) t j := by
          simp [Matrix.one_apply]
      _ = ∑ t : Fin n, l t * (Uinv * U) t j := by rw [hUiU]
      _ = ∑ t : Fin n, l t * ∑ a : Fin n, Uinv t a * U a j := by
            simp [Matrix.mul_apply]
      _ = ∑ a : Fin n, (∑ t : Fin n, l t * Uinv t a) * U a j := by
            simp_rw [Finset.mul_sum, ← mul_assoc]
            rw [Finset.sum_comm]
            simp_rw [← Finset.sum_mul]
  let lRem : Fin n → ℤ := fun j => ∑ a : Fin n, if r ≤ a.val then wAll a * U a j else 0
  have hlRem_ker : M.mulVec (fun j => (lRem j : ℚ)) = 0 := by
    have hsplit : (fun j : Fin n => (lRem j : ℚ)) =
        (fun j => (l j : ℚ)) - ∑ a : Fin r, (wAll ⟨a.val, by omega⟩ : ℚ) •
          (fun j => (U ⟨a.val, by omega⟩ j : ℚ)) := by
      funext j
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lRem]
      rw [hl_eq j]
      push_cast
      have hsum : (∑ a : Fin n, (wAll a : ℚ) * (U a j : ℚ)) =
          (∑ a : Fin n, if a.val < r then (wAll a : ℚ) * (U a j : ℚ) else 0) +
          (∑ a : Fin n, if r ≤ a.val then (wAll a : ℚ) * (U a j : ℚ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h : a.val < r
        · simp [h, not_le.mpr h]
        · simp [h, not_lt.mp h]
      rw [hsum]
      have hfront : (∑ a : Fin n, if a.val < r then (wAll a : ℚ) * (U a j : ℚ) else 0) =
          ∑ a : Fin r, (wAll ⟨a.val, by omega⟩ : ℚ) * (U ⟨a.val, by omega⟩ j : ℚ) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun a ha => ⟨a.val, (Finset.mem_filter.mp ha).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a₁ _ a₂ _ h => Fin.ext (congrArg (fun x : Fin r => x.val) h))
          (fun a _ => ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hfront]; ring
    rw [hsplit, Matrix.mulVec_sub, hl, zero_sub, neg_eq_zero]
    rw [Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [Matrix.mulVec_smul, hann a, smul_zero]
  -- Show lRem = 0 using rank-nullity: linear independence of first r rows + (n-r) invertible minor
  have hw_zero : ∀ a : Fin n, r ≤ a.val → wAll a = 0 := by
    let K : Submodule ℚ (Fin n → ℚ) := LinearMap.ker (Matrix.mulVecLin M)
    let Uq : Matrix (Fin n) (Fin n) ℚ := U.map (Int.castRingHom ℚ)
    let Uiq : Matrix (Fin n) (Fin n) ℚ := Uinv.map (Int.castRingHom ℚ)
    have hU_li : LinearIndependent ℚ (fun a : Fin n => fun j : Fin n => Uq a j) := by
      refine Fintype.linearIndependent_iff.mpr fun g hg a => ?_
      have := congrArg (fun v : Fin n → ℚ => ∑ j, v j * Uiq j a) hg
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero] at this
      have hmul : Uq * Uiq = 1 := by
        ext i j
        have hij := congrArg (fun X : Matrix (Fin n) (Fin n) ℤ => (X i j : ℚ)) hU
        simpa [Uq, Uiq, Matrix.mul_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul,
          Int.cast_ite] using hij
      calc g a = ∑ b : Fin n, g b * (1 : Matrix (Fin n) (Fin n) ℚ) b a := by
            simp [Matrix.one_apply]
        _ = ∑ b : Fin n, g b * (Uq * Uiq) b a := by rw [hmul]
        _ = ∑ j : Fin n, (∑ b : Fin n, g b * Uq b j) * Uiq j a := by
            simp_rw [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc]
            rw [Finset.sum_comm]
            simp_rw [← Finset.sum_mul]
        _ = 0 := this
    let _Rmap := (0 : ℕ)
    have hR_surj : Function.Surjective (Matrix.mulVecLin
        (Matrix.of fun i j : Fin (n - r) => M (rows i) (cols j))) := by
      intro y
      have hDSne : (DS : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine ⟨(DS : ℚ)⁻¹ • (Sinv.map (Int.castRingHom ℚ)).mulVec y, ?_⟩
      change (Matrix.of fun i j => M (rows i) (cols j)).mulVec
        ((DS : ℚ)⁻¹ • (Sinv.map (Int.castRingHom ℚ)).mulVec y) = y
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hS, Matrix.smul_mulVec,
          Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hDSne, one_smul]
    have hM_surj : Function.Surjective
        (Matrix.mulVecLin (Matrix.of fun (i : Fin (n - r)) (j : Fin n) => M (rows i) j)) := by
      intro y
      obtain ⟨z, hz⟩ := hR_surj y
      refine ⟨fun j => ∑ t : Fin (n - r), if cols t = j then z t else 0, ?_⟩
      funext i
      have hzi := congrFun hz i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply] at hzi ⊢
      rw [← hzi]
      have : (∑ j : Fin n, M (rows i) j * ∑ t : Fin (n - r), if cols t = j then z t else 0) =
          ∑ t : Fin (n - r), ∑ j : Fin n, M (rows i) j * (if cols t = j then z t else 0) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [this]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp
    have hsub_dim : Module.finrank ℚ K ≤ r := by
      let f := Matrix.mulVecLin (Matrix.of fun (i : Fin (n - r)) (j : Fin n) => M (rows i) j)
      have hK_le : K ≤ LinearMap.ker f := by
        intro v hv
        rw [LinearMap.mem_ker] at hv ⊢
        funext i
        exact congrFun hv (rows i)
      have hdim_range : Module.finrank ℚ (LinearMap.range f) = n - r := by
        rw [LinearMap.range_eq_top.mpr hM_surj, finrank_top, Module.finrank_fin_fun]
      have hrn := LinearMap.finrank_range_add_finrank_ker f
      rw [Module.finrank_fin_fun, hdim_range] at hrn
      have hle := Submodule.finrank_mono hK_le
      omega
    -- Wait: if any wAll a ≠ 0 for a ≥ r, then (r+1) vectors in K are linearly independent → r+1 ≤ r!
    by_contra hnot
    push Not at hnot
    obtain ⟨a₀, ha₀r, ha₀ne⟩ := hnot
    have hr_lt_n : r < n := lt_of_le_of_lt ha₀r a₀.isLt
    let extIdx : Fin (r + 1) → Fin n := fun t =>
      if ht : t.val < r then ⟨t.val, by omega⟩ else a₀
    let vecs : Fin (r + 1) → K := fun t =>
      if ht : t.val < r then
        ⟨fun j => Uq ⟨t.val, by omega⟩ j, by
          show M.mulVec (fun j => (U ⟨t.val, by omega⟩ j : ℚ)) = 0
          exact hann ⟨t.val, ht⟩⟩
      else ⟨fun j => (lRem j : ℚ), hlRem_ker⟩
    have hvecs_li : LinearIndependent ℚ vecs := by
      refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
      have hg_val : ∀ j : Fin n, ∑ t : Fin (r + 1), g t * (vecs t).val j = 0 := by
        intro j
        have := congrArg (fun x : K => x.val j) hg
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      let coeff : Fin n → ℚ := fun a =>
        (if ha : a.val < r then g ⟨a.val, Nat.lt_succ_of_lt ha⟩ else 0) +
        (if r ≤ a.val then g ⟨r, Nat.lt_succ_self r⟩ * (wAll a : ℚ) else 0)
      have hcomb : ∑ a : Fin n, coeff a • (fun j : Fin n => Uq a j) = 0 := by
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, coeff, add_mul]
        rw [Finset.sum_add_distrib]
        have h1 : (∑ a : Fin n, (if ha : a.val < r then g ⟨a.val, Nat.lt_succ_of_lt ha⟩ else 0) * Uq a j) =
            ∑ t : Fin r, g ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ * Uq ⟨t.val, by omega⟩ j := by
          have : ∀ a : Fin n, (if ha : a.val < r then g ⟨a.val, Nat.lt_succ_of_lt ha⟩ else 0) * Uq a j =
              if ha : a.val < r then g ⟨a.val, Nat.lt_succ_of_lt ha⟩ * Uq a j else 0 :=
            fun a => by split_ifs <;> simp
          simp_rw [this]
          have hfilt : (∑ a : Fin n, if ha : a.val < r then g ⟨a.val, Nat.lt_succ_of_lt ha⟩ * Uq a j else 0) =
              ∑ a ∈ Finset.univ.filter (fun a : Fin n => a.val < r),
                (if ha : a.val < r then g ⟨a.val, Nat.lt_succ_of_lt ha⟩ * Uq a j else 0) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs <;> rfl
          rw [hfilt]
          refine Finset.sum_bij (fun a ha => ⟨a.val, (Finset.mem_filter.mp ha).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a₁ _ a₂ _ h => Fin.ext (congrArg (fun x : Fin r => x.val) h))
            (fun t _ => ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩)
            (fun a ha => by simp [(Finset.mem_filter.mp ha).2])
        have h2 : (∑ a : Fin n, (if r ≤ a.val then g ⟨r, by omega⟩ * (wAll a : ℚ) else 0) * Uq a j) =
            g ⟨r, by omega⟩ * (lRem j : ℚ) := by
          simp only [lRem]; push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases h : r ≤ a.val
          · simp [h, mul_assoc, Uq]
          · simp [h]
        have h3 := hg_val j
        rw [Fin.sum_univ_castSucc] at h3
        rw [h1, h2]
        have hfront : (∑ t : Fin r, g ⟨t.val, by omega⟩ * Uq ⟨t.val, by omega⟩ j) =
            ∑ t : Fin r, g t.castSucc * (vecs t.castSucc).val j := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hve : (vecs t.castSucc).val j = Uq ⟨t.val, by omega⟩ j := by
            simp [vecs, t.isLt]
          rw [hve]; rfl
        have hlast : (vecs (Fin.last r)).val j = (lRem j : ℚ) := by simp [vecs]
        rw [hfront, ← hlast]
        exact h3
      have hcoeff0 := Fintype.linearIndependent_iff.mp hU_li coeff hcomb
      have hgr : g ⟨r, by omega⟩ = 0 := by
        have := hcoeff0 a₀
        simp only [coeff, not_lt.mpr ha₀r, ↓reduceDIte, ha₀r, ↓reduceIte, zero_add] at this
        exact (mul_eq_zero.mp this).resolve_right (Int.cast_ne_zero.mpr ha₀ne)
      intro t
      by_cases ht : t.val < r
      · have := hcoeff0 ⟨t.val, by omega⟩
        simp only [coeff, ht, ↓reduceDIte, not_le.mpr ht, ↓reduceIte, add_zero] at this
        exact this
      · have : t = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp t.isLt) (Nat.le_of_not_lt ht))
        rwa [this]
    have hcard := hvecs_li.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    omega
  refine ⟨fun a => wAll ⟨a.val, by omega⟩, fun j => ?_⟩
  rw [hl_eq j]
  have hdrop : (∑ a : Fin n, wAll a * U a j) =
      ∑ a : Fin n, if a.val < r then wAll a * U a j else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a.val < r
    · simp [h]
    · simp [h, hw_zero a (by omega)]
  rw [hdrop, ← Finset.sum_filter]
  refine Finset.sum_bij (fun a ha => ⟨a.val, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a₁ _ a₂ _ h => Fin.ext (congrArg (fun x : Fin r => x.val) h))
    (fun a _ => ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, rfl⟩)
    (fun _ _ => rfl)
private lemma checkWitness_sound {input : SystemCode} {w : Witness}
    (h : checkWitness input w = true) :
    ValidSystem input ∧
      ∃ (k : ℕ) (v : Fin k → Fin input.1 → ℝ) (c : Fin input.1 → ℝ),
        k ≤ input.1 ∧
        (∀ i j, (∑ l, v i l * v j l) = if i = j then 1 else 0) ∧
        (∀ i, ∑ l, v i l * c l = 0) ∧
        (∀ T : ℝ, 1 < T →
          ∃ (x : Fin input.1 → ℝ) (t : Fin k → ℝ),
            (∀ polynomial ∈ input.2, evaluate polynomial x = 0) ∧
            (∑ l, (x l - c l - ∑ i, t i * v i l) ^ 2) < (1 / T) ^ 2 ∧
            (∀ i, T < t i) ∧
            ∀ i j, i.val + 1 = j.val → T * t j < t i) ∧
        ∀ l : Fin input.1 → ℤ, (∀ i, ∑ j, (l j : ℝ) * v i j = 0) →
          ∃ z : ℤ, ∑ j, (l j : ℝ) * c j = (z : ℝ) := by
  unfold checkWitness at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, evalClosedDNF_iff, evalDNF_forallRangeDNF,
    evalDNF_imp, evalDNF_and, validSystemBool_iff, validCoeffBool_iff, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hVS, hkn⟩, hrn⟩, hDpos⟩, hDSpos⟩, haValid⟩, hirrB⟩, hUeq⟩, hannV⟩, hannC⟩,
    hnrkd⟩, hvpLenOk⟩, hcpLenOk⟩, hrowsOk⟩, hcolsOk⟩, hSeq⟩, hclosed⟩
  set n := input.1
  set k := wK w
  set pTail := wPTail w
  set d := pTail.length
  set P := pTail ++ [ipOne]
  set D := wD w
  set r := wR w
  obtain ⟨hdpos, hPirr⟩ := monicIrredBool_sound hirrB
  have hPmonic : (toPolyZ P).Monic := toPolyZ_concat_one_monic pTail
  have hPdeg : (toPolyZ P).natDegree = d := toPolyZ_concat_one_natDegree pTail
  obtain ⟨α, hαRoot, _⟩ := haValid.2.2
  have hαPoly : ((toPolyZ P).map (Int.castRingHom ℝ)).eval α = 0 := by
    have := hαRoot.2.2
    have heq : (P.map evalIP).foldr (fun c y => (c : ℝ) + α * y) 0 =
        ((toPolyZ P).map (Int.castRingHom ℝ)).eval α := by
      unfold toPolyZ
      induction P with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.foldr_cons, Polynomial.map_add, Polynomial.map_C,
          Polynomial.map_mul, Polynomial.map_X, Int.coe_castRingHom, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
        exact congrArg ((evalIP a : ℝ) + α * ·) ih
    rwa [heq] at this
  let m₀ := countTerms input.2
  let ρ : ℕ → ℝ := fun idx =>
    if idx = 0 then α
    else if hidx : idx - 1 < (allCoeffs input.2).length then
      coefficientValue ((allCoeffs input.2)[idx - 1]'hidx)
    else 0
  have hρ_a : IsRootInInterval (P.map evalIP, wLo w, wHi w) (ρ 0) := by simpa [ρ] using hαRoot
  have hρ_c : ∀ j : Fin (allCoeffs input.2).length,
      ρ (1 + j.val) = coefficientValue ((allCoeffs input.2)[j]) := by
    intro j
    have hne : 1 + j.val ≠ 0 := by omega
    simp [ρ, hne, j.isLt]
  have hcl := hclosed ρ (fun idx hidx => by
    rcases hidx with hlt | hge
    · omega
    · have hne0 : idx ≠ 0 := by omega
      have hnotlt : ¬ idx - 1 < (allCoeffs input.2).length := by rw [length_allCoeffs]; omega
      simp [ρ, hne0, hnotlt])
  have haRootDNF : evalDNF (isRootDNF 0 (P.map evalIP, wLo w, wHi w)) ρ :=
    (evalDNF_isRootDNF 0 _ ρ haValid.1 haValid.2.1).mpr hρ_a
  have hsysRootDNF : evalDNF (systemRootsAt 1 input.2) ρ :=
    (evalDNF_systemRootsAt_iff 1 input.2 ρ (fun p hp t ht => (hVS p hp t ht).2)).mpr hρ_c
  have hflag := hcl ⟨haRootDNF, hsysRootDNF⟩
  let vM : List (List MPoly) := (List.range k).map fun i =>
    (List.range n).map fun l => hornerIP 0 (((wVP w).getD i []).getD l [])
  let cM : List MPoly := (List.range n).map fun l => hornerIP 0 ((wCP w).getD l [])
  have hflag_iff := evalDNF_flagQuantDNF_iff n k 1 (1 + m₀) (1 + m₀ + 1) (1 + m₀ + 1 + n)
    input.2 vM cM (constNatM D) ρ
    (by simp [Nat.cast_pos.mpr hDpos])
    (by omega) (by omega) (by omega)
    (fun i hi l hl => by
      have hi' : i < vM.length := by simp [vM, hi]
      rw [List.getD_eq_getElem _ _ hi']
      simp only [vM, List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ (by simp [hl]), List.getElem_map, List.getElem_range]
      exact varsLtM_hornerIP (by omega) _)
    (fun l hl => by
      have hl' : l < cM.length := by simp [cM, hl]
      rw [List.getD_eq_getElem _ _ hl']
      simp only [cM, List.getElem_map, List.getElem_range]
      exact varsLtM_hornerIP (by omega) _)
    (varsLtM_constNat _ D)
    (fun p hp t ht => (hVS p hp t ht).1)
    hρ_c
  obtain ⟨h_ortho, h_perp, h_approx⟩ := hflag_iff.mp hflag
  let v : Fin k → Fin n → ℝ := fun i l =>
    ((toPolyZ (((wVP w).getD i.val []).getD l.val [])).map (Int.castRingHom ℝ)).eval α / (D : ℝ)
  let c : Fin n → ℝ := fun l =>
    ((toPolyZ ((wCP w).getD l.val [])).map (Int.castRingHom ℝ)).eval α / (D : ℝ)
  have hv_eq : ∀ i : Fin k, ∀ l : Fin n,
      evalM ((vM.getD i.val []).getD l.val zeroM) ρ / evalM (constNatM D) ρ = v i l := by
    intro i l
    have hi' : i.val < vM.length := by simp [vM, i.isLt]
    rw [List.getD_eq_getElem _ _ hi']
    simp only [vM, v, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simp [l.isLt]), List.getElem_map, List.getElem_range]
    simp [ρ]
  have hc_eq : ∀ l : Fin n,
      evalM (cM.getD l.val zeroM) ρ / evalM (constNatM D) ρ = c l := by
    intro l
    have hl' : l.val < cM.length := by simp [cM, l.isLt]
    rw [List.getD_eq_getElem _ _ hl']
    simp only [cM, c, List.getElem_map, List.getElem_range]
    simp [ρ]
  simp only [hv_eq, hc_eq] at h_ortho h_perp h_approx
  refine ⟨hVS, k, v, c, hkn, h_ortho, h_perp, h_approx, ?_⟩
  -- Integer annihilator soundness via unimodular U and nonzero minor S
  intro l hl
  let Umat : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => evalIP (((wU w).getD i.val []).getD j.val ipZero)
  let UinvMat : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => evalIP (((wUinv w).getD i.val []).getD j.val ipZero)
  have hUmat : Umat * UinvMat = 1 := by
    have := (isScaleIdMatMul_iff (wU w) (wUinv w) n 1).mp hUeq
    simpa [Umat, UinvMat] using this
  let M : Matrix (Fin (k * d)) (Fin n) ℚ :=
    Matrix.of fun rw j =>
      (evalIP ((((wVP w).getD (rw.val / d) []).getD j.val []).getD (rw.val % d) ipZero) : ℚ)
  let rowsF : Fin (n - r) → Fin (k * d) := fun i =>
    ⟨(wRows w).getD i.val 0, by
      by_cases hi : i.val < (wRows w).length
      · rw [List.getD_eq_getElem _ _ hi]
        exact hrowsOk _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]
        have : 0 < n - r := by have := i.isLt; omega
        omega⟩
  let colsF : Fin (n - r) → Fin n := fun j =>
    ⟨(wCols w).getD j.val 0, by
      by_cases hj : j.val < (wCols w).length
      · rw [List.getD_eq_getElem _ _ hj]
        exact hcolsOk _ (List.getElem_mem hj)
      · rw [List.getD_eq_default _ _ (by omega)]
        by_cases hn0 : 0 < n
        · exact hn0
        · have := j.isLt; omega⟩
  let SinvMat : Matrix (Fin (n - r)) (Fin (n - r)) ℤ :=
    Matrix.of fun i j => evalIP (((wSinv w).getD i.val []).getD j.val ipZero)
  have hSmat : (Matrix.of fun i j : Fin (n - r) => M (rowsF i) (colsF j)) *
      (SinvMat.map (Int.castRingHom ℚ)) = (wDS w : ℚ) • 1 := by
    have hSz := (isScaleIdMatMul_iff _ (wSinv w) (n - r) (wDS w)).mp hSeq
    ext i j
    have hij := congrArg (fun X : Matrix (Fin (n - r)) (Fin (n - r)) ℤ => (X i j : ℚ)) hSz
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply, Int.coe_castRingHom,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
      Int.cast_ite, Int.cast_natCast, Int.cast_zero, Int.cast_one] at hij ⊢
    rw [← hij]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    have hi' : i.val < ((List.range (n - r)).map fun i =>
        (List.range (n - r)).map fun j =>
          (((wVP w).getD ((wRows w).getD i 0 / d) []).getD
            ((wCols w).getD j 0) []).getD
            ((wRows w).getD i 0 % d) ipZero).length := by simp [i.isLt]
    have ht' : t.val < ((List.range (n - r)).map fun j =>
          (((wVP w).getD ((wRows w).getD i.val 0 / d) []).getD
            ((wCols w).getD j 0) []).getD
            ((wRows w).getD i.val 0 % d) ipZero).length := by simp [t.isLt]
    simp only [M, Matrix.of_apply, rowsF, colsF, List.getD_eq_getElem _ _ hi',
      List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ ht', List.getElem_map, List.getElem_range]
  have hannM : ∀ a : Fin r, M.mulVec (fun j => (Umat ⟨a.val, by omega⟩ j : ℚ)) = 0 := by
    intro a
    funext rw
    have hi : rw.val / d < k := Nat.div_lt_of_lt_mul (mul_comm k d ▸ rw.isLt)
    have ht : rw.val % d < d := Nat.mod_lt _ (by omega)
    unfold annVBool annVRow getIP2 getIP3 at hannV
    simp only [List.all_eq_true, List.mem_range] at hannV
    have hv := hannV a.val a.isLt (rw.val / d) hi (rw.val % d) ht
    simp only [ipEq_iff, evalIP_listSumIP, List.map_map, evalIP_zero] at hv
    simp only [Matrix.mulVec, dotProduct, M, Umat, Matrix.of_apply, Pi.zero_apply]
    rw [show (∑ x : Fin n, (evalIP ((((wVP w).getD (rw.val / d) []).getD x.val []).getD (rw.val % d) ipZero) : ℚ) *
        (evalIP (((wU w).getD a.val []).getD x.val ipZero) : ℚ)) =
      ((∑ x : Fin n, evalIP (((wU w).getD a.val []).getD x.val ipZero) *
        evalIP ((((wVP w).getD (rw.val / d) []).getD x.val []).getD (rw.val % d) ipZero) : ℤ) : ℚ) by
      push_cast; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _]
    rw [← list_range_sum_eq n (fun j => evalIP (((wU w).getD a.val []).getD j ipZero) *
          evalIP ((((wVP w).getD (rw.val / d) []).getD j []).getD (rw.val % d) ipZero))]
    have hfun : (evalIP ∘ fun j => ipMul (((wU w).getD a.val []).getD j ipZero)
          ((((wVP w).getD (rw.val / d) []).getD j []).getD (rw.val % d) ipZero)) =
        (fun j => evalIP (((wU w).getD a.val []).getD j ipZero) *
          evalIP ((((wVP w).getD (rw.val / d) []).getD j []).getD (rw.val % d) ipZero)) :=
      funext fun _ => evalIP_mul _ _
    rw [hfun] at hv
    rw [hv]; simp
  have hlM : M.mulVec (fun j => (l j : ℚ)) = 0 := by
    funext rw
    have hi : rw.val / d < k := Nat.div_lt_of_lt_mul (mul_comm k d ▸ rw.isLt)
    have ht : rw.val % d < d := Nat.mod_lt _ (by omega)
    let q : ℚ[X] := ∑ j : Fin n, Polynomial.C (l j : ℚ) *
      ((toPolyZ (((wVP w).getD (rw.val / d) []).getD j.val [])).map (Int.castRingHom ℚ))
    have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq_zero : Polynomial.aeval α q = 0 := by
      have hli := hl ⟨rw.val / d, hi⟩
      simp only [v, mul_div_assoc', ← Finset.sum_div, div_eq_zero_iff] at hli
      have hnum : (∑ j : Fin n, (l j : ℝ) *
          ((toPolyZ (((wVP w).getD (rw.val / d) []).getD j.val [])).map (Int.castRingHom ℝ)).eval α) = 0 :=
        hli.resolve_right hDne
      rw [show Polynomial.aeval α q =
          ∑ j : Fin n, (l j : ℝ) *
            ((toPolyZ (((wVP w).getD (rw.val / d) []).getD j.val [])).map (Int.castRingHom ℝ)).eval α by
        simp only [q, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_def,
          Polynomial.eval₂_map]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcomp : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
          RingHom.ext fun _ => by simp
        rw [hcomp, Polynomial.eval_map]
        exact congrArg (· * Polynomial.eval₂ (Int.castRingHom ℝ) α
          (toPolyZ (((wVP w).getD (rw.val / d) []).getD j.val [])))
          (by rw [Polynomial.eval₂_C]; simp)]
      exact hnum
    have hq_deg : q.natDegree < d := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (show (⊥ : ℕ) < d by change 0 < d; omega)).mpr ?_
      intro j _
      refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
      refine lt_of_le_of_lt (Polynomial.natDegree_map_le) ?_
      have hlen := hvpLenOk (rw.val / d) (List.mem_range.mpr hi) j.val (List.mem_range.mpr j.isLt)
      have hle := natDegree_toPolyZ_le (((wVP w).getD (rw.val / d) []).getD j.val [])
      omega
    have hq0 := poly_eq_zero_of_aeval_zero hPmonic hPdeg hPirr hαPoly q hq_deg hq_zero
    have hcoeff0 := congrArg (fun f : ℚ[X] => f.coeff (rw.val % d)) hq0
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      Int.coe_castRingHom, coeff_toPolyZ, Polynomial.coeff_zero] at hcoeff0
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
    convert hcoeff0 using 1
    refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
  obtain ⟨coeffs, hcoeffs⟩ := unimodular_ker_span Umat UinvMat hUmat M rowsF colsF SinvMat
    (wDS w) hDSpos hSmat hrn hannM l hlM
  refine ⟨∑ a : Fin r, coeffs a * evalIP ((wZ w).getD a.val ipZero), ?_⟩
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_a : ∀ a : Fin r, ∑ j : Fin n, (Umat ⟨a.val, by omega⟩ j : ℝ) * c j =
      (evalIP ((wZ w).getD a.val ipZero) : ℝ) := by
    intro a
    have hpoly : ∑ j : Fin n, Polynomial.C (Umat ⟨a.val, by omega⟩ j) *
        toPolyZ ((wCP w).getD j.val []) =
        Polynomial.C ((D : ℤ) * evalIP ((wZ w).getD a.val ipZero)) := by
      ext t
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, coeff_toPolyZ,
        Polynomial.coeff_C]
      by_cases ht : t < d
      · unfold annCBool annCRow ipDot ipDotRow annCRHS getIP2 at hannC
        simp only [List.all_eq_true, List.mem_range] at hannC
        have hv := hannC a.val a.isLt t ht
        simp only [ipEq_iff, evalIP_listSumIP, List.map_map] at hv
        rw [show (∑ j : Fin n, Umat ⟨a.val, by omega⟩ j * evalIP (((wCP w).getD j.val []).getD t ipZero)) =
          ((List.range n).map fun j => evalIP (((wU w).getD a.val []).getD j ipZero) *
            evalIP (((wCP w).getD j []).getD t ipZero)).sum by rw [list_range_sum_eq n _]; rfl]
        rw [show ((List.range n).map fun j => evalIP (((wU w).getD a.val []).getD j ipZero) *
            evalIP (((wCP w).getD j []).getD t ipZero)).sum =
          evalIP (if t = 0 then (D, 0) else ipZero) *
            (if t = 0 then evalIP ((wZ w).getD a.val ipZero) else 1) by
          have hfun : (evalIP ∘ fun j => ipMul (((wU w).getD a.val []).getD j ipZero)
              (((wCP w).getD j []).getD t ipZero)) =
            (fun j => evalIP (((wU w).getD a.val []).getD j ipZero) *
              evalIP (((wCP w).getD j []).getD t ipZero)) :=
            funext fun _ => evalIP_mul _ _
          rw [hfun] at hv
          rw [hv]
          by_cases h0 : t = 0
          · subst h0; simp only [↓reduceIte, ipMul, evalIP, Nat.cast_add, Nat.cast_mul, Nat.cast_zero, zero_mul, add_zero]; ring
          · simp only [h0, ↓reduceIte, evalIP, ipZero, Nat.cast_zero, sub_self, zero_mul]]
        by_cases h0 : t = 0 <;> simp [h0, evalIP, ipZero]
      · have hne0 : t ≠ 0 := by omega
        rw [if_neg hne0]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hlen := hcpLenOk j.val (List.mem_range.mpr j.isLt)
        rw [List.getD_eq_default _ _ (by omega), evalIP_zero, mul_zero]
    have hev := congrArg (fun f : ℤ[X] => (f.map (Int.castRingHom ℝ)).eval α) hpoly
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at hev
    simp only [c, mul_div_assoc', ← Finset.sum_div, div_eq_iff hDne]
    push_cast at hev ⊢
    linarith
  calc ∑ j : Fin n, (l j : ℝ) * c j
      = ∑ j : Fin n, (∑ a : Fin r, (coeffs a : ℝ) * (Umat ⟨a.val, by omega⟩ j : ℝ)) * c j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; exact_mod_cast hcoeffs j
    _ = ∑ a : Fin r, (coeffs a : ℝ) * ∑ j : Fin n, (Umat ⟨a.val, by omega⟩ j : ℝ) * c j := by
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
    _ = ∑ a : Fin r, (coeffs a : ℝ) * (evalIP ((wZ w).getD a.val ipZero) : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => by rw [hc_a a]
    _ = ((∑ a : Fin r, coeffs a * evalIP ((wZ w).getD a.val ipZero) : ℤ) : ℝ) := by
        push_cast; rfl
/-! ### Part 5: Completeness bridge (`exists_witness_of_flag`) and `OMA.solution` -/
private lemma monicIrredBool_complete {P : ℤ[X]} {pTail : List IntPair}
    (hP_eq : P = toPolyZ (pTail ++ [ipOne]))
    (hdeg_pos : 1 ≤ pTail.length)
    (hirr : Irreducible (P.map (Int.castRingHom ℚ))) :
    monicIrredBool pTail = true := by
  unfold monicIrredBool
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨hdeg_pos, fun aDeg haDeg => ?_⟩
  by_cases h0 : aDeg = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, Bool.not_eq_true', List.any_eq_false]
    intro aTail haTail hinner
    obtain ⟨bTail, hbTail, hfac'⟩ := List.any_eq_true.mp hinner
    have haLen : aTail.length = aDeg := (mem_allIPLists_iff _ _ _).mp haTail |>.1
    have hbLen : bTail.length = pTail.length - aDeg := (mem_allIPLists_iff _ _ _).mp hbTail |>.1
    let A : ℤ[X] := toPolyZ (aTail ++ [ipOne])
    let B : ℤ[X] := toPolyZ (bTail ++ [ipOne])
    have hmulZ : A * B = P := by
      have := (polyEqIP_iff _ _).mp hfac'
      rw [toPolyZ_polyMulIP] at this
      rw [hP_eq]; exact this
    have hmulQ : A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ) =
        P.map (Int.castRingHom ℚ) := by
      rw [← Polynomial.map_mul, hmulZ]
    have hA_deg : (A.map (Int.castRingHom ℚ)).natDegree = aDeg := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        toPolyZ_concat_one_natDegree, haLen]
    have hB_deg : (B.map (Int.castRingHom ℚ)).natDegree = pTail.length - aDeg := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        toPolyZ_concat_one_natDegree, hbLen]
    rcases hirr.isUnit_or_isUnit hmulQ.symm with hAu | hBu
    · have := Polynomial.natDegree_eq_zero_of_isUnit hAu
      omega
    · have := Polynomial.natDegree_eq_zero_of_isUnit hBu
      omega
private def maxVarM (p : MPoly) : ℕ :=
  p.foldl (fun acc t => max acc t.1.length) 0
private def maxVarDNF (d : DNF) : ℕ :=
  d.foldl (fun acc c => max acc (c.foldl (fun a lit => max a (maxVarM lit.1)) 0)) 0
private lemma length_le_maxVarM {p : MPoly} {t : List ℕ × IntPair} (ht : t ∈ p) :
    t.1.length ≤ maxVarM p := by
  unfold maxVarM
  have hfl : ∀ (l : List (List ℕ × IntPair)) (acc : ℕ),
      acc ≤ l.foldl (fun a x => max a x.1.length) acc ∧
      ∀ x ∈ l, x.1.length ≤ l.foldl (fun a y => max a y.1.length) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc x.1.length)
      refine ⟨le_trans (le_max_left _ _) h1, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hys
      · exact le_trans (le_max_right _ _) h1
      · exact h2 y hys
  exact (hfl p 0).2 t ht
private lemma maxVarM_le_maxVarDNF {d : DNF} {c : Clause} {lit : MPoly × ℕ}
    (hc : c ∈ d) (hl : lit ∈ c) : maxVarM lit.1 ≤ maxVarDNF d := by
  unfold maxVarDNF
  have hcl : ∀ (l : Clause) (acc : ℕ),
      acc ≤ l.foldl (fun a x => max a (maxVarM x.1)) acc ∧
      ∀ x ∈ l, maxVarM x.1 ≤ l.foldl (fun a y => max a (maxVarM y.1)) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc (maxVarM x.1))
      refine ⟨le_trans (le_max_left _ _) h1, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hys
      · exact le_trans (le_max_right _ _) h1
      · exact h2 y hys
  have hdl : ∀ (l : DNF) (acc : ℕ),
      acc ≤ l.foldl (fun a x => max a (x.foldl (fun b y => max b (maxVarM y.1)) 0)) acc ∧
      ∀ x ∈ l, x.foldl (fun b y => max b (maxVarM y.1)) 0 ≤
        l.foldl (fun a y => max a (y.foldl (fun b z => max b (maxVarM z.1)) 0)) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc (x.foldl (fun b y => max b (maxVarM y.1)) 0))
      refine ⟨le_trans (le_max_left _ _) h1, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hys
      · exact le_trans (le_max_right _ _) h1
      · exact h2 y hys
  exact le_trans ((hcl c 0).2 lit hl) ((hdl d 0).2 c hc)
private noncomputable def monToMv (N : ℕ) (e : List ℕ) : MvPolynomial (Fin N) ℤ :=
  ∏ i ∈ Finset.range e.length,
    if hi : i < N then MvPolynomial.X ⟨i, hi⟩ ^ (e.getD i 0) else 1
private noncomputable def mpolyToMv (N : ℕ) (p : MPoly) : MvPolynomial (Fin N) ℤ :=
  (p.map fun t => MvPolynomial.C (evalIP t.2) * monToMv N t.1).sum
private lemma eval₂_mpolyToMv (N : ℕ) (p : MPoly) (ρ : Fin N → ℝ) (hvar : maxVarM p ≤ N) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ (mpolyToMv N p) =
      evalM p (fun i => if hi : i < N then ρ ⟨i, hi⟩ else 0) := by
  let ρ' : ℕ → ℝ := fun i => if hi : i < N then ρ ⟨i, hi⟩ else 0
  unfold mpolyToMv evalM
  have hsum : ∀ (l : List (List ℕ × IntPair)),
      (∀ t ∈ l, t.1.length ≤ N) →
      MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ
        (l.map fun t => MvPolynomial.C (evalIP t.2) * monToMv N t.1).sum =
      (l.map fun t => evalZ t.2 * evalMon t.1 ρ').sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_C, Int.coe_castRingHom]
      refine congrArg₂ (· + ·) ?_ (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
      rw [evalZ_eq_cast_evalIP]; congr 1
      unfold monToMv evalMon
      rw [MvPolynomial.eval₂_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hlt : i < N := lt_of_lt_of_le (Finset.mem_range.mp hi) (hl t List.mem_cons_self)
      simp [hlt, ρ']
  exact hsum p fun t ht => le_trans (length_le_maxVarM ht) hvar
private lemma evalDNF_eval_eq_mv {N : ℕ} {d : DNF} {ρ : Fin N → ℝ} (hN : maxVarDNF d ≤ N)
    (h : evalDNF d (fun i => if hi : i < N then ρ ⟨i, hi⟩ else 0)) :
    ∃ c ∈ d,
      (∀ l ∈ c.map (fun lit => (mpolyToMv N lit.1, lit.2)),
        (l.2 = 0 ∧ MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ l.1 = 0) ∨
        (l.2 = 1 ∧ 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ l.1) ∨
        (l.2 = 2 ∧ MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ l.1 < 0)) ∧
      (∀ ρ' : Fin N → ℝ,
        (∀ l ∈ c.map (fun lit => (mpolyToMv N lit.1, lit.2)),
          (l.2 = 0 ∧ MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ' l.1 = 0) ∨
          (l.2 = 1 ∧ 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ' l.1) ∨
          (l.2 = 2 ∧ MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ' l.1 < 0)) →
        evalDNF d (fun i => if hi : i < N then ρ' ⟨i, hi⟩ else 0)) := by
  obtain ⟨c, hc, hceval⟩ := h
  refine ⟨c, hc, ?_, ?_⟩
  · intro l hl
    obtain ⟨lit, hlit, rfl⟩ := List.mem_map.mp hl
    have hs : realSign (evalM lit.1 (fun i => if hi : i < N then ρ ⟨i, hi⟩ else 0)) = lit.2 :=
      hceval lit hlit
    rw [← eval₂_mpolyToMv N lit.1 ρ (le_trans (maxVarM_le_maxVarDNF hc hlit) hN)] at hs
    have hlt3 := realSign_lt_three (MvPolynomial.eval₂ (Int.castRingHom ℝ) ρ (mpolyToMv N lit.1))
    rw [hs] at hlt3
    match h2 : lit.2 with
    | 0 => left; exact ⟨rfl, (realSign_eq_zero_iff _).mp (h2 ▸ hs)⟩
    | 1 => right; left; exact ⟨rfl, (realSign_eq_one_iff _).mp (h2 ▸ hs)⟩
    | 2 => right; right; exact ⟨rfl, (realSign_eq_two_iff _).mp (h2 ▸ hs)⟩
    | m + 3 => omega
  · intro ρ' hρ'
    refine ⟨c, hc, fun lit hlit => ?_⟩
    have hmem := hρ' (mpolyToMv N lit.1, lit.2) (List.mem_map_of_mem hlit)
    dsimp only at hmem
    rw [eval₂_mpolyToMv N lit.1 ρ' (le_trans (maxVarM_le_maxVarDNF hc hlit) hN)] at hmem
    rcases hmem with ⟨h0, heq⟩ | ⟨h1, hpos⟩ | ⟨h2, hneg⟩
    · unfold evalLit; rw [h0]; exact (realSign_eq_zero_iff _).mpr heq
    · unfold evalLit; rw [h1]; exact (realSign_eq_one_iff _).mpr hpos
    · unfold evalLit; rw [h2]; exact (realSign_eq_two_iff _).mpr hneg
private lemma isScaleIdMatMul_of_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (s : ℕ)
    (h : A * B = (s : ℤ) • 1) :
    isScaleIdMatMul
      ((List.range n).map fun i => (List.range n).map fun j =>
        if hi : i < n then if hj : j < n then intToIP (A ⟨i, hi⟩ ⟨j, hj⟩) else ipZero else ipZero)
      ((List.range n).map fun i => (List.range n).map fun j =>
        if hi : i < n then if hj : j < n then intToIP (B ⟨i, hi⟩ ⟨j, hj⟩) else ipZero else ipZero)
      n s = true := by
  rw [isScaleIdMatMul_iff]
  ext i j
  have hij := congrArg (fun X : Matrix (Fin n) (Fin n) ℤ => X i j) h
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hij ⊢
  rw [← hij]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hget : ∀ (M : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n),
      evalIP ((((List.range n).map fun x => (List.range n).map fun y =>
        if hx : x < n then if hy : y < n then intToIP (M ⟨x, hx⟩ ⟨y, hy⟩) else ipZero else ipZero).getD a.val []).getD b.val ipZero) =
      M a b := by
    intro M a b
    have haL : a.val < ((List.range n).map fun x => (List.range n).map fun y =>
        if hx : x < n then if hy : y < n then intToIP (M ⟨x, hx⟩ ⟨y, hy⟩) else ipZero else ipZero).length := by
      simp [a.isLt]
    rw [List.getD_eq_getElem _ _ haL]
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simp [b.isLt])]
    simp only [List.getElem_map, List.getElem_range, a.isLt, b.isLt, ↓reduceDIte, evalIP_intToIP]
  rw [hget A i t, hget B t j]
private lemma eval_toPolyZ_eq_foldr (as : List IntPair) (x : ℝ) :
    as.foldr (fun c y => evalZ c + x * y) 0 = ((toPolyZ as).map (Int.castRingHom ℝ)).eval x := by
  induction as with
  | nil => simp [toPolyZ]
  | cons a bs ih =>
    simp only [List.foldr_cons, toPolyZ, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_mul, Polynomial.map_X, Int.coe_castRingHom, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    rw [evalZ_eq_cast_evalIP]
    exact congrArg ((evalIP a : ℝ) + x * ·) ih
private lemma eval_map_evalIP_eq_foldr (as : List IntPair) (x : ℝ) :
    (as.map evalIP).foldr (fun (c : ℤ) (y : ℝ) => (c : ℝ) + x * y) 0 =
      ((toPolyZ as).map (Int.castRingHom ℝ)).eval x := by
  rw [← eval_toPolyZ_eq_foldr]
  induction as with
  | nil => simp
  | cons a bs ih => simp [ih]
private lemma eval_do_evalIP_eq_foldr (as : List IntPair) (x : ℝ) :
    (List.foldr (fun c y => c + x * y) 0 (do let a ← as.map evalIP; pure (a : ℝ))) =
      ((toPolyZ as).map (Int.castRingHom ℝ)).eval x := by
  rw [← eval_map_evalIP_eq_foldr]
  induction as with
  | nil => simp
  | cons a bs ih =>
    change (evalIP a : ℝ) + x * (List.foldr (fun c y => c + x * y) 0 (do let a ← bs.map evalIP; pure (a : ℝ))) =
      (evalIP a : ℝ) + x * (bs.map evalIP).foldr (fun (c : ℤ) (y : ℝ) => (c : ℝ) + x * y) 0
    rw [ih]
private lemma poly_to_ipList_eq (f : ℤ[X]) (d : ℕ) (hd : f.natDegree < d) :
    let l : List IntPair := (List.range d).map fun t => intToIP (f.coeff t)
    l.length = d ∧ toPolyZ l = f := by
  intro l
  refine ⟨by simp [l], ?_⟩
  ext t
  rw [coeff_toPolyZ]
  by_cases ht : t < d
  · rw [List.getD_eq_getElem _ _ (by simp [l, ht])]
    simp only [l, List.getElem_map, List.getElem_range, evalIP_intToIP]
  · rw [List.getD_eq_default _ _ (by simp [l]; omega), evalIP_zero]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
private lemma matToIP_getD {n : ℕ} (A : Fin n → Fin n → ℤ) (a j : ℕ) (ha : a < n) (hj : j < n) :
    evalIP ((((List.range n).map fun i => (List.range n).map fun j =>
      if hi : i < n then if hj : j < n then intToIP (A ⟨i, hi⟩ ⟨j, hj⟩) else ipZero else ipZero).getD a []).getD j ipZero) =
      A ⟨a, ha⟩ ⟨j, hj⟩ := by
  have haL : a < ((List.range n).map fun i => (List.range n).map fun j =>
      if hi : i < n then if hj : j < n then intToIP (A ⟨i, hi⟩ ⟨j, hj⟩) else ipZero else ipZero).length := by
    simp only [List.length_map, List.length_range]; exact ha
  rw [List.getD_eq_getElem _ _ haL, List.getElem_map, List.getElem_range]
  have hjL : j < ((List.range n).map fun j =>
      if hi : a < n then if hj : j < n then intToIP (A ⟨a, hi⟩ ⟨j, hj⟩) else ipZero else ipZero).length := by
    simp only [List.length_map, List.length_range]; exact hj
  rw [List.getD_eq_getElem _ _ hjL, List.getElem_map, List.getElem_range,
    dif_pos ha, dif_pos hj, evalIP_intToIP]
private lemma exists_witness_of_flag (input : SystemCode)
    (hVS : ValidSystem input) (k : ℕ)
    (v₀ : Fin k → Fin input.1 → ℝ) (c₀ : Fin input.1 → ℝ)
    (hkn : k ≤ input.1)
    (h_ortho : ∀ i j, (∑ l, v₀ i l * v₀ j l) = if i = j then 1 else 0)
    (h_perp : ∀ i, ∑ l, v₀ i l * c₀ l = 0)
    (h_approx : ∀ T : ℝ, 1 < T →
      ∃ (x : Fin input.1 → ℝ) (t : Fin k → ℝ),
        (∀ p ∈ input.2, evaluate p x = 0) ∧
        (∑ l, (x l - c₀ l - ∑ i, t i * v₀ i l) ^ 2) < (1 / T) ^ 2 ∧
        (∀ i, T < t i) ∧
        ∀ i j, i.val + 1 = j.val → T * t j < t i)
    (h_int : ∀ l : Fin input.1 → ℤ, (∀ i, ∑ j, (l j : ℝ) * v₀ i j = 0) →
      ∃ z : ℤ, ∑ j, (l j : ℝ) * c₀ j = (z : ℝ)) :
    ∃ w : Witness, checkWitness input w = true := by
  let n := input.1
  let m₀ := countTerms input.2
  -- Step 1: Unimodular basis U of the saturated annihilator lattice Λ ⊆ ℤ^n
  obtain ⟨r, U, Uinv, z, hrn, hUUinv, hUv0, hUc0, hUspan⟩ :=
    Mo53609Part4.exists_unimodular_ann_basis v₀ c₀ h_int
  -- Step 2: Quantifier-free DNF encoding `(a, v, c)` satisfying the flag and annihilator equations
  let vOff := m₀
  let cOff := m₀ + k * n
  let TVar := m₀ + k * n + n
  let xOff := TVar + 1
  let tOff := xOff + n
  let vVarM : List (List MPoly) := (List.range k).map fun i =>
    (List.range n).map fun l => varM (vOff + i * n + l)
  let cVarM : List MPoly := (List.range n).map fun l => varM (cOff + l)
  let Uget : ℕ → ℕ → ℤ := fun a j =>
    if ha : a < n then if hj : j < n then U ⟨a, ha⟩ ⟨j, hj⟩ else 0 else 0
  let zget : ℕ → ℤ := fun a => if ha : a < r then z ⟨a, ha⟩ else 0
  let annVDNF : DNF := allAndDNF ((List.range r).map fun a =>
    allAndDNF ((List.range k).map fun i =>
      eq0DNF (sumM ((List.range n).map fun j =>
        mulM (constIPM (intToIP (Uget a j))) (varM (vOff + i * n + j))))))
  let annCDNF : DNF := allAndDNF ((List.range r).map fun a =>
    eq0DNF (subM
      (sumM ((List.range n).map fun j =>
        mulM (constIPM (intToIP (Uget a j))) (varM (cOff + j))))
      (constIPM (intToIP (zget a)))))
  let flagDNF : DNF := andDNF (systemRootsAt 0 input.2)
    (andDNF (flagQuantDNF n k 0 TVar xOff tOff input.2 vVarM cVarM oneM)
      (andDNF annVDNF annCDNF))
  let N := max TVar (maxVarDNF flagDNF)
  have hTVarN : TVar ≤ N := le_max_left _ _
  have hmaxN : maxVarDNF flagDNF ≤ N := le_max_right _ _
  let ρ₀ : Fin N → ℝ := fun idx =>
    if h1 : idx.val < m₀ then
      coefficientValue ((allCoeffs input.2)[idx.val]'(by rw [length_allCoeffs]; exact h1))
    else if h2 : idx.val < m₀ + k * n then
      let off := idx.val - m₀
      have hn_pos : 0 < n := by
        by_contra h0; push Not at h0; simp [Nat.le_zero.mp h0] at h2; omega
      v₀ ⟨off / n, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
        ⟨off % n, Nat.mod_lt _ hn_pos⟩
    else if h3 : idx.val < m₀ + k * n + n then
      c₀ ⟨idx.val - (m₀ + k * n), by omega⟩
    else 0
  let extρ : (Fin N → ℝ) → ℕ → ℝ := fun ρ i => if hi : i < N then ρ ⟨i, hi⟩ else 0
  have hv_bound' : ∀ (i : Fin k) (l : Fin n), vOff + i.val * n + l.val < N := fun i l => by
    have : i.val * n + l.val < k * n :=
      calc i.val * n + l.val < i.val * n + n := Nat.add_lt_add_left l.isLt _
        _ = (i.val + 1) * n := by ring
        _ ≤ k * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
    omega
  have hext_v : ∀ (ρ : Fin N → ℝ) (i : Fin k) (l : Fin n),
      evalM ((vVarM.getD i.val []).getD l.val zeroM) (extρ ρ) / evalM oneM (extρ ρ) =
        ρ ⟨vOff + i.val * n + l.val, hv_bound' i l⟩ := by
    intro ρ i l
    have hi' : i.val < vVarM.length := by simp [vVarM, i.isLt]
    rw [List.getD_eq_getElem vVarM [] hi']
    have hrow : vVarM[i.val]'hi' = (List.range n).map fun l => varM (vOff + i.val * n + l) := by
      simp [vVarM]
    rw [hrow, List.getD_eq_getElem _ _ (by simp [l.isLt])]
    simp only [List.getElem_map, List.getElem_range, evalM_var, evalM_one, div_one, extρ,
      hv_bound' i l, ↓reduceDIte]
  have hext_c : ∀ (ρ : Fin N → ℝ) (l : Fin n),
      evalM (cVarM.getD l.val zeroM) (extρ ρ) / evalM oneM (extρ ρ) =
        ρ ⟨cOff + l.val, by omega⟩ := by
    intro ρ l
    rw [List.getD_eq_getElem _ _ (by simp [cVarM, l.isLt])]
    simp only [cVarM, List.getElem_map, List.getElem_range, evalM_var, evalM_one, div_one, extρ]
    have hlt : cOff + l.val < N := by omega
    simp [hlt]
  have hρ₀_c : ∀ j : Fin (allCoeffs input.2).length,
      extρ ρ₀ (0 + j.val) = coefficientValue ((allCoeffs input.2)[j]) := by
    intro j
    have hj : j.val < m₀ := j.isLt.trans_eq (length_allCoeffs input.2)
    have hjN : j.val < N := by omega
    simp only [zero_add, extρ, hjN, ↓reduceDIte, ρ₀, hj]
    rfl
  have hv_bound : ∀ (i : Fin k) (l : Fin n), i.val * n + l.val < k * n := fun i l =>
    calc i.val * n + l.val < i.val * n + n := Nat.add_lt_add_left l.isLt _
      _ = (i.val + 1) * n := by ring
      _ ≤ k * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
  have hρ₀_v : ∀ (i : Fin k) (l : Fin n),
      ρ₀ ⟨vOff + i.val * n + l.val, by have := hv_bound i l; omega⟩ = v₀ i l := by
    intro i l
    have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le l.val) l.isLt
    have h1 : ¬ (vOff + i.val * n + l.val < m₀) := by omega
    have h2 : vOff + i.val * n + l.val < m₀ + k * n := by
      have : i.val * n + l.val < k * n := by
        calc i.val * n + l.val < i.val * n + n := Nat.add_lt_add_left l.isLt _
          _ = (i.val + 1) * n := by ring
          _ ≤ k * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
      omega
    have hdiv : (i.val * n + l.val) / n = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn_pos, Nat.div_eq_of_lt l.isLt, zero_add]
    have hmod : (i.val * n + l.val) % n = l.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l.isLt]
    dsimp only [ρ₀]
    rw [dif_neg h1, dif_pos h2]
    have heq_sub : vOff + i.val * n + l.val - m₀ = i.val * n + l.val := by dsimp [vOff]; omega
    exact congrArg₂ v₀ (Fin.ext (by simp only [heq_sub, hdiv])) (Fin.ext (by simp only [heq_sub, hmod]))
  have hρ₀_c0 : ∀ l : Fin n, ρ₀ ⟨cOff + l.val, by omega⟩ = c₀ l := by
    intro l
    have h1 : ¬ (cOff + l.val < m₀) := by omega
    have h2 : ¬ (cOff + l.val < m₀ + k * n) := by omega
    have h3 : cOff + l.val < m₀ + k * n + n := by omega
    dsimp only [ρ₀]
    rw [dif_neg h1, dif_neg h2, dif_pos h3]
    congr 1; exact Fin.ext (by dsimp [cOff]; omega)
  have hv_lt : ∀ i < k, ∀ l < n, VarsLtM TVar ((vVarM.getD i []).getD l zeroM) := by
    intro i hi l hl
    have hi' : i < vVarM.length := by simp [vVarM, hi]
    rw [List.getD_eq_getElem vVarM [] hi']
    have hrow : vVarM[i]'hi' = (List.range n).map fun l => varM (vOff + i * n + l) := by
      simp [vVarM]
    rw [hrow, List.getD_eq_getElem _ _ (by simp [hl])]
    simp only [List.getElem_map, List.getElem_range]
    refine varsLtM_var ?_
    have : i * n + l < k * n :=
      calc i * n + l < i * n + n := Nat.add_lt_add_left hl _
        _ = (i + 1) * n := by ring
        _ ≤ k * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi)
    omega
  have hc_lt : ∀ l < n, VarsLtM TVar (cVarM.getD l zeroM) := by
    intro l hl
    rw [List.getD_eq_getElem _ _ (by simp [cVarM, hl])]
    simp only [cVarM, List.getElem_map, List.getElem_range]
    exact varsLtM_var (by omega)
  have hflag0 : evalDNF flagDNF (extρ ρ₀) := by
    unfold flagDNF
    rw [evalDNF_and, evalDNF_and, evalDNF_and]
    refine ⟨(evalDNF_systemRootsAt_iff 0 input.2 _ (fun p hp t ht => (hVS p hp t ht).2)).mpr hρ₀_c,
      ?_, ?_, ?_⟩
    · have hiff := evalDNF_flagQuantDNF_iff n k 0 TVar xOff tOff input.2 vVarM cVarM oneM (extρ ρ₀)
        (by simp) (by omega) (by omega) (by omega) hv_lt hc_lt (by intro t ht; simp [oneM] at ht; subst ht; simp)
        (fun p hp t ht => (hVS p hp t ht).1) hρ₀_c
      refine hiff.mpr ?_
      simp only [hext_v, hext_c, hρ₀_v, hρ₀_c0]
      exact ⟨h_ortho, h_perp, h_approx⟩
    · unfold annVDNF; rw [evalDNF_allAndDNF]
      intro d₁ hd₁
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd₁
      replace ha := List.mem_range.mp ha
      rw [evalDNF_allAndDNF]
      intro d₂ hd₂
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd₂
      replace hi := List.mem_range.mp hi
      simp only [evalDNF_eq0, evalM_sumM, List.map_map]
      have hfun : ((fun p => evalM p (extρ ρ₀)) ∘ fun j =>
          mulM (constIPM (intToIP (Uget a j))) (varM (vOff + i * n + j))) =
        (fun j => (Uget a j : ℝ) * extρ ρ₀ (vOff + i * n + j)) :=
        funext fun j => by simp [evalM_mul, evalM_constIPM, evalM_var, evalIP_intToIP]
      rw [hfun, list_range_sum_eq n _]
      have heq := hUv0 ⟨a, ha⟩ ⟨i, hi⟩
      convert heq using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have han : a < n := by omega
      have hlt : vOff + i * n + j.val < N := hv_bound' ⟨i, hi⟩ j
      simp only [Uget, han, j.isLt, ↓reduceDIte, extρ, hlt]
      rw [hρ₀_v ⟨i, hi⟩ j]
    · simp only [annCDNF, evalDNF_allAndDNF, List.mem_map, List.mem_range]
      rintro _ ⟨a, ha, rfl⟩
      simp only [evalDNF_eq0, evalM_sub, evalM_sumM, evalM_constIPM, evalIP_intToIP, List.map_map]
      have hfun : ((fun p => evalM p (extρ ρ₀)) ∘ fun j =>
          mulM (constIPM (intToIP (Uget a j))) (varM (cOff + j))) =
        (fun j => (Uget a j : ℝ) * extρ ρ₀ (cOff + j)) :=
        funext fun j => by simp [evalM_mul, evalM_constIPM, evalM_var, evalIP_intToIP]
      rw [hfun, list_range_sum_eq n _]
      have han : a < n := by omega
      have heq := hUc0 ⟨a, ha⟩
      have hsum : (∑ j : Fin n, (Uget a j.val : ℝ) * extρ ρ₀ (cOff + j.val)) =
          ∑ j : Fin n, (U ⟨a, han⟩ j : ℝ) * c₀ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlt : cOff + j.val < N := by omega
        simp only [Uget, han, j.isLt, ↓reduceDIte, extρ, hlt]
        rw [hρ₀_c0 j]
      rw [hsum, heq]
      simp [zget, ha]
  -- Step 3: Extract active clause C and specialize to a real-algebraic point ρ₁
  obtain ⟨cls, hcls_mem, hcls_sat, hcls_suff⟩ := evalDNF_eval_eq_mv hmaxN hflag0
  let vIdx : Fin k → Fin n → Fin N := fun i l =>
    ⟨vOff + i.val * n + l.val, by
      have : i.val * n + l.val < k * n := by
        calc i.val * n + l.val < i.val * n + n := Nat.add_lt_add_left l.isLt _
          _ = (i.val + 1) * n := by ring
          _ ≤ k * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
      omega⟩
  obtain ⟨ρ₁, hρ₁_alg, hρ₁_sat, hpres⟩ :=
    Mo53609Part4.exists_real_algebraic_clause_point
      (cls.map fun lit => (mpolyToMv N lit.1, lit.2)) ρ₀ hcls_sat vIdx
  have hflag1 : evalDNF flagDNF (extρ ρ₁) := hcls_suff ρ₁ hρ₁_sat
  unfold flagDNF at hflag1
  rw [evalDNF_and, evalDNF_and, evalDNF_and] at hflag1
  obtain ⟨hsys1, hfq1, hannV1, hannC1⟩ := hflag1
  have hρ₁_c : ∀ j : Fin (allCoeffs input.2).length,
      extρ ρ₁ (0 + j.val) = coefficientValue ((allCoeffs input.2)[j]) :=
    (evalDNF_systemRootsAt_iff 0 input.2 _ (fun p hp t ht => (hVS p hp t ht).2)).mp hsys1
  have hfq1_res := (evalDNF_flagQuantDNF_iff n k 0 TVar xOff tOff input.2 vVarM cVarM oneM (extρ ρ₁)
    (by simp) (by omega) (by omega) (by omega) hv_lt hc_lt
    (by intro t ht; simp [oneM] at ht; subst ht; simp)
    (fun p hp t ht => (hVS p hp t ht).1) hρ₁_c).mp hfq1
  simp only [hext_v, hext_c] at hfq1_res
  let v₁ : Fin k → Fin n → ℝ := fun i l => ρ₁ (vIdx i l)
  let c₁ : Fin n → ℝ := fun l => ρ₁ ⟨cOff + l.val, by omega⟩
  have hUv1 : ∀ a : Fin r, ∀ i : Fin k, ∑ j : Fin n, (U ⟨a.val, lt_of_lt_of_le a.isLt hrn⟩ j : ℝ) * v₁ i j = 0 := by
    intro a i
    unfold annVDNF at hannV1
    rw [evalDNF_allAndDNF] at hannV1
    have h1 := hannV1 _ (List.mem_map.mpr ⟨a.val, List.mem_range.mpr a.isLt, rfl⟩)
    rw [evalDNF_allAndDNF] at h1
    have h2 := h1 _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
    simp only [evalDNF_eq0, evalM_sumM, List.map_map] at h2
    have hfun : ((fun p => evalM p (extρ ρ₁)) ∘ fun j =>
        mulM (constIPM (intToIP (Uget a.val j))) (varM (vOff + i.val * n + j))) =
      (fun j => (Uget a.val j : ℝ) * extρ ρ₁ (vOff + i.val * n + j)) :=
      funext fun j => by simp [evalM_mul, evalM_constIPM, evalM_var, evalIP_intToIP]
    rw [hfun, list_range_sum_eq n _] at h2
    have hsum : (∑ j : Fin n, (Uget a.val j.val : ℝ) * extρ ρ₁ (vOff + i.val * n + j.val)) =
        ∑ j : Fin n, (U ⟨a.val, lt_of_lt_of_le a.isLt hrn⟩ j : ℝ) * v₁ i j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have han : a.val < n := lt_of_lt_of_le a.isLt hrn
      have hlt : vOff + i.val * n + j.val < N := hv_bound' i j
      dsimp only [Uget, extρ, v₁, vIdx]
      rw [dif_pos han, dif_pos j.isLt, dif_pos hlt]
    rwa [hsum] at h2
  have hUc1 : ∀ a : Fin r, ∑ j : Fin n, (U ⟨a.val, by omega⟩ j : ℝ) * c₁ j = (z a : ℝ) := by
    intro a
    simp only [annCDNF, evalDNF_allAndDNF, List.mem_map, List.mem_range] at hannC1
    have h1 := hannC1 _ ⟨a.val, a.isLt, rfl⟩
    simp only [evalDNF_eq0, evalM_sub, evalM_sumM, evalM_constIPM, evalIP_intToIP, List.map_map] at h1
    have hfun : ((fun p => evalM p (extρ ρ₁)) ∘ fun j =>
        mulM (constIPM (intToIP (Uget a.val j))) (varM (cOff + j))) =
      (fun j => (Uget a.val j : ℝ) * extρ ρ₁ (cOff + j)) :=
      funext fun j => by simp [evalM_mul, evalM_constIPM, evalM_var, evalIP_intToIP]
    rw [hfun, list_range_sum_eq n _] at h1
    have hsum : (∑ j : Fin n, (Uget a.val j.val : ℝ) * extρ ρ₁ (cOff + j.val)) =
        ∑ j : Fin n, (U ⟨a.val, by omega⟩ j : ℝ) * c₁ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have han : a.val < n := by omega
      have hlt : cOff + j.val < N := by omega
      simp only [Uget, han, j.isLt, ↓reduceDIte, extρ, hlt]
      rfl
    rw [hsum] at h1
    simp only [zget, a.isLt, ↓reduceDIte] at h1
    linarith
  -- Step 4: Primitive element for `ρ₁`
  obtain ⟨P, α, lo, hi, D, ps, hPmonic, hPdeg_pos, hPirr, hlo_pos, hhi_pos,
      hα_in, hα_uniq, hDpos, hps⟩ :=
    Mo53609Part4.algebraic_family_to_monic_primitive_element ρ₁ hρ₁_alg
  let d := P.natDegree
  let pTail : List IntPair := (List.range d).map fun t => intToIP (P.coeff t)
  have hpTail_len : pTail.length = d := by simp [pTail]
  have hP_eq : P = toPolyZ (pTail ++ [ipOne]) := by
    ext t
    rw [coeff_toPolyZ]
    by_cases ht : t < d
    · have htl : t < (pTail ++ [ipOne]).length := by simp [pTail]; omega
      rw [List.getD_eq_getElem (pTail ++ [ipOne]) ipZero htl]
      simp only [List.getElem_append_left (show t < pTail.length by simp [pTail, ht]),
        pTail, List.getElem_map, List.getElem_range, evalIP_intToIP]
    · by_cases heq : t = d
      · subst heq
        rw [List.getD_eq_getElem _ _ (by simp [pTail]),
          List.getElem_append_right (by simp [pTail])]
        simp only [pTail, List.length_map, List.length_range, Nat.sub_self,
          List.getElem_singleton, evalIP_one]
        exact hPmonic.coeff_natDegree
      · rw [List.getD_eq_default _ _ (by simp [pTail]; omega), evalIP_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  -- Step 5: Build coefficient lists `vP`, `cP` and integer matrix `M`
  let vP : List (List (List IntPair)) := (List.range k).map fun i =>
    (List.range n).map fun j =>
      if hi : i < k then if hj : j < n then
        (List.range d).map fun t => intToIP ((ps (vIdx ⟨i, hi⟩ ⟨j, hj⟩)).coeff t)
      else [] else []
  let cP : List (List IntPair) := (List.range n).map fun j =>
    if hj : j < n then
      (List.range d).map fun t => intToIP ((ps ⟨cOff + j, by omega⟩).coeff t)
    else []
  have hvP_get : ∀ (i : Fin k) (j : Fin n),
      (vP.getD i.val []).getD j.val [] =
        (List.range d).map fun t => intToIP ((ps (vIdx i j)).coeff t) := by
    intro i j
    have hi' : i.val < vP.length := by simp [vP, i.isLt]
    rw [List.getD_eq_getElem vP [] hi']
    have hrow : vP[i.val]'hi' = (List.range n).map fun j =>
        if hi : i.val < k then if hj : j < n then
          (List.range d).map fun t => intToIP ((ps (vIdx ⟨i.val, hi⟩ ⟨j, hj⟩)).coeff t)
        else [] else [] := by simp [vP]
    rw [hrow, List.getD_eq_getElem _ _ (by simp [j.isLt])]
    simp only [List.getElem_map, List.getElem_range, i.isLt, j.isLt, ↓reduceDIte]
  have hcP_get : ∀ j : Fin n,
      cP.getD j.val [] = (List.range d).map fun t => intToIP ((ps ⟨cOff + j.val, by omega⟩).coeff t) := by
    intro j
    rw [List.getD_eq_getElem _ _ (by simp [cP, j.isLt])]
    simp only [cP, List.getElem_map, List.getElem_range, j.isLt, ↓reduceDIte]
  let M : Matrix (Fin (k * d)) (Fin n) ℤ :=
    Matrix.of fun rw j =>
      let i : Fin k := ⟨rw.val / d, Nat.div_lt_of_lt_mul (mul_comm k d ▸ rw.isLt)⟩
      let t : ℕ := rw.val % d
      (ps (vIdx i j)).coeff t
  -- Bound `finrank (ker Mq) ≤ r` using `hpres` + `hUspan` + `U * Uinv = 1`
  have hker_le : Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (M.map (Int.castRingHom ℚ)))) ≤ r := by
    let Mq := M.map (Int.castRingHom ℚ)
    let Uq : Matrix (Fin n) (Fin n) ℚ := U.map (Int.castRingHom ℚ)
    have hsub : LinearMap.ker (Matrix.mulVecLin Mq) ≤
        Submodule.span ℚ (Set.range fun a : Fin r => fun j : Fin n => Uq ⟨a.val, by omega⟩ j) := by
      intro x hx
      have hxM : Mq.mulVec x = 0 := hx
      -- Clear denominators of x to obtain l : Fin n → ℤ in ker(M)
      let den : ℕ := ∏ j : Fin n, (x j).den
      have hden_pos : 0 < den := Finset.prod_pos fun j _ => (x j).pos
      let l : Fin n → ℤ := fun j => (x j).num * ((den / (x j).den : ℕ) : ℤ)
      have hl_eq : ∀ j : Fin n, (l j : ℚ) = (den : ℚ) * x j := by
        intro j
        have hdvd : (x j).den ∣ den := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        have hdne : ((x j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (x j).pos)
        simp only [l, Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hdne]
        rw [mul_div_assoc', mul_comm (den : ℚ) (x j), ← Rat.mul_den_eq_num]
        field_simp [hdne]
      have hl_v1 : ∀ i : Fin k, ∑ j : Fin n, (l j : ℝ) * v₁ i j = 0 := by
        intro i
        have hpoly : ∑ j : Fin n, Polynomial.C (l j) * ps (vIdx i j) = 0 := by
          ext t
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_zero]
          by_cases ht : t < d
          · have hrow : i.val * d + t < k * d := by
              calc i.val * d + t < i.val * d + d := Nat.add_lt_add_left ht _
                _ = (i.val + 1) * d := by ring
                _ ≤ k * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
            have h0 := congrArg (fun f : Fin (k * d) → ℚ => f ⟨i.val * d + t, hrow⟩) hxM
            simp only [Matrix.mulVec, dotProduct, Mq, M, Matrix.map_apply, Matrix.of_apply,
              Int.coe_castRingHom, Pi.zero_apply] at h0
            have hdiv : (i.val * d + t) / d = i.val := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < d),
                Nat.div_eq_of_lt ht, zero_add]
            have hmod : (i.val * d + t) % d = t := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
            have hq : ((∑ j : Fin n, l j * (ps (vIdx i j)).coeff t : ℤ) : ℚ) = 0 := by
              push_cast
              calc ∑ j : Fin n, (l j : ℚ) * ((ps (vIdx i j)).coeff t : ℚ)
                  = ∑ j : Fin n, ((den : ℚ) * x j) * ((ps (vIdx i j)).coeff t : ℚ) :=
                    Finset.sum_congr rfl fun j _ => by rw [hl_eq j]
                _ = (den : ℚ) * ∑ j : Fin n, ((ps (vIdx i j)).coeff t : ℚ) * x j := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
                _ = 0 := by simp only [hdiv, hmod] at h0; rw [h0, mul_zero]
            exact_mod_cast hq
          · refine Finset.sum_eq_zero fun j _ => ?_
            have hlt := (hps (vIdx i j)).1
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
        have hev := congrArg (fun f : ℤ[X] => (f.map (Int.castRingHom ℝ)).eval α) hpoly
        simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.map_zero, Polynomial.eval_zero] at hev
        have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hDpos)
        have : ∑ j : Fin n, (l j : ℝ) * v₁ i j =
            (∑ j : Fin n, (l j : ℝ) * ((ps (vIdx i j)).map (Int.castRingHom ℝ)).eval α) / (D : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show v₁ i j = ρ₁ (vIdx i j) from rfl, (hps (vIdx i j)).2, mul_div_assoc']
        rw [this, hev, zero_div]
      have hl_v0 : ∀ i : Fin k, ∑ j : Fin n, (l j : ℝ) * v₀ i j = 0 := by
        intro i
        by_contra hne
        exact hpres l i (by
          convert hne using 1
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1; exact hρ₀_v i j) (hl_v1 i)
      obtain ⟨w, hw⟩ := hUspan l hl_v0
      have hx_eq : x = ∑ a : Fin r, (((w a : ℚ) / (den : ℚ)) • (fun j : Fin n => Uq ⟨a.val, by omega⟩ j)) := by
        have hdenQ : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hden_pos)
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Uq, Matrix.map_apply,
          Int.coe_castRingHom, div_mul_eq_mul_div, ← Finset.sum_div]
        rw [eq_div_iff hdenQ, mul_comm, ← hl_eq j]
        exact_mod_cast hw j
      rw [hx_eq]
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    calc Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin Mq))
        ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range fun a : Fin r => fun j : Fin n => Uq ⟨a.val, by omega⟩ j)) :=
          Submodule.finrank_mono hsub
      _ ≤ Fintype.card (Fin r) := by
        let f : Fin r → (Fin n → ℚ) := fun a j => Uq ⟨a.val, by omega⟩ j
        exact (finrank_span_le_card (Set.range f)).trans (by
          rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp))
      _ = r := Fintype.card_fin r
  -- Step 6: Extract invertible (n-r) × (n-r) integer minor
  obtain ⟨rowsF, colsF, DS, Sinv, hDSpos, hSinv⟩ :=
    Mo53609Part4.exists_invertible_minor_int M hrn hker_le
  -- Step 7: Assemble Witness and prove `checkWitness input w = true`
  let w : Witness :=
    (k, pTail, lo, hi, D, vP, cP, r,
      ((List.range n).map fun i => (List.range n).map fun j =>
        if hi : i < n then if hj : j < n then intToIP (U ⟨i, hi⟩ ⟨j, hj⟩) else ipZero else ipZero),
      ((List.range n).map fun i => (List.range n).map fun j =>
        if hi : i < n then if hj : j < n then intToIP (Uinv ⟨i, hi⟩ ⟨j, hj⟩) else ipZero else ipZero),
      ((List.range r).map fun a => if ha : a < r then intToIP (z ⟨a, ha⟩) else ipZero),
      ((List.range (n - r)).map fun i => if hi : i < n - r then (rowsF ⟨i, hi⟩).val else 0),
      ((List.range (n - r)).map fun j => if hj : j < n - r then (colsF ⟨j, hj⟩).val else 0),
      DS,
      ((List.range (n - r)).map fun i => (List.range (n - r)).map fun j =>
        if hi : i < n - r then if hj : j < n - r then intToIP (Sinv ⟨i, hi⟩ ⟨j, hj⟩) else ipZero else ipZero))
  refine ⟨w, ?_⟩
  unfold checkWitness
  dsimp only [w, wK, wPTail, wLo, wHi, wD, wVP, wCP, wR, wU, wUinv, wZ, wRows, wCols, wDS, wSinv]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- validSystemBool
    exact (validSystemBool_iff input).mpr hVS
  · exact hkn
  · exact hrn
  · exact hDpos
  · exact hDSpos
  · -- validCoeffBool aCode
    rw [validCoeffBool_iff]
    refine ⟨hlo_pos, hhi_pos, α, ?_, ?_⟩
    · refine ⟨hα_in.1, hα_in.2.1, ?_⟩
      change (List.foldr (fun c y => c + α * y) 0 (do let a ← (pTail ++ [ipOne]).map evalIP; pure (a : ℝ))) = 0
      rw [eval_do_evalIP_eq_foldr, ← hP_eq]; exact hα_in.2.2
    · intro y hy
      refine hα_uniq y hy.1 hy.2.1 ?_
      have heq := hy.2.2
      change (List.foldr (fun c y' => c + y * y') 0 (do let a ← (pTail ++ [ipOne]).map evalIP; pure (a : ℝ))) = 0 at heq
      rwa [eval_do_evalIP_eq_foldr, ← hP_eq] at heq
  · -- monicIrredBool pTail
    exact monicIrredBool_complete hP_eq (by rw [hpTail_len]; exact hPdeg_pos) hPirr
  · -- isScaleIdMatMul U Uinv n 1
    exact isScaleIdMatMul_of_eq U Uinv 1 (by simpa using hUUinv)
  · -- annVBool
    unfold annVBool annVRow getIP2 getIP3
    simp only [List.all_eq_true, List.mem_range, ipEq_iff, evalIP_listSumIP, List.map_map,
      evalIP_zero]
    intro a ha i hi t ht
    rw [list_range_sum_eq n _]
    have han : a < n := lt_of_lt_of_le ha hrn
    have hpoly : ∑ j : Fin n, Polynomial.C (U ⟨a, han⟩ j) * ps (vIdx ⟨i, hi⟩ j) = 0 := by
      apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      rw [Polynomial.map_zero]
      refine poly_eq_zero_of_aeval_zero hPmonic rfl hPirr hα_in.2.2
        ((∑ j : Fin n, Polynomial.C (U ⟨a, han⟩ j) * ps (vIdx ⟨i, hi⟩ j)).map (Int.castRingHom ℚ))
        ?_ ?_
      · refine lt_of_le_of_lt Polynomial.natDegree_map_le ?_
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        exact (Finset.sup_lt_iff (show (⊥ : ℕ) < d by change 0 < d; exact hPdeg_pos)).mpr fun j _ =>
          lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (hps (vIdx ⟨i, hi⟩ j)).1
      · have hcomp : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
          RingHom.ext fun _ => by simp
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
        simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
          Int.coe_castRingHom, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
          Polynomial.eval₂_C]
        have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hDpos)
        have hv := hUv1 ⟨a, ha⟩ ⟨i, hi⟩
        have : ∑ j : Fin n, (U ⟨a, by omega⟩ j : ℝ) *
            ((ps (vIdx ⟨i, hi⟩ j)).eval₂ (Int.castRingHom ℝ) α) =
            (D : ℝ) * ∑ j : Fin n, (U ⟨a, by omega⟩ j : ℝ) * v₁ ⟨i, hi⟩ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show v₁ ⟨i, hi⟩ j = ρ₁ (vIdx ⟨i, hi⟩ j) from rfl, (hps (vIdx ⟨i, hi⟩ j)).2,
            ← Polynomial.eval_map]
          field_simp [hDne]
        rw [this, hv, mul_zero]
    have hcoeff := congrArg (fun f : ℤ[X] => f.coeff t) hpoly
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hcoeff
    convert hcoeff using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hUget : evalIP ((((List.range n).map fun i => (List.range n).map fun j =>
        if hi : i < n then if hj : j < n then intToIP (U ⟨i, hi⟩ ⟨j, hj⟩) else ipZero else ipZero).getD a []).getD j.val ipZero) =
        U ⟨a, han⟩ j :=
      matToIP_getD (fun i j => U i j) a j.val han j.isLt
    have hVget : evalIP (((vP.getD i []).getD j.val []).getD t ipZero) = (ps (vIdx ⟨i, hi⟩ j)).coeff t := by
      have ht' : t < d := hpTail_len ▸ ht
      rw [hvP_get ⟨i, hi⟩ j, List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact ht'),
        List.getElem_map, List.getElem_range, evalIP_intToIP]
    change evalIP (ipMul _ _) = _
    rw [evalIP_mul, hUget, hVget]
  · -- annCBool
    unfold annCBool annCRow ipDot ipDotRow annCRHS getIP2
    simp only [List.all_eq_true, List.mem_range, ipEq_iff, evalIP_listSumIP, List.map_map]
    intro a ha t ht
    rw [list_range_sum_eq n _]
    have hpoly : ∑ j : Fin n, Polynomial.C (U ⟨a, by omega⟩ j) * ps ⟨cOff + j.val, by omega⟩ =
        Polynomial.C ((D : ℤ) * z ⟨a, ha⟩) := by
      have hdiff0 : (∑ j : Fin n, Polynomial.C (U ⟨a, by omega⟩ j) * ps ⟨cOff + j.val, by omega⟩ -
          Polynomial.C ((D : ℤ) * z ⟨a, ha⟩)) = 0 := by
        have hq0 : ((∑ j : Fin n, Polynomial.C (U ⟨a, by omega⟩ j) * ps ⟨cOff + j.val, by omega⟩ -
            Polynomial.C ((D : ℤ) * z ⟨a, ha⟩)).map (Int.castRingHom ℚ)) = 0 := by
          refine poly_eq_zero_of_aeval_zero hPmonic rfl hPirr hα_in.2.2 _ ?_ ?_
          · refine lt_of_le_of_lt Polynomial.natDegree_map_le ?_
            refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
            refine max_lt ?_ (by rw [Polynomial.natDegree_C]; exact hPdeg_pos)
            refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
            exact (Finset.sup_lt_iff (show (⊥ : ℕ) < d by change 0 < d; exact hPdeg_pos)).mpr fun j _ =>
              lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (hps ⟨cOff + j.val, by omega⟩).1
          · have hcomp : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
              RingHom.ext fun _ => by simp
            rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
            simp only [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
              Int.coe_castRingHom, Polynomial.eval₂_sub, Polynomial.eval₂_finsetSum,
              Polynomial.eval₂_mul, Polynomial.eval₂_C]
            have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hDpos)
            have hc := hUc1 ⟨a, ha⟩
            have : ∑ j : Fin n, (U ⟨a, by omega⟩ j : ℝ) *
                ((ps ⟨cOff + j.val, by omega⟩).eval₂ (Int.castRingHom ℝ) α) =
                (D : ℝ) * ∑ j : Fin n, (U ⟨a, by omega⟩ j : ℝ) * c₁ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [show c₁ j = ρ₁ ⟨cOff + j.val, by omega⟩ from rfl,
                (hps ⟨cOff + j.val, by omega⟩).2, ← Polynomial.eval_map]
              field_simp [hDne]
            rw [this, hc]; push_cast; ring
        exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hq0)
      exact sub_eq_zero.mp hdiff0
    have hcoeff := congrArg (fun f : ℤ[X] => f.coeff t) hpoly
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_C] at hcoeff
    convert hcoeff using 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have han : a < n := lt_of_lt_of_le ha hrn
      have hUget : evalIP ((((List.range n).map fun i => (List.range n).map fun j =>
          if hi : i < n then if hj : j < n then intToIP (U ⟨i, hi⟩ ⟨j, hj⟩) else ipZero else ipZero).getD a []).getD j.val ipZero) =
          U ⟨a, han⟩ j :=
        matToIP_getD (fun i j => U i j) a j.val han j.isLt
      have hCget : evalIP ((cP.getD j.val []).getD t ipZero) = (ps ⟨cOff + j.val, by omega⟩).coeff t := by
        have ht' : t < d := hpTail_len ▸ ht
        rw [hcP_get j, List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact ht'),
          List.getElem_map, List.getElem_range, evalIP_intToIP]
      change evalIP (ipMul _ _) = _
      rw [evalIP_mul, hUget, hCget]
    · by_cases h0 : t = 0
      · subst h0
        have hzL : a < ((List.range r).map fun a => if ha : a < r then intToIP (z ⟨a, ha⟩) else ipZero).length := by
          simp only [List.length_map, List.length_range]; exact ha
        simp only [↓reduceIte, evalIP_mul]
        rw [List.getD_eq_getElem _ _ hzL, List.getElem_map, List.getElem_range, dif_pos ha,
          evalIP_intToIP]
        simp [evalIP]
      · simp [h0]
  · -- n - r ≤ k * d
    have hrn_eq := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (M.map (Int.castRingHom ℚ)))
    rw [Module.finrank_fin_fun] at hrn_eq
    have hrank_le : Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin (M.map (Int.castRingHom ℚ)))) ≤ k * d :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun _)
    have hsum_le : n ≤ k * d + r := by
      calc n = Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin (M.map (Int.castRingHom ℚ)))) +
            Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (M.map (Int.castRingHom ℚ)))) := hrn_eq.symm
        _ ≤ k * d + r := Nat.add_le_add hrank_le hker_le
    rw [hpTail_len]
    exact Nat.sub_le_iff_le_add.mpr hsum_le
  · -- vpLenOk
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro i hi j hj
    rw [hvP_get ⟨i, hi⟩ ⟨j, hj⟩]
    simp [hpTail_len]
  · -- cpLenOk
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro j hj
    rw [hcP_get ⟨j, hj⟩]
    simp [hpTail_len]
  · -- rowsOk
    simp only [List.all_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [hi, ↓reduceDIte, hpTail_len]
    exact (rowsF ⟨i, hi⟩).isLt
  · -- colsOk
    simp only [List.all_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := hx
    simp only [hj, ↓reduceDIte]
    exact (colsF ⟨j, hj⟩).isLt
  · -- isScaleIdMatMul Smat Sinv (n - r) DS
    rw [isScaleIdMatMul_iff]
    ext i j
    have hij := congrArg (fun X : Matrix (Fin (n - r)) (Fin (n - r)) ℤ => X i j) hSinv
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hij ⊢
    change _ = (DS : ℤ) * (if i = j then 1 else 0)
    rw [← hij]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    · have hiL : i.val < ((List.range (n - r)).map fun i => (List.range (n - r)).map fun j =>
          ((vP.getD (((List.range (n - r)).map fun i => if hi : i < n - r then (rowsF ⟨i, hi⟩).val else 0).getD i 0 / pTail.length) []).getD
            (((List.range (n - r)).map fun j => if hj : j < n - r then (colsF ⟨j, hj⟩).val else 0).getD j 0) []).getD
            (((List.range (n - r)).map fun i => if hi : i < n - r then (rowsF ⟨i, hi⟩).val else 0).getD i 0 % pTail.length) ipZero).length := by
        simp only [List.length_map, List.length_range]; exact i.isLt
      rw [List.getD_eq_getElem _ _ hiL, List.getElem_map, List.getElem_range]
      have htL' : t.val < ((List.range (n - r)).map fun j =>
          ((vP.getD (((List.range (n - r)).map fun i => if hi : i < n - r then (rowsF ⟨i, hi⟩).val else 0).getD i.val 0 / pTail.length) []).getD
            (((List.range (n - r)).map fun j => if hj : j < n - r then (colsF ⟨j, hj⟩).val else 0).getD j 0) []).getD
            (((List.range (n - r)).map fun i => if hi : i < n - r then (rowsF ⟨i, hi⟩).val else 0).getD i.val 0 % pTail.length) ipZero).length := by
        simp only [List.length_map, List.length_range]; exact t.isLt
      rw [List.getD_eq_getElem _ _ htL', List.getElem_map, List.getElem_range]
      have hriL : i.val < ((List.range (n - r)).map fun i => if hi : i < n - r then (rowsF ⟨i, hi⟩).val else 0).length := by
        simp only [List.length_map, List.length_range]; exact i.isLt
      have hcjL : t.val < ((List.range (n - r)).map fun j => if hj : j < n - r then (colsF ⟨j, hj⟩).val else 0).length := by
        simp only [List.length_map, List.length_range]; exact t.isLt
      rw [List.getD_eq_getElem _ _ hriL, List.getElem_map, List.getElem_range, dif_pos i.isLt,
        List.getD_eq_getElem _ _ hcjL, List.getElem_map, List.getElem_range, dif_pos t.isLt,
        hpTail_len]
      have hri : (rowsF i).val / d < k := Nat.div_lt_of_lt_mul (mul_comm k d ▸ (rowsF i).isLt)
      have hrt : (rowsF i).val % d < d := Nat.mod_lt _ hPdeg_pos
      have hvget := hvP_get ⟨(rowsF i).val / d, hri⟩ (colsF t)
      rw [show (vP.getD ((rowsF i).val / d) []).getD (colsF t).val [] =
          (List.range d).map fun u => intToIP ((ps (vIdx ⟨(rowsF i).val / d, hri⟩ (colsF t))).coeff u) from hvget]
      have hrtL : (rowsF i).val % d < ((List.range d).map fun u =>
          intToIP ((ps (vIdx ⟨(rowsF i).val / d, hri⟩ (colsF t))).coeff u)).length := by
        simp only [List.length_map, List.length_range]; exact hrt
      rw [List.getD_eq_getElem _ _ hrtL, List.getElem_map, List.getElem_range, evalIP_intToIP]
      rfl
    · exact matToIP_getD (fun i j => Sinv i j) t.val j.val t.isLt j.isLt
  · -- evalClosedDNF closed
    rw [evalClosedDNF_iff, evalDNF_forallRangeDNF]
    intro ρ' _
    rw [evalDNF_imp, evalDNF_and]
    rintro ⟨hroot0, hsys0⟩
    have hα_eq : ρ' 0 = α := by
      have hrt := (evalDNF_isRootDNF 0 _ ρ' hlo_pos hhi_pos).mp hroot0
      have heq := hrt.2.2
      change (List.foldr (fun c y => c + ρ' 0 * y) 0 (do let a ← (pTail ++ [ipOne]).map evalIP; pure (a : ℝ))) = 0 at heq
      rw [eval_do_evalIP_eq_foldr, ← hP_eq] at heq
      exact hα_uniq (ρ' 0) hrt.1 hrt.2.1 heq
    have hρ'_c : ∀ j : Fin (allCoeffs input.2).length,
        ρ' (1 + j.val) = coefficientValue ((allCoeffs input.2)[j]) :=
      (evalDNF_systemRootsAt_iff 1 input.2 ρ' (fun p hp t ht => (hVS p hp t ht).2)).mp hsys0
    let vM : List (List MPoly) := (List.range k).map fun i =>
      (List.range n).map fun l => hornerIP 0 ((vP.getD i []).getD l [])
    let cM : List MPoly := (List.range n).map fun l => hornerIP 0 (cP.getD l [])
    have hflag_iff := evalDNF_flagQuantDNF_iff n k 1 (1 + m₀) (1 + m₀ + 1) (1 + m₀ + 1 + n)
      input.2 vM cM (constNatM D) ρ'
      (by simp [Nat.cast_pos.mpr hDpos])
      (by omega) (by omega) (by omega)
      (fun i hi l hl => by
        have hi' : i < vM.length := by simp [vM, hi]
        rw [List.getD_eq_getElem vM [] hi']
        have hrow : vM[i]'hi' = (List.range n).map fun l => hornerIP 0 ((vP.getD i []).getD l []) := by
          simp [vM]
        rw [hrow, List.getD_eq_getElem _ _ (by simp [hl]), List.getElem_map, List.getElem_range]
        exact varsLtM_hornerIP (by omega) _)
      (fun l hl => by
        rw [List.getD_eq_getElem _ _ (by simp [cM, hl])]
        simp only [cM, List.getElem_map, List.getElem_range]
        exact varsLtM_hornerIP (by omega) _)
      (varsLtM_constNat _ D)
      (fun p hp t ht => (hVS p hp t ht).1)
      hρ'_c
    refine hflag_iff.mpr ?_
    have hv_eq : ∀ (i : Fin k) (l : Fin n),
        evalM ((vM.getD i.val []).getD l.val zeroM) ρ' / evalM (constNatM D) ρ' = v₁ i l := by
      intro i l
      have hi' : i.val < vM.length := by simp [vM, i.isLt]
      rw [List.getD_eq_getElem vM [] hi']
      have hrow : vM[i.val]'hi' = (List.range n).map fun l => hornerIP 0 ((vP.getD i.val []).getD l []) := by
        simp [vM]
      rw [hrow, List.getD_eq_getElem _ _ (by simp [l.isLt]), List.getElem_map, List.getElem_range,
        evalM_hornerIP, evalM_constNatM, hα_eq, hvP_get i l,
        (poly_to_ipList_eq _ d (hps (vIdx i l)).1).2]
      exact (hps (vIdx i l)).2.symm
    have hc_eq : ∀ l : Fin n,
        evalM (cM.getD l.val zeroM) ρ' / evalM (constNatM D) ρ' = c₁ l := by
      intro l
      rw [List.getD_eq_getElem _ _ (by simp [cM, l.isLt])]
      simp only [cM, List.getElem_map, List.getElem_range, evalM_hornerIP, evalM_constNatM,
        hα_eq, hcP_get l, (poly_to_ipList_eq _ d (hps ⟨cOff + l.val, by omega⟩).1).2]
      exact (hps ⟨cOff + l.val, by omega⟩).2.symm
    simp only [hv_eq, hc_eq]
    exact hfq1_res
end Mo53609H2
theorem OMA.solution : OMA.R_mo_53609_R1.H2 := by
  have hcomp : Computable₂ (fun (input : OMA.S_mo_53609.SystemCode) (code : ℕ) =>
      checkWitness input (Denumerable.ofNat Witness code)) := by
    have hof : Primrec (Denumerable.ofNat Witness) := Primrec.ofNat Witness
    exact (Primrec.comp primrec_checkWitness (Primrec.pair Primrec.fst (hof.comp Primrec.snd))).to_comp
  have hp : Partrec (fun input : OMA.S_mo_53609.SystemCode =>
      Nat.rfind fun code => Part.some (checkWitness input (Denumerable.ofNat Witness code))) :=
    Partrec.rfind hcomp.partrec
  apply hp.dom_re.of_eq
  intro input
  refine (Nat.rfind_dom (p := fun code =>
      Part.some (checkWitness input (Denumerable.ofNat Witness code)))).trans ?_
  constructor
  · rintro ⟨code, hcode, _⟩
    exact checkWitness_sound (Part.mem_some_iff.mp hcode).symm
  · rintro ⟨hVS, k, v, c, hkn, h_ortho, h_perp, h_approx, h_int⟩
    obtain ⟨w, hw⟩ := exists_witness_of_flag input hVS k v c hkn h_ortho h_perp h_approx h_int
    refine ⟨Encodable.encode w, ?_, fun _ => Part.some_dom _⟩
    rw [Part.mem_some_iff, Denumerable.ofNat_encode]
    exact hw.symm
