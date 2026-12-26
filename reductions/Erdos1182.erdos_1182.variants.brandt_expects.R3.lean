import FormalConjectures.ErdosProblems.«1182»
import Mathlib

/-
# Reduction R3 of Erdős Problem 1182 — brandt expects

Unconditionally discharges:
1. The upper bound F(n) < 6n for all n ≥ 200000000 (BrandtUpper, from R1.H2).
2. The sparse host regime 50 * Δ(C) ≤ n (BrandtSparse, from R2.H1).
3. The large independent-set regime 49 * n ≤ 50 * α(C) (BrandtLarge, from R2.H2).
4. All C5-homomorphic triangle-free hosts (Erdos1182C5H1, from R1.H1.R1.H1).
5. Maximal triangle-free closure and generalized Andrásfai-Erdős-Sós odd-girth
   minimum-degree bounds: 5 * δ(C) ≤ 2(2n-1), and 7 * δ(C) ≤ 2(2n-1) when C5-free.

Splits the remaining open middle core into three structural regimes:
- H1: Brandt-Thomassé dense band ((2n-1)/3 < δ(C) ≤ 2(2n-1)/5, with C5 contained).
- H2: Sparser 3-colorable triangle-free hosts (δ(C) ≤ (2n-1)/3, C.Colorable 3).
- H3: Sparser non-3-colorable triangle-free hosts (δ(C) ≤ (2n-1)/3, ¬ C.Colorable 3).
-/

-- Reduction Erdos1182.erdos_1182.variants.brandt_expects.R3 of Erdős Problem 1182 — brandt expects
-- Credit: @justinehler


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1182.erdos_1182.variants.brandt_expects.R1.H2.lean (via LTS Wiki)
namespace BrandtUpper
open Finset
open scoped BigOperators Classical

private noncomputable def count {V : Type*} [Fintype V] [DecidableEq V] {I : Type*} [DecidableEq I]
    (f : V → I) (i : I) : ℕ := (univ.filter fun v => f v = i).card

private noncomputable def words {V : Type*} [Fintype V] [DecidableEq V] (k : Fin 3 → ℕ) :
    Finset (V → Fin 3) := univ.filter fun f => count f = k

private noncomputable def fiber {V : Type*} [Fintype V] [DecidableEq V] (f g : V → Fin 3) :
    Finset (Equiv.Perm V) := univ.filter fun p => f ∘ p = g

private lemma count_reindex {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {I : Type*} [DecidableEq I]
    (f : W → I) (p : V ≃ W) : count (f ∘ p) = count f := by
  funext i
  classical
  unfold count
  exact Finset.card_bij' (fun a _ => p a) (fun b _ => p.symm b)
    (by simp) (by simp) (by simp) (by simp)

private lemma count_eq_type {V : Type*} [Fintype V] [DecidableEq V] {I : Type*} [DecidableEq I]
    (f : V → I) (i : I) : count f i = Fintype.card {v // f v = i} := by
  classical
  simp [count, Fintype.card_subtype]

private lemma exists_perm {V : Type*} [Fintype V] [DecidableEq V] (f g : V → Fin 3)
    (h : count f = count g) : ∃ e : Equiv.Perm V, f ∘ e = g := by
  classical
  let t (i : Fin 3) : {v // g v = i} ≃ {v // f v = i} :=
    Fintype.equivOfCardEq ((count_eq_type g i).symm.trans ((congrFun h.symm i).trans (count_eq_type f i)))
  let e := (Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight t).trans (Equiv.sigmaFiberEquiv f))
  exact ⟨e, funext fun v => (t (g v) ⟨v,rfl⟩).property⟩

private lemma fiber_const {V : Type*} [Fintype V] [DecidableEq V] (f g : V → Fin 3)
    (h : count f = count g) : (fiber f g).card = (fiber f f).card := by
  classical
  obtain ⟨e,he⟩ := exists_perm f g h
  apply Finset.card_bij' (fun p _ => e.symm.trans p) (fun p _ => e.trans p)
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    apply Finset.mem_filter.mpr
    refine ⟨mem_univ _, funext fun x => ?_⟩
    change f (p (e.symm x)) = f x
    calc
      _ = g (e.symm x) := congrFun hp' _
      _ = f x := by simpa using (congrFun he (e.symm x)).symm
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    apply Finset.mem_filter.mpr
    refine ⟨mem_univ _, funext fun x => ?_⟩
    exact (congrFun hp' (e x)).trans (congrFun he x)
  · intro p hp; ext x; simp
  · intro p hp; ext x; simp

private lemma fiber_total {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) :
    Fintype.card (Equiv.Perm V) = (words (V := V) (count f)).card * (fiber f f).card := by
  classical
  let Q := words (V := V) (count f)
  have partition := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm V)))
    (t := Q) (f := fun p : Equiv.Perm V => f ∘ p) (fun p _ => by
      exact mem_filter.mpr ⟨mem_univ _,count_reindex f p⟩)
  rw [card_univ] at partition
  calc
    _ = ∑ g ∈ Q, (fiber f g).card := partition
    _ = ∑ _g ∈ Q, (fiber f f).card := by
      apply sum_congr rfl
      intro g hg
      exact fiber_const f g (mem_filter.mp hg).2.symm
    _ = _ := by simp [Q]

private def compatible (i j : Fin 3) : Prop :=
  ¬ (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0)

private def weight : Fin 3 → ℕ := ![17, 27, 20]
private def rowSum : Fin 3 → ℕ := ![37, 47, 64]

private lemma row_sum (i : Fin 3) :
    (∑ j : Fin 3, if compatible i j then weight j else 0) = rowSum i := by
  have d01 : (2 : Fin 3) ≠ 1 := by decide
  have d00 : (2 : Fin 3) ≠ 0 := by decide
  fin_cases i <;> norm_num [Fin.sum_univ_three,compatible,weight,rowSum,d01,d00,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

private lemma prod_profile {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) (w : Fin 3 → ℕ) :
    ∏ v, w (f v) = ∏ i, w i ^ count f i := by
  classical
  have h := Finset.prod_fiberwise_of_maps_to (s := (univ : Finset V))
    (t := (univ : Finset (Fin 3))) (g := f) (fun _ _ => mem_univ _) (fun v => w (f v))
  rw [← h]
  apply prod_congr rfl
  intro i _
  calc
    _ = ∏ _v ∈ (univ.filter fun v => f v = i), w i := by
      apply prod_congr rfl
      intro v hv
      rw [(mem_filter.mp hv).2]
    _ = _ := by simp [count]

private noncomputable def hits {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) :=
  (words (V := V) (count f)).filter fun g => ∀ v, compatible (f v) (g v)

private lemma weighted_hits {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) :
    (hits f).card * (∏ i, weight i ^ count f i) ≤ ∏ i, rowSum i ^ count f i := by
  classical
  let term (v : V) (j : Fin 3) := if compatible (f v) j then weight j else 0
  calc
    _ = ∑ _g ∈ hits f, ∏ i, weight i ^ count f i := by simp
    _ = ∑ g ∈ hits f, ∏ v, term v (g v) := by
      apply sum_congr rfl
      intro g hg
      obtain ⟨hc,ha⟩ := mem_filter.mp hg
      have hcount : count g = count f := (mem_filter.mp hc).2
      rw [← hcount, ← prod_profile g weight]
      apply prod_congr rfl
      intro v _
      simp [term,ha v]
    _ ≤ ∑ g : V → Fin 3, ∏ v, term v (g v) :=
      sum_le_sum_of_subset (subset_univ _)
    _ = ∏ v, ∑ j, term v j := (Fintype.prod_sum ..).symm
    _ = ∏ v, rowSum (f v) := prod_congr rfl fun v _ => row_sum _
    _ = _ := prod_profile _ _

private noncomputable def stableEquiv {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) :
    {p : Equiv.Perm V // f ∘ p = f} ≃ (∀ i : Fin 3, Equiv.Perm {v // f v = i}) where
  toFun p i := {
    toFun := fun v => ⟨p.val v, (congrFun p.property v).trans v.property⟩
    invFun := fun v => ⟨p.val.symm v, by
      have h := congrFun p.property (p.val.symm v)
      change f (p.val (p.val.symm v)) = f (p.val.symm v) at h
      simpa using h.symm.trans (by simpa using v.property)⟩
    left_inv := by intro v; ext; simp
    right_inv := by intro v; ext; simp }
  invFun e :=
    ⟨(Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f)),
      funext fun v => (e (f v) ⟨v,rfl⟩).property⟩
  left_inv p := by apply Subtype.ext; ext v; rfl
  right_inv e := by
    funext i
    apply Equiv.ext
    rintro ⟨v,hv⟩
    subst i
    rfl

private lemma fiber_factorial {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) :
    (fiber f f).card = ∏ i, (count f i).factorial := by
  classical
  calc
    _ = Fintype.card {p : Equiv.Perm V // f ∘ p = f} := by simp [fiber, Fintype.card_subtype]
    _ = _ := by
      rw [Fintype.card_congr (stableEquiv f), Fintype.card_pi]
      apply Finset.prod_congr rfl
      intro i _
      exact (Fintype.card_perm).trans (congrArg Nat.factorial (count_eq_type f i).symm)

private def baseLabels (a b c : ℕ) : (Fin a ⊕ (Fin b ⊕ Fin c)) → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

private lemma count_indicator {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) (i : Fin 3) :
    count f i = ∑ v, if f v = i then 1 else 0 := by
  classical
  simp [count]

private lemma card_words_factorial (a b c : ℕ) :
    (words (V := Fin (a+b+c)) ![a,b,c]).card * (a.factorial*b.factorial*c.factorial)
      = (a+b+c).factorial := by
  classical
  let e : Fin (a+b+c) ≃ (Fin a ⊕ (Fin b ⊕ Fin c)) := Fintype.equivOfCardEq (by simp; omega)
  let f := baseLabels a b c ∘ e
  have base : count (baseLabels a b c) = ![a,b,c] := by
    funext i
    rw [count_indicator]
    fin_cases i <;> simp [Fintype.sum_sum_type,baseLabels]
  have hc : count f = ![a,b,c] := (count_reindex ..).trans base
  have h := fiber_total f
  rw [fiber_factorial, hc,Fintype.card_perm,Fintype.card_fin] at h
  symm
  simpa [Fin.prod_univ_three,mul_assoc] using h

private def low : Fin 3 → ℕ := ![3992,8004,8004]
private def high : Fin 3 → ℕ := ![5998,5998,8004]
private def profile (t h : ℕ) (i : Fin 3) := high i * h + low i * (t-h)
private def powerWeight (w k : Fin 3 → ℕ) := ∏ i, w i ^ k i
private noncomputable def baseCard (k : Fin 3 → ℕ) := (words (V := Fin 20000) k).card


private lemma lift_block {R W B F N : ℕ} (h : B*F=N) (hp : 0<F)
    (hb : 2*R^5*F^4 ≤ W^5*N^4) : 2*R^5 ≤ W^5*B^4 := by
  refine Nat.le_of_mul_le_mul_right (c := F^4) ?_ (pow_pos hp _)
  simpa only [← h,mul_pow,Nat.mul_assoc] using hb


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma block_bound (k : Fin 3 → ℕ) (hk : k = low ∨ k = high) :
    2 * powerWeight rowSum k ^ 5 ≤ powerWeight weight k ^ 5 * baseCard k ^ 4 := by
  rcases hk with rfl | rfl
  · let F := (3992).factorial * (8004).factorial * (8004).factorial
    have hp : 0 < F := Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
    have hh := card_words_factorial 3992 8004 8004
    rw [show 3992+8004+8004 = 20000 by decide] at hh
    have h : baseCard low * F = Nat.factorial 20000 := hh
    exact lift_block (R := powerWeight rowSum low) (W := powerWeight weight low)
      (B := baseCard low) (F := F) (N := Nat.factorial 20000) h hp (by
        simp only [F, powerWeight, Fin.prod_univ_three]
        change 2 * (37^3992 * 47^8004 * 64^8004 : ℕ)^5 *
          ((3992).factorial * (8004).factorial * (8004).factorial)^4 ≤
          (17^3992 * 27^8004 * 20^8004 : ℕ)^5 * (20000).factorial^4
        decide +kernel)
  · let F := (5998).factorial * (5998).factorial * (8004).factorial
    have hp : 0 < F := Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
    have hh := card_words_factorial 5998 5998 8004
    rw [show 5998+5998+8004 = 20000 by decide] at hh
    have h : baseCard high * F = Nat.factorial 20000 := hh
    exact lift_block (R := powerWeight rowSum high) (W := powerWeight weight high)
      (B := baseCard high) (F := F) (N := Nat.factorial 20000) h hp (by
        simp only [F, powerWeight, Fin.prod_univ_three]
        change 2 * (37^5998 * 47^5998 * 64^8004 : ℕ)^5 *
          ((5998).factorial * (5998).factorial * (8004).factorial)^4 ≤
          (17^5998 * 27^5998 * 20^8004 : ℕ)^5 * (20000).factorial^4
        decide +kernel)

private lemma prod_by_membership {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (x y : ℕ) :
    (∏ i, if i ∈ J then x else y) = x ^ J.card * y ^ (Fintype.card ι-J.card) := by
  classical
  rw [Finset.prod_ite]
  simp [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ _)]

private lemma sum_by_membership {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (x y : ℕ) :
    (∑ i, if i ∈ J then x else y) = x * J.card + y * (Fintype.card ι-J.card) := by
  classical
  rw [Finset.sum_ite]
  simp [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ _), Nat.mul_comm]

private abbrev Vertices (t : ℕ) := Fin t × Fin 20000

private lemma count_uncurry {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] (F : I → V → Fin 3)
    (i : Fin 3) : count (Function.uncurry F) i = ∑ j, count (F j) i := by
  simp_rw [count_indicator]
  rw [Fintype.sum_prod_type]
  rfl

private lemma profile_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (k : Fin 3 → ℕ) (f : V → Fin 3) (hf : f ∈ words k) : count f = k :=
  (mem_filter.mp hf).2

set_option maxRecDepth 10000 in
private lemma mixed_card_general {V : Type*} [Fintype V] [DecidableEq V] (t h : ℕ) (hh : h ≤ t) :
    (words (V := V) high).card ^ h * (words (V := V) low).card ^ (t-h) ≤
      (words (V := Fin t × V) (profile t h)).card := by
  classical
  obtain ⟨J,_,hJ⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin t)))
    (show h ≤ univ.card by simpa using hh)
  let K (j : Fin t) := if j ∈ J then high else low
  let D := Fintype.piFinset fun j => words (V := V) (K j)
  have hD : D.card = (words (V := V) high).card ^ h * (words (V := V) low).card ^ (t-h) := by
    dsimp only [D]
    rw [Fintype.card_piFinset]
    simp only [K,apply_ite (fun k => (words (V := V) k).card),
      prod_by_membership, hJ, Fintype.card_fin]
  rw [← hD]
  apply Finset.card_le_card_of_injOn (f := Function.uncurry)
  · intro F hF
    apply mem_filter.mpr
    refine ⟨mem_univ _, funext fun i => ?_⟩
    rw [count_uncurry]
    have hblocks : ∀ j : Fin t, F j ∈ words (V := V) (K j) :=
      (Fintype.mem_piFinset (t := fun j : Fin t => words (V := V) (K j))
        (f := F)).mp hF
    have hf (j : Fin t) : count (F j) = K j := profile_of_mem (K j) (F j) (hblocks j)
    simp_rw [hf]
    simp only [K,ite_apply,sum_by_membership,hJ,Fintype.card_fin,profile]
  · intro F _ G _ he
    funext j x
    exact congrFun he (j,x)

private lemma mixed_card (t h : ℕ) (hh : h ≤ t) :
    baseCard high ^ h * baseCard low ^ (t-h) ≤
      (words (V := Vertices t) (profile t h)).card :=
  mixed_card_general (V := Fin 20000) t h hh

private lemma power_mix (w : Fin 3 → ℕ) (t h : ℕ) :
    powerWeight w (profile t h) =
      powerWeight w high ^ h * powerWeight w low ^ (t-h) := by
  simp only [powerWeight,profile,pow_add,pow_mul,Finset.prod_mul_distrib,Finset.prod_pow]

private lemma mixed_bound (t h : ℕ) (hh : h ≤ t) :
    2^t * powerWeight rowSum (profile t h)^5 ≤
    powerWeight weight (profile t h)^5 * (words (V := Vertices t) (profile t h)).card^4 := by
  have hi := Nat.pow_le_pow_left (block_bound high (Or.inr rfl)) h
  have lo := Nat.pow_le_pow_left (block_bound low (Or.inl rfl)) (t-h)
  have hsum : 2^t = (2:ℕ)^h * 2^(t-h) := by rw [← pow_add]; congr 1; omega
  rw [hsum, power_mix, power_mix]
  calc
    _ = (2 * powerWeight rowSum high ^ 5)^h * (2 * powerWeight rowSum low ^ 5)^(t-h) := by
      simp only [mul_pow,← pow_mul]
      rw [Nat.mul_comm h 5, Nat.mul_comm (t-h) 5]
      ring
    _ ≤ _ := Nat.mul_le_mul hi lo
    _ = (powerWeight weight high ^ h * powerWeight weight low ^ (t-h))^5 *
        (baseCard high^h * baseCard low^(t-h))^4 := by
      simp only [mul_pow,← pow_mul]
      rw [Nat.mul_comm h 5, Nat.mul_comm (t-h) 5, Nat.mul_comm h 4, Nat.mul_comm (t-h) 4]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mixed_card t h hh) 4)

private noncomputable def misses {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) :=
  univ.filter fun p : Equiv.Perm V => ∀ v, compatible (f v) (f (p v))

private lemma misses_card {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) :
    (misses f).card = (hits f).card * (fiber f f).card := by
  classical
  have partition := Finset.card_eq_sum_card_fiberwise (s := misses f)
    (t := hits f) (f := fun p : Equiv.Perm V => f ∘ p) (fun p hp => by
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,count_reindex f p⟩,(mem_filter.mp hp).2⟩)
  calc
    _ = _ := partition
    _ = ∑ _g ∈ hits f, (fiber f f).card := by
      apply sum_congr rfl
      intro g hg
      have facts := (mem_filter.mp hg)
      have eqset : ((misses f).filter fun p : Equiv.Perm V => f ∘ p = g) = fiber f g := by
        ext p
        simp only [fiber,misses,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
        intro he v
        exact (congrArg (compatible (f v)) (congrFun he v)).mpr (facts.2 v)
      rw [eqset]
      exact fiber_const f g (mem_filter.mp facts.1).2.symm
    _ = _ := by simp

private noncomputable def avoidTuples {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) :=
  Fintype.piFinset fun _ : Fin 5 => misses f

private lemma profile_budget {t h : ℕ} (hh : h ≤ t) (f : Vertices t → Fin 3)
    (hf : count f = profile t h) :
    2^t * (words (V := Vertices t) (profile t h)).card * (avoidTuples f).card ≤
      (Fintype.card (Equiv.Perm (Vertices t)))^5 := by
  classical
  let B := (words (V := Vertices t) (profile t h)).card
  let F := (fiber f f).card
  let H := (hits f).card
  let W := powerWeight weight (profile t h)
  let R := powerWeight rowSum (profile t h)
  have hW : 0 < W := Finset.prod_pos fun i _ => pow_pos
    (show 0 < weight i by fin_cases i <;> decide) _
  have hweight : H * W ≤ R := by simpa [W,R,H,powerWeight,hf] using weighted_hits f
  have hblock : 2^t * R^5 ≤ W^5 * B^4 := mixed_bound t h hh
  have ht : Fintype.card (Equiv.Perm (Vertices t)) = B * F := by simpa [B,F,hf] using fiber_total f
  have hm : (avoidTuples f).card = (H*F)^5 := by simp [avoidTuples,misses_card,H,F]
  rw [ht,hm]
  change 2^t * B * (H*F)^5 ≤ (B*F)^5
  refine Nat.le_of_mul_le_mul_right (c := W^5) ?_ (pow_pos hW _)
  calc
    _ = B * F^5 * (2^t * (H*W)^5) := by ring
    _ ≤ B * F^5 * (2^t * R^5) := by gcongr
    _ ≤ B * F^5 * (W^5 * B^4) := Nat.mul_le_mul_left _ hblock
    _ = _ := by ring

private lemma pow_two_strict (t : ℕ) (ht : 2 ≤ t) : t+1 < 2^t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hs : 2 ≤ t
    · have h := ih hs
      rw [pow_succ]
      omega
    · have : t = 1 := by omega
      subst t; decide

private lemma hitting (t : ℕ) (ht : 2 ≤ t) :
    ∃ p : Fin 5 → Equiv.Perm (Vertices t), ∀ h ≤ t, ∀ f : Vertices t → Fin 3,
      count f = profile t h → ∃ i v, ¬ compatible (f v) (f (p i v)) := by
  classical
  let C (h : ℕ) := words (V := Vertices t) (profile t h)
  let U (h : ℕ) := (C h).biUnion avoidTuples
  let T := (Fintype.card (Equiv.Perm (Vertices t)))^5
  have hT : 0 < T := pow_pos Fintype.card_pos _
  have bound (h : ℕ) (hh : h ≤ t) : 2^t * (U h).card ≤ T := by
    by_cases hB : (C h).card = 0
    · have hz : C h = ∅ := card_eq_zero.mp hB
      simp [U,hz]
    have hp : 0 < (C h).card := Nat.pos_of_ne_zero hB
    have s := Finset.card_biUnion_le (s := C h) (t := avoidTuples)
    refine Nat.le_of_mul_le_mul_right (c := (C h).card) ?_ hp
    calc
      _ = (2^t * (C h).card) * (U h).card := by ring
      _ ≤ (2^t * (C h).card) * ∑ f ∈ C h, (avoidTuples f).card := Nat.mul_le_mul_left _ s
      _ = ∑ f ∈ C h, 2^t * (C h).card * (avoidTuples f).card := Finset.mul_sum ..
      _ ≤ ∑ _f ∈ C h, T := sum_le_sum fun f hf => profile_budget hh f (mem_filter.mp hf).2
      _ = _ := by simp [Nat.mul_comm]
  have scale := pow_two_strict t ht
  let bad := (range (t+1)).biUnion U
  have total : (univ : Finset (Fin 5 → Equiv.Perm (Vertices t))).card = T := by simp [T]
  have gap : bad.card < (univ : Finset (Fin 5 → Equiv.Perm (Vertices t))).card := by
    rw [total]
    have hscaled : 2^t * bad.card ≤ (t+1)*T := calc
      _ ≤ 2^t * ∑ h ∈ range (t+1), (U h).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ h ∈ range (t+1), 2^t * (U h).card := Finset.mul_sum ..
      _ ≤ ∑ _h ∈ range (t+1), T := sum_le_sum fun h hh => bound h (by simpa using hh)
      _ = _ := by simp
    exact Nat.lt_of_mul_lt_mul_left (hscaled.trans_lt (Nat.mul_lt_mul_of_pos_right scale hT))
  obtain ⟨p,_,hp⟩ := exists_mem_notMem_of_card_lt_card gap
  refine ⟨p,?_⟩
  intro h hh f hf
  by_contra! hn
  apply hp
  exact mem_biUnion.mpr ⟨h,mem_range.mpr (by omega),mem_biUnion.mpr
    ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩,Fintype.mem_piFinset.mpr fun i =>
      mem_filter.mpr ⟨mem_univ _,hn i⟩⟩⟩

private lemma sum_count {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) :
    count f 0 + count f 1 + count f 2 = Fintype.card V := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset V))
    (t := (univ : Finset (Fin 3))) (f := f) (fun _ _ => mem_univ _)
  simpa [Fin.sum_univ_three,count,add_assoc] using h.symm

private lemma make_labels {V : Type*} [Fintype V] [DecidableEq V] (A B : Finset V) (hd : Disjoint A B) :
    ∃ f : V → Fin 3, count f 0 = A.card ∧ count f 1 = B.card ∧
      (∀ v, f v = 0 ↔ v ∈ A) ∧ (∀ v, f v = 1 ↔ v ∈ B) := by
  classical
  let f (v : V) : Fin 3 := if v ∈ A then 0 else if v ∈ B then 1 else 2
  have hz (v : V) : f v = 0 ↔ v ∈ A := by
    by_cases ha : v ∈ A <;> by_cases hb : v ∈ B <;> simp [f,ha,hb]
  have ho (v : V) : f v = 1 ↔ v ∈ B := by
    by_cases ha : v ∈ A
    · simp [f,ha,Finset.disjoint_left.mp hd ha]
    · by_cases hb : v ∈ B <;> simp [f,ha,hb]
  refine ⟨f,?_,?_,hz,ho⟩
  · simp [count,hz]
  · simp [count,ho]

private lemma crossing {t : ℕ} (ht : 2006 ≤ t) (p : Fin 5 → Equiv.Perm (Vertices t))
    (hit : ∀ h ≤ t, ∀ f : Vertices t → Fin 3,
      count f = profile t h → ∃ i v, ¬ compatible (f v) (f (p i v)))
    (A B : Finset (Vertices t)) (hd : Disjoint A B)
    (ha : A.card ≤ B.card) (hb : B.card ≤ 8002*t)
    (hab : 20000*t ≤ A.card+B.card+8002*t) :
    ∃ i v, (v ∈ A ∧ p i v ∈ B) ∨ (v ∈ B ∧ p i v ∈ A) := by
  classical
  let h := min t ((A.card-3992*t)/2006)
  have hh : h ≤ t := min_le_left _ _
  have h0 : profile t h 0 ≤ A.card := by
    change 5998*h + 3992*(t-h) ≤ _
    dsimp [h]
    omega
  have h1 : profile t h 1 ≤ B.card := by
    change 5998*h + 8004*(t-h) ≤ _
    dsimp [h]
    omega
  obtain ⟨A',hA',hca⟩ := Finset.exists_subset_card_eq h0
  obtain ⟨B',hB',hcb⟩ := Finset.exists_subset_card_eq h1
  obtain ⟨f,fa,fb,memA,memB⟩ := make_labels A' B' (hd.mono hA' hB')
  obtain ⟨i,v,bad⟩ := hit h hh f (by
    funext j
    fin_cases j
    · exact fa.trans hca
    · exact fb.trans hcb
    · have H := sum_count f
      rw [fa,fb,hca,hcb] at H
      change (5998*h + 3992*(t-h)) + (5998*h + 8004*(t-h)) + count f 2 =
        Fintype.card (Fin t × Fin 20000) at H
      simp only [Fintype.card_prod,Fintype.card_fin] at H
      change count f 2 = 8004*h + 8004*(t-h)
      omega)
  refine ⟨i,v,?_⟩
  unfold compatible at bad
  rcases not_not.mp bad with h | h
  · exact Or.inl ⟨hA' ((memA _).mp h.1), hB' ((memB _).mp h.2)⟩
  · exact Or.inr ⟨hB' ((memB _).mp h.1), hA' ((memA _).mp h.2)⟩

private def near (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
private lemma near_irrefl : ∀ i : Fin 5, ¬ near i i := by unfold near; decide
private lemma no_triangle : ∀ i j k : Fin 5, near i j → near j k → ¬ near i k := by
  unfold near; decide
private def shade (r z : Fin 5) : Fin 3 :=
  if z = r+2 then 0 else if z = r+3 then 1 else 2
private def unshade (r : Fin 5) (i : Fin 3) : Fin 5 :=
  if i = 0 then r+2 else if i = 1 then r+3 else r
private lemma unshade_shade : ∀ r z, ¬near r z → unshade r (shade r z) = z := by
  unfold near unshade shade; decide
private lemma adjacent_shades : ∀ r x y : Fin 5,
    (shade r x = 0 ∧ shade r y = 1 ∨ shade r x = 1 ∧ shade r y = 0) → near x y := by
  unfold shade near; decide

-- The blow-up of the five-cycle and the Ramsey-number transfer follow the construction
-- of @steveDOTdigital in the merged proof of Erdős 1182, variant brandt.
private lemma graph_exists {n : ℕ} (hn : 200000000 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.edgeSet.ncard ≤ 6*n ∧ ¬ Erdos1182.IsTriangleGood G := by
  classical
  let t := n/20000
  have ht : 2006 ≤ t := by dsimp [t]; omega
  obtain ⟨p,hit⟩ := hitting t (by omega)
  obtain ⟨emb⟩ : Nonempty (Vertices t ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simp [Vertices,t]; omega)
  let L (z : Fin 5 × Vertices t) := s(emb z.2,emb (p z.1 z.2))
  let root : Fin n := ⟨0,by omega⟩
  let listed := Finset.univ.image L
  let spokes := Finset.univ.image fun v => s(root,v)
  let E := listed ∪ spokes
  let G := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))
  have spoke (v : Fin n) (hv : root ≠ v) : G.Adj root v :=
    (SimpleGraph.fromEdgeSet_adj _).mpr ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ v)),hv⟩
  refine ⟨G,SimpleGraph.Connected.of_isUniversal (v := root) spoke,?_,?_⟩
  · have bound : G.edgeSet.ncard ≤ E.card := by
      change (SimpleGraph.fromEdgeSet _).edgeSet.ncard ≤ _
      rw [SimpleGraph.edgeSet_fromEdgeSet, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard Set.sdiff_subset
    have a : listed.card ≤ 5*(t*20000) := Finset.card_image_le.trans_eq (by simp [Vertices])
    have b : spokes.card ≤ n := Finset.card_image_le.trans_eq (by simp)
    have h := Finset.card_union_le listed spokes
    dsimp only [E] at bound
    dsimp only [t] at a
    omega
  · intro good
    let N := 2*n-1
    let sizes : Set ℕ := {m | ∀ D : SimpleGraph (Fin m),
      (⊤ : SimpleGraph (Fin 3)).IsContained D ∨ G.IsContained Dᶜ}
    change sInf sizes = N at good
    have ne : sizes.Nonempty := by
      by_contra! hempty
      rw [hempty] at good
      simp [N] at good
      omega
    have minimal := csInf_mem ne
    rw [good] at minimal
    let M := (2*n+4)/5
    obtain ⟨e⟩ : Nonempty (Fin N ↪ Fin 5 × Fin M) :=
      Function.Embedding.nonempty_of_card_le (by simp [M,N]; omega)
    let D : SimpleGraph (Fin N) := {
      Adj := fun a b => near (e a).1 (e b).1
      symm := ⟨fun _ _ h => Or.symm h⟩
      loopless := ⟨fun _ => near_irrefl _⟩ }
    rcases minimal D with red | blue
    · let u := red.some
      exact no_triangle _ _ _
        (u.toHom.map_rel' (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide))
        (u.toHom.map_rel' (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by decide))
        (u.toHom.map_rel' (show (⊤ : SimpleGraph (Fin 3)).Adj 0 2 by decide))
    · let u := blue.some
      let color (v : Fin n) : Fin 5 := (e (u v)).1
      let r := color root
      let d (v : Vertices t) := shade r (color (emb v))
      have ok (v : Vertices t) : ¬ near r (color (emb v)) := by
        by_cases hv : root = emb v
        · rw [← hv]; exact near_irrefl _
        · exact (u.toHom.map_rel' (spoke _ hv)).2
      have cap (i : Fin 3) : count d i ≤ 8002*t := by
        have bound := Finset.card_le_card_of_injOn
          (s := (univ.filter fun v => d v = i))
          (t := (univ : Finset (Fin M))) (fun v => (e (u (emb v))).2)
          (fun _ _ => mem_univ _) (by
            intro x hx y hy heq
            apply emb.injective
            apply u.injective
            apply e.injective
            apply Prod.ext _ heq
            change color (emb x) = color (emb y)
            have hs : d x = d y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
            exact (unshade_shade r _ (ok x)).symm.trans
              ((congrArg (unshade r) hs).trans (unshade_shade r _ (ok y))))
        have hM : M ≤ 8002*t := by dsimp [t,M]; omega
        exact (show count d i ≤ M by simpa [count] using bound).trans hM
      let A := univ.filter fun v => d v = 0
      let B := univ.filter fun v => d v = 1
      have hd : Disjoint A B := disjoint_left.mpr fun v ha hb => by
        have x := (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2
        exact (by decide : (0 : Fin 3) ≠ 1) x
      have total := sum_count d
      simp only [Vertices,Fintype.card_prod,Fintype.card_fin] at total
      have sum : 20000*t ≤ A.card+B.card+8002*t := by
        change 20000*t ≤ count d 0 + count d 1 + 8002*t
        have := cap 2
        omega
      have bad : ∃ i v, (v ∈ A ∧ p i v ∈ B) ∨ (v ∈ B ∧ p i v ∈ A) := by
        by_cases h : A.card ≤ B.card
        · exact crossing ht p hit A B hd h (cap 1) sum
        · obtain ⟨i,v,h'⟩ := crossing ht p hit B A hd.symm (by omega) (cap 0) (by omega)
          exact ⟨i,v,h'.symm⟩
      obtain ⟨i,v,h⟩ := bad
      have badEdge : near (color (emb v)) (color (emb (p i v))) := by
        apply adjacent_shades r
        simpa only [A,B,mem_filter,mem_univ,true_and,d] using h
      have hv : emb v ≠ emb (p i v) := by
        intro h; rw [h] at badEdge; exact near_irrefl _ badEdge
      have edge : G.Adj (emb v) (emb (p i v)) :=
        (SimpleGraph.fromEdgeSet_adj _).mpr
          ⟨mem_union_left _ (mem_image_of_mem L (mem_univ (i,v))),hv⟩
      exact (u.toHom.map_rel' edge).2 badEdge

end BrandtUpper

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1182.erdos_1182.variants.brandt_expects.R2.H1.lean (via LTS Wiki)
namespace BrandtSparse
open Finset SimpleGraph
open scoped Classical

/- The three contraction and extension lemmas below are from the Apache-2.0
reduction by @qtyan0721 (AI-assisted with OpenAI Codex), lines 450–586.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1182.erdos_1182.variants.brandt_expects.R1.H1.R3.lean
See also https://github.com/lefttosolve2/open-math-agents/pull/324634
They are included here since the H1 target imports R2 only. -/
/-- Contract one edge. The cost in edges is at least one and the cost
in vertices is exactly one, even in the presence of common neighbours.
The output is a placement with exactly the specified collision. -/
lemma fold_edge {W V : Type} [Fintype W] (J : SimpleGraph W) (B : SimpleGraph V)
    (conn : J.Connected) {x y : W} (e : J.Adj x y)
    (ih : ∀ (U : Type) [Fintype U] (K : SimpleGraph U), K.Connected →
      Fintype.card U + 1 = Fintype.card W → K.edgeSet.ncard + 1 ≤ J.edgeSet.ncard →
      K.IsContained B) :
    ∃ f : W → V, f x = f y ∧
      (∀ a b, a ≠ x → b ≠ x → f a = f b → a = b) ∧
      (∀ a b, J.Adj a b → f a ≠ f b → B.Adj (f a) (f b)) := by
  classical
  let U := {w : W // w ≠ x}
  let p (a : W) : U := if h : a ≠ x then ⟨a,h⟩ else ⟨y,e.ne.symm⟩
  have px : p x = p y := by simp [p, e.ne.symm]
  have back (w : U) : p w.val = w := by simp [p,w.property]
  let S := J.edgeSet \ {s(x,y)}
  let K := fromEdgeSet (Sym2.map p '' S)
  have step (a b : W) (ab : J.Adj a b) (ne : p a ≠ p b) : K.Adj (p a) (p b) := by
    refine (fromEdgeSet_adj _).mpr ⟨⟨s(a,b), ⟨ab, ?_⟩, rfl⟩, ne⟩
    intro bad
    have eq := congrArg (Sym2.map p) (show s(a,b) = s(x,y) from bad)
    rw [Sym2.map_mk, Sym2.map_mk, px, Sym2.eq_iff] at eq
    rcases eq with h | h <;> exact ne (h.1.trans h.2.symm)
  have lift {a b : W} (q : J.Walk a b) : K.Reachable (p a) (p b) := by
    induction q with
    | nil => exact Reachable.rfl
    | @cons a b c ab _ rest =>
      by_cases h : p a = p b
      · rw [h]; exact rest
      exact (step a b ab h).reachable.trans rest
  have kc : K.Connected := by
    refine (connected_iff K).mpr ⟨?_, ⟨p y⟩⟩
    intro a b
    obtain ⟨q⟩ := conn a.val b.val
    simpa only [back] using lift q
  have edge : K.edgeSet.ncard + 1 ≤ J.edgeSet.ncard := by
    have hl : K.edgeSet ⊆ Sym2.map p '' S := by
      unfold K
      rw [edgeSet_fromEdgeSet]
      exact Set.sdiff_subset
    have bound : K.edgeSet.ncard ≤ S.ncard := (Set.ncard_le_ncard hl).trans
      (Set.ncard_image_le (f := Sym2.map p) (s := S))
    exact (Nat.add_le_add_right bound 1).trans_eq
      (Set.ncard_sdiff_singleton_add_one (show s(x,y) ∈ J.edgeSet from e))
  have size : Fintype.card U + 1 = Fintype.card W := by
    have pos := Fintype.card_pos_iff.mpr (show Nonempty W from ⟨x⟩)
    change Fintype.card {a // ¬ a = x} + 1 = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  obtain ⟨f,hf⟩ := isContained_iff_exists_le_comap.mp (ih U K kc size edge)
  refine ⟨fun a => f (p a), congrArg f px, ?_, ?_⟩
  · intro a b ha hb h
    have t := congrArg Subtype.val (f.injective h)
    simpa only [p, dif_pos ha, dif_pos hb] using t
  · intro a b h ne
    exact hf (step a b h (fun eq => ne (congrArg f eq)))

/-- Choose a fresh position for one end, optionally avoiding a position
already chosen for the other end. Only external neighbours matter. -/
lemma fresh {W V : Type} [Fintype W] [Fintype V]
    (J : SimpleGraph W) (C : SimpleGraph V) (f : W → V) {x y : W}
    (e : J.Adj x y) (same : f x = f y) (T : Finset V) (D : ℕ)
    (deg : ∀ v, (C.neighborSet v).ncard ≤ D)
    (room : Fintype.card W + ((J.neighborSet x).ncard - 1) * D + T.card ≤ Fintype.card V) :
    ∃ p, p ∉ T ∧ (∀ w, p ≠ f w) ∧
      ∀ w, w ≠ y → J.Adj x w → Cᶜ.Adj p (f w) := by
  classical
  let A := (Finset.univ.erase x).image f
  let L := (J.neighborFinset x).erase y
  let B := L.biUnion (fun w => C.neighborFinset (f w))
  have la : A.card ≤ Fintype.card W - 1 := by
    apply Finset.card_image_le.trans
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  have ll : L.card = (J.neighborSet x).ncard - 1 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset J x y).mpr e)]
    simp [← Set.ncard_coe_finset]
  have lb : B.card ≤ L.card * D := by
    apply Finset.card_biUnion_le_card_mul
    intro w _
    simpa [← Set.ncard_coe_finset] using deg (f w)
  have total : (A ∪ B ∪ T).card < (Finset.univ : Finset V).card := by
    have pos := Fintype.card_pos_iff.mpr (show Nonempty W from ⟨x⟩)
    have := Finset.card_union_le A B
    have := Finset.card_union_le (A ∪ B) T
    rw [ll] at lb
    rw [Finset.card_univ]
    omega
  obtain ⟨p,_,hp⟩ := Finset.exists_mem_notMem_of_card_lt_card total
  simp only [Finset.mem_union, not_or] at hp
  have free (w : W) : p ≠ f w := by
    intro h
    apply hp.1.1
    by_cases hw : w = x
    · exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨e.ne.symm,Finset.mem_univ _⟩,
        by rw [← same, ← hw, ← h]⟩
    exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hw,Finset.mem_univ _⟩, h.symm⟩
  refine ⟨p,hp.2,free,fun w ne adj => (compl_adj C _ _).mpr ⟨free w, fun red => ?_⟩⟩
  exact hp.1.2 (Finset.mem_biUnion.mpr ⟨w, Finset.mem_erase.mpr
    ⟨ne,(mem_neighborFinset J _ _).mpr adj⟩,(mem_neighborFinset C _ _).mpr red.symm⟩)

/-- One endpoint alone can be moved if its entire neighbourhood
does not have enough red capacity. -/
lemma single {W V : Type} [Fintype W] [Fintype V] (J : SimpleGraph W)
    (C : SimpleGraph V) {x y : W} (e : J.Adj x y) (D : ℕ)
    (deg : ∀ v, (C.neighborSet v).ncard ≤ D)
    (f : W → V) (same : f x = f y)
    (inj : ∀ a b, a ≠ x → b ≠ x → f a = f b → a = b)
    (blue : ∀ a b, J.Adj a b → f a ≠ f b → Cᶜ.Adj (f a) (f b))
    (room : Fintype.card W + (J.neighborSet x).ncard * D ≤ Fintype.card V) :
    J.IsContained Cᶜ := by
  classical
  have cap : (C.neighborFinset (f y)).card ≤ D := by
    simpa [← Set.ncard_coe_finset] using deg (f y)
  have pos := Set.ncard_sdiff_singleton_add_one (show y ∈ J.neighborSet x from e)
  rw [Set.ncard_sdiff_singleton_of_mem (show y ∈ J.neighborSet x from e)] at pos
  have m := congrArg (fun i => i * D) pos
  simp only [Nat.add_mul, one_mul] at m
  obtain ⟨p,hp,fp,lp⟩ := fresh J C f e same (C.neighborFinset (f y)) D deg (by omega)
  have ok (w : W) (hw : J.Adj x w) : Cᶜ.Adj p (f w) := by
    by_cases h : w = y
    · subst w
      exact (compl_adj C _ _).mpr ⟨fp _,fun r => hp ((mem_neighborFinset C _ _).mpr r.symm)⟩
    exact lp w h hw
  let g (a : W) := if a = x then p else f a
  have one : Function.Injective g := by
    intro a b h
    dsimp [g] at h
    split_ifs at h <;> grind
  refine isContained_iff_exists_le_comap.mpr ⟨⟨g,one⟩, ?_⟩
  intro a b ab
  change Cᶜ.Adj (g a) (g b)
  by_cases ax : a = x
  · subst a; simpa [g,ab.ne.symm] using ok _ ab
  by_cases bx : b = x
  · subst b; simpa [g,ab.ne] using (ok _ ab.symm).symm
  simpa only [g,if_neg ax,if_neg bx] using blue _ _ ab (fun h => ab.ne (inj _ _ ax bx h))

/-- E counts the total excess above minimum degree d. The first estimate
links that excess to the number s-D of extra guest vertices. -/
theorem scale {n s a m d q D E : ℕ}
    (hd : 0 < D) (big : 50*D ≤ n) (hs : s ≤ n) (ha : D ≤ a) (hsa : a < s)
    (low : 2*n ≤ s + d*D) (upper : s*d+E ≤ 2*n+2*s+2)
    (lt : d < s) (hsize : m+a = 2*n-1) (hpriv : 2*(m+a) ≤ a*D+3*a)
    (hq : q = (d+1)/2) :
    3*q ≤ a ∧ 80*D + 8*q*D ≤ 5*m ∧
    (s-a)*(m+a) + (2*(s-a)*d + E)*D + E*D < a*(10*D) := by
  have d50 : 50 ≤ d :=
    Nat.le_of_mul_le_mul_right (show 50*D ≤ d*D by omega) hd
  have sd : (s-D)*d + E ≤ 3*s + 2 := by
    have le := Nat.mul_le_mul_right d (show D ≤ s by omega)
    rw [mul_comm D] at le
    rw [Nat.sub_mul, mul_comm D d]
    omega
  have slim := Nat.mul_le_mul_left (s-D) d50
  have slim' : 50*(s-D) ≤ 3*s+2 := by rw [mul_comm]; omega
  have ek : (s-a)*d + E ≤ 3*s + 2 := by
    have := Nat.mul_le_mul_right d (show s-a ≤ s-D by omega)
    omega
  have bd : d*D ≤ 2*n+2*D := by
    have sub : (s-D)*d + D*d = s*d := by rw [← add_mul, Nat.sub_add_cancel (by omega)]
    rw [mul_comm D] at sub
    omega
  have bq : 2*q*D ≤ 2*n+3*D := by
    have := Nat.mul_le_mul_right D (show 2*q ≤ d+1 by omega)
    rw [add_mul,one_mul] at this
    omega
  have comp : 3*q ≤ a :=
    Nat.le_of_mul_le_mul_right (show 3*q*D ≤ a*D by
      have heq : 2*(3*q*D) = 3*(2*q*D) := by ring
      omega) hd
  refine ⟨comp, ?_, ?_⟩
  · have : 8*q*D = 4*(2*q*D) := by ring
    omega
  · have km := Nat.mul_le_mul_left (s-a) (show m+a ≤ (d+2)*D by
      rw [add_mul]; omega)
    have kl : 3*((s-a)*d)+2*(s-a)+2*E < 10*a := by omega
    have kn := Nat.mul_lt_mul_of_pos_right kl hd
    calc
      _ ≤ (s-a)*((d+2)*D) + (2*(s-a)*d + E)*D + E*D := by omega
      _ = (3*((s-a)*d)+2*(s-a)+2*E)*D := by ring
      _ < 10*a*D := kn
      _ = _ := by ring

/-- An independence bound from the edges crossing a maximum independent set.
In a triangle-free graph, two outside vertices with the same unique neighbor
in the set could replace that neighbor and enlarge the set. -/
theorem indep_bound {V : Type} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (I : Finset V) (D : ℕ)
    (hc : ∀ x y z, C.Adj x y → C.Adj x z → ¬ C.Adj y z)
    (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)
    (hm : ∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) → A.card ≤ I.card)
    (hd : ∀ x, C.degree x ≤ D) :
    2 * Fintype.card V ≤ I.card * D + 3 * I.card := by
  let J := Iᶜ
  let N := fun x => I.filter (C.Adj x)
  let S := J.filter fun x => (N x).card = 1
  have extend {A : Finset V} {v : V} (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y)
      (hv : ∀ y ∈ A, ¬ C.Adj v y) :
      ∀ x ∈ insert v A, ∀ y ∈ insert v A, ¬ C.Adj x y := by
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · exact C.irrefl hxy
    · exact hv y hy' hxy
    · exact hv x hx' hxy.symm
    · exact hA x hx' y hy' hxy
  have pos : ∀ x ∈ J, 0 < (N x).card := by
    intro x hx
    by_contra hz
    have hn : ∀ i ∈ I, ¬ C.Adj x i := by
      intro i hi' hxi
      exact hz (card_pos.mpr ⟨i, mem_filter.mpr ⟨hi', hxi⟩⟩)
    have h := hm _ (extend hi hn)
    rw [card_insert_of_notMem (mem_compl.mp hx)] at h
    omega
  -- The unique neighbor map on S is injective.
  have single : S.card ≤ I.card := by
    let f := fun x => if h : (N x).card = 1 then
      Classical.choose (card_eq_one.mp h) else x
    have eq : ∀ x ∈ S, N x = {f x} := by
      intro x hx
      have h : (N x).card = 1 := (mem_filter.mp hx).2
      unfold f
      rw [dif_pos h]
      exact Classical.choose_spec (card_eq_one.mp h)
    have mem : ∀ x ∈ S, f x ∈ I ∧ C.Adj x (f x) := by
      intro x hx
      have h : f x ∈ N x := by rw [eq x hx]; exact mem_singleton_self _
      exact mem_filter.mp h
    refine card_le_card_of_injOn f (fun x hx => (mem x hx).1) ?_
    intro x hx y hy he
    by_contra hne
    have hx' : x ∉ I := mem_compl.mp (mem_filter.mp hx).1
    have hy' : y ∉ I := mem_compl.mp (mem_filter.mp hy).1
    have hxy : ¬ C.Adj x y := by
      have hfy := (mem y hy).2
      rw [← he] at hfy
      exact hc (f x) x y (mem x hx).2.symm hfy.symm
    have erase : ∀ z ∈ S, f z = f x → ∀ i ∈ I.erase (f x), ¬ C.Adj z i := by
      intro z hz hf i hix hzi
      obtain ⟨hne', hI⟩ := mem_erase.mp hix
      have h : i ∈ N z := mem_filter.mpr ⟨hI, hzi⟩
      rw [eq z hz, hf] at h
      exact hne' (mem_singleton.mp h)
    have hA := extend (A := I.erase (f x))
      (fun u hu v hv => hi u (mem_erase.mp hu).2 v (mem_erase.mp hv).2)
      (erase y hy he.symm)
    have hB := hm _ (extend (v := x) hA (by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hxy
      · exact erase x hx rfl z hz))
    have hnx : x ∉ insert y (I.erase (f x)) := by simp [hne, hx']
    have hny : y ∉ I.erase (f x) := by simp [hy']
    rw [card_insert_of_notMem hnx, card_insert_of_notMem hny,
      card_erase_of_mem (mem x hx).1] at hB
    omega
  -- Count the edges between I and J from both ends.
  have upper : (∑ x ∈ J, (N x).card) ≤ I.card * D := by
    calc
      _ = ∑ i ∈ I, (J.filter fun x => C.Adj x i).card := by
        simp only [N, card_filter]
        rw [sum_comm]
      _ ≤ ∑ _i ∈ I, D := by
        refine sum_le_sum ?_
        intro i _
        apply le_trans _ (hd i)
        rw [← C.card_neighborFinset_eq_degree i]
        exact card_le_card fun x hx => (C.mem_neighborFinset i x).mpr (mem_filter.mp hx).2.symm
      _ = _ := sum_const_nat (fun _ _ => rfl)
  have lower : J.card * 2 ≤ (∑ x ∈ J, (N x).card) + S.card := by
    calc
      _ = ∑ _x ∈ J, 2 := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ x ∈ J, ((N x).card + if (N x).card = 1 then 1 else 0) := by
        refine sum_le_sum ?_
        intro x hx
        have hp := pos x hx
        split <;> omega
      _ = _ := by rw [sum_add_distrib]; unfold S; rw [card_filter]
  have partition : I.card + J.card = Fintype.card V := card_add_card_compl I
  omega

private def clearMaps {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (T : Finset A) (Z : Finset B) : Finset (A ≃ B) :=
  univ.filter fun f => ∀ x ∈ T, f x ∉ Z

/-- An equivalence avoiding Z on T that fails on P has a witness in P.
Swap that witness with any point outside T and record its old image.
The record recovers the swapped point, hence also the original equivalence. -/
private theorem avoid_step {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (T P : Finset A) (Z : Finset B) (hd : Disjoint T P) :
    (Fintype.card A - T.card) * ((clearMaps T Z).card - (clearMaps (T ∪ P) Z).card) ≤
      P.card * Z.card * (clearMaps T Z).card := by
  let F := clearMaps T Z \ clearMaps (T ∪ P) Z
  have bad (f : A ≃ B) (hf : f ∈ F) : ∃ w ∈ P, f w ∈ Z := by
    obtain ⟨ht, hn⟩ := mem_sdiff.mp hf
    by_contra fail
    apply hn
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact (mem_filter.mp ht).2 x hx
    · exact fun hz => fail ⟨x, hx, hz⟩
  let pick (p : A × (A ≃ B)) : A :=
    if h : p.2 ∈ F then Classical.choose (bad p.2 h) else p.1
  let moved (p : A × (A ≃ B)) := (Equiv.swap p.1 (pick p)).trans p.2
  let record (p : A × (A ≃ B)) := ((pick p, p.2 (pick p)), moved p)
  have recovery (p : A × (A ≃ B)) : moved p p.1 = p.2 (pick p) := by
    simp only [moved, Equiv.trans_apply, Equiv.swap_apply_left]
  have hinj : Function.Injective record := by
    intro p s h
    have hw : pick p = pick s := congrArg (fun r => r.1.1) h
    have hz : p.2 (pick p) = s.2 (pick s) := congrArg (fun r => r.1.2) h
    have hg : moved p = moved s := congrArg Prod.snd h
    have hx : p.1 = s.1 := by
      apply (moved p).injective
      rw [recovery, hz, hg, recovery]
    refine Prod.ext hx ?_
    unfold moved at hg
    rw [hx, hw] at hg
    apply Equiv.ext
    intro y
    obtain ⟨x, rfl⟩ := (Equiv.swap s.1 (pick s)).surjective y
    exact congrArg (fun g : A ≃ B => g x) hg
  have hcount : (Tᶜ ×ˢ F).card ≤ ((P ×ˢ Z) ×ˢ clearMaps T Z).card := by
    refine card_le_card_of_injOn record ?_ hinj.injOn
    intro p hp
    obtain ⟨hx, hf⟩ := mem_product.mp hp
    have hw : pick p ∈ P ∧ p.2 (pick p) ∈ Z := by
      unfold pick
      rw [dif_pos hf]
      exact Classical.choose_spec (bad p.2 hf)
    refine mem_product.mpr ⟨mem_product.mpr hw, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro y hy
    have hyx : y ≠ p.1 := fun he => mem_compl.mp hx (he ▸ hy)
    have hyw : y ≠ pick p := fun he => disjoint_left.mp hd hy (he.symm ▸ hw.1)
    change p.2 (Equiv.swap p.1 (pick p) y) ∉ Z
    rw [Equiv.swap_apply_of_ne_of_ne hyx hyw]
    exact (mem_filter.mp (mem_sdiff.mp hf).1).2 y hy
  have hsub : clearMaps (T ∪ P) Z ⊆ clearMaps T Z := by
    intro f hf
    exact mem_filter.mpr ⟨mem_univ _, fun x hx =>
      (mem_filter.mp hf).2 x (mem_union.mpr (.inl hx))⟩
  unfold F at hcount
  rw [card_product, card_product, card_product, card_compl, card_sdiff_of_subset hsub] at hcount
  exact hcount

private theorem avoid_arithmetic (a q z M m r : ℕ)
    (ha : 0 < a) (hc : 3*q ≤ a)
    (h₁ : a * (M-m) ≤ z*M) (h₂ : (a-q) * (m-r) ≤ z*m) :
    5*a*M ≤ 8*a*r + 8*z*M := by
  by_cases h : 5*a ≤ 8*z
  · exact (Nat.mul_le_mul_right M h).trans (Nat.le_add_left _ _)
  have h₃ : 2*a * (m-r) ≤ 3*z*m := by
    calc
      _ ≤ 3*(a-q) * (m-r) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [Nat.mul_assoc, Nat.mul_assoc 3 z]; exact Nat.mul_le_mul_left 3 h₂
  rw [Nat.mul_sub] at h₁ h₃
  have t₁ : a*M ≤ a*m + z*M := by omega
  have t₂ : 2*a*m ≤ 2*a*r + 3*z*m := by omega
  have sq : 4*a*z ≤ a*a + 4*z*z := by
    rcases le_total a (2*z) with h' | h'
    · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h'
      nlinarith only [congrArg (fun x => x*x) hu, Nat.mul_le_mul_left a hu.le,
        Nat.mul_le_mul_left a hu.ge, Nat.zero_le (u*u)]
    · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h'
      rw [hu]
      nlinarith
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 3*z ≤ 2*a by omega)
  apply Nat.le_of_mul_le_mul_left _ ha
  linarith only [Nat.mul_le_mul_left u t₁, Nat.mul_le_mul_left a t₂,
    congrArg (fun b => b*(a*M)) hu, congrArg (fun b => b*(a*m)) hu,
    congrArg (fun b => b*(z*M)) hu, Nat.mul_le_mul_right M sq]

/-- Count bijections avoiding a forbidden rectangle by splitting its inputs
into two groups of size at most q. -/
theorem avoid {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (R : Finset A) (Z : Finset B) (q : ℕ)
    (hr : R.card ≤ 2*q) (hc : 3*q ≤ Fintype.card A) :
    5 * Fintype.card A * Fintype.card (A ≃ B) ≤
      8 * Fintype.card A * (Finset.univ.filter (fun f : A ≃ B => ∀ x ∈ R, f x ∉ Z)).card +
      8 * q * Z.card * Fintype.card (A ≃ B) := by
  by_cases hb : Fintype.card B = 0
  · rw [Fintype.card_congr e, hb]
    simp
  have ha : 0 < Fintype.card A := by rw [Fintype.card_congr e]; omega
  obtain ⟨T, ht, hsize⟩ := exists_subset_card_eq (min_le_right q R.card)
  let P := R \ T
  have htq : T.card ≤ q := by omega
  have hpq : P.card ≤ q := by
    unfold P
    rw [card_sdiff_of_subset ht]
    omega
  have hempty : clearMaps (∅ : Finset A) Z = univ := by simp [clearMaps]
  have hdis : Disjoint T P := disjoint_left.mpr fun _ hx hp => (mem_sdiff.mp hp).2 hx
  have hu : T ∪ P = R := union_sdiff_of_subset ht
  rw [Nat.mul_assoc 8 q Z.card]
  apply avoid_arithmetic _ q _ _ (clearMaps T Z).card _ ha hc
  · have first := avoid_step (∅ : Finset A) T Z (by simp)
    rw [empty_union, hempty, card_univ, card_empty, Nat.sub_zero] at first
    exact first.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ htq))
  · have next := avoid_step T P Z hdis
    rw [hu] at next
    exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left htq _)).trans
      (next.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpq)))

private theorem row_arithmetic (a s D q M z r : ℕ) (ha : 0 < a)
    (hb : 80*D + 8*q*D ≤ 5*s) (hz : z ≤ a*D)
    (h : s * (5*a*M) ≤ 8*a*r + 8*q*z*M) :
    10*D*M ≤ r := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*a by omega)
  linarith only [h, Nat.mul_le_mul_right (a*M) hb,
    Nat.mul_le_mul_right M (Nat.mul_le_mul_left (8*q) hz)]

/-- Sum the avoidance estimate over the available target vertices.
This gives the desired average size of a single truncated list. -/
private theorem row_count {A B Y : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (e : A ≃ B) (R : Finset A) (S : Finset Y) (Z : Y → Finset B)
    (D q : ℕ) (ha : 0 < Fintype.card A) (hr : R.card ≤ 2*q)
    (qa : 3*q ≤ Fintype.card A) (hb : 80*D + 8*q*D ≤ 5*S.card)
    (hz : ∑ y ∈ S, (Z y).card ≤ Fintype.card A * D) :
    10*D * Fintype.card (A ≃ B) ≤
      ∑ f : A ≃ B, (S.filter fun y => ∀ x ∈ R, f x ∉ Z y).card := by
  let count (y : Y) := (univ.filter fun f : A ≃ B => ∀ x ∈ R, f x ∉ Z y).card
  have hcount : ∑ y ∈ S, count y =
      ∑ f : A ≃ B, (S.filter fun y => ∀ x ∈ R, f x ∉ Z y).card := by
    unfold count
    simp only [Finset.card_filter]
    exact sum_comm
  rw [← hcount]
  apply row_arithmetic _ _ _ _ _ _ _ ha hb hz
  have h := sum_le_sum (s := S) (fun y _ => avoid e R (Z y) q hr qa)
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, sum_add_distrib, ← mul_sum,
    ← sum_mul, ← mul_sum] at h
  exact h

/-- Choose a single equivalence attaining at least the average of the
total list size. The restrictions may differ from row to row. -/
private theorem simultaneous_lists {A B X Y : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (e : A ≃ B) (T : Finset X) (R : X → Finset A)
    (S : Finset Y) (Z : Y → Finset B) (D q : ℕ) (ha : 0 < Fintype.card A)
    (hr : ∀ x, (R x).card ≤ 2*q) (qa : 3*q ≤ Fintype.card A)
    (hb : 80*D + 8*q*D ≤ 5*S.card) (hz : ∑ y ∈ S, (Z y).card ≤ Fintype.card A * D) :
    ∃ f : A ≃ B, T.card * (10*D) ≤
      ∑ x ∈ T, (S.filter fun y => ∀ z ∈ R x, f z ∉ Z y).card := by
  let total (f : A ≃ B) := ∑ x ∈ T, (S.filter fun y => ∀ z ∈ R x, f z ∉ Z y).card
  obtain ⟨f, _, hf⟩ := exists_max_image univ total ⟨e, mem_univ _⟩
  have hm : 0 < Fintype.card (A ≃ B) := Fintype.card_pos_iff.mpr ⟨e⟩
  refine ⟨f, Nat.le_of_mul_le_mul_right ?_ hm⟩
  calc
    T.card * (10*D) * Fintype.card (A ≃ B) =
        ∑ _x ∈ T, 10*D * Fintype.card (A ≃ B) := by
      rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_assoc]
    _ ≤ ∑ x ∈ T, ∑ g : A ≃ B, (S.filter fun y => ∀ z ∈ R x, g z ∉ Z y).card :=
      sum_le_sum fun x _ => row_count e (R x) S Z D q ha (hr x) qa hb hz
    _ = ∑ g, total g := sum_comm
    _ ≤ ∑ _g : A ≃ B, total f := sum_le_sum hf
    _ = total f * Fintype.card (A ≃ B) := by
      rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]

/-- Each element of I rules out at most D vertices outside I. -/
private theorem forbidden_sum {V : Type} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (I : Finset V)
    (D : ℕ) (hd : ∀ y, C.degree y ≤ D) :
    ∑ y ∈ Iᶜ, ((univ : Finset I).filter fun i => C.Adj y i.val).card ≤ I.card * D := by
  simp only [Finset.card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : I, D := by
      refine sum_le_sum fun i _ => ?_
      rw [sum_boole, Nat.cast_id]
      apply le_trans _ (hd i)
      rw [← C.card_neighborFinset_eq_degree]
      exact card_le_card fun y hy => (C.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2.symm
    _ = I.card * D := by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, Nat.cast_id]

/-- Reinstating one omitted neighbor deletes at most D list entries. -/
private theorem restore_bound {V A : Type} [Fintype V] [DecidableEq V] [DecidableEq A]
    (C : SimpleGraph V) [DecidableRel C.Adj] (D : ℕ) (hd : ∀ y, C.degree y ≤ D)
    (N R : Finset A) (f : A → V) (L : Finset V) (k d : ℕ)
    (hr : R ⊆ N) (hc : R.card = min d N.card) (hk : N.card ≤ k) :
    L.card ≤ (L \ (N \ R).biUnion (fun z => C.neighborFinset (f z))).card + (k-d)*D := by
  have hsize : (N \ R).card ≤ k-d := by
    rw [card_sdiff_of_subset hr, hc]
    omega
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add (le_refl _)
    ((card_biUnion_le_card_mul _ _ D (fun z _ => hd (f z))).trans
      (Nat.mul_le_mul_right _ hsize)))

/-- Assign U to I and give each vertex a list of possible images outside I,
respecting every adjacency constraint to the assigned vertices. -/
theorem lists {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph W) [DecidableRel G.Adj] (C : SimpleGraph V) [DecidableRel C.Adj]
    (U : Finset W) (I : Finset V) (D d q E : ℕ)
    (hd : ∀ y, C.degree y ≤ D) (he : (∑ x, (G.degree x - d)) = E)
    (hu : U.card = I.card) (ha : 0 < I.card) (hq : d ≤ 2*q) (qa : 3*q ≤ I.card)
    (hb : 80*D + 8*q*D ≤ 5*Iᶜ.card) :
    ∃ (f : W → V) (L : W → Finset V), Set.InjOn f ↑U ∧ (∀ x ∈ U, f x ∈ I) ∧
      (∀ x ∈ U, ∀ y ∈ L x, y ∉ I ∧ ∀ z ∈ U, G.Adj x z → ¬ C.Adj y (f z)) ∧
      U.card * (10*D) ≤ (∑ x ∈ U, (L x).card) + E*D := by
  let N (x : W) := (univ : Finset U).filter fun z => G.Adj x z.val
  let Z (y : V) := (univ : Finset I).filter fun i => C.Adj y i.val
  let e : ↥U ≃ ↥I := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hu)
  have hn (x : W) : (N x).card ≤ G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_le_card_of_injOn Subtype.val
      (fun _ h => (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2) Subtype.val_injective.injOn
  choose R hsub hsize using (fun x : W => exists_subset_card_eq (min_le_right d (N x).card))
  have hr (x : W) : (R x).card ≤ 2*q := by rw [hsize]; exact (min_le_left _ _).trans hq
  have hcard : Fintype.card U = I.card := (Fintype.card_coe U).trans hu
  obtain ⟨p, hp⟩ := simultaneous_lists e U R Iᶜ Z D q (by rw [hcard]; exact ha)
    hr (by rw [hcard]; exact qa) hb (by rw [hcard]; exact forbidden_sum C I D hd)
  let f : W → V := Function.extend (fun u : U => u.val) (fun u => (p u).val)
    (fun _ => Classical.arbitrary V)
  have hf (u : U) : f u = (p u).val := Subtype.val_injective.extend_apply _ _ u
  let start (x : W) := Iᶜ.filter fun y => ∀ z ∈ R x, p z ∉ Z y
  let omitted (x : W) := (N x \ R x).biUnion fun z => C.neighborFinset (p z).val
  let L (x : W) := start x \ omitted x
  refine ⟨f, L, ?_, ?_, ?_, ?_⟩
  · intro x hx z hz heq
    rw [hf ⟨x, hx⟩, hf ⟨z, hz⟩] at heq
    exact congrArg Subtype.val (p.injective (Subtype.ext heq))
  · intro x hx
    rw [hf ⟨x, hx⟩]
    exact (p ⟨x, hx⟩).property
  · intro x _ y hy
    obtain ⟨hstart, hmiss⟩ := mem_sdiff.mp hy
    obtain ⟨hout, hgood⟩ := mem_filter.mp hstart
    refine ⟨mem_compl.mp hout, ?_⟩
    intro z hz hxz hbad
    let u : U := ⟨z, hz⟩
    rw [hf u] at hbad
    by_cases h : u ∈ R x
    · exact hgood u h (mem_filter.mpr ⟨mem_univ _, hbad⟩)
    · exact hmiss (mem_biUnion.mpr ⟨u, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxz⟩, h⟩,
        (C.mem_neighborFinset _ _).mpr hbad.symm⟩)
  · have hrestore (x : W) : (start x).card ≤ (L x).card + (G.degree x - d)*D :=
      restore_bound C D hd (N x) (R x) (fun z => (p z).val) (start x)
        (G.degree x) d (hsub x) (hsize x) (hn x)
    have hsum := sum_le_sum (s := U) (fun x _ => hrestore x)
    rw [sum_add_distrib, ← sum_mul] at hsum
    have hE : ∑ x ∈ U, (G.degree x - d) ≤ E := by
      rw [← he]
      exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    exact hp.trans (hsum.trans (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ hE)))

/-- If the total list size exceeds the cost of all current constraints,
some vertex outside the current set still has room in its list. -/
theorem growth {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph W) [DecidableRel G.Adj] (U : Finset W) (I : Finset V)
    (D d E : ℕ) (L : W → Finset V)
    (hl : ∀ x ∈ U, ∀ y ∈ L x, y ∉ I)
    (he : (∑ x, (G.degree x - d)) = E) (hu : U.card = I.card)
    (hbig : U.card * (10*D) ≤ (∑ x ∈ U, (L x).card) + E*D)
    (hsmall : (Uᶜ).card*((Iᶜ).card+I.card) + (2*(Uᶜ).card*d + E)*D + E*D <
      I.card*(10*D)) :
    ∀ X : Finset W, X ⊆ U → X.card < (Uᶜ).card →
      ∃ x ∈ U, x ∉ X ∧ X.card + (G.neighborFinset x ∩ (X ∪ Uᶜ)).card * D < (L x).card := by
  intro X hX hx
  let H := X ∪ Uᶜ
  let k := (Uᶜ).card
  let m := (Iᶜ).card
  have hxk : X.card ≤ k := hx.le
  have hsize : H.card ≤ 2*k := by
    have h : H.card ≤ X.card + k := card_union_le X Uᶜ
    omega
  -- Count incidences into H by their endpoints in H.
  have hcross : (∑ x ∈ U, (G.neighborFinset x ∩ H).card) ≤ ∑ v ∈ H, G.degree v := by
    calc
      _ = ∑ x ∈ U, ∑ v ∈ H, if G.Adj x v then 1 else (0 : ℕ) := by
        refine sum_congr rfl fun x _ => ?_
        rw [← card_filter]
        congr 1
        ext v
        simp [and_comm]
      _ = ∑ v ∈ H, ∑ x ∈ U, if G.Adj x v then 1 else (0 : ℕ) := sum_comm
      _ ≤ _ := by
        refine sum_le_sum fun v _ => ?_
        rw [← card_filter, ← G.card_neighborFinset_eq_degree]
        exact card_le_card fun x hx' => (G.mem_neighborFinset v x).mpr (mem_filter.mp hx').2.symm
  have hdegree : (∑ v ∈ H, G.degree v) ≤ 2*k*d + E := by
    calc
      _ ≤ ∑ v ∈ H, (d + (G.degree v - d)) :=
        sum_le_sum fun v _ => by omega
      _ = H.card*d + ∑ v ∈ H, (G.degree v - d) := by
        rw [sum_add_distrib]
        congr 1
        exact sum_const_nat (fun _ _ => rfl)
      _ ≤ _ := by
        rw [← he]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hsize)
          (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  by_contra hnone
  -- For x in X use only the list cap. For each remaining x use failure to grow.
  have hlocal (x : W) (hU : x ∈ U) :
      (L x).card ≤ ((if x ∈ X then 1 else 0)*m + k) +
        (G.neighborFinset x ∩ H).card * D := by
    by_cases h : x ∈ X
    · have cap : (L x).card ≤ m :=
        card_le_card (show L x ⊆ Iᶜ from fun y hy => mem_compl.mpr (hl x hU y hy))
      rw [if_pos h, Nat.one_mul]
      omega
    · have fail : (L x).card ≤ X.card + (G.neighborFinset x ∩ H).card * D :=
        le_of_not_gt fun hlt => hnone ⟨x, hU, h, hlt⟩
      rw [if_neg h, Nat.zero_mul, Nat.zero_add]
      exact fail.trans (Nat.add_le_add_right hxk _)
  have hcount : (∑ x ∈ U, if x ∈ X then 1 else (0 : ℕ)) = X.card := by
    rw [← card_filter]
    congr 1
    ext x
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨hX h, h⟩⟩
  have hsum : (∑ x ∈ U, (L x).card) ≤ k*(m+I.card) + (2*k*d + E)*D := by
    calc
      _ ≤ _ := sum_le_sum hlocal
      _ = (X.card*m + U.card*k) + (∑ x ∈ U, (G.neighborFinset x ∩ H).card)*D := by
        rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, hcount]
        have hc : (∑ _x ∈ U, k) = U.card*k := sum_const_nat (fun _ _ => rfl)
        rw [hc]
      _ ≤ _ := by
        rw [hu, Nat.mul_comm I.card k, Nat.mul_add]
        exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right m hxk) _)
          (Nat.mul_le_mul_right D (hcross.trans hdegree))
  rw [hu] at hbig
  exact (Nat.not_lt_of_ge (hbig.trans (Nat.add_le_add_right hsum _))) hsmall

/-- Choose the moving set before fixing the images of the other vertices. -/
private theorem move_set {W V : Type} [Fintype W] [DecidableEq W] [Fintype V]
    [DecidableEq V] (G : SimpleGraph W) [DecidableRel G.Adj]
    (C : SimpleGraph V) [DecidableRel C.Adj] (U : Finset W)
    (D : ℕ) (hd : ∀ y, C.degree y ≤ D) (L : W → Finset V)
    (grow : ∀ X : Finset W, X ⊆ U → X.card < Uᶜ.card → ∃ x ∈ U, x ∉ X ∧
      X.card + (G.neighborFinset x ∩ (X ∪ Uᶜ)).card * D < (L x).card)
    (n : ℕ) (hn : n ≤ Uᶜ.card) :
    ∃ X : Finset W, X ⊆ U ∧ X.card = n ∧
      ∀ h : W → V, ∃ g : W → V, (∀ z, z ∉ X → g z = h z) ∧
        Set.InjOn g ↑X ∧ (∀ x ∈ X, g x ∈ L x) ∧
        ∀ x ∈ X, ∀ z ∈ X ∪ Uᶜ, G.Adj x z → ¬ C.Adj (g x) (g z) := by
  induction n with
  | zero =>
    refine ⟨∅, empty_subset _, card_empty, fun h => ⟨h, ?_⟩⟩
    simp
  | succ n ih =>
    obtain ⟨X, sub, size, ext⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨x, hxU, hx, hL⟩ := grow X sub (by omega)
    refine ⟨insert x X, insert_subset hxU sub, by rw [card_insert_of_notMem hx, size], ?_⟩
    intro h
    obtain ⟨g, outside, ginj, good, safe⟩ := ext h
    let N := G.neighborFinset x ∩ (X ∪ Uᶜ)
    let bad := N.biUnion fun z => C.neighborFinset (g z)
    have bound : bad.card ≤ N.card * D := by
      apply card_biUnion_le_card_mul
      intro z _
      rw [card_neighborFinset_eq_degree]
      exact hd _
    have hlt : (X.image g ∪ bad).card < (L x).card :=
      lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add card_image_le bound)) hL
    obtain ⟨y, hy, fresh⟩ := exists_mem_notMem_of_card_lt_card hlt
    let g' (z : W) := if z = x then y else g z
    have atx : g' x = y := if_pos rfl
    have old (z : W) (hz : z ≠ x) : g' z = g z := if_neg hz
    have diff (z : W) (hz : z ∈ X) : z ≠ x := fun he => hx (he ▸ hz)
    have prior (z : W) (hz : z ∈ insert x X ∪ Uᶜ) (hne : z ≠ x) :
        z ∈ X ∪ Uᶜ := by simpa only [mem_union, mem_insert, hne, false_or] using hz
    have next_safe (z : W) (hz : z ∈ insert x X ∪ Uᶜ) (e : G.Adj x z) :
        ¬ C.Adj (g' x) (g' z) := by
      rw [atx, old z e.ne.symm]
      intro clash
      have hzN : z ∈ N :=
        mem_inter.mpr ⟨(G.mem_neighborFinset x z).mpr e, prior z hz e.ne.symm⟩
      exact fresh (mem_union.mpr (.inr (mem_biUnion.mpr
        ⟨z, hzN, (C.mem_neighborFinset (g z) y).mpr clash.symm⟩)))
    refine ⟨g', ?_, ?_, ?_, ?_⟩
    · intro z hz
      have hne : z ≠ x := fun e => hz (e.symm ▸ mem_insert_self x X)
      exact (old z hne).trans (outside z (fun mem => hz (mem_insert_of_mem mem)))
    · rw [coe_insert]
      apply (Set.injOn_insert (show x ∉ (X : Set W) from hx)).mpr
      constructor
      · intro a ha b hb he
        rw [old a (diff a ha), old b (diff b hb)] at he
        exact ginj ha hb he
      · rintro ⟨z, hz, he⟩
        rw [old z (diff z hz), atx] at he
        exact fresh (mem_union.mpr (.inl (mem_image.mpr ⟨z, hz, he⟩)))
    · intro z hz
      rcases mem_insert.mp hz with rfl | hp
      · rwa [atx]
      · rw [old z (diff z hp)]
        exact good z hp
    · intro a ha z hz e
      by_cases ax : a = x
      · subst a
        exact next_safe z hz e
      by_cases zx : z = x
      · subst z
        exact fun clash => next_safe a (mem_union.mpr (.inl ha)) e.symm clash.symm
      rw [old a ax, old z zx]
      exact safe a ((mem_insert.mp ha).resolve_left ax) z (prior z hz zx) e

/-- Move the selected vertices to their lists and reuse their former images. -/
theorem move {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph W) [DecidableRel G.Adj]
    (C : SimpleGraph V) [DecidableRel C.Adj] (U : Finset W) (I : Finset V) (D : ℕ)
    (hd : ∀ y, C.degree y ≤ D) (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)
    (f : W → V) (fi : Set.InjOn f ↑U) (fm : ∀ x ∈ U, f x ∈ I)
    (L : W → Finset V) (hl : ∀ x ∈ U, ∀ y ∈ L x,
      y ∉ I ∧ ∀ z ∈ U, G.Adj x z → ¬ C.Adj y (f z))
    (grow : ∀ X : Finset W, X ⊆ U → X.card < Uᶜ.card → ∃ x ∈ U, x ∉ X ∧
      X.card + (G.neighborFinset x ∩ (X ∪ Uᶜ)).card * D < (L x).card) :
    G.IsContained Cᶜ := by
  obtain ⟨X, sub, size, ext⟩ := move_set G C U D hd L grow Uᶜ.card le_rfl
  let e : ↥(Uᶜ) ≃ ↥X := Finset.equivOfCardEq size.symm
  let r (z : W) : W := if hz : z ∈ U then z else e ⟨z, mem_compl.mpr hz⟩
  have inside (z : W) (hz : z ∈ U) : r z = z := dif_pos hz
  have outside (z : W) (hz : z ∉ U) : r z = (e ⟨z, mem_compl.mpr hz⟩).val :=
    dif_neg hz
  have moved (z : W) (hz : z ∉ U) : r z ∈ X := by
    rw [outside z hz]
    exact (e _).property
  have lands (z : W) : r z ∈ U := by
    by_cases hz : z ∈ U
    · rwa [inside z hz]
    · exact sub (moved z hz)
  have inj (a b : W) (ha : a ∉ X) (hb : b ∉ X) (he : r a = r b) : a = b := by
    by_cases h₁ : a ∈ U
    · rw [inside a h₁] at he
      by_cases h₂ : b ∈ U
      · exact he.trans (inside b h₂)
      · exact False.elim (ha (he.symm ▸ moved b h₂))
    · by_cases h₂ : b ∈ U
      · rw [inside b h₂] at he
        exact False.elim (hb (he ▸ moved a h₁))
      · rw [outside a h₁, outside b h₂] at he
        exact congrArg Subtype.val (e.injective (Subtype.ext he))
  obtain ⟨g, rest, pinj, gl, safe⟩ := ext (fun z => f (r z))
  have gi (z : W) (hz : z ∉ X) : g z ∈ I := by
    rw [rest z hz]
    exact fm _ (lands z)
  have go (z : W) (hz : z ∈ X) : g z ∉ I := (hl z (sub hz) _ (gl z hz)).1
  have ginj : Function.Injective g := by
    intro a b he
    by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
    · exact pinj ha hb he
    · exact False.elim (go a ha (he.symm ▸ gi b hb))
    · exact False.elim (go b hb (he ▸ gi a ha))
    · rw [rest a ha, rest b hb] at he
      exact inj a b ha hb (fi (lands a) (lands b) he)
  have cross (a z : W) (ha : a ∈ X) (haz : G.Adj a z) : ¬ C.Adj (g a) (g z) := by
    by_cases hz : z ∈ X ∪ Uᶜ
    · exact safe a ha z hz haz
    have hzX : z ∉ X := fun h => hz (mem_union.mpr (.inl h))
    have hzU : z ∈ U := by
      by_contra h
      exact hz (mem_union.mpr (.inr (mem_compl.mpr h)))
    rw [rest z hzX, inside z hzU]
    exact (hl a (sub ha) _ (gl a ha)).2 z hzU haz
  refine isContained_iff_exists_le_comap.mpr ⟨⟨g, ginj⟩, ?_⟩
  intro a b hab
  change Cᶜ.Adj (g a) (g b)
  refine (C.compl_adj _ _).mpr ⟨fun h => hab.ne (ginj h), ?_⟩
  by_cases ha : a ∈ X
  · exact cross a b ha hab
  by_cases hb : b ∈ X
  · exact fun clash => cross b a hb hab.symm clash.symm
  exact hi _ (gi a ha) _ (gi b hb)

/-- The tight case of the induction. A common bijection gives sufficiently
long lists that we can always move another vertex until the required number
of positions in the independent set has been freed. -/
theorem tight {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph W) [DecidableRel G.Adj] (C : SimpleGraph V)
    [DecidableRel C.Adj] (I : Finset V) (n D d : ℕ)
    (hd : ∀ y, C.degree y ≤ D) (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)
    (hpriv : 2 * Fintype.card V ≤ I.card * D + 3 * I.card)
    (hsize : Fintype.card V = 2*n-1) (_hn : 0 < n) (big : 50*D ≤ n)
    (hD : D ≤ I.card) (ha : I.card < Fintype.card W) (hs : Fintype.card W ≤ n)
    (low : 2*n ≤ Fintype.card W + d*D)
    (high : G.edgeSet.ncard ≤ n + Fintype.card W + 1)
    (hmin : ∀ x, d ≤ G.degree x) (hlt : d < Fintype.card W) :
    G.IsContained Cᶜ := by
  let E := ∑ x, (G.degree x - d)
  have hE : Fintype.card W * d + E ≤ 2*n + 2*Fintype.card W + 2 := by
    have sum : (∑ x, G.degree x) = E + Fintype.card W * d := by
      calc
        _ = ∑ x, (G.degree x - d + d) := sum_congr rfl fun x _ => (Nat.sub_add_cancel (hmin x)).symm
        _ = _ := by rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul]
    rw [sum_degrees_eq_twice_card_edges] at sum
    rw [← G.coe_edgeFinset,Set.ncard_coe_finset] at high
    omega
  let q := (d+1)/2
  have pos : 0 < D := by
    by_contra! nh
    have : D = 0 := by omega
    rw [this, mul_zero] at low
    omega
  have ic := card_compl_add_card I
  obtain ⟨hdq,hb,small⟩ := scale pos big hs hD ha low hE hlt (ic.trans hsize)
    (by rw [ic]; exact hpriv) (show q = (d+1)/2 from rfl)
  obtain ⟨U,_,hu⟩ := exists_subset_card_eq (show I.card ≤ (univ : Finset W).card by
    rw [card_univ]; omega)
  obtain ⟨f,L,fi,fm,hl,hlong⟩ := lists G C U I D d q E hd rfl hu (by omega)
    (by unfold q; omega) hdq hb
  have cu : Uᶜ.card = Fintype.card W - I.card := by rw [card_compl,hu]
  apply move G C U I D hd hi f fi fm L hl
  exact growth G U I D d E L (fun x hx y hy => (hl x hx y hy).1) rfl hu hlong (by
    rw [cu]; exact small)

/-- Induct on the order of the connected graph. Contracting a single
edge preserves the budget e ≤ n + s + 1 for order s. -/
theorem embed {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (gc : G.Connected)
    (ge : G.edgeSet.ncard ≤ 2*n+1) (C : SimpleGraph (Fin (2*n-1)))
    (hc : C.CliqueFree 3) (big : 50*C.maxDegree ≤ n) : G.IsContained Cᶜ := by
  let V := Fin (2*n-1)
  let _ : Nonempty V := ⟨⟨0,by omega⟩⟩
  let D := C.maxDegree
  obtain ⟨I,hI⟩ := exists_isNIndepSet_indepNum (G := C)
  have hi (x) (hx : x ∈ I) (y) (hy : y ∈ I) : ¬ C.Adj x y :=
    fun e => hI.isIndepSet hx hy e.ne e
  have hm (A : Finset V) (h : ∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) : A.card ≤ I.card := by
    have independent : C.IsIndepSet ↑A := fun {_} hx {_} hy _ => h _ hx _ hy
    rw [hI.card_eq]
    exact independent.card_le_indepNum
  have tri (x y z) (e : C.Adj x y) (f : C.Adj x z) : ¬ C.Adj y z :=
    fun g => hc _ (is3Clique_triple_iff.mpr ⟨e,f,g⟩)
  have bound : D ≤ I.card := by
    apply C.maxDegree_le_of_forall_degree_le
    intro x
    rw [← C.card_neighborFinset_eq_degree]
    exact hm _ (fun y hy z hz => tri x y z ((C.mem_neighborFinset x y).mp hy)
      ((C.mem_neighborFinset x z).mp hz))
  have hp := indep_bound C I D tri hi hm C.degree_le_maxDegree
  have all : ∀ s (X : Type) [Fintype X] (J : SimpleGraph X),
      Fintype.card X = s → s ≤ n → J.Connected → J.edgeSet.ncard ≤ n+s+1 →
      J.IsContained Cᶜ := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro X _ J card le jc budget
      by_cases sm : Fintype.card X ≤ I.card
      · obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
          (show Fintype.card X ≤ Fintype.card ↥I by simpa using sm)
        let z : X ↪ V := ⟨fun x => (i x).val,fun _ _ e => i.injective (Subtype.ext e)⟩
        refine isContained_iff_exists_le_comap.mpr ⟨z,?_⟩
        intro x y e
        exact (compl_adj C (z x) (z y)).mpr ⟨z.injective.ne e.ne,hi _ (i x).property _ (i y).property⟩
      have sz : 0 < I.card := by
        by_contra! h
        rw [show I.card = 0 by omega, zero_mul, Fintype.card_fin] at hp
        omega
      have _ : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨x,_,hx⟩ := (univ : Finset X).exists_min_image (fun x => J.degree x) univ_nonempty
      by_cases room : Fintype.card X + J.degree x * D ≤ 2*n-1
      · obtain ⟨y,e⟩ := jc.preconnected.exists_adj_of_nontrivial x
        obtain ⟨f,eq,inj,blue⟩ := fold_edge J Cᶜ jc e (by
          intro Y _ K kc s' b'
          exact ih (Fintype.card Y) (by omega) Y K rfl (by omega) kc (by omega))
        refine single J C e D ?_ f eq inj blue ?_
        · intro v
          simpa [← Set.ncard_coe_finset, ← C.card_neighborFinset_eq_degree] using
            (show C.degree v ≤ D from C.degree_le_maxDegree v)
        · have eqd : (J.neighborSet x).ncard = J.degree x := by
            rw [← card_neighborFinset_eq_degree]
            simp [← Set.ncard_coe_finset]
          rw [eqd,Fintype.card_fin]
          exact room
      exact tight J C I n D (J.degree x) C.degree_le_maxDegree hi hp (Fintype.card_fin _)
        hn big bound (by omega) (by omega) (by omega) (by omega) (fun y => hx y (mem_univ _))
        (degree_lt_card_verts x)
  exact all n (Fin n) G (Fintype.card_fin n) le_rfl gc (by omega)

end BrandtSparse

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1182.erdos_1182.variants.brandt_expects.R2.H2.lean (via LTS Wiki)
section BrandtLargeSec
open Finset SimpleGraph
open scoped Classical
namespace BrandtLarge

/-- A lower bound on the vertex cover number has an induced witness on at most
twice as many vertices. The union and intersection argument is Hajnal's. -/
theorem critical {V : Type} [Fintype V] [DecidableEq V] (C : SimpleGraph V) (J : Finset V) (q : ℕ)
    (hJ : ∀ A : Finset V, A ⊆ J → (∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) → A.card + q ≤ J.card) :
    ∃ W : Finset V, W ⊆ J ∧ W.card ≤ 2*q ∧
      ∀ A : Finset V, A ⊆ W → (∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) → A.card + q ≤ W.card := by
  by_cases hzero : q = 0
  · subst q
    exact ⟨∅, empty_subset _, by simp, fun _ h _ => by simpa using card_le_card h⟩
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_contra hno
    have hlarge : 2*q < J.card :=
      Nat.lt_of_not_ge fun h => hno ⟨J, Subset.rfl, h, hJ⟩
    -- If deleting v preserves the hypothesis, apply induction. Otherwise an
    -- independent set attaining the bound already exists without v.
    have avoid (v : V) (hv : v ∈ J) :
        ∃ A : Finset V, A ⊆ J ∧ v ∉ A ∧ (∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) ∧
          A.card + q = J.card := by
      by_contra hn
      have hdel : ∀ A : Finset V, A ⊆ J.erase v →
          (∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) → A.card + q ≤ (J.erase v).card := by
        intro A hA hfree
        obtain ⟨ha, hvA⟩ := Finset.subset_erase.mp hA
        have := hJ A ha hfree
        have he := card_erase_add_one hv
        by_contra hbad
        exact hn ⟨A, ha, hvA, hfree, by omega⟩
      obtain ⟨W, hW, hw, ok⟩ := ih (J.erase v) (erase_ssubset hv) hdel
      exact hno ⟨W, hW.trans (erase_subset _ _), hw, ok⟩
    -- U is a union and T is the corresponding intersection. The sets used
    -- so far omit every vertex of S at least once.
    have collect : ∀ S : Finset V, S ⊆ J →
        ∃ U T : Finset V, U ⊆ J ∧ T ⊆ U ∧ (∀ x ∈ T, x ∉ S) ∧
          (∀ x ∈ T, ∀ y ∈ U, ¬ C.Adj x y) ∧
          2 * J.card ≤ U.card + T.card + 2*q := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
        obtain ⟨A, ha, _, hi, hc⟩ := avoid v hv
        exact ⟨A, A, ha, Subset.rfl, by simp, hi, by omega⟩
      | @insert v S _ ind =>
        intro hS
        obtain ⟨hv, hs⟩ := Finset.insert_subset_iff.mp hS
        obtain ⟨A, ha, hvA, hi, hc⟩ := avoid v hv
        obtain ⟨U, T, hu, ht, hts, htu, hsizes⟩ := ind hs
        have hsub : T ∪ (U ∩ A) ⊆ J :=
          union_subset (ht.trans hu) ((inter_subset_left).trans hu)
        have hind : ∀ x ∈ T ∪ (U ∩ A), ∀ y ∈ T ∪ (U ∩ A), ¬ C.Adj x y := by
          intro x hx y hy
          rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
          · exact htu x hx y (ht hy)
          · exact htu x hx y (mem_inter.mp hy).1
          · exact fun h => htu y hy x (mem_inter.mp hx).1 h.symm
          · exact hi x (mem_inter.mp hx).2 y (mem_inter.mp hy).2
        have hbound := hJ _ hsub hind
        refine ⟨U ∪ A, T ∩ (U ∩ A), union_subset hu ha, ?_, ?_, ?_, ?_⟩
        · intro x hx
          exact mem_union.mpr (.inl (ht (mem_inter.mp hx).1))
        · intro x hx hmem
          obtain ⟨hxt, hxua⟩ := mem_inter.mp hx
          rcases mem_insert.mp hmem with rfl | hxs
          · exact hvA (mem_inter.mp hxua).2
          · exact hts x hxt hxs
        · intro x hx y hy
          obtain ⟨hxt, hxua⟩ := mem_inter.mp hx
          rcases mem_union.mp hy with hy | hy
          · exact htu x hxt y hy
          · exact hi x (mem_inter.mp hxua).2 y hy
        · have h₁ := card_union_add_card_inter U A
          have h₂ := card_union_add_card_inter T (U ∩ A)
          omega
    obtain ⟨U, T, hu, ht, hmiss, _, hsizes⟩ := collect J Subset.rfl
    have hempty : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun x hx => hmiss x hx (hu (ht hx)))
    rw [hempty, card_empty] at hsizes
    have := card_le_card hu
    omega

end BrandtLarge

namespace BrandtLarge

/-- Every vertex of `I` has at least `2*d-1` non-neighbors in `W`.
Indeed its neighbors in `W` form an independent set. -/
theorem many_allowed {V : Type} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (I W : Finset V) (d : ℕ)
    (hc : ∀ x y z, C.Adj x y → C.Adj x z → ¬ C.Adj y z)
    (ht : ∀ A : Finset V, A ⊆ W → (∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) →
      A.card + (2*d-1) ≤ W.card) :
    I.card * (2*d-1) ≤ ∑ i ∈ I, (W.filter fun x => ¬ C.Adj x i).card := by
  calc
    _ = ∑ _i ∈ I, (2*d-1) := (sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro i _
      have hn := ht (W.filter fun x => C.Adj x i) (filter_subset _ _) (by
        intro x hx y hy
        exact hc i x y (mem_filter.mp hx).2.symm (mem_filter.mp hy).2.symm)
      have hs := card_filter_add_card_filter_not (s := W) (fun x => C.Adj x i)
      omega

private lemma weightTerm (a k : ℕ) :
    4*(a-1)*k ≤ a*a + 4*(k*(k-1)) := by
  have double_le : ∀ m n : ℕ, 2*m*n ≤ m*m + n*n := by
    intro m n
    rcases le_total m n with h | h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
  cases a with
  | zero => simp
  | succ a =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.succ_sub_one, Nat.succ_sub_one]
      nlinarith only [double_le (a+1) (2*(k+1))]

private lemma weightFinish (a d s : ℕ) (hd : 0 < d) (ha : 49*d ≤ a)
    (h : 4*(a-1)*(a*(2*d-1)) ≤ 2*(2*d-1)*(a*a) + 4*s) :
    (d-1)*a*(a-1) < s := by
  generalize he : a-1 = b at h ⊢
  generalize hg : d-1 = e
  have h₁ : a = b+1 := by omega
  have h₂ : 2*d-1 = 2*e+1 := by omega
  rw [h₁, h₂] at h
  rw [h₁]
  have h₃ := Nat.mul_lt_mul_of_pos_left (show 2*(e+1) < b+1 by omega)
    (show 0 < b+1 by omega)
  nlinarith only [h, h₃]

/-- A quadratic lower bound for the number of ordered pairs of distinct
non-neighbors, summed over the vertices of the critical set. -/
theorem weight {V : Type} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (I W : Finset V) (d : ℕ) (hd : 0 < d)
    (ha : 49*d ≤ I.card) (hw : W.card ≤ 2*(2*d-1))
    (hc : ∀ x y z, C.Adj x y → C.Adj x z → ¬ C.Adj y z)
    (ht : ∀ A : Finset V, A ⊆ W → (∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) →
      A.card + (2*d-1) ≤ W.card) :
    let k := fun x => (I.filter fun i => ¬ C.Adj x i).card
    (d-1)*I.card*(I.card-1) < ∑ x ∈ W, k x * (k x - 1) := by
  intro k
  have hsum : I.card * (2*d-1) ≤ ∑ x ∈ W, k x := by
    have h := many_allowed C I W d hc ht
    simp only [k, card_filter] at h ⊢
    rw [sum_comm]
    exact h
  apply weightFinish I.card d _ hd ha
  calc
    _ ≤ 4*(I.card-1)*(∑ x ∈ W, k x) := Nat.mul_le_mul_left _ hsum
    _ ≤ ∑ x ∈ W, (I.card*I.card + 4*(k x*(k x-1))) := by
      rw [mul_sum]
      exact sum_le_sum (fun x _ => weightTerm I.card (k x))
    _ = W.card*(I.card*I.card) + 4*(∑ x ∈ W, k x*(k x-1)) := by
      rw [sum_add_distrib, mul_sum W _ 4]
      congr 1
      exact sum_const_nat (fun _ _ => rfl)
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hw) _

end BrandtLarge

namespace BrandtLarge

/-- Delete deficient rows and columns while preserving a strict incidence surplus. -/
theorem allowed_core {V : Type} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (I W : Finset V) (d : ℕ) (hd : 0 < d)
    (ha : 49 * d ≤ I.card) (hw : W.card ≤ 2 * (2 * d - 1))
    (hs : I.card * (2 * d - 1) ≤ ∑ i ∈ I, (W.filter fun x => ¬ C.Adj x i).card) :
    ∃ A B : Finset V, A ⊆ I ∧ B ⊆ W ∧ d ≤ B.card ∧
      (∀ i ∈ A, d ≤ (B.filter fun x => ¬ C.Adj x i).card) ∧
      (∀ x ∈ B, 4 * d ≤ (A.filter fun i => ¬ C.Adj x i).card) := by
  let E (A B : Finset V) := ∑ i ∈ A, (B.filter fun x => ¬ C.Adj x i).card
  let D (A B : Finset V) := (d - 1) * A.card + (4 * d - 1) * B.card
  have col_sum (A B : Finset V) :
      E A B = ∑ x ∈ B, (A.filter fun i => ¬ C.Adj x i).card := by
    simp only [E, card_eq_sum_ones, sum_filter]
    exact sum_comm
  have initial : D I W < E I W := by
    have hprod : (4 * d - 1) * W.card < d * I.card := by
      calc
        _ ≤ (4 * d) * (4 * d) := Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
        _ = d * (4 * (4 * d)) := by rw [Nat.mul_comm 4 d, Nat.mul_assoc]
        _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) hd
    calc
      _ < (d - 1) * I.card + d * I.card := Nat.add_lt_add_left hprod _
      _ = I.card * (2 * d - 1) := by
        rw [← Nat.add_mul, Nat.mul_comm]
        congr 1
        omega
      _ ≤ _ := hs
  let P (n : ℕ) := ∃ A B : Finset V, A ⊆ I ∧ B ⊆ W ∧
    A.card + B.card = n ∧ D A B < E A B
  have hex : ∃ n, P n := ⟨_, I, W, Subset.rfl, Subset.rfl, rfl, initial⟩
  obtain ⟨A, B, hA, hB, hsize, hsur⟩ := Nat.find_spec hex
  have minimal (A' B' : Finset V) (ha' : A' ⊆ I) (hb' : B' ⊆ W)
      (hlt : A'.card + B'.card < A.card + B.card) : E A' B' ≤ D A' B' := by
    apply le_of_not_gt
    intro h
    exact Nat.find_min hex (hlt.trans_eq hsize) ⟨A', B', ha', hb', rfl, h⟩
  have rows (i : V) (hi : i ∈ A) : d ≤ (B.filter fun x => ¬ C.Adj x i).card := by
    have hm := minimal (A.erase i) B ((erase_subset i A).trans hA) hB
      (Nat.add_lt_add_right (card_erase_lt_of_mem hi) _)
    have he : E (A.erase i) B + (B.filter fun x => ¬ C.Adj x i).card = E A B :=
      sum_erase_add A (fun j => (B.filter fun x => ¬ C.Adj x j).card) hi
    have hc : D A B = D (A.erase i) B + (d - 1) := by
      unfold D
      rw [← card_erase_add_one hi, Nat.mul_add, Nat.mul_one]
      omega
    omega
  have cols (x : V) (hx : x ∈ B) : 4 * d ≤ (A.filter fun i => ¬ C.Adj x i).card := by
    have hm := minimal A (B.erase x) hA ((erase_subset x B).trans hB)
      (Nat.add_lt_add_left (card_erase_lt_of_mem hx) _)
    have he : E A (B.erase x) + (A.filter fun i => ¬ C.Adj x i).card = E A B := by
      rw [col_sum, col_sum]
      exact sum_erase_add B (fun y => (A.filter fun i => ¬ C.Adj y i).card) hx
    have hc : D A B = D A (B.erase x) + (4 * d - 1) := by
      unfold D
      rw [← card_erase_add_one hx, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    omega
  have hne : A.Nonempty := by
    by_contra hem
    have hz : E A B = 0 := by simp [E, not_nonempty_iff_eq_empty.mp hem]
    exact Nat.not_lt_zero _ (hsur.trans_eq hz)
  obtain ⟨i, hi⟩ := hne
  exact ⟨A, B, hA, hB, (rows i hi).trans (card_filter_le _ _), rows, cols⟩

end BrandtLarge

namespace BrandtLarge

/-- If a packing cannot be extended at a vertex of degree at most four,
there are many degree-two vertices whose two neighbors already lie in H. -/
theorem many_pairs {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (X H : Finset V) (hn : 50*d ≤ Fintype.card V)
    (he : ∑ v, G.degree v ≤ 4 * Fintype.card V + 2) (hx : X.card < d)
    (hh : H.card ≤ 4*X.card)
    (hnex : ∀ v ∈ (X ∪ H)ᶜ, G.degree v ≤ 4 → 2 ≤ (G.neighborFinset v ∩ H).card) :
    ∃ P : Finset V, 4*d ≤ P.card ∧ Disjoint P H ∧
      ∀ v ∈ P, G.degree v = 2 ∧ G.neighborFinset v ⊆ H := by
  let L := (X ∪ H)ᶜ
  let P := L.filter fun v => G.degree v = 2
  have hdisj : Disjoint L H := Finset.disjoint_left.mpr fun _ hv h =>
    (mem_compl.mp hv) (mem_union.mpr (.inr h))
  have hcap (v : V) : (G.neighborFinset v ∩ H).card ≤ G.degree v :=
    card_le_card inter_subset_left
  have hlocal (v : V) (hv : v ∈ L) :
      5 ≤ G.degree v + (G.neighborFinset v ∩ H).card + (if G.degree v = 2 then 1 else 0) := by
    by_cases hsmall : G.degree v ≤ 4
    · have h := hnex v hv hsmall
      have := hcap v
      split <;> omega
    · split <;> omega
  -- Each incidence counted from L into H is also charged to a degree in H.
  have hcross : ∑ v ∈ L, (G.neighborFinset v ∩ H).card ≤ ∑ u ∈ H, G.degree u := by
    calc
      _ = ∑ v ∈ L, ∑ u ∈ H, if G.Adj v u then 1 else (0 : ℕ) := by
        refine sum_congr rfl fun v _ => ?_
        rw [sum_boole, Nat.cast_id]
        congr 1
        ext u
        simp [and_comm]
      _ = ∑ u ∈ H, ∑ v ∈ L, if G.Adj v u then 1 else (0 : ℕ) := sum_comm
      _ ≤ _ := by
        refine sum_le_sum fun u _ => ?_
        rw [sum_boole, Nat.cast_id, ← G.card_neighborFinset_eq_degree]
        exact card_le_card fun v hv => (G.mem_neighborFinset u v).mpr (mem_filter.mp hv).2.symm
  have htotal : (∑ v ∈ L, G.degree v) + (∑ u ∈ H, G.degree u) ≤
      4 * Fintype.card V + 2 := by
    rw [← sum_union hdisj]
    exact (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans he
  have hsum := sum_le_sum hlocal
  simp only [sum_const, smul_eq_mul, sum_add_distrib, sum_boole, Nat.cast_id] at hsum
  have hcard : L.card + (X ∪ H).card = Fintype.card V := card_compl_add_card _
  have hsize := card_union_le X H
  refine ⟨P, ?_, hdisj.mono_left (filter_subset _ _), ?_⟩
  · unfold P
    omega
  · intro v hv
    obtain ⟨hL, hdeg⟩ := mem_filter.mp hv
    have hne := hnex v hL (by omega)
    have hEq : G.neighborFinset v ∩ H = G.neighborFinset v :=
      eq_of_subset_of_card_le inter_subset_left (by rw [G.card_neighborFinset_eq_degree, hdeg]; exact hne)
    exact ⟨hdeg, fun _ h => (mem_inter.mp (hEq.symm ▸ h)).2⟩

end BrandtLarge

namespace BrandtLarge

/-- Count permutations and ordered pairs of distinct elements in either order. -/
private theorem perm_pair_sum {I : Type} [Fintype I] [DecidableEq I]
    (x y : I) (hxy : x ≠ y) (T : Finset I) :
    (∑ σ : Equiv.Perm I, if σ x ∈ T ∧ σ y ∈ T then (1 : ℕ) else 0) *
        (Fintype.card I * (Fintype.card I - 1)) =
      Fintype.card (Equiv.Perm I) * (T.card * (T.card - 1)) := by
  let P := (univ : Finset I).offDiag
  let f (σ : Equiv.Perm I) (p : I × I) : ℕ :=
    if σ p.1 ∈ T ∧ σ p.2 ∈ T then 1 else 0
  have hP : P.card = Fintype.card I * (Fintype.card I - 1) := by
    rw [Nat.mul_sub_one]
    exact (offDiag_card (univ : Finset I)).trans (by rw [card_univ])
  -- Right multiplication transports the fixed ordered pair to any other column.
  have col (p : I × I) (hp : p ∈ P) :
      (∑ σ, f σ (x, y)) = ∑ σ, f σ p := by
    let τ : Equiv.Perm I := Equiv.swap p.1 x
    have hτ : τ p.1 = x := Equiv.swap_apply_left _ _
    have hne : x ≠ τ p.2 := fun e =>
      (mem_offDiag.mp hp).2.2 (τ.injective (hτ.trans e))
    let ρ : Equiv.Perm I := Equiv.swap (τ p.2) y * τ
    have h₁ : ρ p.1 = x := by
      change Equiv.swap (τ p.2) y (τ p.1) = x
      rw [hτ, Equiv.swap_apply_of_ne_of_ne hne hxy]
    have h₂ : ρ p.2 = y := Equiv.swap_apply_left _ _
    refine Fintype.sum_equiv (Equiv.mulRight ρ) _ _ ?_
    intro σ
    change f σ (x, y) = f (σ * ρ) p
    simp only [f, Equiv.Perm.mul_apply, h₁, h₂]
  -- For each permutation the qualifying pairs form the off-diagonal of its preimage.
  have row (σ : Equiv.Perm I) :
      (∑ p ∈ P, f σ p) = T.card * (T.card - 1) := by
    have hmap : (P.filter fun p => σ p.1 ∈ T ∧ σ p.2 ∈ T) =
        (T.map σ.symm.toEmbedding).offDiag := by
      ext p
      simp only [P, mem_filter, mem_offDiag, mem_univ, true_and,
        mem_map_equiv, Equiv.symm_symm]
      exact ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩
    unfold f
    rw [sum_boole, Nat.cast_id, hmap, offDiag_card, card_map, Nat.mul_sub_one]
  change (∑ σ, f σ (x, y)) * _ = _
  calc
    _ = ∑ _p ∈ P, ∑ σ, f σ (x, y) := by
      rw [sum_const, nsmul_eq_mul, Nat.cast_id, hP, Nat.mul_comm]
    _ = ∑ p ∈ P, ∑ σ, f σ p := sum_congr rfl col
    _ = ∑ σ, ∑ p ∈ P, f σ p := sum_comm
    _ = _ := by simp only [row, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]

/-- A permutation attaining the lower bound from the average number of successful pairs. -/
theorem good_perm {I W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    (a b : W → I) (hn : ∀ w, a w ≠ b w) (S : W → Finset I) (d : ℕ) (hp : 0 < d)
    (h : (d - 1) * Fintype.card I * (Fintype.card I - 1) <
      ∑ w, (S w).card * ((S w).card - 1)) :
    ∃ σ : Equiv.Perm I,
      d ≤ (univ.filter fun w => σ (a w) ∈ S w ∧ σ (b w) ∈ S w).card := by
  by_contra no
  let count (σ : Equiv.Perm I) :=
    (univ.filter fun w => σ (a w) ∈ S w ∧ σ (b w) ∈ S w).card
  let B := Fintype.card I * (Fintype.card I - 1)
  have small (σ : Equiv.Perm I) : count σ ≤ d - 1 := by
    apply (Nat.le_sub_iff_add_le hp).2
    exact Nat.succ_le_of_lt (lt_of_not_ge (fun hσ => no ⟨σ, hσ⟩))
  have upper : (∑ σ, count σ) ≤ Fintype.card (Equiv.Perm I) * (d - 1) := by
    calc
      _ ≤ ∑ _σ : Equiv.Perm I, (d - 1) := sum_le_sum fun σ _ => small σ
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
  have total : (∑ σ, count σ) * B =
      Fintype.card (Equiv.Perm I) * ∑ w, (S w).card * ((S w).card - 1) := by
    have count_eq (σ : Equiv.Perm I) :
        count σ = ∑ w, if σ (a w) ∈ S w ∧ σ (b w) ∈ S w then (1 : ℕ) else 0 := by
      unfold count
      rw [card_eq_sum_ones, sum_filter]
    simp only [count_eq]
    rw [sum_comm, sum_mul, mul_sum]
    exact sum_congr rfl fun w _ => perm_pair_sum (a w) (b w) (hn w) (S w)
  have bad := Nat.mul_le_mul_right B upper
  rw [total, Nat.mul_assoc] at bad
  rw [Nat.mul_assoc] at h
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left h
    (Fintype.card_pos (α := Equiv.Perm I)))) bad

end BrandtLarge

namespace BrandtLarge

/-- Pair positions in W with degree-two vertices. One permutation of I must work
for both neighbors at each of at least d positions, even if pairs repeat. -/
theorem paired {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    [Nonempty U] (G : SimpleGraph V) [DecidableRel G.Adj] (C : SimpleGraph U)
    (P H : Finset V) (I W : Finset U) (d : ℕ) (hd : 0 < d)
    (hw : W.card ≤ P.card) (hi : H.card ≤ I.card) (hdis : Disjoint P H)
    (hne : ∀ v ∈ P, G.degree v = 2 ∧ G.neighborFinset v ⊆ H)
    (hs : let k := fun x => (I.filter fun i => ¬ C.Adj x i).card
          (d-1)*I.card*(I.card-1) < ∑ x ∈ W, k x * (k x - 1)) :
    ∃ (D : Finset V) (f g : V → U), D.card = d ∧ Disjoint D H ∧ Set.InjOn f ↑D ∧
      (∀ v ∈ D, f v ∈ W) ∧ Set.InjOn g ↑H ∧ (∀ v ∈ H, g v ∈ I) ∧
      ∀ v ∈ D, ∀ u, G.Adj v u → u ∈ H ∧ ¬ C.Adj (f v) (g u) := by
  obtain ⟨p⟩ : Nonempty (↥W ↪ ↥P) := Function.Embedding.nonempty_of_card_le (by
    simpa only [Fintype.card_coe] using hw)
  obtain ⟨e⟩ : Nonempty (↥H ↪ ↥I) := Function.Embedding.nonempty_of_card_le (by
    simpa only [Fintype.card_coe] using hi)
  let pick : W → V := fun x => p x
  have hinj : Function.Injective pick := fun _ _ h => p.injective (Subtype.ext h)
  have pair (x : W) : ∃ a b : H, a ≠ b ∧ G.neighborFinset (pick x) = {(a : V), (b : V)} := by
    obtain ⟨hdeg, hsub⟩ := hne _ (p x).property
    obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp
      (show (G.neighborFinset (pick x)).card = 2 from hdeg)
    change G.neighborFinset (pick x) ⊆ H at hsub
    exact ⟨⟨u, hsub (by rw [heq]; simp)⟩, ⟨v, hsub (by rw [heq]; simp)⟩,
      fun h => huv (congrArg Subtype.val h), heq⟩
  choose a b hab hpair using pair
  let S : W → Finset I := fun x => univ.filter fun i => ¬ C.Adj x i
  let k : U → ℕ := fun x => (I.filter fun i => ¬ C.Adj x i).card
  have hsize (x : W) : (S x).card = k x := by
    refine Finset.card_bij (fun i _ => (i : U)) ?_ ?_ ?_
    · intro i hi'
      exact mem_filter.mpr ⟨i.property, (mem_filter.mp hi').2⟩
    · intro i _ j _ hij
      exact Subtype.ext hij
    · intro u hu
      obtain ⟨huI, hn⟩ := mem_filter.mp hu
      exact ⟨⟨u, huI⟩, mem_filter.mpr ⟨mem_univ _, hn⟩, rfl⟩
  have hsum : (d-1) * Fintype.card I * (Fintype.card I-1) <
      ∑ x, (S x).card * ((S x).card-1) := by
    rw [Fintype.card_coe]
    calc
      _ < ∑ x ∈ W, k x * (k x - 1) := hs
      _ = ∑ x ∈ W.attach, k x * (k x - 1) := (sum_attach W (fun x => k x * (k x - 1))).symm
      _ = _ := by
        refine sum_congr rfl fun x _ => ?_
        rw [hsize]
  obtain ⟨σ, hσ⟩ := good_perm (fun x => e (a x)) (fun x => e (b x))
    (fun x h => hab x (e.injective h)) S d hd hsum
  obtain ⟨Y, hY, hdY⟩ := exists_subset_card_eq hσ
  let D := Y.image pick
  let f : V → U := Function.extend pick (fun x => (x : U)) (fun _ => Classical.arbitrary U)
  let g : V → U := Function.extend (fun y : H => (y : V))
    (fun y => (σ (e y) : U)) (fun _ => Classical.arbitrary U)
  have hf (x : W) : f (pick x) = x := hinj.extend_apply _ _ x
  have hg (y : H) : g y = (σ (e y) : U) := Subtype.val_injective.extend_apply _ _ y
  have hsub : D ⊆ P := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := mem_image.mp hv
    exact (p x).property
  refine ⟨D, f, g, (card_image_of_injective Y hinj).trans hdY,
    hdis.mono_left hsub, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv heq
    obtain ⟨x, _, rfl⟩ := mem_image.mp hu
    obtain ⟨y, _, rfl⟩ := mem_image.mp hv
    rw [hf, hf] at heq
    exact congrArg pick (Subtype.ext heq)
  · intro v hv
    obtain ⟨x, _, rfl⟩ := mem_image.mp hv
    rw [hf]
    exact x.property
  · intro u hu v hv heq
    rw [hg ⟨u, hu⟩, hg ⟨v, hv⟩] at heq
    exact congrArg Subtype.val (e.injective (σ.injective (Subtype.ext heq)))
  · intro u hu
    rw [hg ⟨u, hu⟩]
    exact (σ (e ⟨u, hu⟩)).property
  · intro v hv u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    have hmem := (G.mem_neighborFinset _ _).mpr hu
    refine ⟨(hne _ (p x).property).2 hmem, ?_⟩
    have ok := (mem_filter.mp (hY hx)).2
    rw [hpair x, mem_insert, mem_singleton] at hmem
    rw [hf]
    rcases hmem with rfl | rfl
    · rw [hg]
      exact (mem_filter.mp ok.1).2
    · rw [hg]
      exact (mem_filter.mp ok.2).2

end BrandtLarge

namespace BrandtLarge

variable {V U : Type} [DecidableEq V] [DecidableEq U]

/-- Enlarge the assigned domain, sending only the fresh points into the
specified reservoir. Old images need not belong to that reservoir. -/
theorem enlarge (f : V → U) (X Y : Finset V) (T : Finset U) (hsub : X ⊆ Y)
    (hf : Set.InjOn f ↑X) (hcard : Y.card ≤ T.card) :
    ∃ g : V → U, Set.InjOn g ↑Y ∧ (∀ x ∈ X, g x = f x) ∧
      ∀ x ∈ Y, x ∉ X → g x ∈ T := by
  let F := Y \ X
  let R := T \ X.image f
  have bound : Fintype.card ↥F ≤ Fintype.card ↥R := by
    rw [Fintype.card_coe, Fintype.card_coe]
    dsimp [F, R]
    rw [card_sdiff_of_subset hsub]
    refine le_trans ?_ (le_card_sdiff _ _)
    have h := card_image_le (s := X) (f := f)
    omega
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le bound
  let g (x : V) := if hx : x ∈ F then (b ⟨x,hx⟩).val else f x
  have old (x) (hx : x ∈ X) : g x = f x := by
    have h : x ∉ F := fun h => (mem_sdiff.mp h).2 hx
    exact dif_neg h
  have fresh (x) (hx : x ∈ F) : g x ∈ R := by
    dsimp only [g]
    rw [dif_pos hx]
    exact (b ⟨x,hx⟩).property
  have sep (x y) (hx : x ∈ F) (hy : y ∈ X) : g x ≠ g y := by
    rw [old y hy]
    exact fun he => (mem_sdiff.mp (fresh x hx)).2 (he.symm ▸ mem_image_of_mem f hy)
  refine ⟨g,?_,old,fun x hx he => (mem_sdiff.mp (fresh x (mem_sdiff.mpr ⟨hx,he⟩))).1⟩
  intro x hx y hy he
  by_cases ax : x ∈ X
  · by_cases ay : y ∈ X
    · rw [old _ ax, old _ ay] at he
      exact hf ax ay he
    · exact (sep y x (mem_sdiff.mpr ⟨hy,ay⟩) ax he.symm).elim
  have bx : x ∈ F := mem_sdiff.mpr ⟨hx,ax⟩
  by_cases ay : y ∈ X
  · exact (sep x y bx ay he).elim
  have by' : y ∈ F := mem_sdiff.mpr ⟨hy,ay⟩
  dsimp only [g] at he
  rw [dif_pos bx, dif_pos by'] at he
  exact congrArg Subtype.val (b.injective (Subtype.ext he))

/-- Fill unused vertices into the host independent set. -/
theorem finish_maps [Fintype V] (G : SimpleGraph V) (C : SimpleGraph U) (I W : Finset U)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y) (hWI : Disjoint W I)
    (D H : Finset V) (f g : V → U) (hsize : Fintype.card V ≤ I.card + D.card)
    (hDH : Disjoint D H) (fi : Set.InjOn f ↑D) (fm : ∀ v ∈ D, f v ∈ W)
    (gi : Set.InjOn g ↑H) (gm : ∀ v ∈ H, g v ∈ I)
    (cross : ∀ v ∈ D, ∀ u, G.Adj v u → u ∈ H ∧ ¬ C.Adj (f v) (g u)) :
    ∃ z : V → U, Function.Injective z ∧ ∀ x y, G.Adj x y → ¬ C.Adj (z x) (z y) := by
  have sub : H ⊆ Dᶜ := fun _ hu => mem_compl.mpr (disjoint_left.mp hDH.symm hu)
  obtain ⟨k,ki,ko,kn⟩ := enlarge g H Dᶜ I sub gi (by rw [card_compl]; omega)
  let z (v : V) := if v ∈ D then f v else k v
  have fixed (x) (hx : x ∈ D) : z x = f x := if_pos hx
  have rest (x) (hx : x ∉ D) : z x ∈ I := by
    dsimp only [z]
    rw [if_neg hx]
    by_cases h : x ∈ H
    · rw [ko x h];exact gm x h
    exact kn x (mem_compl.mpr hx) h
  have sep (x y) (hx : x ∈ D) (hy : y ∉ D) : z x ≠ z y := by
    intro eq
    have hw : z x ∈ W := (fixed x hx).symm ▸ fm x hx
    exact disjoint_left.mp hWI hw (eq.symm ▸ rest y hy)
  have hit (x y) (hx : x ∈ D) (e : G.Adj x y) : ¬ C.Adj (z x) (z y) := by
    obtain ⟨hy,h⟩ := cross x hx y e
    have hne : y ∉ D := disjoint_left.mp hDH.symm hy
    dsimp only [z]
    rw [if_pos hx,if_neg hne,ko y hy]
    exact h
  refine ⟨z,?_,?_⟩
  · intro x y e
    by_cases hx : x ∈ D
    · by_cases hy : y ∈ D
      · rw [fixed _ hx,fixed _ hy] at e
        exact fi hx hy e
      · exact (sep x y hx hy e).elim
    by_cases hy : y ∈ D
    · exact (sep y x hy hx e.symm).elim
    dsimp only [z] at e
    rw [if_neg hx,if_neg hy] at e
    exact ki (mem_compl.mpr hx) (mem_compl.mpr hy) e
  · intro x y e
    by_cases hx : x ∈ D
    · exact hit x y hx e
    by_cases hy : y ∈ D
    · exact fun h => hit y x hy e.symm h.symm
    exact hI _ (rest x hx) _ (rest y hy)

end BrandtLarge

namespace BrandtLarge

variable {V U : Type} [Fintype V] [DecidableEq V] [DecidableEq U]

/-- The points in X have gone to B and all their neighbours to A.
Only the edges from X into its neighbourhood have to be checked. -/
private def Placed (G : SimpleGraph V) [DecidableRel G.Adj] (C : SimpleGraph U)
    (A B : Finset U) (X : Finset V) : Prop :=
  let H := X.biUnion (fun x => G.neighborFinset x)
  H.card ≤ 4*X.card ∧ Disjoint X H ∧
    ∃ f g : V → U, Set.InjOn f ↑X ∧ (∀ x ∈ X, f x ∈ B) ∧
      Set.InjOn g ↑H ∧ (∀ v ∈ H, g v ∈ A) ∧
      ∀ x ∈ X, ∀ u, G.Adj x u → ¬ C.Adj (f x) (g u)

theorem grow (G : SimpleGraph V) [DecidableRel G.Adj] (C : SimpleGraph U)
    (A B : Finset U) (d : ℕ) (hb : d ≤ B.card)
    (hr : ∀ i ∈ A, d ≤ (B.filter fun x => ¬ C.Adj x i).card)
    (hc : ∀ x ∈ B, 4*d ≤ (A.filter fun i => ¬ C.Adj x i).card)
    (X : Finset V) (hk : X.card < d) (hp : Placed G C A B X)
    (v : V) (vx : v ∉ X) (vh : v ∉ X.biUnion (fun x => G.neighborFinset x))
    (hv : G.degree v ≤ 4) (ht : (G.neighborFinset v ∩ X.biUnion (fun x => G.neighborFinset x)).card ≤ 1) :
    Placed G C A B (insert v X) := by
  let H := X.biUnion (fun x => G.neighborFinset x)
  obtain ⟨hH,hd,f,g,fi,fm,gi,gm,ok⟩ := hp
  have ix : (X.image f).card < d := lt_of_le_of_lt card_image_le hk
  have dest : ∃ b ∈ B, b ∉ X.image f ∧
      ∀ u ∈ G.neighborFinset v ∩ H, ¬ C.Adj b (g u) := by
    by_cases h : (G.neighborFinset v ∩ H).Nonempty
    · obtain ⟨u,hu⟩ := h
      obtain ⟨b,hb',hf⟩ := exists_mem_notMem_of_card_lt_card
        (lt_of_lt_of_le ix (hr (g u) (gm u (mem_inter.mp hu).2)))
      refine ⟨b,(mem_filter.mp hb').1,hf,?_⟩
      intro y hy
      rw [card_le_one.mp ht y hy u hu]
      exact (mem_filter.mp hb').2
    · obtain ⟨b,hb',hf⟩ := exists_mem_notMem_of_card_lt_card (lt_of_lt_of_le ix hb)
      exact ⟨b,hb',hf,fun u hu => (h ⟨u,hu⟩).elim⟩
  obtain ⟨b,hb',hf,hbG⟩ := dest
  let K := G.neighborFinset v ∪ H
  have bound : K.card ≤ 4*(X.card+1) := by
    have hn := card_union_le (G.neighborFinset v) H
    rw [card_neighborFinset_eq_degree] at hn
    change H.card ≤ _ at hH
    unfold K
    omega
  have he : K.card ≤ (A.filter fun i => ¬ C.Adj b i).card :=
    le_trans bound (le_trans (Nat.mul_le_mul_left 4 hk) (hc b hb'))
  obtain ⟨g',gi',go,gn⟩ := enlarge g H K _ (subset_union_right) gi he
  have heX (x) (hx : x ∈ X) (y) (e : G.Adj x y) : y ∈ H :=
    mem_biUnion.mpr ⟨x,hx,(G.mem_neighborFinset x y).mpr e⟩
  have dis : Disjoint (insert v X) K := by
    refine disjoint_left.mpr ?_
    intro u hu hy
    rcases mem_insert.mp hu with rfl | hu
    · rcases mem_union.mp hy with ha|ha
      · exact ((G.mem_neighborFinset _ _).mp ha).ne rfl
      exact vh ha
    rcases mem_union.mp hy with ha|ha
    · exact vh (heX u hu v ((G.mem_neighborFinset _ _).mp ha).symm)
    exact disjoint_left.mp hd hu ha
  let f' (u : V) := if u = v then b else f u
  have fv : f' v = b := if_pos rfl
  have fo (u) (hu : u ∈ X) : f' u = f u :=
    if_neg (show u ≠ v from fun e => vx (e ▸ hu))
  unfold Placed
  rw [biUnion_insert]
  refine ⟨by rw [card_insert_of_notMem vx];exact bound,dis,f',g',?_,?_,gi',?_,?_⟩
  · intro u hU y hY e
    rcases mem_insert.mp hU with rfl | hu <;> rcases mem_insert.mp hY with rfl | hy
    · rfl
    · rw [fv,fo _ hy] at e
      exact (hf (e.symm ▸ mem_image_of_mem f hy)).elim
    · rw [fo _ hu,fv] at e
      exact (hf (e ▸ mem_image_of_mem f hu)).elim
    · rw [fo _ hu,fo _ hy] at e
      exact fi hu hy e
  · intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · rw [fv];exact hb'
    rw [fo _ hu];exact fm _ hu
  · intro u hu
    by_cases h : u ∈ H
    · rw [go _ h];exact gm _ h
    exact (mem_filter.mp (gn _ hu h)).1
  · intro x hx u e
    rcases mem_insert.mp hx with rfl|hx
    · rw [fv]
      have hn := (G.mem_neighborFinset _ _).mpr e
      by_cases h : u ∈ H
      · rw [go _ h];exact hbG u (mem_inter.mpr ⟨hn,h⟩)
      exact (mem_filter.mp (gn u (mem_union.mpr (.inl hn)) h)).2
    rw [fo _ hx,go _ (heX _ hx _ e)]
    exact ok _ hx _ e

end BrandtLarge

namespace BrandtLarge

theorem dense_embedding {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    [Nonempty U] (G : SimpleGraph V) [DecidableRel G.Adj] (C : SimpleGraph U)
    (I W : Finset U) (d : ℕ) (hd : 0 < d) (hs : Fintype.card V = I.card + d)
    (ha : 49*d ≤ I.card) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)
    (hWI : Disjoint W I) (hw : W.card ≤ 2*(2*d-1))
    (hc : ∀ x y z, C.Adj x y → C.Adj x z → ¬ C.Adj y z)
    (ht : ∀ A : Finset U, A ⊆ W → (∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) →
      A.card + (2*d-1) ≤ W.card)
    (he : ∑ v, G.degree v ≤ 4 * Fintype.card V + 2) :
    ∃ z : V → U, Function.Injective z ∧ ∀ x y, G.Adj x y → ¬ C.Adj (z x) (z y) := by
  obtain ⟨A,B,ai,bw,hb,hr,hb'⟩ :=
    allowed_core C I W d hd ha hw (many_allowed C I W d hc ht)
  let L := (univ : Finset V).powerset.filter fun X => X.card ≤ d ∧ Placed G C A B X
  have hl : L.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨by simp,by simp,?_⟩⟩
    obtain ⟨u⟩ := ‹Nonempty U›
    exact ⟨by simp,by simp,(fun _ => u),(fun _ => u),by simp,by simp,by simp,by simp,by simp⟩
  obtain ⟨X,hX,best⟩ := L.exists_max_image card hl
  obtain ⟨hk,hp⟩ := (mem_filter.mp hX).2
  let H := X.biUnion fun x => G.neighborFinset x
  have hh : H.card ≤ 4*X.card := hp.1
  rcases hk.eq_or_lt with hke|hlt
  · obtain ⟨_,dis,f,g,fi,fm,gi,gm,e⟩ := hp
    refine finish_maps G C I W hI hWI X H f g (by omega) dis fi
      (fun x hx => bw (fm x hx)) gi (fun v hv => ai (gm v hv)) ?_
    intro x hx u hu
    exact ⟨mem_biUnion.mpr ⟨x,hx,(G.mem_neighborFinset _ _).mpr hu⟩,e x hx u hu⟩
  have stuck (v) (hv : v ∈ (X ∪ H)ᶜ) (h4 : G.degree v ≤ 4) :
      2 ≤ (G.neighborFinset v ∩ H).card := by
    have h0 := mem_compl.mp hv
    have vx : v ∉ X := fun h => h0 (mem_union.mpr (.inl h))
    have vh : v ∉ H := fun h => h0 (mem_union.mpr (.inr h))
    by_contra! h
    have next := grow G C A B d hb hr hb' X hlt hp v vx vh h4 (by change (_ ∩ H).card ≤ 1;omega)
    have inc := card_insert_of_notMem vx
    have hle := best (insert v X) (mem_filter.mpr ⟨by simp,by omega,next⟩)
    omega
  obtain ⟨P,hP,hPH,hn⟩ := many_pairs G d X H (by omega) he hlt hh stuck
  obtain ⟨D,f,g,hD,dis,fi,fm,gi,gm,e⟩ := paired G C P H I W d hd (by omega)
    (by omega) hPH hn (weight C I W d hd ha hw hc ht)
  exact finish_maps G C I W hI hWI D H f g (by omega) dis fi fm gi gm e

theorem into_complement {n : ℕ} (G : SimpleGraph (Fin n))
    (he : G.edgeSet.ncard ≤ 2*n+1) (C : SimpleGraph (Fin (2*n-1)))
    (hc : C.CliqueFree 3) (hnum : 49*n ≤ 50*C.indepNum) : G.IsContained Cᶜ := by
  classical
  obtain ⟨I,hI⟩ := exists_isNIndepSet_indepNum (G := C)
  have indep (x) (hx : x ∈ I) (y) (hy : y ∈ I) : ¬ C.Adj x y :=
    fun e => hI.isIndepSet hx hy e.ne e
  have hi := hI.card_eq
  apply isContained_iff_exists_le_comap.mpr
  by_cases h : n ≤ I.card
  · obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin n) ≤ Fintype.card ↥I by simpa using h)
    let z : Fin n ↪ Fin (2*n-1) := ⟨fun x => (i x).val,
      fun _ _ e => i.injective (Subtype.ext e)⟩
    refine ⟨z,?_⟩
    intro x y e
    exact (compl_adj C (z x) (z y)).mpr ⟨z.injective.ne e.ne,indep _ (i x).property _ (i y).property⟩
  let d := n-I.card
  have hd : 0 < d := by omega
  have ha : 49*d ≤ I.card := by omega
  have tri (x y z) (e : C.Adj x y) (f : C.Adj x z) : ¬ C.Adj y z :=
    fun g => hc _ (is3Clique_triple_iff.mpr ⟨e,f,g⟩)
  have hJ (A) (_ : A ⊆ Iᶜ) (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) :
      A.card + (2*d-1) ≤ (Iᶜ : Finset _).card := by
    have hA' : C.IsIndepSet ↑A := fun {_} hx {_} hy _ => hA _ hx _ hy
    have hle := hA'.card_le_indepNum (t := A)
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨W,sub,hw,ht⟩ := critical C Iᶜ (2*d-1) hJ
  have dis : Disjoint W I := disjoint_left.mpr fun _ hx => mem_compl.mp (sub hx)
  have he' : ∑ v, G.degree v ≤ 4 * Fintype.card (Fin n) + 2 := by
    rw [sum_degrees_eq_twice_card_edges,Fintype.card_fin]
    rw [← G.coe_edgeFinset,Set.ncard_coe_finset] at he
    omega
  let _ : Nonempty (Fin (2*n-1)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨z,inj,good⟩ := dense_embedding G C I W d hd (by rw [Fintype.card_fin];omega)
    ha indep dis hw tri ht he'
  refine ⟨⟨z,inj⟩,?_⟩
  intro x y e
  exact (compl_adj C (z x) (z y)).mpr ⟨inj.ne e.ne,good x y e⟩

end BrandtLarge
end BrandtLargeSec

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b9ee5860892b16cab5d68ee9c00d1abed51edb11/proofs/Erdos1182.erdos_1182.variants.brandt_expects.R1.H1.R1.H1.lean (via LTS Wiki)
namespace Erdos1182C5H1

open SimpleGraph Filter

/- ### Section 1: Fibers of a homomorphism to `cycleGraph 5` and 3-part embeddings -/

/-- Reindexed fibers `U k = {v | φ v = 2 * k}` of a homomorphism `φ : C →g cycleGraph 5`. -/
private def fiberU {m : ℕ} {C : SimpleGraph (Fin m)} (φ : C →g cycleGraph 5) (k : Fin 5) :
    Finset (Fin m) :=
  Finset.univ.filter fun v => φ v = 2 * k

lemma not_cycleGraph5_adj_double {k l : Fin 5} (h : l = k ∨ l = k + 1 ∨ k = l + 1) :
    ¬ (cycleGraph 5).Adj (2 * k) (2 * l) := by
  rw [cycleGraph_adj]
  fin_cases k <;> fin_cases l <;> simp_all <;> decide

lemma adj_compl_of_fiberU {m : ℕ} {C : SimpleGraph (Fin m)} (φ : C →g cycleGraph 5)
    {k l : Fin 5} {v w : Fin m} (hv : v ∈ fiberU φ k) (hw : w ∈ fiberU φ l)
    (hne : v ≠ w) (hkl : l = k ∨ l = k + 1 ∨ k = l + 1) :
    Cᶜ.Adj v w := by
  rw [compl_adj]
  refine ⟨hne, fun hadj => ?_⟩
  have h1 : φ v = 2 * k := (Finset.mem_filter.mp hv).2
  have h2 : φ w = 2 * l := (Finset.mem_filter.mp hw).2
  have hmap := φ.map_rel hadj
  rw [h1, h2] at hmap
  exact not_cycleGraph5_adj_double hkl hmap

lemma fiberU_disjoint {m : ℕ} {C : SimpleGraph (Fin m)} (φ : C →g cycleGraph 5)
    {k l : Fin 5} (hkl : k ≠ l) : Disjoint (fiberU φ k) (fiberU φ l) := by
  rw [Finset.disjoint_left]
  intro v hvk hvl
  have h1 : φ v = 2 * k := (Finset.mem_filter.mp hvk).2
  have h2 : φ v = 2 * l := (Finset.mem_filter.mp hvl).2
  have heq : (2 : Fin 5) * k = 2 * l := h1.symm.trans h2
  have hkl' : k = l := by
    fin_cases k <;> fin_cases l <;> simp_all
  exact hkl hkl'

lemma sum_card_fiberU {m : ℕ} {C : SimpleGraph (Fin m)} (φ : C →g cycleGraph 5) :
    ∑ k : Fin 5, (fiberU φ k).card = m := by
  have hbij : ∀ x : Fin 5, ∃! k : Fin 5, 2 * k = x := by
    intro x
    refine ⟨3 * x, ?_, fun k hk => ?_⟩
    · fin_cases x <;> decide
    · fin_cases x <;> fin_cases k <;> simp_all
  have hpart : (Finset.univ : Finset (Fin m)) =
      (Finset.univ : Finset (Fin 5)).biUnion (fiberU φ) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, fiberU, Finset.mem_filter, true_and, true_iff]
    obtain ⟨k, hk, _⟩ := hbij (φ v)
    exact ⟨k, hk.symm⟩
  calc
    ∑ k : Fin 5, (fiberU φ k).card
      = ((Finset.univ : Finset (Fin 5)).biUnion (fiberU φ)).card := by
          symm
          exact Finset.card_biUnion fun k _ l _ hkl => fiberU_disjoint φ hkl
    _ = (Finset.univ : Finset (Fin m)).card := by rw [← hpart]
    _ = m := by simp

lemma embed_of_clique_pair {n : ℕ} (G : SimpleGraph (Fin n)) (C : SimpleGraph (Fin (2 * n - 1)))
    (φ : C →g cycleGraph 5) (k : Fin 5)
    (hcard : n ≤ (fiberU φ k).card + (fiberU φ (k + 1)).card) :
    G.IsContained Cᶜ := by
  have hdisj : Disjoint (fiberU φ k) (fiberU φ (k + 1)) :=
    fiberU_disjoint φ (by fin_cases k <;> decide)
  let K : Finset (Fin (2 * n - 1)) := fiberU φ k ∪ fiberU φ (k + 1)
  have hK : n ≤ K.card := by
    rw [Finset.card_union_of_disjoint hdisj]
    exact hcard
  let f := K.orderEmbOfCardLe hK
  refine isContained_iff_exists_le_comap.mpr ⟨f.toEmbedding, ?_⟩
  intro x y hxy
  change Cᶜ.Adj (f x) (f y)
  have hne : f x ≠ f y := f.injective.ne (G.ne_of_adj hxy)
  have hfx : f x ∈ K := K.orderEmbOfCardLe_mem hK x
  have hfy : f y ∈ K := K.orderEmbOfCardLe_mem hK y
  rcases Finset.mem_union.mp hfx with hfx | hfx <;>
    rcases Finset.mem_union.mp hfy with hfy | hfy
  · exact adj_compl_of_fiberU φ hfx hfy hne (Or.inl rfl)
  · exact adj_compl_of_fiberU φ hfx hfy hne (Or.inr (Or.inl rfl))
  · exact adj_compl_of_fiberU φ hfx hfy hne (Or.inr (Or.inr rfl))
  · exact adj_compl_of_fiberU φ hfx hfy hne (Or.inl rfl)

lemma embed_of_three_part {n : ℕ} (G : SimpleGraph (Fin n)) (C : SimpleGraph (Fin (2 * n - 1)))
    (φ : C →g cycleGraph 5) (j : Fin 5)
    (A S B : Finset (Fin n))
    (_hAS : Disjoint A S) (_hAB : Disjoint A B) (_hSB : Disjoint S B)
    (hcov : A ∪ S ∪ B = Finset.univ)
    (hA : A.card ≤ (fiberU φ (j - 1)).card)
    (hS : S.card ≤ (fiberU φ j).card)
    (hB : B.card ≤ (fiberU φ (j + 1)).card)
    (hnoAB : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    G.IsContained Cᶜ := by
  let fA : {u // u ∈ A} ↪ Fin (2 * n - 1) :=
    A.equivFin.toEmbedding.trans ((fiberU φ (j - 1)).orderEmbOfCardLe hA).toEmbedding
  let fS : {u // u ∈ S} ↪ Fin (2 * n - 1) :=
    S.equivFin.toEmbedding.trans ((fiberU φ j).orderEmbOfCardLe hS).toEmbedding
  let fB : {u // u ∈ B} ↪ Fin (2 * n - 1) :=
    B.equivFin.toEmbedding.trans ((fiberU φ (j + 1)).orderEmbOfCardLe hB).toEmbedding
  have hfA_mem (x : {u // u ∈ A}) : fA x ∈ fiberU φ (j - 1) :=
    (fiberU φ (j - 1)).orderEmbOfCardLe_mem hA (A.equivFin x)
  have hfS_mem (x : {u // u ∈ S}) : fS x ∈ fiberU φ j :=
    (fiberU φ j).orderEmbOfCardLe_mem hS (S.equivFin x)
  have hfB_mem (x : {u // u ∈ B}) : fB x ∈ fiberU φ (j + 1) :=
    (fiberU φ (j + 1)).orderEmbOfCardLe_mem hB (B.equivFin x)
  have hmemB (u : Fin n) (huA : u ∉ A) (huS : u ∉ S) : u ∈ B := by
    have hu : u ∈ A ∪ S ∪ B := by rw [hcov]; exact Finset.mem_univ u
    rcases Finset.mem_union.mp hu with hAS' | hB'
    · rcases Finset.mem_union.mp hAS' with hA' | hS'
      · exact absurd hA' huA
      · exact absurd hS' huS
    · exact hB'
  let g (u : Fin n) : Fin (2 * n - 1) :=
    if huA : u ∈ A then fA ⟨u, huA⟩
    else if huS : u ∈ S then fS ⟨u, huS⟩
    else fB ⟨u, hmemB u huA huS⟩
  have hdj1 : Disjoint (fiberU φ (j - 1)) (fiberU φ j) :=
    fiberU_disjoint φ (by fin_cases j <;> decide)
  have hdj2 : Disjoint (fiberU φ (j - 1)) (fiberU φ (j + 1)) :=
    fiberU_disjoint φ (by fin_cases j <;> decide)
  have hdj3 : Disjoint (fiberU φ j) (fiberU φ (j + 1)) :=
    fiberU_disjoint φ (by fin_cases j <;> decide)
  have hginj : Function.Injective g := by
    intro u v huv
    dsimp only [g] at huv
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · rw [dif_pos huA, dif_pos hvA] at huv
      exact congrArg Subtype.val (fA.injective huv)
    · rw [dif_pos huA, dif_neg hvA] at huv
      by_cases hvS : v ∈ S
      · rw [dif_pos hvS] at huv
        exact False.elim (Finset.disjoint_left.mp hdj1 (hfA_mem _) (huv ▸ hfS_mem _))
      · rw [dif_neg hvS] at huv
        exact False.elim (Finset.disjoint_left.mp hdj2 (hfA_mem _) (huv ▸ hfB_mem _))
    · rw [dif_neg huA, dif_pos hvA] at huv
      by_cases huS : u ∈ S
      · rw [dif_pos huS] at huv
        exact False.elim (Finset.disjoint_left.mp hdj1 (hfA_mem _) (huv.symm ▸ hfS_mem _))
      · rw [dif_neg huS] at huv
        exact False.elim (Finset.disjoint_left.mp hdj2 (hfA_mem _) (huv.symm ▸ hfB_mem _))
    · rw [dif_neg huA, dif_neg hvA] at huv
      by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
      · rw [dif_pos huS, dif_pos hvS] at huv
        exact congrArg Subtype.val (fS.injective huv)
      · rw [dif_pos huS, dif_neg hvS] at huv
        exact False.elim (Finset.disjoint_left.mp hdj3 (hfS_mem _) (huv ▸ hfB_mem _))
      · rw [dif_neg huS, dif_pos hvS] at huv
        exact False.elim (Finset.disjoint_left.mp hdj3 (hfS_mem _) (huv.symm ▸ hfB_mem _))
      · rw [dif_neg huS, dif_neg hvS] at huv
        exact congrArg Subtype.val (fB.injective huv)
  refine isContained_iff_exists_le_comap.mpr ⟨⟨g, hginj⟩, ?_⟩
  intro u v huv
  change Cᶜ.Adj (g u) (g v)
  have hne : g u ≠ g v := hginj.ne (G.ne_of_adj huv)
  have hjm : j = (j - 1) + 1 := by fin_cases j <;> decide
  dsimp only [g] at hne ⊢
  by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
  · rw [dif_pos huA, dif_pos hvA] at hne ⊢
    exact adj_compl_of_fiberU φ (hfA_mem _) (hfA_mem _) hne (Or.inl rfl)
  · rw [dif_pos huA, dif_neg hvA] at hne ⊢
    by_cases hvS : v ∈ S
    · rw [dif_pos hvS] at hne ⊢
      exact adj_compl_of_fiberU φ (hfA_mem _) (hfS_mem _) hne (Or.inr (Or.inl hjm))
    · exact False.elim (hnoAB u huA v (hmemB v hvA hvS) huv)
  · rw [dif_neg huA, dif_pos hvA] at hne ⊢
    by_cases huS : u ∈ S
    · rw [dif_pos huS] at hne ⊢
      exact adj_compl_of_fiberU φ (hfS_mem _) (hfA_mem _) hne (Or.inr (Or.inr hjm))
    · exact False.elim (hnoAB v hvA u (hmemB u huA huS) huv.symm)
  · rw [dif_neg huA, dif_neg hvA] at hne ⊢
    by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
    · rw [dif_pos huS, dif_pos hvS] at hne ⊢
      exact adj_compl_of_fiberU φ (hfS_mem _) (hfS_mem _) hne (Or.inl rfl)
    · rw [dif_pos huS, dif_neg hvS] at hne ⊢
      exact adj_compl_of_fiberU φ (hfS_mem _) (hfB_mem _) hne (Or.inr (Or.inl rfl))
    · rw [dif_neg huS, dif_pos hvS] at hne ⊢
      exact adj_compl_of_fiberU φ (hfB_mem _) (hfS_mem _) hne (Or.inr (Or.inr rfl))
    · rw [dif_neg huS, dif_neg hvS] at hne ⊢
      exact adj_compl_of_fiberU φ (hfB_mem _) (hfB_mem _) hne (Or.inl rfl)

/- ### Section 2: Vertex-cover Cut-to-3-Part Lemma -/

/-- Directed crossing edges from `X` to `Y` in `G`. -/
private noncomputable def crossEdges {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (X Y : Finset V) : Finset (V × V) := by
  classical
  exact (X.product Y).filter fun xy => G.Adj xy.1 xy.2

lemma extend_subset_card {V : Type*} [DecidableEq V] {S₀ X : Finset V} {r : ℕ}
    (hsub : S₀ ⊆ X) (hlo : S₀.card ≤ r) (hhi : r ≤ X.card) :
    ∃ S : Finset V, S₀ ⊆ S ∧ S ⊆ X ∧ S.card = r := by
  have hdiff : r - S₀.card ≤ (X \ S₀).card := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff
  refine ⟨S₀ ∪ T, Finset.subset_union_left,
    Finset.union_subset hsub (hTsub.trans Finset.sdiff_subset), ?_⟩
  have hdj : Disjoint S₀ T :=
    Disjoint.mono_right hTsub disjoint_sdiff_self_right
  rw [Finset.card_union_of_disjoint hdj, hTcard]
  omega

lemma cut_to_three_part {n : ℕ} (G : SimpleGraph (Fin n))
    (W X Y : Finset (Fin n))
    (hWX : Disjoint W X) (hWY : Disjoint W Y) (hXY : Disjoint X Y)
    (hcov : W ∪ X ∪ Y = Finset.univ)
    {a s b : ℕ} (hasb : n ≤ a + s + b) (hWs : W.card ≤ s)
    (hXlo : n - s - b ≤ X.card) (hXhi : X.card ≤ a + (s - W.card))
    (hcut : (crossEdges G X Y).card ≤ s - W.card) :
    ∃ A S B : Finset (Fin n),
      Disjoint A S ∧ Disjoint A B ∧ Disjoint S B ∧ A ∪ S ∪ B = Finset.univ ∧
      A.card ≤ a ∧ S.card ≤ s ∧ B.card ≤ b ∧
      ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
  classical
  have htot : W.card + X.card + Y.card = n := by
    have h1 : (W ∪ X ∪ Y).card = n := by rw [hcov]; simp
    have hWX_Y : Disjoint (W ∪ X) Y := Finset.disjoint_union_left.mpr ⟨hWY, hXY⟩
    rw [Finset.card_union_of_disjoint hWX_Y, Finset.card_union_of_disjoint hWX] at h1
    exact h1
  set s' : ℕ := s - W.card
  set r₁ : ℕ := X.card - a
  set r₂ : ℕ := Y.card - b
  have hr_sum : r₁ + r₂ ≤ s' := by omega
  have hr₁_le : r₁ ≤ X.card := Nat.sub_le _ _
  have hr₂_le : r₂ ≤ Y.card := Nat.sub_le _ _
  let SX : Finset (Fin n) := (crossEdges G X Y).image Prod.fst
  have hSX_sub : SX ⊆ X := by
    intro x hx
    obtain ⟨⟨x', y'⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).1
  suffices hS12 : ∃ S₁ S₂ : Finset (Fin n),
      S₁ ⊆ X ∧ S₂ ⊆ Y ∧ r₁ ≤ S₁.card ∧ r₂ ≤ S₂.card ∧ S₁.card + S₂.card ≤ s' ∧
      ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → x ∈ S₁ ∨ y ∈ S₂ by
    obtain ⟨S₁, S₂, hS₁X, hS₂Y, hS₁lo, hS₂lo, hS₁₂, hcover⟩ := hS12
    refine ⟨X \ S₁, S₁ ∪ S₂ ∪ W, Y \ S₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
      · exact disjoint_sdiff_self_left
      · exact (hXY.mono_left Finset.sdiff_subset).mono_right hS₂Y
      · exact (hWX.symm.mono_left Finset.sdiff_subset)
    · exact (hXY.mono_left Finset.sdiff_subset).mono_right Finset.sdiff_subset
    · refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
      · exact (hXY.mono_left hS₁X).mono_right Finset.sdiff_subset
      · exact disjoint_sdiff_self_right
      · exact hWY.mono_right Finset.sdiff_subset
    · ext u
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true]
      have hu : u ∈ W ∪ X ∪ Y := by rw [hcov]; exact Finset.mem_univ u
      rcases Finset.mem_union.mp hu with hWX' | hY'
      · rcases Finset.mem_union.mp hWX' with hW' | hX'
        · exact Or.inl (Or.inr (Or.inr hW'))
        · by_cases h1 : u ∈ S₁
          · exact Or.inl (Or.inr (Or.inl (Or.inl h1)))
          · exact Or.inl (Or.inl ⟨hX', h1⟩)
      · by_cases h2 : u ∈ S₂
        · exact Or.inl (Or.inr (Or.inl (Or.inr h2)))
        · exact Or.inr ⟨hY', h2⟩
    · rw [Finset.card_sdiff_of_subset hS₁X]; omega
    · have hd12 : Disjoint S₁ S₂ := (hXY.mono_left hS₁X).mono_right hS₂Y
      have hd12W : Disjoint (S₁ ∪ S₂) W :=
        Finset.disjoint_union_left.mpr ⟨hWX.symm.mono_left hS₁X, hWY.symm.mono_left hS₂Y⟩
      rw [Finset.card_union_of_disjoint hd12W, Finset.card_union_of_disjoint hd12]
      omega
    · rw [Finset.card_sdiff_of_subset hS₂Y]; omega
    · intro u hu v hv hadj
      obtain ⟨huX, huS₁⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨hvY, hvS₂⟩ := Finset.mem_sdiff.mp hv
      rcases hcover u huX v hvY hadj with h1 | h2
      · exact huS₁ h1
      · exact hvS₂ h2
  by_cases hcase : SX.card ≤ r₁
  · obtain ⟨S₁, hSXS₁, hS₁X, hS₁card⟩ := extend_subset_card hSX_sub hcase hr₁_le
    obtain ⟨S₂, hS₂Y, hS₂card⟩ := Finset.exists_subset_card_eq hr₂_le
    refine ⟨S₁, S₂, hS₁X, hS₂Y, by omega, by omega, by omega, ?_⟩
    intro x hx y hy hadj
    left
    apply hSXS₁
    exact Finset.mem_image.mpr ⟨(x, y),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hadj⟩, rfl⟩
  · push Not at hcase
    obtain ⟨S₁, hS₁SX, hS₁card⟩ := Finset.exists_subset_card_eq hcase.le
    have hS₁X : S₁ ⊆ X := hS₁SX.trans hSX_sub
    let rem : Finset (Fin n × Fin n) := (crossEdges G X Y).filter fun xy => xy.1 ∉ S₁
    let cov : Finset (Fin n × Fin n) := (crossEdges G X Y).filter fun xy => xy.1 ∈ S₁
    have hcov_card : S₁.card ≤ cov.card := by
      have hsurj : S₁ ⊆ cov.image Prod.fst := by
        intro x hx
        obtain ⟨⟨x', y'⟩, hmem, rfl⟩ := Finset.mem_image.mp (hS₁SX hx)
        exact Finset.mem_image.mpr ⟨(x', y'), Finset.mem_filter.mpr ⟨hmem, hx⟩, rfl⟩
      exact (Finset.card_le_card hsurj).trans Finset.card_image_le
    have hrem_cov : rem.card + cov.card = (crossEdges G X Y).card := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
      congr 1
      ext xy
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hrem_le : rem.card ≤ s' - r₁ := by omega
    let SY' : Finset (Fin n) := rem.image Prod.snd
    have hSY'_sub : SY' ⊆ Y := by
      intro y hy
      obtain ⟨⟨x', y'⟩, hmem, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).1).2
    have hSY'_le : SY'.card ≤ s' - r₁ := Finset.card_image_le.trans hrem_le
    by_cases hSY2 : r₂ ≤ SY'.card
    · refine ⟨S₁, SY', hS₁X, hSY'_sub, by omega, hSY2, by omega, ?_⟩
      intro x hx y hy hadj
      by_cases hxS₁ : x ∈ S₁
      · exact Or.inl hxS₁
      · right
        exact Finset.mem_image.mpr ⟨(x, y),
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hadj⟩, hxS₁⟩, rfl⟩
    · push Not at hSY2
      obtain ⟨S₂, hSY'S₂, hS₂Y, hS₂card⟩ := extend_subset_card hSY'_sub hSY2.le hr₂_le
      refine ⟨S₁, S₂, hS₁X, hS₂Y, by omega, by omega, by omega, ?_⟩
      intro x hx y hy hadj
      by_cases hxS₁ : x ∈ S₁
      · exact Or.inl hxS₁
      · right
        apply hSY'S₂
        exact Finset.mem_image.mpr ⟨(x, y),
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hadj⟩, hxS₁⟩, rfl⟩

/- ### Section 3: Tree Shattering Lemma -/

lemma tree_path_adj {V : Type*} [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {x y : V} (hxy : T.Adj x y)
    (px : T.Walk r x) (hpx : px.IsPath)
    (py : T.Walk r y) (hpy : py.IsPath) :
    py = px.concat hxy ∨ px = py.concat hxy.symm := by
  by_cases hy : y ∈ px.support
  · right
    have htake : (px.takeUntil y hy).IsPath := hpx.takeUntil hy
    have hdrop : (px.dropUntil y hy).IsPath := hpx.dropUntil hy
    have hq1 : px.takeUntil y hy = py := (hT.existsUnique_path r y).unique htake hpy
    have h1path : (Walk.cons hxy.symm Walk.nil : T.Walk y x).IsPath := by
      simp [Walk.isPath_def, hxy.ne']
    have hq2 : px.dropUntil y hy = Walk.cons hxy.symm Walk.nil :=
      (hT.existsUnique_path y x).unique hdrop h1path
    have hsp := Walk.take_spec px hy
    rw [hq1, hq2] at hsp
    simpa [Walk.concat_eq_append] using hsp.symm
  · left
    have hcat : (px.concat hxy).IsPath := hpx.concat hy hxy
    exact (hT.existsUnique_path r y).unique hpy hcat

lemma tree_shattering_aux :
    ∀ N : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V],
      Fintype.card V = N →
      ∀ (T : SimpleGraph V), T.IsTree →
      ∀ (M : ℕ), 1 ≤ M →
      ∃ (W : Finset V) (part : V → V),
        W.card * (M + 1) ≤ Fintype.card V ∧
        (∀ c : V, (Finset.univ.filter fun v => v ∉ W ∧ part v = c).card ≤ M) ∧
        (∀ u v : V, u ∉ W → v ∉ W → T.Adj u v → part u = part v) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro V _ _ hcard T hT M hM
    classical
    by_cases hsmall : Fintype.card V ≤ M
    · by_cases hne : Nonempty V
      · obtain ⟨r⟩ := hne
        refine ⟨∅, fun _ => r, by simp, fun c => ?_, fun _ _ _ _ _ => rfl⟩
        exact (Finset.card_le_univ _).trans hsmall
      · have : IsEmpty V := not_nonempty_iff.mp hne
        refine ⟨∅, id, by simp, fun c => (IsEmpty.false c).elim,
          fun u => (IsEmpty.false u).elim⟩
    push Not at hsmall
    have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨r⟩ := hneV
    let path (x : V) : T.Walk r x := (hT.existsUnique_path r x).choose
    have hpath (x : V) : (path x).IsPath := (hT.existsUnique_path r x).choose_spec.1
    have huniq (x : V) (q : T.Walk r x) (hq : q.IsPath) : q = path x :=
      (hT.existsUnique_path r x).choose_spec.2 q hq
    let desc (v : V) : Finset V := Finset.univ.filter fun x => v ∈ (path x).support
    have hmem_desc (v : V) : v ∈ desc v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, Walk.end_mem_support (path v)⟩
    have hdesc_r : desc r = Finset.univ := by
      ext x
      simp [desc, Walk.start_mem_support]
    have hdesc_trans {a b x : V} (hb : b ∈ desc a) (hx : x ∈ desc b) : x ∈ desc a := by
      have ha_pb : a ∈ (path b).support := (Finset.mem_filter.mp hb).2
      have hb_px : b ∈ (path x).support := (Finset.mem_filter.mp hx).2
      have htake : (path x).takeUntil b hb_px = path b :=
        huniq b _ ((hpath x).takeUntil hb_px)
      have hsub := Walk.support_takeUntil_subset_support (path x) hb_px
      rw [htake] at hsub
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hsub ha_pb⟩
    have hdesc_len {a x : V} (hx : x ∈ desc a) : (path a).length ≤ (path x).length := by
      have ha_px : a ∈ (path x).support := (Finset.mem_filter.mp hx).2
      have htake : (path x).takeUntil a ha_px = path a :=
        huniq a _ ((hpath x).takeUntil ha_px)
      have hsp := Walk.take_spec (path x) ha_px
      rw [htake] at hsp
      have hlen := congrArg Walk.length hsp
      rw [Walk.length_append] at hlen
      omega
    have hdesc_len_lt {a x : V} (hx : x ∈ desc a) (hne : x ≠ a) :
        (path a).length < (path x).length := by
      have ha_px : a ∈ (path x).support := (Finset.mem_filter.mp hx).2
      have htake : (path x).takeUntil a ha_px = path a :=
        huniq a _ ((hpath x).takeUntil ha_px)
      have hsp := Walk.take_spec (path x) ha_px
      rw [htake] at hsp
      have hlen := congrArg Walk.length hsp
      rw [Walk.length_append] at hlen
      have hpos : 0 < ((path x).dropUntil a ha_px).length := by
        cases hq : (path x).dropUntil a ha_px with
        | nil => exact absurd rfl hne
        | cons _ _ => simp
      omega
    have hedge_cross {v x y : V} (hxy : T.Adj x y) (hx : x ∈ desc v) (hy : y ∉ desc v) :
        x = v := by
      have hvx : v ∈ (path x).support := (Finset.mem_filter.mp hx).2
      have hvy : v ∉ (path y).support := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
      rcases tree_path_adj hT r hxy (path x) (hpath x) (path y) (hpath y) with hpy | hpx
      · rw [hpy, Walk.support_concat] at hvy
        exact absurd (List.mem_append_left _ hvx) hvy
      · rw [hpx, Walk.support_concat, List.mem_append, List.mem_singleton] at hvx
        rcases hvx with h1 | h2
        · exact absurd h1 hvy
        · exact h2.symm
    let big : Finset V := Finset.univ.filter fun v => M < (desc v).card
    have hbig_ne : big.Nonempty := by
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩⟩
      rw [hdesc_r, Finset.card_univ]
      exact hsmall
    obtain ⟨v, hv_big, hv_max⟩ := big.exists_max_image (fun x => (path x).length) hbig_ne
    have hv_card : M < (desc v).card := (Finset.mem_filter.mp hv_big).2
    let children : Finset V := Finset.univ.filter fun u => T.Adj v u ∧ u ∈ desc v
    have hchild_path {u : V} (hu : u ∈ children) :
        ∃ hvu : T.Adj v u, path u = (path v).concat hvu := by
      obtain ⟨_, hvu, hudesc⟩ := Finset.mem_filter.mp hu
      refine ⟨hvu, ?_⟩
      rcases tree_path_adj hT r hvu (path v) (hpath v) (path u) (hpath u) with h1 | h2
      · exact h1
      · have hlen := hdesc_len hudesc
        have hlen2 := congrArg Walk.length h2
        rw [Walk.length_concat] at hlen2
        omega
    have hchild_card {u : V} (hu : u ∈ children) : (desc u).card ≤ M := by
      obtain ⟨hvu, hpu⟩ := hchild_path hu
      have hlen : (path v).length < (path u).length := by
        rw [hpu, Walk.length_concat]; omega
      by_contra hgt
      push Not at hgt
      have hu_big : u ∈ big := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hgt⟩
      have hle := hv_max u hu_big
      omega
    have hchild_sub {u : V} (hu : u ∈ children) : desc u ⊆ desc v := by
      have hudesc : u ∈ desc v := (Finset.mem_filter.mp hu).2.2
      intro x hx
      exact hdesc_trans hudesc hx
    have hchild_ne_v {u : V} (hu : u ∈ children) : v ∉ desc u := by
      intro hv_in
      obtain ⟨hvu, hpu⟩ := hchild_path hu
      have hlen := hdesc_len hv_in
      have hlen2 := congrArg Walk.length hpu
      rw [Walk.length_concat] at hlen2
      omega
    have hchild_exists (x : V) (hx : x ∈ desc v) (hxne : x ≠ v) :
        ∃ u ∈ children, x ∈ desc u := by
      have hvx : v ∈ (path x).support := (Finset.mem_filter.mp hx).2
      have htake : (path x).takeUntil v hvx = path v := huniq v _ ((hpath x).takeUntil hvx)
      have hsp := Walk.take_spec (path x) hvx
      rw [htake] at hsp
      cases hq : (path x).dropUntil v hvx with
      | nil => exact absurd rfl hxne
      | @cons _ u _ hvu q' =>
        have hpx_eq : path x = (path v).append (Walk.cons hvu q') := by
          rw [← hq]; exact hsp.symm
        have hu_mem : u ∈ (path x).support := by
          rw [hpx_eq, Walk.support_append]
          simp [Walk.support_cons]
        have hu_desc_v : u ∈ desc v := by
          have hcat_path : ((path v).concat hvu).IsPath := by
            refine (hpath v).concat ?_ hvu
            intro hu_in_pv
            have htake_u : (path v).takeUntil u hu_in_pv = path u :=
              huniq u _ ((hpath v).takeUntil hu_in_pv)
            have hdrop_u : (path v).dropUntil u hu_in_pv = Walk.cons hvu.symm Walk.nil := by
              exact (hT.existsUnique_path u v).unique ((hpath v).dropUntil hu_in_pv)
                (by simp [Walk.isPath_def, hvu.ne'])
            have hspv := Walk.take_spec (path v) hu_in_pv
            rw [htake_u, hdrop_u] at hspv
            have hpx2 : path x = (path u).append (Walk.cons hvu.symm (Walk.cons hvu q')) := by
              rw [hpx_eq, ← hspv, ← Walk.append_assoc]
              rfl
            have hnd := (hpath x).support_nodup
            rw [hpx2, Walk.support_append] at hnd
            have hnd_tail : ((path u).support ++ (v :: q'.support)).Nodup := by
              simpa [Walk.support_cons] using hnd
            have hdisj := (List.nodup_append.mp hnd_tail).2.2
            exact hdisj u (Walk.end_mem_support (path u)) u
              (List.mem_cons_of_mem v (Walk.start_mem_support q')) rfl
          have hpu : path u = (path v).concat hvu := (huniq u _ hcat_path).symm
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, by
            rw [hpu, Walk.support_concat]
            exact List.mem_append_left _ (Walk.end_mem_support (path v))⟩
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu, hu_desc_v⟩, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hu_mem⟩
    have hchild_disj {u₁ u₂ : V} (hu₁ : u₁ ∈ children) (hu₂ : u₂ ∈ children) (hne : u₁ ≠ u₂) :
        Disjoint (desc u₁) (desc u₂) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨hvu₁, hpu₁⟩ := hchild_path hu₁
      obtain ⟨hvu₂, hpu₂⟩ := hchild_path hu₂
      have hu₁x : u₁ ∈ (path x).support := (Finset.mem_filter.mp hx₁).2
      have hu₂x : u₂ ∈ (path x).support := (Finset.mem_filter.mp hx₂).2
      have ht₁ : (path x).takeUntil u₁ hu₁x = path u₁ := huniq u₁ _ ((hpath x).takeUntil hu₁x)
      have ht₂ : (path x).takeUntil u₂ hu₂x = path u₂ := huniq u₂ _ ((hpath x).takeUntil hu₂x)
      have hlen1 : (path u₁).length = (path v).length + 1 := by rw [hpu₁, Walk.length_concat]
      have hlen2 : (path u₂).length = (path v).length + 1 := by rw [hpu₂, Walk.length_concat]
      -- Both `u₁` and `u₂` sit at index `(path v).length + 1` in `(path x).support`.
      have hidx (u : V) (hu : u ∈ (path x).support) (ht : (path x).takeUntil u hu = path u) :
          (path x).getVert (path u).length = u := by
        have hsp := Walk.take_spec (path x) hu
        rw [ht] at hsp
        rw [← hsp, Walk.getVert_append]
        simp
      have h1 := hidx u₁ hu₁x ht₁
      have h2 := hidx u₂ hu₂x ht₂
      rw [hlen1] at h1
      rw [hlen2] at h2
      exact hne (h1.symm.trans h2)
    have hchild_no_edge {u₁ u₂ : V} (hu₁ : u₁ ∈ children) (hu₂ : u₂ ∈ children) (hne : u₁ ≠ u₂)
        {x y : V} (hx : x ∈ desc u₁) (hy : y ∈ desc u₂) (hxy : T.Adj x y) : False := by
      have hy_not : y ∉ desc u₁ := Finset.disjoint_right.mp (hchild_disj hu₁ hu₂ hne) hy
      have hx_eq : x = u₁ := hedge_cross hxy hx hy_not
      have hx_not : x ∉ desc u₂ := Finset.disjoint_left.mp (hchild_disj hu₁ hu₂ hne) hx
      have hy_eq : y = u₂ := hedge_cross hxy.symm hy hx_not
      subst x; subst y
      obtain ⟨_, hpu₁⟩ := hchild_path hu₁
      obtain ⟨_, hpu₂⟩ := hchild_path hu₂
      have hl1 : (path u₁).length = (path v).length + 1 := by rw [hpu₁, Walk.length_concat]
      have hl2 : (path u₂).length = (path v).length + 1 := by rw [hpu₂, Walk.length_concat]
      rcases tree_path_adj hT r hxy (path u₁) (hpath u₁) (path u₂) (hpath u₂) with h1 | h2
      · have h := congrArg Walk.length h1; rw [Walk.length_concat] at h; omega
      · have h := congrArg Walk.length h2; rw [Walk.length_concat] at h; omega
    let childOf (x : V) : V :=
      if h : ∃ u ∈ children, x ∈ desc u then h.choose else v
    have hchildOf_eq {u x : V} (hu : u ∈ children) (hx : x ∈ desc u) : childOf x = u := by
      have hex : ∃ u' ∈ children, x ∈ desc u' := ⟨u, hu, hx⟩
      dsimp only [childOf]
      rw [dif_pos hex]
      by_contra hne
      exact Finset.disjoint_left.mp (hchild_disj hex.choose_spec.1 hu hne) hex.choose_spec.2 hx
    let S : Finset V := Finset.univ \ desc v
    have hS_card : S.card = Fintype.card V - (desc v).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    by_cases hS_empty : S = ∅
    · -- `desc v = univ`, so deleting `v` alone shatters `T`.
      have hdesc_all : desc v = Finset.univ := by
        ext x
        simp only [Finset.mem_univ, iff_true]
        by_contra hx
        have : x ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        rw [hS_empty] at this
        exact Finset.notMem_empty x this
      refine ⟨{v}, childOf, ?_, ?_, ?_⟩
      · rw [Finset.card_singleton, one_mul]
        rw [hdesc_all, Finset.card_univ] at hv_card
        omega
      · intro c
        by_cases hc : c ∈ children
        · have hsub : (Finset.univ.filter fun x => x ∉ ({v} : Finset V) ∧ childOf x = c) ⊆ desc c := by
            intro x hx
            obtain ⟨_, hxv, hxc⟩ := Finset.mem_filter.mp hx
            have hxv' : x ≠ v := by simpa using hxv
            obtain ⟨u, hu, hxu⟩ := hchild_exists x (by rw [hdesc_all]; exact Finset.mem_univ x) hxv'
            rw [hchildOf_eq hu hxu] at hxc
            rwa [← hxc]
          exact (Finset.card_le_card hsub).trans (hchild_card hc)
        · have hem : (Finset.univ.filter fun x => x ∉ ({v} : Finset V) ∧ childOf x = c) = ∅ := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
              not_and]
            intro hxv hxc
            have hxv' : x ≠ v := by simpa using hxv
            obtain ⟨u, hu, hxu⟩ := hchild_exists x (by rw [hdesc_all]; exact Finset.mem_univ x) hxv'
            rw [hchildOf_eq hu hxu] at hxc
            exact hc (hxc ▸ hu)
          rw [hem]; simp
      · intro x y hx hy hxy
        have hxv : x ≠ v := by simpa using hx
        have hyv : y ≠ v := by simpa using hy
        obtain ⟨u₁, hu₁, hxu₁⟩ := hchild_exists x (by rw [hdesc_all]; exact Finset.mem_univ x) hxv
        obtain ⟨u₂, hu₂, hyu₂⟩ := hchild_exists y (by rw [hdesc_all]; exact Finset.mem_univ y) hyv
        rw [hchildOf_eq hu₁ hxu₁, hchildOf_eq hu₂ hyu₂]
        by_contra hne
        exact hchild_no_edge hu₁ hu₂ hne hxu₁ hyu₂ hxy
    · -- `S` is nonempty; `T.induce (S : Set V)` is a strictly smaller tree.
      have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
      have hr_in_S : r ∈ S := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, ?_⟩
        intro hr_desc
        obtain ⟨x, hxS⟩ := hS_ne
        have hx_not : x ∉ desc v := (Finset.mem_sdiff.mp hxS).2
        have hx_in_r : x ∈ desc r := by rw [hdesc_r]; exact Finset.mem_univ x
        exact hx_not (hdesc_trans hr_desc hx_in_r)
      let T' : SimpleGraph ↥S := T.induce (S : Set V)
      have hT'_tree : T'.IsTree := by
        have : Nonempty ↥S := ⟨⟨r, hr_in_S⟩⟩
        constructor
        · constructor
          intro ⟨x, hxS⟩ ⟨y, hyS⟩
          have hlift (z : V) (hzS : z ∈ S) : T'.Reachable ⟨r, hr_in_S⟩ ⟨z, hzS⟩ := by
            have hz_not : z ∉ desc v := (Finset.mem_sdiff.mp hzS).2
            have hall : ∀ w ∈ (path z).support, w ∈ (S : Set V) := by
              intro w hw
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
              intro hw_desc
              have htake : (path z).takeUntil w hw = path w := huniq w _ ((hpath z).takeUntil hw)
              have hvw : v ∈ (path w).support := (Finset.mem_filter.mp hw_desc).2
              have hsub := Walk.support_takeUntil_subset_support (path z) hw
              rw [htake] at hsub
              exact hz_not (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hsub hvw⟩)
            exact ⟨(path z).induce (S : Set V) hall⟩
          exact (hlift x hxS).symm.trans (hlift y hyS)
        · intro ⟨u, huS⟩ p hp
          let emb : T' ↪g T := SimpleGraph.Embedding.induce (S : Set V)
          have hcyc : (p.map emb.toHom).IsCycle := hp.map emb.injective
          exact hT.isAcyclic (p.map emb.toHom) hcyc
      have hS_lt : Fintype.card ↥S < N := by
        rw [Fintype.card_coe, hS_card]
        omega
      obtain ⟨W', part', hW'card, hpart'card, hpart'adj⟩ :=
        ih (Fintype.card ↥S) hS_lt ↥S rfl T' hT'_tree M hM
      let W : Finset V := insert v (W'.map ⟨Subtype.val, Subtype.val_injective⟩)
      have hv_not_W' : v ∉ W'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        intro hv_in
        obtain ⟨⟨w, hwS⟩, _, hwv⟩ := Finset.mem_map.mp hv_in
        dsimp at hwv
        rw [hwv] at hwS
        exact (Finset.mem_sdiff.mp hwS).2 (hmem_desc v)
      have hW_card : W.card = W'.card + 1 := by
        rw [Finset.card_insert_of_notMem hv_not_W', Finset.card_map]
      let part (x : V) : V := if hx : x ∈ S then (part' ⟨x, hx⟩).1 else childOf x
      refine ⟨W, part, ?_, ?_, ?_⟩
      · rw [hW_card, Nat.add_mul, one_mul]
        have hW'card' : W'.card * (M + 1) ≤ S.card := by simpa using hW'card
        have hsum : S.card + (desc v).card = Fintype.card V := by
          rw [hS_card]
          exact Nat.sub_add_cancel (Finset.card_le_univ _)
        omega
      · intro c
        by_cases hcS : c ∈ S
        · let f : ↥S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
          have hsub : (Finset.univ.filter fun x => x ∉ W ∧ part x = c) ⊆
              (Finset.univ.filter fun z : ↥S => z ∉ W' ∧ part' z = ⟨c, hcS⟩).map f := by
            intro x hx
            obtain ⟨_, hxW, hxc⟩ := Finset.mem_filter.mp hx
            have hxS : x ∈ S := by
              by_contra hxS'
              dsimp only [part] at hxc
              rw [dif_neg hxS'] at hxc
              have hx_desc : x ∈ desc v := by
                by_contra hxd
                exact hxS' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxd⟩)
              have hxv : x ≠ v := fun h => hxW (h ▸ Finset.mem_insert_self v _)
              obtain ⟨u, hu, hxu⟩ := hchild_exists x hx_desc hxv
              rw [hchildOf_eq hu hxu] at hxc
              have hc_desc : c ∈ desc v := hxc ▸ (Finset.mem_filter.mp hu).2.2
              exact (Finset.mem_sdiff.mp hcS).2 hc_desc
            refine Finset.mem_map.mpr ⟨⟨x, hxS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
            · intro hxW'
              exact hxW (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨x, hxS⟩, hxW', rfl⟩))
            · dsimp only [part] at hxc
              rw [dif_pos hxS] at hxc
              exact Subtype.ext hxc
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_map]; exact hpart'card ⟨c, hcS⟩)
        · by_cases hc : c ∈ children
          · have hsub : (Finset.univ.filter fun x => x ∉ W ∧ part x = c) ⊆ desc c := by
              intro x hx
              obtain ⟨_, hxW, hxc⟩ := Finset.mem_filter.mp hx
              have hxS : x ∉ S := by
                intro hxS'
                dsimp only [part] at hxc
                rw [dif_pos hxS'] at hxc
                exact hcS (hxc ▸ (part' ⟨x, hxS'⟩).2)
              dsimp only [part] at hxc
              rw [dif_neg hxS] at hxc
              have hx_desc : x ∈ desc v := by
                by_contra hxd
                exact hxS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxd⟩)
              have hxv : x ≠ v := fun h => hxW (h ▸ Finset.mem_insert_self v _)
              obtain ⟨u, hu, hxu⟩ := hchild_exists x hx_desc hxv
              rw [hchildOf_eq hu hxu] at hxc
              rwa [← hxc]
            exact (Finset.card_le_card hsub).trans (hchild_card hc)
          · have hem : (Finset.univ.filter fun x => x ∉ W ∧ part x = c) = ∅ := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, not_and]
              intro hxW hxc
              have hxS : x ∉ S := by
                intro hxS'
                dsimp only [part] at hxc
                rw [dif_pos hxS'] at hxc
                exact hcS (hxc ▸ (part' ⟨x, hxS'⟩).2)
              dsimp only [part] at hxc
              rw [dif_neg hxS] at hxc
              have hx_desc : x ∈ desc v := by
                by_contra hxd
                exact hxS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxd⟩)
              have hxv : x ≠ v := fun h => hxW (h ▸ Finset.mem_insert_self v _)
              obtain ⟨u, hu, hxu⟩ := hchild_exists x hx_desc hxv
              rw [hchildOf_eq hu hxu] at hxc
              exact hc (hxc ▸ hu)
            rw [hem]; simp
      · intro x y hxW hyW hxy
        have hxv : x ≠ v := fun h => hxW (h ▸ Finset.mem_insert_self v _)
        have hyv : y ≠ v := fun h => hyW (h ▸ Finset.mem_insert_self v _)
        by_cases hxS : x ∈ S
        · have hyS : y ∈ S := by
            by_contra hyS'
            have hy_desc : y ∈ desc v := by
              by_contra hyd
              exact hyS' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyd⟩)
            have hx_not : x ∉ desc v := (Finset.mem_sdiff.mp hxS).2
            exact hyv (hedge_cross hxy.symm hy_desc hx_not)
          dsimp only [part]
          rw [dif_pos hxS, dif_pos hyS]
          have hxW' : ⟨x, hxS⟩ ∉ W' := fun h =>
            hxW (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨x, hxS⟩, h, rfl⟩))
          have hyW' : ⟨y, hyS⟩ ∉ W' := fun h =>
            hyW (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨y, hyS⟩, h, rfl⟩))
          exact congrArg Subtype.val (hpart'adj ⟨x, hxS⟩ ⟨y, hyS⟩ hxW' hyW' hxy)
        · have hyS : y ∉ S := by
            intro hyS'
            have hx_desc : x ∈ desc v := by
              by_contra hxd
              exact hxS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxd⟩)
            have hy_not : y ∉ desc v := (Finset.mem_sdiff.mp hyS').2
            exact hxv (hedge_cross hxy hx_desc hy_not)
          dsimp only [part]
          rw [dif_neg hxS, dif_neg hyS]
          have hx_desc : x ∈ desc v := by
            by_contra hxd
            exact hxS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxd⟩)
          have hy_desc : y ∈ desc v := by
            by_contra hyd
            exact hyS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyd⟩)
          obtain ⟨u₁, hu₁, hxu₁⟩ := hchild_exists x hx_desc hxv
          obtain ⟨u₂, hu₂, hyu₂⟩ := hchild_exists y hy_desc hyv
          rw [hchildOf_eq hu₁ hxu₁, hchildOf_eq hu₂ hyu₂]
          by_contra hne
          exact hchild_no_edge hu₁ hu₂ hne hxu₁ hyu₂ hxy

/- ### Section 4: Exact Finite Weighted Sums for Independent Bernoulli Assignments -/

/-- Weight of a Boolean assignment `ω : ι → Bool` with independent probability `p`. -/
private def bwt {ι : Type*} [Fintype ι] (p : ℝ) (ω : ι → Bool) : ℝ :=
  ∏ i : ι, if ω i then p else 1 - p

lemma bwt_nonneg {ι : Type*} [Fintype ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : ι → Bool) :
    0 ≤ bwt p ω :=
  Finset.prod_nonneg fun i _ => by cases ω i <;> simp <;> linarith

lemma sum_bwt {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    ∑ ω : ι → Bool, bwt p ω = 1 := by
  have h := (Fintype.prod_sum (fun (_ : ι) (b : Bool) => if b then p else 1 - p)).symm
  simpa [bwt, Fintype.sum_bool] using h

lemma sum_bwt_single {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (i₀ : ι) (h : Bool → ℝ) :
    ∑ ω : ι → Bool, bwt p ω * h (ω i₀) = p * h true + (1 - p) * h false := by
  let g (i : ι) (b : Bool) : ℝ :=
    if i = i₀ then (if b then p else 1 - p) * h b else (if b then p else 1 - p)
  have hterm (ω : ι → Bool) : bwt p ω * h (ω i₀) = ∏ i : ι, g i (ω i) := by
    rw [bwt, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have herase : ∏ i ∈ Finset.univ.erase i₀, g i (ω i) =
        ∏ i ∈ Finset.univ.erase i₀, (if ω i then p else 1 - p) :=
      Finset.prod_congr rfl fun i hi => by
        simp [g, Finset.ne_of_mem_erase hi]
    rw [herase]
    simp [g]
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  have herase : ∏ i ∈ Finset.univ.erase i₀, ∑ b : Bool, g i b = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    simp [g, Finset.ne_of_mem_erase hi]
  rw [herase, mul_one]
  simp [g]

lemma sum_bwt_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    {i₀ j₀ : ι} (hij : i₀ ≠ j₀) (h₁ h₂ : Bool → ℝ) :
    ∑ ω : ι → Bool, bwt p ω * h₁ (ω i₀) * h₂ (ω j₀) =
      (p * h₁ true + (1 - p) * h₁ false) * (p * h₂ true + (1 - p) * h₂ false) := by
  let g (i : ι) (b : Bool) : ℝ :=
    if i = i₀ then (if b then p else 1 - p) * h₁ b
    else if i = j₀ then (if b then p else 1 - p) * h₂ b
    else (if b then p else 1 - p)
  have hj_mem : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩
  have hterm (ω : ι → Bool) : bwt p ω * h₁ (ω i₀) * h₂ (ω j₀) = ∏ i : ι, g i (ω i) := by
    rw [bwt, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ _ hj_mem,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ _ hj_mem]
    have herase : ∏ i ∈ (Finset.univ.erase i₀).erase j₀, g i (ω i) =
        ∏ i ∈ (Finset.univ.erase i₀).erase j₀, (if ω i then p else 1 - p) :=
      Finset.prod_congr rfl fun i hi => by
        have h1 : i ≠ j₀ := Finset.ne_of_mem_erase hi
        have h2 : i ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
        simp [g, h1, h2]
    rw [herase]
    simp [g, hij.symm]
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase _ _ hj_mem]
  have herase : ∏ i ∈ (Finset.univ.erase i₀).erase j₀, ∑ b : Bool, g i b = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have h1 : i ≠ j₀ := Finset.ne_of_mem_erase hi
    have h2 : i ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    simp [g, h1, h2]
  rw [herase, mul_one]
  simp [g, hij.symm]

lemma sum_bwt_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    {i₀ j₀ : ι} (hij : i₀ ≠ j₀) :
    ∑ ω : ι → Bool, bwt p ω * (if ω i₀ ≠ ω j₀ then (1 : ℝ) else 0) = 2 * p * (1 - p) := by
  let f1 : Bool → ℝ := fun b => if b then 1 else 0
  let f0 : Bool → ℝ := fun b => if b then 0 else 1
  have hsplit (ω : ι → Bool) :
      bwt p ω * (if ω i₀ ≠ ω j₀ then (1 : ℝ) else 0) =
        bwt p ω * f1 (ω i₀) * f0 (ω j₀) +
        bwt p ω * f0 (ω i₀) * f1 (ω j₀) := by
    cases ω i₀ <;> cases ω j₀ <;> simp [f1, f0]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [sum_bwt_pair p hij f1 f0, sum_bwt_pair p hij f0 f1]
  simp only [f1, f0, ite_true, Bool.false_eq_true, ite_false]
  ring

lemma sum_bwt_var {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (c : ι → ℝ) :
    ∑ ω : ι → Bool, bwt p ω * (∑ i : ι, c i * ((if ω i then (1 : ℝ) else 0) - p)) ^ 2 =
      p * (1 - p) * ∑ i : ι, (c i) ^ 2 := by
  let f : Bool → ℝ := fun b => (if b then (1 : ℝ) else 0) - p
  have hexp (ω : ι → Bool) :
      bwt p ω * (∑ i : ι, c i * f (ω i)) ^ 2 =
        ∑ i : ι, ∑ j : ι, (c i * c j) * (bwt p ω * f (ω i) * f (ω j)) := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change ∑ ω : ι → Bool, bwt p ω * (∑ i : ι, c i * f (ω i)) ^ 2 = _
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ i : ι,
      (∑ ω : ι → Bool, ∑ j : ι, (c i * c j) * (bwt p ω * f (ω i) * f (ω j))) =
      ∑ j : ι, (c i * c j) * (∑ ω : ι → Bool, bwt p ω * f (ω i) * f (ω j)) := by
    intro i
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum]
  simp_rw [hswap]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : ∑ ω : ι → Bool, bwt p ω * f (ω i) * f (ω i) = p * (1 - p) := by
    have h1 : ∀ ω : ι → Bool, bwt p ω * f (ω i) * f (ω i) = bwt p ω * (f (ω i) ^ 2) :=
      fun ω => by ring
    simp_rw [h1]
    rw [sum_bwt_single p i (fun b => f b ^ 2)]
    simp only [f, ite_true, Bool.false_eq_true, ite_false]
    ring
  have hoff :
      ∑ j ∈ Finset.univ.erase i, (c i * c j) *
        (∑ ω : ι → Bool, bwt p ω * f (ω i) * f (ω j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [sum_bwt_pair p hij f f]
    simp only [f, ite_true, Bool.false_eq_true, ite_false]
    ring
  rw [hdiag, hoff, add_zero]
  ring

/- ### Section 5: 5-Cycle Pigeonhole Inequality and Main Theorem -/

lemma fin5_pigeonhole {n : ℕ} (hn : 1 ≤ n) (u : Fin 5 → ℕ)
    (hsum : ∑ k : Fin 5, u k = 2 * n - 1)
    (hpair : ∀ k : Fin 5, u k + u (k + 1) ≤ n - 1) :
    ∃ j : Fin 5,
      (2 : ℝ) * ((u j + u (j + 1) : ℕ) : ℝ) * ((n - (u j + u (j + 1)) : ℕ) : ℝ) +
        ((2 : ℝ) * (n : ℝ) ^ 2 - 17 * (n : ℝ) + 8) / 25 ≤ (n : ℝ) * (u j : ℝ) := by
  have hsumR : (u 0 : ℝ) + u 1 + u 2 + u 3 + u 4 = 2 * (n : ℝ) - 1 := by
    have h1 : (∑ k : Fin 5, (u k : ℝ)) = ((2 * n - 1 : ℕ) : ℝ) := by exact_mod_cast hsum
    rw [Fin.sum_univ_five] at h1
    rw [Nat.cast_sub (by omega)] at h1
    simpa using h1
  let x : Fin 5 → ℝ := fun k => (u k : ℝ) + (u (k + 1) : ℝ)
  have hx_sum : x 0 + x 1 + x 2 + x 3 + x 4 = 4 * (n : ℝ) - 2 := by
    dsimp [x]; linarith [hsumR]
  have hcs : (4 * (n : ℝ) - 2) ^ 2 ≤
      5 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) := by
    rw [← hx_sum]
    have hsq : 0 ≤ (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2 + (x 0 - x 4) ^ 2 +
        (x 1 - x 2) ^ 2 + (x 1 - x 3) ^ 2 + (x 1 - x 4) ^ 2 +
        (x 2 - x 3) ^ 2 + (x 2 - x 4) ^ 2 + (x 3 - x 4) ^ 2 := by positivity
    linarith [show 5 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) -
        (x 0 + x 1 + x 2 + x 3 + x 4) ^ 2 =
        (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2 + (x 0 - x 4) ^ 2 +
        (x 1 - x 2) ^ 2 + (x 1 - x 3) ^ 2 + (x 1 - x 4) ^ 2 +
        (x 2 - x 3) ^ 2 + (x 2 - x 4) ^ 2 + (x 3 - x 4) ^ 2 by ring]
  have htot :
      ∑ k : Fin 5, (2 * x k * ((n : ℝ) - x k) - (n : ℝ) * (u k : ℝ)) ≤
        -((2 : ℝ) * (n : ℝ) ^ 2 - 17 * (n : ℝ) + 8) / 5 := by
    have hexp :
        ∑ k : Fin 5, (2 * x k * ((n : ℝ) - x k) - (n : ℝ) * (u k : ℝ)) =
          2 * (n : ℝ) * (x 0 + x 1 + x 2 + x 3 + x 4) -
            2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) -
            (n : ℝ) * ((u 0 : ℝ) + u 1 + u 2 + u 3 + u 4) := by
      rw [Fin.sum_univ_five]; ring
    rw [hexp, hx_sum, hsumR]
    linarith [hcs]
  by_contra hall
  push Not at hall
  have hgt : ∑ k : Fin 5, (2 * x k * ((n : ℝ) - x k) - (n : ℝ) * (u k : ℝ)) >
      -((2 : ℝ) * (n : ℝ) ^ 2 - 17 * (n : ℝ) + 8) / 5 := by
    have hterm : ∀ k : Fin 5,
        -((2 : ℝ) * (n : ℝ) ^ 2 - 17 * (n : ℝ) + 8) / 25 <
          2 * x k * ((n : ℝ) - x k) - (n : ℝ) * (u k : ℝ) := by
      intro k
      have hk := hall k
      have hle : u k + u (k + 1) ≤ n := (hpair k).trans (Nat.sub_le n 1)
      have hcast1 : ((u k + u (k + 1) : ℕ) : ℝ) = x k := by dsimp [x]; push_cast; rfl
      have hcast2 : ((n - (u k + u (k + 1)) : ℕ) : ℝ) = (n : ℝ) - x k := by
        rw [Nat.cast_sub hle, hcast1]
      rw [hcast1, hcast2] at hk
      linarith
    have hsum_lt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin 5)))
      Finset.univ_nonempty (fun k _ => hterm k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    linarith
  linarith

/-- Every connected n-vertex graph with at most 2n+1 edges embeds into the complement of
any C5-homomorphic triangle-free host on 2n-1 vertices for all sufficiently large n. -/
theorem proof_H1 :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.Connected →
      G.edgeSet.ncard ≤ 2 * n + 1 → ∀ C : SimpleGraph (Fin (2 * n - 1)), C.CliqueFree 3 →
      Nonempty (C →g cycleGraph 5) → G.IsContained Cᶜ := by
  classical
  filter_upwards [eventually_ge_atTop 100000000] with n hn
  intro G hG hGedges C _ hφ
  obtain ⟨φ⟩ := hφ
  -- Case 1: some adjacent pair of fibers has size at least `n`.
  by_cases hpair_ge : ∃ k : Fin 5, n ≤ (fiberU φ k).card + (fiberU φ (k + 1)).card
  · obtain ⟨k, hk⟩ := hpair_ge
    exact embed_of_clique_pair G C φ k hk
  push Not at hpair_ge
  have hpair_le : ∀ k : Fin 5, (fiberU φ k).card + (fiberU φ (k + 1)).card ≤ n - 1 := fun k => by
    have := hpair_ge k
    omega
  -- Case 2: pick the best center index `j : Fin 5` via 5-cycle Cauchy-Schwarz.
  let u : Fin 5 → ℕ := fun k => (fiberU φ k).card
  have hu_sum : ∑ k : Fin 5, u k = 2 * n - 1 := sum_card_fiberU φ
  obtain ⟨j, hj⟩ := fin5_pigeonhole (by omega) u hu_sum hpair_le
  set a : ℕ := u (j - 1)
  set s : ℕ := u j
  set b : ℕ := u (j + 1)
  have hasb : n ≤ a + s + b := by
    have h5 : u (j - 1) + u j + u (j + 1) + u (j + 2) + u (j + 3) = 2 * n - 1 := by
      have hshift : ∑ k : Fin 5, u (j + k) = 2 * n - 1 :=
        (Equiv.sum_comp (Equiv.addLeft j) u).trans hu_sum
      rw [Fin.sum_univ_five] at hshift
      have h0 : j + 0 = j := add_zero j
      have h4 : j + 4 = j - 1 := by fin_cases j <;> decide
      rw [h0, h4] at hshift
      omega
    have hrem : u (j + 2) + u (j + 3) ≤ n - 1 := by
      have := hpair_le (j + 2)
      rwa [show (j + 2) + 1 = j + 3 by fin_cases j <;> decide] at this
    omega
  have hsb_le : s + b ≤ n - 1 := hpair_le j
  -- Spanning tree `T ≤ G` and non-tree edges `E'`.
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hT_edges : T.edgeFinset.card + 1 = n := by
    simpa [Fintype.card_fin] using hT.card_edgeFinset
  have hG_edges : G.edgeFinset.card ≤ 2 * n + 1 := by
    rwa [← coe_edgeFinset, Set.ncard_coe_finset] at hGedges
  let E' : Finset (Sym2 (Fin n)) := G.edgeFinset \ T.edgeFinset
  have hT_sub : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hTG he
  have hE'_card : E'.card ≤ n + 2 := by
    rw [Finset.card_sdiff_of_subset hT_sub]
    omega
  -- Shatter `T` into pieces of size at most `M = n / 100000`.
  set M : ℕ := n / 100000
  have hM : 1 ≤ M := by omega
  obtain ⟨W, part, hW_bound, hpart_card, hpart_adj⟩ :=
    tree_shattering_aux n (Fin n) (Fintype.card_fin n) T hT M hM
  rw [Fintype.card_fin] at hW_bound
  have hW_le : W.card ≤ 100000 := by
    have h1 : n < 100000 * (M + 1) := by dsimp [M]; omega
    by_contra hgt
    push Not at hgt
    have h2 : 100000 * (M + 1) ≤ W.card * (M + 1) := Nat.mul_le_mul_right (M + 1) (by omega)
    omega
  -- Numeric bounds on `n'`, `s`, `s'`, `L`, `p`.
  have hnR : (100000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hW_R : (W.card : ℝ) ≤ 100000 := by exact_mod_cast hW_le
  have hM_R : (M : ℝ) ≤ (n : ℝ) / 100000 := by
    have h1 : 100000 * M ≤ n := Nat.mul_div_le n 100000
    have h2 : (100000 : ℝ) * (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hs_lower : (2 : ℝ) * (n : ℝ) / 25 - 1 ≤ (s : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ 2 * ((s + b : ℕ) : ℝ) * ((n - (s + b) : ℕ) : ℝ) := by positivity
    have h1 : ((2 : ℝ) * (n : ℝ) ^ 2 - 17 * (n : ℝ) + 8) / 25 ≤ (n : ℝ) * (s : ℝ) := by
      linarith [hj]
    nlinarith
  have hW_le_s : W.card ≤ s := by
    have h1 : (W.card : ℝ) ≤ (s : ℝ) := by linarith
    exact_mod_cast h1
  set n' : ℕ := n - W.card
  set s' : ℕ := s - W.card
  set L : ℕ := n - (s + b)
  have hn'R : (n' : ℝ) = (n : ℝ) - (W.card : ℝ) := by
    rw [Nat.cast_sub (by omega)]
  have hs'R : (s' : ℝ) = (s : ℝ) - (W.card : ℝ) := by
    rw [Nat.cast_sub hW_le_s]
  have hLR : (L : ℝ) = (n : ℝ) - ((s : ℝ) + (b : ℝ)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by linarith
  have hs'_pos : (0 : ℝ) < (s' : ℝ) := by linarith
  have hs'_le_n : (s' : ℝ) ≤ (n : ℝ) := by
    have : s ≤ n := by omega
    have hsR : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  -- Choose Bernoulli probability `p = (L + n'/100) / n'`.
  let p : ℝ := ((L : ℝ) + (n' : ℝ) / 100) / (n' : ℝ)
  have hp_pos : 0 < p := by
    dsimp [p]
    apply div_pos _ hn'_pos
    have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    linarith
  have hp_lt_one : p < 1 := by
    dsimp [p]
    rw [div_lt_one hn'_pos]
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    linarith
  -- Component sizes `c k` and random partition `(X ω, Y ω)` of `Finset.univ \ W`.
  let piece (k : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun v => v ∉ W ∧ part v = k
  let c (k : Fin n) : ℝ := ((piece k).card : ℝ)
  have hc_le_M (k : Fin n) : c k ≤ (M : ℝ) := by dsimp [c, piece]; exact_mod_cast hpart_card k
  have hc_sum : ∑ k : Fin n, c k = (n' : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) piece := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((Finset.mem_filter.mp hv₁).2.2.symm.trans (Finset.mem_filter.mp hv₂).2.2)
    have huni : (Finset.univ : Finset (Fin n)).biUnion piece = Finset.univ \ W := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, piece, Finset.mem_filter,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨k, hvW, _⟩; exact hvW
      · intro hvW; exact ⟨part v, hvW, rfl⟩
    have hnat : ∑ k : Fin n, (piece k).card = n' := by
      rw [← Finset.card_biUnion (by simpa using hdisj), huni,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    dsimp [c]
    exact_mod_cast hnat
  have hc_sq_sum : ∑ k : Fin n, (c k) ^ 2 ≤ (M : ℝ) * (n' : ℝ) := by
    calc
      ∑ k : Fin n, (c k) ^ 2 = ∑ k : Fin n, c k * c k := by simp [sq]
      _ ≤ ∑ k : Fin n, (M : ℝ) * c k :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hc_le_M k) (Nat.cast_nonneg _)
      _ = (M : ℝ) * ∑ k : Fin n, c k := by rw [← Finset.mul_sum]
      _ = (M : ℝ) * (n' : ℝ) := by rw [hc_sum]
  let X (ω : Fin n → Bool) : Finset (Fin n) :=
    Finset.univ.filter fun v => v ∉ W ∧ ω (part v) = true
  let Y (ω : Fin n → Bool) : Finset (Fin n) :=
    Finset.univ.filter fun v => v ∉ W ∧ ω (part v) = false
  have hX_card (ω : Fin n → Bool) :
      ((X ω).card : ℝ) = ∑ k : Fin n, c k * (if ω k then (1 : ℝ) else 0) := by
    have hdisj : Set.PairwiseDisjoint
        (↑(Finset.univ.filter fun k : Fin n => ω k = true) : Set (Fin n)) piece := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((Finset.mem_filter.mp hv₁).2.2.symm.trans (Finset.mem_filter.mp hv₂).2.2)
    have huni : (Finset.univ.filter fun k : Fin n => ω k = true).biUnion piece = X ω := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, piece, X]
      constructor
      · rintro ⟨k, hωk, hvW, rfl⟩; exact ⟨hvW, hωk⟩
      · rintro ⟨hvW, hωv⟩; exact ⟨part v, hωv, hvW, rfl⟩
    have hnat : (X ω).card = ∑ k ∈ Finset.univ.filter (fun k : Fin n => ω k = true), (piece k).card := by
      rw [← huni, Finset.card_biUnion hdisj]
    rw [hnat, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    cases ω k <;> simp [c]
  -- Bound the crossing edges by non-tree edges whose endpoints fall in differently-colored pieces.
  let edgeCross (ω : Fin n → Bool) (e : Sym2 (Fin n)) : Prop :=
    Sym2.lift ⟨fun u v => u ∉ W ∧ v ∉ W ∧ ω (part u) ≠ ω (part v),
      fun u v => propext ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩,
        fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩⟩⟩ e
  have hcross_le (ω : Fin n → Bool) :
      ((crossEdges G (X ω) (Y ω)).card : ℝ) ≤
        ∑ e ∈ E', if edgeCross ω e then (1 : ℝ) else 0 := by
    let Ecross : Finset (Sym2 (Fin n)) := E'.filter (edgeCross ω)
    have hnat : (crossEdges G (X ω) (Y ω)).card ≤ Ecross.card := by
      refine Finset.card_le_card_of_injOn (fun xy : Fin n × Fin n => s(xy.1, xy.2)) ?_ ?_
      · intro ⟨u, v⟩ huv
        have hmem := Finset.mem_filter.mp huv
        have hprod := Finset.mem_product.mp hmem.1
        have hu := Finset.mem_filter.mp hprod.1
        have hv := Finset.mem_filter.mp hprod.2
        have hadj : G.Adj u v := hmem.2
        have hnotT : ¬ T.Adj u v := by
          intro hTadj
          have heq := hpart_adj u v hu.2.1 hv.2.1 hTadj
          rw [heq, hv.2.2] at hu
          exact Bool.false_ne_true hu.2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
        · exact mem_edgeFinset.mpr hadj
        · intro hTin
          exact hnotT (mem_edgeFinset.mp hTin)
        · change u ∉ W ∧ v ∉ W ∧ ω (part u) ≠ ω (part v)
          exact ⟨hu.2.1, hv.2.1, by rw [hu.2.2, hv.2.2]; decide⟩
      · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
        have hu₁ := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).2.2
        have hv₁ := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2).2.2
        have hu₂ := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1).2.2
        have hv₂ := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2).2.2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rw [hv₁] at hu₂
          exact absurd hu₂ Bool.false_ne_true
    have hcard_sum : (Ecross.card : ℝ) = ∑ e ∈ E', if edgeCross ω e then (1 : ℝ) else 0 := by
      simp [Ecross, Finset.sum_boole]
    rw [← hcard_sum]
    exact_mod_cast hnat
  -- Exact weighted variance bound.
  have hvar_expect :
      ∑ ω : Fin n → Bool, bwt p ω * (((X ω).card : ℝ) - p * (n' : ℝ)) ^ 2 ≤
        (1 / 4 : ℝ) * (M : ℝ) * (n' : ℝ) := by
    have hdiff (ω : Fin n → Bool) :
        ((X ω).card : ℝ) - p * (n' : ℝ) =
          ∑ k : Fin n, c k * ((if ω k then (1 : ℝ) else 0) - p) := by
      rw [hX_card ω, ← hc_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    simp_rw [hdiff]
    rw [sum_bwt_var p c]
    have hpq : p * (1 - p) ≤ 1 / 4 := by
      nlinarith only [sq_nonneg (p - 1 / 2)]
    have hpq_nonneg : 0 ≤ p * (1 - p) :=
      mul_nonneg hp_pos.le (sub_nonneg.mpr hp_lt_one.le)
    calc
      p * (1 - p) * ∑ k : Fin n, (c k) ^ 2 ≤ p * (1 - p) * ((M : ℝ) * (n' : ℝ)) :=
        mul_le_mul_of_nonneg_left hc_sq_sum hpq_nonneg
      _ ≤ (1 / 4 : ℝ) * ((M : ℝ) * (n' : ℝ)) :=
        mul_le_mul_of_nonneg_right hpq (by positivity)
      _ = (1 / 4 : ℝ) * (M : ℝ) * (n' : ℝ) := by ring
  -- Expected crossing non-tree edges bound.
  have hcut_expect :
      ∑ ω : Fin n → Bool, bwt p ω * ((crossEdges G (X ω) (Y ω)).card : ℝ) ≤
        2 * p * (1 - p) * ((n : ℝ) + 2) := by
    have h1 :
        ∑ ω : Fin n → Bool, bwt p ω * ((crossEdges G (X ω) (Y ω)).card : ℝ) ≤
          ∑ ω : Fin n → Bool, bwt p ω * (∑ e ∈ E', if edgeCross ω e then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (hcross_le ω) (bwt_nonneg hp_pos.le hp_lt_one.le ω)
    have h2 :
        ∑ ω : Fin n → Bool, bwt p ω * (∑ e ∈ E', if edgeCross ω e then (1 : ℝ) else 0) =
          ∑ e ∈ E', ∑ ω : Fin n → Bool, bwt p ω * (if edgeCross ω e then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    have h3 : ∀ e ∈ E',
        ∑ ω : Fin n → Bool, bwt p ω * (if edgeCross ω e then (1 : ℝ) else 0) ≤
          2 * p * (1 - p) := by
      intro e _
      induction e using Sym2.ind with
      | _ u v =>
        by_cases huv : u ∉ W ∧ v ∉ W ∧ part u ≠ part v
        · have hterm (ω : Fin n → Bool) :
              (if edgeCross ω s(u, v) then (1 : ℝ) else 0) =
                if ω (part u) ≠ ω (part v) then (1 : ℝ) else 0 := by
            apply if_congr _ rfl rfl
            simp only [edgeCross, Sym2.lift_mk, huv.1, huv.2.1, not_false_eq_true, true_and]
          simp_rw [hterm]
          rw [sum_bwt_ne p huv.2.2]
        · have hzero (ω : Fin n → Bool) :
              bwt p ω * (if edgeCross ω s(u, v) then (1 : ℝ) else 0) = 0 := by
            have hfalse : ¬ edgeCross ω s(u, v) := by
              simp only [edgeCross, Sym2.lift_mk]
              intro ⟨h1, h2, h3⟩
              exact huv ⟨h1, h2, fun heq => h3 (congrArg ω heq)⟩
            rw [if_neg hfalse, mul_zero]
          simp_rw [hzero]
          simp only [Finset.sum_const_zero]
          exact mul_nonneg (mul_nonneg (by norm_num) hp_pos.le) (sub_nonneg.mpr hp_lt_one.le)
    calc
      ∑ ω : Fin n → Bool, bwt p ω * ((crossEdges G (X ω) (Y ω)).card : ℝ)
        ≤ ∑ e ∈ E', ∑ ω : Fin n → Bool, bwt p ω * (if edgeCross ω e then (1 : ℝ) else 0) :=
          h2 ▸ h1
      _ ≤ ∑ _e ∈ E', (2 * p * (1 - p)) := Finset.sum_le_sum h3
      _ = (E'.card : ℝ) * (2 * p * (1 - p)) := by simp
      _ ≤ ((n : ℝ) + 2) * (2 * p * (1 - p)) := by
          apply mul_le_mul_of_nonneg_right _
            (mul_nonneg (mul_nonneg (by norm_num) hp_pos.le) (sub_nonneg.mpr hp_lt_one.le))
          exact_mod_cast hE'_card
      _ = 2 * p * (1 - p) * ((n : ℝ) + 2) := by ring
  -- Combine variance and cut expectations to prove the combined expectation is strictly `< 1`.
  have hvar_ratio :
      (∑ ω : Fin n → Bool, bwt p ω * (((X ω).card : ℝ) - p * (n' : ℝ)) ^ 2) /
        (((n' : ℝ) / 100) ^ 2) ≤ 3 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    have hM_bound : (1 / 4 : ℝ) * (M : ℝ) * (n' : ℝ) ≤ (3 / 100 : ℝ) * ((n' : ℝ) / 100) ^ 2 := by
      have h1 : (n : ℝ) / 100000 ≤ (3 / 250000 : ℝ) * (n' : ℝ) := by linarith only [hnR, hW_R, hn'R]
      have h2 : (M : ℝ) ≤ (3 / 250000 : ℝ) * (n' : ℝ) := hM_R.trans h1
      have h3 := mul_le_mul_of_nonneg_right h2 hn'_pos.le
      linarith only [h3]
    exact hvar_expect.trans hM_bound
  have hcut_ratio :
      (∑ ω : Fin n → Bool, bwt p ω * ((crossEdges G (X ω) (Y ω)).card : ℝ)) / (s' : ℝ) ≤
        96 / 100 := by
    rw [div_le_iff₀ hs'_pos]
    let p₀ : ℝ := (L : ℝ) / (n : ℝ)
    have hp₀_nonneg : 0 ≤ p₀ := by dsimp [p₀]; positivity
    have hp₀_le_one : p₀ ≤ 1 := by
      dsimp [p₀]
      rw [div_le_one (by linarith only [hnR])]
      exact_mod_cast Nat.sub_le n (s + b)
    have h2p₀ : 2 * p₀ * (1 - p₀) * (n : ℝ) ≤ (s : ℝ) - (2 / 25 : ℝ) * (n : ℝ) + 1 := by
      have h1 : 2 * ((s + b : ℕ) : ℝ) * ((L : ℕ) : ℝ) +
          ((2 : ℝ) * (n : ℝ) ^ 2 - 17 * (n : ℝ) + 8) / 25 ≤ (n : ℝ) * (s : ℝ) := hj
      have h2 : 2 * p₀ * (1 - p₀) * (n : ℝ) ^ 2 = 2 * ((s + b : ℕ) : ℝ) * ((L : ℕ) : ℝ) := by
        dsimp [p₀]
        have hn0 : (n : ℝ) ≠ 0 := by linarith only [hnR]
        have hsb_cast : ((s + b : ℕ) : ℝ) = (n : ℝ) - (L : ℝ) := by
          rw [Nat.cast_add]; linarith only [hLR]
        rw [hsb_cast]
        field_simp
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hnR]
      have h3 : (n : ℝ) * (2 * p₀ * (1 - p₀) * (n : ℝ)) ≤
          (n : ℝ) * ((s : ℝ) - (2 / 25 : ℝ) * (n : ℝ) + 1) := by
        nlinarith only [h1, h2, hnR]
      exact le_of_mul_le_mul_left h3 hn_pos
    have hp_diff_lo : 0 ≤ p - p₀ := by
      dsimp [p, p₀]
      have h1 : (L : ℝ) / (n : ℝ) ≤ (L : ℝ) / (n' : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg L) hn'_pos
          (by exact_mod_cast Nat.sub_le n W.card)
      have h2 : ((L : ℝ) + (n' : ℝ) / 100) / (n' : ℝ) = (L : ℝ) / (n' : ℝ) + 1 / 100 := by
        field_simp
      linarith only [h1, h2]
    have hp_diff_hi : p - p₀ ≤ 12 / 1000 := by
      dsimp [p, p₀]
      have hL_le : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n (s + b)
      have h2 : ((L : ℝ) + (n' : ℝ) / 100) / (n' : ℝ) - (L : ℝ) / (n : ℝ) =
          (L : ℝ) * (W.card : ℝ) / ((n : ℝ) * (n' : ℝ)) + 1 / 100 := by
        have hn0 : (n : ℝ) ≠ 0 := by linarith only [hnR]
        have hn'0 : (n' : ℝ) ≠ 0 := hn'_pos.ne'
        field_simp
        rw [hn'R]
        ring
      rw [h2]
      have hfrac : (L : ℝ) * (W.card : ℝ) / ((n : ℝ) * (n' : ℝ)) ≤ 2 / 1000 := by
        rw [div_le_iff₀ (by positivity)]
        have hLW : (L : ℝ) * (W.card : ℝ) ≤ (n : ℝ) * 100000 :=
          mul_le_mul hL_le hW_R (Nat.cast_nonneg _) (by linarith only [hnR])
        have hnn' : (n : ℝ) * 100000 ≤ (2 / 1000 : ℝ) * ((n : ℝ) * (n' : ℝ)) := by
          have : (100000 : ℝ) ≤ (2 / 1000 : ℝ) * (n' : ℝ) := by linarith only [hnR, hW_R, hn'R]
          nlinarith only [this, hnR]
        exact hLW.trans hnn'
      linarith only [hfrac]
    have h2p_le : 2 * p * (1 - p) ≤ 2 * p₀ * (1 - p₀) + 24 / 1000 := by
      have hid : 2 * p * (1 - p) - 2 * p₀ * (1 - p₀) = 2 * (p - p₀) * (1 - p - p₀) := by ring
      have hbound : 1 - p - p₀ ≤ 1 := by linarith only [hp_pos, hp₀_nonneg]
      have hmul : 2 * (p - p₀) * (1 - p - p₀) ≤ 2 * (p - p₀) * 1 :=
        mul_le_mul_of_nonneg_left hbound (by linarith only [hp_diff_lo])
      linarith only [hid, hmul, hp_diff_hi]
    have hmain_num : 2 * p * (1 - p) * ((n : ℝ) + 2) ≤ (96 / 100 : ℝ) * (s' : ℝ) := by
      have hpq_le : 2 * p * (1 - p) ≤ 1 := by
        have hsq : 0 ≤ (p - 1 / 2) ^ 2 := sq_nonneg _
        linarith only [show 1 - 2 * p * (1 - p) = 2 * (p - 1 / 2) ^ 2 + 1 / 2 by ring, hsq]
      have hmul1 : 2 * p * (1 - p) * (n : ℝ) ≤ (2 * p₀ * (1 - p₀) + 24 / 1000) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right h2p_le (by linarith only [hnR])
      linarith only [hmul1, h2p₀, hpq_le, hs'R, hW_R, hnR, hs'_le_n]
    exact hcut_expect.trans hmain_num
  -- Existence of a good assignment `ω₀` with both normalized terms `< 1`.
  let Φ (ω : Fin n → Bool) : ℝ :=
    (((X ω).card : ℝ) - p * (n' : ℝ)) ^ 2 / (((n' : ℝ) / 100) ^ 2) +
      ((crossEdges G (X ω) (Y ω)).card : ℝ) / (s' : ℝ)
  have hΦ_expect : ∑ ω : Fin n → Bool, bwt p ω * Φ ω < 1 := by
    have hsplit : ∑ ω : Fin n → Bool, bwt p ω * Φ ω =
        (∑ ω : Fin n → Bool, bwt p ω * (((X ω).card : ℝ) - p * (n' : ℝ)) ^ 2) /
          (((n' : ℝ) / 100) ^ 2) +
        (∑ ω : Fin n → Bool, bwt p ω * ((crossEdges G (X ω) (Y ω)).card : ℝ)) / (s' : ℝ) := by
      simp_rw [Φ, mul_add, Finset.sum_add_distrib, Finset.sum_div, mul_div_assoc]
    rw [hsplit]
    linarith only [hvar_ratio, hcut_ratio]
  have hex_good : ∃ ω : Fin n → Bool, Φ ω < 1 := by
    by_contra hall
    push Not at hall
    have hge : 1 ≤ ∑ ω : Fin n → Bool, bwt p ω * Φ ω := by
      calc
        (1 : ℝ) = ∑ ω : Fin n → Bool, bwt p ω := (sum_bwt p).symm
        _ = ∑ ω : Fin n → Bool, bwt p ω * 1 := by simp
        _ ≤ ∑ ω : Fin n → Bool, bwt p ω * Φ ω :=
            Finset.sum_le_sum fun ω _ =>
              mul_le_mul_of_nonneg_left (hall ω) (bwt_nonneg hp_pos.le hp_lt_one.le ω)
    linarith
  obtain ⟨ω, hω⟩ := hex_good
  have hterm1_nonneg :
      0 ≤ (((X ω).card : ℝ) - p * (n' : ℝ)) ^ 2 / (((n' : ℝ) / 100) ^ 2) := by positivity
  have hterm2_nonneg : 0 ≤ ((crossEdges G (X ω) (Y ω)).card : ℝ) / (s' : ℝ) := by positivity
  have hterm1 : (((X ω).card : ℝ) - p * (n' : ℝ)) ^ 2 / (((n' : ℝ) / 100) ^ 2) < 1 := by
    dsimp [Φ] at hω; linarith
  have hterm2 : ((crossEdges G (X ω) (Y ω)).card : ℝ) / (s' : ℝ) < 1 := by
    dsimp [Φ] at hω; linarith
  have hX_abs : |((X ω).card : ℝ) - p * (n' : ℝ)| < (n' : ℝ) / 100 := by
    have hsq : (((X ω).card : ℝ) - p * (n' : ℝ)) ^ 2 < ((n' : ℝ) / 100) ^ 2 :=
      (div_lt_one (by positivity)).mp hterm1
    have hpos : 0 ≤ (n' : ℝ) / 100 := by positivity
    simpa [abs_of_nonneg hpos] using sq_lt_sq.mp hsq
  have hpn' : p * (n' : ℝ) = (L : ℝ) + (n' : ℝ) / 100 := by
    dsimp [p]
    exact div_mul_cancel₀ _ hn'_pos.ne'
  have hXlo : n - s - b ≤ (X ω).card := by
    have h1 : (L : ℝ) < ((X ω).card : ℝ) := by
      have := (abs_lt.mp hX_abs).1
      linarith
    have h2 : L ≤ (X ω).card := Nat.le_of_lt (by exact_mod_cast h1)
    dsimp [L] at h2
    omega
  have hXhi : (X ω).card ≤ a + (s - W.card) := by
    have h1 : ((X ω).card : ℝ) < (L : ℝ) + (n' : ℝ) / 50 := by
      have := (abs_lt.mp hX_abs).2
      linarith
    have hasbR : (n : ℝ) ≤ (a : ℝ) + (s : ℝ) + (b : ℝ) := by exact_mod_cast hasb
    have h2 : ((X ω).card : ℝ) ≤ (a : ℝ) + (s' : ℝ) := by linarith
    have h3 : (X ω).card ≤ a + s' := by exact_mod_cast h2
    exact h3
  have hcut : (crossEdges G (X ω) (Y ω)).card ≤ s - W.card := by
    have h1 : ((crossEdges G (X ω) (Y ω)).card : ℝ) < (s' : ℝ) :=
      (div_lt_one hs'_pos).mp hterm2
    exact Nat.le_of_lt (by exact_mod_cast h1)
  have hWX : Disjoint W (X ω) := by
    rw [Finset.disjoint_left]
    intro v hvW hvX
    exact (Finset.mem_filter.mp hvX).2.1 hvW
  have hWY : Disjoint W (Y ω) := by
    rw [Finset.disjoint_left]
    intro v hvW hvY
    exact (Finset.mem_filter.mp hvY).2.1 hvW
  have hXY : Disjoint (X ω) (Y ω) := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    have h1 := (Finset.mem_filter.mp hvX).2.2
    have h2 := (Finset.mem_filter.mp hvY).2.2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hcov : W ∪ X ω ∪ Y ω = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, X, Y]
    by_cases hvW : v ∈ W
    · exact Or.inl (Or.inl hvW)
    · cases hωv : ω (part v)
      · exact Or.inr ⟨hvW, rfl⟩
      · exact Or.inl (Or.inr ⟨hvW, rfl⟩)
  obtain ⟨A, S, B, hAS, hAB, hSB, hASB, hAcard, hScard, hBcard, hnoAB⟩ :=
    cut_to_three_part G W (X ω) (Y ω) hWX hWY hXY hcov hasb hW_le_s hXlo hXhi hcut
  exact embed_of_three_part G C φ j A S B hAS hAB hSB hASB hAcard hScard hBcard hnoAB

end Erdos1182C5H1

namespace BrandtAES

open Finset SimpleGraph Filter
open scoped Classical

private lemma maxDegree_mono {V : Type*} [Fintype V] {C C' : SimpleGraph V} (hle : C ≤ C') :
    C.maxDegree ≤ C'.maxDegree := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro v
  have hsub : C.neighborFinset v ⊆ C'.neighborFinset v := fun w hw =>
    (SimpleGraph.mem_neighborFinset C' v w).mpr (hle ((SimpleGraph.mem_neighborFinset C v w).mp hw))
  have hdeg : C.degree v ≤ C'.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card hsub
  exact hdeg.trans (C'.degree_le_maxDegree v)

private lemma indepNum_anti {V : Type*} [Fintype V] {C C' : SimpleGraph V} (hle : C ≤ C') :
    C'.indepNum ≤ C.indepNum := by
  obtain ⟨I, hI⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := C')
  have hI_C : C.IsIndepSet (I : Set V) := fun _ hx _ hy hne had =>
    hI.isIndepSet hx hy hne (hle had)
  rw [← hI.card_eq]
  exact hI_C.card_le_indepNum

private lemma two_colorable_of_even_closed_walks {V : Type*} (C : SimpleGraph V)
    (heven : ∀ (v : V) (p : C.Walk v v), p.length % 2 = 0) : C.Colorable 2 := by
  by_cases hV : Nonempty V
  · let vdef : V := Classical.choice hV
    let comp (x : V) : Set V := {y | C.Reachable x y}
    let repSet (S : Set V) : V := if h : S.Nonempty then Classical.choose h else vdef
    let rep (x : V) : V := repSet (comp x)
    have hcomp_eq {x y : V} (h : C.Reachable x y) : comp x = comp y := by
      ext z
      exact ⟨fun hxz => h.symm.trans hxz, fun hyz => h.trans hyz⟩
    have hrep_eq {x y : V} (h : C.Reachable x y) : rep x = rep y :=
      congrArg repSet (hcomp_eq h)
    have hrep_reach (x : V) : C.Reachable (rep x) x := by
      have hne : (comp x).Nonempty := ⟨x, SimpleGraph.Reachable.refl x⟩
      have hmem : rep x ∈ comp x := by
        dsimp only [rep, repSet]
        rw [dif_pos hne]
        exact Classical.choose_spec hne
      exact hmem.symm
    let walkTo (x : V) : C.Walk (rep x) x := Classical.choice (hrep_reach x)
    let col (x : V) : Fin 2 := ⟨(walkTo x).length % 2, Nat.mod_lt _ (by decide)⟩
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro x y hxy hcol
    have hrx : rep x = rep y := hrep_eq hxy.reachable
    let wy : C.Walk (rep x) y := (walkTo y).copy hrx.symm rfl
    let loop : C.Walk (rep x) (rep x) :=
      (walkTo x).append ((SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil).append wy.reverse)
    have hloop_even : loop.length % 2 = 0 := heven (rep x) loop
    have hloop_len : loop.length = (walkTo x).length + 1 + (walkTo y).length := by
      dsimp only [loop, wy]
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
        SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil,
        SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_copy]
      omega
    have hmod : (walkTo x).length % 2 = (walkTo y).length % 2 := congrArg Fin.val hcol
    omega
  · refine ⟨SimpleGraph.Coloring.mk (fun x => False.elim (hV ⟨x⟩)) ?_⟩
    intro x _ _
    exact False.elim (hV ⟨x⟩)

private lemma indepNum_ge_of_colorable_two {n : ℕ} (C : SimpleGraph (Fin (2 * n - 1)))
    (hn : 0 < n) (hcol : C.Colorable 2) : n ≤ C.indepNum := by
  obtain ⟨c⟩ := hcol
  let S0 : Finset (Fin (2 * n - 1)) := Finset.univ.filter fun v => c v = 0
  let S1 : Finset (Fin (2 * n - 1)) := Finset.univ.filter fun v => c v = 1
  have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun v h0 h1 => by
    have hv0 : c v = 0 := (Finset.mem_filter.mp h0).2
    have hv1 : c v = 1 := (Finset.mem_filter.mp h1).2
    rw [hv0] at hv1
    exact absurd hv1 (by decide)
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext v
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h0 : c v = 0
    · exact Or.inl h0
    · right
      apply Fin.ext
      have hlt : (c v).val < 2 := (c v).isLt
      have hne : (c v).val ≠ 0 := fun e => h0 (Fin.ext e)
      change (c v).val = 1
      omega
  have hsum : S0.card + S1.card = 2 * n - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hind0 : C.IsIndepSet (S0 : Set (Fin (2 * n - 1))) := fun x hx y hy _ had => by
    have hx' : c x = 0 := (Finset.mem_filter.mp hx).2
    have hy' : c y = 0 := (Finset.mem_filter.mp hy).2
    exact c.valid had (hx'.trans hy'.symm)
  have hind1 : C.IsIndepSet (S1 : Set (Fin (2 * n - 1))) := fun x hx y hy _ had => by
    have hx' : c x = 1 := (Finset.mem_filter.mp hx).2
    have hy' : c y = 1 := (Finset.mem_filter.mp hy).2
    exact c.valid had (hx'.trans hy'.symm)
  by_cases h0 : n ≤ S0.card
  · exact h0.trans hind0.card_le_indepNum
  · exact (show n ≤ S1.card by omega).trans hind1.card_le_indepNum

private lemma subwalk_getVert {V : Type*} {C : SimpleGraph V} {u v : V}
    (p : C.Walk u v) :
    ∀ a b : ℕ, a ≤ b → b ≤ p.length →
      ∃ q : C.Walk (p.getVert a) (p.getVert b), q.length = b - a := by
  induction p with
  | nil =>
    intro a b hab hb
    simp only [SimpleGraph.Walk.length_nil] at hb
    have ha : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha; subst hb0
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons x y z hxy rest ih =>
    intro a b hab hb
    simp only [SimpleGraph.Walk.length_cons] at hb
    cases a with
    | zero =>
      cases b with
      | zero => exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | succ b' =>
        obtain ⟨q, hq⟩ := ih 0 b' (Nat.zero_le _) (by omega)
        have h0 : rest.getVert 0 = y := SimpleGraph.Walk.getVert_zero rest
        let q' : C.Walk y (rest.getVert b') := q.copy h0 rfl
        have hcons0 : (SimpleGraph.Walk.cons hxy rest).getVert 0 = x :=
          SimpleGraph.Walk.getVert_zero _
        have hconsS : (SimpleGraph.Walk.cons hxy rest).getVert (b' + 1) = rest.getVert b' :=
          SimpleGraph.Walk.getVert_cons_succ rest hxy
        rw [hcons0, hconsS]
        refine ⟨SimpleGraph.Walk.cons hxy q', ?_⟩
        rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy, hq]
        omega
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        obtain ⟨q, hq⟩ := ih a' b' (by omega) (by omega)
        simp only [SimpleGraph.Walk.getVert_cons_succ]
        exact ⟨q, by omega⟩

private lemma closed_walk_length_ne_one {V : Type*} {C : SimpleGraph V} {v : V}
    (p : C.Walk v v) : p.length ≠ 1 := by
  cases p with
  | nil => simp
  | cons h rest =>
    cases rest with
    | nil => exact (C.loopless.irrefl _ h).elim
    | cons _ _ => simp

private lemma closed_walk_length_ne_three {V : Type*} {C : SimpleGraph V}
    (hc : C.CliqueFree 3) {v : V} (p : C.Walk v v) : p.length ≠ 3 := by
  cases p with
  | nil => simp
  | cons h1 r1 =>
    cases r1 with
    | nil => simp
    | cons h2 r2 =>
      cases r2 with
      | nil => simp
      | cons h3 r3 =>
        cases r3 with
        | nil =>
          intro _
          exact hc _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, h3.symm, h2⟩)
        | cons _ _ => simp

private lemma odd_girth_minDegree_bound {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (hc : C.CliqueFree 3) (hnc : ¬ C.Colorable 2) :
    5 * C.minDegree ≤ 2 * Fintype.card V ∧
    (¬ (SimpleGraph.cycleGraph 5).IsContained C → 7 * C.minDegree ≤ 2 * Fintype.card V) := by
  have hex : ∃ L : ℕ, L % 2 = 1 ∧ ∃ v : V, ∃ p : C.Walk v v, p.length = L := by
    by_contra h
    push Not at h
    apply hnc
    apply two_colorable_of_even_closed_walks
    intro v p
    have hp := h p.length
    by_contra hne
    exact hp (by omega) v p rfl
  let L : ℕ := Nat.find hex
  have hLspec : L % 2 = 1 ∧ ∃ v : V, ∃ p : C.Walk v v, p.length = L := Nat.find_spec hex
  have hLmin : ∀ m : ℕ, m < L → m % 2 = 1 → ∀ v : V, ∀ p : C.Walk v v, p.length ≠ m := by
    intro m hm hmod v p hlen
    exact Nat.find_min hex hm ⟨hmod, v, p, hlen⟩
  obtain ⟨hLodd, v₀, p, hp⟩ := hLspec
  have hLne1 : L ≠ 1 := fun h => closed_walk_length_ne_one p (hp.trans h)
  have hLne3 : L ≠ 3 := fun h => closed_walk_length_ne_three hc p (hp.trans h)
  have hL5 : 5 ≤ L := by omega
  let u : Fin L → V := fun i => p.getVert i.val
  have hget0 : p.getVert 0 = v₀ := SimpleGraph.Walk.getVert_zero p
  have hgetL : p.getVert L = v₀ := hp ▸ SimpleGraph.Walk.getVert_length p
  have harcs : ∀ i j : Fin L, i.val < j.val →
      (∃ q : C.Walk (u i) (u j), q.length = j.val - i.val) ∧
      (∃ q : C.Walk (u j) (u i), q.length = L - (j.val - i.val)) := by
    intro i j hij
    constructor
    · exact subwalk_getVert p i.val j.val (le_of_lt hij) (by omega)
    · obtain ⟨q1, hq1⟩ := subwalk_getVert p j.val L (le_of_lt j.isLt) (by omega)
      obtain ⟨q2, hq2⟩ := subwalk_getVert p 0 i.val (Nat.zero_le _) (by omega)
      let q1' : C.Walk (u j) (p.getVert 0) := q1.copy rfl (hgetL.trans hget0.symm)
      refine ⟨q1'.append q2, ?_⟩
      dsimp only [q1']
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy, hq1, hq2]
      omega
  have hu_inj : Function.Injective u := by
    intro i j hij
    by_contra hne
    have hlt : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have step : ∀ a b : Fin L, a.val < b.val → u a = u b → False := by
      intro a b hab heq
      obtain ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := harcs a b hab
      by_cases hodd : (b.val - a.val) % 2 = 1
      · let c1 : C.Walk (u a) (u a) := q1.copy rfl heq.symm
        exact hLmin (b.val - a.val) (by omega) hodd (u a) c1
          (by rw [SimpleGraph.Walk.length_copy, hq1])
      · let c2 : C.Walk (u b) (u b) := q2.copy rfl heq
        exact hLmin (L - (b.val - a.val)) (by omega) (by omega) (u b) c2
          (by rw [SimpleGraph.Walk.length_copy, hq2])
    rcases hlt with h | h
    · exact step i j h hij
    · exact step j i h hij.symm
  have hpair_gap : ∀ (x : V) (i j : Fin L), i.val < j.val → C.Adj x (u i) → C.Adj x (u j) →
      j.val - i.val = 2 ∨ j.val - i.val = L - 2 := by
    intro x i j hij hxi hxj
    obtain ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := harcs i j hij
    by_cases hodd : (j.val - i.val) % 2 = 1
    · let loop : C.Walk x x :=
        SimpleGraph.Walk.cons hxi (q1.append (SimpleGraph.Walk.cons hxj.symm SimpleGraph.Walk.nil))
      have hlen : loop.length = j.val - i.val + 2 := by
        dsimp only [loop]
        rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append,
          SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, hq1]
      have hge : L ≤ j.val - i.val + 2 := by
        by_contra hlt
        exact hLmin (j.val - i.val + 2) (by omega) (by omega) x loop hlen
      omega
    · let loop : C.Walk x x :=
        SimpleGraph.Walk.cons hxj (q2.append (SimpleGraph.Walk.cons hxi.symm SimpleGraph.Walk.nil))
      have hlen : loop.length = L - (j.val - i.val) + 2 := by
        dsimp only [loop]
        rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append,
          SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, hq2]
      have hge : L ≤ L - (j.val - i.val) + 2 := by
        by_contra hlt
        exact hLmin (L - (j.val - i.val) + 2) (by omega) (by omega) x loop hlen
      omega
  have hnb_le_two : ∀ x : V, (Finset.univ.filter (fun k : Fin L => C.Adj x (u k))).card ≤ 2 := by
    intro x
    set A := Finset.univ.filter (fun k : Fin L => C.Adj x (u k))
    by_contra hgt
    push Not at hgt
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    let a : Fin L := A.min' hAne
    let c : Fin L := A.max' hAne
    have haA : a ∈ A := Finset.min'_mem A hAne
    have hcA : c ∈ A := Finset.max'_mem A hAne
    have hrem : 0 < ((A.erase a).erase c).card := by
      have h1 : (A.erase a).card = A.card - 1 := Finset.card_erase_of_mem haA
      by_cases hac : c ∈ A.erase a
      · have h2 : ((A.erase a).erase c).card = (A.erase a).card - 1 := Finset.card_erase_of_mem hac
        omega
      · have hca : c = a := by
          by_contra hne
          exact hac (Finset.mem_erase.mpr ⟨hne, hcA⟩)
        have hle1 : A.card ≤ 1 := by
          apply Finset.card_le_one.mpr
          intro y hy z hz
          have hy1 : a ≤ y := Finset.min'_le A y hy
          have hy2 : y ≤ c := Finset.le_max' A y hy
          have hz1 : a ≤ z := Finset.min'_le A z hz
          have hz2 : z ≤ c := Finset.le_max' A z hz
          rw [hca] at hy2 hz2
          exact (le_antisymm hy2 hy1).trans (le_antisymm hz2 hz1).symm
        omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hrem
    have hbc_ne : b ≠ c := (Finset.mem_erase.mp hb).1
    have hba_ne : b ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
    have hbA : b ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2
    have hab : a.val < b.val := lt_of_le_of_ne (Finset.min'_le A b hbA) (fun h => hba_ne (Fin.ext h.symm))
    have hbc : b.val < c.val := lt_of_le_of_ne (Finset.le_max' A b hbA) (fun h => hbc_ne (Fin.ext h))
    have hac : a.val < c.val := lt_trans hab hbc
    have g1 := hpair_gap x a b hab (Finset.mem_filter.mp haA).2 (Finset.mem_filter.mp hbA).2
    have g2 := hpair_gap x b c hbc (Finset.mem_filter.mp hbA).2 (Finset.mem_filter.mp hcA).2
    have g3 := hpair_gap x a c hac (Finset.mem_filter.mp haA).2 (Finset.mem_filter.mp hcA).2
    omega
  have hdouble : L * C.minDegree ≤ 2 * Fintype.card V := by
    have h1 : L * C.minDegree ≤ ∑ k : Fin L, C.degree (u k) := by
      calc L * C.minDegree
          = ∑ _k : Fin L, C.minDegree := by simp [Finset.sum_const, Fintype.card_fin]
        _ ≤ ∑ k : Fin L, C.degree (u k) := Finset.sum_le_sum fun k _ => C.minDegree_le_degree (u k)
    have h2 : ∑ k : Fin L, C.degree (u k) =
        ∑ x : V, (Finset.univ.filter (fun k : Fin L => C.Adj x (u k))).card := by
      have hdeg (k : Fin L) : C.degree (u k) =
          ∑ x : V, if C.Adj x (u k) then 1 else 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole]
        congr 1
        ext x
        simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
      simp_rw [hdeg]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_boole]
      simp
    have h3 : ∑ x : V, (Finset.univ.filter (fun k : Fin L => C.Adj x (u k))).card ≤
        2 * Fintype.card V := by
      calc ∑ x : V, (Finset.univ.filter (fun k : Fin L => C.Adj x (u k))).card
          ≤ ∑ _x : V, 2 := Finset.sum_le_sum fun x _ => hnb_le_two x
        _ = 2 * Fintype.card V := by simp [Finset.sum_const, mul_comm]
    omega
  refine ⟨?_, ?_⟩
  · exact (Nat.mul_le_mul_right C.minDegree hL5).trans hdouble
  · intro hno5
    have hLne5 : L ≠ 5 := by
      intro hL5eq
      apply hno5
      have hadj_step : ∀ k : ℕ, k < L → C.Adj (p.getVert k) (p.getVert (k + 1)) := by
        intro k hk
        exact p.adj_getVert_succ (by omega)
      let f : Fin 5 ↪ V := ⟨fun i => u (i.cast hL5eq.symm), fun i j hij =>
        Fin.ext (by simpa using congrArg Fin.val (hu_inj hij))⟩
      refine SimpleGraph.isContained_iff_exists_le_comap.mpr ⟨f, ?_⟩
      intro a b hab
      have h01 : C.Adj (f 0) (f 1) := by simpa [f, u] using hadj_step 0 (by omega)
      have h12 : C.Adj (f 1) (f 2) := by simpa [f, u] using hadj_step 1 (by omega)
      have h23 : C.Adj (f 2) (f 3) := by simpa [f, u] using hadj_step 2 (by omega)
      have h34 : C.Adj (f 3) (f 4) := by simpa [f, u] using hadj_step 3 (by omega)
      have h40 : C.Adj (f 4) (f 0) := by
        have h45 := hadj_step 4 (by omega)
        have h50 : p.getVert 5 = p.getVert 0 := by
          rw [← hL5eq, hgetL, hget0]
        rw [h50] at h45
        simpa [f, u] using h45
      fin_cases a <;> fin_cases b <;>
        first
        | exact h01 | exact h01.symm | exact h12 | exact h12.symm
        | exact h23 | exact h23.symm | exact h34 | exact h34.symm
        | exact h40 | exact h40.symm
        | (exfalso; revert hab; decide)
    have hL7 : 7 ≤ L := by omega
    exact (Nat.mul_le_mul_right C.minDegree hL7).trans hdouble


private lemma along_walk {V T : Type*} {G : SimpleGraph V} (f : V → T)
    (hf : ∀ a b, G.Adj a b → f a = f b) {u v : V} (p : G.Walk u v) : f u = f v := by
  induction p with
  | nil => rfl
  | cons adj _ ih => exact (hf _ _ adj).trans ih

private lemma bipartite_obstruction {n b : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n)
    (conn : G.Connected) (hb : b < 2 * n - 1) :
    ∃ C : SimpleGraph (Fin b), C.CliqueFree 3 ∧ ¬ G.IsContained Cᶜ := by
  let side (x : Fin b) : Fin 2 := if x.val < n - 1 then 0 else 1
  let C : SimpleGraph (Fin b) :=
    { Adj := fun x y => side x ≠ side y
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  have two : C.Colorable 2 := ⟨SimpleGraph.Coloring.mk side fun {_ _} adj => adj⟩
  refine ⟨C, two.cliqueFree (by decide), ?_⟩
  intro h
  obtain ⟨f, copy⟩ := SimpleGraph.isContained_iff_exists_le_comap.mp h
  have const (x y : Fin n) (adj : G.Adj x y) : side (f x) = side (f y) := by
    have blue : Cᶜ.Adj (f x) (f y) := copy adj
    rw [SimpleGraph.compl_adj] at blue
    exact Classical.byContradiction fun ne => blue.2 ne
  have same (x y : Fin n) : side (f x) = side (f y) := by
    obtain ⟨p⟩ := conn x y
    exact along_walk (fun a => side (f a)) const p
  let pos (v : Fin b) : Fin (n - 1) :=
    ⟨if v.val < n - 1 then v.val else v.val - (n - 1), by split <;> omega⟩
  have inj : Function.Injective (fun x => pos (f x)) := by
    intro x y heq
    have hpos := congrArg Fin.val heq
    have hs := same x y
    apply f.injective
    apply Fin.ext
    dsimp only [pos] at hpos
    unfold side at hs
    split_ifs at hs hpos <;> omega
  have size := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin, Fintype.card_fin] at size
  omega

private lemma good_of_triangle_free {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n)
    (conn : G.Connected)
    (upper : ∀ C : SimpleGraph (Fin (2 * n - 1)), C.CliqueFree 3 → G.IsContained Cᶜ) :
    Erdos1182.IsTriangleGood G := by
  let S := {b : ℕ | ∀ C : SimpleGraph (Fin b),
    (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ}
  have top : 2 * n - 1 ∈ S := by
    intro C
    by_cases h : C.CliqueFree 3
    · exact .inr (upper C h)
    exact .inl ((SimpleGraph.not_cliqueFree_iff_top_isContained 3).mp h)
  change sInf S = 2 * n - 1
  refine le_antisymm (Nat.sInf_le top) (le_of_not_gt ?_)
  intro low
  obtain ⟨C, free, missing⟩ := bipartite_obstruction G hn conn low
  have first : sInf S ∈ S := Nat.sInf_mem ⟨_, top⟩
  rcases first C with tri | embed
  · exact tri.not_cliqueFree free
  · exact missing embed

private lemma isContained_of_le_graph {n m : ℕ} {G : SimpleGraph (Fin n)}
    {C C' : SimpleGraph (Fin m)} (hle : C ≤ C') (h : G.IsContained C'ᶜ) :
    G.IsContained Cᶜ := by
  obtain ⟨f, hf⟩ := SimpleGraph.isContained_iff_exists_le_comap.mp h
  refine SimpleGraph.isContained_iff_exists_le_comap.mpr ⟨f, fun u v huv => ?_⟩
  have h' : C'ᶜ.Adj (f u) (f v) := hf huv
  change Cᶜ.Adj (f u) (f v)
  rw [SimpleGraph.compl_adj] at h' ⊢
  exact ⟨h'.1, fun had => h'.2 (hle had)⟩

private lemma exists_maximal_cliqueFree {m : ℕ} (C : SimpleGraph (Fin m))
    (hc : C.CliqueFree 3) :
    ∃ C' : SimpleGraph (Fin m), C ≤ C' ∧ C'.CliqueFree 3 ∧
      ∀ u v : Fin m, u ≠ v → ¬ C'.Adj u v → ∃ w : Fin m, C'.Adj u w ∧ C'.Adj v w := by
  let nonEdges : SimpleGraph (Fin m) → ℕ := fun H =>
    (Finset.univ.filter fun p : Fin m × Fin m => p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2).card
  have step : ∀ k : ℕ, ∀ H : SimpleGraph (Fin m), H.CliqueFree 3 → nonEdges H ≤ k →
      ∃ C' : SimpleGraph (Fin m), H ≤ C' ∧ C'.CliqueFree 3 ∧
        ∀ u v : Fin m, u ≠ v → ¬ C'.Adj u v → ∃ w : Fin m, C'.Adj u w ∧ C'.Adj v w := by
    intro k
    induction k with
    | zero =>
      intro H hH hk
      refine ⟨H, le_rfl, hH, fun u v huv hna => ?_⟩
      have h0 : nonEdges H = 0 := Nat.eq_zero_of_le_zero hk
      have hmem : (u, v) ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2) := by
        simp [huv, hna]
      have hpos : 0 < nonEdges H := Finset.card_pos.mpr ⟨(u, v), hmem⟩
      omega
    | succ k ih =>
      intro H hH hk
      by_cases hmax : ∀ u v : Fin m, u ≠ v → ¬ H.Adj u v → ∃ w : Fin m, H.Adj u w ∧ H.Adj v w
      · exact ⟨H, le_rfl, hH, hmax⟩
      · push Not at hmax
        obtain ⟨u, v, huv, hna, hnocommon⟩ := hmax
        let H' : SimpleGraph (Fin m) := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
        have hle : H ≤ H' := le_sup_left
        have hH'_adj : ∀ a b, H'.Adj a b ↔ H.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
          intro a b
          simp only [H', SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
          constructor
          · rintro (h | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨h1, h2⟩)
            · exact Or.inr (Or.inr ⟨h1, h2⟩)
          · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact Or.inl h
            · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
            · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩
        have hcf' : H'.CliqueFree 3 := by
          intro t ht
          rw [SimpleGraph.is3Clique_iff] at ht
          obtain ⟨a, b, c, hab, hbc, hca, _⟩ := ht
          rw [hH'_adj] at hab hbc hca
          have check : ∀ x y z : Fin m, H.Adj x y → H.Adj y z → H.Adj z x → False :=
            fun x y z h1 h2 h3 => hH _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, h3.symm, h2⟩)
          have hne_ab : a ≠ b := fun e => by subst e; exact H'.loopless.irrefl _ ((hH'_adj a a).mpr hab)
          have hne_ac : a ≠ c := fun e => by subst e; exact H'.loopless.irrefl _ ((hH'_adj a a).mpr hbc)
          have hne_bc : b ≠ c := fun e => by subst e; exact H'.loopless.irrefl _ ((hH'_adj b b).mpr hca)
          rcases hab with hab' | ⟨hau, hbv⟩ | ⟨hav, hbu⟩ <;>
          rcases hbc with hac' | ⟨hau', hcv⟩ | ⟨hav', hcu⟩ <;>
          rcases hca with hbc' | ⟨hbu', hcv'⟩ | ⟨hbv', hcu'⟩
          · exact check a b c hab' hbc' hac'.symm
          · exact hnocommon a (hbu' ▸ hab'.symm) (hcv' ▸ hac'.symm)
          · exact hnocommon a (hcu' ▸ hac'.symm) (hbv' ▸ hab'.symm)
          · exact hnocommon b (hau' ▸ hab') (hcv ▸ hbc'.symm)
          · exact hne_ab (hau'.trans hbu'.symm)
          · exact hne_ac (hau'.trans hcu'.symm)
          · exact hnocommon b (hcu ▸ hbc'.symm) (hav' ▸ hab')
          · exact hne_ac (hav'.trans hcv'.symm)
          · exact hne_ab (hav'.trans hbv'.symm)
          · exact hnocommon c (hau ▸ hac') (hbv ▸ hbc')
          · exact hne_ab (hau.trans hbu'.symm)
          · exact hne_ac (hau.trans hcu'.symm)
          · exact hne_bc (hbv.trans hcv.symm)
          · exact hne_ab (hau.trans hbu'.symm)
          · exact hne_bc (hbv.trans hcv.symm)
          · exact hne_ac (hau.trans hcu.symm)
          · exact hne_ab (hau.trans hbu'.symm)
          · exact hne_ac (hau.trans hcu.symm)
          · exact hnocommon c (hbu ▸ hbc') (hav ▸ hac')
          · exact hne_ac (hav.trans hcv'.symm)
          · exact hne_ab (hav.trans hbv'.symm)
          · exact hne_ac (hav.trans hcv.symm)
          · exact hne_ac (hav.trans hcv.symm)
          · exact hne_bc (hbu.trans hcu'.symm)
          · exact hne_bc (hbu.trans hcu.symm)
          · exact hne_bc (hbu.trans hcu.symm)
          · exact hne_bc (hbu.trans hcu.symm)
        have hlt : nonEdges H' < nonEdges H := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun p hp => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact ⟨hp.1, fun had => hp.2 (hle had)⟩
          · have hmem : (u, v) ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2) := by
              simp [huv, hna]
            rw [← heq] at hmem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            exact hmem.2 ((hH'_adj u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        obtain ⟨C', hle', hcfC', hmaxC'⟩ := ih H' hcf' (by omega)
        exact ⟨C', le_trans hle hle', hcfC', hmaxC'⟩
  exact step (nonEdges C) C hc le_rfl

end BrandtAES


namespace OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R3

open Filter SimpleGraph
open scoped Classical

/-- Dense Brandt-Thomassé minimum-degree band: (2n-1)/3 < δ(C) ≤ 2(2n-1)/5.
    By the generalized Andrásfai-Erdős-Sós odd-girth theorem, any such host automatically
    contains a 5-cycle while not being homomorphic to C5. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.Connected →
    G.edgeSet.ncard ≤ 2 * n + 1 →
    ∀ C : SimpleGraph (Fin (2 * n - 1)), C.CliqueFree 3 →
      (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
      ¬ Nonempty (C →g cycleGraph 5) →
      (cycleGraph 5).IsContained C →
      n < 50 * C.maxDegree → 50 * C.indepNum < 49 * n →
      2 * n - 1 < 3 * C.minDegree → 5 * C.minDegree ≤ 2 * (2 * n - 1) →
      G.IsContained Cᶜ

/-- Sparser 3-colorable triangle-free hosts: δ(C) ≤ (2n-1)/3 and C.Colorable 3,
    partitioning V(C) into three blue cliques of total size 2n-1. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.Connected →
    G.edgeSet.ncard ≤ 2 * n + 1 →
    ∀ C : SimpleGraph (Fin (2 * n - 1)), C.CliqueFree 3 →
      (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
      ¬ Nonempty (C →g cycleGraph 5) →
      n < 50 * C.maxDegree → 50 * C.indepNum < 49 * n →
      3 * C.minDegree ≤ 2 * n - 1 → C.Colorable 3 →
      (¬ (cycleGraph 5).IsContained C → 7 * C.minDegree ≤ 2 * (2 * n - 1)) →
      G.IsContained Cᶜ

/-- Sparser non-3-colorable triangle-free hosts: δ(C) ≤ (2n-1)/3 and χ(C) ≥ 4,
    with the C5-free Andrásfai-Erdős-Sós bound 7 * δ(C) ≤ 2(2n-1). -/
def H3 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.Connected →
    G.edgeSet.ncard ≤ 2 * n + 1 →
    ∀ C : SimpleGraph (Fin (2 * n - 1)), C.CliqueFree 3 →
      (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
      ¬ Nonempty (C →g cycleGraph 5) →
      n < 50 * C.maxDegree → 50 * C.indepNum < 49 * n →
      3 * C.minDegree ≤ 2 * n - 1 → ¬ C.Colorable 3 →
      (¬ (cycleGraph 5).IsContained C → 7 * C.minDegree ≤ 2 * (2 * n - 1)) →
      G.IsContained Cᶜ

theorem main : H1 → H2 → H3 →
    type_of% @Erdos1182.erdos_1182.variants.brandt_expects := by
  intro h1 h2 h3
  filter_upwards [h1, h2, h3, Erdos1182C5H1.proof_H1, eventually_ge_atTop 200000000] with
    n hn1 hn2 hn3 hc5 hn
  constructor
  · apply Nat.lt_of_succ_le
    apply Erdos1182.le_F
    · rw [Nat.choose_two_right]
      have h := Nat.mul_le_mul_left n (by omega : 5 ≤ n - 1)
      omega
    intro G conn edges
    apply BrandtAES.good_of_triangle_free G (by omega) conn
    intro C hc
    obtain ⟨C', hle, hc', hmax'⟩ := BrandtAES.exists_maximal_cliqueFree C hc
    suffices hC' : G.IsContained C'ᶜ from BrandtAES.isContained_of_le_graph hle hC'
    by_cases hsparse : 50 * C'.maxDegree ≤ n
    · exact BrandtSparse.embed (by omega) G conn edges C' hc' hsparse
    by_cases hlarge : 49 * n ≤ 50 * C'.indepNum
    · exact BrandtLarge.into_complement G edges C' hc' hlarge
    by_cases hhom : Nonempty (C' →g cycleGraph 5)
    · exact hc5 G conn edges C' hc' hhom
    have hnot2 : ¬ C'.Colorable 2 := by
      intro hcol2
      have hge := BrandtAES.indepNum_ge_of_colorable_two C' (by omega) hcol2
      omega
    have haes := BrandtAES.odd_girth_minDegree_bound C' hc' hnot2
    rw [Fintype.card_fin] at haes
    by_cases hdense : 2 * n - 1 < 3 * C'.minDegree
    · have hhas5 : (cycleGraph 5).IsContained C' := by
        by_contra hno5
        have h7 := haes.2 hno5
        omega
      exact hn1 G conn edges C' hc' hmax' hhom hhas5 (lt_of_not_ge hsparse)
        (lt_of_not_ge hlarge) hdense haes.1
    · by_cases hcol3 : C'.Colorable 3
      · exact hn2 G conn edges C' hc' hmax' hhom (lt_of_not_ge hsparse)
          (lt_of_not_ge hlarge) (le_of_not_gt hdense) hcol3 haes.2
      · exact hn3 G conn edges C' hc' hmax' hhom (lt_of_not_ge hsparse)
          (lt_of_not_ge hlarge) (le_of_not_gt hdense) hcol3 haes.2
  · obtain ⟨G, conn, edges, bad⟩ := BrandtUpper.graph_exists hn
    have cap : Erdos1182.F n ≤ 6 * n - 1 := by
      unfold Erdos1182.F
      apply csSup_le'
      rintro q ⟨_, good⟩
      by_contra! h
      exact bad (good G conn (edges.trans (by omega)))
    omega

end OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R3
