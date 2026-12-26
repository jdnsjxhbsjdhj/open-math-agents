import OMAReductions.R_minimax_regret_bandits_expert_advice_oblivious_adversary_R1_H2_R1
import Mathlib

-- Step minimax-regret-bandits-expert-advice-oblivious-adversary.R1.H2.R1.H2: hypothesis H2 of reduction minimax-regret-bandits-expert-advice-oblivious-adversary.R1.H2.R1 (the bound when (20 log K) ^ 10 <= (N / K) ^ 9)
-- Credit: @nlhoahiep

/-!
# Step `minimax-regret-bandits-expert-advice-oblivious-adversary.R1.H2.R1.H2`

Target (`reductions/minimax-regret-bandits-expert-advice-oblivious-adversary.R1.H2.R1.lean`): the lower bound
`c * √(T K log (N / K)) ≤ regret` for every learner, when `K ≥ 2`, `N ≥ 2 K`, `T ≥ K log (N / K)` and
`(20 log K) ^ 10 ≤ (N / K) ^ 9`. The constant is `c = 1 / 2000`.

The proof is the one of the step `R1.H1` (a potential-function induction on Ito's oblivious instance: `k = K / 2`
pairs of arms, `k` batches of `n = N / k` experts with fresh fair advice bits, the arm of a hidden expert biased by
`ε`, `ε ^ 2 = k log n / (13200 T)`). Only the bound on the tail threshold `q = 8 log (k + 1)` changes: here
`20 log K ≤ n ^ (9/10)`, so `q ≤ (2/5) n ^ (9/10)`, and the chi-square term of the potential is at most
`0.004 L n ^ (-0.09) ≤ 0.05` with `L = log n` (`arith3`).
-/

/-! Plumbing: the first round of a learner, and the recursion of `prob` and of the expected loss. -/

namespace OMA.Bandit
open OMA.S_minimax_regret_bandits_expert_advice_oblivious_adversary
open Finset

abbrev Learner (K N : ℕ) := List (Fin N → Fin K) → List (Fin K × Bool) → Fin K → ℝ

variable {K N : ℕ}

/-- The learner after a first round with advice `x` and observation `h0`. -/
def shift (π : Learner K N) (x : Fin N → Fin K) (h0 : Fin K × Bool) : Learner K N :=
  fun a h => π (x :: a) (h0 :: h)

lemma isLearner_shift {π : Learner K N} (hπ : IsLearner π) (x : Fin N → Fin K) (h0 : Fin K × Bool) :
    IsLearner (shift π x h0) := fun a h => hπ (x :: a) (h0 :: h)

lemma prob_succ (T : ℕ) (π : Learner K N) (e : ℕ → Fin N → Fin K) (ℓ : ℕ → Fin K → Bool)
    (I : Fin (T + 1) → Fin K) :
    prob π e ℓ I = π [e 0] [] (I 0) *
      prob (shift π (e 0) (I 0, ℓ 0 (I 0))) (fun s => e (s + 1)) (fun s => ℓ (s + 1))
        (fun t => I t.succ) := by
  simp only [prob]
  rw [Fin.prod_univ_succ]
  congr 1
  refine Finset.prod_congr rfl (fun t _ => ?_)
  simp only [shift]
  congr 1
  · rw [List.ofFn_succ]; rfl
  · show List.ofFn (n := t.val + 1) _ = _
    rw [List.ofFn_succ]; rfl

lemma sum_cons {α : Type*} [Fintype α] {T : ℕ} (f : (Fin (T + 1) → α) → ℝ) :
    ∑ I : Fin (T + 1) → α, f I = ∑ i : α, ∑ I : Fin T → α, f (Fin.cons i I) := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  rfl

lemma sum_prob (T : ℕ) : ∀ (π : Learner K N), IsLearner π → ∀ (e : ℕ → Fin N → Fin K)
    (ℓ : ℕ → Fin K → Bool), ∑ I : Fin T → Fin K, prob π e ℓ I = 1 := by
  induction T with
  | zero => intro π _ e ℓ; simp [prob]
  | succ T ih =>
    intro π hπ e ℓ
    rw [sum_cons]
    simp only [prob_succ, Fin.cons_zero, Fin.cons_succ, ← mul_sum]
    simp only [ih _ (isLearner_shift hπ _ _), mul_one]
    exact (hπ _ _).2

/-- The expected loss of the learner on a fixed instance. -/
noncomputable def expLoss (T : ℕ) (π : Learner K N) (e : ℕ → Fin N → Fin K) (ℓ : ℕ → Fin K → Bool) :
    ℝ :=
  ∑ I : Fin T → Fin K, prob π e ℓ I * ∑ t : Fin T, lossVal (ℓ t.val (I t))

lemma regret_eq (T : ℕ) (π : Learner K N) (e : ℕ → Fin N → Fin K) (ℓ : ℕ → Fin K → Bool) :
    regret K N T π e ℓ = expLoss T π e ℓ - ⨅ j : Fin N, ∑ t : Fin T, lossVal (ℓ t.val (e t.val j)) :=
  rfl

lemma expLoss_succ (T : ℕ) (π : Learner K N) (hπ : IsLearner π) (e : ℕ → Fin N → Fin K)
    (ℓ : ℕ → Fin K → Bool) :
    expLoss (T + 1) π e ℓ = ∑ i : Fin K, π [e 0] [] i * (lossVal (ℓ 0 i) +
      expLoss T (shift π (e 0) (i, ℓ 0 i)) (fun s => e (s + 1)) (fun s => ℓ (s + 1))) := by
  simp only [expLoss]
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [prob_succ, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
  have hs' : ∑ x : Fin T → Fin K, prob (shift π (e 0) (i, ℓ 0 i)) (fun s => e (s + 1))
      (fun s => ℓ (s + 1)) (fun t => x t) = 1 := sum_prob T _ (isLearner_shift hπ _ _) _ _
  simp only [mul_add, sum_add_distrib]
  congr 1
  · rw [← sum_mul, ← mul_sum, hs']; ring
  · rw [mul_sum]; exact sum_congr rfl fun x _ => by ring

lemma sum_lossVal_le (T : ℕ) (π : Learner K N) (e : ℕ → Fin N → Fin K)
    (ℓ : ℕ → Fin K → Bool) (j : Fin N) :
    regret K N T π e ℓ ≥ expLoss T π e ℓ - ∑ t : Fin T, lossVal (ℓ t.val (e t.val j)) := by
  rw [regret_eq]
  have : (⨅ j : Fin N, ∑ t : Fin T, lossVal (ℓ t.val (e t.val j))) ≤
      ∑ t : Fin T, lossVal (ℓ t.val (e t.val j)) :=
    ciInf_le (Finite.bddBelow_range _) j
  linarith

end OMA.Bandit

/-! The random instance: `k` batches of `n` experts, two arms per batch, fresh fair advice in every round,
and in world `(u, v)` the arm advised by expert `(u, v)` is correct with probability `1/2 + ε`. -/

namespace OMA.Bandit
open OMA.S_minimax_regret_bandits_expert_advice_oblivious_adversary
open Finset

/-- The sizes of the instance. -/
structure Cfg (K N : ℕ) where
  k : ℕ
  n : ℕ
  hk : 0 < k
  hK : k * 2 ≤ K
  hN : k * n ≤ N

variable {K N : ℕ} (C : Cfg K N)

/-- Advice bits of one round: expert `(u, v)` advises arm `(u, a u v)`. -/
abbrev Adv := Fin C.k → Fin C.n → Bool
/-- Correct bits of one round: arm `(u, y u)` has loss `0`, arm `(u, !y u)` loss `1`. -/
abbrev Cor := Fin C.k → Bool
abbrev Rd := Adv C × Cor C

def arm (u : Fin C.k) (β : Bool) : Fin K :=
  Fin.castLE C.hK (finProdFinEquiv (u, if β then (1 : Fin 2) else 0))

def expert (u : Fin C.k) (v : Fin C.n) : Fin N := Fin.castLE C.hN (finProdFinEquiv (u, v))

def adv (a : Adv C) (j : Fin N) : Fin K :=
  if h : j.val < C.k * C.n then
    arm C (finProdFinEquiv.symm ⟨j.val, h⟩).1 (a (finProdFinEquiv.symm ⟨j.val, h⟩).1
      (finProdFinEquiv.symm ⟨j.val, h⟩).2)
  else arm C ⟨0, C.hk⟩ false

/-- The batch arm `i` is, if any. -/
def dec (i : Fin K) : Option (Fin C.k × Bool) :=
  if h : i.val < C.k * 2 then
    some ((finProdFinEquiv.symm ⟨i.val, h⟩).1, decide ((finProdFinEquiv.symm ⟨i.val, h⟩).2 = 1))
  else none

def loss (y : Cor C) (i : Fin K) : Bool :=
  match dec C i with
  | some p => xor p.2 (y p.1)
  | none => true

variable {C}

lemma dec_arm (u : Fin C.k) (β : Bool) : dec C (arm C u β) = some (u, β) := by
  have h : (arm C u β).val < C.k * 2 := (finProdFinEquiv (u, if β then (1 : Fin 2) else 0)).isLt
  have e : (⟨(arm C u β).val, h⟩ : Fin (C.k * 2)) = finProdFinEquiv (u, if β then (1 : Fin 2) else 0) :=
    Fin.ext rfl
  simp only [dec, dif_pos h, e, Equiv.symm_apply_apply]
  cases β <;> rfl

lemma eq_arm_of_dec {i : Fin K} {p : Fin C.k × Bool} (h : dec C i = some p) : i = arm C p.1 p.2 := by
  unfold dec at h
  split_ifs at h with hi
  cases h
  apply Fin.ext
  simp only [arm, Fin.val_castLE]
  have : finProdFinEquiv (finProdFinEquiv.symm (⟨i.val, hi⟩ : Fin (C.k * 2))) = ⟨i.val, hi⟩ :=
    Equiv.apply_symm_apply _ _
  set q := finProdFinEquiv.symm (⟨i.val, hi⟩ : Fin (C.k * 2))
  have hq : (if decide (q.2 = 1) = true then (1 : Fin 2) else 0) = q.2 := by
    rcases q with ⟨q1, q2⟩
    fin_cases q2 <;> rfl
  rw [hq]
  exact (congrArg Fin.val this).symm

lemma loss_arm (y : Cor C) (u : Fin C.k) (β : Bool) : loss C y (arm C u β) = xor β (y u) := by
  simp [loss, dec_arm]

lemma loss_none (y : Cor C) {i : Fin K} (h : dec C i = none) : loss C y i = true := by
  simp [loss, h]

lemma adv_expert (a : Adv C) (u : Fin C.k) (v : Fin C.n) : adv C a (expert C u v) = arm C u (a u v) := by
  have h : (expert C u v).val < C.k * C.n := (finProdFinEquiv (u, v)).isLt
  have e : (⟨(expert C u v).val, h⟩ : Fin (C.k * C.n)) = finProdFinEquiv (u, v) := Fin.ext rfl
  simp only [adv, dif_pos h, e, Equiv.symm_apply_apply]

/-- The advice sequence of an instance `ω` (extended by a fixed advice after round `T`). -/
def eω {T : ℕ} (ω : Fin T → Rd C) (t : ℕ) : Fin N → Fin K :=
  if h : t < T then adv C (ω ⟨t, h⟩).1 else adv C (fun _ _ => false)

def ℓω {T : ℕ} (ω : Fin T → Rd C) (t : ℕ) : Fin K → Bool :=
  if h : t < T then loss C (ω ⟨t, h⟩).2 else fun _ => false

lemma eω_cons_zero {T : ℕ} (x : Rd C) (ω : Fin T → Rd C) : eω (Fin.cons x ω : Fin (T + 1) → Rd C) 0 = adv C x.1 := by
  simp [eω]

lemma ℓω_cons_zero {T : ℕ} (x : Rd C) (ω : Fin T → Rd C) : ℓω (Fin.cons x ω : Fin (T + 1) → Rd C) 0 = loss C x.2 := by
  simp [ℓω]

lemma eω_cons_succ {T : ℕ} (x : Rd C) (ω : Fin T → Rd C) :
    (fun s => eω (Fin.cons x ω : Fin (T + 1) → Rd C) (s + 1)) = eω ω := by
  funext s
  by_cases h : s < T
  · have h' : s + 1 < T + 1 := by omega
    simp only [eω, dif_pos h, dif_pos h']
    rfl
  · have h' : ¬ s + 1 < T + 1 := by omega
    simp only [eω, dif_neg h, dif_neg h']

lemma ℓω_cons_succ {T : ℕ} (x : Rd C) (ω : Fin T → Rd C) :
    (fun s => ℓω (Fin.cons x ω : Fin (T + 1) → Rd C) (s + 1)) = ℓω ω := by
  funext s
  by_cases h : s < T
  · have h' : s + 1 < T + 1 := by omega
    simp only [ℓω, dif_pos h, dif_pos h']
    rfl
  · have h' : ¬ s + 1 < T + 1 := by omega
    simp only [ℓω, dif_neg h, dif_neg h']

lemma eω_cons_succ' {T : ℕ} (x : Rd C) (ω : Fin T → Rd C) (s : ℕ) :
    eω (Fin.cons x ω : Fin (T + 1) → Rd C) (s + 1) = eω ω s := congrFun (eω_cons_succ x ω) s

lemma ℓω_cons_succ' {T : ℕ} (x : Rd C) (ω : Fin T → Rd C) (s : ℕ) :
    ℓω (Fin.cons x ω : Fin (T + 1) → Rd C) (s + 1) = ℓω ω s := congrFun (ℓω_cons_succ x ω) s

lemma alg_mix {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ℝ) (P : κ → ℝ) (hP : ∑ ω, P ω = 1)
    (p : ι → ℝ) (A : ι → ℝ) (B : ι → κ → ℝ) :
    ∑ ω, (w * P ω) * ∑ i, p i * (A i + B i ω) = w * ∑ i, p i * (A i + ∑ ω, P ω * B i ω) := by
  have h1 : ∀ ω, (w * P ω) * ∑ i, p i * (A i + B i ω) =
      ∑ i, w * p i * (P ω * A i + P ω * B i ω) := fun ω => by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  simp only [h1]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, sum_add_distrib, ← sum_mul, hP]
  ring

/-! Weights -/

def sgn (b : Bool) : ℝ := if b then 1 else -1

variable (C)

/-- The uniform weight of one round of advice and correct bits. -/
noncomputable def U (_x : Rd C) : ℝ :=
  (∏ _u : Fin C.k, ((1 : ℝ) / 2) ^ C.n) * ∏ _u : Fin C.k, (1 : ℝ) / 2

/-- The weight of one round in world `(u, v)`. -/
noncomputable def W (ε : ℝ) (u : Fin C.k) (v : Fin C.n) (x : Rd C) : ℝ :=
  U C x * (1 + 2 * ε * sgn (decide (x.2 u = x.1 u v)))

/-- Expected loss of the learner minus the loss of expert `(u, v)`, averaged over world `(u, v)`. -/
noncomputable def Val (ε : ℝ) (T : ℕ) (π : Learner K N) (u : Fin C.k) (v : Fin C.n) : ℝ :=
  ∑ ω : Fin T → Rd C, (∏ t, W C ε u v (ω t)) *
    (expLoss T π (eω ω) (ℓω ω) - ∑ t : Fin T, lossVal (ℓω ω t.val (eω ω t.val (expert C u v))))

variable {C}

lemma Val_succ (ε : ℝ) (T : ℕ) (π : Learner K N) (hπ : IsLearner π) (u : Fin C.k) (v : Fin C.n)
    (hsum : ∑ ω : Fin T → Rd C, ∏ t, W C ε u v (ω t) = 1) :
    Val C ε (T + 1) π u v = ∑ x : Rd C, W C ε u v x * ∑ i : Fin K, π [adv C x.1] [] i *
      (lossVal (loss C x.2 i) - lossVal (loss C x.2 (adv C x.1 (expert C u v))) +
        Val C ε T (shift π (adv C x.1) (i, loss C x.2 i)) u v) := by
  unfold Val
  rw [sum_cons]
  refine sum_congr rfl (fun x _ => ?_)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ, Fin.val_zero,
    Fin.val_succ, expLoss_succ T π hπ, eω_cons_zero, ℓω_cons_zero, eω_cons_succ', ℓω_cons_succ']
  have hπ1 : ∑ i : Fin K, π [adv C x.1] [] i = 1 := (hπ _ _).2
  have key : ∀ ω : Fin T → Rd C,
      (∑ i : Fin K, π [adv C x.1] [] i * (lossVal (loss C x.2 i) +
          expLoss T (shift π (adv C x.1) (i, loss C x.2 i)) (eω ω) (ℓω ω))) -
        (lossVal (loss C x.2 (adv C x.1 (expert C u v))) +
          ∑ t : Fin T, lossVal (ℓω ω t.val (eω ω t.val (expert C u v)))) =
      ∑ i : Fin K, π [adv C x.1] [] i * ((lossVal (loss C x.2 i) -
          lossVal (loss C x.2 (adv C x.1 (expert C u v)))) +
        (expLoss T (shift π (adv C x.1) (i, loss C x.2 i)) (eω ω) (ℓω ω) -
          ∑ t : Fin T, lossVal (ℓω ω t.val (eω ω t.val (expert C u v))))) := by
    intro ω
    conv_lhs => rw [← one_mul (lossVal _ + _), ← hπ1, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [key]
  rw [alg_mix _ _ hsum]

end OMA.Bandit

/-! Marginals of product weights, and the change of measure: the world-averaged value `Φ` after one round. -/

namespace OMA.Bandit
open OMA.S_minimax_regret_bandits_expert_advice_oblivious_adversary
open Finset

section marginals
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

lemma sum_prod_one (p : α → ℝ) (hp : ∑ c, p c = 1) : ∑ y : ι → α, ∏ i, p (y i) = 1 := by
  rw [← Fintype.prod_sum]; simp [hp]

lemma sum_eval (p : α → ℝ) (hp : ∑ c, p c = 1) (u : ι) (f : α → ℝ) :
    ∑ y : ι → α, (∏ i, p (y i)) * f (y u) = ∑ c, p c * f c := by
  have h : ∀ y : ι → α, (∏ i, p (y i)) * f (y u) = ∏ i, (p (y i) * if i = u then f (y i) else 1) := by
    intro y; rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  simp only [h]
  rw [← Fintype.prod_sum (fun i c => p c * if i = u then f c else 1), Fintype.prod_eq_single u]
  · simp
  · intro i hi; simp [hi, hp]

lemma sum_eval2 (p : α → ℝ) (hp : ∑ c, p c = 1) (u u' : ι) (huu : u ≠ u') (f g : α → ℝ) :
    ∑ y : ι → α, (∏ i, p (y i)) * (f (y u) * g (y u')) = (∑ c, p c * f c) * ∑ c, p c * g c := by
  have h : ∀ y : ι → α, (∏ i, p (y i)) * (f (y u) * g (y u')) =
      ∏ i, (p (y i) * ((if i = u then f (y i) else 1) * if i = u' then g (y i) else 1)) := by
    intro y; rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fintype.prod_ite_eq',
      Fintype.prod_ite_eq']
  simp only [h]
  rw [← Fintype.prod_sum (fun i c => p c * ((if i = u then f c else 1) * if i = u' then g c else 1)),
    ← Finset.mul_prod_erase univ _ (mem_univ u),
    ← Finset.mul_prod_erase (univ.erase u) _ (mem_erase.2 ⟨huu.symm, mem_univ u'⟩), Finset.prod_eq_one]
  · simp [huu, huu.symm]
  · intro i hi
    simp only [mem_erase, mem_univ, and_true] at hi
    simp [hi.1, hi.2, hp]

end marginals

lemma half_sum : ∑ _c : Bool, (1 : ℝ) / 2 = 1 := by norm_num

lemma pA_sum (n : ℕ) : ∑ _s : Fin n → Bool, ((1 : ℝ) / 2) ^ n = 1 := by
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast; rw [← mul_pow]; norm_num

lemma sumY1 {k : ℕ} (u : Fin k) (f : Bool → ℝ) :
    ∑ y : Fin k → Bool, (∏ _i : Fin k, (1 : ℝ) / 2) * f (y u) = (1 / 2) * (f false + f true) := by
  rw [sum_eval (fun _ : Bool => (1 : ℝ) / 2) half_sum u f, Fintype.sum_bool]; ring

lemma sumY2 {k : ℕ} (u u' : Fin k) (h : u ≠ u') (f g : Bool → ℝ) :
    ∑ y : Fin k → Bool, (∏ _i : Fin k, (1 : ℝ) / 2) * (f (y u) * g (y u')) =
      ((1 / 2) * (f false + f true)) * ((1 / 2) * (g false + g true)) := by
  rw [sum_eval2 (fun _ : Bool => (1 : ℝ) / 2) half_sum u u' h f g, Fintype.sum_bool, Fintype.sum_bool]
  ring

lemma sumA1 {k n : ℕ} (u : Fin k) (f : (Fin n → Bool) → ℝ) :
    ∑ a : Fin k → Fin n → Bool, (∏ _i : Fin k, ((1 : ℝ) / 2) ^ n) * f (a u) =
      ∑ s : Fin n → Bool, ((1 : ℝ) / 2) ^ n * f s :=
  sum_eval (fun _ => ((1 : ℝ) / 2) ^ n) (pA_sum n) u f

lemma sumA0 {k n : ℕ} : ∑ _a : Fin k → Fin n → Bool, ∏ _i : Fin k, ((1 : ℝ) / 2) ^ n = 1 :=
  sum_prod_one (fun _ => ((1 : ℝ) / 2) ^ n) (pA_sum n)

variable {K N : ℕ} {C : Cfg K N}

lemma sgn_sum (c : Bool) (ε : ℝ) :
    (1 / 2 : ℝ) * ((1 + 2 * ε * sgn (decide (false = c))) + (1 + 2 * ε * sgn (decide (true = c)))) = 1 := by
  cases c <;> simp [sgn] <;> ring

lemma sum_W (ε : ℝ) (u : Fin C.k) (v : Fin C.n) : ∑ x : Rd C, W C ε u v x = 1 := by
  rw [Fintype.sum_prod_type]
  have : ∀ a : Adv C, ∑ y : Cor C, W C ε u v (a, y) = ∏ _u : Fin C.k, ((1 : ℝ) / 2) ^ C.n :=
    fun a => by
      simp only [W, U, mul_assoc (∏ _u : Fin C.k, ((1 : ℝ) / 2) ^ C.n)]
      rw [← mul_sum, sumY1 u (fun b => 1 + 2 * ε * sgn (decide (b = a u v))), sgn_sum, mul_one]
  simp only [this]
  exact sumA0

lemma sum_prod_W (ε : ℝ) (u : Fin C.k) (v : Fin C.n) (T : ℕ) :
    ∑ ω : Fin T → Rd C, ∏ t, W C ε u v (ω t) = 1 := by
  rw [← Fintype.prod_sum]; simp [sum_W]

variable (C)

noncomputable def Φ (ε : ℝ) (T : ℕ) (π : Learner K N) (w : Fin C.k → Fin C.n → ℝ) : ℝ :=
  ∑ u, ∑ v, w u v * Val C ε T π u v

/-- Total weight of the worlds whose special expert agrees with the arm played. -/
noncomputable def bad (w : Fin C.k → Fin C.n → ℝ) (a : Adv C) (i : Fin K) : ℝ :=
  ∑ u, ∑ v, w u v * (if i = arm C u (a u v) then 1 else 0)

/-- Bayes update of the world weights after batch `u'` was played and its correct bit was `b`. -/
noncomputable def upd (ε : ℝ) (w : Fin C.k → Fin C.n → ℝ) (a : Adv C) (u' : Fin C.k) (b : Bool) :
    Fin C.k → Fin C.n → ℝ :=
  fun u v => if u = u' then w u v * (1 + 2 * ε * sgn (decide (b = a u v))) else w u v

noncomputable def next (ε : ℝ) (T : ℕ) (π : Learner K N) (w : Fin C.k → Fin C.n → ℝ) (a : Adv C)
    (i : Fin K) : ℝ :=
  match dec C i with
  | some p => (1 / 2) * ∑ b : Bool, Φ C ε T (shift π (adv C a) (i, xor p.2 b)) (upd C ε w a p.1 b)
  | none => Φ C ε T (shift π (adv C a) (i, true)) w

variable {C}

lemma arm_inj {u u' : Fin C.k} {β β' : Bool} (h : arm C u β = arm C u' β') : u = u' ∧ β = β' := by
  have := congrArg (dec C) h
  rw [dec_arm, dec_arm] at this
  simpa using this

lemma dec_none_ne {i : Fin K} (h : dec C i = none) (u : Fin C.k) (β : Bool) : i ≠ arm C u β := by
  rintro rfl; rw [dec_arm] at h; cases h

/-- The expected instantaneous regret against expert `(u, v)` in world `(u, v)` is at least `ε` unless the
arm played is the one this expert advises. -/
lemma inst_regret (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) (a : Adv C) (i : Fin K) (u : Fin C.k)
    (v : Fin C.n) :
    ∑ y : Cor C, (∏ _u : Fin C.k, (1 : ℝ) / 2) * ((1 + 2 * ε * sgn (decide (y u = a u v))) *
      (lossVal (loss C y i) - lossVal (loss C y (adv C a (expert C u v))))) ≥
      ε * (1 - if i = arm C u (a u v) then 1 else 0) := by
  simp only [adv_expert, loss_arm]
  rcases hd : dec C i with _ | ⟨u', β⟩
  · simp only [loss_none _ hd, if_neg (dec_none_ne hd u (a u v))]
    rw [sumY1 u (fun b => (1 + 2 * ε * sgn (decide (b = a u v))) *
      (lossVal true - lossVal (xor (a u v) b)))]
    cases a u v <;> simp [sgn, lossVal] <;> linarith
  · have hi := eq_arm_of_dec hd
    simp only at hi
    subst hi
    simp only [loss_arm]
    by_cases hu : u' = u
    · subst hu
      rw [sumY1 u' (fun b => (1 + 2 * ε * sgn (decide (b = a u' v))) *
        (lossVal (xor β b) - lossVal (xor (a u' v) b)))]
      by_cases hb : β = a u' v
      · rw [if_pos (by rw [hb])]; rw [← hb]; simp
      · rw [if_neg (fun h => hb (arm_inj h).2)]
        cases hc : a u' v <;> cases β <;> simp_all [sgn, lossVal] <;> linarith
    · rw [if_neg (fun h => hu (arm_inj h).1)]
      have e1 : ∀ y : Cor C, (∏ _u : Fin C.k, (1 : ℝ) / 2) * ((1 + 2 * ε * sgn (decide (y u = a u v))) *
          (lossVal (xor β (y u')) - lossVal (xor (a u v) (y u)))) =
          (∏ _u : Fin C.k, (1 : ℝ) / 2) * ((1 + 2 * ε * sgn (decide (y u = a u v))) *
            lossVal (xor β (y u'))) -
          (∏ _u : Fin C.k, (1 : ℝ) / 2) * ((1 + 2 * ε * sgn (decide (y u = a u v))) *
            lossVal (xor (a u v) (y u))) := fun y => by ring
      simp only [e1, sum_sub_distrib]
      rw [sumY2 u u' (Ne.symm hu) (fun b => 1 + 2 * ε * sgn (decide (b = a u v)))
        (fun b => lossVal (xor β b)),
        sumY1 u (fun b => (1 + 2 * ε * sgn (decide (b = a u v))) * lossVal (xor (a u v) b)),
        sgn_sum]
      cases a u v <;> cases β <;> simp [sgn, lossVal] <;> linarith

/-- The value part: averaging over the correct bits turns the world weights into their Bayes update. -/
lemma value_part (ε : ℝ) (T : ℕ) (π : Learner K N) (w : Fin C.k → Fin C.n → ℝ) (a : Adv C)
    (i : Fin K) :
    ∑ u, ∑ v, w u v * ∑ y : Cor C, (∏ _u : Fin C.k, (1 : ℝ) / 2) *
      ((1 + 2 * ε * sgn (decide (y u = a u v))) *
        Val C ε T (shift π (adv C a) (i, loss C y i)) u v) = next C ε T π w a i := by
  rcases hd : dec C i with _ | ⟨u', β⟩
  · simp only [next, hd, loss_none _ hd, Φ]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [sumY1 u (fun b => (1 + 2 * ε * sgn (decide (b = a u v))) *
      Val C ε T (shift π (adv C a) (i, true)) u v)]
    linear_combination (w u v * Val C ε T (shift π (adv C a) (i, true)) u v) * sgn_sum (a u v) ε
  · have hi := eq_arm_of_dec hd
    simp only at hi
    subst hi
    simp only [next, dec_arm, loss_arm, Φ, upd]
    rw [Fintype.sum_bool, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    by_cases hu : u = u'
    · subst hu
      rw [sumY1 u (fun b => (1 + 2 * ε * sgn (decide (b = a u v))) *
        Val C ε T (shift π (adv C a) (arm C u β, xor β b)) u v)]
      rw [if_pos rfl, if_pos rfl]
      ring
    · rw [sumY2 u u' hu (fun b => 1 + 2 * ε * sgn (decide (b = a u v)))
        (fun b => Val C ε T (shift π (adv C a) (arm C u' β, xor β b)) u v), sgn_sum]
      simp only [if_neg hu]
      ring

/-- One round of the change of measure. -/
theorem Φ_succ_ge (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) (T : ℕ) (π : Learner K N) (hπ : IsLearner π)
    (w : Fin C.k → Fin C.n → ℝ) (hw : ∀ u v, 0 ≤ w u v) :
    Φ C ε (T + 1) π w ≥ ∑ a : Adv C, (∏ _u : Fin C.k, ((1 : ℝ) / 2) ^ C.n) *
      ∑ i : Fin K, π [adv C a] [] i *
        (ε * ((∑ u, ∑ v, w u v) - bad C w a i) + next C ε T π w a i) := by
  have e1 : Φ C ε (T + 1) π w = ∑ a : Adv C, (∏ _u : Fin C.k, ((1 : ℝ) / 2) ^ C.n) *
      ∑ i : Fin K, π [adv C a] [] i *
        ∑ u, ∑ v, w u v * ∑ y : Cor C, (∏ _u : Fin C.k, (1 : ℝ) / 2) *
          ((1 + 2 * ε * sgn (decide (y u = a u v))) *
            (lossVal (loss C y i) - lossVal (loss C y (adv C a (expert C u v))) +
              Val C ε T (shift π (adv C a) (i, loss C y i)) u v)) := by
    simp only [Φ, Val_succ ε T π hπ _ _ (sum_prod_W ε _ _ T), Fintype.sum_prod_type, W, U, mul_sum]
    conv_lhs => enter [2, u]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, a, 2, u, 2, v]; rw [Finset.sum_comm]
    conv_lhs => enter [2, a, 2, u]; rw [Finset.sum_comm]
    conv_lhs => enter [2, a]; rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_congr rfl fun u _ =>
      sum_congr rfl fun v _ => sum_congr rfl fun y _ => ?_
    ring
  rw [e1]
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ?_ ((hπ _ _).1 i)) (prod_nonneg fun _ _ => by positivity)
  have split : ∀ u v, w u v * ∑ y : Cor C, (∏ _u : Fin C.k, (1 : ℝ) / 2) *
      ((1 + 2 * ε * sgn (decide (y u = a u v))) *
        (lossVal (loss C y i) - lossVal (loss C y (adv C a (expert C u v))) +
          Val C ε T (shift π (adv C a) (i, loss C y i)) u v)) =
      w u v * ∑ y : Cor C, (∏ _u : Fin C.k, (1 : ℝ) / 2) * ((1 + 2 * ε * sgn (decide (y u = a u v))) *
        (lossVal (loss C y i) - lossVal (loss C y (adv C a (expert C u v))))) +
      w u v * ∑ y : Cor C, (∏ _u : Fin C.k, (1 : ℝ) / 2) *
        ((1 + 2 * ε * sgn (decide (y u = a u v))) * Val C ε T (shift π (adv C a) (i, loss C y i)) u v) := by
    intro u v; rw [← mul_add, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun y _ => by ring)
  simp only [split, sum_add_distrib, value_part]
  have hr : ∑ u, ∑ v, w u v * (ε * (1 - if i = arm C u (a u v) then 1 else 0)) ≤
      ∑ u, ∑ v, w u v * ∑ y : Cor C, (∏ _u : Fin C.k, (1 : ℝ) / 2) *
        ((1 + 2 * ε * sgn (decide (y u = a u v))) *
          (lossVal (loss C y i) - lossVal (loss C y (adv C a (expert C u v))))) :=
    sum_le_sum fun u _ => sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (inst_regret ε hε hε' a i u v) (hw u v)
  have hb : ∑ u, ∑ v, w u v * (ε * (1 - if i = arm C u (a u v) then 1 else 0)) =
      ε * ((∑ u, ∑ v, w u v) - bad C w a i) := by
    simp only [bad, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  linarith

end OMA.Bandit

/-! Averages over the fresh advice of one batch: the second moment of `Z = ∑ r v * sgn (s v)` and its tail. -/

namespace OMA.Bandit
open Finset Real

/-- The signed advice sum of one batch. -/
noncomputable def Zs {n : ℕ} (r : Fin n → ℝ) (s : Fin n → Bool) : ℝ := ∑ v, r v * sgn (s v)

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

lemma half_sgn_sum : ∑ c : Bool, (1 : ℝ) / 2 * sgn c = 0 := by simp [sgn]

lemma prod_half (n : ℕ) : (∏ _i : Fin n, (1 : ℝ) / 2) = ((1 : ℝ) / 2) ^ n := by simp

lemma avg_Z_sq {n : ℕ} (r : Fin n → ℝ) :
    ∑ s : Fin n → Bool, ((1 : ℝ) / 2) ^ n * Zs r s ^ 2 = ∑ v, r v ^ 2 := by
  have h1 : ∀ s : Fin n → Bool, ((1 : ℝ) / 2) ^ n * Zs r s ^ 2 =
      ∑ v, ∑ v', r v * r v' * ((∏ _i : Fin n, (1 : ℝ) / 2) * (sgn (s v) * sgn (s v'))) := by
    intro s
    rw [prod_half, Zs, sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun v _ => by rw [mul_sum]; exact sum_congr rfl fun v' _ => by ring
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm, ← Finset.add_sum_erase _ _ (mem_univ v)]
  have hv : ∑ s : Fin n → Bool, r v * r v * ((∏ _i : Fin n, (1 : ℝ) / 2) * (sgn (s v) * sgn (s v))) =
      r v ^ 2 := by
    simp only [sgn_sq, mul_one, ← mul_sum]
    rw [sum_prod_one (fun _ : Bool => (1 : ℝ) / 2) half_sum]; ring
  have hv' : ∀ v' ∈ univ.erase v, ∑ s : Fin n → Bool,
      r v * r v' * ((∏ _i : Fin n, (1 : ℝ) / 2) * (sgn (s v) * sgn (s v'))) = 0 := by
    intro v' hv'
    rw [← mul_sum, sum_eval2 (fun _ : Bool => (1 : ℝ) / 2) half_sum v v'
      (Ne.symm (mem_erase.1 hv').1) sgn sgn, half_sgn_sum]
    ring
  rw [hv, sum_eq_zero hv', add_zero]

lemma avg_exp {n : ℕ} (r : Fin n → ℝ) (μ : ℝ) :
    ∑ s : Fin n → Bool, ((1 : ℝ) / 2) ^ n * exp (μ * Zs r s) ≤ exp (μ ^ 2 * (∑ v, r v ^ 2) / 2) := by
  have h1 : ∀ s : Fin n → Bool, ((1 : ℝ) / 2) ^ n * exp (μ * Zs r s) =
      ∏ v, ((1 : ℝ) / 2 * exp (μ * r v * sgn (s v))) := by
    intro s
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Zs, mul_sum, exp_sum]
    congr 1; exact prod_congr rfl fun v _ => by ring_nf
  simp only [h1]
  rw [← Fintype.prod_sum (fun v c => (1 : ℝ) / 2 * exp (μ * r v * sgn c))]
  have h2 : ∀ v, ∑ c : Bool, (1 : ℝ) / 2 * exp (μ * r v * sgn c) = cosh (μ * r v) := by
    intro v; rw [Fintype.sum_bool, cosh_eq]; simp [sgn]; ring
  simp only [h2]
  calc ∏ v, cosh (μ * r v) ≤ ∏ v, exp ((μ * r v) ^ 2 / 2) :=
        prod_le_prod (fun v _ => (cosh_pos _).le) fun v _ => cosh_le_exp_half_sq _
    _ = exp (μ ^ 2 * (∑ v, r v ^ 2) / 2) := by
        rw [← exp_sum]; congr 1; rw [mul_sum, sum_div]; exact sum_congr rfl fun v _ => by ring

/-- `y² ≤ 8 exp (y / 2)` for `y ≥ 0`. -/
lemma sq_le_exp (y : ℝ) (hy : 0 ≤ y) : y ^ 2 ≤ 8 * exp (y / 2) := by
  have := quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ y / 2)
  nlinarith

lemma tail_pointwise (q S z : ℝ) (hq : 0 < q) (hS : 0 < S) :
    (if q * S < z ^ 2 then z ^ 2 else 0) ≤
      32 * S / q * exp (-(q / 4)) * (exp (sqrt (q / (4 * S)) * z) + exp (-(sqrt (q / (4 * S)) * z))) := by
  set μ := sqrt (q / (4 * S)) with hμ
  have hμ0 : 0 ≤ μ := sqrt_nonneg _
  have hμ2 : μ ^ 2 = q / (4 * S) := sq_sqrt (by positivity)
  have hpos : 0 ≤ 32 * S / q * exp (-(q / 4)) * (exp (μ * z) + exp (-(μ * z))) := by positivity
  split_ifs with h
  · set y := μ * |z| with hy
    have hy0 : 0 ≤ y := mul_nonneg hμ0 (abs_nonneg z)
    have hy2 : y ^ 2 = q / (4 * S) * z ^ 2 := by rw [hy, mul_pow, sq_abs, hμ2]
    have hyq : q / 2 < y := by
      have : (q / 2) ^ 2 < y ^ 2 := by
        rw [hy2]
        have : q / (4 * S) * z ^ 2 > q / (4 * S) * (q * S) := mul_lt_mul_of_pos_left h (by positivity)
        calc (q / 2) ^ 2 = q / (4 * S) * (q * S) := by field_simp; ring
          _ < q / (4 * S) * z ^ 2 := this
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul hc hc hy0 (by linarith : (0 : ℝ) ≤ q / 2)]
    have hz2 : z ^ 2 = 4 * S / q * y ^ 2 := by rw [hy2]; field_simp
    have hexp : exp y ≤ exp (μ * z) + exp (-(μ * z)) := by
      rcases le_total 0 z with hz | hz
      · rw [hy, abs_of_nonneg hz]; linarith [exp_pos (-(μ * z))]
      · rw [hy, abs_of_nonpos hz, mul_neg]; linarith [exp_pos (μ * z)]
    have hsplit : exp (y / 2) = exp y * exp (-(y / 2)) := by rw [← exp_add]; ring_nf
    have hdec : exp (-(y / 2)) ≤ exp (-(q / 4)) := exp_le_exp.2 (by linarith)
    calc z ^ 2 = 4 * S / q * y ^ 2 := hz2
      _ ≤ 4 * S / q * (8 * exp (y / 2)) := by
          apply mul_le_mul_of_nonneg_left (sq_le_exp y hy0); positivity
      _ = 32 * S / q * (exp y * exp (-(y / 2))) := by rw [hsplit]; ring
      _ ≤ 32 * S / q * (exp y * exp (-(q / 4))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hdec (exp_pos _).le
      _ ≤ 32 * S / q * ((exp (μ * z) + exp (-(μ * z))) * exp (-(q / 4))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hexp (exp_pos _).le
      _ = _ := by ring
  · exact hpos

/-- The tail of `Z ^ 2` above `q S`, averaged over the advice, is at most `64 / q · exp (-q/8) · S`. -/
lemma avg_tail {n : ℕ} (r : Fin n → ℝ) (q : ℝ) (hq : 0 < q) :
    ∑ s : Fin n → Bool, ((1 : ℝ) / 2) ^ n *
      (if q * (∑ v, r v ^ 2) < Zs r s ^ 2 then Zs r s ^ 2 else 0) ≤
      64 / q * exp (-(q / 8)) * ∑ v, r v ^ 2 := by
  set S := ∑ v, r v ^ 2 with hS
  rcases (sum_nonneg fun v _ => sq_nonneg (r v) : 0 ≤ S).eq_or_lt with h0 | hpos
  · have hr : ∀ v, r v = 0 := fun v => by
      have := (sum_eq_zero_iff_of_nonneg fun v _ => sq_nonneg (r v)).1 h0.symm v (mem_univ v)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have hZ : ∀ s, Zs r s = 0 := fun s => by simp [Zs, hr]
    rw [show S = 0 from hS.trans h0.symm]
    simp [hZ]
  · have hSpos : 0 < S := hS ▸ hpos
    have hS0 : S ≠ 0 := hSpos.ne'
    have hexp_r : ∀ μ' : ℝ, ∑ s : Fin n → Bool, ((1 : ℝ) / 2) ^ n * exp (μ' * Zs r s) ≤
        exp (μ' ^ 2 * S / 2) := fun μ' => by rw [hS]; exact avg_exp r μ'
    clear_value S
    set μ := sqrt (q / (4 * S))
    have hμ2 : μ ^ 2 = q / (4 * S) := sq_sqrt (div_nonneg hq.le (by linarith))
    have hc0 : 0 ≤ 32 * S / q * exp (-(q / 4)) :=
      mul_nonneg (div_nonneg (by linarith) hq.le) (exp_pos _).le
    calc ∑ s : Fin n → Bool, ((1 : ℝ) / 2) ^ n * (if q * S < Zs r s ^ 2 then Zs r s ^ 2 else 0)
        ≤ ∑ s : Fin n → Bool, ((1 : ℝ) / 2) ^ n * (32 * S / q * exp (-(q / 4)) *
            (exp (μ * Zs r s) + exp (-μ * Zs r s))) := by
          refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := tail_pointwise q S (Zs r s) hq hSpos
          simpa [neg_mul] using this
      _ = 32 * S / q * exp (-(q / 4)) * (∑ s : Fin n → Bool, ((1 : ℝ) / 2) ^ n * exp (μ * Zs r s) +
            ∑ s : Fin n → Bool, ((1 : ℝ) / 2) ^ n * exp (-μ * Zs r s)) := by
          rw [← sum_add_distrib, mul_sum]
          exact sum_congr rfl fun s _ => by ring
      _ ≤ 32 * S / q * exp (-(q / 4)) * (exp (μ ^ 2 * S / 2) + exp ((-μ) ^ 2 * S / 2)) := by
          exact mul_le_mul_of_nonneg_left (add_le_add (hexp_r μ) (hexp_r (-μ))) hc0
      _ = 64 / q * exp (-(q / 8)) * S := by
          rw [neg_sq, hμ2]
          have : q / (4 * S) * S / 2 = q / 8 := by field_simp; norm_num
          rw [this]
          have e : exp (-(q / 4)) * exp (q / 8) = exp (-(q / 8)) := by rw [← exp_add]; ring_nf
          calc 32 * S / q * exp (-(q / 4)) * (exp (q / 8) + exp (q / 8))
              = 64 / q * (exp (-(q / 4)) * exp (q / 8)) * S := by ring
            _ = _ := by rw [e]

end OMA.Bandit

/-! The potential, batch by batch: the inequality for the batch that was played and for an idle batch. -/

namespace OMA.Bandit
open Finset

/-- Parameters of the potential. -/
structure Pm where
  ε : ℝ
  ϑ : ℝ
  q : ℝ
  Cc : ℝ
  m : ℕ

structure Pm.Ok (P : Pm) : Prop where
  ε0 : 0 ≤ P.ε
  ε1 : P.ε ≤ 1 / 2
  ϑ0 : 0 < P.ϑ
  q0 : 0 < P.q
  Cc0 : 0 ≤ P.Cc
  m0 : 0 < P.m

variable (P : Pm) {n : ℕ}

noncomputable def ρ : ℝ := 1 + 4 * P.ε ^ 2

/-- The part of the potential that belongs to one batch with weights `r` and count `cu`. -/
noncomputable def gB (T : ℕ) (r : Fin n → ℝ) (cu : ℕ) : ℝ :=
  if cu < P.m then
    (∑ v, r v ^ 2) * ρ P ^ (P.m - cu) / (4 * P.ϑ) + 3 * n / 2 * ((cu : ℝ) / P.m) +
      n / 2 * ((∑ v, r v) / n - 1) ^ 2 +
      (P.q * ((∑ v, r v ^ 2) * (ρ P ^ (P.m - cu) - 1)) +
        4 * P.ε ^ 2 * P.Cc * T * ((∑ v, r v ^ 2) * ρ P ^ (P.m - cu))) / (2 * n)
  else ∑ v, r v

/-- The error term of one batch, whose average over the advice is at most `0`. -/
noncomputable def dB (T : ℕ) (r : Fin n → ℝ) (cu : ℕ) (s : Fin n → Bool) : ℝ :=
  if cu < P.m then
    (Zs r s ^ 2 - ∑ v, r v ^ 2) / (4 * P.ϑ) +
      T * (2 * P.ε ^ 2 / n) * ((if P.q * (∑ v, r v ^ 2) < Zs r s ^ 2 then Zs r s ^ 2 else 0) -
        P.Cc * ∑ v, r v ^ 2)
  else 0

/-- The weights of a batch after it was played, its advice was `s` and its correct bit `b`. -/
noncomputable def rB (r : Fin n → ℝ) (s : Fin n → Bool) (b : Bool) : Fin n → ℝ :=
  fun v => r v * (1 + 2 * P.ε * sgn (decide (b = s v)))

variable {P}

lemma sgn_dec (b c : Bool) : sgn (decide (b = c)) = sgn b * sgn c := by
  cases b <;> cases c <;> simp [sgn]

lemma sum_rB (r : Fin n → ℝ) (s : Fin n → Bool) (b : Bool) :
    ∑ v, rB P r s b v = ∑ v, r v + 2 * P.ε * sgn b * Zs r s := by
  simp only [rB, sgn_dec, Zs, mul_add, mul_one, sum_add_distrib, mul_sum]
  congr 1; exact sum_congr rfl fun v _ => by ring

lemma sq_rB (r : Fin n → ℝ) (s : Fin n → Bool) (b : Bool) :
    ∑ v, rB P r s b v ^ 2 =
      ρ P * ∑ v, r v ^ 2 + 4 * P.ε * sgn b * ∑ v, r v ^ 2 * sgn (s v) := by
  simp only [rB, sgn_dec, ρ, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  have h1 : sgn b * sgn b = 1 := sgn_sq b
  have h2 : sgn (s v) * sgn (s v) = 1 := sgn_sq (s v)
  linear_combination (r v ^ 2 * 4 * P.ε ^ 2 * sgn (s v) ^ 2) * h1 + (r v ^ 2 * 4 * P.ε ^ 2) * h2

lemma bad_row (r : Fin n → ℝ) (s : Fin n → Bool) (β : Bool) :
    ∑ v, r v * (if β = s v then 1 else 0) = (1 / 2) * ∑ v, r v + (1 / 2) * sgn β * Zs r s := by
  simp only [Zs, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  cases β <;> cases s v <;> simp [sgn] <;> ring

lemma amgm (ϑ z t : ℝ) (hϑ : 0 < ϑ) (ht : t * t = 1) : (1 / 2) * t * z ≤ ϑ / 4 + z ^ 2 / (4 * ϑ) := by
  have h : 0 ≤ (ϑ - t * z) ^ 2 / (4 * ϑ) := by positivity
  have e : (ϑ - t * z) ^ 2 / (4 * ϑ) = ϑ / 4 + z ^ 2 * (t * t) / (4 * ϑ) - (1 / 2) * t * z := by
    field_simp; ring
  rw [ht, mul_one] at e
  linarith

lemma ρ_ge_one (hP : P.Ok) : 1 ≤ ρ P := by unfold ρ; nlinarith [sq_nonneg P.ε]

lemma pow_ρ_ge_one (hP : P.Ok) (j : ℕ) : 1 ≤ ρ P ^ j := one_le_pow₀ (ρ_ge_one hP)

lemma tail_ge (q S z : ℝ) (h0 : 0 ≤ q * S) :
    z ^ 2 ≤ q * S + (if q * S < z ^ 2 then z ^ 2 else 0) := by
  split_ifs with h
  · linarith
  · push Not at h; linarith

lemma tail_nonneg (q S z : ℝ) : 0 ≤ (if q * S < z ^ 2 then z ^ 2 else 0) := by
  split_ifs <;> positivity

/-- The batch that is not played. -/
lemma idle (hP : P.Ok) (hn : 0 < n) (T : ℕ) (r : Fin n → ℝ) (hr : ∀ v, 0 ≤ r v) (s : Fin n → Bool)
    (cu : ℕ) : 0 ≤ (T + 1) * gB P (T + 1) r cu - T * gB P T r cu + dB P T r cu s := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold gB dB
  by_cases hc : cu < P.m
  · simp only [if_pos hc]
    set S := ∑ v, r v ^ 2
    have hS : 0 ≤ S := sum_nonneg fun v _ => sq_nonneg _
    set R := ρ P ^ (P.m - cu)
    have hR : 1 ≤ R := pow_ρ_ge_one hP _
    set Z := Zs r s
    set tl := if P.q * S < Z ^ 2 then Z ^ 2 else 0
    have htl : 0 ≤ tl := tail_nonneg _ _ _
    have hϑ := hP.ϑ0
    have hq := hP.q0
    have hCc := hP.Cc0
    have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have h1 : 0 ≤ S * R / (4 * P.ϑ) - S / (4 * P.ϑ) := by
      rw [← sub_div]; apply div_nonneg _ (by positivity); nlinarith
    have h2 : 0 ≤ 3 * (n : ℝ) / 2 * ((cu : ℝ) / P.m) := by positivity
    have h3 : 0 ≤ (n : ℝ) / 2 * ((∑ v, r v) / n - 1) ^ 2 := by positivity
    have h4 : 0 ≤ (P.q * (S * (R - 1)) + 4 * P.ε ^ 2 * P.Cc * (T + 1) * (S * R)) / (2 * n) := by
      apply div_nonneg _ (by positivity)
      have : 0 ≤ S * (R - 1) := mul_nonneg hS (by linarith)
      have : 0 ≤ S * R := mul_nonneg hS (by linarith)
      positivity
    have h5 : 0 ≤ T * (2 * P.ε ^ 2 / n) * (P.Cc * S * (R - 1)) := by
      have : 0 ≤ S * (R - 1) := mul_nonneg hS (by linarith)
      have : 0 ≤ P.Cc * S * (R - 1) := by rw [mul_assoc]; exact mul_nonneg hCc this
      positivity
    have h6 : 0 ≤ T * (2 * P.ε ^ 2 / n) * tl := by positivity
    have h7 : 0 ≤ Z ^ 2 / (4 * P.ϑ) := by positivity
    have e : (T + 1 : ℝ) * (S * R / (4 * P.ϑ) + 3 * n / 2 * ((cu : ℝ) / P.m) +
          n / 2 * ((∑ v, r v) / n - 1) ^ 2 +
          (P.q * (S * (R - 1)) + 4 * P.ε ^ 2 * P.Cc * ((T + 1 : ℕ) : ℝ) * (S * R)) / (2 * n)) -
        T * (S * R / (4 * P.ϑ) + 3 * n / 2 * ((cu : ℝ) / P.m) + n / 2 * ((∑ v, r v) / n - 1) ^ 2 +
          (P.q * (S * (R - 1)) + 4 * P.ε ^ 2 * P.Cc * T * (S * R)) / (2 * n)) +
        ((Z ^ 2 - S) / (4 * P.ϑ) + T * (2 * P.ε ^ 2 / n) * (tl - P.Cc * S)) =
        (S * R / (4 * P.ϑ) - S / (4 * P.ϑ)) + 3 * n / 2 * ((cu : ℝ) / P.m) +
          n / 2 * ((∑ v, r v) / n - 1) ^ 2 +
          (P.q * (S * (R - 1)) + 4 * P.ε ^ 2 * P.Cc * (T + 1) * (S * R)) / (2 * n) +
          T * (2 * P.ε ^ 2 / n) * (P.Cc * S * (R - 1)) + T * (2 * P.ε ^ 2 / n) * tl +
          Z ^ 2 / (4 * P.ϑ) := by
      push_cast; field_simp; ring
    rw [e]; linarith
  · simp only [if_neg hc]
    have h : 0 ≤ ∑ v, r v := sum_nonneg fun v _ => hr v
    have e : ((T : ℝ) + 1) * ∑ v, r v - T * ∑ v, r v + 0 = ∑ v, r v := by ring
    rw [e]; exact h

end OMA.Bandit

/-! The batch that was played. -/

namespace OMA.Bandit
open Finset

variable {P : Pm} {n : ℕ}

lemma bad_le_sum (r : Fin n → ℝ) (hr : ∀ v, 0 ≤ r v) (s : Fin n → Bool) (β : Bool) :
    ∑ v, r v * (if β = s v then 1 else 0) ≤ ∑ v, r v :=
  sum_le_sum fun v _ => by split_ifs <;> linarith [hr v]

lemma play (hP : P.Ok) (hn : 0 < n) (T : ℕ) (r : Fin n → ℝ) (hr : ∀ v, 0 ≤ r v) (s : Fin n → Bool)
    (β : Bool) (cu : ℕ) :
    ∑ v, r v * (if β = s v then 1 else 0) ≤
      (1 / 2) * ∑ v, r v + P.ϑ / 4 + 3 * n / 2 * ((2 * T + 1) / P.m) + (T + 1) * gB P (T + 1) r cu -
        T * ((1 / 2) * (gB P T (rB P r s false) (cu + 1) + gB P T (rB P r s true) (cu + 1))) +
        dB P T r cu s := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < P.m := by exact_mod_cast hP.m0
  have hϑ := hP.ϑ0
  have hq := hP.q0
  have hCc := hP.Cc0
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hSr : 0 ≤ ∑ v, r v := sum_nonneg fun v _ => hr v
  have hS : 0 ≤ ∑ v, r v ^ 2 := sum_nonneg fun v _ => sq_nonneg _
  have hsg : sgn β * sgn β = 1 := sgn_sq β
  have hA := amgm P.ϑ (Zs r s) (sgn β) hϑ hsg
  by_cases hc : cu < P.m
  · rw [bad_row]
    have htl := tail_ge P.q (∑ v, r v ^ 2) (Zs r s) (mul_nonneg hq.le hS)
    have htl0 := tail_nonneg P.q (∑ v, r v ^ 2) (Zs r s)
    by_cases hc1 : cu + 1 < P.m
    · simp only [gB, dB, if_pos hc, if_pos hc1, sum_rB, sq_rB]
      have hpow : ρ P ^ (P.m - cu) = ρ P ^ (P.m - (cu + 1)) * ρ P := by
        rw [← pow_succ]; congr 1; omega
      rw [hpow]
      have hR1 : 1 ≤ ρ P ^ (P.m - (cu + 1)) := pow_ρ_ge_one hP _
      have hρ1 : 1 ≤ ρ P := ρ_ge_one hP
      set R1 := ρ P ^ (P.m - (cu + 1))
      set S := ∑ v, r v ^ 2
      set Sr := ∑ v, r v
      set Z := Zs r s
      set W := ∑ v, r v ^ 2 * sgn (s v)
      set tl := if P.q * S < Z ^ 2 then Z ^ 2 else 0
      have hRR : 1 ≤ R1 * ρ P := by nlinarith
      have hB1 : 0 ≤ S * (R1 * ρ P) / (4 * P.ϑ) - S / (4 * P.ϑ) := by
        rw [← sub_div]; apply div_nonneg _ (by positivity); nlinarith
      have hB2 : 0 ≤ 3 * (n : ℝ) / 2 * ((T + 1) / P.m) := by positivity
      have hB3 : 0 ≤ 3 * (n : ℝ) / 2 * ((cu : ℝ) / P.m) := by positivity
      have hB4 : 0 ≤ (n : ℝ) / 2 * (Sr / n - 1) ^ 2 := by positivity
      have hB5 : 0 ≤ (P.q * (S * (R1 * ρ P - 1)) + 4 * P.ε ^ 2 * P.Cc * (T + 1) * (S * (R1 * ρ P))) /
          (2 * n) := by
        apply div_nonneg _ (by positivity)
        have : 0 ≤ S * (R1 * ρ P - 1) := mul_nonneg hS (by linarith)
        have : 0 ≤ S * (R1 * ρ P) := mul_nonneg hS (by linarith)
        positivity
      have hB6 : 0 ≤ T * (2 * P.ε ^ 2 / n) * (P.q * S + tl - Z ^ 2) :=
        mul_nonneg (by positivity) (by linarith)
      have hB7 : 0 ≤ T * (2 * P.ε ^ 2 / n) * (P.Cc * (S * (R1 * ρ P - 1))) :=
        mul_nonneg (by positivity) (mul_nonneg hCc (mul_nonneg hS (by linarith)))
      have e : (1 / 2) * Sr + P.ϑ / 4 + 3 * n / 2 * ((2 * T + 1) / P.m) +
          (T + 1) * (S * (R1 * ρ P) / (4 * P.ϑ) + 3 * n / 2 * ((cu : ℝ) / P.m) +
            n / 2 * (Sr / n - 1) ^ 2 + (P.q * (S * (R1 * ρ P - 1)) +
              4 * P.ε ^ 2 * P.Cc * ((T + 1 : ℕ) : ℝ) * (S * (R1 * ρ P))) / (2 * n)) -
          T * ((1 / 2) * (((ρ P * S + 4 * P.ε * sgn false * W) * R1 / (4 * P.ϑ) +
              3 * n / 2 * (((cu + 1 : ℕ) : ℝ) / P.m) +
              n / 2 * ((Sr + 2 * P.ε * sgn false * Z) / n - 1) ^ 2 +
              (P.q * ((ρ P * S + 4 * P.ε * sgn false * W) * (R1 - 1)) +
                4 * P.ε ^ 2 * P.Cc * T * ((ρ P * S + 4 * P.ε * sgn false * W) * R1)) / (2 * n)) +
            ((ρ P * S + 4 * P.ε * sgn true * W) * R1 / (4 * P.ϑ) +
              3 * n / 2 * (((cu + 1 : ℕ) : ℝ) / P.m) +
              n / 2 * ((Sr + 2 * P.ε * sgn true * Z) / n - 1) ^ 2 +
              (P.q * ((ρ P * S + 4 * P.ε * sgn true * W) * (R1 - 1)) +
                4 * P.ε ^ 2 * P.Cc * T * ((ρ P * S + 4 * P.ε * sgn true * W) * R1)) / (2 * n)))) +
          ((Z ^ 2 - S) / (4 * P.ϑ) + T * (2 * P.ε ^ 2 / n) * (tl - P.Cc * S)) -
          ((1 / 2) * Sr + (1 / 2) * sgn β * Z) =
          (P.ϑ / 4 + Z ^ 2 / (4 * P.ϑ) - (1 / 2) * sgn β * Z) +
          (S * (R1 * ρ P) / (4 * P.ϑ) - S / (4 * P.ϑ)) + 3 * n / 2 * ((T + 1) / P.m) +
          3 * n / 2 * ((cu : ℝ) / P.m) + n / 2 * (Sr / n - 1) ^ 2 +
          (P.q * (S * (R1 * ρ P - 1)) + 4 * P.ε ^ 2 * P.Cc * (T + 1) * (S * (R1 * ρ P))) / (2 * n) +
          T * (2 * P.ε ^ 2 / n) * (P.q * S + tl - Z ^ 2) +
          T * (2 * P.ε ^ 2 / n) * (P.Cc * (S * (R1 * ρ P - 1))) := by
        simp only [sgn, ρ]; push_cast; field_simp; ring
      linarith
    · have hcu : (cu : ℝ) + 1 = P.m := by
        have : cu + 1 = P.m := by omega
        exact_mod_cast this
      have hpow : P.m - cu = 1 := by omega
      simp only [gB, dB, if_pos hc, if_neg hc1, sum_rB, hpow, pow_one]
      have hρ1 : 1 ≤ ρ P := ρ_ge_one hP
      set S := ∑ v, r v ^ 2
      set Sr := ∑ v, r v
      set Z := Zs r s
      set tl := if P.q * S < Z ^ 2 then Z ^ 2 else 0
      have hB1 : 0 ≤ S * ρ P / (4 * P.ϑ) - S / (4 * P.ϑ) := by
        rw [← sub_div]; apply div_nonneg _ (by positivity); nlinarith
      have hB2 : 0 ≤ 3 * (n : ℝ) / 2 * ((T + 1) / P.m) := by positivity
      have hB3 : 0 ≤ 3 * (n : ℝ) / 2 * ((cu : ℝ) / P.m) := by positivity
      have hB4 : 0 ≤ (n : ℝ) / 2 * (Sr / n - 1) ^ 2 := by positivity
      have hB5 : 0 ≤ (P.q * (S * (ρ P - 1)) + 4 * P.ε ^ 2 * P.Cc * (T + 1) * (S * ρ P)) / (2 * n) := by
        apply div_nonneg _ (by positivity)
        have : 0 ≤ S * (ρ P - 1) := mul_nonneg hS (by linarith)
        have : 0 ≤ S * ρ P := mul_nonneg hS (by linarith)
        positivity
      have hB6 : 0 ≤ T * (2 * P.ε ^ 2 / n) * tl := mul_nonneg (by positivity) htl0
      have hB7 : 0 ≤ T * (S * ρ P / (4 * P.ϑ)) := mul_nonneg hT (by positivity)
      have hB8 : 0 ≤ T * ((P.q * (S * (ρ P - 1)) + 4 * P.ε ^ 2 * P.Cc * T * (S * ρ P)) / (2 * n) +
          2 * P.ε ^ 2 / n * P.Cc * (S * ρ P - S)) := by
        apply mul_nonneg hT
        have : 0 ≤ S * (ρ P - 1) := mul_nonneg hS (by linarith)
        have : 0 ≤ S * ρ P := mul_nonneg hS (by linarith)
        have : 0 ≤ S * ρ P - S := by nlinarith
        positivity
      have hB9 : 0 ≤ T * (n / 2 * (Sr / n - 2) ^ 2) := by positivity
      have e : (1 / 2) * Sr + P.ϑ / 4 + 3 * n / 2 * ((2 * T + 1) / P.m) +
          (T + 1) * (S * ρ P / (4 * P.ϑ) + 3 * n / 2 * ((cu : ℝ) / P.m) +
            n / 2 * (Sr / n - 1) ^ 2 + (P.q * (S * (ρ P - 1)) +
              4 * P.ε ^ 2 * P.Cc * ((T + 1 : ℕ) : ℝ) * (S * ρ P)) / (2 * n)) -
          T * ((1 / 2) * ((Sr + 2 * P.ε * sgn false * Z) + (Sr + 2 * P.ε * sgn true * Z))) +
          ((Z ^ 2 - S) / (4 * P.ϑ) + T * (2 * P.ε ^ 2 / n) * (tl - P.Cc * S)) -
          ((1 / 2) * Sr + (1 / 2) * sgn β * Z) =
          (P.ϑ / 4 + Z ^ 2 / (4 * P.ϑ) - (1 / 2) * sgn β * Z) +
          (S * ρ P / (4 * P.ϑ) - S / (4 * P.ϑ)) + 3 * n / 2 * ((T + 1) / P.m) +
          3 * n / 2 * ((cu : ℝ) / P.m) + n / 2 * (Sr / n - 1) ^ 2 +
          (P.q * (S * (ρ P - 1)) + 4 * P.ε ^ 2 * P.Cc * (T + 1) * (S * ρ P)) / (2 * n) +
          T * (2 * P.ε ^ 2 / n) * tl + T * (S * ρ P / (4 * P.ϑ)) +
          T * ((P.q * (S * (ρ P - 1)) + 4 * P.ε ^ 2 * P.Cc * T * (S * ρ P)) / (2 * n) +
            2 * P.ε ^ 2 / n * P.Cc * (S * ρ P - S)) +
          T * (n / 2 * (Sr / n - 2) ^ 2) := by
        have hcm : (P.m : ℝ) = cu + 1 := hcu.symm
        rw [hcm]
        simp only [sgn]; push_cast; field_simp; ring
      linarith
  · have hc1 : ¬ cu + 1 < P.m := by omega
    simp only [gB, dB, if_neg hc, if_neg hc1, sum_rB]
    have hbad := bad_le_sum r hr s β
    have e : (1 / 2) * ∑ v, r v + P.ϑ / 4 + 3 * n / 2 * ((2 * T + 1) / P.m) + (T + 1) * ∑ v, r v -
        T * ((1 / 2) * ((∑ v, r v + 2 * P.ε * sgn false * Zs r s) +
          (∑ v, r v + 2 * P.ε * sgn true * Zs r s))) + 0 =
        (1 / 2) * ∑ v, r v + P.ϑ / 4 + 3 * n / 2 * ((2 * T + 1) / P.m) + ∑ v, r v := by
      simp [sgn] <;> ring
    rw [e]
    have : 0 ≤ 3 * (n : ℝ) / 2 * ((2 * T + 1) / P.m) := by positivity
    linarith

end OMA.Bandit

/-! The potential of all batches and the induction over the horizon. -/

namespace OMA.Bandit
open OMA.S_minimax_regret_bandits_expert_advice_oblivious_adversary
open Finset

variable {K N : ℕ} (C : Cfg K N) (P : Pm)

noncomputable def Ψ (T : ℕ) (w : Fin C.k → Fin C.n → ℝ) (c : Fin C.k → ℕ) : ℝ :=
  T * ((1 / 2) * ∑ u, ∑ v, w u v + P.ϑ / 4 + ∑ u, gB P T (w u) (c u)) +
    3 * C.n / 2 * ((T : ℝ) * T / P.m)

noncomputable def Dsum (T : ℕ) (w : Fin C.k → Fin C.n → ℝ) (c : Fin C.k → ℕ) (a : Adv C) : ℝ :=
  ∑ u, dB P T (w u) (c u) (a u)

variable {C P}

/-- Cauchy-Schwarz: the signed advice sum is at most `n` times the sum of squares. -/
lemma Zs_sq_le {n : ℕ} (r : Fin n → ℝ) (s : Fin n → Bool) : Zs r s ^ 2 ≤ n * ∑ v, r v ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ r (fun v => sgn (s v))
  have h1 : ∑ v : Fin n, sgn (s v) ^ 2 = n := by
    simp only [sq, sgn_sq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [h1] at h
  unfold Zs; linarith

lemma avg_dB (hP : P.Ok) {n : ℕ} (hC : 64 / P.q * Real.exp (-(P.q / 8)) ≤ P.Cc ∨ (n : ℝ) ≤ P.q) (T : ℕ)
    (r : Fin n → ℝ) (cu : ℕ) : ∑ s : Fin n → Bool, ((1 : ℝ) / 2) ^ n * dB P T r cu s ≤ 0 := by
  unfold dB
  by_cases hc : cu < P.m
  · simp only [if_pos hc]
    have hS : 0 ≤ ∑ v, r v ^ 2 := sum_nonneg fun v _ => sq_nonneg _
    have hZ := avg_Z_sq r
    have ht : ∑ s : Fin n → Bool, ((1 : ℝ) / 2) ^ n *
        (if P.q * (∑ v, r v ^ 2) < Zs r s ^ 2 then Zs r s ^ 2 else 0) ≤ P.Cc * ∑ v, r v ^ 2 := by
      rcases hC with hC | hC
      · exact (avg_tail r P.q hP.q0).trans (mul_le_mul_of_nonneg_right hC hS)
      · have h0 : ∀ s : Fin n → Bool, (if P.q * (∑ v, r v ^ 2) < Zs r s ^ 2 then Zs r s ^ 2 else 0) = 0 :=
          fun s => if_neg (not_lt.2 ((Zs_sq_le r s).trans (mul_le_mul_of_nonneg_right hC hS)))
        simp only [h0, mul_zero, sum_const_zero]
        exact mul_nonneg hP.Cc0 hS
    generalize ∑ v, r v ^ 2 = S at hZ ht hS ⊢
    have e : ∑ s : Fin n → Bool, ((1 : ℝ) / 2) ^ n * ((Zs r s ^ 2 - S) / (4 * P.ϑ) +
        T * (2 * P.ε ^ 2 / n) * ((if P.q * (S) < Zs r s ^ 2 then Zs r s ^ 2 else 0) -
          P.Cc * S)) =
        1 / (4 * P.ϑ) * (∑ s : Fin n → Bool, ((1 : ℝ) / 2) ^ n * Zs r s ^ 2) -
          (S) / (4 * P.ϑ) * (∑ s : Fin n → Bool, ((1 : ℝ) / 2) ^ n) +
        T * (2 * P.ε ^ 2 / n) * (∑ s : Fin n → Bool, ((1 : ℝ) / 2) ^ n *
          (if P.q * (S) < Zs r s ^ 2 then Zs r s ^ 2 else 0)) -
        T * (2 * P.ε ^ 2 / n) * P.Cc * (S) * (∑ s : Fin n → Bool, ((1 : ℝ) / 2) ^ n) := by
      simp only [mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun s _ => by ring
    rw [e, hZ, pA_sum]
    have hk : 0 ≤ (T : ℝ) * (2 * P.ε ^ 2 / n) := by positivity
    have h2 := mul_le_mul_of_nonneg_left ht hk
    have h1 : 1 / (4 * P.ϑ) * S - S / (4 * P.ϑ) * 1 = 0 := by ring
    have h3 : (T : ℝ) * (2 * P.ε ^ 2 / n) * (P.Cc * S) =
        T * (2 * P.ε ^ 2 / n) * P.Cc * S * 1 := by ring
    linarith
  · simp [hc]

lemma avg_Dsum (hP : P.Ok) (hC : 64 / P.q * Real.exp (-(P.q / 8)) ≤ P.Cc ∨ (C.n : ℝ) ≤ P.q) (T : ℕ)
    (w : Fin C.k → Fin C.n → ℝ) (c : Fin C.k → ℕ) :
    ∑ a : Adv C, (∏ _u : Fin C.k, ((1 : ℝ) / 2) ^ C.n) * Dsum C P T w c a ≤ 0 := by
  simp only [Dsum, mul_sum]
  rw [sum_comm]
  refine sum_nonpos fun u _ => ?_
  rw [sumA1 u (fun s => dB P T (w u) (c u) s)]
  exact avg_dB hP hC T (w u) (c u)

lemma sum_update1 {k n : ℕ} (F : (Fin n → ℝ) → ℝ) (w : Fin k → Fin n → ℝ) (u' : Fin k)
    (r : Fin n → ℝ) :
    ∑ u, F (Function.update w u' r u) = ∑ u, F (w u) - F (w u') + F r := by
  rw [← add_sum_erase _ _ (mem_univ u'), ← add_sum_erase _ _ (mem_univ u'),
    Function.update_self]
  have : ∑ x ∈ univ.erase u', F (Function.update w u' r x) = ∑ x ∈ univ.erase u', F (w x) :=
    sum_congr rfl fun x hx => by rw [Function.update_of_ne (mem_erase.1 hx).1]
  rw [this]; ring

lemma sum_update2 {k n : ℕ} (F : (Fin n → ℝ) → ℕ → ℝ) (w : Fin k → Fin n → ℝ) (c : Fin k → ℕ)
    (u' : Fin k) (r : Fin n → ℝ) (c' : ℕ) :
    ∑ u, F (Function.update w u' r u) (Function.update c u' c' u) =
      ∑ u, F (w u) (c u) - F (w u') (c u') + F r c' := by
  rw [← add_sum_erase _ _ (mem_univ u'), ← add_sum_erase _ _ (mem_univ u'),
    Function.update_self, Function.update_self]
  have : ∑ x ∈ univ.erase u', F (Function.update w u' r x) (Function.update c u' c' x) =
      ∑ x ∈ univ.erase u', F (w x) (c x) :=
    sum_congr rfl fun x hx => by
      rw [Function.update_of_ne (mem_erase.1 hx).1, Function.update_of_ne (mem_erase.1 hx).1]
  rw [this]; ring

lemma upd_eq (w : Fin C.k → Fin C.n → ℝ) (a : Adv C) (u' : Fin C.k) (b : Bool) :
    upd C P.ε w a u' b = Function.update w u' (rB P (w u') (a u') b) := by
  funext u v
  rw [Function.update_apply]
  by_cases h : u = u'
  · subst h; simp [upd, rB]
  · simp [upd, h]

lemma bad_arm (w : Fin C.k → Fin C.n → ℝ) (a : Adv C) (u' : Fin C.k) (β : Bool) :
    bad C w a (arm C u' β) = ∑ v, w u' v * (if β = a u' v then 1 else 0) := by
  unfold bad
  rw [sum_eq_single u']
  · refine sum_congr rfl fun v _ => ?_
    by_cases h : β = a u' v
    · rw [if_pos (by rw [h]), if_pos h]
    · rw [if_neg (fun e => h (arm_inj e).2), if_neg h]
  · intro u _ hu
    refine sum_eq_zero fun v _ => ?_
    rw [if_neg (fun e => hu (arm_inj e).1.symm), mul_zero]
  · simp

lemma bad_none (w : Fin C.k → Fin C.n → ℝ) (a : Adv C) {i : Fin K} (h : dec C i = none) :
    bad C w a i = 0 := by
  unfold bad
  exact sum_eq_zero fun u _ => sum_eq_zero fun v _ => by rw [if_neg (dec_none_ne h u _), mul_zero]

lemma psi_idle (hP : P.Ok) (hn : 0 < C.n) (T : ℕ) (w : Fin C.k → Fin C.n → ℝ) (hw : ∀ u v, 0 ≤ w u v)
    (c : Fin C.k → ℕ) (a : Adv C) :
    Ψ C P T w c ≤ Ψ C P (T + 1) w c + Dsum C P T w c a := by
  have hid : 0 ≤ ∑ u, (((T : ℝ) + 1) * gB P (T + 1) (w u) (c u) - T * gB P T (w u) (c u) +
      dB P T (w u) (c u) (a u)) :=
    sum_nonneg fun u _ => idle hP hn T (w u) (hw u) (a u) (c u)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at hid
  have hSw : 0 ≤ ∑ u, ∑ v, w u v := sum_nonneg fun u _ => sum_nonneg fun v _ => hw u v
  have hm : (0 : ℝ) < P.m := by exact_mod_cast hP.m0
  have hx : 0 ≤ 3 * (C.n : ℝ) / 2 * ((2 * T + 1) / P.m) := by positivity
  have e : Ψ C P (T + 1) w c + Dsum C P T w c a - Ψ C P T w c =
      ((1 / 2) * ∑ u, ∑ v, w u v + P.ϑ / 4) + 3 * (C.n : ℝ) / 2 * ((2 * T + 1) / P.m) +
      (((T : ℝ) + 1) * ∑ u, gB P (T + 1) (w u) (c u) - T * ∑ u, gB P T (w u) (c u) +
        ∑ u, dB P T (w u) (c u) (a u)) := by
    unfold Ψ Dsum; push_cast; ring
  have := hP.ϑ0
  linarith

lemma sum_I_ge (hP : P.Ok) (hn : 0 < C.n) (T : ℕ) (w : Fin C.k → Fin C.n → ℝ) (hw : ∀ u v, 0 ≤ w u v)
    (c : Fin C.k → ℕ) (a : Adv C) (u' : Fin C.k) :
    ((T : ℝ) + 1) * gB P (T + 1) (w u') (c u') - T * gB P T (w u') (c u') + dB P T (w u') (c u') (a u') ≤
      ((T : ℝ) + 1) * ∑ u, gB P (T + 1) (w u) (c u) - T * ∑ u, gB P T (w u) (c u) +
        ∑ u, dB P T (w u) (c u) (a u) := by
  have h := add_sum_erase univ (fun u => ((T : ℝ) + 1) * gB P (T + 1) (w u) (c u) -
    T * gB P T (w u) (c u) + dB P T (w u) (c u) (a u)) (mem_univ u')
  have h0 : 0 ≤ ∑ u ∈ univ.erase u', (((T : ℝ) + 1) * gB P (T + 1) (w u) (c u) -
      T * gB P T (w u) (c u) + dB P T (w u) (c u) (a u)) :=
    sum_nonneg fun u _ => idle hP hn T (w u) (hw u) (a u) (c u)
  have e : ((T : ℝ) + 1) * ∑ u, gB P (T + 1) (w u) (c u) - T * ∑ u, gB P T (w u) (c u) +
      ∑ u, dB P T (w u) (c u) (a u) = ∑ u, (((T : ℝ) + 1) * gB P (T + 1) (w u) (c u) -
        T * gB P T (w u) (c u) + dB P T (w u) (c u) (a u)) := by
    simp only [mul_sum, sum_add_distrib, sum_sub_distrib]
  rw [e, ← h]
  linarith

lemma step_some (hP : P.Ok) (hn : 0 < C.n) (T : ℕ) (w : Fin C.k → Fin C.n → ℝ)
    (hw : ∀ u v, 0 ≤ w u v) (c : Fin C.k → ℕ) (a : Adv C) (u' : Fin C.k) (β : Bool) (Φb : Bool → ℝ)
    (hΦb : ∀ b, P.ε * (T * ∑ u, ∑ v, upd C P.ε w a u' b u v -
      Ψ C P T (upd C P.ε w a u' b) (Function.update c u' (c u' + 1))) ≤ Φb b) :
    P.ε * (((T + 1 : ℕ) : ℝ) * (∑ u, ∑ v, w u v) - Ψ C P (T + 1) w c) - P.ε * Dsum C P T w c a ≤
      P.ε * ((∑ u, ∑ v, w u v) - bad C w a (arm C u' β)) + (1 / 2) * ∑ b, Φb b := by
  have hψ : ∀ b, Ψ C P T (upd C P.ε w a u' b) (Function.update c u' (c u' + 1)) =
      T * ((1 / 2) * ((∑ u, ∑ v, w u v) - ∑ v, w u' v + (∑ v, w u' v +
          2 * P.ε * sgn b * Zs (w u') (a u'))) + P.ϑ / 4 +
        ((∑ u, gB P T (w u) (c u)) - gB P T (w u') (c u') +
          gB P T (rB P (w u') (a u') b) (c u' + 1))) +
      3 * C.n / 2 * ((T : ℝ) * T / P.m) := by
    intro b
    unfold Ψ
    rw [upd_eq, sum_update1 (fun r => ∑ v, r v), sum_update2 (fun r cu => gB P T r cu), sum_rB]
  have hs : ∀ b, ∑ u, ∑ v, upd C P.ε w a u' b u v =
      (∑ u, ∑ v, w u v) - ∑ v, w u' v + (∑ v, w u' v + 2 * P.ε * sgn b * Zs (w u') (a u')) := by
    intro b; rw [upd_eq, sum_update1 (fun r => ∑ v, r v), sum_rB]
  have hpl := play hP hn T (w u') (hw u') (a u') β (c u')
  have hI := sum_I_ge hP hn T w hw c a u'
  have hle : ∑ v, w u' v ≤ ∑ u, ∑ v, w u v :=
    single_le_sum (f := fun u => ∑ v, w u v) (fun u _ => sum_nonneg fun v _ => hw u v) (mem_univ u')
  rw [bad_arm]
  have h0 := hΦb false
  have h1 := hΦb true
  rw [hψ, hs] at h0 h1
  simp only [sgn, Bool.false_eq_true, if_false, if_true] at h0 h1
  set X := (∑ u, ∑ v, w u v) - ∑ v, w u' v * (if β = a u' v then 1 else 0) +
    (1 / 2) * ((T * ((∑ u, ∑ v, w u v) - ∑ v, w u' v + (∑ v, w u' v + 2 * P.ε * (-1) * Zs (w u') (a u'))) -
      (T * ((1 / 2) * ((∑ u, ∑ v, w u v) - ∑ v, w u' v + (∑ v, w u' v +
          2 * P.ε * (-1) * Zs (w u') (a u'))) + P.ϑ / 4 +
        ((∑ u, gB P T (w u) (c u)) - gB P T (w u') (c u') +
          gB P T (rB P (w u') (a u') false) (c u' + 1))) + 3 * C.n / 2 * ((T : ℝ) * T / P.m))) +
      (T * ((∑ u, ∑ v, w u v) - ∑ v, w u' v + (∑ v, w u' v + 2 * P.ε * 1 * Zs (w u') (a u'))) -
      (T * ((1 / 2) * ((∑ u, ∑ v, w u v) - ∑ v, w u' v + (∑ v, w u' v +
          2 * P.ε * 1 * Zs (w u') (a u'))) + P.ϑ / 4 +
        ((∑ u, gB P T (w u) (c u)) - gB P T (w u') (c u') +
          gB P T (rB P (w u') (a u') true) (c u' + 1))) + 3 * C.n / 2 * ((T : ℝ) * T / P.m)))) -
    ((((T + 1 : ℕ) : ℝ) * (∑ u, ∑ v, w u v) - Ψ C P (T + 1) w c) - Dsum C P T w c a) with hX
  have hX0 : 0 ≤ X := by
    have e : X = ((1 / 2) * ∑ v, w u' v + P.ϑ / 4 + 3 * C.n / 2 * ((2 * T + 1) / P.m) +
        (T + 1) * gB P (T + 1) (w u') (c u') -
        T * ((1 / 2) * (gB P T (rB P (w u') (a u') false) (c u' + 1) +
          gB P T (rB P (w u') (a u') true) (c u' + 1))) + dB P T (w u') (c u') (a u') -
        ∑ v, w u' v * (if β = a u' v then 1 else 0)) +
      ((((T : ℝ) + 1) * ∑ u, gB P (T + 1) (w u) (c u) - T * ∑ u, gB P T (w u) (c u) +
        ∑ u, dB P T (w u) (c u) (a u)) -
        (((T : ℝ) + 1) * gB P (T + 1) (w u') (c u') - T * gB P T (w u') (c u') +
          dB P T (w u') (c u') (a u'))) +
      (1 / 2) * ((∑ u, ∑ v, w u v) - ∑ v, w u' v) := by
      rw [hX]; unfold Ψ Dsum; push_cast; ring
    rw [e]
    linarith
  have := mul_nonneg hP.ε0 hX0
  rw [Fintype.sum_bool]
  rw [hX] at this
  linarith

/-- The induction over the horizon. -/
theorem induct (hP : P.Ok) (hC : 64 / P.q * Real.exp (-(P.q / 8)) ≤ P.Cc ∨ (C.n : ℝ) ≤ P.q) (hn : 0 < C.n) (T : ℕ) :
    ∀ π : Learner K N, IsLearner π → ∀ w : Fin C.k → Fin C.n → ℝ, (∀ u v, 0 ≤ w u v) →
      ∀ c : Fin C.k → ℕ, P.ε * (T * (∑ u, ∑ v, w u v) - Ψ C P T w c) ≤ Φ C P.ε T π w := by
  induction T with
  | zero =>
    intro π _ w _ c
    simp [Ψ, Φ, Val, expLoss]
  | succ T ih =>
    intro π hπ w hw c
    have h1 := Φ_succ_ge P.ε hP.ε0 hP.ε1 T π hπ w hw
    have key : ∀ a : Adv C, ∀ i : Fin K,
        P.ε * (((T + 1 : ℕ) : ℝ) * (∑ u, ∑ v, w u v) - Ψ C P (T + 1) w c) - P.ε * Dsum C P T w c a ≤
          P.ε * ((∑ u, ∑ v, w u v) - bad C w a i) + next C P.ε T π w a i := by
      intro a i
      rcases hd : dec C i with _ | ⟨u', β⟩
      · have hn' := ih (shift π (adv C a) (i, true)) (isLearner_shift hπ _ _) w hw c
        have hps := psi_idle hP hn T w hw c a
        simp only [next, hd, bad_none w a hd]
        have := mul_le_mul_of_nonneg_left hps hP.ε0
        push_cast
        nlinarith
      · have hi := eq_arm_of_dec hd
        simp only at hi
        subst hi
        simp only [next, dec_arm]
        exact step_some hP hn T w hw c a u' β _ fun b =>
          ih _ (isLearner_shift hπ _ _) _
            (fun u v => by
              rw [upd_eq, Function.update_apply]
              split_ifs with h
              · subst h
                have := hw u v
                have : 0 ≤ 1 + 2 * P.ε * sgn (decide (b = a u v)) := by
                  have := hP.ε1; have := hP.ε0
                  cases decide (b = a u v) <;> simp [sgn] <;> linarith
                exact mul_nonneg (hw u v) this
              · exact hw u v) _
    set X := P.ε * (((T + 1 : ℕ) : ℝ) * (∑ u, ∑ v, w u v) - Ψ C P (T + 1) w c)
    have hD := avg_Dsum hP hC T w c
    have h2 : ∀ a : Adv C, (∏ _u : Fin C.k, ((1 : ℝ) / 2) ^ C.n) * (X - P.ε * Dsum C P T w c a) ≤
        (∏ _u : Fin C.k, ((1 : ℝ) / 2) ^ C.n) * ∑ i : Fin K, π [adv C a] [] i *
          (P.ε * ((∑ u, ∑ v, w u v) - bad C w a i) + next C P.ε T π w a i) := by
      intro a
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hs := (hπ [adv C a] []).2
      calc X - P.ε * Dsum C P T w c a = ∑ i : Fin K, π [adv C a] [] i * (X - P.ε * Dsum C P T w c a) := by
            rw [← sum_mul, hs, one_mul]
        _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (key a i) ((hπ [adv C a] []).1 i)
    have h3 := sum_le_sum fun a (_ : a ∈ univ) => h2 a
    have e : ∑ a : Adv C, (∏ _u : Fin C.k, ((1 : ℝ) / 2) ^ C.n) * (X - P.ε * Dsum C P T w c a) =
        X - P.ε * ∑ a : Adv C, (∏ _u : Fin C.k, ((1 : ℝ) / 2) ^ C.n) * Dsum C P T w c a := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, sumA0, one_mul, mul_sum]
      congr 1; exact sum_congr rfl fun a _ => by ring
    rw [e] at h3
    have := mul_nonneg hP.ε0 (neg_nonneg.2 hD)
    push_cast at h3 ⊢
    nlinarith

end OMA.Bandit

/-! From the potential bound to an instance with large regret. -/

namespace OMA.Bandit
open OMA.S_minimax_regret_bandits_expert_advice_oblivious_adversary
open Finset

variable {K N : ℕ}

lemma W_pos (C : Cfg K N) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) (u : Fin C.k) (v : Fin C.n)
    (x : Rd C) : 0 < W C ε u v x := by
  unfold W U
  have : 0 < 1 + 2 * ε * sgn (decide (x.2 u = x.1 u v)) := by
    cases decide (x.2 u = x.1 u v) <;> simp [sgn] <;> linarith
  positivity

lemma exists_regret (C : Cfg K N) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) (T : ℕ) (π : Learner K N)
    (u : Fin C.k) (v : Fin C.n) (R : ℝ) (h : R ≤ Val C ε T π u v) :
    ∃ (e : ℕ → Fin N → Fin K) (ℓ : ℕ → Fin K → Bool), R ≤ regret K N T π e ℓ := by
  by_contra hne
  push Not at hne
  unfold Val at h
  have hlt : ∑ ω : Fin T → Rd C, (∏ t, W C ε u v (ω t)) *
      (expLoss T π (eω ω) (ℓω ω) - ∑ t : Fin T, lossVal (ℓω ω t.val (eω ω t.val (expert C u v)))) <
      ∑ ω : Fin T → Rd C, (∏ t, W C ε u v (ω t)) * R := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro ω _
    apply mul_lt_mul_of_pos_left _ (prod_pos fun t _ => W_pos C ε hε0 hε u v (ω t))
    have h1 := sum_lossVal_le T π (eω ω) (ℓω ω) (expert C u v)
    have h2 := hne (eω ω) (ℓω ω)
    linarith
  rw [← sum_mul, sum_prod_W, one_mul] at hlt
  linarith

lemma gB_one (P : Pm) (hm : 0 < P.m) {n : ℕ} (hn : 0 < n) (T : ℕ) :
    gB P T (fun _ : Fin n => (1 : ℝ)) 0 = n * ρ P ^ P.m / (4 * P.ϑ) +
      (P.q * (ρ P ^ P.m - 1) + 4 * P.ε ^ 2 * P.Cc * T * ρ P ^ P.m) / 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [gB, if_pos hm, Nat.sub_zero, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_zero, zero_div, mul_zero, add_zero, div_self hn', sub_self]
  field_simp
  ring

lemma psi_one (C : Cfg K N) (P : Pm) (T : ℕ) :
    Ψ C P T (fun _ _ => 1) (fun _ => 0) = T * ((1 / 2) * (C.k * C.n) + P.ϑ / 4 +
      C.k * gB P T (fun _ : Fin C.n => (1 : ℝ)) 0) + 3 * C.n / 2 * ((T : ℝ) * T / P.m) := by
  simp only [Ψ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem lower (C : Cfg K N) (P : Pm) (hP : P.Ok) (hε : P.ε < 1 / 2)
    (hC : 64 / P.q * Real.exp (-(P.q / 8)) ≤ P.Cc ∨ (C.n : ℝ) ≤ P.q) (hn : 0 < C.n) (T : ℕ) (π : Learner K N)
    (hπ : IsLearner π) (R : ℝ)
    (hR : R * (C.k * C.n) ≤ P.ε * (T * (C.k * C.n) - Ψ C P T (fun _ _ => 1) (fun _ => 0))) :
    ∃ (e : ℕ → Fin N → Fin K) (ℓ : ℕ → Fin K → Bool), R ≤ regret K N T π e ℓ := by
  have hi := induct (C := C) hP hC hn T π hπ (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ => 0)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hi
  by_contra hne
  push Not at hne
  have hv : ∀ u v, Val C P.ε T π u v < R := fun u v => by
    by_contra h
    push Not at h
    obtain ⟨e, ℓ, h'⟩ := exists_regret C P.ε hP.ε0 hε T π u v R h
    exact absurd (hne e ℓ) (not_lt.2 h')
  have hk : Nonempty (Fin C.k) := ⟨⟨0, C.hk⟩⟩
  have hn' : Nonempty (Fin C.n) := ⟨⟨0, hn⟩⟩
  have hlt : Φ C P.ε T π (fun _ _ => 1) < ∑ _u : Fin C.k, ∑ _v : Fin C.n, R := by
    unfold Φ
    exact sum_lt_sum_of_nonempty univ_nonempty fun u _ =>
      sum_lt_sum_of_nonempty univ_nonempty fun v _ => by rw [one_mul]; exact hv u v
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  nlinarith

end OMA.Bandit

/-! The arithmetic of the constants. -/

namespace OMA.Bandit

lemma exp_sub_one_le (x : ℝ) (hx : 0 ≤ x) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x]

/-- `a L ≤ exp (a L)`. -/
lemma le_exp_self (y : ℝ) : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]

lemma log_four_gt : 1.3862 < Real.log 4 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h]; linarith [Real.log_two_gt_d9]

lemma arith (k n T m R q e2 Cc L : ℝ) (hk : 1 ≤ k) (hT : 0 < T) (hm : 0 < m)
    (hkm : 32 * T ≤ k * m) (hL : Real.exp L = n) (hn : 4 ≤ n) (hR1 : 1 ≤ R)
    (hR : R ≤ Real.exp (L / 100)) (hq : 0 ≤ q) (hq3 : q ≤ 8 * Real.exp (L / 3))
    (hE0 : 0 ≤ e2 * Cc * T) (hE : e2 * Cc * T ≤ L / 1100) :
    T * ((1 / 2) * (k * n) + (k * n / 2) / 4 +
      k * (n * R / (4 * (k * n / 2)) + (q * (R - 1) + 4 * e2 * Cc * T * R) / 2)) +
      3 * n / 2 * (T * T / m) ≤ 9 / 10 * (T * (k * n)) := by
  have hn0 : 0 < n := by linarith
  have hk0 : 0 < k := by linarith
  have hL0 : 1.3862 < L := by
    have : Real.log 4 ≤ Real.log n := Real.log_le_log (by norm_num) hn
    rw [← hL, Real.log_exp] at this
    linarith [log_four_gt]
  -- `R ≤ 0.302 n`
  have hA : R ≤ 0.302 * n := by
    have e : Real.exp (L / 100) * Real.exp (99 / 100 * L) = n := by
      rw [← Real.exp_add, ← hL]; congr 1; ring
    have h1 : 3.3139 ≤ Real.exp (99 / 100 * L) := by
      have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1.3723 by norm_num)
      have h3 : Real.exp 1.3723 ≤ Real.exp (99 / 100 * L) := Real.exp_le_exp.2 (by linarith)
      nlinarith
    have h4 := Real.exp_pos (L / 100)
    nlinarith
  -- `q (R - 1) ≤ 0.122 n`
  have hB : q * (R - 1) ≤ 0.122 * n := by
    have h1 : R - 1 ≤ L / 100 * Real.exp (L / 100) := by
      have := exp_sub_one_le (L / 100) (by linarith); linarith
    have h2 : q * (R - 1) ≤ 8 * Real.exp (L / 3) * (L / 100 * Real.exp (L / 100)) :=
      mul_le_mul hq3 h1 (by linarith) (by positivity)
    have e : Real.exp (L / 3) * Real.exp (L / 100) * Real.exp (197 / 300 * L) = n := by
      rw [← Real.exp_add, ← Real.exp_add, ← hL]; congr 1; ring
    have h3 : 197 / 300 * L ≤ Real.exp (197 / 300 * L) := le_exp_self _
    have h5 : 0 ≤ Real.exp (L / 3) * Real.exp (L / 100) := by positivity
    have h6 : 8 * Real.exp (L / 3) * (L / 100 * Real.exp (L / 100)) ≤ 0.122 * n := by
      rw [← e]
      have : 8 / 100 * L ≤ 0.122 * Real.exp (197 / 300 * L) := by nlinarith
      nlinarith
    linarith
  -- `4 e2 Cc T R ≤ 0.004 n`
  have hC : 4 * e2 * Cc * T * R ≤ 0.004 * n := by
    have h1 : 4 * e2 * Cc * T * R ≤ 4 * (L / 1100) * Real.exp (L / 100) := by
      have : 4 * e2 * Cc * T * R = 4 * (e2 * Cc * T) * R := by ring
      rw [this]
      exact mul_le_mul (by linarith) hR (by linarith) (by linarith)
    have e : Real.exp (L / 100) * Real.exp (99 / 100 * L) = n := by
      rw [← Real.exp_add, ← hL]; congr 1; ring
    have h3 : 99 / 100 * L ≤ Real.exp (99 / 100 * L) := le_exp_self _
    have h4 := Real.exp_pos (L / 100)
    have : 4 * (L / 1100) ≤ 0.004 * Real.exp (99 / 100 * L) := by nlinarith
    nlinarith
  -- the last term
  have hD : 3 * n / 2 * (T * T / m) ≤ 3 / 64 * (T * (k * n)) := by
    have : T * T / m ≤ T * k / 32 := by
      rw [div_le_iff₀ hm]; nlinarith
    have h := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 3 * n / 2)
    linarith
  have hs : k * (n * R / (4 * (k * n / 2))) = R / 2 := by field_simp; ring
  rw [mul_add k, hs]
  have hkn : n ≤ k * n := by nlinarith
  have hin : (1 / 2) * (k * n) + (k * n / 2) / 4 +
      (R / 2 + k * ((q * (R - 1) + 4 * e2 * Cc * T * R) / 2)) ≤ 8391 / 10000 * (k * n) := by
    have : k * ((q * (R - 1) + 4 * e2 * Cc * T * R) / 2) ≤ k * (0.126 * n / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hk0.le
    nlinarith
  have := mul_le_mul_of_nonneg_left hin hT.le
  nlinarith

end OMA.Bandit

/-! Many experts per arm in the weaker sense `(20 log K) ^ 10 ≤ (N / K) ^ 9`: the proof of `h1_main` with the
bound `q ≤ (2/5) n ^ (9/10)` in place of `q ≤ 8 n ^ (1/3)`. -/

namespace OMA.Bandit
open OMA.S_minimax_regret_bandits_expert_advice_oblivious_adversary

lemma arith3 (k n T m R q e2 Cc L : ℝ) (hk : 1 ≤ k) (hT : 0 < T) (hm : 0 < m)
    (hkm : 32 * T ≤ k * m) (hL : Real.exp L = n) (hn : 4 ≤ n) (hR1 : 1 ≤ R)
    (hR : R ≤ Real.exp (L / 100)) (hq : 0 ≤ q) (hq3 : q ≤ 2 / 5 * Real.exp (9 / 10 * L))
    (hE0 : 0 ≤ e2 * Cc * T) (hE : e2 * Cc * T ≤ L / 1100) :
    T * ((1 / 2) * (k * n) + (k * n / 2) / 4 +
      k * (n * R / (4 * (k * n / 2)) + (q * (R - 1) + 4 * e2 * Cc * T * R) / 2)) +
      3 * n / 2 * (T * T / m) ≤ 9 / 10 * (T * (k * n)) := by
  have hn0 : 0 < n := by linarith
  have hk0 : 0 < k := by linarith
  have hL0 : 1.3862 < L := by
    have : Real.log 4 ≤ Real.log n := Real.log_le_log (by norm_num) hn
    rw [← hL, Real.log_exp] at this
    linarith [log_four_gt]
  -- `R ≤ 0.302 n`
  have hA : R ≤ 0.302 * n := by
    have e : Real.exp (L / 100) * Real.exp (99 / 100 * L) = n := by
      rw [← Real.exp_add, ← hL]; congr 1; ring
    have h1 : 3.3139 ≤ Real.exp (99 / 100 * L) := by
      have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1.3723 by norm_num)
      have h3 : Real.exp 1.3723 ≤ Real.exp (99 / 100 * L) := Real.exp_le_exp.2 (by linarith)
      nlinarith
    have h4 := Real.exp_pos (L / 100)
    nlinarith
  -- `q (R - 1) ≤ 0.122 n`
  have hB : q * (R - 1) ≤ 0.122 * n := by
    have h1 : R - 1 ≤ L / 100 * Real.exp (L / 100) := by
      have := exp_sub_one_le (L / 100) (by linarith); linarith
    have h2 : q * (R - 1) ≤ 2 / 5 * Real.exp (9 / 10 * L) * (L / 100 * Real.exp (L / 100)) :=
      mul_le_mul hq3 h1 (by linarith) (by positivity)
    have e : Real.exp (9 / 10 * L) * Real.exp (L / 100) * Real.exp (9 / 100 * L) = n := by
      rw [← Real.exp_add, ← Real.exp_add, ← hL]; congr 1; ring
    have h3 : 9 / 100 * L ≤ Real.exp (9 / 100 * L) := le_exp_self _
    have h5 : 0 ≤ Real.exp (9 / 10 * L) * Real.exp (L / 100) := by positivity
    have h6 : 2 / 5 * Real.exp (9 / 10 * L) * (L / 100 * Real.exp (L / 100)) ≤ 0.122 * n := by
      rw [← e]
      have : 2 / 5 * (L / 100) ≤ 0.122 * Real.exp (9 / 100 * L) := by nlinarith
      nlinarith
    linarith
  -- `4 e2 Cc T R ≤ 0.004 n`
  have hC : 4 * e2 * Cc * T * R ≤ 0.004 * n := by
    have h1 : 4 * e2 * Cc * T * R ≤ 4 * (L / 1100) * Real.exp (L / 100) := by
      have : 4 * e2 * Cc * T * R = 4 * (e2 * Cc * T) * R := by ring
      rw [this]
      exact mul_le_mul (by linarith) hR (by linarith) (by linarith)
    have e : Real.exp (L / 100) * Real.exp (99 / 100 * L) = n := by
      rw [← Real.exp_add, ← hL]; congr 1; ring
    have h3 : 99 / 100 * L ≤ Real.exp (99 / 100 * L) := le_exp_self _
    have h4 := Real.exp_pos (L / 100)
    have : 4 * (L / 1100) ≤ 0.004 * Real.exp (99 / 100 * L) := by nlinarith
    nlinarith
  -- the last term
  have hD : 3 * n / 2 * (T * T / m) ≤ 3 / 64 * (T * (k * n)) := by
    have : T * T / m ≤ T * k / 32 := by
      rw [div_le_iff₀ hm]; nlinarith
    have h := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 3 * n / 2)
    linarith
  have hs : k * (n * R / (4 * (k * n / 2))) = R / 2 := by field_simp; ring
  rw [mul_add k, hs]
  have hkn : n ≤ k * n := by nlinarith
  have hin : (1 / 2) * (k * n) + (k * n / 2) / 4 +
      (R / 2 + k * ((q * (R - 1) + 4 * e2 * Cc * T * R) / 2)) ≤ 8391 / 10000 * (k * n) := by
    have : k * ((q * (R - 1) + 4 * e2 * Cc * T * R) / 2) ≤ k * (0.126 * n / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hk0.le
    nlinarith
  have := mul_le_mul_of_nonneg_left hin hT.le
  nlinarith

set_option maxHeartbeats 2000000 in
theorem h2b_main : ∃ c : ℝ, 0 < c ∧ ∀ K N T : ℕ, 2 ≤ K → 2 * K ≤ N →
    (K : ℝ) * Real.log ((N : ℝ) / K) ≤ T → (20 * Real.log K) ^ 10 ≤ ((N : ℝ) / K) ^ 9 →
    ∀ π : List (Fin N → Fin K) → List (Fin K × Bool) → Fin K → ℝ, IsLearner π →
      ∃ (e : ℕ → Fin N → Fin K) (ℓ : ℕ → Fin K → Bool),
        c * Real.sqrt (T * K * Real.log ((N : ℝ) / K)) ≤ regret K N T π e ℓ := by
  refine ⟨1 / 2000, by norm_num, ?_⟩
  intro K N T hK hN hT hlog π hπ
  -- the sizes: `k = K / 2` batches of `n = N / k` experts
  have hk0 : 0 < K / 2 := by omega
  have hkK : K / 2 * 2 ≤ K := Nat.div_mul_le_self K 2
  have hkN : K / 2 * (N / (K / 2)) ≤ N := Nat.mul_div_le N (K / 2)
  have hn4 : 4 ≤ N / (K / 2) := (Nat.le_div_iff_mul_le hk0).2 (by omega)
  have hNlt : N < K / 2 * (N / (K / 2) + 1) := Nat.lt_mul_div_succ N hk0
  have hK3 : K ≤ 3 * (K / 2) := by omega
  have hk1 : K / 2 + 1 ≤ K := by omega
  have hm32 : 32 * T < K / 2 * (32 * T / (K / 2) + 1) := Nat.lt_mul_div_succ (32 * T) hk0
  generalize hkdef : K / 2 = k at hk0 hkK hkN hn4 hNlt hK3 hk1 hm32
  generalize hndef : N / k = n at hkN hn4 hNlt
  generalize hmdef : 32 * T / k + 1 = m at hm32
  have hm0 : 0 < m := hmdef ▸ Nat.succ_pos _
  have hnK : N ≤ n * K := by nlinarith [Nat.mul_le_mul_right n hkK]
  have hnK3 : n * K ≤ 3 * N := by nlinarith [Nat.mul_le_mul_left n hK3]
  let C : Cfg K N := ⟨k, n, hk0, hkK, hkN⟩
  -- real facts
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hk0r : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hkKr : (k : ℝ) * 2 ≤ K := by exact_mod_cast hkK
  have hK3r : (K : ℝ) ≤ 3 * k := by exact_mod_cast hK3
  have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn0r : (0 : ℝ) < n := by linarith
  have hr2 : (2 : ℝ) ≤ (N : ℝ) / K := by
    rw [le_div_iff₀ hKpos]; exact_mod_cast hN
  have hlogr : 0.6931 < Real.log ((N : ℝ) / K) :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hr2)
  have hnr : (N : ℝ) / K ≤ n := by
    rw [div_le_iff₀ hKpos]; exact_mod_cast hnK
  have hn3r : (n : ℝ) ≤ ((N : ℝ) / K) ^ 3 := by
    have h1 : (n : ℝ) ≤ 3 * ((N : ℝ) / K) := by
      rw [← mul_div_assoc, le_div_iff₀ hKpos]; exact_mod_cast hnK3
    have h2 : 0 ≤ (N : ℝ) / K * ((N : ℝ) / K * ((N : ℝ) / K) - 4) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  have hLexp : Real.exp (Real.log n) = n := Real.exp_log hn0r
  have hLr : Real.log ((N : ℝ) / K) ≤ Real.log n := Real.log_le_log (by linarith) hnr
  have hL3 : Real.log n ≤ 3 * Real.log ((N : ℝ) / K) := by
    have := Real.log_le_log hn0r hn3r
    rwa [Real.log_pow] at this
  have hL0 : 0 ≤ Real.log n := by linarith
  generalize hLdef : Real.log n = L at hLexp hLr hL3 hL0
  have hTk : (k : ℝ) ≤ T := by
    nlinarith [mul_le_mul_of_nonneg_left hlogr.le hKpos.le]
  have hT0 : (0 : ℝ) < T := by linarith
  -- the bias `ε`
  have he2 : 0 ≤ 1 / 13200 * k * L / T := by positivity
  have hε2T : Real.sqrt (1 / 13200 * k * L / T) ^ 2 * T = 1 / 13200 * k * L := by
    rw [Real.sq_sqrt he2]; field_simp
  generalize hεdef : Real.sqrt (1 / 13200 * k * L / T) = ε at hε2T
  have hε0 : 0 ≤ ε := by rw [← hεdef]; exact Real.sqrt_nonneg _
  have hεsmall : ε ^ 2 ≤ 1 / 13200 * L := by nlinarith [sq_nonneg ε]
  have hε12 : ε < 1 / 2 := by
    have h1 : ε ^ 2 * (2 * k * Real.log ((N : ℝ) / K)) ≤ ε ^ 2 * T := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg ε); nlinarith
    have h2 : 0 < k * Real.log ((N : ℝ) / K) := by positivity
    have h3 : ε ^ 2 < 1 / 4 := by nlinarith
    nlinarith
  -- the other parameters
  have hl : 0.6931 < Real.log ((k : ℝ) + 1) :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9] : (0.6931 : ℝ) < Real.log 2)
      (Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ k + 1))
  generalize hldef : Real.log ((k : ℝ) + 1) = l at hl
  have hCc : 64 / (8 * l) * Real.exp (-(8 * l / 8)) = 8 / (l * (k + 1)) := by
    have : Real.exp (-(8 * l / 8)) = 1 / ((k : ℝ) + 1) := by
      rw [show 8 * l / 8 = l by ring, Real.exp_neg, ← hldef, Real.exp_log (by positivity)]
      simp
    rw [this]; field_simp; ring
  let P : Pm := ⟨ε, k * n / 2, 8 * l, 64 / (8 * l) * Real.exp (-(8 * l / 8)), m⟩
  have hP : P.Ok := ⟨hε0, hε12.le, div_pos (mul_pos (by linarith) hn0r) two_pos, by linarith,
    mul_nonneg (div_nonneg (by norm_num) (by linarith)) (Real.exp_pos _).le, hm0⟩
  -- `ρ ^ m ≤ exp (L / 100)`
  have hmr : (m : ℝ) ≤ 32 * T / k + 1 := by
    rw [← hmdef]; push_cast
    have := Nat.cast_div_le (α := ℝ) (m := 32 * T) (n := k)
    push_cast at this
    linarith
  have hρ : ρ P ^ P.m ≤ Real.exp (L / 100) := by
    have h1 : ρ P ≤ Real.exp (4 * ε ^ 2) := by
      show 1 + 4 * ε ^ 2 ≤ _
      linarith [Real.add_one_le_exp (4 * ε ^ 2)]
    have h2 : ρ P ^ P.m ≤ Real.exp (m * (4 * ε ^ 2)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by unfold ρ; positivity) h1 m
    refine h2.trans (Real.exp_le_exp.2 ?_)
    have h3 : 32 * T / k * (4 * ε ^ 2) = 128 * (1 / 13200) * L := by
      rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; nlinarith
    have h4 := mul_le_mul_of_nonneg_right hmr (by positivity : (0 : ℝ) ≤ 4 * ε ^ 2)
    nlinarith
  -- `q ≤ 2/5 exp (9 L / 10)`
  have hq3 : 8 * l ≤ 2 / 5 * Real.exp (9 / 10 * L) := by
    have h1 : l ≤ Real.log K := by
      rw [← hldef]; exact Real.log_le_log (by positivity) (by exact_mod_cast hk1)
    have hlK : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
    have e10 : Real.exp (9 / 10 * L) ^ 10 = (n : ℝ) ^ 9 := by
      rw [← Real.exp_nat_mul, ← hLexp, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h2 : (20 * Real.log K) ^ 10 ≤ Real.exp (9 / 10 * L) ^ 10 := by
      rw [e10]; exact hlog.trans (pow_le_pow_left₀ (by linarith) hnr 9)
    have := (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by norm_num : 10 ≠ 0)).1 h2
    linarith
  -- `ε ^ 2 Cc T ≤ L / 1100`
  have hE : ε ^ 2 * (64 / (8 * l) * Real.exp (-(8 * l / 8))) * T ≤ L / 1100 := by
    rw [hCc, show ε ^ 2 * (8 / (l * (k + 1))) * T = (ε ^ 2 * T) * 8 / (l * (k + 1)) by ring, hε2T,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl.le
      (by linarith : (0 : ℝ) ≤ k + 1)) hL0
    nlinarith
  have hE0 : 0 ≤ ε ^ 2 * (64 / (8 * l) * Real.exp (-(8 * l / 8))) * T :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hP.Cc0) hT0.le
  have hkm : 32 * (T : ℝ) ≤ k * m := by exact_mod_cast hm32.le
  -- the potential bound
  have hΨ : Ψ C P T (fun _ _ => 1) (fun _ => 0) ≤ 9 / 10 * (T * (k * n)) := by
    rw [psi_one, gB_one P hm0 (show 0 < C.n from by show 0 < n; omega) T]
    exact arith3 k n T m (ρ P ^ P.m) (8 * l) (ε ^ 2) _ L hk0r hT0 (by exact_mod_cast hm0) hkm hLexp hn4r
      (one_le_pow₀ (ρ_ge_one hP)) hρ (by linarith) hq3 hE0 hE
  obtain ⟨e, ℓ, h⟩ := lower C P hP hε12 (Or.inl le_rfl) (show 0 < C.n from by show 0 < n; omega) T π hπ
    (ε * T / 10) (by
      show ε * T / 10 * (k * n) ≤ ε * (T * (k * n) - Ψ C P T (fun _ _ => 1) (fun _ => 0))
      have := mul_le_mul_of_nonneg_left hΨ hε0
      nlinarith)
  refine ⟨e, ℓ, le_trans ?_ h⟩
  -- `c √(T K log (N/K)) ≤ ε T / 10`
  have hA : 0 ≤ (T : ℝ) * K * Real.log ((N : ℝ) / K) := by positivity
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero), mul_pow,
    Real.sq_sqrt hA]
  have hKL : (K : ℝ) * Real.log ((N : ℝ) / K) ≤ 3 * k * L :=
    mul_le_mul hK3r hLr (by linarith) (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hKL hT0.le
  have h2 : (ε * T / 10) ^ 2 = 1 / 13200 * k * L * T / 100 := by
    rw [div_pow, mul_pow, sq (T : ℝ), ← mul_assoc, hε2T]; norm_num
  rw [h2]
  have h3 : 0 ≤ (T : ℝ) * (k * L) := by positivity
  nlinarith

end OMA.Bandit

theorem OMA.solution : OMA.R_minimax_regret_bandits_expert_advice_oblivious_adversary_R1_H2_R1.H2 :=
  OMA.Bandit.h2b_main
