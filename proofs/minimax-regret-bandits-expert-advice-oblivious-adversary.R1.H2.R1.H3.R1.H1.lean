import OMAReductions.R_minimax_regret_bandits_expert_advice_oblivious_adversary_R1_H2_R1_H3_R1
import Mathlib

-- Step minimax-regret-bandits-expert-advice-oblivious-adversary.R1.H2.R1.H3.R1.H1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/minimax-regret-bandits-expert-advice-oblivious-adversary.R1.H1.lean
-- Credit: @Cameron-Lyons

/-!
# Step `minimax-regret-bandits-expert-advice-oblivious-adversary.R1.H2.R1.H3.R1.H1`

Paired-advice oblivious potential lower bound `c * √(T K log (N / K)) ≤ regret` with `c = 1 / 2000`,
when `2 ≤ K`, `2 * K ≤ N`, `K * log (N / K) ≤ T`, and
`(log K * (log (N / K) + 2) ^ 2) ^ 100 ≤ 100 ^ 100 * (N / K) ^ 99`.

Each of the `k = K / 2` batches contains `p = N / (2 * k)` pairs of experts (`n = 2 * p` experts
per batch) that always advise opposite arms using one fresh fair bit per pair. The signed advice
sum `Z` is a Rademacher sum of the pair differences with variance `D = ∑ (a_j - b_j) ^ 2`, which
starts at `0`. In the potential, `B(S, D, j) = S (ρ ^ j - θ ^ j) + D θ ^ j` is a martingale under
Bayes updates and dominates `D`, while `F(S, D, j) = S (ρ ^ j + θ ^ j - 2) + D (1 - θ ^ j)` drops
by `4 ε ^ 2 D` per play and starts at `n (ρ ^ m + θ ^ m - 2) ≤ n (4 ε ^ 2 m) ^ 2 exp (4 ε ^ 2 m)`.
-/

/-! Plumbing: the first round of a learner, and the recursion of `prob` and of the expected loss. -/

namespace OMA.BanditPaired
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

end OMA.BanditPaired

/-! The paired-advice random instance: `k` batches of `p` pairs (`2 * p` experts per batch), two arms
per batch, one fresh fair advice bit per pair in each round. -/

namespace OMA.BanditPaired
open OMA.S_minimax_regret_bandits_expert_advice_oblivious_adversary
open Finset

/-- The sizes of the paired-advice instance (`k` batches, `p` pairs per batch, `2 * p` experts per batch). -/
structure Cfg (K N : ℕ) where
  k : ℕ
  p : ℕ
  hk : 0 < k
  hK : k * 2 ≤ K
  hN : k * (p * 2) ≤ N

variable {K N : ℕ} (C : Cfg K N)

/-- Advice bits of one round: one fair bit per pair `(u, j)`. -/
abbrev Adv := Fin C.k → Fin C.p → Bool
/-- Correct bits of one round: arm `(u, y u)` has loss `0`, arm `(u, !y u)` loss `1`. -/
abbrev Cor := Fin C.k → Bool
abbrev Rd := Adv C × Cor C
/-- Experts within one batch: pair index `j` and side `σ`. -/
abbrev Exp (p : ℕ) := Fin p × Bool

/-- The bit advised by expert `(u, (j, σ))` under pair advice `a`. -/
def advBit {C : Cfg K N} (a : Adv C) (u : Fin C.k) (v : Exp C.p) : Bool :=
  xor (a u v.1) v.2

def arm (u : Fin C.k) (β : Bool) : Fin K :=
  Fin.castLE C.hK (finProdFinEquiv (u, if β then (1 : Fin 2) else 0))

def pairIdx {p : ℕ} (v : Exp p) : Fin (p * 2) :=
  finProdFinEquiv (v.1, if v.2 then (1 : Fin 2) else 0)

def expert (u : Fin C.k) (v : Exp C.p) : Fin N :=
  Fin.castLE C.hN (finProdFinEquiv (u, pairIdx v))

def adv (a : Adv C) (idx : Fin N) : Fin K :=
  if h : idx.val < C.k * (C.p * 2) then
    let q1 := finProdFinEquiv.symm (⟨idx.val, h⟩ : Fin (C.k * (C.p * 2)))
    let q2 := finProdFinEquiv.symm q1.2
    arm C q1.1 (xor (a q1.1 q2.1) (decide (q2.2 = 1)))
  else arm C ⟨0, C.hk⟩ false

/-- The batch arm `i` belongs to, if any. -/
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

lemma adv_expert (a : Adv C) (u : Fin C.k) (v : Exp C.p) :
    adv C a (expert C u v) = arm C u (advBit a u v) := by
  have h : (expert C u v).val < C.k * (C.p * 2) := (finProdFinEquiv (u, pairIdx v)).isLt
  have e : (⟨(expert C u v).val, h⟩ : Fin (C.k * (C.p * 2))) = finProdFinEquiv (u, pairIdx v) :=
    Fin.ext rfl
  simp only [adv, dif_pos h, e, Equiv.symm_apply_apply, pairIdx, advBit]
  rcases v with ⟨j, σ⟩
  cases σ <;> rfl

/-- The advice sequence of an instance `ω` (extended by a fixed advice after round `T`). -/
def eω {T : ℕ} (ω : Fin T → Rd C) (t : ℕ) : Fin N → Fin K :=
  if h : t < T then adv C (ω ⟨t, h⟩).1 else adv C (fun _ _ => false)

def ℓω {T : ℕ} (ω : Fin T → Rd C) (t : ℕ) : Fin K → Bool :=
  if h : t < T then loss C (ω ⟨t, h⟩).2 else fun _ => false

lemma eω_cons_zero {T : ℕ} (x : Rd C) (ω : Fin T → Rd C) :
    eω (Fin.cons x ω : Fin (T + 1) → Rd C) 0 = adv C x.1 := by
  simp [eω]

lemma ℓω_cons_zero {T : ℕ} (x : Rd C) (ω : Fin T → Rd C) :
    ℓω (Fin.cons x ω : Fin (T + 1) → Rd C) 0 = loss C x.2 := by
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

/-- The uniform weight of one round of paired advice and correct bits. -/
noncomputable def U (_x : Rd C) : ℝ :=
  (∏ _u : Fin C.k, ((1 : ℝ) / 2) ^ C.p) * ∏ _u : Fin C.k, (1 : ℝ) / 2

/-- The weight of one round in world `(u, v)`. -/
noncomputable def W (ε : ℝ) (u : Fin C.k) (v : Exp C.p) (x : Rd C) : ℝ :=
  U C x * (1 + 2 * ε * sgn (decide (x.2 u = advBit x.1 u v)))

/-- Expected loss of the learner minus the loss of expert `(u, v)`, averaged over world `(u, v)`. -/
noncomputable def Val (ε : ℝ) (T : ℕ) (π : Learner K N) (u : Fin C.k) (v : Exp C.p) : ℝ :=
  ∑ ω : Fin T → Rd C, (∏ t, W C ε u v (ω t)) *
    (expLoss T π (eω ω) (ℓω ω) - ∑ t : Fin T, lossVal (ℓω ω t.val (eω ω t.val (expert C u v))))

variable {C}

lemma Val_succ (ε : ℝ) (T : ℕ) (π : Learner K N) (hπ : IsLearner π) (u : Fin C.k) (v : Exp C.p)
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

end OMA.BanditPaired

/-! Marginals of product weights, and the change of measure: the world-averaged value `Φ` after one round. -/

namespace OMA.BanditPaired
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

lemma pA_sum (p : ℕ) : ∑ _s : Fin p → Bool, ((1 : ℝ) / 2) ^ p = 1 := by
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

lemma sumA1 {k p : ℕ} (u : Fin k) (f : (Fin p → Bool) → ℝ) :
    ∑ a : Fin k → Fin p → Bool, (∏ _i : Fin k, ((1 : ℝ) / 2) ^ p) * f (a u) =
      ∑ s : Fin p → Bool, ((1 : ℝ) / 2) ^ p * f s :=
  sum_eval (fun _ => ((1 : ℝ) / 2) ^ p) (pA_sum p) u f

lemma sumA0 {k p : ℕ} : ∑ _a : Fin k → Fin p → Bool, ∏ _i : Fin k, ((1 : ℝ) / 2) ^ p = 1 :=
  sum_prod_one (fun _ => ((1 : ℝ) / 2) ^ p) (pA_sum p)

variable {K N : ℕ} {C : Cfg K N}

lemma sgn_sum (c : Bool) (ε : ℝ) :
    (1 / 2 : ℝ) * ((1 + 2 * ε * sgn (decide (false = c))) + (1 + 2 * ε * sgn (decide (true = c)))) = 1 := by
  cases c <;> simp [sgn] <;> ring

lemma sum_W (ε : ℝ) (u : Fin C.k) (v : Exp C.p) : ∑ x : Rd C, W C ε u v x = 1 := by
  rw [Fintype.sum_prod_type]
  have : ∀ a : Adv C, ∑ y : Cor C, W C ε u v (a, y) = ∏ _u : Fin C.k, ((1 : ℝ) / 2) ^ C.p :=
    fun a => by
      simp only [W, U, mul_assoc (∏ _u : Fin C.k, ((1 : ℝ) / 2) ^ C.p)]
      rw [← mul_sum, sumY1 u (fun b => 1 + 2 * ε * sgn (decide (b = advBit a u v))), sgn_sum, mul_one]
  simp only [this]
  exact sumA0

lemma sum_prod_W (ε : ℝ) (u : Fin C.k) (v : Exp C.p) (T : ℕ) :
    ∑ ω : Fin T → Rd C, ∏ t, W C ε u v (ω t) = 1 := by
  rw [← Fintype.prod_sum]; simp [sum_W]

variable (C)

noncomputable def Φ (ε : ℝ) (T : ℕ) (π : Learner K N) (w : Fin C.k → Exp C.p → ℝ) : ℝ :=
  ∑ u, ∑ v, w u v * Val C ε T π u v

/-- Total weight of the worlds whose special expert agrees with the arm played. -/
noncomputable def bad (w : Fin C.k → Exp C.p → ℝ) (a : Adv C) (i : Fin K) : ℝ :=
  ∑ u, ∑ v, w u v * (if i = arm C u (advBit a u v) then 1 else 0)

/-- Bayes update of the world weights after batch `u'` was played and its correct bit was `b`. -/
noncomputable def upd (ε : ℝ) (w : Fin C.k → Exp C.p → ℝ) (a : Adv C) (u' : Fin C.k) (b : Bool) :
    Fin C.k → Exp C.p → ℝ :=
  fun u v => if u = u' then w u v * (1 + 2 * ε * sgn (decide (b = advBit a u v))) else w u v

noncomputable def next (ε : ℝ) (T : ℕ) (π : Learner K N) (w : Fin C.k → Exp C.p → ℝ) (a : Adv C)
    (i : Fin K) : ℝ :=
  match dec C i with
  | some q => (1 / 2) * ∑ b : Bool, Φ C ε T (shift π (adv C a) (i, xor q.2 b)) (upd C ε w a q.1 b)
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
lemma inst_regret (ε : ℝ) (hε : 0 ≤ ε) (_hε' : ε ≤ 1 / 2) (a : Adv C) (i : Fin K) (u : Fin C.k)
    (v : Exp C.p) :
    ∑ y : Cor C, (∏ _u : Fin C.k, (1 : ℝ) / 2) * ((1 + 2 * ε * sgn (decide (y u = advBit a u v))) *
      (lossVal (loss C y i) - lossVal (loss C y (adv C a (expert C u v))))) ≥
      ε * (1 - if i = arm C u (advBit a u v) then 1 else 0) := by
  simp only [adv_expert, loss_arm]
  rcases hd : dec C i with _ | ⟨u', β⟩
  · simp only [loss_none _ hd, if_neg (dec_none_ne hd u (advBit a u v))]
    rw [sumY1 u (fun b => (1 + 2 * ε * sgn (decide (b = advBit a u v))) *
      (lossVal true - lossVal (xor (advBit a u v) b)))]
    cases advBit a u v <;> simp [sgn, lossVal] <;> linarith
  · have hi := eq_arm_of_dec hd
    simp only at hi
    subst hi
    simp only [loss_arm]
    by_cases hu : u' = u
    · subst hu
      rw [sumY1 u' (fun b => (1 + 2 * ε * sgn (decide (b = advBit a u' v))) *
        (lossVal (xor β b) - lossVal (xor (advBit a u' v) b)))]
      by_cases hb : β = advBit a u' v
      · rw [if_pos (by rw [hb])]; rw [← hb]; simp
      · rw [if_neg (fun h => hb (arm_inj h).2)]
        cases hc : advBit a u' v <;> cases β <;> simp_all [sgn, lossVal] <;> linarith
    · rw [if_neg (fun h => hu (arm_inj h).1)]
      have e1 : ∀ y : Cor C, (∏ _u : Fin C.k, (1 : ℝ) / 2) * ((1 + 2 * ε * sgn (decide (y u = advBit a u v))) *
          (lossVal (xor β (y u')) - lossVal (xor (advBit a u v) (y u)))) =
          (∏ _u : Fin C.k, (1 : ℝ) / 2) * ((1 + 2 * ε * sgn (decide (y u = advBit a u v))) *
            lossVal (xor β (y u'))) -
          (∏ _u : Fin C.k, (1 : ℝ) / 2) * ((1 + 2 * ε * sgn (decide (y u = advBit a u v))) *
            lossVal (xor (advBit a u v) (y u))) := fun y => by ring
      simp only [e1, sum_sub_distrib]
      rw [sumY2 u u' (Ne.symm hu) (fun b => 1 + 2 * ε * sgn (decide (b = advBit a u v)))
        (fun b => lossVal (xor β b)),
        sumY1 u (fun b => (1 + 2 * ε * sgn (decide (b = advBit a u v))) * lossVal (xor (advBit a u v) b)),
        sgn_sum]
      cases advBit a u v <;> cases β <;> simp [sgn, lossVal] <;> linarith

/-- The value part: averaging over the correct bits turns the world weights into their Bayes update. -/
lemma value_part (ε : ℝ) (T : ℕ) (π : Learner K N) (w : Fin C.k → Exp C.p → ℝ) (a : Adv C)
    (i : Fin K) :
    ∑ u, ∑ v, w u v * ∑ y : Cor C, (∏ _u : Fin C.k, (1 : ℝ) / 2) *
      ((1 + 2 * ε * sgn (decide (y u = advBit a u v))) *
        Val C ε T (shift π (adv C a) (i, loss C y i)) u v) = next C ε T π w a i := by
  rcases hd : dec C i with _ | ⟨u', β⟩
  · simp only [next, hd, loss_none _ hd, Φ]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [sumY1 u (fun b => (1 + 2 * ε * sgn (decide (b = advBit a u v))) *
      Val C ε T (shift π (adv C a) (i, true)) u v)]
    linear_combination (w u v * Val C ε T (shift π (adv C a) (i, true)) u v) * sgn_sum (advBit a u v) ε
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
      rw [sumY1 u (fun b => (1 + 2 * ε * sgn (decide (b = advBit a u v))) *
        Val C ε T (shift π (adv C a) (arm C u β, xor β b)) u v)]
      rw [if_pos rfl, if_pos rfl]
      ring
    · rw [sumY2 u u' hu (fun b => 1 + 2 * ε * sgn (decide (b = advBit a u v)))
        (fun b => Val C ε T (shift π (adv C a) (arm C u' β, xor β b)) u v), sgn_sum]
      simp only [if_neg hu]
      ring

/-- One round of the change of measure. -/
theorem Φ_succ_ge (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) (T : ℕ) (π : Learner K N) (hπ : IsLearner π)
    (w : Fin C.k → Exp C.p → ℝ) (hw : ∀ u v, 0 ≤ w u v) :
    Φ C ε (T + 1) π w ≥ ∑ a : Adv C, (∏ _u : Fin C.k, ((1 : ℝ) / 2) ^ C.p) *
      ∑ i : Fin K, π [adv C a] [] i *
        (ε * ((∑ u, ∑ v, w u v) - bad C w a i) + next C ε T π w a i) := by
  have e1 : Φ C ε (T + 1) π w = ∑ a : Adv C, (∏ _u : Fin C.k, ((1 : ℝ) / 2) ^ C.p) *
      ∑ i : Fin K, π [adv C a] [] i *
        ∑ u, ∑ v, w u v * ∑ y : Cor C, (∏ _u : Fin C.k, (1 : ℝ) / 2) *
          ((1 + 2 * ε * sgn (decide (y u = advBit a u v))) *
            (lossVal (loss C y i) - lossVal (loss C y (adv C a (expert C u v))) +
              Val C ε T (shift π (adv C a) (i, loss C y i)) u v)) := by
    have hRd : ∀ f : Rd C → ℝ, ∑ x : Rd C, f x = ∑ a : Adv C, ∑ y : Cor C, f (a, y) :=
      fun _ => Fintype.sum_prod_type _
    simp only [Φ, Val_succ ε T π hπ _ _ (sum_prod_W ε _ _ T), hRd, W, U, mul_sum]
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
      ((1 + 2 * ε * sgn (decide (y u = advBit a u v))) *
        (lossVal (loss C y i) - lossVal (loss C y (adv C a (expert C u v))) +
          Val C ε T (shift π (adv C a) (i, loss C y i)) u v)) =
      w u v * ∑ y : Cor C, (∏ _u : Fin C.k, (1 : ℝ) / 2) * ((1 + 2 * ε * sgn (decide (y u = advBit a u v))) *
        (lossVal (loss C y i) - lossVal (loss C y (adv C a (expert C u v))))) +
      w u v * ∑ y : Cor C, (∏ _u : Fin C.k, (1 : ℝ) / 2) *
        ((1 + 2 * ε * sgn (decide (y u = advBit a u v))) * Val C ε T (shift π (adv C a) (i, loss C y i)) u v) := by
    intro u v; rw [← mul_add, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun y _ => by ring)
  simp only [split, sum_add_distrib, value_part]
  have hr : ∑ u, ∑ v, w u v * (ε * (1 - if i = arm C u (advBit a u v) then 1 else 0)) ≤
      ∑ u, ∑ v, w u v * ∑ y : Cor C, (∏ _u : Fin C.k, (1 : ℝ) / 2) *
        ((1 + 2 * ε * sgn (decide (y u = advBit a u v))) *
          (lossVal (loss C y i) - lossVal (loss C y (adv C a (expert C u v))))) :=
    sum_le_sum fun u _ => sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (inst_regret ε hε hε' a i u v) (hw u v)
  have hb : ∑ u, ∑ v, w u v * (ε * (1 - if i = arm C u (advBit a u v) then 1 else 0)) =
      ε * ((∑ u, ∑ v, w u v) - bad C w a i) := by
    simp only [bad, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  linarith

end OMA.BanditPaired

/-! Averages over the fresh paired advice of one batch: Rademacher sum `Z = ∑ (a_j - b_j) sgn (s j)`,
variance `D = ∑ (a_j - b_j) ^ 2`, and sub-Gaussian tail. -/

namespace OMA.BanditPaired
open Finset Real

/-- Pair difference of weights in pair `j`. -/
def diff {p : ℕ} (r : Exp p → ℝ) (j : Fin p) : ℝ := r (j, false) - r (j, true)

/-- Sum of squared weights in one batch (`2 * p` experts). -/
def Ssum {p : ℕ} (r : Exp p → ℝ) : ℝ := ∑ v : Exp p, r v ^ 2

/-- Pair-difference variance `D = ∑_j (r (j, false) - r (j, true)) ^ 2`. -/
def Dvar {p : ℕ} (r : Exp p → ℝ) : ℝ := ∑ j : Fin p, diff r j ^ 2

/-- Rademacher sum for a vector of length `p`. -/
noncomputable def Zrad {p : ℕ} (d : Fin p → ℝ) (s : Fin p → Bool) : ℝ := ∑ j, d j * sgn (s j)

/-- Signed advice sum of one paired batch. -/
noncomputable def Zs {p : ℕ} (r : Exp p → ℝ) (s : Fin p → Bool) : ℝ := Zrad (diff r) s

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

lemma half_sgn_sum : ∑ c : Bool, (1 : ℝ) / 2 * sgn c = 0 := by simp [sgn]

lemma prod_half (p : ℕ) : (∏ _i : Fin p, (1 : ℝ) / 2) = ((1 : ℝ) / 2) ^ p := by simp

lemma Ssum_nonneg {p : ℕ} (r : Exp p → ℝ) : 0 ≤ Ssum r :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma Dvar_nonneg {p : ℕ} (r : Exp p → ℝ) : 0 ≤ Dvar r :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma Dvar_le_two_Ssum {p : ℕ} (r : Exp p → ℝ) : Dvar r ≤ 2 * Ssum r := by
  unfold Dvar Ssum diff
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Fintype.sum_bool]
  nlinarith [sq_nonneg (r (j, false) + r (j, true))]

lemma avg_Zrad_sq {p : ℕ} (d : Fin p → ℝ) :
    ∑ s : Fin p → Bool, ((1 : ℝ) / 2) ^ p * Zrad d s ^ 2 = ∑ j, d j ^ 2 := by
  have h1 : ∀ s : Fin p → Bool, ((1 : ℝ) / 2) ^ p * Zrad d s ^ 2 =
      ∑ v, ∑ v', d v * d v' * ((∏ _i : Fin p, (1 : ℝ) / 2) * (sgn (s v) * sgn (s v'))) := by
    intro s
    rw [prod_half, Zrad, sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun v _ => by rw [mul_sum]; exact sum_congr rfl fun v' _ => by ring
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm, ← Finset.add_sum_erase _ _ (mem_univ v)]
  have hv : ∑ s : Fin p → Bool, d v * d v * ((∏ _i : Fin p, (1 : ℝ) / 2) * (sgn (s v) * sgn (s v))) =
      d v ^ 2 := by
    simp only [sgn_sq, mul_one, ← mul_sum]
    rw [sum_prod_one (fun _ : Bool => (1 : ℝ) / 2) half_sum]; ring
  have hv' : ∀ v' ∈ univ.erase v, ∑ s : Fin p → Bool,
      d v * d v' * ((∏ _i : Fin p, (1 : ℝ) / 2) * (sgn (s v) * sgn (s v'))) = 0 := by
    intro v' hv'
    rw [← mul_sum, sum_eval2 (fun _ : Bool => (1 : ℝ) / 2) half_sum v v'
      (Ne.symm (mem_erase.1 hv').1) sgn sgn, half_sgn_sum]
    ring
  rw [hv, sum_eq_zero hv', add_zero]

lemma avg_Z_sq {p : ℕ} (r : Exp p → ℝ) :
    ∑ s : Fin p → Bool, ((1 : ℝ) / 2) ^ p * Zs r s ^ 2 = Dvar r :=
  avg_Zrad_sq (diff r)

lemma avg_exp {p : ℕ} (d : Fin p → ℝ) (μ : ℝ) :
    ∑ s : Fin p → Bool, ((1 : ℝ) / 2) ^ p * exp (μ * Zrad d s) ≤ exp (μ ^ 2 * (∑ v, d v ^ 2) / 2) := by
  have h1 : ∀ s : Fin p → Bool, ((1 : ℝ) / 2) ^ p * exp (μ * Zrad d s) =
      ∏ v, ((1 : ℝ) / 2 * exp (μ * d v * sgn (s v))) := by
    intro s
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Zrad, mul_sum, exp_sum]
    congr 1; exact prod_congr rfl fun v _ => by ring_nf
  simp only [h1]
  rw [← Fintype.prod_sum (fun v c => (1 : ℝ) / 2 * exp (μ * d v * sgn c))]
  have h2 : ∀ v, ∑ c : Bool, (1 : ℝ) / 2 * exp (μ * d v * sgn c) = cosh (μ * d v) := by
    intro v; rw [Fintype.sum_bool, cosh_eq]; simp [sgn]; ring
  simp only [h2]
  calc ∏ v, cosh (μ * d v) ≤ ∏ v, exp ((μ * d v) ^ 2 / 2) :=
        prod_le_prod (fun v _ => (cosh_pos _).le) fun v _ => cosh_le_exp_half_sq _
    _ = exp (μ ^ 2 * (∑ v, d v ^ 2) / 2) := by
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

/-- The tail of `Z ^ 2` above `q D`, averaged over the paired advice, is at most `64 / q · exp (-q/8) · D`. -/
lemma avg_tail {p : ℕ} (r : Exp p → ℝ) (q : ℝ) (hq : 0 < q) :
    ∑ s : Fin p → Bool, ((1 : ℝ) / 2) ^ p *
      (if q * Dvar r < Zs r s ^ 2 then Zs r s ^ 2 else 0) ≤
      64 / q * exp (-(q / 8)) * Dvar r := by
  set d := diff r
  change ∑ s : Fin p → Bool, ((1 : ℝ) / 2) ^ p *
      (if q * (∑ j, d j ^ 2) < Zrad d s ^ 2 then Zrad d s ^ 2 else 0) ≤
      64 / q * exp (-(q / 8)) * ∑ j, d j ^ 2
  set S := ∑ v, d v ^ 2 with hS
  rcases (sum_nonneg fun v _ => sq_nonneg (d v) : 0 ≤ S).eq_or_lt with h0 | hpos
  · have hr : ∀ v, d v = 0 := fun v => by
      have := (sum_eq_zero_iff_of_nonneg fun v _ => sq_nonneg (d v)).1 h0.symm v (mem_univ v)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have hZ : ∀ s, Zrad d s = 0 := fun s => by simp [Zrad, hr]
    rw [show S = 0 from hS.trans h0.symm]
    simp [hZ]
  · have hSpos : 0 < S := hS ▸ hpos
    have hexp_r : ∀ μ' : ℝ, ∑ s : Fin p → Bool, ((1 : ℝ) / 2) ^ p * exp (μ' * Zrad d s) ≤
        exp (μ' ^ 2 * S / 2) := fun μ' => by rw [hS]; exact avg_exp d μ'
    clear_value S
    set μ := sqrt (q / (4 * S))
    have hμ2 : μ ^ 2 = q / (4 * S) := sq_sqrt (div_nonneg hq.le (by linarith))
    have hc0 : 0 ≤ 32 * S / q * exp (-(q / 4)) :=
      mul_nonneg (div_nonneg (by linarith) hq.le) (exp_pos _).le
    calc ∑ s : Fin p → Bool, ((1 : ℝ) / 2) ^ p * (if q * S < Zrad d s ^ 2 then Zrad d s ^ 2 else 0)
        ≤ ∑ s : Fin p → Bool, ((1 : ℝ) / 2) ^ p * (32 * S / q * exp (-(q / 4)) *
            (exp (μ * Zrad d s) + exp (-μ * Zrad d s))) := by
          refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := tail_pointwise q S (Zrad d s) hq hSpos
          simpa [neg_mul] using this
      _ = 32 * S / q * exp (-(q / 4)) * (∑ s : Fin p → Bool, ((1 : ℝ) / 2) ^ p * exp (μ * Zrad d s) +
            ∑ s : Fin p → Bool, ((1 : ℝ) / 2) ^ p * exp (-μ * Zrad d s)) := by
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

end OMA.BanditPaired

/-! The paired-advice potential, batch by batch: `Bterm`, `Fterm`, `idle`, and `play`. -/

namespace OMA.BanditPaired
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

variable (P : Pm) {p : ℕ}

noncomputable def ρ : ℝ := 1 + 4 * P.ε ^ 2
noncomputable def θ : ℝ := 1 - 4 * P.ε ^ 2

/-- Martingale variance envelope `E[D_j] = S (ρ^j - θ^j) + D θ^j`. -/
noncomputable def Bterm (S D : ℝ) (j : ℕ) : ℝ :=
  S * (ρ P ^ j - θ P ^ j) + D * θ P ^ j

/-- Chi-square potential `S (ρ^j + θ^j - 2) + D (1 - θ^j)`, dropping by `4 ε^2 D` per play. -/
noncomputable def Fterm (S D : ℝ) (j : ℕ) : ℝ :=
  S * (ρ P ^ j + θ P ^ j - 2) + D * (1 - θ P ^ j)

/-- The part of the potential belonging to one batch of `n = 2 * p` experts with weights `r` and count `cu`. -/
noncomputable def gB (T : ℕ) (r : Exp p → ℝ) (cu : ℕ) : ℝ :=
  let n : ℝ := (2 * p : ℕ)
  if cu < P.m then
    Bterm P (Ssum r) (Dvar r) (P.m - cu) / (4 * P.ϑ) + 3 * n / 2 * ((cu : ℝ) / P.m) +
      n / 2 * ((∑ v, r v) / n - 1) ^ 2 +
      (P.q * Fterm P (Ssum r) (Dvar r) (P.m - cu) +
        4 * P.ε ^ 2 * P.Cc * T * Bterm P (Ssum r) (Dvar r) (P.m - cu)) / (2 * n)
  else ∑ v, r v

/-- The error term of one batch, whose average over the paired advice is at most `0`. -/
noncomputable def dB (T : ℕ) (r : Exp p → ℝ) (cu : ℕ) (s : Fin p → Bool) : ℝ :=
  let n : ℝ := (2 * p : ℕ)
  if cu < P.m then
    (Zs r s ^ 2 - Dvar r) / (4 * P.ϑ) +
      T * (2 * P.ε ^ 2 / n) * ((if P.q * Dvar r < Zs r s ^ 2 then Zs r s ^ 2 else 0) -
        P.Cc * Dvar r)
  else 0

/-- The weights of a batch after it was played, its pair advice was `s`, and its correct bit was `b`. -/
noncomputable def rB (r : Exp p → ℝ) (s : Fin p → Bool) (b : Bool) : Exp p → ℝ :=
  fun v => r v * (1 + 2 * P.ε * sgn (decide (b = xor (s v.1) v.2)))

variable {P}

lemma ρ_ge_one (_hP : P.Ok) : 1 ≤ ρ P := by unfold ρ; nlinarith [sq_nonneg P.ε]

lemma pow_ρ_ge_one (hP : P.Ok) (j : ℕ) : 1 ≤ ρ P ^ j := one_le_pow₀ (ρ_ge_one hP)

lemma θ_nonneg (hP : P.Ok) : 0 ≤ θ P := by
  unfold θ
  have h1 := hP.ε0
  have h2 := hP.ε1
  nlinarith

lemma θ_le_one (_hP : P.Ok) : θ P ≤ 1 := by unfold θ; nlinarith [sq_nonneg P.ε]

lemma pow_θ_nonneg (hP : P.Ok) (j : ℕ) : 0 ≤ θ P ^ j := pow_nonneg (θ_nonneg hP) j

lemma pow_θ_le_one (hP : P.Ok) (j : ℕ) : θ P ^ j ≤ 1 := pow_le_one₀ (θ_nonneg hP) (θ_le_one hP)

lemma pow_ρ_add_pow_θ_ge_two (hP : P.Ok) (j : ℕ) : 2 ≤ ρ P ^ j + θ P ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hρ1 : 1 ≤ ρ P ^ j := pow_ρ_ge_one hP j
    have hθ1 : θ P ^ j ≤ 1 := pow_θ_le_one hP j
    have hx : 0 ≤ 4 * P.ε ^ 2 := by positivity
    have e : ρ P ^ (j + 1) + θ P ^ (j + 1) = (ρ P ^ j + θ P ^ j) + 4 * P.ε ^ 2 * (ρ P ^ j - θ P ^ j) := by
      simp only [pow_succ, ρ, θ]; ring
    rw [e]
    nlinarith

lemma Bterm_ge_D (hP : P.Ok) {S D : ℝ} (hS : 0 ≤ S) (hDS : D ≤ 2 * S) (j : ℕ) :
    D ≤ Bterm P S D j := by
  unfold Bterm
  have h1 : 0 ≤ 1 - θ P ^ j := by linarith [pow_θ_le_one hP j]
  have h2 : 0 ≤ ρ P ^ j + θ P ^ j - 2 := by linarith [pow_ρ_add_pow_θ_ge_two hP j]
  nlinarith

lemma Bterm_nonneg (hP : P.Ok) {S D : ℝ} (hS : 0 ≤ S) (hD : 0 ≤ D) (j : ℕ) :
    0 ≤ Bterm P S D j := by
  unfold Bterm
  have h1 : 0 ≤ ρ P ^ j - θ P ^ j := by linarith [pow_ρ_ge_one hP j, pow_θ_le_one hP j]
  have h2 : 0 ≤ θ P ^ j := pow_θ_nonneg hP j
  nlinarith

lemma Fterm_nonneg (hP : P.Ok) {S D : ℝ} (hS : 0 ≤ S) (hD : 0 ≤ D) (j : ℕ) :
    0 ≤ Fterm P S D j := by
  unfold Fterm
  have h1 : 0 ≤ ρ P ^ j + θ P ^ j - 2 := by linarith [pow_ρ_add_pow_θ_ge_two hP j]
  have h2 : 0 ≤ 1 - θ P ^ j := by linarith [pow_θ_le_one hP j]
  nlinarith

lemma sum_rB (r : Exp p → ℝ) (s : Fin p → Bool) (b : Bool) :
    ∑ v, rB P r s b v = ∑ v, r v + 2 * P.ε * sgn b * Zs r s := by
  simp only [rB, Zs, Zrad, diff, Fintype.sum_prod_type, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, Fintype.sum_bool]
  cases b <;> cases s j <;> simp [sgn] <;> ring

lemma avg_Ssum_rB (r : Exp p → ℝ) (s : Fin p → Bool) :
    (1 / 2) * (Ssum (rB P r s false) + Ssum (rB P r s true)) = ρ P * Ssum r := by
  simp only [Ssum, rB, ρ, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  cases xor (s v.1) v.2 <;> simp [sgn] <;> ring

lemma avg_Dvar_rB (r : Exp p → ℝ) (s : Fin p → Bool) :
    (1 / 2) * (Dvar (rB P r s false) + Dvar (rB P r s true)) =
      θ P * Dvar r + 8 * P.ε ^ 2 * Ssum r := by
  simp only [Dvar, Ssum, diff, rB, θ, Fintype.sum_prod_type, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  cases s j <;> simp [sgn] <;> ring

lemma avg_Bterm_rB (r : Exp p → ℝ) (s : Fin p → Bool) (j : ℕ) :
    (1 / 2) * (Bterm P (Ssum (rB P r s false)) (Dvar (rB P r s false)) j +
      Bterm P (Ssum (rB P r s true)) (Dvar (rB P r s true)) j) =
      Bterm P (Ssum r) (Dvar r) (j + 1) := by
  have hS := avg_Ssum_rB (P := P) r s
  have hD := avg_Dvar_rB (P := P) r s
  have e1 : (1 / 2) * (Bterm P (Ssum (rB P r s false)) (Dvar (rB P r s false)) j +
      Bterm P (Ssum (rB P r s true)) (Dvar (rB P r s true)) j) =
      ((1 / 2) * (Ssum (rB P r s false) + Ssum (rB P r s true))) * (ρ P ^ j - θ P ^ j) +
      ((1 / 2) * (Dvar (rB P r s false) + Dvar (rB P r s true))) * θ P ^ j := by
    unfold Bterm; ring
  rw [e1, hS, hD]
  unfold Bterm
  simp only [pow_succ, ρ, θ]
  ring

lemma avg_Fterm_rB (r : Exp p → ℝ) (s : Fin p → Bool) (j : ℕ) :
    (1 / 2) * (Fterm P (Ssum (rB P r s false)) (Dvar (rB P r s false)) j +
      Fterm P (Ssum (rB P r s true)) (Dvar (rB P r s true)) j) =
      Fterm P (Ssum r) (Dvar r) (j + 1) - 4 * P.ε ^ 2 * Dvar r := by
  have hS := avg_Ssum_rB (P := P) r s
  have hD := avg_Dvar_rB (P := P) r s
  have e1 : (1 / 2) * (Fterm P (Ssum (rB P r s false)) (Dvar (rB P r s false)) j +
      Fterm P (Ssum (rB P r s true)) (Dvar (rB P r s true)) j) =
      ((1 / 2) * (Ssum (rB P r s false) + Ssum (rB P r s true))) * (ρ P ^ j + θ P ^ j - 2) +
      ((1 / 2) * (Dvar (rB P r s false) + Dvar (rB P r s true))) * (1 - θ P ^ j) := by
    unfold Fterm; ring
  rw [e1, hS, hD]
  unfold Fterm
  simp only [pow_succ, ρ, θ]
  ring

lemma bad_row (r : Exp p → ℝ) (s : Fin p → Bool) (β : Bool) :
    ∑ v, r v * (if β = xor (s v.1) v.2 then 1 else 0) =
      (1 / 2) * ∑ v, r v + (1 / 2) * sgn β * Zs r s := by
  simp only [Zs, Zrad, diff, Fintype.sum_prod_type, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, Fintype.sum_bool]
  cases β <;> cases s j <;> simp [sgn] <;> ring

lemma amgm (ϑ z t : ℝ) (hϑ : 0 < ϑ) (ht : t * t = 1) : (1 / 2) * t * z ≤ ϑ / 4 + z ^ 2 / (4 * ϑ) := by
  have h : 0 ≤ (ϑ - t * z) ^ 2 / (4 * ϑ) := by positivity
  have e : (ϑ - t * z) ^ 2 / (4 * ϑ) = ϑ / 4 + z ^ 2 * (t * t) / (4 * ϑ) - (1 / 2) * t * z := by
    field_simp; ring
  rw [ht, mul_one] at e
  linarith

lemma tail_ge (q D z : ℝ) (h0 : 0 ≤ q * D) :
    z ^ 2 ≤ q * D + (if q * D < z ^ 2 then z ^ 2 else 0) := by
  split_ifs with h
  · linarith
  · push Not at h; linarith

lemma tail_nonneg (q D z : ℝ) : 0 ≤ (if q * D < z ^ 2 then z ^ 2 else 0) := by
  split_ifs <;> positivity

/-- The batch that is not played. -/
lemma idle (hP : P.Ok) (hp : 0 < p) (T : ℕ) (r : Exp p → ℝ) (hr : ∀ v, 0 ≤ r v) (s : Fin p → Bool)
    (cu : ℕ) : 0 ≤ (T + 1) * gB P (T + 1) r cu - T * gB P T r cu + dB P T r cu s := by
  set n : ℝ := ((2 * p : ℕ) : ℝ)
  have hn' : (0 : ℝ) < n := by positivity
  unfold gB dB
  change 0 ≤ (T + 1 : ℝ) * (if cu < P.m then
      Bterm P (Ssum r) (Dvar r) (P.m - cu) / (4 * P.ϑ) + 3 * n / 2 * ((cu : ℝ) / P.m) +
        n / 2 * ((∑ v, r v) / n - 1) ^ 2 +
        (P.q * Fterm P (Ssum r) (Dvar r) (P.m - cu) +
          4 * P.ε ^ 2 * P.Cc * ((T + 1 : ℕ) : ℝ) * Bterm P (Ssum r) (Dvar r) (P.m - cu)) / (2 * n)
      else ∑ v, r v) -
    (T : ℝ) * (if cu < P.m then
      Bterm P (Ssum r) (Dvar r) (P.m - cu) / (4 * P.ϑ) + 3 * n / 2 * ((cu : ℝ) / P.m) +
        n / 2 * ((∑ v, r v) / n - 1) ^ 2 +
        (P.q * Fterm P (Ssum r) (Dvar r) (P.m - cu) +
          4 * P.ε ^ 2 * P.Cc * (T : ℝ) * Bterm P (Ssum r) (Dvar r) (P.m - cu)) / (2 * n)
      else ∑ v, r v) +
    (if cu < P.m then
      (Zs r s ^ 2 - Dvar r) / (4 * P.ϑ) +
        (T : ℝ) * (2 * P.ε ^ 2 / n) * ((if P.q * Dvar r < Zs r s ^ 2 then Zs r s ^ 2 else 0) -
          P.Cc * Dvar r)
      else 0)
  by_cases hc : cu < P.m
  · simp only [if_pos hc]
    set S := Ssum r
    set D := Dvar r
    set B := Bterm P S D (P.m - cu)
    set F := Fterm P S D (P.m - cu)
    set Z := Zs r s
    set tl := if P.q * D < Z ^ 2 then Z ^ 2 else 0
    have hS : 0 ≤ S := Ssum_nonneg r
    have hD : 0 ≤ D := Dvar_nonneg r
    have hDS : D ≤ 2 * S := Dvar_le_two_Ssum r
    have hBD : D ≤ B := Bterm_ge_D hP hS hDS (P.m - cu)
    have hB0 : 0 ≤ B := Bterm_nonneg hP hS hD (P.m - cu)
    have hF0 : 0 ≤ F := Fterm_nonneg hP hS hD (P.m - cu)
    have htl : 0 ≤ tl := tail_nonneg _ _ _
    have hϑ := hP.ϑ0
    have hq := hP.q0
    have hCc := hP.Cc0
    have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have h1 : 0 ≤ (B - D) / (4 * P.ϑ) := div_nonneg (by linarith) (by positivity)
    have h2 : 0 ≤ 3 * n / 2 * ((cu : ℝ) / P.m) := by positivity
    have h3 : 0 ≤ n / 2 * ((∑ v, r v) / n - 1) ^ 2 := by positivity
    have h4 : 0 ≤ (P.q * F + 4 * P.ε ^ 2 * P.Cc * (T + 1) * B) / (2 * n) := by positivity
    have h5 : 0 ≤ (T : ℝ) * (2 * P.ε ^ 2 / n) * (P.Cc * (B - D)) :=
      mul_nonneg (by positivity) (mul_nonneg hCc (by linarith))
    have h6 : 0 ≤ (T : ℝ) * (2 * P.ε ^ 2 / n) * tl := by positivity
    have h7 : 0 ≤ Z ^ 2 / (4 * P.ϑ) := by positivity
    have e : (T + 1 : ℝ) * (B / (4 * P.ϑ) + 3 * n / 2 * ((cu : ℝ) / P.m) +
          n / 2 * ((∑ v, r v) / n - 1) ^ 2 +
          (P.q * F + 4 * P.ε ^ 2 * P.Cc * ((T + 1 : ℕ) : ℝ) * B) / (2 * n)) -
        T * (B / (4 * P.ϑ) + 3 * n / 2 * ((cu : ℝ) / P.m) + n / 2 * ((∑ v, r v) / n - 1) ^ 2 +
          (P.q * F + 4 * P.ε ^ 2 * P.Cc * T * B) / (2 * n)) +
        ((Z ^ 2 - D) / (4 * P.ϑ) + T * (2 * P.ε ^ 2 / n) * (tl - P.Cc * D)) =
        (B - D) / (4 * P.ϑ) + 3 * n / 2 * ((cu : ℝ) / P.m) +
          n / 2 * ((∑ v, r v) / n - 1) ^ 2 +
          (P.q * F + 4 * P.ε ^ 2 * P.Cc * (T + 1) * B) / (2 * n) +
          T * (2 * P.ε ^ 2 / n) * (P.Cc * (B - D)) + T * (2 * P.ε ^ 2 / n) * tl +
          Z ^ 2 / (4 * P.ϑ) := by
      push_cast; field_simp; ring
    rw [e]; linarith
  · simp only [if_neg hc]
    have h : 0 ≤ ∑ v, r v := sum_nonneg fun v _ => hr v
    have e : ((T : ℝ) + 1) * ∑ v, r v - T * ∑ v, r v + 0 = ∑ v, r v := by ring
    rw [e]; exact h

lemma bad_le_sum (r : Exp p → ℝ) (hr : ∀ v, 0 ≤ r v) (s : Fin p → Bool) (β : Bool) :
    ∑ v, r v * (if β = xor (s v.1) v.2 then 1 else 0) ≤ ∑ v, r v :=
  sum_le_sum fun v _ => by split_ifs <;> linarith [hr v]

/-- The batch that is played. -/
lemma play (hP : P.Ok) (hp : 0 < p) (T : ℕ) (r : Exp p → ℝ) (hr : ∀ v, 0 ≤ r v) (s : Fin p → Bool)
    (β : Bool) (cu : ℕ) :
    ∑ v, r v * (if β = xor (s v.1) v.2 then 1 else 0) ≤
      (1 / 2) * ∑ v, r v + P.ϑ / 4 + 3 * ((2 * p : ℕ) : ℝ) / 2 * ((2 * T + 1) / P.m) +
        (T + 1) * gB P (T + 1) r cu -
        T * ((1 / 2) * (gB P T (rB P r s false) (cu + 1) + gB P T (rB P r s true) (cu + 1))) +
        dB P T r cu s := by
  set n : ℝ := ((2 * p : ℕ) : ℝ)
  have hn' : (0 : ℝ) < n := by positivity
  have hm' : (0 : ℝ) < P.m := by exact_mod_cast hP.m0
  have hϑ := hP.ϑ0
  have hq := hP.q0
  have hCc := hP.Cc0
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hSr : 0 ≤ ∑ v, r v := sum_nonneg fun v _ => hr v
  have hS : 0 ≤ Ssum r := Ssum_nonneg r
  have hD : 0 ≤ Dvar r := Dvar_nonneg r
  have hDS : Dvar r ≤ 2 * Ssum r := Dvar_le_two_Ssum r
  have hsg : sgn β * sgn β = 1 := sgn_sq β
  have hA := amgm P.ϑ (Zs r s) (sgn β) hϑ hsg
  by_cases hc : cu < P.m
  · rw [bad_row]
    have htl := tail_ge P.q (Dvar r) (Zs r s) (mul_nonneg hq.le hD)
    have htl0 := tail_nonneg P.q (Dvar r) (Zs r s)
    by_cases hc1 : cu + 1 < P.m
    · have hj : P.m - cu = (P.m - (cu + 1)) + 1 := by omega
      have havgB := avg_Bterm_rB (P := P) r s (P.m - (cu + 1))
      have havgF := avg_Fterm_rB (P := P) r s (P.m - (cu + 1))
      have havg_gB : (1 / 2) * (gB P T (rB P r s false) (cu + 1) + gB P T (rB P r s true) (cu + 1)) =
          Bterm P (Ssum r) (Dvar r) (P.m - cu) / (4 * P.ϑ) +
            3 * n / 2 * (((cu + 1 : ℕ) : ℝ) / P.m) +
            n / 2 * ((∑ v, r v) / n - 1) ^ 2 + (2 * P.ε ^ 2 / n) * Zs r s ^ 2 +
            (P.q * (Fterm P (Ssum r) (Dvar r) (P.m - cu) - 4 * P.ε ^ 2 * Dvar r) +
              4 * P.ε ^ 2 * P.Cc * T * Bterm P (Ssum r) (Dvar r) (P.m - cu)) / (2 * n) := by
        simp only [gB, if_pos hc1, sum_rB]
        rw [hj]
        have hsq : (1 / 2 : ℝ) * (n / 2 * ((∑ v, r v + 2 * P.ε * sgn false * Zs r s) / n - 1) ^ 2 +
            n / 2 * ((∑ v, r v + 2 * P.ε * sgn true * Zs r s) / n - 1) ^ 2) =
            n / 2 * ((∑ v, r v) / n - 1) ^ 2 + (2 * P.ε ^ 2 / n) * Zs r s ^ 2 := by
          rw [show sgn false = -1 from rfl, show sgn true = 1 from rfl]; field_simp; ring
        have hlin : (1 / 2 : ℝ) * (
            (Bterm P (Ssum (rB P r s false)) (Dvar (rB P r s false)) (P.m - (cu + 1)) / (4 * P.ϑ) +
              3 * n / 2 * (((cu + 1 : ℕ) : ℝ) / P.m) +
              n / 2 * ((∑ v, r v + 2 * P.ε * sgn false * Zs r s) / n - 1) ^ 2 +
              (P.q * Fterm P (Ssum (rB P r s false)) (Dvar (rB P r s false)) (P.m - (cu + 1)) +
                4 * P.ε ^ 2 * P.Cc * T * Bterm P (Ssum (rB P r s false)) (Dvar (rB P r s false)) (P.m - (cu + 1))) / (2 * n)) +
            (Bterm P (Ssum (rB P r s true)) (Dvar (rB P r s true)) (P.m - (cu + 1)) / (4 * P.ϑ) +
              3 * n / 2 * (((cu + 1 : ℕ) : ℝ) / P.m) +
              n / 2 * ((∑ v, r v + 2 * P.ε * sgn true * Zs r s) / n - 1) ^ 2 +
              (P.q * Fterm P (Ssum (rB P r s true)) (Dvar (rB P r s true)) (P.m - (cu + 1)) +
                4 * P.ε ^ 2 * P.Cc * T * Bterm P (Ssum (rB P r s true)) (Dvar (rB P r s true)) (P.m - (cu + 1))) / (2 * n))) =
            ((1 / 2) * (Bterm P (Ssum (rB P r s false)) (Dvar (rB P r s false)) (P.m - (cu + 1)) +
              Bterm P (Ssum (rB P r s true)) (Dvar (rB P r s true)) (P.m - (cu + 1)))) / (4 * P.ϑ) +
            3 * n / 2 * (((cu + 1 : ℕ) : ℝ) / P.m) +
            (1 / 2) * (n / 2 * ((∑ v, r v + 2 * P.ε * sgn false * Zs r s) / n - 1) ^ 2 +
              n / 2 * ((∑ v, r v + 2 * P.ε * sgn true * Zs r s) / n - 1) ^ 2) +
            (P.q * ((1 / 2) * (Fterm P (Ssum (rB P r s false)) (Dvar (rB P r s false)) (P.m - (cu + 1)) +
              Fterm P (Ssum (rB P r s true)) (Dvar (rB P r s true)) (P.m - (cu + 1)))) +
              4 * P.ε ^ 2 * P.Cc * T * ((1 / 2) * (Bterm P (Ssum (rB P r s false)) (Dvar (rB P r s false)) (P.m - (cu + 1)) +
                Bterm P (Ssum (rB P r s true)) (Dvar (rB P r s true)) (P.m - (cu + 1))))) / (2 * n) := by
          ring
        change (1 / 2 : ℝ) * (_ + _) = _
        rw [hlin, havgB, havgF, hsq]
        ring
      rw [havg_gB]
      simp only [gB, dB, if_pos hc]
      set B := Bterm P (Ssum r) (Dvar r) (P.m - cu)
      set F := Fterm P (Ssum r) (Dvar r) (P.m - cu)
      set D := Dvar r
      set Sr := ∑ v, r v
      set Z := Zs r s
      set tl := if P.q * D < Z ^ 2 then Z ^ 2 else 0
      have hBD : D ≤ B := Bterm_ge_D hP hS hDS (P.m - cu)
      have hB0 : 0 ≤ B := Bterm_nonneg hP hS hD (P.m - cu)
      have hF0 : 0 ≤ F := Fterm_nonneg hP hS hD (P.m - cu)
      have hB1 : 0 ≤ (B - D) / (4 * P.ϑ) := div_nonneg (by linarith) (by positivity)
      have hB2 : 0 ≤ 3 * n / 2 * ((T + 1) / P.m) := by positivity
      have hB3 : 0 ≤ 3 * n / 2 * ((cu : ℝ) / P.m) := by positivity
      have hB4 : 0 ≤ n / 2 * (Sr / n - 1) ^ 2 := by positivity
      have hB5 : 0 ≤ (P.q * F + 4 * P.ε ^ 2 * P.Cc * (T + 1) * B) / (2 * n) := by positivity
      have hB6 : 0 ≤ (T : ℝ) * (2 * P.ε ^ 2 / n) * (P.q * D + tl - Z ^ 2) :=
        mul_nonneg (by positivity) (by linarith)
      have hB7 : 0 ≤ (T : ℝ) * (2 * P.ε ^ 2 / n) * (P.Cc * (B - D)) :=
        mul_nonneg (by positivity) (mul_nonneg hCc (by linarith))
      have e : (1 / 2) * Sr + P.ϑ / 4 + 3 * n / 2 * ((2 * T + 1) / P.m) +
          (T + 1) * (B / (4 * P.ϑ) + 3 * n / 2 * ((cu : ℝ) / P.m) +
            n / 2 * (Sr / n - 1) ^ 2 +
            (P.q * F + 4 * P.ε ^ 2 * P.Cc * ((T + 1 : ℕ) : ℝ) * B) / (2 * n)) -
          T * (B / (4 * P.ϑ) + 3 * n / 2 * (((cu + 1 : ℕ) : ℝ) / P.m) +
            n / 2 * (Sr / n - 1) ^ 2 + (2 * P.ε ^ 2 / n) * Z ^ 2 +
            (P.q * (F - 4 * P.ε ^ 2 * D) + 4 * P.ε ^ 2 * P.Cc * T * B) / (2 * n)) +
          ((Z ^ 2 - D) / (4 * P.ϑ) + T * (2 * P.ε ^ 2 / n) * (tl - P.Cc * D)) -
          ((1 / 2) * Sr + (1 / 2) * sgn β * Z) =
          (P.ϑ / 4 + Z ^ 2 / (4 * P.ϑ) - (1 / 2) * sgn β * Z) +
          (B - D) / (4 * P.ϑ) + 3 * n / 2 * ((T + 1) / P.m) +
          3 * n / 2 * ((cu : ℝ) / P.m) + n / 2 * (Sr / n - 1) ^ 2 +
          (P.q * F + 4 * P.ε ^ 2 * P.Cc * (T + 1) * B) / (2 * n) +
          T * (2 * P.ε ^ 2 / n) * (P.q * D + tl - Z ^ 2) +
          T * (2 * P.ε ^ 2 / n) * (P.Cc * (B - D)) := by
        push_cast; field_simp; ring
      change (1 / 2) * Sr + (1 / 2) * sgn β * Z ≤ _
      linarith
    · have hcu : (cu : ℝ) + 1 = P.m := by
        have : cu + 1 = P.m := by omega
        exact_mod_cast this
      simp only [gB, dB, if_pos hc, if_neg hc1, sum_rB]
      set B := Bterm P (Ssum r) (Dvar r) (P.m - cu)
      set F := Fterm P (Ssum r) (Dvar r) (P.m - cu)
      set D := Dvar r
      set Sr := ∑ v, r v
      set Z := Zs r s
      set tl := if P.q * D < Z ^ 2 then Z ^ 2 else 0
      have hBD : D ≤ B := Bterm_ge_D hP hS hDS (P.m - cu)
      have hB0 : 0 ≤ B := Bterm_nonneg hP hS hD (P.m - cu)
      have hF0 : 0 ≤ F := Fterm_nonneg hP hS hD (P.m - cu)
      have hB1 : 0 ≤ (B - D) / (4 * P.ϑ) := div_nonneg (by linarith) (by positivity)
      have hB2 : 0 ≤ 3 * n / 2 * ((T + 1) / P.m) := by positivity
      have hB3 : 0 ≤ 3 * n / 2 * ((cu : ℝ) / P.m) := by positivity
      have hB4 : 0 ≤ n / 2 * (Sr / n - 1) ^ 2 := by positivity
      have hB5 : 0 ≤ (P.q * F + 4 * P.ε ^ 2 * P.Cc * (T + 1) * B) / (2 * n) := by positivity
      have hB6 : 0 ≤ (T : ℝ) * (2 * P.ε ^ 2 / n) * tl := mul_nonneg (by positivity) htl0
      have hB7 : 0 ≤ (T : ℝ) * (B / (4 * P.ϑ)) := mul_nonneg hT (by positivity)
      have hB8 : 0 ≤ (T : ℝ) * ((P.q * F + 4 * P.ε ^ 2 * P.Cc * T * B) / (2 * n) +
          2 * P.ε ^ 2 / n * P.Cc * (B - D)) := by
        apply mul_nonneg hT
        have : 0 ≤ B - D := by linarith
        positivity
      have hB9 : 0 ≤ (T : ℝ) * (n / 2 * (Sr / n - 2) ^ 2) := by positivity
      have e : (1 / 2) * Sr + P.ϑ / 4 + 3 * n / 2 * ((2 * T + 1) / P.m) +
          (T + 1) * (B / (4 * P.ϑ) + 3 * n / 2 * ((cu : ℝ) / P.m) +
            n / 2 * (Sr / n - 1) ^ 2 +
            (P.q * F + 4 * P.ε ^ 2 * P.Cc * ((T + 1 : ℕ) : ℝ) * B) / (2 * n)) -
          T * ((1 / 2) * ((Sr + 2 * P.ε * sgn false * Z) + (Sr + 2 * P.ε * sgn true * Z))) +
          ((Z ^ 2 - D) / (4 * P.ϑ) + T * (2 * P.ε ^ 2 / n) * (tl - P.Cc * D)) -
          ((1 / 2) * Sr + (1 / 2) * sgn β * Z) =
          (P.ϑ / 4 + Z ^ 2 / (4 * P.ϑ) - (1 / 2) * sgn β * Z) +
          (B - D) / (4 * P.ϑ) + 3 * n / 2 * ((T + 1) / P.m) +
          3 * n / 2 * ((cu : ℝ) / P.m) + n / 2 * (Sr / n - 1) ^ 2 +
          (P.q * F + 4 * P.ε ^ 2 * P.Cc * (T + 1) * B) / (2 * n) +
          T * (2 * P.ε ^ 2 / n) * tl + T * (B / (4 * P.ϑ)) +
          T * ((P.q * F + 4 * P.ε ^ 2 * P.Cc * T * B) / (2 * n) +
            2 * P.ε ^ 2 / n * P.Cc * (B - D)) +
          T * (n / 2 * (Sr / n - 2) ^ 2) := by
        have hcm : (P.m : ℝ) = cu + 1 := hcu.symm
        rw [hcm, show sgn false = -1 from rfl, show sgn true = 1 from rfl]
        push_cast; field_simp; ring
      change (1 / 2) * Sr + (1 / 2) * sgn β * Z ≤ _
      linarith
  · have hc1 : ¬ cu + 1 < P.m := by omega
    simp only [gB, dB, if_neg hc, if_neg hc1, sum_rB]
    have hbad := bad_le_sum r hr s β
    have e : (1 / 2) * ∑ v, r v + P.ϑ / 4 + 3 * n / 2 * ((2 * T + 1) / P.m) + (T + 1) * ∑ v, r v -
        T * ((1 / 2) * ((∑ v, r v + 2 * P.ε * sgn false * Zs r s) +
          (∑ v, r v + 2 * P.ε * sgn true * Zs r s))) + 0 =
        (1 / 2) * ∑ v, r v + P.ϑ / 4 + 3 * n / 2 * ((2 * T + 1) / P.m) + ∑ v, r v := by
      simp [sgn]; ring
    change _ ≤ _
    have hterm : 0 ≤ 3 * n / 2 * ((2 * T + 1) / P.m) := by positivity
    linarith

end OMA.BanditPaired

/-! The potential of all batches and the induction over the horizon. -/

namespace OMA.BanditPaired
open OMA.S_minimax_regret_bandits_expert_advice_oblivious_adversary
open Finset

variable {K N : ℕ} (C : Cfg K N) (P : Pm)

noncomputable def Ψ (T : ℕ) (w : Fin C.k → Exp C.p → ℝ) (c : Fin C.k → ℕ) : ℝ :=
  T * ((1 / 2) * ∑ u, ∑ v, w u v + P.ϑ / 4 + ∑ u, gB P T (w u) (c u)) +
    3 * ((2 * C.p : ℕ) : ℝ) / 2 * ((T : ℝ) * T / P.m)

noncomputable def Dsum (T : ℕ) (w : Fin C.k → Exp C.p → ℝ) (c : Fin C.k → ℕ) (a : Adv C) : ℝ :=
  ∑ u, dB P T (w u) (c u) (a u)

variable {C P}

lemma avg_dB (hP : P.Ok) {p : ℕ} (hC : 64 / P.q * Real.exp (-(P.q / 8)) ≤ P.Cc) (T : ℕ)
    (r : Exp p → ℝ) (cu : ℕ) : ∑ s : Fin p → Bool, ((1 : ℝ) / 2) ^ p * dB P T r cu s ≤ 0 := by
  unfold dB
  by_cases hc : cu < P.m
  · simp only [if_pos hc]
    have hD : 0 ≤ Dvar r := Dvar_nonneg r
    have hZ := avg_Z_sq r
    have ht : ∑ s : Fin p → Bool, ((1 : ℝ) / 2) ^ p *
        (if P.q * Dvar r < Zs r s ^ 2 then Zs r s ^ 2 else 0) ≤ P.Cc * Dvar r :=
      (avg_tail r P.q hP.q0).trans (mul_le_mul_of_nonneg_right hC hD)
    set n : ℝ := ((2 * p : ℕ) : ℝ)
    generalize Dvar r = D at hZ ht hD ⊢
    have e : ∑ s : Fin p → Bool, ((1 : ℝ) / 2) ^ p * ((Zs r s ^ 2 - D) / (4 * P.ϑ) +
        T * (2 * P.ε ^ 2 / n) * ((if P.q * D < Zs r s ^ 2 then Zs r s ^ 2 else 0) -
          P.Cc * D)) =
        1 / (4 * P.ϑ) * (∑ s : Fin p → Bool, ((1 : ℝ) / 2) ^ p * Zs r s ^ 2) -
          D / (4 * P.ϑ) * (∑ s : Fin p → Bool, ((1 : ℝ) / 2) ^ p) +
        T * (2 * P.ε ^ 2 / n) * (∑ s : Fin p → Bool, ((1 : ℝ) / 2) ^ p *
          (if P.q * D < Zs r s ^ 2 then Zs r s ^ 2 else 0)) -
        T * (2 * P.ε ^ 2 / n) * P.Cc * D * (∑ s : Fin p → Bool, ((1 : ℝ) / 2) ^ p) := by
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun s _ => by ring
    change ∑ s : Fin p → Bool, ((1 : ℝ) / 2) ^ p * _ ≤ 0
    rw [e, hZ, pA_sum]
    have hk : 0 ≤ (T : ℝ) * (2 * P.ε ^ 2 / n) := by positivity
    have h2 := mul_le_mul_of_nonneg_left ht hk
    have h1 : 1 / (4 * P.ϑ) * D - D / (4 * P.ϑ) * 1 = 0 := by ring
    have h3 : (T : ℝ) * (2 * P.ε ^ 2 / n) * (P.Cc * D) =
        T * (2 * P.ε ^ 2 / n) * P.Cc * D * 1 := by ring
    linarith
  · simp [hc]

lemma avg_Dsum (hP : P.Ok) (hC : 64 / P.q * Real.exp (-(P.q / 8)) ≤ P.Cc) (T : ℕ)
    (w : Fin C.k → Exp C.p → ℝ) (c : Fin C.k → ℕ) :
    ∑ a : Adv C, (∏ _u : Fin C.k, ((1 : ℝ) / 2) ^ C.p) * Dsum C P T w c a ≤ 0 := by
  simp only [Dsum, mul_sum]
  rw [sum_comm]
  refine sum_nonpos fun u _ => ?_
  rw [sumA1 u (fun s => dB P T (w u) (c u) s)]
  exact avg_dB hP hC T (w u) (c u)

lemma sum_update1 {k p : ℕ} (F : (Exp p → ℝ) → ℝ) (w : Fin k → Exp p → ℝ) (u' : Fin k)
    (r : Exp p → ℝ) :
    ∑ u, F (Function.update w u' r u) = ∑ u, F (w u) - F (w u') + F r := by
  rw [← add_sum_erase _ _ (mem_univ u'), ← add_sum_erase _ _ (mem_univ u'),
    Function.update_self]
  have : ∑ x ∈ univ.erase u', F (Function.update w u' r x) = ∑ x ∈ univ.erase u', F (w x) :=
    sum_congr rfl fun x hx => by rw [Function.update_of_ne (mem_erase.1 hx).1]
  rw [this]; ring

lemma sum_update2 {k p : ℕ} (F : (Exp p → ℝ) → ℕ → ℝ) (w : Fin k → Exp p → ℝ) (c : Fin k → ℕ)
    (u' : Fin k) (r : Exp p → ℝ) (c' : ℕ) :
    ∑ u, F (Function.update w u' r u) (Function.update c u' c' u) =
      ∑ u, F (w u) (c u) - F (w u') (c u') + F r c' := by
  rw [← add_sum_erase _ _ (mem_univ u'), ← add_sum_erase _ _ (mem_univ u'),
    Function.update_self, Function.update_self]
  have : ∑ x ∈ univ.erase u', F (Function.update w u' r x) (Function.update c u' c' x) =
      ∑ x ∈ univ.erase u', F (w x) (c x) :=
    sum_congr rfl fun x hx => by
      rw [Function.update_of_ne (mem_erase.1 hx).1, Function.update_of_ne (mem_erase.1 hx).1]
  rw [this]; ring

lemma upd_eq (w : Fin C.k → Exp C.p → ℝ) (a : Adv C) (u' : Fin C.k) (b : Bool) :
    upd C P.ε w a u' b = Function.update w u' (rB P (w u') (a u') b) := by
  funext u v
  by_cases h : u = u'
  · subst h
    rw [Function.update_self]
    unfold upd
    rw [if_pos rfl]
    rfl
  · rw [Function.update_of_ne h]
    unfold upd
    rw [if_neg h]

lemma bad_arm (w : Fin C.k → Exp C.p → ℝ) (a : Adv C) (u' : Fin C.k) (β : Bool) :
    bad C w a (arm C u' β) = ∑ v, w u' v * (if β = xor (a u' v.1) v.2 then 1 else 0) := by
  unfold bad
  rw [sum_eq_single u']
  · refine sum_congr rfl fun v _ => ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (arm_inj h1).2 h2
    · exact absurd (congrArg (arm C u') h2) h1
    · rfl
  · intro u _ hu
    refine sum_eq_zero fun v _ => ?_
    rw [if_neg (fun e => hu (arm_inj e).1.symm), mul_zero]
  · simp

lemma bad_none (w : Fin C.k → Exp C.p → ℝ) (a : Adv C) {i : Fin K} (h : dec C i = none) :
    bad C w a i = 0 := by
  unfold bad
  exact sum_eq_zero fun u _ => sum_eq_zero fun v _ => by rw [if_neg (dec_none_ne h u _), mul_zero]

lemma psi_idle (hP : P.Ok) (hp : 0 < C.p) (T : ℕ) (w : Fin C.k → Exp C.p → ℝ) (hw : ∀ u v, 0 ≤ w u v)
    (c : Fin C.k → ℕ) (a : Adv C) :
    Ψ C P T w c ≤ Ψ C P (T + 1) w c + Dsum C P T w c a := by
  have hid : 0 ≤ ∑ u, (((T : ℝ) + 1) * gB P (T + 1) (w u) (c u) - T * gB P T (w u) (c u) +
      dB P T (w u) (c u) (a u)) :=
    sum_nonneg fun u _ => idle hP hp T (w u) (hw u) (a u) (c u)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at hid
  have hSw : 0 ≤ ∑ u, ∑ v, w u v := sum_nonneg fun u _ => sum_nonneg fun v _ => hw u v
  have hm : (0 : ℝ) < P.m := by exact_mod_cast hP.m0
  have hx : 0 ≤ 3 * ((2 * C.p : ℕ) : ℝ) / 2 * ((2 * T + 1) / P.m) := by positivity
  have e : Ψ C P (T + 1) w c + Dsum C P T w c a - Ψ C P T w c =
      ((1 / 2) * ∑ u, ∑ v, w u v + P.ϑ / 4) + 3 * ((2 * C.p : ℕ) : ℝ) / 2 * ((2 * T + 1) / P.m) +
      (((T : ℝ) + 1) * ∑ u, gB P (T + 1) (w u) (c u) - T * ∑ u, gB P T (w u) (c u) +
        ∑ u, dB P T (w u) (c u) (a u)) := by
    unfold Ψ Dsum; push_cast; ring
  have := hP.ϑ0
  linarith

lemma sum_I_ge (hP : P.Ok) (hp : 0 < C.p) (T : ℕ) (w : Fin C.k → Exp C.p → ℝ) (hw : ∀ u v, 0 ≤ w u v)
    (c : Fin C.k → ℕ) (a : Adv C) (u' : Fin C.k) :
    ((T : ℝ) + 1) * gB P (T + 1) (w u') (c u') - T * gB P T (w u') (c u') + dB P T (w u') (c u') (a u') ≤
      ((T : ℝ) + 1) * ∑ u, gB P (T + 1) (w u) (c u) - T * ∑ u, gB P T (w u) (c u) +
        ∑ u, dB P T (w u) (c u) (a u) := by
  have h := add_sum_erase univ (fun u => ((T : ℝ) + 1) * gB P (T + 1) (w u) (c u) -
    T * gB P T (w u) (c u) + dB P T (w u) (c u) (a u)) (mem_univ u')
  have h0 : 0 ≤ ∑ u ∈ univ.erase u', (((T : ℝ) + 1) * gB P (T + 1) (w u) (c u) -
      T * gB P T (w u) (c u) + dB P T (w u) (c u) (a u)) :=
    sum_nonneg fun u _ => idle hP hp T (w u) (hw u) (a u) (c u)
  have e : ((T : ℝ) + 1) * ∑ u, gB P (T + 1) (w u) (c u) - T * ∑ u, gB P T (w u) (c u) +
      ∑ u, dB P T (w u) (c u) (a u) = ∑ u, (((T : ℝ) + 1) * gB P (T + 1) (w u) (c u) -
        T * gB P T (w u) (c u) + dB P T (w u) (c u) (a u)) := by
    simp only [mul_sum, sum_add_distrib, sum_sub_distrib]
  rw [e, ← h]
  linarith

lemma step_some (hP : P.Ok) (hp : 0 < C.p) (T : ℕ) (w : Fin C.k → Exp C.p → ℝ)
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
      3 * ((2 * C.p : ℕ) : ℝ) / 2 * ((T : ℝ) * T / P.m) := by
    intro b
    unfold Ψ
    rw [upd_eq, sum_update1 (fun r => ∑ v, r v), sum_update2 (fun r cu => gB P T r cu), sum_rB]
  have hs : ∀ b, ∑ u, ∑ v, upd C P.ε w a u' b u v =
      (∑ u, ∑ v, w u v) - ∑ v, w u' v + (∑ v, w u' v + 2 * P.ε * sgn b * Zs (w u') (a u')) := by
    intro b; rw [upd_eq, sum_update1 (fun r => ∑ v, r v), sum_rB]
  have hpl := play hP hp T (w u') (hw u') (a u') β (c u')
  have hI := sum_I_ge hP hp T w hw c a u'
  have hle : ∑ v, w u' v ≤ ∑ u, ∑ v, w u v :=
    single_le_sum (f := fun u => ∑ v, w u v) (fun u _ => sum_nonneg fun v _ => hw u v) (mem_univ u')
  rw [bad_arm]
  have h0 := hΦb false
  have h1 := hΦb true
  rw [hψ, hs] at h0 h1
  simp only [sgn, Bool.false_eq_true, if_false, if_true] at h0 h1
  set X := (∑ u, ∑ v, w u v) - ∑ v, w u' v * (if β = xor (a u' v.1) v.2 then 1 else 0) +
    (1 / 2) * ((T * ((∑ u, ∑ v, w u v) - ∑ v, w u' v + (∑ v, w u' v + 2 * P.ε * (-1) * Zs (w u') (a u'))) -
      (T * ((1 / 2) * ((∑ u, ∑ v, w u v) - ∑ v, w u' v + (∑ v, w u' v +
          2 * P.ε * (-1) * Zs (w u') (a u'))) + P.ϑ / 4 +
        ((∑ u, gB P T (w u) (c u)) - gB P T (w u') (c u') +
          gB P T (rB P (w u') (a u') false) (c u' + 1))) +
        3 * ((2 * C.p : ℕ) : ℝ) / 2 * ((T : ℝ) * T / P.m))) +
      (T * ((∑ u, ∑ v, w u v) - ∑ v, w u' v + (∑ v, w u' v + 2 * P.ε * 1 * Zs (w u') (a u'))) -
      (T * ((1 / 2) * ((∑ u, ∑ v, w u v) - ∑ v, w u' v + (∑ v, w u' v +
          2 * P.ε * 1 * Zs (w u') (a u'))) + P.ϑ / 4 +
        ((∑ u, gB P T (w u) (c u)) - gB P T (w u') (c u') +
          gB P T (rB P (w u') (a u') true) (c u' + 1))) +
        3 * ((2 * C.p : ℕ) : ℝ) / 2 * ((T : ℝ) * T / P.m)))) -
    ((((T + 1 : ℕ) : ℝ) * (∑ u, ∑ v, w u v) - Ψ C P (T + 1) w c) - Dsum C P T w c a) with hX
  have hX0 : 0 ≤ X := by
    have e : X = ((1 / 2) * ∑ v, w u' v + P.ϑ / 4 + 3 * ((2 * C.p : ℕ) : ℝ) / 2 * ((2 * T + 1) / P.m) +
        (T + 1) * gB P (T + 1) (w u') (c u') -
        T * ((1 / 2) * (gB P T (rB P (w u') (a u') false) (c u' + 1) +
          gB P T (rB P (w u') (a u') true) (c u' + 1))) + dB P T (w u') (c u') (a u') -
        ∑ v, w u' v * (if β = xor (a u' v.1) v.2 then 1 else 0)) +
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
theorem induct (hP : P.Ok) (hC : 64 / P.q * Real.exp (-(P.q / 8)) ≤ P.Cc) (hp : 0 < C.p) (T : ℕ) :
    ∀ π : Learner K N, IsLearner π → ∀ w : Fin C.k → Exp C.p → ℝ, (∀ u v, 0 ≤ w u v) →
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
        have hps := psi_idle hP hp T w hw c a
        simp only [next, hd, bad_none w a hd]
        have := mul_le_mul_of_nonneg_left hps hP.ε0
        push_cast
        nlinarith
      · have hi := eq_arm_of_dec hd
        simp only at hi
        subst hi
        simp only [next, dec_arm]
        exact step_some hP hp T w hw c a u' β _ fun b =>
          ih _ (isLearner_shift hπ _ _) _
            (fun u v => by
              rw [upd_eq, Function.update_apply]
              split_ifs with h
              · subst h
                have : 0 ≤ 1 + 2 * P.ε * sgn (decide (b = xor (a u v.1) v.2)) := by
                  have := hP.ε1; have := hP.ε0
                  cases decide (b = xor (a u v.1) v.2) <;> simp [sgn] <;> linarith
                exact mul_nonneg (hw u v) this
              · exact hw u v) _
    set X := P.ε * (((T + 1 : ℕ) : ℝ) * (∑ u, ∑ v, w u v) - Ψ C P (T + 1) w c)
    have hD := avg_Dsum hP hC T w c
    have h2 : ∀ a : Adv C, (∏ _u : Fin C.k, ((1 : ℝ) / 2) ^ C.p) * (X - P.ε * Dsum C P T w c a) ≤
        (∏ _u : Fin C.k, ((1 : ℝ) / 2) ^ C.p) * ∑ i : Fin K, π [adv C a] [] i *
          (P.ε * ((∑ u, ∑ v, w u v) - bad C w a i) + next C P.ε T π w a i) := by
      intro a
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hs := (hπ [adv C a] []).2
      calc X - P.ε * Dsum C P T w c a = ∑ i : Fin K, π [adv C a] [] i * (X - P.ε * Dsum C P T w c a) := by
            rw [← sum_mul, hs, one_mul]
        _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (key a i) ((hπ [adv C a] []).1 i)
    have h3 := sum_le_sum fun a (_ : a ∈ univ) => h2 a
    have e : ∑ a : Adv C, (∏ _u : Fin C.k, ((1 : ℝ) / 2) ^ C.p) * (X - P.ε * Dsum C P T w c a) =
        X - P.ε * ∑ a : Adv C, (∏ _u : Fin C.k, ((1 : ℝ) / 2) ^ C.p) * Dsum C P T w c a := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, sumA0, one_mul, mul_sum]
      congr 1; exact sum_congr rfl fun a _ => by ring
    rw [e] at h3
    have := mul_nonneg hP.ε0 (neg_nonneg.2 hD)
    nlinarith

end OMA.BanditPaired

/-! From the potential bound to an instance with large regret. -/

namespace OMA.BanditPaired
open OMA.S_minimax_regret_bandits_expert_advice_oblivious_adversary
open Finset

variable {K N : ℕ}

lemma W_pos (C : Cfg K N) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) (u : Fin C.k) (v : Exp C.p)
    (x : Rd C) : 0 < W C ε u v x := by
  unfold W U
  have : 0 < 1 + 2 * ε * sgn (decide (x.2 u = advBit x.1 u v)) := by
    cases decide (x.2 u = advBit x.1 u v) <;> simp [sgn] <;> linarith
  positivity

lemma exists_regret (C : Cfg K N) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) (T : ℕ) (π : Learner K N)
    (u : Fin C.k) (v : Exp C.p) (R : ℝ) (h : R ≤ Val C ε T π u v) :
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

lemma card_exp (p : ℕ) : Fintype.card (Exp p) = 2 * p := by
  simp only [Exp, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

lemma sum_one_exp (p : ℕ) : ∑ _v : Exp p, (1 : ℝ) = ((2 * p : ℕ) : ℝ) := by
  rw [sum_const, card_univ, card_exp, nsmul_eq_mul, mul_one]

lemma Ssum_one (p : ℕ) : Ssum (fun _ : Exp p => (1 : ℝ)) = ((2 * p : ℕ) : ℝ) := by
  simp only [Ssum, sq, mul_one, sum_one_exp]

lemma Dvar_one (p : ℕ) : Dvar (fun _ : Exp p => (1 : ℝ)) = 0 := by
  simp [Dvar, diff]

lemma gB_one_le (P : Pm) (hP : P.Ok) {p : ℕ} (hp : 0 < p) (T : ℕ) :
    gB P T (fun _ : Exp p => (1 : ℝ)) 0 ≤
      ((2 * p : ℕ) : ℝ) * ρ P ^ P.m / (4 * P.ϑ) +
        (P.q * (ρ P ^ P.m + θ P ^ P.m - 2) + 4 * P.ε ^ 2 * P.Cc * T * ρ P ^ P.m) / 2 := by
  set n : ℝ := ((2 * p : ℕ) : ℝ)
  have hn0 : 0 < n := by positivity
  have hn' : n ≠ 0 := hn0.ne'
  have hθ0 : 0 ≤ θ P ^ P.m := pow_θ_nonneg hP P.m
  have hϑ := hP.ϑ0
  have hCc := hP.Cc0
  have hB : Bterm P n 0 P.m ≤ n * ρ P ^ P.m := by
    unfold Bterm; nlinarith
  have hF : Fterm P n 0 P.m = n * (ρ P ^ P.m + θ P ^ P.m - 2) := by
    unfold Fterm; ring
  have heq : gB P T (fun _ : Exp p => (1 : ℝ)) 0 =
      Bterm P n 0 P.m / (4 * P.ϑ) +
        (P.q * Fterm P n 0 P.m + 4 * P.ε ^ 2 * P.Cc * T * Bterm P n 0 P.m) / (2 * n) := by
    unfold gB
    rw [if_pos hP.m0, Nat.sub_zero, Ssum_one, Dvar_one, sum_one_exp]
    simp only [Nat.cast_zero, zero_div, mul_zero, add_zero]
    have hnn : ((2 * p : ℕ) : ℝ) = n := rfl
    rw [hnn, div_self hn', sub_self, zero_pow (by norm_num), mul_zero, add_zero]
  rw [heq, hF]
  have h1 : Bterm P n 0 P.m / (4 * P.ϑ) ≤ n * ρ P ^ P.m / (4 * P.ϑ) :=
    div_le_div_of_nonneg_right hB (by positivity)
  have h2 : (P.q * (n * (ρ P ^ P.m + θ P ^ P.m - 2)) + 4 * P.ε ^ 2 * P.Cc * T * Bterm P n 0 P.m) / (2 * n) ≤
      (P.q * (ρ P ^ P.m + θ P ^ P.m - 2) + 4 * P.ε ^ 2 * P.Cc * T * ρ P ^ P.m) / 2 := by
    have h2a : 4 * P.ε ^ 2 * P.Cc * T * Bterm P n 0 P.m ≤ 4 * P.ε ^ 2 * P.Cc * T * (n * ρ P ^ P.m) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    have h2b : (P.q * (n * (ρ P ^ P.m + θ P ^ P.m - 2)) + 4 * P.ε ^ 2 * P.Cc * T * (n * ρ P ^ P.m)) / (2 * n) =
        (P.q * (ρ P ^ P.m + θ P ^ P.m - 2) + 4 * P.ε ^ 2 * P.Cc * T * ρ P ^ P.m) / 2 := by
      field_simp
    calc (P.q * (n * (ρ P ^ P.m + θ P ^ P.m - 2)) + 4 * P.ε ^ 2 * P.Cc * T * Bterm P n 0 P.m) / (2 * n)
        ≤ (P.q * (n * (ρ P ^ P.m + θ P ^ P.m - 2)) + 4 * P.ε ^ 2 * P.Cc * T * (n * ρ P ^ P.m)) / (2 * n) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = _ := h2b
  linarith

lemma psi_one (C : Cfg K N) (P : Pm) (T : ℕ) :
    Ψ C P T (fun _ _ => 1) (fun _ => 0) = T * ((1 / 2) * (C.k * ((2 * C.p : ℕ) : ℝ)) + P.ϑ / 4 +
      C.k * gB P T (fun _ : Exp C.p => (1 : ℝ)) 0) +
      3 * ((2 * C.p : ℕ) : ℝ) / 2 * ((T : ℝ) * T / P.m) := by
  simp only [Ψ, sum_const, card_univ, Fintype.card_fin, card_exp, nsmul_eq_mul, mul_one]

theorem lower (C : Cfg K N) (P : Pm) (hP : P.Ok) (hε : P.ε < 1 / 2)
    (hC : 64 / P.q * Real.exp (-(P.q / 8)) ≤ P.Cc) (hp : 0 < C.p) (T : ℕ) (π : Learner K N)
    (hπ : IsLearner π) (R : ℝ)
    (hR : R * (C.k * ((2 * C.p : ℕ) : ℝ)) ≤
      P.ε * (T * (C.k * ((2 * C.p : ℕ) : ℝ)) - Ψ C P T (fun _ _ => 1) (fun _ => 0))) :
    ∃ (e : ℕ → Fin N → Fin K) (ℓ : ℕ → Fin K → Bool), R ≤ regret K N T π e ℓ := by
  have hi := induct (C := C) hP hC hp T π hπ (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ => 0)
  simp only [sum_const, card_univ, Fintype.card_fin, card_exp, nsmul_eq_mul, mul_one] at hi
  by_contra hne
  push Not at hne
  have hv : ∀ u v, Val C P.ε T π u v < R := fun u v => by
    by_contra h
    push Not at h
    obtain ⟨e, ℓ, h'⟩ := exists_regret C P.ε hP.ε0 hε T π u v R h
    exact absurd (hne e ℓ) (not_lt.2 h')
  have hk : Nonempty (Fin C.k) := ⟨⟨0, C.hk⟩⟩
  have hp' : Nonempty (Exp C.p) := ⟨(⟨0, hp⟩, false)⟩
  have hlt : Φ C P.ε T π (fun _ _ => 1) < ∑ _u : Fin C.k, ∑ _v : Exp C.p, R := by
    unfold Φ
    exact sum_lt_sum_of_nonempty univ_nonempty fun u _ =>
      sum_lt_sum_of_nonempty univ_nonempty fun v _ => by rw [one_mul]; exact hv u v
  simp only [sum_const, card_univ, Fintype.card_fin, card_exp, nsmul_eq_mul] at hlt
  have hcast : (C.k : ℝ) * (((2 * C.p : ℕ) : ℝ) * R) = R * ((C.k : ℝ) * ((2 * C.p : ℕ) : ℝ)) := by ring
  rw [hcast] at hlt
  linarith

end OMA.BanditPaired

/-! The arithmetic of the constants, with quadratic initial bound `ρ ^ m + θ ^ m - 2 ≤ u ^ 2 exp u`. -/

namespace OMA.BanditPaired

lemma exp_sub_one_le (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x]

lemma exp_add_exp_neg_sub_two_le (u : ℝ) (hu : 0 ≤ u) :
    Real.exp u + Real.exp (-u) - 2 ≤ u ^ 2 * Real.exp u := by
  have h1 : 0 ≤ Real.exp u - 1 := by linarith [Real.one_le_exp hu]
  have h2 : Real.exp u - 1 ≤ u * Real.exp u := exp_sub_one_le u
  have h3 : 0 ≤ 1 - Real.exp (-u) := by
    have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have h4 : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
  have e : Real.exp u + Real.exp (-u) - 2 = (Real.exp u - 1) * (1 - Real.exp (-u)) := by
    have hprod : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    linarith [show (Real.exp u - 1) * (1 - Real.exp (-u)) =
      Real.exp u - Real.exp u * Real.exp (-u) - 1 + Real.exp (-u) by ring]
  rw [e]
  calc (Real.exp u - 1) * (1 - Real.exp (-u))
      ≤ (u * Real.exp u) * u := mul_le_mul h2 h4 h3 (by positivity)
    _ = u ^ 2 * Real.exp u := by ring

lemma le_exp_self (y : ℝ) : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]

lemma log_four_gt : 1.3862 < Real.log 4 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h]; linarith [Real.log_two_gt_d9]

lemma arith (k n T m R Fq e2 Cc L : ℝ) (hk : 1 ≤ k) (hT : 0 < T) (hm : 0 < m)
    (hkm : 32 * T ≤ k * m) (hL : Real.exp L = n) (hn : 4 ≤ n) (hR1 : 1 ≤ R)
    (hR : R ≤ Real.exp (L / 100)) (hFq : Fq ≤ 0.122 * n)
    (hE : e2 * Cc * T ≤ L / 1100) :
    T * ((1 / 2) * (k * n) + (k * n / 2) / 4 +
      k * (n * R / (4 * (k * n / 2)) + (Fq + 4 * e2 * Cc * T * R) / 2)) +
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
      (R / 2 + k * ((Fq + 4 * e2 * Cc * T * R) / 2)) ≤ 8391 / 10000 * (k * n) := by
    have : k * ((Fq + 4 * e2 * Cc * T * R) / 2) ≤ k * (0.126 * n / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hk0.le
    nlinarith
  have := mul_le_mul_of_nonneg_left hin hT.le
  nlinarith

end OMA.BanditPaired

/-! The choice of the parameters and the lower bound `H1`. -/

namespace OMA.BanditPaired
open OMA.S_minimax_regret_bandits_expert_advice_oblivious_adversary

lemma l_mul_L_sq_le {K N : ℕ} {n l L : ℝ} (hK : (2 : ℝ) ≤ K) (hr2 : (2 : ℝ) ≤ (N : ℝ) / K)
    (hnr : (N : ℝ) / K ≤ n) (hl0 : 0 ≤ l) (hlK : l ≤ Real.log K) (hL0 : 0 ≤ L)
    (hLplus2 : L ≤ Real.log ((N : ℝ) / K) + 2) (hLexp : Real.exp L = n)
    (hlog : (Real.log K * (Real.log ((N : ℝ) / K) + 2) ^ 2) ^ 100 ≤ 100 ^ 100 * ((N : ℝ) / K) ^ 99) :
    l * L ^ 2 ≤ 100 * Real.exp (99 / 100 * L) := by
  have h2 : l * L ^ 2 ≤ Real.log K * (Real.log ((N : ℝ) / K) + 2) ^ 2 :=
    mul_le_mul hlK (pow_le_pow_left₀ hL0 hLplus2 2) (sq_nonneg L) (Real.log_nonneg (by linarith only [hK]))
  have h3 : (l * L ^ 2) ^ 100 ≤ (100 * Real.exp (99 / 100 * L)) ^ 100 := by
    have h3a : (l * L ^ 2) ^ 100 ≤ (Real.log K * (Real.log ((N : ℝ) / K) + 2) ^ 2) ^ 100 :=
      pow_le_pow_left₀ (by positivity) h2 100
    have h3b : 100 ^ 100 * ((N : ℝ) / K) ^ 99 ≤ 100 ^ 100 * n ^ 99 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hr2]) hnr 99) (by positivity)
    have h3c : (100 * Real.exp (99 / 100 * L)) ^ 100 = 100 ^ 100 * n ^ 99 := by
      rw [mul_pow, ← Real.exp_nat_mul,
        show ((100 : ℕ) : ℝ) * (99 / 100 * L) = ((99 : ℕ) : ℝ) * L by push_cast; ring,
        Real.exp_nat_mul, hLexp]
    exact (h3a.trans (hlog.trans h3b)).trans h3c.symm.le
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 100 ≠ 0)).1 h3

theorem h1_main : ∃ c : ℝ, 0 < c ∧ ∀ K N T : ℕ, 2 ≤ K → 2 * K ≤ N →
    (K : ℝ) * Real.log ((N : ℝ) / K) ≤ T →
    (Real.log K * (Real.log ((N : ℝ) / K) + 2) ^ 2) ^ 100 ≤ 100 ^ 100 * ((N : ℝ) / K) ^ 99 →
    ∀ π : List (Fin N → Fin K) → List (Fin K × Bool) → Fin K → ℝ, IsLearner π →
      ∃ (e : ℕ → Fin N → Fin K) (ℓ : ℕ → Fin K → Bool),
        c * Real.sqrt (T * K * Real.log ((N : ℝ) / K)) ≤ regret K N T π e ℓ := by
  refine ⟨1 / 2000, by norm_num, ?_⟩
  intro K N T hK hN hT hlog π hπ
  -- the sizes: `k = K / 2` batches of `p = N / (2 * k)` pairs (`n = 2 * p` experts per batch)
  have hk0 : 0 < K / 2 := by omega
  have hkK : K / 2 * 2 ≤ K := Nat.div_mul_le_self K 2
  have hk2pos : 0 < K / 2 * 2 := by omega
  have hp2 : 2 ≤ N / (K / 2 * 2) := (Nat.le_div_iff_mul_le hk2pos).2 (by omega)
  have hkpN : K / 2 * (N / (K / 2 * 2) * 2) ≤ N := by
    rw [show K / 2 * (N / (K / 2 * 2) * 2) = K / 2 * 2 * (N / (K / 2 * 2)) by ring]
    exact Nat.mul_div_le N (K / 2 * 2)
  have hNlt : N < K / 2 * 2 * (N / (K / 2 * 2) + 1) := Nat.lt_mul_div_succ N hk2pos
  have hK3 : K ≤ 3 * (K / 2) := by omega
  have hk1 : K / 2 + 1 ≤ K := by omega
  have hm32 : 32 * T < K / 2 * (32 * T / (K / 2) + 1) := Nat.lt_mul_div_succ (32 * T) hk0
  generalize hkdef : K / 2 = k at hk0 hkK hk2pos hp2 hkpN hNlt hK3 hk1 hm32
  generalize hpdef : N / (k * 2) = p at hp2 hkpN hNlt
  generalize hmdef : 32 * T / k + 1 = m at hm32
  have hp0 : 0 < p := by omega
  have hm0 : 0 < m := hmdef ▸ Nat.succ_pos _
  set n : ℕ := 2 * p with hndef
  have hn4 : 4 ≤ n := by omega
  have hnK : N ≤ n * K := by
    have h1 : p + 1 ≤ n := by omega
    have h2 : k * 2 * (p + 1) ≤ K * n := Nat.mul_le_mul hkK h1
    have h3 : K * n = n * K := mul_comm K n
    omega
  have hnK3 : n * K ≤ 3 * N := by
    have h1 : n * K ≤ n * (3 * k) := Nat.mul_le_mul_left n hK3
    have h2 : n * (3 * k) = 3 * (k * (p * 2)) := by rw [hndef]; ring
    have h3 : 3 * (k * (p * 2)) ≤ 3 * N := Nat.mul_le_mul_left 3 hkpN
    exact h1.trans (h2.le.trans h3)
  let C : Cfg K N := ⟨k, p, hk0, hkK, hkpN⟩
  -- real facts
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith only [hKr]
  have hk0r : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hkKr : (k : ℝ) * 2 ≤ K := by exact_mod_cast hkK
  have hK3r : (K : ℝ) ≤ 3 * k := by exact_mod_cast hK3
  have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn0r : (0 : ℝ) < n := by linarith only [hn4r]
  have hr2 : (2 : ℝ) ≤ (N : ℝ) / K := by
    rw [le_div_iff₀ hKpos]; exact_mod_cast hN
  have hlogr : 0.6931 < Real.log ((N : ℝ) / K) :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hr2)
  have hnr : (N : ℝ) / K ≤ n := by
    rw [div_le_iff₀ hKpos]; exact_mod_cast hnK
  have hn3mul : (n : ℝ) ≤ 3 * ((N : ℝ) / K) := by
    rw [← mul_div_assoc, le_div_iff₀ hKpos]; exact_mod_cast hnK3
  have hn3r : (n : ℝ) ≤ ((N : ℝ) / K) ^ 3 := by
    have hsq : (3 : ℝ) ≤ ((N : ℝ) / K) ^ 2 := by nlinarith only [hr2]
    calc (n : ℝ) ≤ 3 * ((N : ℝ) / K) := hn3mul
      _ ≤ ((N : ℝ) / K) ^ 2 * ((N : ℝ) / K) := mul_le_mul_of_nonneg_right hsq (by linarith only [hr2])
      _ = ((N : ℝ) / K) ^ 3 := by ring
  have hLexp : Real.exp (Real.log n) = n := Real.exp_log hn0r
  have hLr : Real.log ((N : ℝ) / K) ≤ Real.log n := Real.log_le_log (by linarith only [hr2]) hnr
  have hL3 : Real.log n ≤ 3 * Real.log ((N : ℝ) / K) := by
    have := Real.log_le_log hn0r hn3r
    rwa [Real.log_pow] at this
  have hLplus2 : Real.log n ≤ Real.log ((N : ℝ) / K) + 2 := by
    have h3e : (3 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
    have hn_exp : (n : ℝ) ≤ Real.exp 2 * ((N : ℝ) / K) :=
      hn3mul.trans (mul_le_mul_of_nonneg_right h3e (by linarith only [hr2]))
    have hlog_le := Real.log_le_log hn0r hn_exp
    rw [Real.log_mul (Real.exp_pos _).ne' (by linarith only [hr2]), Real.log_exp] at hlog_le
    linarith only [hlog_le]
  have hL0 : 0 ≤ Real.log n := by linarith only [hlogr, hLr]
  generalize hLdef : Real.log n = L at hLexp hLr hL3 hLplus2 hL0
  have hl : 0.6931 < Real.log ((k : ℝ) + 1) :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9] : (0.6931 : ℝ) < Real.log 2)
      (Real.log_le_log (by norm_num) (by linarith only [hk0r] : (2 : ℝ) ≤ k + 1))
  have hlK : Real.log ((k : ℝ) + 1) ≤ Real.log K :=
    Real.log_le_log (by positivity) (by exact_mod_cast hk1)
  generalize hldef : Real.log ((k : ℝ) + 1) = l at hl hlK
  have hlL2 : l * L ^ 2 ≤ 100 * Real.exp (99 / 100 * L) :=
    l_mul_L_sq_le hKr hr2 hnr (by linarith only [hl]) hlK hL0 hLplus2 hLexp hlog
  clear hlog
  have hTk : (k : ℝ) ≤ T := by
    have h1 := mul_le_mul hkKr hlogr.le (by norm_num) hKpos.le
    linarith only [h1, hT, hk0r]
  have hT0 : (0 : ℝ) < T := by linarith only [hk0r, hTk]
  -- the bias `ε`
  have he2 : 0 ≤ 1 / 13200 * k * L / T := by positivity
  have hε2T : Real.sqrt (1 / 13200 * k * L / T) ^ 2 * T = 1 / 13200 * k * L := by
    rw [Real.sq_sqrt he2]; field_simp
  generalize hεdef : Real.sqrt (1 / 13200 * k * L / T) = ε at hε2T
  have hε0 : 0 ≤ ε := by rw [← hεdef]; exact Real.sqrt_nonneg _
  have hεsmall : ε ^ 2 ≤ 1 / 13200 * L := by
    nlinarith only [hε2T, hTk, hT0, sq_nonneg ε, hL0]
  have hε12 : ε < 1 / 2 := by
    have h1 : ε ^ 2 * (2 * k * Real.log ((N : ℝ) / K)) ≤ ε ^ 2 * T := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg ε)
      nlinarith only [hkKr, hT, hlogr]
    have h2 : 0 < (k : ℝ) * Real.log ((N : ℝ) / K) := by positivity
    have h3 : ε ^ 2 < 1 / 4 := by nlinarith only [h1, h2, hε2T, hL3, hk0r]
    nlinarith only [h3, hε0]
  -- the other parameters
  have hCc : 64 / (8 * l) * Real.exp (-(8 * l / 8)) = 8 / (l * (k + 1)) := by
    have : Real.exp (-(8 * l / 8)) = 1 / ((k : ℝ) + 1) := by
      rw [show 8 * l / 8 = l by ring, Real.exp_neg, ← hldef, Real.exp_log (by positivity)]
      simp
    rw [this]; field_simp; ring
  let P : Pm := ⟨ε, k * n / 2, 8 * l, 64 / (8 * l) * Real.exp (-(8 * l / 8)), m⟩
  have hP : P.Ok := ⟨hε0, hε12.le, div_pos (mul_pos (by linarith only [hk0r]) hn0r) two_pos,
    by linarith only [hl],
    mul_nonneg (div_nonneg (by norm_num) (by linarith only [hl])) (Real.exp_pos _).le, hm0⟩
  -- `m * (4 * ε ^ 2) ≤ L / 100`
  have hmr : (m : ℝ) ≤ 32 * T / k + 1 := by
    rw [← hmdef]; push_cast
    have := Nat.cast_div_le (α := ℝ) (m := 32 * T) (n := k)
    push_cast at this
    linarith only [this]
  have hmu : (m : ℝ) * (4 * ε ^ 2) ≤ L / 100 := by
    have h3 : 32 * (T : ℝ) / k * (4 * ε ^ 2) = 128 * (1 / 13200) * L := by
      rw [div_mul_eq_mul_div, div_eq_iff (by linarith only [hk0r])]
      calc 32 * (T : ℝ) * (4 * ε ^ 2) = 128 * (ε ^ 2 * T) := by ring
        _ = 128 * (1 / 13200 * k * L) := by rw [hε2T]
        _ = 128 * (1 / 13200) * L * k := by ring
    have h4 := mul_le_mul_of_nonneg_right hmr (by positivity : (0 : ℝ) ≤ 4 * ε ^ 2)
    rw [add_mul, one_mul, h3] at h4
    linarith only [h4, hεsmall]
  -- `ρ ^ m ≤ exp (L / 100)` and `ρ ^ m + θ ^ m - 2 ≤ (L / 100) ^ 2 * exp (L / 100)`
  have hρ_u : ρ P ^ P.m ≤ Real.exp ((m : ℝ) * (4 * ε ^ 2)) := by
    have h1 : ρ P ≤ Real.exp (4 * ε ^ 2) := by
      show 1 + 4 * ε ^ 2 ≤ _
      linarith only [Real.add_one_le_exp (4 * ε ^ 2)]
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by unfold ρ; positivity) h1 m
  have hρ : ρ P ^ P.m ≤ Real.exp (L / 100) := hρ_u.trans (Real.exp_le_exp.2 hmu)
  have hθ_u : θ P ^ P.m ≤ Real.exp (-((m : ℝ) * (4 * ε ^ 2))) := by
    have h1 : θ P ≤ Real.exp (-(4 * ε ^ 2)) := by
      show 1 - 4 * ε ^ 2 ≤ _
      linarith only [Real.add_one_le_exp (-(4 * ε ^ 2))]
    have e : -((m : ℝ) * (4 * ε ^ 2)) = (m : ℝ) * (-(4 * ε ^ 2)) := by ring
    rw [e, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (θ_nonneg hP) h1 m
  have hquad : ρ P ^ P.m + θ P ^ P.m - 2 ≤ (L / 100) ^ 2 * Real.exp (L / 100) := by
    set u := (m : ℝ) * (4 * ε ^ 2)
    have hu0 : 0 ≤ u := by positivity
    calc ρ P ^ P.m + θ P ^ P.m - 2
        ≤ Real.exp u + Real.exp (-u) - 2 := by linarith only [hρ_u, hθ_u]
      _ ≤ u ^ 2 * Real.exp u := exp_add_exp_neg_sub_two_le u hu0
      _ ≤ (L / 100) ^ 2 * Real.exp (L / 100) :=
          mul_le_mul (pow_le_pow_left₀ hu0 hmu 2) (Real.exp_le_exp.2 hmu) (Real.exp_pos _).le (by positivity)
  -- `q * (ρ ^ m + θ ^ m - 2) ≤ 0.122 * n`
  have hFq : (8 * l) * (ρ P ^ P.m + θ P ^ P.m - 2) ≤ 0.122 * n := by
    have h1 : (8 * l) * (ρ P ^ P.m + θ P ^ P.m - 2) ≤ (8 * l) * ((L / 100) ^ 2 * Real.exp (L / 100)) :=
      mul_le_mul_of_nonneg_left hquad (by linarith only [hl])
    have h2 : (8 * l) * ((L / 100) ^ 2 * Real.exp (L / 100)) =
        8 / 10000 * (l * L ^ 2) * Real.exp (L / 100) := by ring
    have h3 : 8 / 10000 * (l * L ^ 2) * Real.exp (L / 100) ≤
        8 / 10000 * (100 * Real.exp (99 / 100 * L)) * Real.exp (L / 100) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left hlL2 (by positivity)
    have h4 : 8 / 10000 * (100 * Real.exp (99 / 100 * L)) * Real.exp (L / 100) = 0.08 * n := by
      have e : Real.exp (99 / 100 * L) * Real.exp (L / 100) = n := by
        rw [← Real.exp_add, ← hLexp]; congr 1; ring
      calc 8 / 10000 * (100 * Real.exp (99 / 100 * L)) * Real.exp (L / 100)
          = 0.08 * (Real.exp (99 / 100 * L) * Real.exp (L / 100)) := by ring
        _ = 0.08 * n := by rw [e]
    linarith only [h1, h2, h3, h4, hn0r]
  -- `ε ^ 2 Cc T ≤ L / 1100`
  have hE : ε ^ 2 * (64 / (8 * l) * Real.exp (-(8 * l / 8))) * T ≤ L / 1100 := by
    rw [hCc, show ε ^ 2 * (8 / (l * (k + 1))) * T = (ε ^ 2 * T) * 8 / (l * (k + 1)) by ring, hε2T,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    have hlk : 0.6931 * ((k : ℝ) + 1) ≤ l * ((k : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hl.le (by linarith only [hk0r])
    have hlkL := mul_le_mul_of_nonneg_left hlk hL0
    nlinarith only [hlkL, hk0r, hL0]
  have hkm : 32 * (T : ℝ) ≤ k * m := by exact_mod_cast hm32.le
  -- the potential bound
  have hΨ : Ψ C P T (fun _ _ => 1) (fun _ => 0) ≤ 9 / 10 * (T * (k * n)) := by
    rw [psi_one]
    have hgB := gB_one_le P hP (p := C.p) hp0 T
    have hstep : T * ((1 / 2) * ((C.k : ℝ) * ((2 * C.p : ℕ) : ℝ)) + P.ϑ / 4 +
          (C.k : ℝ) * gB P T (fun _ : Exp C.p => (1 : ℝ)) 0) +
          3 * ((2 * C.p : ℕ) : ℝ) / 2 * ((T : ℝ) * T / P.m) ≤
        T * ((1 / 2) * (k * n) + (k * n / 2) / 4 +
          k * (n * ρ P ^ P.m / (4 * (k * n / 2)) +
            ((8 * l) * (ρ P ^ P.m + θ P ^ P.m - 2) + 4 * ε ^ 2 * P.Cc * T * ρ P ^ P.m) / 2)) +
          3 * n / 2 * ((T : ℝ) * T / m) := by
      have hk_mul : (C.k : ℝ) * gB P T (fun _ : Exp C.p => (1 : ℝ)) 0 ≤
          (k : ℝ) * (n * ρ P ^ P.m / (4 * (k * n / 2)) +
            ((8 * l) * (ρ P ^ P.m + θ P ^ P.m - 2) + 4 * ε ^ 2 * P.Cc * T * ρ P ^ P.m) / 2) :=
        mul_le_mul_of_nonneg_left (by simpa [C, P, hndef] using hgB) (by positivity)
      have hcast : ((2 * C.p : ℕ) : ℝ) = (n : ℝ) := by simp [C, hndef]
      rw [hcast]
      change T * ((1 / 2) * (k * n) + (k * n / 2) / 4 +
          k * gB P T (fun _ : Exp C.p => (1 : ℝ)) 0) + 3 * n / 2 * ((T : ℝ) * T / m) ≤ _
      exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right hk_mul _) hT0.le) _
    exact hstep.trans (arith k n T m (ρ P ^ P.m) ((8 * l) * (ρ P ^ P.m + θ P ^ P.m - 2)) (ε ^ 2) _ L
      hk0r hT0 (by exact_mod_cast hm0) hkm hLexp hn4r (one_le_pow₀ (ρ_ge_one hP)) hρ hFq hE)
  obtain ⟨e, ℓ, h⟩ := lower C P hP hε12 le_rfl hp0 T π hπ (ε * T / 10) (by
    have hcast : ((2 * C.p : ℕ) : ℝ) = (n : ℝ) := by simp [C, hndef]
    rw [hcast]
    show ε * T / 10 * (k * n) ≤ ε * (T * (k * n) - Ψ C P T (fun _ _ => 1) (fun _ => 0))
    have h1 := mul_le_mul_of_nonneg_left hΨ hε0
    have h2 : ε * T / 10 * (k * n) = ε * (T * (k * n)) - ε * (9 / 10 * (T * (k * n))) := by ring
    have h3 : ε * (T * (k * n) - Ψ C P T (fun _ _ => 1) (fun _ => 0)) =
        ε * (T * (k * n)) - ε * Ψ C P T (fun _ _ => 1) (fun _ => 0) := by ring
    linarith only [h1, h2, h3])
  refine ⟨e, ℓ, le_trans ?_ h⟩
  -- `c √(T K log (N/K)) ≤ ε T / 10`
  have hA : 0 ≤ (T : ℝ) * K * Real.log ((N : ℝ) / K) := by positivity
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero), mul_pow,
    Real.sq_sqrt hA]
  have hKL : (K : ℝ) * Real.log ((N : ℝ) / K) ≤ 3 * k * L :=
    mul_le_mul hK3r hLr (by linarith only [hlogr]) (by linarith only [hk0r])
  have h1 := mul_le_mul_of_nonneg_left hKL hT0.le
  have h2 : (ε * T / 10) ^ 2 = 1 / 13200 * k * L * T / 100 := by
    rw [div_pow, mul_pow, sq (T : ℝ), ← mul_assoc, hε2T]; norm_num
  rw [h2]
  have h3 : 0 ≤ (T : ℝ) * (k * L) := by positivity
  have h1' : (T : ℝ) * K * Real.log ((N : ℝ) / K) ≤ 3 * ((T : ℝ) * (k * L)) := by
    have e1 : (T : ℝ) * K * Real.log ((N : ℝ) / K) = (T : ℝ) * ((K : ℝ) * Real.log ((N : ℝ) / K)) := by ring
    have e2 : (T : ℝ) * (3 * k * L) = 3 * ((T : ℝ) * (k * L)) := by ring
    linarith only [h1, e1, e2]
  have h2' : 1 / 13200 * (k : ℝ) * L * T / 100 = 1 / 1320000 * ((T : ℝ) * (k * L)) := by ring
  rw [h2']
  linarith only [h1', h3]

end OMA.BanditPaired

theorem OMA.solution :
    OMA.R_minimax_regret_bandits_expert_advice_oblivious_adversary_R1_H2_R1_H3_R1.H1 :=
  OMA.BanditPaired.h1_main
