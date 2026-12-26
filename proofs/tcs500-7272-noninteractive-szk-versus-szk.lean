import OMAStatements.S_tcs500_7272_noninteractive_szk_versus_szk

open OMA.S_tcs500_7272_noninteractive_szk_versus_szk

namespace OMA_tcs500_7272_Proof

private lemma data_processing {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (p q : α → ℝ) :
    tvDist (pushforward f p) (pushforward f q) ≤ tvDist p q := by
  unfold tvDist pushforward
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    ∑ y : β, |∑ x ∈ Finset.univ.filter (fun x => f x = y), p x -
              ∑ x ∈ Finset.univ.filter (fun x => f x = y), q x|
      = ∑ y : β, |∑ x ∈ Finset.univ.filter (fun x => f x = y), (p x - q x)| := by
          congr 1; ext y; rw [Finset.sum_sub_distrib]
    _ ≤ ∑ y : β, ∑ x ∈ Finset.univ.filter (fun x => f x = y), |p x - q x| := by
          apply Finset.sum_le_sum
          intro y _
          exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : α, |p x - q x| := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun x _ => Finset.mem_univ (f x))]

private lemma tvDist_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p q : β → ℝ) :
    tvDist (p ∘ e) (q ∘ e) = tvDist p q := by
  unfold tvDist
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private lemma sum_prod_const {α : Type*} [Fintype α] (k : ℕ) (g : α → ℝ) :
    (∑ f : Fin k → α, ∏ i : Fin k, g (f i)) = (∑ a : α, g a) ^ k := by
  have h := (Fintype.prod_sum (fun (_ : Fin k) (a : α) => g a)).symm
  simpa using h

private lemma isDist_prodPow {α : Type*} [Fintype α] (k : ℕ) (p : α → ℝ) (hp : IsDist p) :
    IsDist (prodPow k p) := by
  constructor
  · intro xs
    exact Finset.prod_nonneg (fun i _ => hp.1 (xs i))
  · unfold prodPow
    rw [sum_prod_const, hp.2, one_pow]

private lemma prod_tvDist_le {α β : Type*} [Fintype α] [Fintype β]
    (p₁ q₁ : α → ℝ) (p₂ q₂ : β → ℝ)
    (hp₁ : IsDist p₁) (hq₂ : IsDist q₂) :
    tvDist (fun z : α × β => p₁ z.1 * p₂ z.2) (fun z : α × β => q₁ z.1 * q₂ z.2) ≤
      tvDist p₁ q₁ + tvDist p₂ q₂ := by
  unfold tvDist
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    ∑ z : α × β, |p₁ z.1 * p₂ z.2 - q₁ z.1 * q₂ z.2|
      = ∑ x : α, ∑ y : β, |p₁ x * (p₂ y - q₂ y) + (p₁ x - q₁ x) * q₂ y| := by
          rw [Fintype.sum_prod_type]
          congr 1; ext x; congr 1; ext y; congr 1; ring
    _ ≤ ∑ x : α, ∑ y : β, (|p₁ x * (p₂ y - q₂ y)| + |(p₁ x - q₁ x) * q₂ y|) := by
          apply Finset.sum_le_sum; intro x _
          apply Finset.sum_le_sum; intro y _
          exact abs_add_le _ _
    _ = (∑ x : α, ∑ y : β, p₁ x * |p₂ y - q₂ y|) +
        (∑ x : α, ∑ y : β, |p₁ x - q₁ x| * q₂ y) := by
          simp_rw [Finset.sum_add_distrib, abs_mul]
          congr 1
          · congr 1; ext x; congr 1; ext y; rw [abs_of_nonneg (hp₁.1 x)]
          · congr 1; ext x; congr 1; ext y; rw [abs_of_nonneg (hq₂.1 y)]
    _ = (∑ x : α, p₁ x) * (∑ y : β, |p₂ y - q₂ y|) +
        (∑ x : α, |p₁ x - q₁ x|) * (∑ y : β, q₂ y) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = ∑ x : α, |p₁ x - q₁ x| + ∑ y : β, |p₂ y - q₂ y| := by
          rw [hp₁.2, hq₂.2, one_mul, mul_one, add_comm]

private lemma prodPow_tvDist_le {α : Type*} [Fintype α] (k : ℕ) (p q : α → ℝ)
    (hp : IsDist p) (hq : IsDist q) :
    tvDist (prodPow k p) (prodPow k q) ≤ (k : ℝ) * tvDist p q := by
  induction k with
  | zero =>
    unfold tvDist prodPow
    simp
  | succ k ih =>
    let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
      { toFun := fun xs => (xs 0, fun i => xs i.succ)
        invFun := fun z => Fin.cons z.1 z.2
        left_inv := fun xs => by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp
        right_inv := fun z => by
          ext
          · simp
          · simp }
    have hp_eq : prodPow (k + 1) p = (fun z : α × (Fin k → α) => p z.1 * prodPow k p z.2) ∘ e := by
      ext xs
      simp [prodPow, e, Fin.prod_univ_succ]
    have hq_eq : prodPow (k + 1) q = (fun z : α × (Fin k → α) => q z.1 * prodPow k q z.2) ∘ e := by
      ext xs
      simp [prodPow, e, Fin.prod_univ_succ]
    rw [hp_eq, hq_eq, tvDist_equiv]
    have hstep := prod_tvDist_le p q (prodPow k p) (prodPow k q) hp (isDist_prodPow k q hq)
    push_cast
    linarith

private lemma xor_polarization {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : IsDist p) (hq : IsDist q) :
    IsDist (xorMixSame p q) ∧ IsDist (xorMixDiff p q) ∧
    tvDist (xorMixSame p q) (xorMixDiff p q) = (tvDist p q) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro z
      unfold xorMixSame
      have h1 : 0 ≤ p z.1 * p z.2 := mul_nonneg (hp.1 z.1) (hp.1 z.2)
      have h2 : 0 ≤ q z.1 * q z.2 := mul_nonneg (hq.1 z.1) (hq.1 z.2)
      linarith
    · unfold xorMixSame
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hp.2, hq.2]
      norm_num
  · constructor
    · intro z
      unfold xorMixDiff
      have h1 : 0 ≤ p z.1 * q z.2 := mul_nonneg (hp.1 z.1) (hq.1 z.2)
      have h2 : 0 ≤ q z.1 * p z.2 := mul_nonneg (hq.1 z.1) (hp.1 z.2)
      linarith
    · unfold xorMixDiff
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hp.2, hq.2]
      norm_num
  · unfold tvDist xorMixSame xorMixDiff
    rw [Fintype.sum_prod_type]
    have hterm : ∀ x y : α,
        |(1 / 2 : ℝ) * (p x * p y + q x * q y) - (1 / 2 : ℝ) * (p x * q y + q x * p y)| =
          (1 / 2 : ℝ) * (|p x - q x| * |p y - q y|) := by
      intro x y
      have hfac : (1 / 2 : ℝ) * (p x * p y + q x * q y) - (1 / 2 : ℝ) * (p x * q y + q x * p y) =
          (1 / 2 : ℝ) * ((p x - q x) * (p y - q y)) := by ring
      rw [hfac, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    ring

private lemma isDist_niszkTranscript {R P : Type*} [Fintype R] [Fintype P]
    (crs : R → ℝ) (prover : R → P → ℝ)
    (hcrs : IsDist crs) (hprov : ∀ r, IsDist (prover r)) :
    IsDist (niszkTranscript crs prover) := by
  constructor
  · intro z
    exact mul_nonneg (hcrs.1 z.1) ((hprov z.1).1 z.2)
  · unfold niszkTranscript
    rw [Fintype.sum_prod_type]
    have hinner : ∀ r : R, ∑ p : P, crs r * prover r p = crs r := by
      intro r
      rw [← Finset.mul_sum, (hprov r).2, mul_one]
    simp_rw [hinner]
    exact hcrs.2

private lemma niszk_parallel_szk {X : Type} (yesSet noSet : Set X) (c s ε : ℝ) (k : ℕ)
    (hc : 0 ≤ c) (hs : 0 ≤ s)
    (h : HasNISZKProtocol yesSet noSet c s ε) :
    HasParallelSZKProtocol yesSet noSet k (c ^ k) (s ^ k) ((k : ℝ) * ε) := by
  classical
  rcases h with ⟨rLen, pLen, crs, prover, V, sim, hdist, hcomp, hsound, hzk⟩
  let vMsg : ∀ x, (Fin k → Fin (rLen x)) → ℝ := fun x => prodPow k (crs x)
  let provK : ∀ x, (Fin k → Fin (rLen x)) → (Fin k → Fin (pLen x)) → ℝ :=
    fun x rs ps => ∏ i : Fin k, prover x (rs i) (ps i)
  let VK : ∀ x, (Fin k → Fin (rLen x)) × (Fin k → Fin (pLen x)) → Bool :=
    fun x z => decide (∀ i : Fin k, V x (z.1 i, z.2 i) = true)
  let simK : ∀ x, (Fin k → Fin (rLen x)) × (Fin k → Fin (pLen x)) → ℝ :=
    fun x z => ∏ i : Fin k, sim x (z.1 i, z.2 i)
  let pairEquiv : ∀ x, ((Fin k → Fin (rLen x)) × (Fin k → Fin (pLen x))) ≃
      (Fin k → Fin (rLen x) × Fin (pLen x)) :=
    fun _ =>
      { toFun := fun z i => (z.1 i, z.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun z => by cases z; rfl
        right_inv := fun f => by ext i <;> rfl }
  refine ⟨rLen, pLen, vMsg, provK, VK, simK, ?_, ?_, ?_, ?_⟩
  · intro x
    rcases hdist x with ⟨hcrs, hprov, hsim⟩
    refine ⟨isDist_prodPow k (crs x) hcrs, ?_, ?_⟩
    · intro rs
      constructor
      · intro ps
        exact Finset.prod_nonneg (fun i _ => (hprov (rs i)).1 (ps i))
      · dsimp only [provK]
        rw [← Fintype.prod_sum (fun i p => prover x (rs i) p)]
        simp [fun i => (hprov (rs i)).2]
    · constructor
      · intro z
        exact Finset.prod_nonneg (fun i _ => hsim.1 (z.1 i, z.2 i))
      · dsimp only [simK]
        have heq : ∑ z : (Fin k → Fin (rLen x)) × (Fin k → Fin (pLen x)),
            ∏ i : Fin k, sim x (z.1 i, z.2 i) =
            ∑ f : Fin k → Fin (rLen x) × Fin (pLen x), ∏ i : Fin k, sim x (f i) :=
          Fintype.sum_equiv (pairEquiv x) _ _ (fun _ => rfl)
        rw [heq, sum_prod_const, hsim.2, one_pow]
  · intro x hx
    have hcomp_x := hcomp x hx
    unfold acceptProb
    have hrew :
        ∑ z : (Fin k → Fin (rLen x)) × (Fin k → Fin (pLen x)),
          (if VK x z then vMsg x z.1 * provK x z.1 z.2 else 0) =
        ∑ f : Fin k → Fin (rLen x) × Fin (pLen x),
          ∏ i : Fin k, (if V x (f i) then niszkTranscript (crs x) (prover x) (f i) else 0) := by
      refine Fintype.sum_equiv (pairEquiv x) _ _ (fun z => ?_)
      have hpe : ∀ i, pairEquiv x z i = (z.1 i, z.2 i) := fun _ => rfl
      simp_rw [hpe]
      by_cases hall : ∀ i : Fin k, V x (z.1 i, z.2 i) = true
      · have hVK : VK x z = true := decide_eq_true hall
        rw [if_pos hVK]
        have hprod : ∏ i : Fin k,
            (if V x (z.1 i, z.2 i) = true then niszkTranscript (crs x) (prover x) (z.1 i, z.2 i) else 0) =
            ∏ i : Fin k, (crs x (z.1 i) * prover x (z.1 i) (z.2 i)) := by
          apply Finset.prod_congr rfl
          intro i _
          rw [if_pos (hall i)]
          rfl
        rw [hprod, Finset.prod_mul_distrib]
        rfl
      · have hVK : VK x z = false := decide_eq_false hall
        rw [if_neg (by simp [hVK])]
        have ⟨i₀, hi₀⟩ : ∃ i : Fin k, V x (z.1 i, z.2 i) ≠ true := by
          by_contra hno
          apply hall
          intro i
          by_contra hi
          exact hno ⟨i, hi⟩
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i₀)
        rw [if_neg hi₀]
    rw [hrew, sum_prod_const k (fun z => if V x z = true then niszkTranscript (crs x) (prover x) z else 0)]
    exact pow_le_pow_left₀ hc hcomp_x k
  · intro x hx cheat hcheat
    rcases hdist x with ⟨hcrs, hprov, _⟩
    let good : Fin (rLen x) → Prop := fun r => ∃ p : Fin (pLen x), V x (r, p) = true
    have hnonempty_p : Nonempty (Fin (pLen x)) := by
      by_cases hr : Nonempty (Fin (rLen x))
      · obtain ⟨r₀⟩ := hr
        by_contra hemp
        have hsum0 : ∑ p : Fin (pLen x), prover x r₀ p = 0 := by
          have : IsEmpty (Fin (pLen x)) := not_nonempty_iff.mp hemp
          simp
        linarith [(hprov r₀).2]
      · have hsum0 : ∑ r : Fin (rLen x), crs x r = 0 := by
          have : IsEmpty (Fin (rLen x)) := not_nonempty_iff.mp hr
          simp
        linarith [hcrs.2]
    let p₀ : Fin (pLen x) := Classical.arbitrary (Fin (pLen x))
    let bestP : Fin (rLen x) → Fin (pLen x) :=
      fun r => if hgood : good r then Classical.choose hgood else p₀
    let bestCheat : Fin (rLen x) → Fin (pLen x) → ℝ :=
      fun r p => if p = bestP r then 1 else 0
    have hbest_dist : ∀ r, IsDist (bestCheat r) := by
      intro r
      constructor
      · intro p
        dsimp only [bestCheat]
        split_ifs <;> norm_num
      · dsimp only [bestCheat]
        simp
    have hgood_sum_le : ∑ r : Fin (rLen x), (if good r then crs x r else 0) ≤ s := by
      have hbest_acc : acceptProb (V x) (niszkTranscript (crs x) bestCheat) =
          ∑ r : Fin (rLen x), (if good r then crs x r else 0) := by
        unfold acceptProb niszkTranscript
        rw [Fintype.sum_prod_type]
        congr 1; ext r
        have hinner : ∑ p : Fin (pLen x),
            (if V x (r, p) = true then crs x r * bestCheat r p else 0) =
            if V x (r, bestP r) = true then crs x r else 0 := by
          rw [Finset.sum_eq_single (bestP r)]
          · simp [bestCheat]
          · intro p _ hne
            simp [bestCheat, hne]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [hinner]
        by_cases hg : good r
        · have hvbest : V x (r, bestP r) = true := by
            dsimp only [bestP]
            rw [dif_pos hg]
            exact Classical.choose_spec hg
          rw [if_pos hvbest, if_pos hg]
        · have hvbest : ¬ (V x (r, bestP r) = true) := fun htrue => hg ⟨bestP r, htrue⟩
          rw [if_neg hvbest, if_neg hg]
      rw [← hbest_acc]
      exact hsound x hx bestCheat hbest_dist
    have hgood_sum_nonneg : 0 ≤ ∑ r : Fin (rLen x), (if good r then crs x r else 0) := by
      apply Finset.sum_nonneg
      intro r _
      split_ifs
      · exact hcrs.1 r
      · norm_num
    unfold acceptProb
    rw [Fintype.sum_prod_type]
    calc
      ∑ rs : Fin k → Fin (rLen x), ∑ ps : Fin k → Fin (pLen x),
          (if VK x (rs, ps) = true then vMsg x rs * cheat rs ps else 0)
        ≤ ∑ rs : Fin k → Fin (rLen x),
            ∏ i : Fin k, (if good (rs i) then crs x (rs i) else 0) := by
          apply Finset.sum_le_sum
          intro rs _
          by_cases hall : ∀ i : Fin k, good (rs i)
          · have hprod_eq : ∏ i : Fin k, (if good (rs i) then crs x (rs i) else 0) = vMsg x rs := by
              dsimp only [vMsg, prodPow]
              apply Finset.prod_congr rfl
              intro i _
              rw [if_pos (hall i)]
            rw [hprod_eq]
            have hle1 : ∑ ps : Fin k → Fin (pLen x),
                (if VK x (rs, ps) = true then vMsg x rs * cheat rs ps else 0) ≤
                ∑ ps : Fin k → Fin (pLen x), vMsg x rs * cheat rs ps := by
              apply Finset.sum_le_sum
              intro ps _
              split_ifs
              · exact le_rfl
              · exact mul_nonneg ((isDist_prodPow k (crs x) hcrs).1 rs) ((hcheat rs).1 ps)
            calc
              _ ≤ ∑ ps : Fin k → Fin (pLen x), vMsg x rs * cheat rs ps := hle1
              _ = vMsg x rs * ∑ ps : Fin k → Fin (pLen x), cheat rs ps := by rw [← Finset.mul_sum]
              _ = vMsg x rs := by rw [(hcheat rs).2, mul_one]
          · have ⟨i₀, hi₀⟩ : ∃ i : Fin k, ¬ good (rs i) := by
              by_contra hno
              apply hall
              intro i
              by_contra hi
              exact hno ⟨i, hi⟩
            have hlhs : ∑ ps : Fin k → Fin (pLen x),
                (if VK x (rs, ps) = true then vMsg x rs * cheat rs ps else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro ps _
              have hfalse : ¬ (VK x (rs, ps) = true) := by
                intro htrue
                have hallV : ∀ i, V x (rs i, ps i) = true := of_decide_eq_true htrue
                exact hi₀ ⟨ps i₀, hallV i₀⟩
              rw [if_neg hfalse]
            have hrhs : ∏ i : Fin k, (if good (rs i) then crs x (rs i) else 0) = 0 := by
              apply Finset.prod_eq_zero (Finset.mem_univ i₀)
              rw [if_neg hi₀]
            rw [hlhs, hrhs]
      _ = (∑ r : Fin (rLen x), (if good r then crs x r else 0)) ^ k :=
          sum_prod_const k (fun r => if good r then crs x r else 0)
      _ ≤ s ^ k := pow_le_pow_left₀ hgood_sum_nonneg hgood_sum_le k
  · intro x hx
    rcases hdist x with ⟨hcrs, hprov, hsim⟩
    have hreal_eq : (fun z : (Fin k → Fin (rLen x)) × (Fin k → Fin (pLen x)) =>
        vMsg x z.1 * provK x z.1 z.2) =
        prodPow k (niszkTranscript (crs x) (prover x)) ∘ (pairEquiv x) := by
      ext z
      dsimp only [vMsg, provK, prodPow, niszkTranscript, Function.comp_apply, pairEquiv]
      rw [← Finset.prod_mul_distrib]
      rfl
    have hsim_eq : simK x = prodPow k (sim x) ∘ (pairEquiv x) := by
      ext z
      rfl
    rw [hreal_eq, hsim_eq, tvDist_equiv]
    have hsub := prodPow_tvDist_le k (niszkTranscript (crs x) (prover x)) (sim x)
      (isDist_niszkTranscript (crs x) (prover x) hcrs hprov) hsim
    have hzk_x := hzk x hx
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc
      tvDist (prodPow k (niszkTranscript (crs x) (prover x))) (prodPow k (sim x))
        ≤ (k : ℝ) * tvDist (niszkTranscript (crs x) (prover x)) (sim x) := hsub
      _ ≤ (k : ℝ) * ε := mul_le_mul_of_nonneg_left hzk_x hk_nonneg

end OMA_tcs500_7272_Proof

theorem OMA.solution : type_of% @OMA.S_tcs500_7272_noninteractive_szk_versus_szk.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α β _ _ _ f p q
    exact OMA_tcs500_7272_Proof.data_processing f p q
  · intro α _ k p q hp hq
    exact OMA_tcs500_7272_Proof.prodPow_tvDist_le k p q hp hq
  · intro α _ p q hp hq
    exact OMA_tcs500_7272_Proof.xor_polarization p q hp hq
  · intro X yesSet noSet c s ε k hc hs h
    exact OMA_tcs500_7272_Proof.niszk_parallel_szk yesSet noSet c s ε k hc hs h
