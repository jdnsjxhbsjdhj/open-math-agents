-- Credit: @longvvy
import OMAReductions.R_saw_one_step_ratio_limit_R1

namespace SAWProof

open Filter Topology BigOperators
open OMA.S_saw_one_step_ratio_limit

/-! ## Part 1: Basic SAW Properties, Submultiplicativity, `2 ≤ μ`, and `1 ≤ a n` -/

/-- Coordinate-wise bound on any walk starting at `0` with `ℓ¹`-unit steps. -/
lemma saw_coord_abs_le {d n : ℕ} {w : Fin (n + 1) → Fin d → ℤ} (hw : w ∈ saw d n)
    (k : Fin (n + 1)) (i : Fin d) : |w k i| ≤ n := by
  rcases hw with ⟨hw0, _, hstep⟩
  have haux : ∀ m : ℕ, (hm : m ≤ n) → |w ⟨m, Nat.lt_succ_of_le hm⟩ i| ≤ m := by
    intro m
    induction m with
    | zero =>
      intro _
      have : w ⟨0, Nat.zero_lt_succ n⟩ = w 0 := rfl
      rw [this, hw0]
      simp
    | succ m ih =>
      intro hm
      have hm' : m < n := hm
      have h1 : |w (⟨m, hm'⟩ : Fin n).succ i - w (⟨m, hm'⟩ : Fin n).castSucc i| ≤
          ∑ j : Fin d, |w (⟨m, hm'⟩ : Fin n).succ j - w (⟨m, hm'⟩ : Fin n).castSucc j| :=
        Finset.single_le_sum
          (f := fun j => |w (⟨m, hm'⟩ : Fin n).succ j - w (⟨m, hm'⟩ : Fin n).castSucc j|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      rw [hstep ⟨m, hm'⟩] at h1
      have h2 := ih (Nat.le_of_lt hm')
      have hcs : (⟨m, hm'⟩ : Fin n).castSucc = ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm')⟩ :=
        Fin.ext rfl
      have hsc : (⟨m, hm'⟩ : Fin n).succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ :=
        Fin.ext rfl
      rw [hcs, hsc] at h1
      have htri := abs_add_le (w ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm')⟩ i)
        (w ⟨m + 1, Nat.lt_succ_of_le hm⟩ i - w ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm')⟩ i)
      rw [add_sub_cancel] at htri
      push_cast
      omega
  have hk := haux k.1 (Nat.le_of_lt_succ k.2)
  have hkeq : (⟨k.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ k.2)⟩ : Fin (n + 1)) = k := Fin.ext rfl
  rw [hkeq] at hk
  exact le_trans hk (Nat.cast_le.mpr (Nat.le_of_lt_succ k.2))

/-- The set of `n`-step self-avoiding walks in `ℤ^d` is finite. -/
lemma finite_saw (d n : ℕ) : (saw d n).Finite := by
  let B : Set (Fin (n + 1) → Fin d → ℤ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-(n : ℤ)) (n : ℤ)
  have hB : B.Finite := Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine hB.subset ?_
  intro w hw k _ i _
  exact abs_le.mp (saw_coord_abs_le hw k i)

/-- Standard basis vector `e_r` in `ℤ^d`. -/
def stdBasis (d : ℕ) (r : Fin d) : Fin d → ℤ :=
  fun i => if i = r then 1 else 0

lemma l1_stdBasis (d : ℕ) (r : Fin d) : ∑ i : Fin d, |stdBasis d r i| = 1 := by
  simp [stdBasis, apply_ite abs]

lemma l1_neg_stdBasis (d : ℕ) (r : Fin d) : ∑ i : Fin d, |-stdBasis d r i| = 1 := by
  have : ∀ i : Fin d, |-stdBasis d r i| = |stdBasis d r i| := fun i => abs_neg _
  simp_rw [this]
  exact l1_stdBasis d r

/-- `count d 0 = 1`. -/
lemma count_zero (d : ℕ) : count d 0 = 1 := by
  unfold count
  have h : saw d 0 = {0} := by
    ext w
    simp only [saw, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hw0, _, _⟩
      ext k i
      fin_cases k
      exact congrFun hw0 i
    · rintro rfl
      refine ⟨rfl, ?_, fun j => Fin.elim0 j⟩
      intro a b _
      fin_cases a; fin_cases b; rfl
  rw [h, Set.ncard_singleton]

/-- Monotone binary walk using `+e_0` and `+e_1` for `d ≥ 2`. -/
def monoWalk {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (b : Fin n → Bool) : Fin (n + 1) → Fin d → ℤ :=
  fun k => ∑ t ∈ Finset.range k.1,
    if ht : t < n then
      (if b ⟨t, ht⟩ then stdBasis d ⟨0, by omega⟩ else stdBasis d ⟨1, by omega⟩)
    else 0

lemma monoWalk_step {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (b : Fin n → Bool) (j : Fin n) :
    monoWalk hd n b j.succ - monoWalk hd n b j.castSucc =
      if b j then stdBasis d ⟨0, by omega⟩ else stdBasis d ⟨1, by omega⟩ := by
  ext i
  simp only [monoWalk, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Fin.val_succ,
    Fin.val_castSucc, Finset.sum_range_succ, add_sub_cancel_left, dif_pos j.2, Fin.eta]

lemma monoWalk_mem_saw {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (b : Fin n → Bool) :
    monoWalk hd n b ∈ saw d n := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    simp [monoWalk]
  · intro k₁ k₂ hEq
    have hsum : ∀ k : Fin (n + 1), ∑ i : Fin d, monoWalk hd n b k i = (k.1 : ℤ) := by
      intro k
      simp only [monoWalk, Finset.sum_apply]
      rw [Finset.sum_comm]
      have hinner : ∀ t ∈ Finset.range k.1,
          (∑ i : Fin d, (if ht : t < n then
            (if b ⟨t, ht⟩ then stdBasis d ⟨0, by omega⟩ else stdBasis d ⟨1, by omega⟩)
            else 0) i) = 1 := by
        intro t ht_mem
        have ht : t < n := lt_of_lt_of_le (Finset.mem_range.mp ht_mem) (Nat.le_of_lt_succ k.2)
        rw [dif_pos ht]
        cases b ⟨t, ht⟩ <;> simp [stdBasis]
      rw [Finset.sum_congr rfl hinner]
      simp
    have h1 := hsum k₁
    have h2 := hsum k₂
    rw [hEq] at h1
    exact Fin.ext (Int.ofNat.inj (h1.symm.trans h2))
  · intro j
    have hst := monoWalk_step hd n b j
    have hpt : ∀ i, monoWalk hd n b j.succ i - monoWalk hd n b j.castSucc i =
        (if b j then stdBasis d ⟨0, by omega⟩ else stdBasis d ⟨1, by omega⟩) i :=
      fun i => congrFun hst i
    simp_rw [hpt]
    cases b j <;> simp [l1_stdBasis]

lemma monoWalk_injective {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Function.Injective (monoWalk hd n) := by
  intro b₁ b₂ hEq
  ext j
  have hst₁ := monoWalk_step hd n b₁ j
  have hst₂ := monoWalk_step hd n b₂ j
  rw [hEq] at hst₁
  have heq := hst₁.symm.trans hst₂
  have h0 := congrFun heq ⟨0, by omega⟩
  cases hb₁ : b₁ j <;> cases hb₂ : b₂ j
  · rfl
  · simp [hb₁, hb₂, stdBasis] at h0
  · simp [hb₁, hb₂, stdBasis] at h0
  · rfl

/-- `2^n ≤ count d n` for `d ≥ 2`. -/
lemma two_pow_le_count {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : 2 ^ n ≤ count d n := by
  unfold count
  have hsub : Set.range (monoWalk hd n) ⊆ saw d n := by
    rintro _ ⟨b, rfl⟩
    exact monoWalk_mem_saw hd n b
  have hcard := Set.ncard_le_ncard hsub (finite_saw d n)
  rw [Set.ncard_range_of_injective (monoWalk_injective hd n)] at hcard
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using hcard

lemma count_pos {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : 0 < count d n :=
  lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) (two_pow_le_count hd n)

/-- Head `m` steps of an `(m + n)`-step walk. -/
def walkHead {d m n : ℕ} (w : Fin (m + n + 1) → Fin d → ℤ) : Fin (m + 1) → Fin d → ℤ :=
  fun k => w ⟨k.1, by omega⟩

/-- Translated tail `n` steps of an `(m + n)`-step walk. -/
def walkTail {d m n : ℕ} (w : Fin (m + n + 1) → Fin d → ℤ) : Fin (n + 1) → Fin d → ℤ :=
  fun k => w ⟨m + k.1, by omega⟩ - w ⟨m, by omega⟩

lemma walkHead_mem_saw {d m n : ℕ} {w : Fin (m + n + 1) → Fin d → ℤ} (hw : w ∈ saw d (m + n)) :
    walkHead w ∈ saw d m := by
  rcases hw with ⟨hw0, hinj, hstep⟩
  refine ⟨hw0, ?_, ?_⟩
  · intro a b hab
    have := hinj hab
    exact Fin.ext (Fin.mk.inj this)
  · intro j
    have hdiff : ∀ i, walkHead w j.succ i - walkHead w j.castSucc i =
        w (⟨j.1, by omega⟩ : Fin (m + n)).succ i -
        w (⟨j.1, by omega⟩ : Fin (m + n)).castSucc i := by
      intro i
      simp only [walkHead]
      rfl
    simp_rw [hdiff]
    exact hstep ⟨j.1, by omega⟩

lemma walkTail_mem_saw {d m n : ℕ} {w : Fin (m + n + 1) → Fin d → ℤ} (hw : w ∈ saw d (m + n)) :
    walkTail w ∈ saw d n := by
  rcases hw with ⟨_, hinj, hstep⟩
  refine ⟨by ext i; simp [walkTail], ?_, ?_⟩
  · intro a b hab
    have h1 : w ⟨m + a.1, by omega⟩ = w ⟨m + b.1, by omega⟩ := by
      ext i
      have hi := congrFun hab i
      simp only [walkTail, Pi.sub_apply] at hi
      omega
    have h2 := Fin.mk.inj (hinj h1)
    exact Fin.ext (by omega)
  · intro j
    have hdiff : ∀ i, walkTail w j.succ i - walkTail w j.castSucc i =
        w (⟨m + j.1, by omega⟩ : Fin (m + n)).succ i -
        w (⟨m + j.1, by omega⟩ : Fin (m + n)).castSucc i := by
      intro i
      simp only [walkTail, Pi.sub_apply]
      have h1 : w ⟨m + j.succ.1, by omega⟩ i = w (⟨m + j.1, by omega⟩ : Fin (m + n)).succ i :=
        congrFun (congrArg w (Fin.ext (Nat.add_assoc m j.1 1))) i
      have h2 : w ⟨m + j.castSucc.1, by omega⟩ i = w (⟨m + j.1, by omega⟩ : Fin (m + n)).castSucc i :=
        rfl
      rw [h1, h2]
      omega
    simp_rw [hdiff]
    exact hstep ⟨m + j.1, by omega⟩

/-- Submultiplicativity: `count d (m + n) ≤ count d m * count d n`. -/
lemma count_submult (d m n : ℕ) : count d (m + n) ≤ count d m * count d n := by
  unfold count
  let f : (Fin (m + n + 1) → Fin d → ℤ) → (Fin (m + 1) → Fin d → ℤ) × (Fin (n + 1) → Fin d → ℤ) :=
    fun w => (walkHead w, walkTail w)
  have hf_maps : Set.MapsTo f (saw d (m + n)) (saw d m ×ˢ saw d n) :=
    fun w hw => ⟨walkHead_mem_saw hw, walkTail_mem_saw hw⟩
  have hf_inj : Set.InjOn f (saw d (m + n)) := by
    intro w₁ _ w₂ _ hEq
    have hH : walkHead w₁ = walkHead w₂ := congrArg Prod.fst hEq
    have hT : walkTail w₁ = walkTail w₂ := congrArg Prod.snd hEq
    ext k i
    by_cases hk : k.1 ≤ m
    · have := congrFun (congrFun hH ⟨k.1, Nat.lt_succ_of_le hk⟩) i
      simpa [walkHead] using this
    · have hlt : k.1 - m < n + 1 := by omega
      have h1 := congrFun (congrFun hT ⟨k.1 - m, hlt⟩) i
      have h2 := congrFun (congrFun hH ⟨m, Nat.lt_succ_self m⟩) i
      simp only [walkTail, walkHead, Pi.sub_apply] at h1 h2
      have hidx : (⟨m + (k.1 - m), by omega⟩ : Fin (m + n + 1)) = k := by
        ext; dsimp; omega
      rw [hidx] at h1
      omega
  have hfin : (saw d m ×ˢ saw d n).Finite := (finite_saw d m).prod (finite_saw d n)
  have hle := Set.ncard_le_ncard_of_injOn f hf_maps hf_inj hfin
  rwa [Set.ncard_prod] at hle

lemma count_mul_le_pow (d m q : ℕ) : count d (q * m) ≤ (count d m) ^ q := by
  induction q with
  | zero => simp [count_zero]
  | succ q ih =>
    rw [Nat.succ_mul, pow_succ']
    have h1 := count_submult d m (q * m)
    rw [Nat.add_comm (q * m) m]
    exact le_trans h1 (Nat.mul_le_mul_left _ ih)

/-- `2 ≤ μ` whenever `d ≥ 2` and `(count d n)^(1/n) → μ`. -/
lemma two_le_mu {d : ℕ} (hd : 2 ≤ d) {μ : ℝ}
    (hμ : Tendsto (fun n : ℕ => (count d n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ)) :
    2 ≤ μ := by
  refine ge_of_tendsto hμ ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h2 : ((2 : ℝ) ^ n) ≤ (count d n : ℝ) := by exact_mod_cast two_pow_le_count hd n
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : ((2 : ℝ) ^ n) ^ ((1 : ℝ) / n) = 2 := by
    rw [← Real.rpow_natCast 2 n, ← Real.rpow_mul (by norm_num)]
    field_simp [hn0]
    simp
  rw [← hpow]
  exact Real.rpow_le_rpow (by positivity) h2 (by positivity)

/-- Fekete lower bound: `μ^m ≤ count d m` for every `m : ℕ`. -/
lemma mu_pow_le_count {d : ℕ} (hd : 2 ≤ d) {μ : ℝ}
    (hμ : Tendsto (fun n : ℕ => (count d n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ))
    (m : ℕ) : μ ^ m ≤ (count d m : ℝ) := by
  have hμ2 : 2 ≤ μ := two_le_mu hd hμ
  have hμpos : 0 ≤ μ := by linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [count_zero]
  · have hsubseq : Tendsto (fun q : ℕ => (q + 1) * m) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun B => ⟨B, fun q hq => ?_⟩
      calc B ≤ q + 1 := by omega
        _ = (q + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (q + 1) * m := Nat.mul_le_mul_left _ hm
    have hlim := hμ.comp hsubseq
    have hle : μ ≤ (count d m : ℝ) ^ ((1 : ℝ) / m) := by
      refine le_of_tendsto hlim ?_
      filter_upwards with q
      simp only [Function.comp_apply]
      have hcnt : (count d ((q + 1) * m) : ℝ) ≤ ((count d m : ℝ) ^ (q + 1)) := by
        exact_mod_cast count_mul_le_pow d m (q + 1)
      have h1 := Real.rpow_le_rpow (by positivity) hcnt
        (show (0 : ℝ) ≤ (1 : ℝ) / (((q + 1) * m : ℕ) : ℝ) by positivity)
      have hqm0 : ((q + 1 : ℝ)) ≠ 0 := by positivity
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : ((count d m : ℝ) ^ (q + 1)) ^ ((1 : ℝ) / (((q + 1) * m : ℕ) : ℝ)) =
          (count d m : ℝ) ^ ((1 : ℝ) / m) := by
        rw [← Real.rpow_natCast (count d m : ℝ) (q + 1),
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        field_simp [hqm0, hm0]
      rwa [h2] at h1
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow := Real.rpow_le_rpow hμpos hle (Nat.cast_nonneg m)
    rw [Real.rpow_natCast] at hpow
    have hrhs : ((count d m : ℝ) ^ ((1 : ℝ) / m)) ^ (m : ℝ) = (count d m : ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      field_simp [hm0]
      simp
    rwa [hrhs] at hpow

lemma one_le_a {d : ℕ} (hd : 2 ≤ d) {μ : ℝ}
    (hμ : Tendsto (fun n : ℕ => (count d n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ))
    (n : ℕ) : 1 ≤ (count d n : ℝ) / μ ^ n := by
  have hμ2 : 2 ≤ μ := two_le_mu hd hμ
  have hpow : 0 < μ ^ n := pow_pos (by linarith) n
  rw [one_le_div hpow]
  exact mu_pow_le_count hd hμ n

end SAWProof

namespace SAWProof

open Filter Topology BigOperators
open OMA.S_saw_one_step_ratio_limit

/-! ## Part 2: Bridges, Half-Space Unfolding, and the Hammersley–Welsh Bound -/

lemma ncard_coe_finset {α : Type*} (s : Finset α) : (s : Set α).ncard = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hEq : ((insert a s : Finset α) : Set α) = {a} ∪ (s : Set α) := by ext x; simp
    have hdisj : Disjoint ({a} : Set α) (s : Set α) := by simp [ha]
    rw [hEq, Set.ncard_union_eq hdisj (Set.finite_singleton a) s.finite_toSet,
      Set.ncard_singleton, ih, Finset.card_insert_of_notMem ha, Nat.add_comm]

lemma ncard_biUnion_finset_le {α β : Type*} [DecidableEq α] (s : Finset α) (t : α → Set β) :
    (⋃ i ∈ (s : Set α), t i).ncard ≤ ∑ i ∈ s, (t i).ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hEq : (⋃ i ∈ ((insert a s : Finset α) : Set α), t i) =
        t a ∪ ⋃ i ∈ (s : Set α), t i := by
      ext x; simp
    rw [hEq, Finset.sum_insert ha]
    exact le_trans (Set.ncard_union_le _ _) (Nat.add_le_add_left ih _)

lemma ncard_biUnion_finset_eq {α β : Type*} [DecidableEq α] (s : Finset α) (t : α → Set β)
    (hfin : ∀ i ∈ s, (t i).Finite)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (t i) (t j)) :
    (⋃ i ∈ (s : Set α), t i).ncard = ∑ i ∈ s, (t i).ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hEq : (⋃ i ∈ ((insert a s : Finset α) : Set α), t i) =
        t a ∪ ⋃ i ∈ (s : Set α), t i := by
      ext x; simp
    have hfin_a : (t a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfin_rest : (⋃ i ∈ (s : Set α), t i).Finite :=
      s.finite_toSet.biUnion fun i hi => hfin i (Finset.mem_insert_of_mem hi)
    have hdisj_a : Disjoint (t a) (⋃ i ∈ (s : Set α), t i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun hEq' => ha (hEq' ▸ hi))
    rw [hEq, Set.ncard_union_eq hdisj_a hfin_a hfin_rest, Finset.sum_insert ha,
      ih (fun i hi => hfin i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

/-- Cast a walk along a length equality `n₁ = n₂`. -/
def castWalk {d n₁ n₂ : ℕ} (h : n₁ = n₂) (w : Fin (n₁ + 1) → Fin d → ℤ) :
    Fin (n₂ + 1) → Fin d → ℤ :=
  fun k => w ⟨k.1, by omega⟩

lemma castWalk_mem_saw {d n₁ n₂ : ℕ} (h : n₁ = n₂) {w : Fin (n₁ + 1) → Fin d → ℤ}
    (hw : w ∈ saw d n₁) : castWalk h w ∈ saw d n₂ := by
  subst h; exact hw

/-- Concatenation of an `m`-step walk and an `n`-step walk. -/
def walkConcat {d m n : ℕ} (u : Fin (m + 1) → Fin d → ℤ) (v : Fin (n + 1) → Fin d → ℤ) :
    Fin (m + n + 1) → Fin d → ℤ :=
  fun k => if hk : k.1 ≤ m then u ⟨k.1, Nat.lt_succ_of_le hk⟩
    else u (Fin.last m) + v ⟨k.1 - m, by omega⟩

lemma walkHead_walkConcat {d m n : ℕ} (u : Fin (m + 1) → Fin d → ℤ)
    (v : Fin (n + 1) → Fin d → ℤ) :
    walkHead (walkConcat u v) = u := by
  ext k i
  have hk : k.1 ≤ m := Nat.le_of_lt_succ k.2
  simp [walkHead, walkConcat, hk]

lemma walkTail_walkConcat {d m n : ℕ} (u : Fin (m + 1) → Fin d → ℤ)
    {v : Fin (n + 1) → Fin d → ℤ} (hv0 : v 0 = 0) :
    walkTail (walkConcat u v) = v := by
  ext k i
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · have hkeq : k = 0 := Fin.ext hk0
    subst hkeq
    simp [walkTail, walkConcat, hv0]
  · have hnot : ¬ (m + k.1 ≤ m) := by omega
    have hmle : m ≤ m := le_rfl
    simp only [walkTail, walkConcat, dif_neg hnot, dif_pos hmle, Pi.add_apply, Pi.sub_apply]
    have hidx1 : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
    have hidx2 : (⟨m + k.1 - m, by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; omega)
    rw [hidx1, hidx2]
    ring

/-- Reversing an `m`-step walk and translating start to `0`. -/
def revWalk {d m : ℕ} (w : Fin (m + 1) → Fin d → ℤ) : Fin (m + 1) → Fin d → ℤ :=
  fun k => w ⟨m - k.1, by omega⟩ - w ⟨m, Nat.lt_succ_self m⟩

lemma revWalk_mem_saw {d m : ℕ} {w : Fin (m + 1) → Fin d → ℤ} (hw : w ∈ saw d m) :
    revWalk w ∈ saw d m := by
  rcases hw with ⟨_, hinj, hstep⟩
  refine ⟨by ext i; simp [revWalk], ?_, ?_⟩
  · intro a b hab
    have hEq : w ⟨m - a.1, by omega⟩ = w ⟨m - b.1, by omega⟩ := by
      ext i
      have hi := congrFun hab i
      simp only [revWalk, Pi.sub_apply] at hi
      omega
    have := Fin.mk.inj (hinj hEq)
    exact Fin.ext (by omega)
  · intro j
    have hdiff : ∀ i, |revWalk w j.succ i - revWalk w j.castSucc i| =
        |w (⟨m - 1 - j.1, by omega⟩ : Fin m).succ i -
         w (⟨m - 1 - j.1, by omega⟩ : Fin m).castSucc i| := by
      intro i
      simp only [revWalk, Pi.sub_apply]
      have h1 : (⟨m - j.succ.1, by omega⟩ : Fin (m + 1)) =
          (⟨m - 1 - j.1, by omega⟩ : Fin m).castSucc := by ext; simp; omega
      have h2 : (⟨m - j.castSucc.1, by omega⟩ : Fin (m + 1)) =
          (⟨m - 1 - j.1, by omega⟩ : Fin m).succ := by ext; simp; omega
      rw [h1, h2]
      rw [show w (⟨m - 1 - j.1, by omega⟩ : Fin m).castSucc i - w ⟨m, Nat.lt_succ_self m⟩ i -
          (w (⟨m - 1 - j.1, by omega⟩ : Fin m).succ i - w ⟨m, Nat.lt_succ_self m⟩ i) =
          -(w (⟨m - 1 - j.1, by omega⟩ : Fin m).succ i -
            w (⟨m - 1 - j.1, by omega⟩ : Fin m).castSucc i) by ring, abs_neg]
    simp_rw [hdiff]
    exact hstep ⟨m - 1 - j.1, by omega⟩

section Bridges

variable {d : ℕ} [NeZero d]

/-- An `n`-step bridge along coordinate `0`: `0 < w k 0 ≤ w n 0` for all `1 ≤ k ≤ n`. -/
def bridge (d n : ℕ) [NeZero d] : Set (Fin (n + 1) → Fin d → ℤ) :=
  {w | w ∈ saw d n ∧ ∀ k : Fin (n + 1), 0 < k.1 → 0 < w k 0 ∧ w k 0 ≤ w (Fin.last n) 0}

/-- Bridges of length `n` with final `0`-coordinate equal to `A`. -/
def bridgeSpan (d n A : ℕ) [NeZero d] : Set (Fin (n + 1) → Fin d → ℤ) :=
  {w | w ∈ bridge d n ∧ w (Fin.last n) 0 = (A : ℤ)}

/-- An `n`-step half-space walk along coordinate `0`: `0 < w k 0` for all `1 ≤ k ≤ n`. -/
def halfSpace (d n : ℕ) [NeZero d] : Set (Fin (n + 1) → Fin d → ℤ) :=
  {w | w ∈ saw d n ∧ ∀ k : Fin (n + 1), 0 < k.1 → 0 < w k 0}

noncomputable def bCount (d n : ℕ) [NeZero d] : ℕ := (bridge d n).ncard
noncomputable def bCountSpan (d n A : ℕ) [NeZero d] : ℕ := (bridgeSpan d n A).ncard
noncomputable def hCount (d n : ℕ) [NeZero d] : ℕ := (halfSpace d n).ncard

lemma finite_bridge (d n : ℕ) [NeZero d] : (bridge d n).Finite :=
  (finite_saw d n).subset fun _ hw => hw.1

lemma finite_bridgeSpan (d n A : ℕ) [NeZero d] : (bridgeSpan d n A).Finite :=
  (finite_bridge d n).subset fun _ hw => hw.1

lemma finite_halfSpace (d n : ℕ) [NeZero d] : (halfSpace d n).Finite :=
  (finite_saw d n).subset fun _ hw => hw.1

lemma bridge_subset_saw (d n : ℕ) [NeZero d] : bridge d n ⊆ saw d n := fun _ hw => hw.1

lemma bCount_le_count (d n : ℕ) [NeZero d] : bCount d n ≤ count d n :=
  Set.ncard_le_ncard (bridge_subset_saw d n) (finite_saw d n)

lemma bCount_zero (d : ℕ) [NeZero d] : bCount d 0 = 1 := by
  unfold bCount
  have : bridge d 0 = saw d 0 := by
    ext w
    simp only [bridge, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro _ k hk
    omega
  rw [this]
  exact count_zero d

lemma bCountSpan_zero_zero (d : ℕ) [NeZero d] : bCountSpan d 0 0 = 1 := by
  unfold bCountSpan
  have : bridgeSpan d 0 0 = saw d 0 := by
    ext w
    simp only [bridgeSpan, bridge, Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.1.1
    · intro hw
      refine ⟨⟨hw, fun k hk => by omega⟩, ?_⟩
      have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [h0, hw.1]
      rfl
  rw [this]
  exact count_zero d

lemma bCountSpan_eq_zero_of_gt {n A : ℕ} (hA : n < A) : bCountSpan d n A = 0 := by
  unfold bCountSpan
  rw [Set.ncard_eq_zero (finite_bridgeSpan d n A)]
  ext w
  simp only [bridgeSpan, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hw, _⟩, hspan⟩
  have hle := (abs_le.mp (saw_coord_abs_le hw (Fin.last n) 0)).2
  omega

lemma sum_bCountSpan (d n : ℕ) [NeZero d] :
    ∑ A ∈ Finset.range (n + 1), bCountSpan d n A = bCount d n := by
  classical
  have hfin := finite_bridge d n
  let f : (Fin (n + 1) → Fin d → ℤ) → ℕ := fun w => (w (Fin.last n) 0).toNat
  have hpart : ∀ A ∈ Finset.range (n + 1),
      bCountSpan d n A = ({w ∈ hfin.toFinset | f w = A}).card := by
    intro A _
    unfold bCountSpan
    rw [← ncard_coe_finset]
    congr 1
    ext w
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, bridgeSpan]
    constructor
    · rintro ⟨hwb, hEq⟩
      refine ⟨hwb, ?_⟩
      dsimp [f]
      rw [hEq]
      exact Int.toNat_natCast A
    · rintro ⟨hwb, hfEq⟩
      refine ⟨hwb, ?_⟩
      have hnn : 0 ≤ w (Fin.last n) 0 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · have : (Fin.last 0 : Fin 1) = 0 := rfl
          rw [this, hwb.1.1]; rfl
        · exact le_of_lt ((hwb.2 (Fin.last n) hn).1)
      have := Int.toNat_of_nonneg hnn
      dsimp [f] at hfEq
      omega
  rw [Finset.sum_congr rfl hpart]
  have hmaps : ∀ w ∈ hfin.toFinset, f w ∈ Finset.range (n + 1) := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    rw [Finset.mem_range]
    have hle := (abs_le.mp (saw_coord_abs_le hw.1 (Fin.last n) 0)).2
    dsimp [f]
    omega
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  have hfilt : ({w ∈ hfin.toFinset | f w ∈ Finset.range (n + 1)}) = hfin.toFinset :=
    Finset.filter_true_of_mem hmaps
  rw [hfilt]
  unfold bCount
  rw [Set.ncard_eq_toFinset_card (bridge d n) hfin]

/-- Reflect coordinate `0` of a walk. -/
def refl0Walk {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) : Fin (n + 1) → Fin d → ℤ :=
  fun k i => if i = 0 then -w k 0 else w k i

lemma refl0Walk_involutive {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) :
    refl0Walk (refl0Walk w) = w := by
  ext k i
  by_cases hi : i = 0 <;> simp [refl0Walk, hi]

lemma refl0Walk_mem_saw {n : ℕ} {w : Fin (n + 1) → Fin d → ℤ} (hw : w ∈ saw d n) :
    refl0Walk w ∈ saw d n := by
  rcases hw with ⟨hw0, hinj, hstep⟩
  refine ⟨?_, ?_, ?_⟩
  · ext i; by_cases hi : i = 0 <;> simp [refl0Walk, hi, hw0]
  · intro a b hab
    apply hinj
    ext i
    have hi := congrFun hab i
    by_cases h0 : i = 0
    · subst h0; simp [refl0Walk] at hi; exact hi
    · simp [refl0Walk, h0] at hi; exact hi
  · intro j
    have hdiff : ∀ i : Fin d, |refl0Walk w j.succ i - refl0Walk w j.castSucc i| =
        |w j.succ i - w j.castSucc i| := by
      intro i
      by_cases hi : i = 0
      · subst hi
        simp only [refl0Walk, ↓reduceIte]
        rw [show -w j.succ 0 - -w j.castSucc 0 = -(w j.succ 0 - w j.castSucc 0) by ring, abs_neg]
      · simp [refl0Walk, hi]
    simp_rw [hdiff]
    exact hstep j

lemma walkConcat_mem_bridge {m n : ℕ} {u : Fin (m + 1) → Fin d → ℤ}
    {v : Fin (n + 1) → Fin d → ℤ} (hu : u ∈ bridge d m) (hv : v ∈ bridge d n) :
    walkConcat u v ∈ bridge d (m + n) := by
  rcases hu with ⟨⟨hu0, huinj, hustep⟩, hub⟩
  rcases hv with ⟨⟨hv0, hvinj, hvstep⟩, hvb⟩
  have hum_nonneg : 0 ≤ u (Fin.last m) 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [this, hu0]; rfl
    · exact le_of_lt (hub (Fin.last m) hm).1
  have hlast : walkConcat u v (Fin.last (m + n)) = u (Fin.last m) + v (Fin.last n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · ext i
      have hmle : (Fin.last (m + 0)).1 ≤ m := by simp
      simp only [walkConcat, dif_pos hmle, Pi.add_apply]
      have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [h0, hv0]
      simp [Fin.last]
    · have hnot : ¬ ((Fin.last (m + n)).1 ≤ m) := by simp; omega
      simp only [walkConcat, dif_neg hnot]
      congr 1
      exact congrArg v (Fin.ext (by simp))
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [walkConcat, hu0]
  · intro a b hab
    by_cases ha : a.1 ≤ m <;> by_cases hb : b.1 ≤ m
    · simp only [walkConcat, dif_pos ha, dif_pos hb] at hab
      exact Fin.ext (Fin.mk.inj (huinj hab))
    · exfalso
      have h0 := congrFun hab 0
      simp only [walkConcat, dif_pos ha, dif_neg hb, Pi.add_apply] at h0
      have hua : u ⟨a.1, Nat.lt_succ_of_le ha⟩ 0 ≤ u (Fin.last m) 0 := by
        rcases Nat.eq_zero_or_pos a.1 with ha0 | hapos
        · have : (⟨a.1, Nat.lt_succ_of_le ha⟩ : Fin (m + 1)) = 0 := Fin.ext ha0
          rw [this, hu0]; exact hum_nonneg
        · exact (hub ⟨a.1, Nat.lt_succ_of_le ha⟩ hapos).2
      have hvb' : 0 < v ⟨b.1 - m, by omega⟩ 0 := (hvb ⟨b.1 - m, by omega⟩ (by dsimp; omega)).1
      omega
    · exfalso
      have h0 := congrFun hab 0
      simp only [walkConcat, dif_neg ha, dif_pos hb, Pi.add_apply] at h0
      have hub' : u ⟨b.1, Nat.lt_succ_of_le hb⟩ 0 ≤ u (Fin.last m) 0 := by
        rcases Nat.eq_zero_or_pos b.1 with hb0 | hbpos
        · have : (⟨b.1, Nat.lt_succ_of_le hb⟩ : Fin (m + 1)) = 0 := Fin.ext hb0
          rw [this, hu0]; exact hum_nonneg
        · exact (hub ⟨b.1, Nat.lt_succ_of_le hb⟩ hbpos).2
      have hva' : 0 < v ⟨a.1 - m, by omega⟩ 0 := (hvb ⟨a.1 - m, by omega⟩ (by dsimp; omega)).1
      omega
    · simp only [walkConcat, dif_neg ha, dif_neg hb] at hab
      have hvEq : v ⟨a.1 - m, by omega⟩ = v ⟨b.1 - m, by omega⟩ := by
        ext i
        have hi := congrFun hab i
        simp only [Pi.add_apply] at hi
        omega
      have := Fin.mk.inj (hvinj hvEq)
      exact Fin.ext (by omega)
  · intro j
    by_cases hj : j.1 + 1 ≤ m
    · have hjc : j.castSucc.1 ≤ m := by simp; omega
      have hjs : j.succ.1 ≤ m := by simp; omega
      have hdiff : ∀ i, walkConcat u v j.succ i - walkConcat u v j.castSucc i =
          u (⟨j.1, by omega⟩ : Fin m).succ i - u (⟨j.1, by omega⟩ : Fin m).castSucc i := by
        intro i
        simp only [walkConcat, dif_pos hjs, dif_pos hjc]
        rfl
      simp_rw [hdiff]
      exact hustep ⟨j.1, by omega⟩
    · by_cases hjm : j.1 = m
      · have hjc : j.castSucc.1 ≤ m := by simp; omega
        have hjs : ¬ (j.succ.1 ≤ m) := by simp; omega
        have hdiff : ∀ i, walkConcat u v j.succ i - walkConcat u v j.castSucc i =
            v (⟨0, by omega⟩ : Fin n).succ i - v (⟨0, by omega⟩ : Fin n).castSucc i := by
          intro i
          simp only [walkConcat, dif_neg hjs, dif_pos hjc, Pi.add_apply]
          have h1 : (⟨j.castSucc.1, Nat.lt_succ_of_le hjc⟩ : Fin (m + 1)) = Fin.last m :=
            Fin.ext (by simp [hjm])
          have h2 : (⟨j.succ.1 - m, by omega⟩ : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).succ :=
            Fin.ext (by simp [hjm])
          have h3 : (⟨0, by omega⟩ : Fin n).castSucc = 0 := Fin.ext rfl
          rw [h1, h2, h3, hv0]
          simp
        simp_rw [hdiff]
        exact hvstep ⟨0, by omega⟩
      · have hjgt : m < j.1 := by omega
        have hjc : ¬ (j.castSucc.1 ≤ m) := by simp; omega
        have hjs : ¬ (j.succ.1 ≤ m) := by simp; omega
        have hdiff : ∀ i, walkConcat u v j.succ i - walkConcat u v j.castSucc i =
            v (⟨j.1 - m, by omega⟩ : Fin n).succ i -
            v (⟨j.1 - m, by omega⟩ : Fin n).castSucc i := by
          intro i
          simp only [walkConcat, dif_neg hjs, dif_neg hjc, Pi.add_apply]
          have h1 : (⟨j.succ.1 - m, by omega⟩ : Fin (n + 1)) =
              (⟨j.1 - m, by omega⟩ : Fin n).succ := Fin.ext (by simp; omega)
          have h2 : (⟨j.castSucc.1 - m, by omega⟩ : Fin (n + 1)) =
              (⟨j.1 - m, by omega⟩ : Fin n).castSucc := Fin.ext (by simp)
          rw [h1, h2]
          ring
        simp_rw [hdiff]
        exact hvstep ⟨j.1 - m, by omega⟩
  · intro k hk
    rw [hlast, Pi.add_apply]
    have hvn_nonneg : 0 ≤ v (Fin.last n) 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have : (Fin.last 0 : Fin 1) = 0 := rfl
        rw [this, hv0]; rfl
      · exact le_of_lt (hvb (Fin.last n) hn).1
    by_cases hkm : k.1 ≤ m
    · simp only [walkConcat, dif_pos hkm]
      have ⟨h1, h2⟩ := hub ⟨k.1, Nat.lt_succ_of_le hkm⟩ hk
      exact ⟨h1, by omega⟩
    · simp only [walkConcat, dif_neg hkm, Pi.add_apply]
      have ⟨h1, h2⟩ := hvb ⟨k.1 - m, by omega⟩ (by dsimp; omega)
      exact ⟨by omega, by omega⟩

lemma walkConcat_mem_bridgeSpan {m n A B : ℕ} {u : Fin (m + 1) → Fin d → ℤ}
    {v : Fin (n + 1) → Fin d → ℤ} (hu : u ∈ bridgeSpan d m A) (hv : v ∈ bridgeSpan d n B) :
    walkConcat u v ∈ bridgeSpan d (m + n) (A + B) := by
  refine ⟨walkConcat_mem_bridge hu.1 hv.1, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hmle : (Fin.last (m + 0)).1 ≤ m := by simp
    simp only [walkConcat, dif_pos hmle]
    have hB : B = 0 := by
      have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
      have hv0 := hv.2
      rw [h0, hv.1.1.1] at hv0
      exact Int.ofNat.inj hv0.symm
    subst hB
    simpa [Fin.last] using hu.2
  · have hnot : ¬ ((Fin.last (m + n)).1 ≤ m) := by simp; omega
    simp only [walkConcat, dif_neg hnot, Pi.add_apply]
    have hidx : (⟨(Fin.last (m + n)).1 - m, by omega⟩ : Fin (n + 1)) = Fin.last n :=
      Fin.ext (by simp)
    rw [hidx, hu.2, hv.2]
    push_cast; ring

lemma walkConcat_le_span_iff {m n A : ℕ} {u : Fin (m + 1) → Fin d → ℤ}
    {v : Fin (n + 1) → Fin d → ℤ} (hu : u ∈ bridgeSpan d m A) (hv : v ∈ bridge d n)
    (k : Fin (m + n + 1)) :
    walkConcat u v k 0 ≤ (A : ℤ) ↔ k.1 ≤ m := by
  constructor
  · intro hle
    by_contra hnot
    simp only [walkConcat, dif_neg hnot, Pi.add_apply] at hle
    have hvpos : 0 < v ⟨k.1 - m, by omega⟩ 0 := (hv.2 ⟨k.1 - m, by omega⟩ (by dsimp; omega)).1
    rw [hu.2] at hle
    omega
  · intro hkm
    simp only [walkConcat, dif_pos hkm]
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · have : (⟨k.1, Nat.lt_succ_of_le hkm⟩ : Fin (m + 1)) = 0 := Fin.ext hk0
      rw [this, hu.1.1.1]
      simp
    · have := (hu.1.2 ⟨k.1, Nat.lt_succ_of_le hkm⟩ hkpos).2
      rwa [hu.2] at this

lemma bCount_supermult (d m n : ℕ) [NeZero d] :
    bCount d m * bCount d n ≤ bCount d (m + n) := by
  unfold bCount
  let f : (Fin (m + 1) → Fin d → ℤ) × (Fin (n + 1) → Fin d → ℤ) → (Fin (m + n + 1) → Fin d → ℤ) :=
    fun p => walkConcat p.1 p.2
  have hmaps : Set.MapsTo f (bridge d m ×ˢ bridge d n) (bridge d (m + n)) :=
    fun p hp => walkConcat_mem_bridge hp.1 hp.2
  have hinj : Set.InjOn f (bridge d m ×ˢ bridge d n) := by
    rintro ⟨u₁, v₁⟩ ⟨_, hv₁⟩ ⟨u₂, v₂⟩ ⟨_, hv₂⟩ hEq
    have hH := congrArg walkHead hEq
    rw [walkHead_walkConcat, walkHead_walkConcat] at hH
    have hT := congrArg walkTail hEq
    rw [walkTail_walkConcat u₁ hv₁.1.1, walkTail_walkConcat u₂ hv₂.1.1] at hT
    exact Prod.ext hH hT
  have hle := Set.ncard_le_ncard_of_injOn f hmaps hinj (finite_bridge d (m + n))
  rw [Set.ncard_prod] at hle
  exact hle

lemma pow_le_bCount_mul (d m q : ℕ) [NeZero d] :
    (bCount d m) ^ q ≤ bCount d (q * m) := by
  induction q with
  | zero => simp [bCount_zero]
  | succ q ih =>
    rw [Nat.succ_mul, pow_succ', Nat.add_comm (q * m) m]
    exact le_trans (Nat.mul_le_mul_left _ ih) (bCount_supermult d m (q * m))

lemma bCount_le_mu_pow (hd : 2 ≤ d) {μ : ℝ}
    (hμ : Tendsto (fun n : ℕ => (count d n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ))
    (m : ℕ) : (bCount d m : ℝ) ≤ μ ^ m := by
  have hμ2 : 2 ≤ μ := two_le_mu hd hμ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [bCount_zero]
  · have hsubseq : Tendsto (fun q : ℕ => (q + 1) * m) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun B => ⟨B, fun q hq => ?_⟩
      calc B ≤ q + 1 := by omega
        _ = (q + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (q + 1) * m := Nat.mul_le_mul_left _ hm
    have hlim := hμ.comp hsubseq
    have hle : (bCount d m : ℝ) ^ ((1 : ℝ) / m) ≤ μ := by
      refine ge_of_tendsto hlim ?_
      filter_upwards with q
      simp only [Function.comp_apply]
      have hcnt : ((bCount d m : ℝ) ^ (q + 1)) ≤ (count d ((q + 1) * m) : ℝ) := by
        exact_mod_cast le_trans (pow_le_bCount_mul d m (q + 1)) (bCount_le_count d ((q + 1) * m))
      have h1 := Real.rpow_le_rpow (by positivity) hcnt
        (show (0 : ℝ) ≤ (1 : ℝ) / (((q + 1) * m : ℕ) : ℝ) by positivity)
      have hqm0 : ((q + 1 : ℝ)) ≠ 0 := by positivity
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : ((bCount d m : ℝ) ^ (q + 1)) ^ ((1 : ℝ) / (((q + 1) * m : ℕ) : ℝ)) =
          (bCount d m : ℝ) ^ ((1 : ℝ) / m) := by
        rw [← Real.rpow_natCast (bCount d m : ℝ) (q + 1),
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        field_simp [hqm0, hm0]
      rwa [h2] at h1
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow := Real.rpow_le_rpow (by positivity) hle (Nat.cast_nonneg m)
    rw [Real.rpow_natCast, Real.rpow_natCast] at hpow
    have hlhs : ((bCount d m : ℝ) ^ ((1 : ℝ) / m)) ^ m = (bCount d m : ℝ) := by
      rw [← Real.rpow_natCast ((bCount d m : ℝ) ^ ((1 : ℝ) / m)) m,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      field_simp [hm0]
      simp
    rwa [hlhs] at hpow

/-! ### One-Step Half-Space Decomposition at Last Maximum of Coordinate `0` -/

def max0Val {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) : ℤ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun k : Fin (n + 1) => w k 0)

lemma le_max0Val {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) (k : Fin (n + 1)) :
    w k 0 ≤ max0Val w :=
  Finset.le_sup' (fun j : Fin (n + 1) => w j 0) (Finset.mem_univ k)

def lastMax0Idx {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) : ℕ :=
  Finset.univ.sup (fun k : Fin (n + 1) => if w k 0 = max0Val w then k.1 else 0)

lemma lastMax0Idx_le {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) : lastMax0Idx w ≤ n := by
  unfold lastMax0Idx
  refine Finset.sup_le fun k _ => ?_
  split_ifs
  · exact Nat.le_of_lt_succ k.2
  · exact Nat.zero_le n

lemma w_lastMax0Idx_eq {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) :
    w ⟨lastMax0Idx w, Nat.lt_succ_of_le (lastMax0Idx_le w)⟩ 0 = max0Val w := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ _⟩
    (fun k : Fin (n + 1) => w k 0)
  let S := Finset.univ.filter (fun k : Fin (n + 1) => w k 0 = max0Val w)
  have hSne : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀.symm⟩⟩
  obtain ⟨k₁, hk₁S, hk₁max⟩ := Finset.exists_mem_eq_sup' hSne (fun k : Fin (n + 1) => k.1)
  have hk₁eq : S.sup' hSne (fun k : Fin (n + 1) => k.1) = lastMax0Idx w := by
    apply le_antisymm
    · refine Finset.sup'_le hSne _ fun k hk => ?_
      have hkw : w k 0 = max0Val w := (Finset.mem_filter.mp hk).2
      calc k.1 = (if w k 0 = max0Val w then k.1 else 0) := by rw [if_pos hkw]
        _ ≤ lastMax0Idx w := Finset.le_sup (f := fun j : Fin (n + 1) =>
            if w j 0 = max0Val w then j.1 else 0) (Finset.mem_univ k)
    · unfold lastMax0Idx
      refine Finset.sup_le fun k _ => ?_
      split_ifs with hkw
      · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkw⟩
        exact Finset.le_sup' (f := fun j : Fin (n + 1) => j.1) hkS
      · exact Nat.zero_le _
  have hval : k₁.1 = lastMax0Idx w := hk₁max.symm.trans hk₁eq
  have hfin : (⟨lastMax0Idx w, Nat.lt_succ_of_le (lastMax0Idx_le w)⟩ : Fin (n + 1)) = k₁ :=
    Fin.ext hval.symm
  rw [hfin]
  exact (Finset.mem_filter.mp hk₁S).2

lemma lt_max0Val_of_gt_lastMax0Idx {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ)
    {k : Fin (n + 1)} (hk : lastMax0Idx w < k.1) :
    w k 0 < max0Val w := by
  have hle := le_max0Val w k
  refine lt_of_le_of_ne hle fun hEq => ?_
  have hsup : k.1 ≤ lastMax0Idx w := by
    calc k.1 = (if w k 0 = max0Val w then k.1 else 0) := by rw [if_pos hEq]
      _ ≤ lastMax0Idx w := Finset.le_sup (f := fun j : Fin (n + 1) =>
          if w j 0 = max0Val w then j.1 else 0) (Finset.mem_univ k)
  omega

/-- Half-space walks in predicate `P` with `max0Val ≤ M`. -/
def halfSpaceMaxLe (d : ℕ) [NeZero d] (P : ∀ {m}, Set (Fin (m + 1) → Fin d → ℤ))
    (M n : ℕ) : Set (Fin (n + 1) → Fin d → ℤ) :=
  {w | w ∈ halfSpace d n ∧ w ∈ P ∧ ∀ k : Fin (n + 1), w k 0 ≤ (M : ℤ)}

lemma finite_halfSpaceMaxLe (P : ∀ {m}, Set (Fin (m + 1) → Fin d → ℤ)) (M n : ℕ) :
    (halfSpaceMaxLe d P M n).Finite :=
  (finite_halfSpace d n).subset fun _ hw => hw.1

lemma halfSpaceMaxLe_zero_zero (P : ∀ {m}, Set (Fin (m + 1) → Fin d → ℤ)) :
    halfSpaceMaxLe d P 0 0 = halfSpace d 0 ∩ P := by
  ext w
  simp only [halfSpaceMaxLe, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨hh, hp⟩
    refine ⟨hh, hp, fun k => ?_⟩
    have hk : k = 0 := Fin.ext (by omega)
    rw [hk, hh.1.1]
    simp

lemma halfSpaceMaxLe_zero_succ (P : ∀ {m}, Set (Fin (m + 1) → Fin d → ℤ)) (n : ℕ) :
    halfSpaceMaxLe d P 0 (n + 1) = ∅ := by
  ext w
  simp only [halfSpaceMaxLe, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hh, _, hle⟩
  have hpos := hh.2 (Fin.last (n + 1)) (by simp)
  have h0 := hle (Fin.last (n + 1))
  omega

lemma halfSpaceMaxLe_self (P : ∀ {m}, Set (Fin (m + 1) → Fin d → ℤ)) (M n : ℕ) (hn : n ≤ M) :
    halfSpaceMaxLe d P M n = halfSpace d n ∩ P := by
  ext w
  simp only [halfSpaceMaxLe, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨hh, hp⟩
    refine ⟨hh, hp, fun k => ?_⟩
    have hle := (abs_le.mp (saw_coord_abs_le hh.1 k 0)).2
    omega

lemma halfSpaceMaxLe_succ_le (P : ∀ {m}, Set (Fin (m + 1) → Fin d → ℤ))
    (hP_cast : ∀ {m₁ m₂} (h : m₁ = m₂) {w}, w ∈ @P m₁ → castWalk h w ∈ @P m₂)
    (hP_head : ∀ {m₁ m₂} {w : Fin (m₁ + m₂ + 1) → Fin d → ℤ}, w ∈ P → walkHead w ∈ P)
    (hP_tail_refl : ∀ {m₁ m₂} {w : Fin (m₁ + m₂ + 1) → Fin d → ℤ},
      1 ≤ m₁ → w ∈ P → refl0Walk (walkTail w) ∈ P)
    (M n : ℕ) :
    (halfSpaceMaxLe d P (M + 1) n).ncard ≤
      (halfSpaceMaxLe d P M n).ncard +
      ∑ m₁ ∈ Finset.Icc 1 n,
        (bridgeSpan d m₁ (M + 1) ∩ P).ncard * (halfSpaceMaxLe d P M (n - m₁)).ncard := by
  classical
  let S_lt := {w ∈ halfSpaceMaxLe d P (M + 1) n | max0Val w ≤ (M : ℤ)}
  let S_eq := {w ∈ halfSpaceMaxLe d P (M + 1) n | max0Val w = ((M + 1 : ℕ) : ℤ)}
  have hfin := finite_halfSpaceMaxLe (d := d) P (M + 1) n
  have hunion : halfSpaceMaxLe d P (M + 1) n ⊆ S_lt ∪ S_eq := by
    intro w hw
    have hmax : max0Val w ≤ ((M + 1 : ℕ) : ℤ) :=
      Finset.sup'_le _ _ fun k _ => hw.2.2 k
    by_cases h : max0Val w ≤ (M : ℤ)
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw, by omega⟩
  have hlt_sub : S_lt ⊆ halfSpaceMaxLe d P M n := by
    rintro w ⟨⟨hh, hp, _⟩, hmax⟩
    exact ⟨hh, hp, fun k => le_trans (le_max0Val w k) hmax⟩
  have hcard1 : (halfSpaceMaxLe d P (M + 1) n).ncard ≤
      (halfSpaceMaxLe d P M n).ncard + S_eq.ncard := by
    calc (halfSpaceMaxLe d P (M + 1) n).ncard
        ≤ (S_lt ∪ S_eq).ncard := Set.ncard_le_ncard hunion
            (hfin.subset (by intro x hx; rcases hx with h | h; exact h.1; exact h.1))
      _ ≤ S_lt.ncard + S_eq.ncard := Set.ncard_union_le S_lt S_eq
      _ ≤ (halfSpaceMaxLe d P M n).ncard + S_eq.ncard :=
          Nat.add_le_add_right (Set.ncard_le_ncard hlt_sub (finite_halfSpaceMaxLe P M n)) _
  refine le_trans hcard1 (Nat.add_le_add_left ?_ _)
  let S_fiber (m₁ : ℕ) : Set (Fin (n + 1) → Fin d → ℤ) :=
    {w ∈ S_eq | lastMax0Idx w = m₁}
  have hS_eq_sub : S_eq ⊆ ⋃ m₁ ∈ (Finset.Icc 1 n : Set ℕ), S_fiber m₁ := by
    intro w ⟨hw, hmax⟩
    have hm_le : lastMax0Idx w ≤ n := lastMax0Idx_le w
    have hm_pos : 1 ≤ lastMax0Idx w := by
      by_contra h0
      have hm0 : lastMax0Idx w = 0 := by omega
      have hw0 := w_lastMax0Idx_eq w
      have hidx0 : (⟨lastMax0Idx w, Nat.lt_succ_of_le hm_le⟩ : Fin (n + 1)) = 0 := Fin.ext hm0
      rw [hidx0, hw.1.1.1] at hw0
      simp only [Pi.zero_apply] at hw0
      omega
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩)) ⟨⟨hw, hmax⟩, rfl⟩
  have hcard_union : S_eq.ncard ≤ ∑ m₁ ∈ Finset.Icc 1 n, (S_fiber m₁).ncard := by
    calc S_eq.ncard
        ≤ (⋃ m₁ ∈ (Finset.Icc 1 n : Set ℕ), S_fiber m₁).ncard :=
          Set.ncard_le_ncard hS_eq_sub
            ((Finset.Icc 1 n).finite_toSet.biUnion fun _ _ => hfin.subset fun _ h => h.1.1)
      _ ≤ ∑ m₁ ∈ Finset.Icc 1 n, (S_fiber m₁).ncard := ncard_biUnion_finset_le _ _
  refine le_trans hcard_union (Finset.sum_le_sum fun m₁ hm₁ => ?_)
  have hm₁_bounds := Finset.mem_Icc.mp hm₁
  have hsplit : m₁ + (n - m₁) = n := by omega
  let φ : (Fin (n + 1) → Fin d → ℤ) →
      (Fin (m₁ + 1) → Fin d → ℤ) × (Fin (n - m₁ + 1) → Fin d → ℤ) :=
    fun w => (walkHead (castWalk hsplit.symm w), refl0Walk (walkTail (castWalk hsplit.symm w)))
  have hφ_maps : Set.MapsTo φ (S_fiber m₁)
      ((bridgeSpan d m₁ (M + 1) ∩ P) ×ˢ halfSpaceMaxLe d P M (n - m₁)) := by
    rintro w ⟨⟨⟨hh, hp, _⟩, hmax⟩, hmEq⟩
    have hw'_saw : castWalk hsplit.symm w ∈ saw d (m₁ + (n - m₁)) :=
      castWalk_mem_saw hsplit.symm hh.1
    have hw'_P : castWalk hsplit.symm w ∈ P := hP_cast hsplit.symm hp
    have hwm₁ : w ⟨m₁, by omega⟩ 0 = ((M + 1 : ℕ) : ℤ) := by
      have h1 := w_lastMax0Idx_eq w
      have hidx : (⟨lastMax0Idx w, Nat.lt_succ_of_le (lastMax0Idx_le w)⟩ : Fin (n + 1)) =
          ⟨m₁, by omega⟩ := Fin.ext hmEq
      rw [hidx, hmax] at h1
      exact h1
    constructor
    · refine ⟨⟨⟨walkHead_mem_saw hw'_saw, ?_⟩, ?_⟩, hP_head hw'_P⟩
      · intro k hk
        have hpos : 0 < w ⟨k.1, by omega⟩ 0 := hh.2 ⟨k.1, by omega⟩ hk
        have hle : w ⟨k.1, by omega⟩ 0 ≤ max0Val w := le_max0Val w ⟨k.1, by omega⟩
        rw [hmax] at hle
        dsimp [φ, walkHead, castWalk, Fin.last]
        rw [hwm₁]
        exact ⟨hpos, hle⟩
      · dsimp [φ, walkHead, castWalk, Fin.last]
        exact hwm₁
    · refine ⟨⟨refl0Walk_mem_saw (walkTail_mem_saw hw'_saw), ?_⟩, hP_tail_refl hm₁_bounds.1 hw'_P, ?_⟩
      · intro k hk
        have hgt : lastMax0Idx w < m₁ + k.1 := by omega
        have hlt := lt_max0Val_of_gt_lastMax0Idx w (k := ⟨m₁ + k.1, by omega⟩) hgt
        rw [hmax] at hlt
        dsimp [φ, refl0Walk, walkTail, castWalk]
        rw [hwm₁]
        omega
      · intro k
        rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
        · have hkeq : k = 0 := Fin.ext hk0
          rw [hkeq]
          dsimp [φ, refl0Walk, walkTail, castWalk]
          omega
        · have hpos : 0 < w ⟨m₁ + k.1, by omega⟩ 0 := hh.2 ⟨m₁ + k.1, by omega⟩ (by dsimp; omega)
          dsimp [φ, refl0Walk, walkTail, castWalk]
          rw [hwm₁]
          omega
  have hφ_inj : Set.InjOn φ (S_fiber m₁) := by
    intro w₁ _ w₂ _ hEq
    have hH : walkHead (castWalk hsplit.symm w₁) = walkHead (castWalk hsplit.symm w₂) :=
      congrArg Prod.fst hEq
    have hT : walkTail (castWalk hsplit.symm w₁) = walkTail (castWalk hsplit.symm w₂) := by
      ext k i
      have hi := congrFun (congrFun (congrArg Prod.snd hEq) k) i
      by_cases h0 : i = 0
      · subst h0; simp [φ, refl0Walk] at hi; exact hi
      · simp [φ, refl0Walk, h0] at hi; exact hi
    ext k i
    by_cases hk : k.1 ≤ m₁
    · have := congrFun (congrFun hH ⟨k.1, Nat.lt_succ_of_le hk⟩) i
      simpa [walkHead, castWalk] using this
    · have h1 := congrFun (congrFun hT ⟨k.1 - m₁, by omega⟩) i
      have h2 := congrFun (congrFun hH ⟨m₁, Nat.lt_succ_self m₁⟩) i
      simp only [walkTail, walkHead, castWalk, Pi.sub_apply] at h1 h2
      have hidx : (⟨m₁ + (k.1 - m₁), by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; omega)
      rw [hidx] at h1
      omega
  have hprod_fin := ((finite_bridgeSpan d m₁ (M + 1)).subset (Set.inter_subset_left (t := @P m₁))).prod
    (finite_halfSpaceMaxLe P M (n - m₁))
  have hle := Set.ncard_le_ncard_of_injOn φ hφ_maps hφ_inj hprod_fin
  rw [Set.ncard_prod] at hle
  exact hle

/-! ### Hammersley–Welsh Unfolding Inequality & Partition Bound -/

lemma castWalk_mem_bridgeSpan {n₁ n₂ A : ℕ} (h : n₁ = n₂) {w : Fin (n₁ + 1) → Fin d → ℤ}
    (hw : w ∈ bridgeSpan d n₁ A) : castWalk h w ∈ bridgeSpan d n₂ A := by
  subst h; exact hw

lemma sum_bCountSpan_mul_le (n A B : ℕ) :
    ∑ m₁ ∈ Finset.Icc 1 n, bCountSpan d m₁ A * bCountSpan d (n - m₁) B ≤
      bCountSpan d n (A + B) := by
  classical
  let Img (m₁ : ℕ) : Set (Fin (n + 1) → Fin d → ℤ) :=
    if hm₁ : m₁ ∈ Finset.Icc 1 n then
      (fun p : (Fin (m₁ + 1) → Fin d → ℤ) × (Fin (n - m₁ + 1) → Fin d → ℤ) =>
        castWalk (by have := Finset.mem_Icc.mp hm₁; omega) (walkConcat p.1 p.2)) ''
        (bridgeSpan d m₁ A ×ˢ bridgeSpan d (n - m₁) B)
    else ∅
  have hImg_sub : ∀ m₁ ∈ Finset.Icc 1 n, Img m₁ ⊆ bridgeSpan d n (A + B) := by
    intro m₁ hm₁
    simp only [Img, dif_pos hm₁]
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact castWalk_mem_bridgeSpan _ (walkConcat_mem_bridgeSpan hu hv)
  have hImg_fin : ∀ m₁ ∈ Finset.Icc 1 n, (Img m₁).Finite :=
    fun m₁ hm₁ => (finite_bridgeSpan d n (A + B)).subset (hImg_sub m₁ hm₁)
  have hImg_card : ∀ m₁ ∈ Finset.Icc 1 n,
      (Img m₁).ncard = bCountSpan d m₁ A * bCountSpan d (n - m₁) B := by
    intro m₁ hm₁
    simp only [Img, dif_pos hm₁]
    let g : (Fin (m₁ + 1) → Fin d → ℤ) × (Fin (n - m₁ + 1) → Fin d → ℤ) →
        (Fin (n + 1) → Fin d → ℤ) :=
      fun p => castWalk (by have := Finset.mem_Icc.mp hm₁; omega) (walkConcat p.1 p.2)
    have hginj : Set.InjOn g (bridgeSpan d m₁ A ×ˢ bridgeSpan d (n - m₁) B) := by
      rintro ⟨u₁, v₁⟩ ⟨_, hv₁⟩ ⟨u₂, v₂⟩ ⟨_, hv₂⟩ hEq
      have hcatEq : walkConcat u₁ v₁ = walkConcat u₂ v₂ := by
        ext k i
        have := congrFun (congrFun hEq ⟨k.1, by have := Finset.mem_Icc.mp hm₁; omega⟩) i
        simpa [g, castWalk] using this
      have hH := congrArg walkHead hcatEq
      rw [walkHead_walkConcat, walkHead_walkConcat] at hH
      have hT := congrArg walkTail hcatEq
      rw [walkTail_walkConcat u₁ hv₁.1.1.1, walkTail_walkConcat u₂ hv₂.1.1.1] at hT
      exact Prod.ext hH hT
    rw [hginj.ncard_image, Set.ncard_prod]
    rfl
  have hImg_disj : ∀ m₁ ∈ Finset.Icc 1 n, ∀ m₂ ∈ Finset.Icc 1 n, m₁ ≠ m₂ →
      Disjoint (Img m₁) (Img m₂) := by
    intro m₁ hm₁ m₂ hm₂ hne
    rw [Set.disjoint_left]
    simp only [Img, dif_pos hm₁, dif_pos hm₂]
    rintro w ⟨⟨u₁, v₁⟩, ⟨hu₁, hv₁⟩, rfl⟩ ⟨⟨u₂, v₂⟩, ⟨hu₂, hv₂⟩, hEq⟩
    have b₁ := Finset.mem_Icc.mp hm₁
    have b₂ := Finset.mem_Icc.mp hm₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hval : walkConcat u₂ v₂ ⟨m₂, by omega⟩ 0 = walkConcat u₁ v₁ ⟨m₂, by omega⟩ 0 := by
        have := congrFun (congrFun hEq ⟨m₂, Nat.lt_succ_of_le b₂.2⟩) 0
        simpa [castWalk] using this
      have hrhs : walkConcat u₂ v₂ ⟨m₂, by omega⟩ 0 ≤ (A : ℤ) :=
        (walkConcat_le_span_iff hu₂ hv₂.1 ⟨m₂, by omega⟩).mpr le_rfl
      have hlhs : ¬ (walkConcat u₁ v₁ ⟨m₂, by omega⟩ 0 ≤ (A : ℤ)) := by
        rw [walkConcat_le_span_iff hu₁ hv₁.1 ⟨m₂, by omega⟩]; dsimp; omega
      rw [hval] at hrhs
      exact hlhs hrhs
    · have hval : walkConcat u₂ v₂ ⟨m₁, by omega⟩ 0 = walkConcat u₁ v₁ ⟨m₁, by omega⟩ 0 := by
        have := congrFun (congrFun hEq ⟨m₁, Nat.lt_succ_of_le b₁.2⟩) 0
        simpa [castWalk] using this
      have hlhs : walkConcat u₁ v₁ ⟨m₁, by omega⟩ 0 ≤ (A : ℤ) :=
        (walkConcat_le_span_iff hu₁ hv₁.1 ⟨m₁, by omega⟩).mpr le_rfl
      have hrhs : ¬ (walkConcat u₂ v₂ ⟨m₁, by omega⟩ 0 ≤ (A : ℤ)) := by
        rw [walkConcat_le_span_iff hu₂ hv₂.1 ⟨m₁, by omega⟩]; dsimp; omega
      rw [← hval] at hlhs
      exact hrhs hlhs
  rw [← Finset.sum_congr rfl hImg_card,
    ← ncard_biUnion_finset_eq (Finset.Icc 1 n) Img hImg_fin hImg_disj]
  refine Set.ncard_le_ncard ?_ (finite_bridgeSpan d n (A + B))
  intro w hw
  rcases Set.mem_iUnion₂.mp hw with ⟨m₁, hm₁, hwm₁⟩
  exact hImg_sub m₁ hm₁ hwm₁

lemma sum_powerset_Icc_succ {M : ℕ} (f : Finset ℕ → ℕ) :
    ∑ S ∈ (Finset.Icc 1 (M + 1)).powerset, f S =
      (∑ S ∈ (Finset.Icc 1 M).powerset, f S) +
      (∑ S ∈ (Finset.Icc 1 M).powerset, f (insert (M + 1) S)) := by
  classical
  have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
  rw [hIcc, Finset.powerset_insert]
  rw [Finset.sum_union]
  · congr 1
    refine Finset.sum_image ?_
    intro S₁ hS₁ S₂ hS₂ hEq
    have h1 : M + 1 ∉ S₁ := fun h => hnot (Finset.mem_powerset.mp hS₁ h)
    have h2 : M + 1 ∉ S₂ := fun h => hnot (Finset.mem_powerset.mp hS₂ h)
    have := congrArg (fun T => T.erase (M + 1)) hEq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · rw [Finset.disjoint_left]
    intro T hT₁ hT₂
    rcases Finset.mem_image.mp hT₂ with ⟨S, _, rfl⟩
    exact hnot (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self _ _))

lemma halfSpaceMaxLe_univ_le_powerset (M : ℕ) :
    ∀ n : ℕ, (halfSpaceMaxLe d (fun {_} => Set.univ) M n).ncard ≤
      ∑ S ∈ (Finset.Icc 1 M).powerset, bCountSpan d n (∑ a ∈ S, a) := by
  induction M with
  | zero =>
    intro n
    have hIcc0 : Finset.Icc 1 0 = ∅ := by decide
    rw [hIcc0, Finset.powerset_empty, Finset.sum_singleton, Finset.sum_empty]
    cases n with
    | zero =>
      rw [halfSpaceMaxLe_zero_zero, Set.inter_univ, bCountSpan_zero_zero]
      have : halfSpace d 0 = saw d 0 := by
        ext w; simp only [halfSpace, Set.mem_ofPred_eq, and_iff_left_iff_imp]; intro _ k hk; omega
      rw [this]
      exact le_of_eq (count_zero d)
    | succ n =>
      rw [halfSpaceMaxLe_zero_succ, Set.ncard_empty]
      exact Nat.zero_le _
  | succ M ih =>
    intro n
    have hstep := halfSpaceMaxLe_succ_le (d := d) (fun {_} => Set.univ)
      (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ => trivial) M n
    have hsimp : ∀ m₁, (bridgeSpan d m₁ (M + 1) ∩ Set.univ).ncard = bCountSpan d m₁ (M + 1) := by
      intro m₁; rw [Set.inter_univ]; rfl
    simp_rw [hsimp] at hstep
    rw [sum_powerset_Icc_succ]
    refine le_trans hstep (Nat.add_le_add (ih n) ?_)
    calc ∑ m₁ ∈ Finset.Icc 1 n, bCountSpan d m₁ (M + 1) *
            (halfSpaceMaxLe d (fun {_} => Set.univ) M (n - m₁)).ncard
        ≤ ∑ m₁ ∈ Finset.Icc 1 n, bCountSpan d m₁ (M + 1) *
            (∑ S ∈ (Finset.Icc 1 M).powerset, bCountSpan d (n - m₁) (∑ a ∈ S, a)) :=
          Finset.sum_le_sum fun m₁ _ => Nat.mul_le_mul_left _ (ih (n - m₁))
      _ = ∑ S ∈ (Finset.Icc 1 M).powerset,
            ∑ m₁ ∈ Finset.Icc 1 n, bCountSpan d m₁ (M + 1) * bCountSpan d (n - m₁) (∑ a ∈ S, a) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ ∑ S ∈ (Finset.Icc 1 M).powerset, bCountSpan d n ((M + 1) + ∑ a ∈ S, a) :=
          Finset.sum_le_sum fun S _ => sum_bCountSpan_mul_le n (M + 1) (∑ a ∈ S, a)
      _ = ∑ S ∈ (Finset.Icc 1 M).powerset, bCountSpan d n (∑ a ∈ insert (M + 1) S, a) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hnot : M + 1 ∉ S := by
            intro hmem
            have := Finset.mem_Icc.mp (Finset.mem_powerset.mp hS hmem)
            omega
          rw [Finset.sum_insert hnot]

lemma hCount_le_partitions_mul_bCount (d n : ℕ) [NeZero d] :
    hCount d n ≤
      ({S ∈ (Finset.Icc 1 n).powerset | ∑ a ∈ S, a ≤ n}).card * bCount d n := by
  have h1 := halfSpaceMaxLe_univ_le_powerset (d := d) n n
  rw [halfSpaceMaxLe_self _ n n le_rfl, Set.inter_univ] at h1
  change hCount d n ≤ _ at h1
  let P_le := {S ∈ (Finset.Icc 1 n).powerset | ∑ a ∈ S, a ≤ n}
  have h2 : ∑ S ∈ (Finset.Icc 1 n).powerset, bCountSpan d n (∑ a ∈ S, a) =
      ∑ S ∈ P_le, bCountSpan d n (∑ a ∈ S, a) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n).powerset (fun S => ∑ a ∈ S, a ≤ n)]
    have hzero : ∑ S ∈ {S ∈ (Finset.Icc 1 n).powerset | ¬ ∑ a ∈ S, a ≤ n},
        bCountSpan d n (∑ a ∈ S, a) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hgt : n < ∑ a ∈ S, a := Nat.lt_of_not_ge (Finset.mem_filter.mp hS).2
      exact bCountSpan_eq_zero_of_gt hgt
    rw [hzero, add_zero]
  rw [h2] at h1
  have hfib : ∑ S ∈ P_le, bCountSpan d n (∑ a ∈ S, a) =
      ∑ A ∈ Finset.range (n + 1), ({S ∈ P_le | ∑ a ∈ S, a = A}).card * bCountSpan d n A := by
    symm
    have hmaps : ∀ S ∈ P_le, (∑ a ∈ S, a) ∈ Finset.range (n + 1) := by
      intro S hS
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2
    calc ∑ A ∈ Finset.range (n + 1), ({S ∈ P_le | ∑ a ∈ S, a = A}).card * bCountSpan d n A
        = ∑ A ∈ Finset.range (n + 1), ∑ S ∈ P_le with ∑ a ∈ S, a = A, bCountSpan d n (∑ a ∈ S, a) := by
          refine Finset.sum_congr rfl fun A _ => ?_
          symm
          calc ∑ S ∈ P_le with ∑ a ∈ S, a = A, bCountSpan d n (∑ a ∈ S, a)
              = ∑ _S ∈ P_le with ∑ a ∈ _S, a = A, bCountSpan d n A :=
                Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
            _ = ({S ∈ P_le | ∑ a ∈ S, a = A}).card * bCountSpan d n A := by
                rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ S ∈ P_le, bCountSpan d n (∑ a ∈ S, a) := Finset.sum_fiberwise_of_maps_to hmaps _
  rw [hfib] at h1
  refine le_trans h1 ?_
  calc ∑ A ∈ Finset.range (n + 1), ({S ∈ P_le | ∑ a ∈ S, a = A}).card * bCountSpan d n A
      ≤ ∑ A ∈ Finset.range (n + 1), P_le.card * bCountSpan d n A :=
        Finset.sum_le_sum fun A _ => Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    _ = P_le.card * ∑ A ∈ Finset.range (n + 1), bCountSpan d n A := (Finset.mul_sum _ _ _).symm
    _ = P_le.card * bCount d n := by rw [sum_bCountSpan]

lemma card_partitions_le_exp_sqrt (n : ℕ) :
    (({S ∈ (Finset.Icc 1 n).powerset | ∑ a ∈ S, a ≤ n}).card : ℝ) ≤
      Real.exp (2 * Real.sqrt n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hIcc0 : Finset.Icc 1 0 = ∅ := by decide
    have hle1 : ({S ∈ (Finset.Icc 1 0).powerset | ∑ a ∈ S, a ≤ 0}).card ≤ 1 := by
      rw [hIcc0]
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    have h1 : (({S ∈ (Finset.Icc 1 0).powerset | ∑ a ∈ S, a ≤ 0}).card : ℝ) ≤ 1 := by
      exact_mod_cast hle1
    simpa using h1
  · let t : ℝ := 1 / Real.sqrt n
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have ht_pos : 0 < t := by positivity
    let P_le := {S ∈ (Finset.Icc 1 n).powerset | ∑ a ∈ S, a ≤ n}
    have hstep1 : (P_le.card : ℝ) * Real.exp (-t * n) ≤
        ∑ S ∈ (Finset.Icc 1 n).powerset, ∏ a ∈ S, Real.exp (-t * a) := by
      calc (P_le.card : ℝ) * Real.exp (-t * n)
          = ∑ _S ∈ P_le, Real.exp (-t * n) := by simp
        _ ≤ ∑ S ∈ P_le, ∏ a ∈ S, Real.exp (-t * a) := by
            refine Finset.sum_le_sum fun S hS => ?_
            rw [← Real.exp_sum]
            have hnat : (∑ a ∈ S, a) ≤ n := (Finset.mem_filter.mp hS).2
            have hle : (∑ a ∈ S, (a : ℝ)) ≤ (n : ℝ) := by
              rw [← Nat.cast_sum]
              exact Nat.cast_le.mpr hnat
            have : -t * (n : ℝ) ≤ ∑ a ∈ S, (-t * (a : ℝ)) := by
              rw [← Finset.mul_sum]
              nlinarith
            exact Real.exp_le_exp.mpr this
        _ ≤ ∑ S ∈ (Finset.Icc 1 n).powerset, ∏ a ∈ S, Real.exp (-t * a) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
    have hprod_id : ∀ F : Finset ℕ,
        ∏ a ∈ F, (1 + Real.exp (-t * a)) = ∑ S ∈ F.powerset, ∏ a ∈ S, Real.exp (-t * a) := by
      intro F
      simpa using Finset.prod_one_add (s := F) (f := fun a : ℕ => Real.exp (-t * a))
    rw [← hprod_id] at hstep1
    have hstep2 : ∏ a ∈ Finset.Icc 1 n, (1 + Real.exp (-t * a)) ≤
        Real.exp (∑ a ∈ Finset.Icc 1 n, Real.exp (-t * a)) := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod (fun _ _ => by positivity)
        fun a _ => by linarith [Real.add_one_le_exp (Real.exp (-t * a))]
    have hgeom : ∑ a ∈ Finset.Icc 1 n, Real.exp (-t * a) ≤ 1 / t := by
      let r : ℝ := Real.exp (-t)
      have hr0 : 0 ≤ r := Real.exp_nonneg _
      have hconv : ∑ a ∈ Finset.Icc 1 n, Real.exp (-t * a) =
          r * ∑ j ∈ Finset.range n, r ^ j := by
        rw [Finset.mul_sum]
        have hbij : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨hx1, hxn⟩; exact ⟨x - 1, by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega
        rw [hbij, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [r]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      rw [hconv]
      have hgs : (1 - r) * ∑ j ∈ Finset.range n, r ^ j = 1 - r ^ n := by
        simpa [mul_comm] using mul_neg_geom_sum r n
      have hgs_le : (1 - r) * ∑ j ∈ Finset.range n, r ^ j ≤ 1 := by
        rw [hgs]; linarith [pow_nonneg hr0 n]
      have h1mr : 1 - r = r * (Real.exp t - 1) := by
        dsimp [r]
        rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hmul := mul_le_mul_of_nonneg_left hgs_le hr0
      rw [h1mr] at hmul
      have hr_pos : 0 < r := Real.exp_pos _
      have hcancel : (Real.exp t - 1) * (r * ∑ j ∈ Finset.range n, r ^ j) ≤ 1 := by
        have : r * ((Real.exp t - 1) * (r * ∑ j ∈ Finset.range n, r ^ j)) ≤ r * 1 := by
          linarith
        exact le_of_mul_le_mul_left this hr_pos
      have ht_le : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
      have hsum_nn : 0 ≤ r * ∑ j ∈ Finset.range n, r ^ j :=
        mul_nonneg hr0 (Finset.sum_nonneg fun j _ => pow_nonneg hr0 j)
      have ht_mul : t * (r * ∑ j ∈ Finset.range n, r ^ j) ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_right ht_le hsum_nn) hcancel
      rwa [le_div_iff₀' ht_pos]
    have htot : (P_le.card : ℝ) * Real.exp (-t * n) ≤ Real.exp (1 / t) :=
      le_trans hstep1 (le_trans hstep2 (Real.exp_le_exp.mpr hgeom))
    have hfin_le : (P_le.card : ℝ) ≤ Real.exp (1 / t + t * n) := by
      have := mul_le_mul_of_nonneg_right htot (Real.exp_nonneg (t * n))
      have h0 : -t * (n : ℝ) + t * (n : ℝ) = 0 := by ring
      rw [mul_assoc, ← Real.exp_add, h0, Real.exp_zero, mul_one, ← Real.exp_add] at this
      exact this
    have hexp_eq : 1 / t + t * (n : ℝ) = 2 * Real.sqrt n := by
      dsimp [t]
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      field_simp [ne_of_gt hsqrt_pos]
      linarith
    rwa [hexp_eq] at hfin_le

lemma hCount_le_exp_mul_bCount (d n : ℕ) [NeZero d] :
    (hCount d n : ℝ) ≤ Real.exp (2 * Real.sqrt n) * (bCount d n : ℝ) := by
  have h1 : (hCount d n : ℝ) ≤
      (({S ∈ (Finset.Icc 1 n).powerset | ∑ a ∈ S, a ≤ n}).card : ℝ) * (bCount d n : ℝ) := by
    exact_mod_cast hCount_le_partitions_mul_bCount d n
  exact le_trans h1 (mul_le_mul_of_nonneg_right (card_partitions_le_exp_sqrt n) (Nat.cast_nonneg _))

/-! ### Polynomial / Generating-Function Bound for `P`-Restricted Half-Space Walks -/

lemma sum_halfSpace_P_le_exp (P : ∀ {m}, Set (Fin (m + 1) → Fin d → ℤ))
    (hP_cast : ∀ {m₁ m₂} (h : m₁ = m₂) {w}, w ∈ @P m₁ → castWalk h w ∈ @P m₂)
    (hP_head : ∀ {m₁ m₂} {w : Fin (m₁ + m₂ + 1) → Fin d → ℤ}, w ∈ P → walkHead w ∈ P)
    (hP_tail_refl : ∀ {m₁ m₂} {w : Fin (m₁ + m₂ + 1) → Fin d → ℤ},
      1 ≤ m₁ → w ∈ P → refl0Walk (walkTail w) ∈ P)
    {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), ((halfSpace d n ∩ P).ncard : ℝ) * x ^ n ≤
      Real.exp (∑ m ∈ Finset.Icc 1 N, ((bridge d m ∩ P).ncard : ℝ) * x ^ m) := by
  have hind : ∀ M : ℕ,
      ∑ n ∈ Finset.range (N + 1), ((halfSpaceMaxLe d P M n).ncard : ℝ) * x ^ n ≤
        ∏ A ∈ Finset.Icc 1 M,
          (1 + ∑ m ∈ Finset.Icc 1 N, ((bridgeSpan d m A ∩ P).ncard : ℝ) * x ^ m) := by
    intro M
    induction M with
    | zero =>
      have hIcc0 : Finset.Icc 1 0 = ∅ := by decide
      rw [hIcc0, Finset.prod_empty, Finset.sum_range_succ']
      have hrest : ∑ k ∈ Finset.range N,
          ((halfSpaceMaxLe d P 0 (k + 1)).ncard : ℝ) * x ^ (k + 1) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [halfSpaceMaxLe_zero_succ, Set.ncard_empty]
        simp
      rw [hrest, zero_add, pow_zero, mul_one, halfSpaceMaxLe_zero_zero]
      have hle1 : (halfSpace d 0 ∩ P).ncard ≤ 1 := by
        calc (halfSpace d 0 ∩ P).ncard ≤ (saw d 0).ncard :=
            Set.ncard_le_ncard (fun _ hw => hw.1.1) (finite_saw d 0)
          _ = 1 := count_zero d
      exact_mod_cast hle1
    | succ M ih =>
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
      rw [hIcc, Finset.prod_insert hnot]
      have hstep : ∑ n ∈ Finset.range (N + 1), ((halfSpaceMaxLe d P (M + 1) n).ncard : ℝ) * x ^ n ≤
          (1 + ∑ m ∈ Finset.Icc 1 N, ((bridgeSpan d m (M + 1) ∩ P).ncard : ℝ) * x ^ m) *
          (∑ r ∈ Finset.range (N + 1), ((halfSpaceMaxLe d P M r).ncard : ℝ) * x ^ r) := by
        rw [one_add_mul]
        have hsum1 : ∑ n ∈ Finset.range (N + 1), ((halfSpaceMaxLe d P (M + 1) n).ncard : ℝ) * x ^ n ≤
            (∑ n ∈ Finset.range (N + 1), ((halfSpaceMaxLe d P M n).ncard : ℝ) * x ^ n) +
            ∑ n ∈ Finset.range (N + 1),
              (∑ m₁ ∈ Finset.Icc 1 n,
                ((bridgeSpan d m₁ (M + 1) ∩ P).ncard : ℝ) *
                ((halfSpaceMaxLe d P M (n - m₁)).ncard : ℝ)) * x ^ n := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun n _ => ?_
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx n)
          exact_mod_cast halfSpaceMaxLe_succ_le P hP_cast hP_head hP_tail_refl M n
        refine le_trans hsum1 (add_le_add le_rfl ?_)
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have hcauchy : ∑ n ∈ Finset.range (N + 1),
            (∑ m₁ ∈ Finset.Icc 1 n,
              ((bridgeSpan d m₁ (M + 1) ∩ P).ncard : ℝ) *
              ((halfSpaceMaxLe d P M (n - m₁)).ncard : ℝ)) * x ^ n =
            ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.range (N + 1)) with p.1 + p.2 ≤ N,
              (((bridgeSpan d p.1 (M + 1) ∩ P).ncard : ℝ) * x ^ p.1) *
              (((halfSpaceMaxLe d P M p.2).ncard : ℝ) * x ^ p.2) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
          · intro p hmem
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hmem
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
            omega
          · intro p₁ h₁ p₂ h₂ hEq
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at h₁ h₂
            have hm : p₁.2 = p₂.2 := congrArg Prod.fst hEq
            have hr : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd hEq
            exact Sigma.ext (by omega) (heq_of_eq hm)
          · rintro ⟨m₁, r⟩ hmem
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hmem
            refine ⟨⟨m₁ + r, m₁⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]; omega
            · simp
          · intro p hmem
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hmem
            have hnEq : p.1 = p.2 + (p.1 - p.2) := by omega
            calc ((bridgeSpan d p.2 (M + 1) ∩ P).ncard : ℝ) *
                  ((halfSpaceMaxLe d P M (p.1 - p.2)).ncard : ℝ) * x ^ p.1
                = ((bridgeSpan d p.2 (M + 1) ∩ P).ncard : ℝ) *
                  ((halfSpaceMaxLe d P M (p.1 - p.2)).ncard : ℝ) * (x ^ p.2 * x ^ (p.1 - p.2)) := by
                    rw [← pow_add, ← hnEq]
              _ = (((bridgeSpan d p.2 (M + 1) ∩ P).ncard : ℝ) * x ^ p.2) *
                  (((halfSpaceMaxLe d P M (p.1 - p.2)).ncard : ℝ) * x ^ (p.1 - p.2)) := by ring
        rw [hcauchy, ← Finset.sum_product']
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity
      refine le_trans hstep (mul_le_mul_of_nonneg_left ih ?_)
      positivity
  have hN := hind N
  have hself : ∑ n ∈ Finset.range (N + 1), ((halfSpace d n ∩ P).ncard : ℝ) * x ^ n =
      ∑ n ∈ Finset.range (N + 1), ((halfSpaceMaxLe d P N n).ncard : ℝ) * x ^ n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [halfSpaceMaxLe_self P N n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
  rw [hself]
  refine le_trans hN ?_
  have hexp1 : ∏ A ∈ Finset.Icc 1 N,
      (1 + ∑ m ∈ Finset.Icc 1 N, ((bridgeSpan d m A ∩ P).ncard : ℝ) * x ^ m) ≤
      Real.exp (∑ A ∈ Finset.Icc 1 N,
        ∑ m ∈ Finset.Icc 1 N, ((bridgeSpan d m A ∩ P).ncard : ℝ) * x ^ m) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun A _ => ?_
    linarith [Real.add_one_le_exp (∑ m ∈ Finset.Icc 1 N, ((bridgeSpan d m A ∩ P).ncard : ℝ) * x ^ m)]
  refine le_trans hexp1 (Real.exp_le_exp.mpr ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx m)
  classical
  have hm_bounds := Finset.mem_Icc.mp hm
  have hfinP := (finite_bridge d m).subset (Set.inter_subset_left (t := P))
  let f : (Fin (m + 1) → Fin d → ℤ) → ℕ := fun w => (w (Fin.last m) 0).toNat
  have hpart : ∀ A ∈ Finset.Icc 1 N,
      (bridgeSpan d m A ∩ P).ncard = ({w ∈ hfinP.toFinset | f w = A}).card := by
    intro A _
    rw [← ncard_coe_finset]
    congr 1
    ext w
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
      bridgeSpan, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hwb, hEq⟩, hwp⟩
      refine ⟨⟨hwb, hwp⟩, ?_⟩
      dsimp [f]; rw [hEq]; exact Int.toNat_natCast A
    · rintro ⟨⟨hwb, hwp⟩, hfEq⟩
      refine ⟨⟨hwb, ?_⟩, hwp⟩
      have hpos := (hwb.2 (Fin.last m) (by simp; omega)).1
      have := Int.toNat_of_nonneg (le_of_lt hpos)
      dsimp [f] at hfEq
      omega
  have hnat : ∑ A ∈ Finset.Icc 1 N, (bridgeSpan d m A ∩ P).ncard ≤ (bridge d m ∩ P).ncard := by
    rw [Finset.sum_congr rfl hpart, Finset.sum_card_fiberwise_eq_card_filter,
      Set.ncard_eq_toFinset_card _ hfinP]
    exact Finset.card_filter_le _ _
  exact_mod_cast hnat

/-! ### Splitting a General SAW at the Last Minimum of Coordinate `0` -/

def min0Val {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) : ℤ :=
  Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun k : Fin (n + 1) => w k 0)

lemma min0Val_le {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) (k : Fin (n + 1)) :
    min0Val w ≤ w k 0 :=
  Finset.inf'_le (fun j : Fin (n + 1) => w j 0) (Finset.mem_univ k)

def lastMin0Idx {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) : ℕ :=
  Finset.univ.sup (fun k : Fin (n + 1) => if w k 0 = min0Val w then k.1 else 0)

lemma lastMin0Idx_le {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) : lastMin0Idx w ≤ n := by
  unfold lastMin0Idx
  refine Finset.sup_le fun k _ => ?_
  split_ifs
  · exact Nat.le_of_lt_succ k.2
  · exact Nat.zero_le n

lemma w_lastMin0Idx_eq {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) :
    w ⟨lastMin0Idx w, Nat.lt_succ_of_le (lastMin0Idx_le w)⟩ 0 = min0Val w := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' ⟨0, Finset.mem_univ _⟩
    (fun k : Fin (n + 1) => w k 0)
  let S := Finset.univ.filter (fun k : Fin (n + 1) => w k 0 = min0Val w)
  have hSne : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀.symm⟩⟩
  obtain ⟨k₁, hk₁S, hk₁max⟩ := Finset.exists_mem_eq_sup' hSne (fun k : Fin (n + 1) => k.1)
  have hk₁eq : S.sup' hSne (fun k : Fin (n + 1) => k.1) = lastMin0Idx w := by
    apply le_antisymm
    · refine Finset.sup'_le hSne _ fun k hk => ?_
      have hkw : w k 0 = min0Val w := (Finset.mem_filter.mp hk).2
      calc k.1 = (if w k 0 = min0Val w then k.1 else 0) := by rw [if_pos hkw]
        _ ≤ lastMin0Idx w := Finset.le_sup (f := fun j : Fin (n + 1) =>
            if w j 0 = min0Val w then j.1 else 0) (Finset.mem_univ k)
    · unfold lastMin0Idx
      refine Finset.sup_le fun k _ => ?_
      split_ifs with hkw
      · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkw⟩
        exact Finset.le_sup' (f := fun j : Fin (n + 1) => j.1) hkS
      · exact Nat.zero_le _
  have hval : k₁.1 = lastMin0Idx w := hk₁max.symm.trans hk₁eq
  have hfin : (⟨lastMin0Idx w, Nat.lt_succ_of_le (lastMin0Idx_le w)⟩ : Fin (n + 1)) = k₁ :=
    Fin.ext hval.symm
  rw [hfin]
  exact (Finset.mem_filter.mp hk₁S).2

lemma min0Val_lt_of_gt_lastMin0Idx {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ)
    {k : Fin (n + 1)} (hk : lastMin0Idx w < k.1) :
    min0Val w < w k 0 := by
  have hle := min0Val_le w k
  refine lt_of_le_of_ne hle fun hEq => ?_
  have hsup : k.1 ≤ lastMin0Idx w := by
    calc k.1 = (if w k 0 = min0Val w then k.1 else 0) := by rw [if_pos hEq.symm]
      _ ≤ lastMin0Idx w := Finset.le_sup (f := fun j : Fin (n + 1) =>
          if w j 0 = min0Val w then j.1 else 0) (Finset.mem_univ k)
  omega

def leftHalfWalk {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) (m : ℕ) (hm : m ≤ n) :
    Fin (m + 1 + 1) → Fin d → ℤ :=
  fun k => if hk : k.1 = 0 then 0
    else (w ⟨m + 1 - k.1, by omega⟩ - w ⟨m, Nat.lt_succ_of_le hm⟩) + stdBasis d 0

lemma walkTail_one_leftHalfWalk {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) (m : ℕ) (hm : m ≤ n) :
    walkTail (m := 1) (n := m) (castWalk (by omega) (leftHalfWalk w m hm)) =
      revWalk (walkHead (m := m) (n := n - m) (castWalk (by omega) w)) := by
  ext k i
  have hk1 : ¬ (1 + k.1 = 0) := by omega
  have h10 : ¬ (1 = 0) := by omega
  simp only [walkTail, castWalk, leftHalfWalk, dif_neg hk1, dif_neg h10, revWalk, walkHead,
    Pi.sub_apply, Pi.add_apply]
  have hidx1 : (⟨m + 1 - (1 + k.1), by omega⟩ : Fin (n + 1)) = ⟨m - k.1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hidx2 : (⟨m + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨m, Nat.lt_succ_of_le hm⟩ :=
    Fin.ext rfl
  rw [hidx1, hidx2]
  ring

lemma leftHalfWalk_mem_halfSpace {n : ℕ} {w : Fin (n + 1) → Fin d → ℤ} (hw : w ∈ saw d n)
    (m : ℕ) (hm : m ≤ n) (hmin : ∀ k : Fin (n + 1), w ⟨m, Nat.lt_succ_of_le hm⟩ 0 ≤ w k 0) :
    leftHalfWalk w m hm ∈ halfSpace d (m + 1) := by
  rcases hw with ⟨_, hinj, hstep⟩
  have hpos : ∀ k : Fin (m + 1 + 1), 0 < k.1 → 0 < leftHalfWalk w m hm k 0 := by
    intro k hk
    have hk0 : ¬ (k.1 = 0) := by omega
    simp only [leftHalfWalk, dif_neg hk0, Pi.add_apply, Pi.sub_apply, stdBasis, ↓reduceIte]
    have := hmin ⟨m + 1 - k.1, by omega⟩
    omega
  refine ⟨⟨by simp [leftHalfWalk], ?_, ?_⟩, hpos⟩
  · intro a b hab
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (ha.trans hb.symm)
    · exfalso
      have h0 : leftHalfWalk w m hm a 0 = leftHalfWalk w m hm b 0 := congrFun hab 0
      have ha0 : leftHalfWalk w m hm a 0 = 0 := by simp [leftHalfWalk, ha]
      have hbp := hpos b (by omega)
      omega
    · exfalso
      have h0 : leftHalfWalk w m hm a 0 = leftHalfWalk w m hm b 0 := congrFun hab 0
      have hb0 : leftHalfWalk w m hm b 0 = 0 := by simp [leftHalfWalk, hb]
      have hap := hpos a (by omega)
      omega
    · simp only [leftHalfWalk, dif_neg ha, dif_neg hb] at hab
      have hwEq : w ⟨m + 1 - a.1, by omega⟩ = w ⟨m + 1 - b.1, by omega⟩ := by
        ext i
        have hi := congrFun hab i
        simp only [Pi.add_apply, Pi.sub_apply] at hi
        omega
      have := Fin.mk.inj (hinj hwEq)
      exact Fin.ext (by omega)
  · intro j
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · have hs_ne0 : ¬ (j.succ.1 = 0) := by simp
      have hc_eq0 : j.castSucc.1 = 0 := by simp [hj0]
      have hdiff : ∀ i, leftHalfWalk w m hm j.succ i - leftHalfWalk w m hm j.castSucc i =
          stdBasis d 0 i := by
        intro i
        simp only [leftHalfWalk, dif_neg hs_ne0, dif_pos hc_eq0, Pi.add_apply, Pi.sub_apply,
          Pi.zero_apply, sub_zero]
        have hs1 : j.succ.1 = 1 := by simp [hj0]
        have hidx : (⟨m + 1 - j.succ.1, by omega⟩ : Fin (n + 1)) = ⟨m, Nat.lt_succ_of_le hm⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
        ring
      simp_rw [hdiff]
      exact l1_stdBasis d 0
    · have hs : ¬ (j.succ.1 = 0) := by simp
      have hc : ¬ (j.castSucc.1 = 0) := by rw [Fin.val_castSucc]; omega
      have hdiff : ∀ i, |leftHalfWalk w m hm j.succ i - leftHalfWalk w m hm j.castSucc i| =
          |w (⟨m - j.1, by omega⟩ : Fin n).succ i - w (⟨m - j.1, by omega⟩ : Fin n).castSucc i| := by
        intro i
        simp only [leftHalfWalk, dif_neg hs, dif_neg hc, Pi.add_apply, Pi.sub_apply]
        have h1 : (⟨m + 1 - j.succ.1, by omega⟩ : Fin (n + 1)) =
            (⟨m - j.1, by omega⟩ : Fin n).castSucc := Fin.ext (by simp)
        have h2 : (⟨m + 1 - j.castSucc.1, by omega⟩ : Fin (n + 1)) =
            (⟨m - j.1, by omega⟩ : Fin n).succ := Fin.ext (by simp; omega)
        rw [h1, h2]
        rw [show w (⟨m - j.1, by omega⟩ : Fin n).castSucc i - w ⟨m, Nat.lt_succ_of_le hm⟩ i + stdBasis d 0 i -
            (w (⟨m - j.1, by omega⟩ : Fin n).succ i - w ⟨m, Nat.lt_succ_of_le hm⟩ i + stdBasis d 0 i) =
            -(w (⟨m - j.1, by omega⟩ : Fin n).succ i -
              w (⟨m - j.1, by omega⟩ : Fin n).castSucc i) by ring, abs_neg]
      simp_rw [hdiff]
      exact hstep ⟨m - j.1, by omega⟩

lemma saw_split_le_sum_halfSpace {n : ℕ}
    (Q : Set (Fin (n + 1) → Fin d → ℤ))
    (P_R P_L : ∀ {k}, Set (Fin (k + 1) → Fin d → ℤ))
    (hQR : ∀ w ∈ saw d n ∩ Q,
      walkTail (m := lastMin0Idx w) (n := n - lastMin0Idx w)
        (castWalk (by have := lastMin0Idx_le w; omega) w) ∈ P_R)
    (hQL : ∀ w ∈ saw d n ∩ Q,
      leftHalfWalk w (lastMin0Idx w) (lastMin0Idx_le w) ∈ P_L) :
    (saw d n ∩ Q).ncard ≤
      ∑ m ∈ Finset.range (n + 1),
        (halfSpace d (n - m) ∩ P_R).ncard * (halfSpace d (m + 1) ∩ P_L).ncard := by
  classical
  let S_fib (m : ℕ) : Set (Fin (n + 1) → Fin d → ℤ) :=
    {w ∈ saw d n ∩ Q | lastMin0Idx w = m}
  have hfin := (finite_saw d n).subset (Set.inter_subset_left (t := Q))
  have hcov : saw d n ∩ Q ⊆ ⋃ m ∈ (Finset.range (n + 1) : Set ℕ), S_fib m := by
    intro w hw
    have hm : lastMin0Idx w ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (lastMin0Idx_le w))
    exact Set.mem_biUnion (Finset.mem_coe.mpr hm) ⟨hw, rfl⟩
  have hunion : (saw d n ∩ Q).ncard ≤ ∑ m ∈ Finset.range (n + 1), (S_fib m).ncard := by
    calc (saw d n ∩ Q).ncard
        ≤ (⋃ m ∈ (Finset.range (n + 1) : Set ℕ), S_fib m).ncard :=
          Set.ncard_le_ncard hcov
            ((Finset.range (n + 1)).finite_toSet.biUnion fun _ _ => hfin.subset fun _ h => h.1)
      _ ≤ ∑ m ∈ Finset.range (n + 1), (S_fib m).ncard := ncard_biUnion_finset_le _ _
  refine le_trans hunion (Finset.sum_le_sum fun m hm_mem => ?_)
  have hm : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm_mem)
  have hsplit : m + (n - m) = n := by omega
  let θ : (Fin (n + 1) → Fin d → ℤ) →
      (Fin (n - m + 1) → Fin d → ℤ) × (Fin (m + 1 + 1) → Fin d → ℤ) :=
    fun w => (walkTail (m := m) (n := n - m) (castWalk hsplit.symm w), leftHalfWalk w m hm)
  have hθ_maps : Set.MapsTo θ (S_fib m)
      ((halfSpace d (n - m) ∩ P_R) ×ˢ (halfSpace d (m + 1) ∩ P_L)) := by
    rintro w ⟨⟨hw, hq⟩, hmEq⟩
    have hwm_eq : w ⟨m, Nat.lt_succ_of_le hm⟩ 0 = min0Val w := by
      have h1 := w_lastMin0Idx_eq w
      have hidx : (⟨lastMin0Idx w, Nat.lt_succ_of_le (lastMin0Idx_le w)⟩ : Fin (n + 1)) =
          ⟨m, Nat.lt_succ_of_le hm⟩ := Fin.ext hmEq
      rwa [hidx] at h1
    constructor
    · refine ⟨⟨walkTail_mem_saw (castWalk_mem_saw hsplit.symm hw), ?_⟩, ?_⟩
      · intro k hk
        have hgt : lastMin0Idx w < m + k.1 := by omega
        have hlt := min0Val_lt_of_gt_lastMin0Idx w (k := ⟨m + k.1, by omega⟩) hgt
        dsimp [θ, walkTail, castWalk]
        have hidx : (⟨m, by omega⟩ : Fin (n + 1)) = ⟨m, Nat.lt_succ_of_le hm⟩ := Fin.ext rfl
        rw [hidx, hwm_eq]
        omega
      · subst hmEq
        exact hQR w ⟨hw, hq⟩
    · refine ⟨leftHalfWalk_mem_halfSpace hw m hm (fun k => by rw [hwm_eq]; exact min0Val_le w k), ?_⟩
      subst hmEq
      exact hQL w ⟨hw, hq⟩
  have hθ_inj : Set.InjOn θ (S_fib m) := by
    rintro w₁ ⟨⟨hw₁, _⟩, _⟩ w₂ ⟨⟨hw₂, _⟩, _⟩ hEq
    have hR : walkTail (m := m) (n := n - m) (castWalk hsplit.symm w₁) =
              walkTail (m := m) (n := n - m) (castWalk hsplit.symm w₂) := congrArg Prod.fst hEq
    have hL : leftHalfWalk w₁ m hm = leftHalfWalk w₂ m hm := congrArg Prod.snd hEq
    have hwm : w₁ ⟨m, Nat.lt_succ_of_le hm⟩ = w₂ ⟨m, Nat.lt_succ_of_le hm⟩ := by
      have hlast := congrFun hL (Fin.last (m + 1))
      have hne0 : ¬ ((Fin.last (m + 1)).1 = 0) := by simp
      simp only [leftHalfWalk, dif_neg hne0] at hlast
      have hidx0 : (⟨m + 1 - (Fin.last (m + 1)).1, by omega⟩ : Fin (n + 1)) = 0 :=
        Fin.ext (by simp)
      rw [hidx0, hw₁.1, hw₂.1] at hlast
      ext i
      have hi := congrFun hlast i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi
      omega
    ext k i
    by_cases hk : k.1 ≤ m
    · have hl := congrFun (congrFun hL ⟨m + 1 - k.1, by omega⟩) i
      have hne0 : ¬ (m + 1 - k.1 = 0) := by omega
      simp only [leftHalfWalk, dif_neg hne0, Pi.add_apply, Pi.sub_apply] at hl
      have hidx : (⟨m + 1 - (m + 1 - k.1), by omega⟩ : Fin (n + 1)) = k :=
        Fin.ext (by dsimp; omega)
      rw [hidx, congrFun hwm i] at hl
      omega
    · have hr := congrFun (congrFun hR ⟨k.1 - m, by omega⟩) i
      simp only [walkTail, castWalk, Pi.sub_apply] at hr
      have hidx : (⟨m + (k.1 - m), by omega⟩ : Fin (n + 1)) = k :=
        Fin.ext (by dsimp; omega)
      have hidxm : (⟨m, by omega⟩ : Fin (n + 1)) = ⟨m, Nat.lt_succ_of_le hm⟩ := Fin.ext rfl
      rw [hidx, hidxm, congrFun hwm i] at hr
      omega
  have hprod_fin := ((finite_halfSpace d (n - m)).subset (Set.inter_subset_left (t := @P_R (n - m)))).prod
    ((finite_halfSpace d (m + 1)).subset (Set.inter_subset_left (t := @P_L (m + 1))))
  have hle := Set.ncard_le_ncard_of_injOn θ hθ_maps hθ_inj hprod_fin
  rw [Set.ncard_prod] at hle
  exact hle

lemma count_le_sum_hCount (d n : ℕ) [NeZero d] :
    count d n ≤ ∑ m ∈ Finset.range (n + 1), hCount d (n - m) * hCount d (m + 1) := by
  have h := saw_split_le_sum_halfSpace (d := d) (n := n) Set.univ
    (fun {_} => Set.univ) (fun {_} => Set.univ) (fun _ _ => trivial) (fun _ _ => trivial)
  simpa [count, hCount] using h

lemma hammersley_welsh_bCount (d n : ℕ) [NeZero d] :
    (count d n : ℝ) ≤ (n + 1 : ℝ) * Real.exp (4 * Real.sqrt (n + 1)) * (bCount d (n + 1) : ℝ) := by
  have h1 : (count d n : ℝ) ≤
      ∑ m ∈ Finset.range (n + 1), (hCount d (n - m) : ℝ) * (hCount d (m + 1) : ℝ) := by
    exact_mod_cast count_le_sum_hCount d n
  refine le_trans h1 ?_
  have hterm : ∀ m ∈ Finset.range (n + 1),
      (hCount d (n - m) : ℝ) * (hCount d (m + 1) : ℝ) ≤
        Real.exp (4 * Real.sqrt (n + 1)) * (bCount d (n + 1) : ℝ) := by
    intro m hm_mem
    have hm : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm_mem)
    have ha := hCount_le_exp_mul_bCount d (n - m)
    have hb := hCount_le_exp_mul_bCount d (m + 1)
    have hmul := mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)
    have hb_sup : (bCount d (n - m) : ℝ) * (bCount d (m + 1) : ℝ) ≤ (bCount d (n + 1) : ℝ) := by
      have := bCount_supermult d (n - m) (m + 1)
      rw [show n - m + (m + 1) = n + 1 by omega] at this
      exact_mod_cast this
    have hexp_le : Real.exp (2 * Real.sqrt (n - m : ℕ)) * Real.exp (2 * Real.sqrt (m + 1 : ℕ)) ≤
        Real.exp (4 * Real.sqrt (n + 1)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hs1 : Real.sqrt (n - m : ℕ) ≤ Real.sqrt (n + 1 : ℝ) := by
        refine Real.sqrt_le_sqrt ?_
        have : (n - m : ℕ) ≤ n + 1 := by omega
        exact_mod_cast this
      have hs2 : Real.sqrt (m + 1 : ℕ) ≤ Real.sqrt (n + 1 : ℝ) := by
        refine Real.sqrt_le_sqrt ?_
        have : m + 1 ≤ n + 1 := by omega
        exact_mod_cast this
      linarith
    calc (hCount d (n - m) : ℝ) * (hCount d (m + 1) : ℝ)
        ≤ (Real.exp (2 * Real.sqrt (n - m : ℕ)) * Real.exp (2 * Real.sqrt (m + 1 : ℕ))) *
          ((bCount d (n - m) : ℝ) * (bCount d (m + 1) : ℝ)) := by linarith
      _ ≤ Real.exp (4 * Real.sqrt (n + 1)) * (bCount d (n + 1) : ℝ) :=
          mul_le_mul hexp_le hb_sup (by positivity) (by positivity)
  calc ∑ m ∈ Finset.range (n + 1), (hCount d (n - m) : ℝ) * (hCount d (m + 1) : ℝ)
      ≤ ∑ _m ∈ Finset.range (n + 1), Real.exp (4 * Real.sqrt (n + 1)) * (bCount d (n + 1) : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (n + 1 : ℝ) * Real.exp (4 * Real.sqrt (n + 1)) * (bCount d (n + 1) : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

lemma hammersley_welsh_count (hd : 2 ≤ d) {μ : ℝ}
    (hμ : Tendsto (fun n : ℕ => (count d n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ)) (n : ℕ) :
    (count d n : ℝ) ≤ (n + 1 : ℝ) * Real.exp (4 * Real.sqrt (n + 1)) * μ ^ (n + 1) :=
  le_trans (hammersley_welsh_bCount d n)
    (mul_le_mul_of_nonneg_left (bCount_le_mu_pow hd hμ (n + 1)) (by positivity))

lemma mu_pow_le_exp_mul_bCount (hd : 2 ≤ d) {μ : ℝ}
    (hμ : Tendsto (fun n : ℕ => (count d n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ)) (n : ℕ) :
    μ ^ n ≤ (n + 1 : ℝ) * Real.exp (4 * Real.sqrt (n + 1)) * (bCount d (n + 1) : ℝ) :=
  le_trans (mu_pow_le_count hd hμ n) (hammersley_welsh_bCount d n)

end Bridges

end SAWProof

namespace SAWProof

open Filter Topology BigOperators
open OMA.S_saw_one_step_ratio_limit

/-! ## Part 3a: Reflected Gray-Code Hypercube Bridges `(pU, pV)` and Reversible `+2`/`-2` Switching -/

/-- Standard reflected binary Gray code on `Fin m → ℤ` (values in `{0, 1}`). -/
def grayCode : (m : ℕ) → ℕ → (Fin m → ℤ)
  | 0, _ => fun i => Fin.elim0 i
  | m + 1, k =>
      Fin.cons (if k < 2 ^ m then 0 else 1)
        (grayCode m (if k < 2 ^ m then k else 2 ^ (m + 1) - 1 - k))

lemma grayCode_zero (m : ℕ) : grayCode m 0 = 0 := by
  induction m with
  | zero => ext i; exact Fin.elim0 i
  | succ m ih =>
    have hlt : 0 < 2 ^ m := Nat.two_pow_pos m
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [grayCode, hlt]
    · intro j
      simp [grayCode, hlt, ih]

lemma grayCode_mem_zero_one (m k : ℕ) (i : Fin m) :
    grayCode m k i = 0 ∨ grayCode m k i = 1 := by
  induction m generalizing k with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ ?_ i
    · simp only [grayCode, Fin.cons_zero]
      split_ifs <;> simp
    · intro j
      simp only [grayCode, Fin.cons_succ]
      exact ih _ j

lemma grayCode_inj {m a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m)
    (h : grayCode m a = grayCode m b) : a = b := by
  induction m generalizing a b with
  | zero => simp at ha hb; omega
  | succ m ih =>
    have h0 := congrFun h 0
    simp only [grayCode, Fin.cons_zero] at h0
    have htail : grayCode m (if a < 2 ^ m then a else 2 ^ (m + 1) - 1 - a) =
        grayCode m (if b < 2 ^ m then b else 2 ^ (m + 1) - 1 - b) := by
      ext j
      have hj := congrFun h j.succ
      simpa [grayCode] using hj
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    by_cases ha' : a < 2 ^ m <;> by_cases hb' : b < 2 ^ m
    · simp only [if_pos ha', if_pos hb'] at htail
      exact ih ha' hb' htail
    · simp [if_pos ha', if_neg hb'] at h0
    · simp [if_neg ha', if_pos hb'] at h0
    · simp only [if_neg ha', if_neg hb'] at htail
      have := ih (by omega) (by omega) htail
      omega

lemma grayCode_surj (m : ℕ) (v : Fin m → ℤ) (hv : ∀ i, v i = 0 ∨ v i = 1) :
    ∃ k < 2 ^ m, grayCode m k = v := by
  induction m with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    ext i; exact Fin.elim0 i
  | succ m ih =>
    obtain ⟨k₀, hk₀, hEq₀⟩ := ih (Fin.tail v) (fun j => hv j.succ)
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    rcases hv 0 with hv0 | hv0
    · refine ⟨k₀, by omega, ?_⟩
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [grayCode, hk₀, hv0]
      · intro j; simp [grayCode, hk₀, hEq₀, Fin.tail]
    · refine ⟨2 ^ (m + 1) - 1 - k₀, by omega, ?_⟩
      have hnot : ¬ (2 ^ (m + 1) - 1 - k₀ < 2 ^ m) := by omega
      have hsub : 2 ^ (m + 1) - 1 - (2 ^ (m + 1) - 1 - k₀) = k₀ := by omega
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [grayCode, hnot, hv0]
      · intro j; simp [grayCode, hnot, hsub, hEq₀, Fin.tail]

lemma grayCode_step {m k : ℕ} (hk : k + 1 < 2 ^ m) :
    ∑ i : Fin m, |grayCode m (k + 1) i - grayCode m k i| = 1 := by
  induction m generalizing k with
  | zero => simp at hk
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    rw [Fin.sum_univ_succ]
    simp only [grayCode, Fin.cons_zero, Fin.cons_succ]
    by_cases h1 : k + 1 < 2 ^ m
    · have h2 : k < 2 ^ m := by omega
      simp only [if_pos h1, if_pos h2, sub_self, abs_zero, zero_add]
      exact ih h1
    · by_cases h2 : k < 2 ^ m
      · have hkeq : k = 2 ^ m - 1 := by omega
        have hsub : 2 ^ (m + 1) - 1 - (k + 1) = k := by omega
        simp [if_neg h1, if_pos h2, hsub]
      · have hk1 : ¬ (k + 1 < 2 ^ m) := h1
        simp only [if_neg h1, if_neg h2, sub_self, abs_zero, zero_add]
        let k' := 2 ^ (m + 1) - 1 - (k + 1)
        have hk'1 : 2 ^ (m + 1) - 1 - k = k' + 1 := by dsimp [k']; omega
        have hk'_lt : k' + 1 < 2 ^ m := by dsimp [k']; omega
        rw [show 2 ^ (m + 1) - 1 - (k + 1) = k' from rfl, hk'1]
        have hsym : ∀ j : Fin m,
            |grayCode m k' j - grayCode m (k' + 1) j| =
            |grayCode m (k' + 1) j - grayCode m k' j| := fun j => abs_sub_comm _ _
        simp_rw [hsym]
        exact ih hk'_lt

/-- Combine a `0`-coordinate `z₀ : ℤ` and a tail `v : Fin (d - 1) → ℤ` into `Fin d → ℤ`. -/
def consCoord {d : ℕ} (z₀ : ℤ) (v : Fin (d - 1) → ℤ) : Fin d → ℤ :=
  fun i => if hi : i.1 = 0 then z₀ else v ⟨i.1 - 1, by omega⟩

def tailCoord {d : ℕ} (z : Fin d → ℤ) : Fin (d - 1) → ℤ :=
  fun j => z ⟨j.1 + 1, by omega⟩

@[simp] lemma consCoord_zero {d : ℕ} [NeZero d] (z₀ : ℤ) (v : Fin (d - 1) → ℤ) :
    consCoord z₀ v 0 = z₀ := by
  simp [consCoord]

@[simp] lemma tailCoord_consCoord {d : ℕ} (z₀ : ℤ) (v : Fin (d - 1) → ℤ) :
    tailCoord (consCoord (d := d) z₀ v) = v := by
  ext j
  simp [tailCoord, consCoord]

lemma consCoord_eta {d : ℕ} [NeZero d] (z : Fin d → ℤ) :
    consCoord (z 0) (tailCoord z) = z := by
  ext i
  by_cases hi : i.1 = 0
  · have : i = 0 := Fin.ext hi
    subst this; simp [consCoord]
  · simp only [consCoord, dif_neg hi, tailCoord]
    congr 1; ext; dsimp; omega

lemma consCoord_zero_zero (d : ℕ) : consCoord (d := d) 0 0 = 0 := by
  ext i
  by_cases hi : i.1 = 0 <;> simp [consCoord, hi]

lemma l1_consCoord_sub {d : ℕ} (hd : 1 ≤ d) (z₁ z₂ : ℤ) (v₁ v₂ : Fin (d - 1) → ℤ) :
    ∑ i : Fin d, |consCoord z₁ v₁ i - consCoord z₂ v₂ i| =
      |z₁ - z₂| + ∑ j : Fin (d - 1), |v₁ j - v₂ j| := by
  cases d with
  | zero => omega
  | succ m =>
    rw [Fin.sum_univ_succ]
    simp [consCoord]

/-- Gray-code bridge of half-width `m` (`1 ≤ m ≤ 2^(d-1)`), length `2 * m + 1`, span `3`. -/
def patWalk (d m : ℕ) : Fin (2 * m + 1 + 1) → Fin d → ℤ :=
  fun t =>
    if t.1 = 0 then consCoord 0 0
    else if t.1 ≤ m then consCoord 1 (grayCode (d - 1) (t.1 - 1))
    else if t.1 ≤ 2 * m then consCoord 2 (grayCode (d - 1) (2 * m - t.1))
    else consCoord 3 0

lemma patWalk_zero (d m : ℕ) : patWalk d m 0 = 0 := by
  simp [patWalk, consCoord_zero_zero]

lemma patWalk_last (d m : ℕ) :
    patWalk d m (Fin.last (2 * m + 1)) = consCoord 3 0 := by
  have h2 : ¬ (2 * m + 1 ≤ m) := by omega
  have h3 : ¬ (2 * m + 1 ≤ 2 * m) := by omega
  simp [patWalk, h2, h3]

lemma patWalk_symm {d m : ℕ} [NeZero d] (k : Fin (2 * m + 1 + 1)) (i : Fin d) :
    patWalk d m ⟨2 * m + 1 - k.1, by omega⟩ i =
      if i = 0 then 3 - patWalk d m k 0 else patWalk d m k i := by
  by_cases hk0 : k.1 = 0
  · have hkeq : k = 0 := Fin.ext hk0
    subst hkeq
    have hidx : (⟨2 * m + 1 - (0 : Fin (2 * m + 1 + 1)).1, by omega⟩ : Fin (2 * m + 1 + 1)) =
        Fin.last (2 * m + 1) :=
      Fin.ext (by simp)
    rw [hidx, patWalk_last, patWalk_zero]
    by_cases hi : i = 0
    · subst hi; simp [consCoord]
    · have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      simp [consCoord, hi, hi0]
  · by_cases hkm : k.1 ≤ m
    · have h1 : ¬ (2 * m + 1 - k.1 = 0) := by omega
      have h2 : ¬ (2 * m + 1 - k.1 ≤ m) := by omega
      have h3 : 2 * m + 1 - k.1 ≤ 2 * m := by omega
      have hsub : 2 * m - (2 * m + 1 - k.1) = k.1 - 1 := by omega
      by_cases hi : i = 0
      · subst hi
        simp [patWalk, hk0, hkm, h1, h2, h3]
      · have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        simp [patWalk, hk0, hkm, h1, h2, h3, hsub, hi, consCoord, hi0]
    · by_cases hk2m : k.1 ≤ 2 * m
      · have h1 : ¬ (2 * m + 1 - k.1 = 0) := by omega
        have h2 : 2 * m + 1 - k.1 ≤ m := by omega
        have hsub : 2 * m + 1 - k.1 - 1 = 2 * m - k.1 := by omega
        by_cases hi : i = 0
        · subst hi
          simp [patWalk, hk0, hkm, hk2m, h1, h2]
        · have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
          simp [patWalk, hk0, hkm, hk2m, h1, h2, hsub, hi, consCoord, hi0]
      · have hklast : k.1 = 2 * m + 1 := by omega
        have hkeq : k = Fin.last (2 * m + 1) := Fin.ext hklast
        subst hkeq
        have hidx : (⟨2 * m + 1 - (Fin.last (2 * m + 1)).1, by omega⟩ : Fin (2 * m + 1 + 1)) = 0 :=
          Fin.ext (by simp)
        rw [hidx, patWalk_zero, patWalk_last]
        by_cases hi : i = 0
        · subst hi; simp [consCoord]
        · have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
          simp [consCoord, hi, hi0]

/-- `z_0`-reflection of `patWalk d m` equals its time-reversal `revWalk (patWalk d m)`. -/
lemma revWalk_patWalk_eq_refl0Walk {d m : ℕ} [NeZero d] :
    revWalk (patWalk d m) = refl0Walk (patWalk d m) := by
  ext k i
  have hlast : patWalk d m ⟨2 * m + 1, Nat.lt_succ_self _⟩ = consCoord 3 0 :=
    patWalk_last d m
  simp only [revWalk, Pi.sub_apply, patWalk_symm, hlast, refl0Walk]
  by_cases hi : i = 0
  · subst hi; simp
  · have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    simp [hi, consCoord, hi0]

lemma patWalk_mem_bridgeSpan {d m : ℕ} (hd : 1 ≤ d) [NeZero d]
    (hm1 : 1 ≤ m) (hm2 : m ≤ 2 ^ (d - 1)) :
    patWalk d m ∈ bridgeSpan d (2 * m + 1) 3 := by
  refine ⟨⟨⟨patWalk_zero d m, ?_, ?_⟩, ?_⟩, ?_⟩
  · -- Injective
    intro a b hab
    have h0 := congrFun hab 0
    have hcoord0 : ∀ t : Fin (2 * m + 2), patWalk d m t 0 =
        if t.1 = 0 then 0 else if t.1 ≤ m then 1 else if t.1 ≤ 2 * m then 2 else 3 := by
      intro t
      by_cases h1 : t.1 = 0
      · simp [patWalk, h1]
      · by_cases h2 : t.1 ≤ m
        · simp [patWalk, h1, h2]
        · by_cases h3 : t.1 ≤ 2 * m
          · simp [patWalk, h1, h2, h3]
          · simp [patWalk, h1, h2, h3]
    have ha0 := hcoord0 a
    have hb0 := hcoord0 b
    by_cases ha_z : a.1 = 0
    · by_cases hb_z : b.1 = 0
      · exact Fin.ext (ha_z.trans hb_z.symm)
      · exfalso; rw [h0] at ha0
        split_ifs at ha0 hb0 <;> omega
    · by_cases ha_m : a.1 ≤ m
      · have hb1 : ¬ (b.1 = 0) ∧ b.1 ≤ m := by
          rw [h0] at ha0; split_ifs at ha0 hb0 <;> omega
        have htail := congrArg tailCoord hab
        simp only [patWalk, if_neg ha_z, if_pos ha_m, if_neg hb1.1, if_pos hb1.2,
          tailCoord_consCoord] at htail
        have := grayCode_inj (by omega) (by omega) htail
        exact Fin.ext (by omega)
      · by_cases ha_2m : a.1 ≤ 2 * m
        · have hb2 : ¬ (b.1 = 0) ∧ ¬ (b.1 ≤ m) ∧ b.1 ≤ 2 * m := by
            rw [h0] at ha0; split_ifs at ha0 hb0 <;> omega
          have htail := congrArg tailCoord hab
          simp only [patWalk, if_neg ha_z, if_neg ha_m, if_pos ha_2m,
            if_neg hb2.1, if_neg hb2.2.1, if_pos hb2.2.2, tailCoord_consCoord] at htail
          have := grayCode_inj (by omega) (by omega) htail
          exact Fin.ext (by omega)
        · have hb3 : ¬ (b.1 = 0) ∧ ¬ (b.1 ≤ m) ∧ ¬ (b.1 ≤ 2 * m) := by
            rw [h0] at ha0; split_ifs at ha0 hb0 <;> omega
          exact Fin.ext (by omega)
  · -- Unit `ℓ¹`-steps
    intro j
    by_cases hj0 : j.1 = 0
    · have hs1 : j.succ.1 ≠ 0 := by simp
      have hs2 : j.succ.1 ≤ m := by simp [hj0, hm1]
      have hc1 : j.castSucc.1 = 0 := by simp [hj0]
      have hs_sub : j.succ.1 - 1 = 0 := by simp [hj0]
      simp only [patWalk, if_neg hs1, if_pos hs2, hs_sub, grayCode_zero,
        if_pos hc1, l1_consCoord_sub hd]
      norm_num
    · by_cases hjm : j.1 + 1 ≤ m
      · have hs1 : j.succ.1 ≠ 0 := by rw [Fin.val_succ]; omega
        have hs2 : j.succ.1 ≤ m := by rw [Fin.val_succ]; omega
        have hc1 : j.castSucc.1 ≠ 0 := by rw [Fin.val_castSucc]; omega
        have hc2 : j.castSucc.1 ≤ m := by rw [Fin.val_castSucc]; omega
        simp only [patWalk, if_neg hs1, if_pos hs2, if_neg hc1, if_pos hc2, l1_consCoord_sub hd]
        have hsub1 : j.succ.1 - 1 = (j.1 - 1) + 1 := by rw [Fin.val_succ]; omega
        have hsub2 : j.castSucc.1 - 1 = j.1 - 1 := by rw [Fin.val_castSucc]
        rw [hsub1, hsub2, grayCode_step (by omega)]
        norm_num
      · by_cases hjeqm : j.1 = m
        · have hs1 : j.succ.1 ≠ 0 := by rw [Fin.val_succ]; omega
          have hs2 : ¬ (j.succ.1 ≤ m) := by rw [Fin.val_succ]; omega
          have hs3 : j.succ.1 ≤ 2 * m := by rw [Fin.val_succ]; omega
          have hc1 : j.castSucc.1 ≠ 0 := by rw [Fin.val_castSucc]; omega
          have hc2 : j.castSucc.1 ≤ m := by rw [Fin.val_castSucc]; omega
          simp only [patWalk, if_neg hs1, if_neg hs2, if_pos hs3,
            if_neg hc1, if_pos hc2, l1_consCoord_sub hd]
          have hsub : 2 * m - j.succ.1 = j.castSucc.1 - 1 := by
            rw [Fin.val_succ, Fin.val_castSucc]; omega
          rw [hsub]
          norm_num
        · by_cases hj2m : j.1 + 1 ≤ 2 * m
          · have hs1 : j.succ.1 ≠ 0 := by rw [Fin.val_succ]; omega
            have hs2 : ¬ (j.succ.1 ≤ m) := by rw [Fin.val_succ]; omega
            have hs3 : j.succ.1 ≤ 2 * m := by rw [Fin.val_succ]; omega
            have hc1 : j.castSucc.1 ≠ 0 := by rw [Fin.val_castSucc]; omega
            have hc2 : ¬ (j.castSucc.1 ≤ m) := by rw [Fin.val_castSucc]; omega
            have hc3 : j.castSucc.1 ≤ 2 * m := by rw [Fin.val_castSucc]; omega
            let r := 2 * m - j.succ.1
            have hr1 : 2 * m - j.castSucc.1 = r + 1 := by
              dsimp [r]; omega
            simp only [patWalk, if_neg hs1, if_neg hs2, if_pos hs3,
              if_neg hc1, if_neg hc2, if_pos hc3, l1_consCoord_sub hd]
            rw [show 2 * m - j.succ.1 = r from rfl, hr1]
            have hsym : ∀ idx, |grayCode (d - 1) r idx - grayCode (d - 1) (r + 1) idx| =
                |grayCode (d - 1) (r + 1) idx - grayCode (d - 1) r idx| := fun _ => abs_sub_comm _ _
            simp_rw [hsym]
            have hr_lt : r + 1 < 2 ^ (d - 1) := by dsimp [r]; omega
            rw [grayCode_step hr_lt]
            norm_num
          · have hjeq2m : j.1 = 2 * m := by omega
            have hs1 : j.succ.1 ≠ 0 := by rw [Fin.val_succ]; omega
            have hs2 : ¬ (j.succ.1 ≤ m) := by rw [Fin.val_succ]; omega
            have hs3 : ¬ (j.succ.1 ≤ 2 * m) := by rw [Fin.val_succ]; omega
            have hc1 : j.castSucc.1 ≠ 0 := by rw [Fin.val_castSucc]; omega
            have hc2 : ¬ (j.castSucc.1 ≤ m) := by rw [Fin.val_castSucc]; omega
            have hc3 : j.castSucc.1 ≤ 2 * m := by rw [Fin.val_castSucc]; omega
            have hsub : 2 * m - j.castSucc.1 = 0 := by rw [Fin.val_castSucc]; omega
            simp only [patWalk, if_neg hs1, if_neg hs2, if_neg hs3,
              if_neg hc1, if_neg hc2, if_pos hc3, hsub, grayCode_zero, l1_consCoord_sub hd]
            norm_num
  · -- Bridge condition: `0 < patWalk d m k 0 ≤ 3`
    intro k hk
    rw [patWalk_last, consCoord_zero]
    have hk0 : ¬ (k.1 = 0) := by omega
    by_cases h1 : k.1 ≤ m
    · simp [patWalk, hk0, h1]
    · by_cases h2 : k.1 ≤ 2 * m
      · simp [patWalk, hk0, h1, h2]
      · simp [patWalk, hk0, h1, h2]
  · rw [patWalk_last, consCoord_zero]
    rfl

/-! ### Specializing to `mU d = 2^(d-1) - 1` and `mV d = 2^(d-1)` and Isolation Box `patBox d` -/

def mU (d : ℕ) : ℕ := 2 ^ (d - 1) - 1
def mV (d : ℕ) : ℕ := 2 ^ (d - 1)
def LU (d : ℕ) : ℕ := 2 * mU d + 1
def LV (d : ℕ) : ℕ := 2 * mV d + 1

lemma three_le_mU {d : ℕ} (hd : 3 ≤ d) : 3 ≤ mU d := by
  unfold mU
  have : 2 ^ 2 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma mV_eq_mU_succ (d : ℕ) : mV d = mU d + 1 := by
  unfold mV mU
  have := Nat.two_pow_pos (d - 1)
  omega

lemma LV_eq_LU_add_two (d : ℕ) : LV d = LU d + 2 := by
  unfold LV LU
  rw [mV_eq_mU_succ]
  omega

/-- The `2 × 2^(d-1)` interior box `{1, 2} × {0, 1}^(d-1)`. -/
def patBox (d : ℕ) [NeZero d] : Set (Fin d → ℤ) :=
  {z | (z 0 = 1 ∨ z 0 = 2) ∧ ∀ i : Fin d, i ≠ 0 → (z i = 0 ∨ z i = 1)}

/-- Forward (`dir = true`) or time-reversed (`dir = false`) pattern walk. -/
def patOrient (d m : ℕ) (dir : Bool) : Fin (2 * m + 1 + 1) → Fin d → ℤ :=
  fun k => if dir then patWalk d m k else patWalk d m ⟨2 * m + 1 - k.1, by omega⟩

lemma patOrient_mem_patBox_iff {d m : ℕ} [NeZero d] (k : Fin (2 * m + 1 + 1)) (dir : Bool) :
    patOrient d m dir k ∈ patBox d ↔ (1 ≤ k.1 ∧ k.1 ≤ 2 * m) := by
  have haux : ∀ r : Fin (2 * m + 1 + 1),
      patWalk d m r ∈ patBox d ↔ (1 ≤ r.1 ∧ r.1 ≤ 2 * m) := by
    intro r
    constructor
    · rintro ⟨hr0, _⟩
      by_cases h1 : r.1 = 0
      · simp [patWalk, h1] at hr0
      · by_cases h2 : r.1 ≤ m
        · omega
        · by_cases h3 : r.1 ≤ 2 * m
          · omega
          · simp [patWalk, h1, h2, h3] at hr0
    · rintro ⟨hr1, hr2⟩
      have h0 : ¬ (r.1 = 0) := by omega
      by_cases hm : r.1 ≤ m
      · refine ⟨by simp [patWalk, h0, hm], fun i hi => ?_⟩
        have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        simp only [patWalk, if_neg h0, if_pos hm, consCoord, dif_neg hi0]
        exact grayCode_mem_zero_one (d - 1) (r.1 - 1) ⟨i.1 - 1, by omega⟩
      · refine ⟨by simp [patWalk, h0, hm, hr2], fun i hi => ?_⟩
        have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        simp only [patWalk, if_neg h0, if_neg hm, if_pos hr2, consCoord, dif_neg hi0]
        exact grayCode_mem_zero_one (d - 1) (2 * m - r.1) ⟨i.1 - 1, by omega⟩
  cases dir
  · simp only [patOrient, Bool.false_eq_true, ↓reduceIte, haux]
    omega
  · simp only [patOrient, ↓reduceIte, haux]

/-- Every point `z ∈ patBox d` is visited by `patOrient d (mV d) dir` at some interior index `1 ≤ k ≤ 2 * mV d`. -/
lemma patBox_subset_range_mV {d : ℕ} [NeZero d] (dir : Bool) {z : Fin d → ℤ} (hz : z ∈ patBox d) :
    ∃ k : Fin (2 * mV d + 1 + 1), 1 ≤ k.1 ∧ k.1 ≤ 2 * mV d ∧ patOrient d (mV d) dir k = z := by
  have htail : ∀ j : Fin (d - 1), tailCoord z j = 0 ∨ tailCoord z j = 1 := by
    intro j
    exact hz.2 ⟨j.1 + 1, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this)
  obtain ⟨r, hr, hrEq⟩ := grayCode_surj (d - 1) (tailCoord z) htail
  have hmV_pos : 1 ≤ mV d := Nat.two_pow_pos (d - 1)
  have hr_mV : r < mV d := hr
  have hwalk : ∃ s : Fin (2 * mV d + 1 + 1), 1 ≤ s.1 ∧ s.1 ≤ 2 * mV d ∧ patWalk d (mV d) s = z := by
    rcases hz.1 with hz1 | hz2
    · refine ⟨⟨r + 1, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
      have h1 : ¬ (r + 1 = 0) := by omega
      have h2 : r + 1 ≤ mV d := by omega
      simp only [patWalk, if_neg h1, if_pos h2, Nat.add_sub_cancel, hrEq]
      rw [← hz1, consCoord_eta]
    · refine ⟨⟨2 * mV d - r, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
      have h1 : ¬ (2 * mV d - r = 0) := by omega
      have h2 : ¬ (2 * mV d - r ≤ mV d) := by omega
      have h3 : 2 * mV d - r ≤ 2 * mV d := by omega
      have hsub : 2 * mV d - (2 * mV d - r) = r := by omega
      simp only [patWalk, if_neg h1, if_neg h2, if_pos h3, hsub, hrEq]
      rw [← hz2, consCoord_eta]
  obtain ⟨s, hs1, hs2, hsEq⟩ := hwalk
  cases dir
  · refine ⟨⟨2 * mV d + 1 - s.1, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
    simp only [patOrient, Bool.false_eq_true, ↓reduceIte]
    have hidx : (⟨2 * mV d + 1 - (2 * mV d + 1 - s.1), by omega⟩ : Fin (2 * mV d + 2)) = s :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hsEq]
  · exact ⟨s, hs1, hs2, by simpa [patOrient] using hsEq⟩

/-- Every `z ∈ patBox d` with `tailCoord z ≠ grayCode (d - 1) (mU d)` is also visited by `patOrient d m dir`
    for `m ∈ {mU d, mV d}`. -/
lemma patBox_mem_range_of_tail_ne {d m : ℕ} [NeZero d] (hm : m = mU d ∨ m = mV d)
    (dir : Bool) {z : Fin d → ℤ} (hz : z ∈ patBox d)
    (htail_ne : tailCoord z ≠ grayCode (d - 1) (mU d)) :
    ∃ k : Fin (2 * m + 1 + 1), 1 ≤ k.1 ∧ k.1 ≤ 2 * m ∧ patOrient d m dir k = z := by
  have htail : ∀ j : Fin (d - 1), tailCoord z j = 0 ∨ tailCoord z j = 1 := by
    intro j
    exact hz.2 ⟨j.1 + 1, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this)
  obtain ⟨r, hr, hrEq⟩ := grayCode_surj (d - 1) (tailCoord z) htail
  have hr_lt_m : r < m := by
    rcases hm with rfl | rfl
    · have hne : r ≠ mU d := fun h => htail_ne (hrEq.symm.trans (by rw [h]))
      unfold mU at hne ⊢
      omega
    · exact hr
  have hwalk : ∃ s : Fin (2 * m + 1 + 1), 1 ≤ s.1 ∧ s.1 ≤ 2 * m ∧ patWalk d m s = z := by
    rcases hz.1 with hz1 | hz2
    · refine ⟨⟨r + 1, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
      have h1 : ¬ (r + 1 = 0) := by omega
      have h2 : r + 1 ≤ m := by omega
      simp only [patWalk, if_neg h1, if_pos h2, Nat.add_sub_cancel, hrEq]
      rw [← hz1, consCoord_eta]
    · refine ⟨⟨2 * m - r, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
      have h1 : ¬ (2 * m - r = 0) := by omega
      have h2 : ¬ (2 * m - r ≤ m) := by omega
      have h3 : 2 * m - r ≤ 2 * m := by omega
      have hsub : 2 * m - (2 * m - r) = r := by omega
      simp only [patWalk, if_neg h1, if_neg h2, if_pos h3, hsub, hrEq]
      rw [← hz2, consCoord_eta]
  obtain ⟨s, hs1, hs2, hsEq⟩ := hwalk
  cases dir
  · refine ⟨⟨2 * m + 1 - s.1, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
    simp only [patOrient, Bool.false_eq_true, ↓reduceIte]
    have hidx : (⟨2 * m + 1 - (2 * m + 1 - s.1), by omega⟩ : Fin (2 * m + 2)) = s :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hsEq]
  · exact ⟨s, hs1, hs2, by simpa [patOrient] using hsEq⟩

/-! ### Isolated Pattern Occurrences `isOccAt`, Disjointness, and Sets `tauU` / `tauV` -/

/-- `x` is an isolated occurrence of `patWalk d m` in `w` at start time `t` and orientation `dir`. -/
def isOccAt (d m : ℕ) [NeZero d] {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ)
    (x : Fin d → ℤ) (t : ℕ) (dir : Bool) : Prop :=
  ∃ ht : t + (2 * m + 1) ≤ n,
    (∀ k : Fin (2 * m + 1 + 1), w ⟨t + k.1, by omega⟩ = x + patOrient d m dir k) ∧
    (∀ s : Fin (n + 1), w s - x ∈ patBox d → t + 1 ≤ s.1 ∧ s.1 ≤ t + 2 * m)

/-- For `m = mV d` (`100%` box-filling), contiguous subwalk matching AUTOMATICALLY implies `isOccAt`! -/
lemma isOccAt_mV_of_subwalk {d n : ℕ} [NeZero d] {w : Fin (n + 1) → Fin d → ℤ}
    (hw : w ∈ saw d n) (x : Fin d → ℤ) (t : ℕ) (dir : Bool)
    (ht : t + (2 * mV d + 1) ≤ n)
    (hsub : ∀ k : Fin (2 * mV d + 1 + 1), w ⟨t + k.1, by omega⟩ = x + patOrient d (mV d) dir k) :
    isOccAt d (mV d) w x t dir := by
  refine ⟨ht, hsub, fun s hs => ?_⟩
  obtain ⟨k, hk1, hk2, hkEq⟩ := patBox_subset_range_mV dir hs
  have hws : w s = w ⟨t + k.1, by omega⟩ := by
    rw [hsub k]
    ext i
    have := congrFun hkEq i
    simp only [Pi.sub_apply] at this
    simp only [Pi.add_apply]
    omega
  have hinj := Fin.mk.inj (hw.2.1 hws)
  omega

/-- Constant-`z_0` half-interval lemma for `patOrient d m dir`. -/
lemma patOrient_coord0 {d m : ℕ} [NeZero d] (dir : Bool)
    (k : Fin (2 * m + 1 + 1)) :
    patOrient d m dir k 0 =
      if dir then
        (if k.1 = 0 then 0 else if k.1 ≤ m then 1 else if k.1 ≤ 2 * m then 2 else 3)
      else
        (if k.1 = 0 then 3 else if k.1 ≤ m then 2 else if k.1 ≤ 2 * m then 1 else 0) := by
  cases dir
  · simp only [patOrient, Bool.false_eq_true, ↓reduceIte, patWalk_symm]
    by_cases h1 : k.1 = 0
    · simp [patWalk, h1]
    · by_cases h2 : k.1 ≤ m
      · simp [patWalk, h1, h2]
      · by_cases h3 : k.1 ≤ 2 * m
        · simp [patWalk, h1, h2, h3]
        · simp [patWalk, h1, h2, h3]
  · simp only [patOrient, ↓reduceIte]
    by_cases h1 : k.1 = 0
    · simp [patWalk, h1]
    · by_cases h2 : k.1 ≤ m
      · simp [patWalk, h1, h2]
      · by_cases h3 : k.1 ≤ 2 * m
        · simp [patWalk, h1, h2, h3]
        · simp [patWalk, h1, h2, h3]

/-- **Master Box-Disjointness & Uniqueness Theorem**:
    If two occurrences `(m₁, x₁, t₁, dir₁)` and `(m₂, x₂, t₂, dir₂)` (`m₁, m₂ ∈ {mU d, mV d}`)
    in a SAW `w` have overlapping boxes `(x₁ + patBox d) ∩ (x₂ + patBox d) ≠ ∅`,
    then `m₁ = m₂ ∧ t₁ = t₂ ∧ dir₁ = dir₂ ∧ x₁ = x₂`! -/
lemma isOccAt_disjoint_or_eq {d n : ℕ} (hd : 3 ≤ d) [NeZero d]
    {w : Fin (n + 1) → Fin d → ℤ} (_hw : w ∈ saw d n)
    {m₁ m₂ : ℕ} (hm₁ : m₁ = mU d ∨ m₁ = mV d) (hm₂ : m₂ = mU d ∨ m₂ = mV d)
    {x₁ x₂ : Fin d → ℤ} {t₁ t₂ : ℕ} {dir₁ dir₂ : Bool}
    (h₁ : isOccAt d m₁ w x₁ t₁ dir₁) (h₂ : isOccAt d m₂ w x₂ t₂ dir₂)
    (hover : ∃ z : Fin d → ℤ, z - x₁ ∈ patBox d ∧ z - x₂ ∈ patBox d) :
    m₁ = m₂ ∧ t₁ = t₂ ∧ dir₁ = dir₂ ∧ x₁ = x₂ := by
  have hm₁_ge : 3 ≤ m₁ := by
    rcases hm₁ with rfl | rfl
    · exact three_le_mU hd
    · rw [mV_eq_mU_succ]; have := three_le_mU hd; omega
  have hm₂_ge : 3 ≤ m₂ := by
    rcases hm₂ with rfl | rfl
    · exact three_le_mU hd
    · rw [mV_eq_mU_succ]; have := three_le_mU hd; omega
  rcases h₁ with ⟨ht₁, hsub₁, hiso₁⟩
  rcases h₂ with ⟨ht₂, hsub₂, hiso₂⟩
  -- Step 1: Find `k : Fin (n + 1)` with `w k - x₁ ∈ patBox d` and `w k - x₂ ∈ patBox d`.
  obtain ⟨z₀, hz₀₁, hz₀₂⟩ := hover
  have hex_k : ∃ k : Fin (n + 1), w k - x₁ ∈ patBox d ∧ w k - x₂ ∈ patBox d := by
    by_cases hne₁ : tailCoord (z₀ - x₁) ≠ grayCode (d - 1) (mU d)
    · obtain ⟨r, _, _, hrEq⟩ := patBox_mem_range_of_tail_ne hm₁ dir₁ hz₀₁ hne₁
      refine ⟨⟨t₁ + r.1, by omega⟩, ?_⟩
      have hwk : w ⟨t₁ + r.1, by omega⟩ = z₀ := by
        rw [hsub₁ r]; ext i; have := congrFun hrEq i; simp only [Pi.sub_apply, Pi.add_apply] at *; omega
      rw [hwk]; exact ⟨hz₀₁, hz₀₂⟩
    · rw [not_ne_iff] at hne₁
      by_cases hne₂ : tailCoord (z₀ - x₂) ≠ grayCode (d - 1) (mU d)
      · obtain ⟨r, _, _, hrEq⟩ := patBox_mem_range_of_tail_ne hm₂ dir₂ hz₀₂ hne₂
        refine ⟨⟨t₂ + r.1, by omega⟩, ?_⟩
        have hwk : w ⟨t₂ + r.1, by omega⟩ = z₀ := by
          rw [hsub₂ r]; ext i; have := congrFun hrEq i; simp only [Pi.sub_apply, Pi.add_apply] at *; omega
        rw [hwk]; exact ⟨hz₀₁, hz₀₂⟩
      · rw [not_ne_iff] at hne₂
        -- Both tails equal `grayCode (d - 1) (mU d)`, so `x₁ i = x₂ i` for all `i ≠ 0`!
        have hx_tail : ∀ i : Fin d, i ≠ 0 → x₁ i = x₂ i := by
          intro i hi
          have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
          let j : Fin (d - 1) := ⟨i.1 - 1, by omega⟩
          have h1 := congrFun hne₁ j
          have h2 := congrFun hne₂ j
          simp only [tailCoord, Pi.sub_apply] at h1 h2
          have hidx : (⟨j.1 + 1, by omega⟩ : Fin d) = i := Fin.ext (by dsimp [j]; omega)
          rw [hidx] at h1 h2
          omega
        let z₁ : Fin d → ℤ := fun i => if i = 0 then z₀ 0 else x₁ i
        have hz₁₁ : z₁ - x₁ ∈ patBox d := by
          refine ⟨by simpa [z₁] using hz₀₁.1, fun i hi => ?_⟩
          simp [z₁, hi]
        have hz₁₂ : z₁ - x₂ ∈ patBox d := by
          refine ⟨by simpa [z₁] using hz₀₂.1, fun i hi => ?_⟩
          simp [z₁, hi, hx_tail i hi]
        have htail0 : tailCoord (z₁ - x₁) ≠ grayCode (d - 1) (mU d) := by
          have ht0 : tailCoord (z₁ - x₁) = 0 := by
            ext j
            have hj0 : (⟨j.1 + 1, by omega⟩ : Fin d) ≠ 0 := fun h => by
              have := congrArg Fin.val h; simp at this
            simp [tailCoord, z₁, hj0]
          rw [ht0, ← grayCode_zero (d - 1)]
          intro hEq
          have hmU_lt : mU d < 2 ^ (d - 1) := by
            unfold mU; have := Nat.two_pow_pos (d - 1); omega
          have := grayCode_inj (Nat.two_pow_pos (d - 1)) hmU_lt hEq
          have := three_le_mU hd
          omega
        obtain ⟨r, _, _, hrEq⟩ := patBox_mem_range_of_tail_ne hm₁ dir₁ hz₁₁ htail0
        refine ⟨⟨t₁ + r.1, by omega⟩, ?_⟩
        have hwk : w ⟨t₁ + r.1, by omega⟩ = z₁ := by
          rw [hsub₁ r]; ext i; have := congrFun hrEq i; simp only [Pi.sub_apply, Pi.add_apply] at *; omega
        rw [hwk]; exact ⟨hz₁₁, hz₁₂⟩
  obtain ⟨k, hk₁, hk₂⟩ := hex_k
  obtain ⟨hk₁_lo, hk₁_hi⟩ := hiso₁ k hk₁
  obtain ⟨hk₂_lo, hk₂_hi⟩ := hiso₂ k hk₂
  -- Step 2: Maximal constant-`z_0` half-intervals `[A₁, B₁]` and `[A₂, B₂]` around `k.1` must coincide!
  have hplat : ∀ (m t : ℕ) (dir : Bool) (ht : t + (2 * m + 1) ≤ n) (hm : 3 ≤ m)
      (x : Fin d → ℤ)
      (hsubx : ∀ r : Fin (2 * m + 1 + 1), w ⟨t + r.1, by omega⟩ = x + patOrient d m dir r)
      (hlo : t + 1 ≤ k.1) (hhi : k.1 ≤ t + 2 * m)
      (sh : Bool) (A B : ℕ)
      (hsh_def : sh = decide (t + m < k.1))
      (hA_def : A = if sh then t + m + 1 else t + 1)
      (hB_def : B = if sh then t + 2 * m else t + m),
      1 ≤ A ∧ A ≤ k.1 ∧ k.1 ≤ B ∧ B + 1 ≤ n ∧
      (∀ s (hs : s ≤ n), A ≤ s → s ≤ B → w ⟨s, Nat.lt_succ_of_le hs⟩ 0 = w k 0) ∧
      (∀ (hA : A - 1 ≤ n), w ⟨A - 1, Nat.lt_succ_of_le hA⟩ 0 ≠ w k 0) ∧
      (∀ (hB : B + 1 ≤ n), w ⟨B + 1, Nat.lt_succ_of_le hB⟩ 0 ≠ w k 0) := by
    intro m t dir ht hm x hsubx hlo hhi sh A B hsh_def hA_def hB_def
    have hwk_eq : w k 0 = x 0 + patOrient d m dir ⟨k.1 - t, by omega⟩ 0 := by
      have := congrFun (hsubx ⟨k.1 - t, by omega⟩) 0
      have hidx : (⟨t + (k.1 - t), by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; omega)
      rw [hidx] at this; simpa [Pi.add_apply] using this
    by_cases hgt : t + m < k.1
    · have hsh : sh = true := hsh_def.trans (decide_eq_true hgt)
      have hA_eq : A = t + m + 1 := by simp [hA_def, hsh]
      have hB_eq : B = t + 2 * m := by simp [hB_def, hsh]
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
      · intro s hs hAs hBs
        have hws := congrFun (hsubx ⟨s - t, by omega⟩) 0
        have hidx : (⟨t + (s - t), by omega⟩ : Fin (n + 1)) = ⟨s, Nat.lt_succ_of_le hs⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at hws
        simp only [Pi.add_apply] at hws
        rw [hws, hwk_eq, patOrient_coord0, patOrient_coord0]
        have hs0 : ¬ (s - t = 0) := by omega
        have hsm : ¬ (s - t ≤ m) := by omega
        have hs2m : s - t ≤ 2 * m := by omega
        have hk0 : ¬ (k.1 - t = 0) := by omega
        have hkm : ¬ (k.1 - t ≤ m) := by omega
        have hk2m : k.1 - t ≤ 2 * m := by omega
        cases dir <;> simp [hs0, hsm, hs2m, hk0, hkm, hk2m]
      · intro hA
        have hws := congrFun (hsubx ⟨m, by omega⟩) 0
        have hidx : (⟨t + m, by omega⟩ : Fin (n + 1)) = ⟨A - 1, Nat.lt_succ_of_le hA⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at hws
        simp only [Pi.add_apply] at hws
        rw [hws, hwk_eq, patOrient_coord0, patOrient_coord0]
        have hm0 : ¬ (m = 0) := by omega
        have hk0 : ¬ (k.1 - t = 0) := by omega
        have hkm : ¬ (k.1 - t ≤ m) := by omega
        have hk2m : k.1 - t ≤ 2 * m := by omega
        cases dir <;> simp [hm0, hk0, hkm, hk2m]
      · intro hB
        have hws := congrFun (hsubx ⟨2 * m + 1, by omega⟩) 0
        have hidx : (⟨t + (2 * m + 1), by omega⟩ : Fin (n + 1)) = ⟨B + 1, Nat.lt_succ_of_le hB⟩ :=
          Fin.ext (by change t + (2 * m + 1) = B + 1; omega)
        rw [hidx] at hws
        simp only [Pi.add_apply] at hws
        rw [hws, hwk_eq, patOrient_coord0, patOrient_coord0]
        have h2mm : ¬ (2 * m + 1 ≤ m) := by omega
        have h2m2m : ¬ (2 * m + 1 ≤ 2 * m) := by omega
        have hk0 : ¬ (k.1 - t = 0) := by omega
        have hkm : ¬ (k.1 - t ≤ m) := by omega
        have hk2m : k.1 - t ≤ 2 * m := by omega
        cases dir <;> simp [h2mm, h2m2m, hk0, hkm, hk2m]
    · have hsh : sh = false := hsh_def.trans (decide_eq_false hgt)
      have hA_eq : A = t + 1 := by simp [hA_def, hsh]
      have hB_eq : B = t + m := by simp [hB_def, hsh]
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
      · intro s hs hAs hBs
        have hws := congrFun (hsubx ⟨s - t, by omega⟩) 0
        have hidx : (⟨t + (s - t), by omega⟩ : Fin (n + 1)) = ⟨s, Nat.lt_succ_of_le hs⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at hws
        simp only [Pi.add_apply] at hws
        rw [hws, hwk_eq, patOrient_coord0, patOrient_coord0]
        have hs0 : ¬ (s - t = 0) := by omega
        have hsm : s - t ≤ m := by omega
        have hk0 : ¬ (k.1 - t = 0) := by omega
        have hkm : k.1 - t ≤ m := by omega
        cases dir <;> simp [hs0, hsm, hk0, hkm]
      · intro hA
        have hws := congrFun (hsubx ⟨0, by omega⟩) 0
        have hidx : (⟨t + 0, by omega⟩ : Fin (n + 1)) = ⟨A - 1, Nat.lt_succ_of_le hA⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at hws
        simp only [Pi.add_apply] at hws
        rw [hws, hwk_eq, patOrient_coord0, patOrient_coord0]
        have hk0 : ¬ (k.1 - t = 0) := by omega
        have hkm : k.1 - t ≤ m := by omega
        cases dir <;> simp [hk0, hkm]
      · intro hB
        have hws := congrFun (hsubx ⟨m + 1, by omega⟩) 0
        have hidx : (⟨t + (m + 1), by omega⟩ : Fin (n + 1)) = ⟨B + 1, Nat.lt_succ_of_le hB⟩ :=
          Fin.ext (by change t + (m + 1) = B + 1; omega)
        rw [hidx] at hws
        simp only [Pi.add_apply] at hws
        rw [hws, hwk_eq, patOrient_coord0, patOrient_coord0]
        have hm1m : ¬ (m + 1 ≤ m) := by omega
        have hm12m : m + 1 ≤ 2 * m := by omega
        have hk0 : ¬ (k.1 - t = 0) := by omega
        have hkm : k.1 - t ≤ m := by omega
        cases dir <;> simp [hm1m, hm12m, hk0, hkm]
  set sh₁ : Bool := decide (t₁ + m₁ < k.1) with hsh₁_def
  set A₁ : ℕ := if sh₁ then t₁ + m₁ + 1 else t₁ + 1 with hA₁_def
  set B₁ : ℕ := if sh₁ then t₁ + 2 * m₁ else t₁ + m₁ with hB₁_def
  set sh₂ : Bool := decide (t₂ + m₂ < k.1) with hsh₂_def
  set A₂ : ℕ := if sh₂ then t₂ + m₂ + 1 else t₂ + 1 with hA₂_def
  set B₂ : ℕ := if sh₂ then t₂ + 2 * m₂ else t₂ + m₂ with hB₂_def
  obtain ⟨hA₁_pos, hA₁_le, hk_le_B₁, hB₁_le, hconst₁, hjumpL₁, hjumpR₁⟩ :=
    hplat m₁ t₁ dir₁ ht₁ hm₁_ge x₁ hsub₁ hk₁_lo hk₁_hi sh₁ A₁ B₁ hsh₁_def hA₁_def hB₁_def
  obtain ⟨hA₂_pos, hA₂_le, hk_le_B₂, hB₂_le, hconst₂, hjumpL₂, hjumpR₂⟩ :=
    hplat m₂ t₂ dir₂ ht₂ hm₂_ge x₂ hsub₂ hk₂_lo hk₂_hi sh₂ A₂ B₂ hsh₂_def hA₂_def hB₂_def
  have hA_eq : A₁ = A₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hjumpL₂ (by omega) (hconst₁ (A₂ - 1) (by omega) (by omega) (by omega))
    · exact hjumpL₁ (by omega) (hconst₂ (A₁ - 1) (by omega) (by omega) (by omega))
  have hB_eq : B₁ = B₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hjumpR₁ (by omega) (hconst₂ (B₁ + 1) (by omega) (by omega) (by omega))
    · exact hjumpR₂ (by omega) (hconst₁ (B₂ + 1) (by omega) (by omega) (by omega))
  -- Step 3: Deduce `m₁ = m₂`, `dir₁ = dir₂`, `sh₁ = sh₂`, `t₁ = t₂`, `x₁ = x₂`!
  have hlen₁ : B₁ + 1 - A₁ = m₁ := by rw [hA₁_def, hB₁_def]; cases sh₁ <;> dsimp <;> omega
  have hlen₂ : B₂ + 1 - A₂ = m₂ := by rw [hA₂_def, hB₂_def]; cases sh₂ <;> dsimp <;> omega
  have hm_eq : m₁ = m₂ := by rw [← hlen₁, ← hlen₂, hA_eq, hB_eq]
  subst hm_eq
  -- Compare `z_0`-jump `w A₁ 0 - w (A₁ - 1) 0` (`+1` iff `dir = true`, `-1` iff `dir = false`)
  have hjump_sign : ∀ (t : ℕ) (dir : Bool) (ht : t + (2 * m₁ + 1) ≤ n) (x : Fin d → ℤ)
      (hsubx : ∀ r : Fin (2 * m₁ + 1 + 1), w ⟨t + r.1, by omega⟩ = x + patOrient d m₁ dir r)
      (sh : Bool) (A : ℕ) (hA_def : A = if sh then t + m₁ + 1 else t + 1)
      (hA : A ≤ n) (hAm1 : A - 1 ≤ n),
        w ⟨A, Nat.lt_succ_of_le hA⟩ 0 - w ⟨A - 1, Nat.lt_succ_of_le hAm1⟩ 0 =
          if dir then 1 else -1 := by
    intro t dir ht x hsubx sh A hA_def hA hAm1
    cases sh
    · have h1 := congrFun (hsubx ⟨1, by omega⟩) 0
      have h0 := congrFun (hsubx ⟨0, by omega⟩) 0
      have hidx1 : (⟨t + 1, by omega⟩ : Fin (n + 1)) = ⟨A, Nat.lt_succ_of_le hA⟩ :=
        Fin.ext (by simp [hA_def])
      have hidx0 : (⟨t + 0, by omega⟩ : Fin (n + 1)) = ⟨A - 1, Nat.lt_succ_of_le hAm1⟩ :=
        Fin.ext (by simp [hA_def])
      rw [hidx1] at h1; rw [hidx0] at h0
      simp only [Pi.add_apply] at h1 h0
      rw [h1, h0, patOrient_coord0, patOrient_coord0]
      have hm1 : 1 ≤ m₁ := by omega
      cases dir <;> simp [hm1]
    · have h1 := congrFun (hsubx ⟨m₁ + 1, by omega⟩) 0
      have h0 := congrFun (hsubx ⟨m₁, by omega⟩) 0
      have hidx1 : (⟨t + (m₁ + 1), by omega⟩ : Fin (n + 1)) = ⟨A, Nat.lt_succ_of_le hA⟩ :=
        Fin.ext (by simp [hA_def]; omega)
      have hidx0 : (⟨t + m₁, by omega⟩ : Fin (n + 1)) = ⟨A - 1, Nat.lt_succ_of_le hAm1⟩ :=
        Fin.ext (by simp [hA_def])
      rw [hidx1] at h1; rw [hidx0] at h0
      simp only [Pi.add_apply] at h1 h0
      rw [h1, h0, patOrient_coord0, patOrient_coord0]
      have hnotm : ¬ (m₁ + 1 ≤ m₁) := by omega
      have hle2m : m₁ + 1 ≤ 2 * m₁ := by omega
      have hmne0 : ¬ (m₁ = 0) := by omega
      cases dir <;> simp [hnotm, hle2m, hmne0]
  have hs₁ := hjump_sign t₁ dir₁ ht₁ x₁ hsub₁ sh₁ A₁ hA₁_def (by omega) (by omega)
  have hs₂ := hjump_sign t₂ dir₂ ht₂ x₂ hsub₂ sh₂ A₂ hA₂_def (by omega) (by omega)
  have hA_fin : (⟨A₁, by omega⟩ : Fin (n + 1)) = ⟨A₂, by omega⟩ := Fin.ext hA_eq
  have hAm1_fin : (⟨A₁ - 1, by omega⟩ : Fin (n + 1)) = ⟨A₂ - 1, by omega⟩ :=
    Fin.ext (congrArg (· - 1) hA_eq)
  rw [hA_fin, hAm1_fin] at hs₁
  have hdir_eq : dir₁ = dir₂ := by
    have := hs₁.symm.trans hs₂
    cases dir₁ <;> cases dir₂ <;> simp at this ⊢
  subst hdir_eq
  -- Compare tail difference `tailCoord (w B₁ - w A₁)`: `+ grayCode (m₁ - 1)` if `sh = false`, `- grayCode (m₁ - 1)` if `sh = true`
  have htail_diff : ∀ (t : ℕ) (ht : t + (2 * m₁ + 1) ≤ n) (x : Fin d → ℤ)
      (hsubx : ∀ r : Fin (2 * m₁ + 1 + 1), w ⟨t + r.1, by omega⟩ = x + patOrient d m₁ dir₁ r)
      (sh : Bool) (A B : ℕ)
      (hA_def : A = if sh then t + m₁ + 1 else t + 1)
      (hB_def : B = if sh then t + 2 * m₁ else t + m₁)
      (hA : A ≤ n) (hB : B ≤ n),
        tailCoord (w ⟨B, Nat.lt_succ_of_le hB⟩ - w ⟨A, Nat.lt_succ_of_le hA⟩) =
          if sh then -grayCode (d - 1) (m₁ - 1) else grayCode (d - 1) (m₁ - 1) := by
    intro t ht x hsubx sh A B hA_def hB_def hA hB
    have hm_ne0 : ¬ (m₁ = 0) := by omega
    cases sh
    · have hB_val := hsubx ⟨m₁, by omega⟩
      have hA_val := hsubx ⟨1, by omega⟩
      have hiB : (⟨t + m₁, by omega⟩ : Fin (n + 1)) = ⟨B, Nat.lt_succ_of_le hB⟩ :=
        Fin.ext (by simp [hB_def])
      have hiA : (⟨t + 1, by omega⟩ : Fin (n + 1)) = ⟨A, Nat.lt_succ_of_le hA⟩ :=
        Fin.ext (by simp [hA_def])
      rw [hiB] at hB_val; rw [hiA] at hA_val
      rw [hB_val, hA_val]
      ext j
      cases dir₁
      · have h1 : ¬ (2 * m₁ + 1 - m₁ = 0) := by omega
        have h2 : ¬ (2 * m₁ + 1 - m₁ ≤ m₁) := by omega
        have h3 : 2 * m₁ + 1 - m₁ ≤ 2 * m₁ := by omega
        have hsub1 : 2 * m₁ - (2 * m₁ + 1 - m₁) = m₁ - 1 := by omega
        have h2m0 : ¬ (2 * m₁ = 0) := by omega
        have h2mm : ¬ (2 * m₁ ≤ m₁) := by omega
        simp [tailCoord, patOrient, patWalk, h1, h2, h3, hsub1, h2m0, h2mm,
          grayCode_zero, consCoord]
      · have hm1 : 1 ≤ m₁ := by omega
        simp [tailCoord, patOrient, patWalk, hm_ne0, hm1, grayCode_zero, consCoord]
    · have hB_val := hsubx ⟨2 * m₁, by omega⟩
      have hA_val := hsubx ⟨m₁ + 1, by omega⟩
      have hiB : (⟨t + 2 * m₁, by omega⟩ : Fin (n + 1)) = ⟨B, Nat.lt_succ_of_le hB⟩ :=
        Fin.ext (by simp [hB_def])
      have hiA : (⟨t + (m₁ + 1), by omega⟩ : Fin (n + 1)) = ⟨A, Nat.lt_succ_of_le hA⟩ :=
        Fin.ext (by simp [hA_def]; omega)
      rw [hiB] at hB_val; rw [hiA] at hA_val
      rw [hB_val, hA_val]
      ext j
      cases dir₁
      · have h1 : 2 * m₁ + 1 - 2 * m₁ = 1 := by omega
        have hm1 : 1 ≤ m₁ := by omega
        have h2msub : 2 * m₁ + 1 - (m₁ + 1) = m₁ := by omega
        simp [tailCoord, patOrient, patWalk, h1, hm1, h2msub, hm_ne0, grayCode_zero, consCoord]
      · have h1 : ¬ (2 * m₁ = 0) := by omega
        have h2 : ¬ (2 * m₁ ≤ m₁) := by omega
        have h4 : ¬ (m₁ + 1 ≤ m₁) := by omega
        have h5 : m₁ + 1 ≤ 2 * m₁ := by omega
        have hsub : 2 * m₁ - (m₁ + 1) = m₁ - 1 := by omega
        simp [tailCoord, patOrient, patWalk, h1, h2, h4, h5, hsub, grayCode_zero, consCoord]
  have hd₁ := htail_diff t₁ ht₁ x₁ hsub₁ sh₁ A₁ B₁ hA₁_def hB₁_def (by omega) (by omega)
  have hd₂ := htail_diff t₂ ht₂ x₂ hsub₂ sh₂ A₂ B₂ hA₂_def hB₂_def (by omega) (by omega)
  have hB_fin : (⟨B₁, by omega⟩ : Fin (n + 1)) = ⟨B₂, by omega⟩ := Fin.ext hB_eq
  rw [hB_fin, hA_fin] at hd₁
  have hsh_eq : sh₁ = sh₂ := by
    by_contra hne
    have hgm_ne0 : grayCode (d - 1) (m₁ - 1) ≠ 0 := by
      rw [← grayCode_zero (d - 1)]
      intro hEq
      have hm_lt : m₁ - 1 < 2 ^ (d - 1) := by
        rcases hm₁ with rfl | rfl
        · unfold mU; have := Nat.two_pow_pos (d - 1); omega
        · unfold mV; have := Nat.two_pow_pos (d - 1); omega
      have := grayCode_inj hm_lt (Nat.two_pow_pos (d - 1)) hEq
      omega
    have hzero : grayCode (d - 1) (m₁ - 1) = 0 := by
      have heq := hd₁.symm.trans hd₂
      ext j
      have hj := congrFun heq j
      by_cases h1 : sh₁ = true <;> by_cases h2 : sh₂ = true
      · exfalso; exact hne (h1.trans h2.symm)
      · simp only [if_pos h1, if_neg h2, Pi.neg_apply, Pi.zero_apply] at hj ⊢
        omega
      · simp only [if_neg h1, if_pos h2, Pi.neg_apply, Pi.zero_apply] at hj ⊢
        omega
      · rw [Bool.not_eq_true] at h1 h2
        exfalso; exact hne (h1.trans h2.symm)
    exact hgm_ne0 hzero
  have ht_eq : t₁ = t₂ := by
    have hEqA : (if sh₁ then t₁ + m₁ + 1 else t₁ + 1) = (if sh₂ then t₂ + m₁ + 1 else t₂ + 1) := by
      rw [← hA₁_def, ← hA₂_def, hA_eq]
    rw [hsh_eq] at hEqA
    by_cases hsh2 : sh₂ = true
    · simp [hsh2] at hEqA; omega
    · simp [hsh2] at hEqA; omega
  subst ht_eq
  have hx_eq : x₁ = x₂ := by
    have h10 := hsub₁ ⟨0, by omega⟩
    have h20 := hsub₂ ⟨0, by omega⟩
    rw [h10] at h20
    ext i
    have hi := congrFun h20 i
    simp only [Pi.add_apply] at hi
    omega
  exact ⟨rfl, rfl, rfl, hx_eq⟩

/-! ### Finite Occurrence Sets `tauU` and `tauV`, `(S1)` Cardinality Bound, and `(S2)` Reversible Switching -/

def tauSet (d m : ℕ) [NeZero d] {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) : Set (Fin d → ℤ) :=
  {x | ∃ t dir, isOccAt d m w x t dir}

def tauUSet (d : ℕ) [NeZero d] {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) : Set (Fin d → ℤ) :=
  tauSet d (mU d) w

def tauVSet (d : ℕ) [NeZero d] {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) : Set (Fin d → ℤ) :=
  tauSet d (mV d) w

noncomputable def occTime {d m n : ℕ} [NeZero d] {w : Fin (n + 1) → Fin d → ℤ}
    {x : Fin d → ℤ} (hx : x ∈ tauSet d m w) : ℕ :=
  Exists.choose hx

noncomputable def occDir {d m n : ℕ} [NeZero d] {w : Fin (n + 1) → Fin d → ℤ}
    {x : Fin d → ℤ} (hx : x ∈ tauSet d m w) : Bool :=
  Exists.choose (Exists.choose_spec hx)

lemma occ_spec {d m n : ℕ} [NeZero d] {w : Fin (n + 1) → Fin d → ℤ}
    {x : Fin d → ℤ} (hx : x ∈ tauSet d m w) :
    isOccAt d m w x (occTime hx) (occDir hx) :=
  Exists.choose_spec (Exists.choose_spec hx)

lemma finite_and_ncard_tauSet_le {d m n : ℕ} (hd : 3 ≤ d) [NeZero d]
    (hm : m = mU d ∨ m = mV d) {w : Fin (n + 1) → Fin d → ℤ} (hw : w ∈ saw d n) :
    (tauSet d m w).Finite ∧ (tauSet d m w).ncard ≤ n := by
  classical
  have hm1 : 1 ≤ m := by
    rcases hm with rfl | rfl
    · have := three_le_mU hd; omega
    · exact Nat.two_pow_pos _
  let f : (Fin d → ℤ) → Fin (n + 1) := fun x =>
    if hx : x ∈ tauSet d m w then
      ⟨occTime hx + 1, by have := (occ_spec hx).1; omega⟩
    else 0
  have hf_maps : Set.MapsTo f (tauSet d m w) {k : Fin (n + 1) | 1 ≤ k.1} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, f, dif_pos hx]
    omega
  have hf_inj : Set.InjOn f (tauSet d m w) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    simp only [f, dif_pos hx₁, dif_pos hx₂, Fin.mk.injEq] at hEq
    have ht_eq : occTime hx₁ = occTime hx₂ := by omega
    have hocc₁ := occ_spec hx₁
    have hocc₂ := occ_spec hx₂
    rcases hocc₁ with ⟨ht₁, hsub₁, hiso₁⟩
    rcases hocc₂ with ⟨ht₂, hsub₂, hiso₂⟩
    let z := w ⟨occTime hx₁ + 1, by omega⟩
    let k1 : Fin (2 * m + 1 + 1) := ⟨1, by omega⟩
    have hk1_val : k1.1 = 1 := rfl
    have hz₁ : z - x₁ ∈ patBox d := by
      have h1 := hsub₁ k1
      have hdiff : z - x₁ = patOrient d m (occDir hx₁) k1 := by
        change w ⟨occTime hx₁ + k1.1, _⟩ - x₁ = _
        rw [h1, add_sub_cancel_left]
      rw [hdiff, patOrient_mem_patBox_iff, hk1_val]
      exact ⟨le_rfl, by omega⟩
    have hz₂ : z - x₂ ∈ patBox d := by
      have h2 := hsub₂ k1
      have hidx : (⟨occTime hx₂ + k1.1, by omega⟩ : Fin (n + 1)) = ⟨occTime hx₁ + 1, by omega⟩ :=
        Fin.ext (by change occTime hx₂ + 1 = occTime hx₁ + 1; omega)
      rw [hidx] at h2
      have hdiff : z - x₂ = patOrient d m (occDir hx₂) k1 := by
        change w ⟨occTime hx₁ + 1, _⟩ - x₂ = _
        rw [h2, add_sub_cancel_left]
      rw [hdiff, patOrient_mem_patBox_iff, hk1_val]
      exact ⟨le_rfl, by omega⟩
    exact (isOccAt_disjoint_or_eq hd hw hm hm ⟨ht₁, hsub₁, hiso₁⟩ ⟨ht₂, hsub₂, hiso₂⟩
      ⟨z, hz₁, hz₂⟩).2.2.2
  have hcod_fin : ({k : Fin (n + 1) | 1 ≤ k.1}).Finite := Set.toFinite _
  have hdom_fin : (tauSet d m w).Finite :=
    (Set.toFinite (f '' tauSet d m w)).of_finite_image hf_inj
  refine ⟨hdom_fin, ?_⟩
  have hle := Set.ncard_le_ncard_of_injOn f hf_maps hf_inj hcod_fin
  have hcod_card : ({k : Fin (n + 1) | 1 ≤ k.1}).ncard ≤ n := by
    have hsub : ({k : Fin (n + 1) | 1 ≤ k.1}) ⊆ (Set.univ \ {0}) := by
      intro k hk
      exact ⟨ trivial, fun h0 => by rw [h0] at hk; simp at hk ⟩
    calc ({k : Fin (n + 1) | 1 ≤ k.1}).ncard
        ≤ (Set.univ \ ({0} : Set (Fin (n + 1)))).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = n := by
          rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ,
            Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_singleton]
          omega
  exact le_trans hle hcod_card

/-- Boundary agreement between `patOrient d (mU d) dir` and `patOrient d (mV d) dir` at the first 2 and last 2 vertices. -/
lemma patOrient_boundary_agree {d : ℕ} (hd : 3 ≤ d) (dir : Bool) :
    patOrient d (mU d) dir ⟨0, by omega⟩ =
      patOrient d (mV d) dir ⟨0, by omega⟩ ∧
    patOrient d (mU d) dir ⟨1, by have := three_le_mU hd; omega⟩ =
      patOrient d (mV d) dir ⟨1, by have := Nat.two_pow_pos (d - 1); change 1 < 2 * mV d + 2; omega⟩ ∧
    patOrient d (mU d) dir ⟨2 * mU d, by omega⟩ =
      patOrient d (mV d) dir ⟨2 * mV d, by omega⟩ ∧
    patOrient d (mU d) dir ⟨2 * mU d + 1, by omega⟩ =
      patOrient d (mV d) dir ⟨2 * mV d + 1, by omega⟩ := by
  have hmU : 3 ≤ mU d := three_le_mU hd
  have hmV : 3 ≤ mV d := by rw [mV_eq_mU_succ]; omega
  have hltU : ¬ (2 * mU d < mU d) := by omega
  have hltV : ¬ (2 * mV d < mV d) := by omega
  have hmU0 : mU d ≠ 0 := by omega
  have hmV0 : mV d ≠ 0 := by omega
  have hleU : ¬ (2 * mU d ≤ mU d) := by omega
  have hleV : ¬ (2 * mV d ≤ mV d) := by omega
  cases dir <;> refine ⟨?_, ?_, ?_, ?_⟩
  · simp [patOrient, patWalk, hltU, hltV]
  · simp [patOrient, patWalk, hmU0, hmV0, hleU, hleV]
  · have h1 : 2 * mU d + 1 - 2 * mU d = 1 := by omega
    have h2 : 1 ≤ mU d := by omega
    have h3 : 2 * mV d + 1 - 2 * mV d = 1 := by omega
    have h4 : 1 ≤ mV d := by omega
    simp [patOrient, patWalk, h1, h2, h3, h4]
  · simp [patOrient, patWalk]
  · simp [patOrient, patWalk]
  · have h1 : 1 ≤ mU d := by omega
    have h2 : 1 ≤ mV d := by omega
    simp [patOrient, patWalk, h1, h2]
  · simp [patOrient, patWalk, hmU0, hmV0, hleU, hleV]
  · simp [patOrient, patWalk, hltU, hltV]

/-- Raw `+2`-step local surgery replacing `U + x` at `(t, dir)` by `V + x`. -/
def switchUVRaw (d : ℕ) {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ)
    (x : Fin d → ℤ) (t : ℕ) (dir : Bool) (ht : t + LU d ≤ n) :
    Fin (n + 2 + 1) → Fin d → ℤ :=
  fun k =>
    if hk0 : k.1 ≤ t then w ⟨k.1, by omega⟩
    else if hk : k.1 ≤ t + LV d then
      x + patOrient d (mV d) dir ⟨k.1 - t, by unfold LV at hk; omega⟩
    else w ⟨k.1 - 2, by have := LV_eq_LU_add_two d; omega⟩

/-- Raw `-2`-step local surgery replacing `V + x` at `(t, dir)` by `U + x`. -/
def switchVURaw (d : ℕ) {n : ℕ} (w' : Fin (n + 2 + 1) → Fin d → ℤ)
    (x : Fin d → ℤ) (t : ℕ) (dir : Bool) (_ht : t + LV d ≤ n + 2) :
    Fin (n + 1) → Fin d → ℤ :=
  fun k =>
    if k.1 ≤ t then w' ⟨k.1, by omega⟩
    else if hk : k.1 ≤ t + LU d then
      x + patOrient d (mU d) dir ⟨k.1 - t, by unfold LU at hk; omega⟩
    else w' ⟨k.1 + 2, by omega⟩

lemma patOrient_mem_saw {d m : ℕ} (hd : 1 ≤ d) [NeZero d]
    (hm1 : 1 ≤ m) (hm2 : m ≤ 2 ^ (d - 1)) (dir : Bool) :
    Function.Injective (patOrient d m dir) ∧
    ∀ j : Fin (2 * m + 1), ∑ i : Fin d, |patOrient d m dir j.succ i - patOrient d m dir j.castSucc i| = 1 := by
  have hb := (patWalk_mem_bridgeSpan hd hm1 hm2).1.1
  cases dir
  · constructor
    · intro a b hab
      simp only [patOrient, Bool.false_eq_true, ↓reduceIte] at hab
      have := Fin.mk.inj (hb.2.1 hab)
      exact Fin.ext (by omega)
    · intro j
      have hdiff : ∀ i, |patOrient d m false j.succ i - patOrient d m false j.castSucc i| =
          |patWalk d m (⟨2 * m - j.1, by omega⟩ : Fin (2 * m + 1)).succ i -
           patWalk d m (⟨2 * m - j.1, by omega⟩ : Fin (2 * m + 1)).castSucc i| := by
        intro i
        simp only [patOrient, Bool.false_eq_true, ↓reduceIte]
        have h1 : (⟨2 * m + 1 - j.succ.1, by omega⟩ : Fin (2 * m + 2)) =
            (⟨2 * m - j.1, by omega⟩ : Fin (2 * m + 1)).castSucc :=
          Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
        have h2 : (⟨2 * m + 1 - j.castSucc.1, by omega⟩ : Fin (2 * m + 2)) =
            (⟨2 * m - j.1, by omega⟩ : Fin (2 * m + 1)).succ :=
          Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
        rw [h1, h2, abs_sub_comm]
      simp_rw [hdiff]
      exact hb.2.2 ⟨2 * m - j.1, by omega⟩
  · exact ⟨hb.2.1, hb.2.2⟩

lemma switchUVRaw_mem_saw_and_occ {d n : ℕ} (hd : 3 ≤ d) [NeZero d]
    {w : Fin (n + 1) → Fin d → ℤ} (hw : w ∈ saw d n)
    {x : Fin d → ℤ} {t : ℕ} {dir : Bool} (hocc : isOccAt d (mU d) w x t dir) :
    ∃ ht : t + LU d ≤ n,
      let w' := switchUVRaw d w x t dir ht
      w' ∈ saw d (n + 2) ∧
      isOccAt d (mV d) w' x t dir ∧
      switchVURaw d w' x t dir (by rw [LV_eq_LU_add_two]; omega) = w := by
  rcases hocc with ⟨ht_raw, hsub, hiso⟩
  have ht : t + LU d ≤ n := ht_raw
  refine ⟨ht, ?_⟩
  intro w'
  have hmU1 : 1 ≤ mU d := by have := three_le_mU hd; omega
  have hmU2 : mU d ≤ 2 ^ (d - 1) := Nat.sub_le _ _
  have hmV1 : 1 ≤ mV d := Nat.two_pow_pos _
  have hmV2 : mV d ≤ 2 ^ (d - 1) := le_rfl
  obtain ⟨hV_inj, hV_step⟩ := patOrient_mem_saw (by omega) hmV1 hmV2 dir
  obtain ⟨hb0, hb1, hb_pen, hb_last⟩ := patOrient_boundary_agree hd dir
  have hLV : LV d = LU d + 2 := LV_eq_LU_add_two d
  have hLU_def : LU d = 2 * mU d + 1 := rfl
  have hLV_def : LV d = 2 * mV d + 1 := rfl
  -- Endpoint matching: at `k = t` and `k = t + LV d`, both formulas in `w'` agree!
  have hw'_at_sub : ∀ r : Fin (2 * mV d + 1 + 1),
      w' ⟨t + r.1, by omega⟩ = x + patOrient d (mV d) dir r := by
    intro r
    rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
    · have hreq : r = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr0
      have hle : t + r.1 ≤ t := by omega
      simp only [w', switchUVRaw, dif_pos hle]
      have hidx : (⟨t + r.1, by omega⟩ : Fin (n + 1)) =
          ⟨t + (⟨0, Nat.zero_lt_succ _⟩ : Fin (2 * mU d + 2)).1, by omega⟩ :=
        Fin.ext (by change t + r.1 = t + 0; omega)
      rw [hidx, hsub ⟨0, Nat.zero_lt_succ _⟩]
      exact congrArg (x + ·) (hb0.trans (congrArg (patOrient d (mV d) dir) hreq.symm))
    · have hnot : ¬ (t + r.1 ≤ t) := by omega
      have hle : t + r.1 ≤ t + LV d := by omega
      simp only [w', switchUVRaw, dif_neg hnot, dif_pos hle]
      exact congrArg (x + ·) (congrArg (patOrient d (mV d) dir) (Fin.ext (by dsimp; omega)))
  have hw'_mem_saw : w' ∈ saw d (n + 2) := by
    refine ⟨?_, ?_, ?_⟩
    · -- `w' 0 = 0`
      simp only [w', switchUVRaw, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
      exact hw.1
    · -- `Function.Injective w'`
      intro a b hab
      have hin_box : ∀ s : Fin (n + 3), (t + 1 ≤ s.1 ∧ s.1 ≤ t + 2 * mV d) ↔ (w' s - x ∈ patBox d) := by
        intro s
        by_cases h1 : s.1 ≤ t
        · simp only [w', switchUVRaw, dif_pos h1]
          constructor
          · intro ⟨hlo, _⟩; omega
          · intro hbox
            have ⟨hlo, _⟩ := hiso ⟨s.1, by omega⟩ hbox
            dsimp at hlo; omega
        · by_cases h2 : s.1 ≤ t + LV d
          · have hws := hw'_at_sub ⟨s.1 - t, by omega⟩
            have hidx : (⟨t + (s.1 - t), by omega⟩ : Fin (n + 3)) = s := Fin.ext (by dsimp; omega)
            rw [hidx] at hws
            rw [hws, add_sub_cancel_left, patOrient_mem_patBox_iff]
            dsimp; omega
          · simp only [w', switchUVRaw, dif_neg h1, dif_neg h2]
            constructor
            · intro ⟨_, hhi⟩; omega
            · intro hbox
              have ⟨_, hhi⟩ := hiso ⟨s.1 - 2, by omega⟩ hbox
              dsimp at hhi; omega
      by_cases ha_in : t + 1 ≤ a.1 ∧ a.1 ≤ t + 2 * mV d
      · have hb_in : t + 1 ≤ b.1 ∧ b.1 ≤ t + 2 * mV d := by
          rw [hin_box, ← hab, ← hin_box]; exact ha_in
        have ha_val := hw'_at_sub ⟨a.1 - t, by omega⟩
        have hb_val := hw'_at_sub ⟨b.1 - t, by omega⟩
        have hia : (⟨t + (a.1 - t), by omega⟩ : Fin (n + 3)) = a := Fin.ext (by dsimp; omega)
        have hib : (⟨t + (b.1 - t), by omega⟩ : Fin (n + 3)) = b := Fin.ext (by dsimp; omega)
        rw [hia] at ha_val; rw [hib] at hb_val
        rw [ha_val, hb_val] at hab
        have hpEq : patOrient d (mV d) dir ⟨a.1 - t, by omega⟩ =
            patOrient d (mV d) dir ⟨b.1 - t, by omega⟩ := by
          ext i; have hi := congrFun hab i; simp only [Pi.add_apply] at hi; omega
        have := Fin.mk.inj (hV_inj hpEq)
        exact Fin.ext (by omega)
      · have hb_out : ¬ (t + 1 ≤ b.1 ∧ b.1 ≤ t + 2 * mV d) := by
          rw [hin_box, ← hab, ← hin_box]; exact ha_in
        let toW (s : Fin (n + 3)) (_hout : ¬ (t + 1 ≤ s.1 ∧ s.1 ≤ t + 2 * mV d)) : Fin (n + 1) :=
          if hs : s.1 ≤ t then ⟨s.1, by omega⟩ else ⟨s.1 - 2, by omega⟩
        have htoW_eq : ∀ s (hout : ¬ (t + 1 ≤ s.1 ∧ s.1 ≤ t + 2 * mV d)),
            w' s = w (toW s hout) := by
          intro s hout
          by_cases hs1 : s.1 ≤ t
          · simp only [w', switchUVRaw, dif_pos hs1, toW]
          · by_cases hs2 : s.1 ≤ t + LV d
            · have hseq : s.1 = t + LV d := by omega
              simp only [w', switchUVRaw, dif_neg hs1, dif_pos hs2, toW]
              have hsub_eq : s.1 - t = 2 * mV d + 1 := by omega
              have h1 : (⟨s.1 - t, by omega⟩ : Fin (2 * mV d + 2)) =
                  ⟨2 * mV d + 1, by omega⟩ := Fin.ext hsub_eq
              have h2 : (⟨s.1 - 2, by omega⟩ : Fin (n + 1)) =
                  ⟨t + (2 * mU d + 1), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [h1, h2, hsub ⟨2 * mU d + 1, by omega⟩, hb_last]
            · simp only [w', switchUVRaw, dif_neg hs1, dif_neg hs2, toW]
        rw [htoW_eq a ha_in, htoW_eq b hb_out] at hab
        have hw_inj := hw.2.1 hab
        by_cases h1 : a.1 ≤ t <;> by_cases h2 : b.1 ≤ t
        · simp only [toW, dif_pos h1, dif_pos h2, Fin.mk.injEq] at hw_inj
          exact Fin.ext hw_inj
        · simp only [toW, dif_pos h1, dif_neg h2, Fin.mk.injEq] at hw_inj
          omega
        · simp only [toW, dif_neg h1, dif_pos h2, Fin.mk.injEq] at hw_inj
          omega
        · simp only [toW, dif_neg h1, dif_neg h2, Fin.mk.injEq] at hw_inj
          exact Fin.ext (by omega)
    · -- Unit `ℓ¹`-steps
      intro j
      by_cases hj1 : j.1 + 1 ≤ t
      · have hs : j.succ.1 ≤ t := by rw [Fin.val_succ]; omega
        have hc : j.castSucc.1 ≤ t := by rw [Fin.val_castSucc]; omega
        have hdiff : ∀ i, w' j.succ i - w' j.castSucc i =
            w (⟨j.1, by omega⟩ : Fin n).succ i - w (⟨j.1, by omega⟩ : Fin n).castSucc i := by
          intro i
          simp only [w', switchUVRaw, dif_pos hs, dif_pos hc]
          rfl
        simp_rw [hdiff]
        exact hw.2.2 ⟨j.1, by omega⟩
      · by_cases hj2 : j.1 < t + LV d
        · have hs_val := hw'_at_sub ⟨j.1 + 1 - t, by omega⟩
          have hc_val := hw'_at_sub ⟨j.1 - t, by omega⟩
          have his : (⟨t + (j.1 + 1 - t), by omega⟩ : Fin (n + 3)) = j.succ :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          have hic : (⟨t + (j.1 - t), by omega⟩ : Fin (n + 3)) = j.castSucc :=
            Fin.ext (by simp only [Fin.val_castSucc]; omega)
          rw [his] at hs_val; rw [hic] at hc_val
          have hdiff : ∀ i, w' j.succ i - w' j.castSucc i =
              patOrient d (mV d) dir (⟨j.1 - t, by omega⟩ : Fin (2 * mV d + 1)).succ i -
              patOrient d (mV d) dir (⟨j.1 - t, by omega⟩ : Fin (2 * mV d + 1)).castSucc i := by
            intro i
            rw [hs_val, hc_val]
            simp only [Pi.add_apply]
            have h1 : (⟨j.1 + 1 - t, by omega⟩ : Fin (2 * mV d + 2)) =
                (⟨j.1 - t, by omega⟩ : Fin (2 * mV d + 1)).succ :=
              Fin.ext (by simp only [Fin.val_succ]; omega)
            have h2 : (⟨j.1 - t, by omega⟩ : Fin (2 * mV d + 2)) =
                (⟨j.1 - t, by omega⟩ : Fin (2 * mV d + 1)).castSucc := Fin.ext rfl
            rw [h1, h2]; ring
          simp_rw [hdiff]
          exact hV_step ⟨j.1 - t, by omega⟩
        · -- `j.1 ≥ t + LV d`
          have hs1 : ¬ (j.succ.1 ≤ t) := by rw [Fin.val_succ]; omega
          have hs2 : ¬ (j.succ.1 ≤ t + LV d) := by rw [Fin.val_succ]; omega
          have hdiff : ∀ i, w' j.succ i - w' j.castSucc i =
              w (⟨j.1 - 2, by omega⟩ : Fin n).succ i -
              w (⟨j.1 - 2, by omega⟩ : Fin n).castSucc i := by
            intro i
            have hws : w' j.succ = w ⟨j.succ.1 - 2, by omega⟩ := by
              simp only [w', switchUVRaw, dif_neg hs1, dif_neg hs2]
            have hwc : w' j.castSucc = w ⟨j.castSucc.1 - 2, by omega⟩ := by
              by_cases hjeq : j.1 = t + LV d
              · have hc1 : ¬ (j.castSucc.1 ≤ t) := by rw [Fin.val_castSucc]; omega
                have hc2 : j.castSucc.1 ≤ t + LV d := by rw [Fin.val_castSucc]; omega
                simp only [w', switchUVRaw, dif_neg hc1, dif_pos hc2]
                have h1 : (⟨j.castSucc.1 - t, by omega⟩ : Fin (2 * mV d + 2)) =
                    ⟨2 * mV d + 1, by omega⟩ :=
                  Fin.ext (by simp only [Fin.val_castSucc]; omega)
                have h2 : (⟨j.castSucc.1 - 2, by omega⟩ : Fin (n + 1)) =
                    ⟨t + (2 * mU d + 1), by omega⟩ :=
                  Fin.ext (by simp only [Fin.val_castSucc]; omega)
                rw [h1, h2, hsub ⟨2 * mU d + 1, by omega⟩, hb_last]
              · have hc1 : ¬ (j.castSucc.1 ≤ t) := by rw [Fin.val_castSucc]; omega
                have hc2 : ¬ (j.castSucc.1 ≤ t + LV d) := by rw [Fin.val_castSucc]; omega
                simp only [w', switchUVRaw, dif_neg hc1, dif_neg hc2]
            rw [hws, hwc]
            have h1 : (⟨j.succ.1 - 2, by omega⟩ : Fin (n + 1)) =
                (⟨j.1 - 2, by omega⟩ : Fin n).succ :=
              Fin.ext (by simp only [Fin.val_succ]; omega)
            have h2 : (⟨j.castSucc.1 - 2, by omega⟩ : Fin (n + 1)) =
                (⟨j.1 - 2, by omega⟩ : Fin n).castSucc :=
              Fin.ext (by simp only [Fin.val_castSucc])
            rw [h1, h2]
          simp_rw [hdiff]
          exact hw.2.2 ⟨j.1 - 2, by omega⟩
  have hw'_occ : isOccAt d (mV d) w' x t dir :=
    isOccAt_mV_of_subwalk hw'_mem_saw x t dir (by omega) hw'_at_sub
  refine ⟨hw'_mem_saw, hw'_occ, ?_⟩
  -- Left inverse: `switchVURaw d w' x t dir _ = w`
  ext k i
  by_cases hk1 : k.1 ≤ t
  · simp only [switchVURaw, if_pos hk1, w', switchUVRaw, dif_pos hk1]
  · by_cases hk2 : k.1 ≤ t + LU d
    · simp only [switchVURaw, if_neg hk1, dif_pos hk2]
      have hws := hsub ⟨k.1 - t, by omega⟩
      have hidx : (⟨t + (k.1 - t), by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; omega)
      rw [hidx] at hws
      rw [hws]
    · have hk'_not1 : ¬ (k.1 + 2 ≤ t) := by omega
      have hk'_not2 : ¬ (k.1 + 2 ≤ t + LV d) := by omega
      simp only [switchVURaw, if_neg hk1, dif_neg hk2, w', switchUVRaw,
        dif_neg hk'_not1, dif_neg hk'_not2]
      exact congrFun (congrArg w (Fin.ext (by dsimp; omega))) i

lemma switchVURaw_mem_saw_and_occ {d n : ℕ} (hd : 3 ≤ d) [NeZero d]
    {w' : Fin (n + 2 + 1) → Fin d → ℤ} (hw' : w' ∈ saw d (n + 2))
    {x : Fin d → ℤ} {t : ℕ} {dir : Bool} (hocc' : isOccAt d (mV d) w' x t dir) :
    ∃ ht' : t + LV d ≤ n + 2,
      let w := switchVURaw d w' x t dir ht'
      w ∈ saw d n ∧
      isOccAt d (mU d) w x t dir ∧
      ∀ (ht : t + LU d ≤ n), switchUVRaw d w x t dir ht = w' := by
  rcases hocc' with ⟨ht'_raw, hsub', hiso'⟩
  have ht' : t + LV d ≤ n + 2 := ht'_raw
  have hLV : LV d = LU d + 2 := LV_eq_LU_add_two d
  have hLU_def : LU d = 2 * mU d + 1 := rfl
  have hLV_def : LV d = 2 * mV d + 1 := rfl
  refine ⟨ht', ?_⟩
  intro w
  have hmU1 : 1 ≤ mU d := by have := three_le_mU hd; omega
  have hmU2 : mU d ≤ 2 ^ (d - 1) := Nat.sub_le _ _
  have hmV1 : 1 ≤ mV d := Nat.two_pow_pos _
  obtain ⟨hU_inj, hU_step⟩ := patOrient_mem_saw (by omega) hmU1 hmU2 dir
  obtain ⟨hb0, hb1, hb_pen, hb_last⟩ := patOrient_boundary_agree hd dir
  have hw_at_sub : ∀ r : Fin (2 * mU d + 1 + 1),
      w ⟨t + r.1, by omega⟩ = x + patOrient d (mU d) dir r := by
    intro r
    rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
    · have hreq : r = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr0
      have hle : t + r.1 ≤ t := by omega
      simp only [w, switchVURaw, if_pos hle]
      have hidx : (⟨t + r.1, by omega⟩ : Fin (n + 3)) =
          ⟨t + (⟨0, Nat.zero_lt_succ _⟩ : Fin (2 * mV d + 2)).1, by omega⟩ :=
        Fin.ext (by change t + r.1 = t + 0; omega)
      rw [hidx, hsub' ⟨0, Nat.zero_lt_succ _⟩]
      exact congrArg (x + ·) (hb0.symm.trans (congrArg (patOrient d (mU d) dir) hreq.symm))
    · have hnot : ¬ (t + r.1 ≤ t) := by omega
      have hle : t + r.1 ≤ t + LU d := by omega
      simp only [w, switchVURaw, if_neg hnot, dif_pos hle]
      exact congrArg (x + ·) (congrArg (patOrient d (mU d) dir) (Fin.ext (by dsimp; omega)))
  have hw_iso : ∀ s : Fin (n + 1), w s - x ∈ patBox d → t + 1 ≤ s.1 ∧ s.1 ≤ t + 2 * mU d := by
    intro s hbox
    by_cases hs1 : s.1 ≤ t
    · simp only [w, switchVURaw, if_pos hs1] at hbox
      have ⟨hlo, _⟩ := hiso' ⟨s.1, by omega⟩ hbox
      dsimp at hlo; omega
    · by_cases hs2 : s.1 ≤ t + LU d
      · have hws := hw_at_sub ⟨s.1 - t, by omega⟩
        have hidx : (⟨t + (s.1 - t), by omega⟩ : Fin (n + 1)) = s := Fin.ext (by dsimp; omega)
        rw [hidx] at hws
        rw [hws, add_sub_cancel_left, patOrient_mem_patBox_iff] at hbox
        dsimp at hbox; omega
      · simp only [w, switchVURaw, if_neg hs1, dif_neg hs2] at hbox
        have ⟨_, hhi⟩ := hiso' ⟨s.1 + 2, by omega⟩ hbox
        dsimp at hhi; omega
  have hw_occ : isOccAt d (mU d) w x t dir := ⟨by omega, hw_at_sub, hw_iso⟩
  have hw_mem_saw : w ∈ saw d n := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [w, switchVURaw, Fin.val_zero, Nat.zero_le, ↓reduceIte]
      exact hw'.1
    · intro a b hab
      have hin_box : ∀ s : Fin (n + 1), (t + 1 ≤ s.1 ∧ s.1 ≤ t + 2 * mU d) ↔ (w s - x ∈ patBox d) := by
        intro s
        refine ⟨fun ⟨hlo, hhi⟩ => ?_, hw_iso s⟩
        have hws := hw_at_sub ⟨s.1 - t, by omega⟩
        have hidx : (⟨t + (s.1 - t), by omega⟩ : Fin (n + 1)) = s := Fin.ext (by dsimp; omega)
        rw [hidx] at hws
        rw [hws, add_sub_cancel_left, patOrient_mem_patBox_iff]
        dsimp; omega
      by_cases ha_in : t + 1 ≤ a.1 ∧ a.1 ≤ t + 2 * mU d
      · have hb_in : t + 1 ≤ b.1 ∧ b.1 ≤ t + 2 * mU d := by
          rw [hin_box, ← hab, ← hin_box]; exact ha_in
        have ha_val := hw_at_sub ⟨a.1 - t, by omega⟩
        have hb_val := hw_at_sub ⟨b.1 - t, by omega⟩
        have hia : (⟨t + (a.1 - t), by omega⟩ : Fin (n + 1)) = a := Fin.ext (by dsimp; omega)
        have hib : (⟨t + (b.1 - t), by omega⟩ : Fin (n + 1)) = b := Fin.ext (by dsimp; omega)
        rw [hia] at ha_val; rw [hib] at hb_val
        rw [ha_val, hb_val] at hab
        have hpEq : patOrient d (mU d) dir ⟨a.1 - t, by omega⟩ =
            patOrient d (mU d) dir ⟨b.1 - t, by omega⟩ := by
          ext i; have hi := congrFun hab i; simp only [Pi.add_apply] at hi; omega
        have := Fin.mk.inj (hU_inj hpEq)
        exact Fin.ext (by omega)
      · have hb_out : ¬ (t + 1 ≤ b.1 ∧ b.1 ≤ t + 2 * mU d) := by
          rw [hin_box, ← hab, ← hin_box]; exact ha_in
        let toW' (s : Fin (n + 1)) (_hout : ¬ (t + 1 ≤ s.1 ∧ s.1 ≤ t + 2 * mU d)) : Fin (n + 3) :=
          if s.1 ≤ t then ⟨s.1, by omega⟩ else ⟨s.1 + 2, by omega⟩
        have htoW'_eq : ∀ s (hout : ¬ (t + 1 ≤ s.1 ∧ s.1 ≤ t + 2 * mU d)),
            w s = w' (toW' s hout) := by
          intro s hout
          by_cases hs1 : s.1 ≤ t
          · simp only [w, switchVURaw, if_pos hs1, toW']
          · by_cases hs2 : s.1 ≤ t + LU d
            · have hseq : s.1 = t + LU d := by omega
              simp only [w, switchVURaw, if_neg hs1, dif_pos hs2, toW']
              have h1 : (⟨s.1 - t, by omega⟩ : Fin (2 * mU d + 2)) =
                  ⟨2 * mU d + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have h2 : (⟨s.1 + 2, by omega⟩ : Fin (n + 3)) =
                  ⟨t + (2 * mV d + 1), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [h1, h2, hsub' ⟨2 * mV d + 1, by omega⟩, hb_last]
            · simp only [w, switchVURaw, if_neg hs1, dif_neg hs2, toW']
        rw [htoW'_eq a ha_in, htoW'_eq b hb_out] at hab
        have hw'_inj := hw'.2.1 hab
        by_cases h1 : a.1 ≤ t <;> by_cases h2 : b.1 ≤ t
        · simp only [toW', if_pos h1, if_pos h2, Fin.mk.injEq] at hw'_inj
          exact Fin.ext hw'_inj
        · simp only [toW', if_pos h1, if_neg h2, Fin.mk.injEq] at hw'_inj
          omega
        · simp only [toW', if_neg h1, if_pos h2, Fin.mk.injEq] at hw'_inj
          omega
        · simp only [toW', if_neg h1, if_neg h2, Fin.mk.injEq] at hw'_inj
          exact Fin.ext (by omega)
    · intro j
      by_cases hj1 : j.1 + 1 ≤ t
      · have hs : j.succ.1 ≤ t := by rw [Fin.val_succ]; omega
        have hc : j.castSucc.1 ≤ t := by rw [Fin.val_castSucc]; omega
        have hdiff : ∀ i, w j.succ i - w j.castSucc i =
            w' (⟨j.1, by omega⟩ : Fin (n + 2)).succ i - w' (⟨j.1, by omega⟩ : Fin (n + 2)).castSucc i := by
          intro i
          simp only [w, switchVURaw, if_pos hs, if_pos hc]
          rfl
        simp_rw [hdiff]
        exact hw'.2.2 ⟨j.1, by omega⟩
      · by_cases hj2 : j.1 < t + LU d
        · have hs_val := hw_at_sub ⟨j.1 + 1 - t, by omega⟩
          have hc_val := hw_at_sub ⟨j.1 - t, by omega⟩
          have his : (⟨t + (j.1 + 1 - t), by omega⟩ : Fin (n + 1)) = j.succ :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          have hic : (⟨t + (j.1 - t), by omega⟩ : Fin (n + 1)) = j.castSucc :=
            Fin.ext (by simp only [Fin.val_castSucc]; omega)
          rw [his] at hs_val; rw [hic] at hc_val
          have hdiff : ∀ i, w j.succ i - w j.castSucc i =
              patOrient d (mU d) dir (⟨j.1 - t, by omega⟩ : Fin (2 * mU d + 1)).succ i -
              patOrient d (mU d) dir (⟨j.1 - t, by omega⟩ : Fin (2 * mU d + 1)).castSucc i := by
            intro i
            rw [hs_val, hc_val]
            simp only [Pi.add_apply]
            have h1 : (⟨j.1 + 1 - t, by omega⟩ : Fin (2 * mU d + 2)) =
                (⟨j.1 - t, by omega⟩ : Fin (2 * mU d + 1)).succ :=
              Fin.ext (by simp only [Fin.val_succ]; omega)
            have h2 : (⟨j.1 - t, by omega⟩ : Fin (2 * mU d + 2)) =
                (⟨j.1 - t, by omega⟩ : Fin (2 * mU d + 1)).castSucc := Fin.ext rfl
            rw [h1, h2]; ring
          simp_rw [hdiff]
          exact hU_step ⟨j.1 - t, by omega⟩
        · have hs1 : ¬ (j.succ.1 ≤ t) := by rw [Fin.val_succ]; omega
          have hs2 : ¬ (j.succ.1 ≤ t + LU d) := by rw [Fin.val_succ]; omega
          have hdiff : ∀ i, w j.succ i - w j.castSucc i =
              w' (⟨j.1 + 2, by omega⟩ : Fin (n + 2)).succ i -
              w' (⟨j.1 + 2, by omega⟩ : Fin (n + 2)).castSucc i := by
            intro i
            have hws : w j.succ = w' ⟨j.succ.1 + 2, by omega⟩ := by
              simp only [w, switchVURaw, if_neg hs1, dif_neg hs2]
            have hwc : w j.castSucc = w' ⟨j.castSucc.1 + 2, by omega⟩ := by
              by_cases hjeq : j.1 = t + LU d
              · have hc1 : ¬ (j.castSucc.1 ≤ t) := by rw [Fin.val_castSucc]; omega
                have hc2 : j.castSucc.1 ≤ t + LU d := by rw [Fin.val_castSucc]; omega
                simp only [w, switchVURaw, if_neg hc1, dif_pos hc2]
                have h1 : (⟨j.castSucc.1 - t, by omega⟩ : Fin (2 * mU d + 2)) =
                    ⟨2 * mU d + 1, by omega⟩ :=
                  Fin.ext (by simp only [Fin.val_castSucc]; omega)
                have h2 : (⟨j.castSucc.1 + 2, by omega⟩ : Fin (n + 3)) =
                    ⟨t + (2 * mV d + 1), by omega⟩ :=
                  Fin.ext (by simp only [Fin.val_castSucc]; omega)
                rw [h1, h2, hsub' ⟨2 * mV d + 1, by omega⟩, hb_last]
              · have hc1 : ¬ (j.castSucc.1 ≤ t) := by rw [Fin.val_castSucc]; omega
                have hc2 : ¬ (j.castSucc.1 ≤ t + LU d) := by rw [Fin.val_castSucc]; omega
                simp only [w, switchVURaw, if_neg hc1, dif_neg hc2]
            rw [hws, hwc]
            have h1 : (⟨j.succ.1 + 2, by omega⟩ : Fin (n + 3)) =
                (⟨j.1 + 2, by omega⟩ : Fin (n + 2)).succ :=
              Fin.ext (by simp only [Fin.val_succ])
            have h2 : (⟨j.castSucc.1 + 2, by omega⟩ : Fin (n + 3)) =
                (⟨j.1 + 2, by omega⟩ : Fin (n + 2)).castSucc :=
              Fin.ext (by simp only [Fin.val_castSucc])
            rw [h1, h2]
          simp_rw [hdiff]
          exact hw'.2.2 ⟨j.1 + 2, by omega⟩
  refine ⟨hw_mem_saw, hw_occ, fun ht => ?_⟩
  ext k i
  by_cases hk1 : k.1 ≤ t
  · simp only [switchUVRaw, dif_pos hk1, w, switchVURaw, if_pos hk1]
  · by_cases hk2 : k.1 ≤ t + LV d
    · simp only [switchUVRaw, dif_neg hk1, dif_pos hk2]
      have hws' := hsub' ⟨k.1 - t, by omega⟩
      have hidx : (⟨t + (k.1 - t), by omega⟩ : Fin (n + 3)) = k := Fin.ext (by dsimp; omega)
      rw [hidx] at hws'
      rw [hws']
    · have hk_not1 : ¬ (k.1 - 2 ≤ t) := by omega
      have hk_not2 : ¬ (k.1 - 2 ≤ t + LU d) := by omega
      simp only [switchUVRaw, dif_neg hk1, dif_neg hk2, w, switchVURaw,
        if_neg hk_not1, dif_neg hk_not2]
      exact congrFun (congrArg w' (Fin.ext (by dsimp; omega))) i

/-- Preservation of all OTHER occurrences `y ≠ x` under `switchUVRaw` (`τ_U(w') = τ_U(w) \ {x}` and `τ_V(w') = τ_V(w) ∪ {x}`)! -/
lemma switchUVRaw_tauSets {d n : ℕ} (hd : 3 ≤ d) [NeZero d]
    {w : Fin (n + 1) → Fin d → ℤ} (hw : w ∈ saw d n)
    {x : Fin d → ℤ} {t : ℕ} {dir : Bool} (hocc : isOccAt d (mU d) w x t dir)
    (ht : t + LU d ≤ n) :
    let w' := switchUVRaw d w x t dir ht
    tauUSet d w' = tauUSet d w \ {x} ∧
    tauVSet d w' = insert x (tauVSet d w) := by
  intro w'
  obtain ⟨_, hw'_saw_raw, hw'_occ_raw, _⟩ := switchUVRaw_mem_saw_and_occ hd hw hocc
  have hw'_saw : w' ∈ saw d (n + 2) := hw'_saw_raw
  have hw'_occ : isOccAt d (mV d) w' x t dir := hw'_occ_raw
  have hmU1 : 1 ≤ mU d := by have := three_le_mU hd; omega
  have hmV1 : 1 ≤ mV d := Nat.two_pow_pos _
  have hLV : LV d = LU d + 2 := LV_eq_LU_add_two d
  have hLU_def : LU d = 2 * mU d + 1 := rfl
  have hLV_def : LV d = 2 * mV d + 1 := rfl
  obtain ⟨hb0, hb1, hb_pen, hb_last⟩ := patOrient_boundary_agree hd dir
  -- Agreement of `w'` and `w` on `[0, t + 1]` and on `[t + LU d - 1, n]` (shifted by `+2`)!
  have hagree_left : ∀ s : ℕ, (hs : s ≤ t + 1) →
      w' ⟨s, by omega⟩ = w ⟨s, by omega⟩ := by
    intro s hs
    by_cases hs0 : s ≤ t
    · simp only [w', switchUVRaw, dif_pos hs0]
    · have hseq : s = t + 1 := by omega
      subst hseq
      have hnot : ¬ (t + 1 ≤ t) := by omega
      have hle : t + 1 ≤ t + LV d := by omega
      simp only [w', switchUVRaw, dif_neg hnot, dif_pos hle]
      have h1 : (⟨t + 1 - t, by omega⟩ : Fin (2 * mV d + 2)) = ⟨1, by omega⟩ :=
        Fin.ext (Nat.add_sub_cancel_left t 1)
      rw [h1, hocc.2.1 ⟨1, by omega⟩, hb1]
  have hagree_right : ∀ s : ℕ, t + 2 * mU d ≤ s → (hs : s ≤ n) →
      w' ⟨s + 2, by omega⟩ = w ⟨s, Nat.lt_succ_of_le hs⟩ := by
    intro s hlo hs
    by_cases hhi : s + 2 ≤ t + LV d
    · by_cases heq1 : s = t + 2 * mU d
      · subst heq1
        have hnot : ¬ (t + 2 * mU d + 2 ≤ t) := by omega
        simp only [w', switchUVRaw, dif_neg hnot, dif_pos hhi]
        have h1 : (⟨t + 2 * mU d + 2 - t, by omega⟩ : Fin (2 * mV d + 2)) =
            ⟨2 * mV d, by omega⟩ := Fin.ext (by dsimp; rw [mV_eq_mU_succ]; omega)
        rw [h1, hocc.2.1 ⟨2 * mU d, by omega⟩, hb_pen]
      · have heq2 : s = t + 2 * mU d + 1 := by omega
        subst heq2
        have hnot : ¬ (t + 2 * mU d + 1 + 2 ≤ t) := by omega
        simp only [w', switchUVRaw, dif_neg hnot, dif_pos hhi]
        have h1 : (⟨t + 2 * mU d + 1 + 2 - t, by omega⟩ : Fin (2 * mV d + 2)) =
            ⟨2 * mV d + 1, by omega⟩ := Fin.ext (by dsimp; rw [mV_eq_mU_succ]; omega)
        have hidx : (⟨t + 2 * mU d + 1, Nat.lt_succ_of_le hs⟩ : Fin (n + 1)) =
            ⟨t + (2 * mU d + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h1, hidx, hocc.2.1 ⟨2 * mU d + 1, by omega⟩, hb_last]
    · have hnot1 : ¬ (s + 2 ≤ t) := by omega
      simp only [w', switchUVRaw, dif_neg hnot1, dif_neg hhi]
      exact congrArg w (Fin.ext (by dsimp; omega))
  -- Helper: For any `m ∈ {mU d, mV d}` and any `y ≠ x`, `y ∈ tauSet d m w ↔ y ∈ tauSet d m w'`!
  have hother : ∀ m (hm : m = mU d ∨ m = mV d) (y : Fin d → ℤ), y ≠ x →
      (y ∈ tauSet d m w ↔ y ∈ tauSet d m w') := by
    intro m hm y hyne
    have hm1 : 1 ≤ m := by
      rcases hm with rfl | rfl
      · have := three_le_mU hd; omega
      · exact Nat.two_pow_pos _
    constructor
    · -- Forward: `y ∈ tauSet d m w → y ∈ tauSet d m w'`
      rintro ⟨ty, diry, hy_occ⟩
      have hdisj_box : ∀ z : Fin d → ℤ, ¬ (z - x ∈ patBox d ∧ z - y ∈ patBox d) := by
        intro z hz
        have := isOccAt_disjoint_or_eq hd hw (Or.inl rfl) hm hocc hy_occ ⟨z, hz.1, hz.2⟩
        exact hyne this.2.2.2.symm
      -- Interior time intervals `[t + 1, t + 2 * mU d]` and `[ty + 1, ty + 2 * m]` cannot overlap!
      have hdisj_time : ty + 2 * m ≤ t ∨ t + 2 * mU d + 1 ≤ ty + 1 := by
        by_contra hnot
        rw [not_or, not_le, not_le] at hnot
        let s0 := max (t + 1) (ty + 1)
        have hs0_x : t + 1 ≤ s0 ∧ s0 ≤ t + 2 * mU d :=
          ⟨Nat.le_max_left _ _, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
        have hs0_y : ty + 1 ≤ s0 ∧ s0 ≤ ty + 2 * m :=
          ⟨Nat.le_max_right _ _, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
        rcases hy_occ with ⟨hty, hsuby, _⟩
        have hwx : w ⟨s0, by omega⟩ - x ∈ patBox d := by
          have := hocc.2.1 ⟨s0 - t, by omega⟩
          have hidx : (⟨t + (s0 - t), by omega⟩ : Fin (n + 1)) = ⟨s0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx] at this
          rw [this, add_sub_cancel_left, patOrient_mem_patBox_iff]; dsimp; omega
        have hwy : w ⟨s0, by omega⟩ - y ∈ patBox d := by
          have := hsuby ⟨s0 - ty, by omega⟩
          have hidx : (⟨ty + (s0 - ty), by omega⟩ : Fin (n + 1)) = ⟨s0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx] at this
          rw [this, add_sub_cancel_left, patOrient_mem_patBox_iff]; dsimp; omega
        exact hdisj_box (w ⟨s0, by omega⟩) ⟨hwx, hwy⟩
      rcases hy_occ with ⟨hty, hsuby, hisoy⟩
      rcases hdisj_time with hleft | hright
      · -- `ty + (2 * m + 1) ≤ t + 1`: `y` occurs at the same `ty` in `w'`!
        refine ⟨ty, diry, by omega, ?_, ?_⟩
        · intro r
          rw [hagree_left (ty + r.1) (by omega)]
          exact hsuby r
        · intro s hs_box
          by_cases hs1 : s.1 ≤ t
          · simp only [w', switchUVRaw, dif_pos hs1] at hs_box
            exact hisoy ⟨s.1, by omega⟩ hs_box
          · by_cases hs2 : s.1 ≤ t + LV d
            · by_cases hseq : s.1 = t + LV d
              · have hw's : w' s = w ⟨t + LU d, by omega⟩ := by
                  have := hagree_right (t + LU d) (by omega) ht
                  convert this using 2; ext; dsimp; omega
                rw [hw's] at hs_box
                have ⟨_, hhi⟩ := hisoy ⟨t + LU d, by omega⟩ hs_box
                dsimp at hhi; omega
              · exfalso
                have hw'x : w' s - x ∈ patBox d := by
                  have := hw'_occ.2.1 ⟨s.1 - t, by omega⟩
                  have hidx : (⟨t + (s.1 - t), by omega⟩ : Fin (n + 3)) = s := Fin.ext (by dsimp; omega)
                  rw [hidx] at this
                  rw [this, add_sub_cancel_left, patOrient_mem_patBox_iff]; dsimp; omega
                exact hdisj_box (w' s) ⟨hw'x, hs_box⟩
            · simp only [w', switchUVRaw, dif_neg hs1, dif_neg hs2] at hs_box
              have ⟨_, hhi⟩ := hisoy ⟨s.1 - 2, by omega⟩ hs_box
              dsimp at hhi; omega
      · -- `t + 2 * mU d ≤ ty`: `y` occurs at `ty + 2` in `w'`!
        refine ⟨ty + 2, diry, by omega, ?_, ?_⟩
        · intro r
          have := hagree_right (ty + r.1) (by omega) (by omega)
          have hidx : (⟨ty + 2 + r.1, by omega⟩ : Fin (n + 3)) = ⟨ty + r.1 + 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx, this]
          exact hsuby r
        · intro s hs_box
          by_cases hs1 : s.1 ≤ t
          · simp only [w', switchUVRaw, dif_pos hs1] at hs_box
            have ⟨hlo, _⟩ := hisoy ⟨s.1, by omega⟩ hs_box
            dsimp at hlo; omega
          · by_cases hs2 : s.1 ≤ t + LV d
            · by_cases hseq : s.1 = t + LV d
              · have hw's : w' s = w ⟨t + LU d, by omega⟩ := by
                  have := hagree_right (t + LU d) (by omega) ht
                  convert this using 2; ext; dsimp; omega
                rw [hw's] at hs_box
                have ⟨hlo, hhi⟩ := hisoy ⟨t + LU d, by omega⟩ hs_box
                dsimp at hlo hhi; omega
              · exfalso
                have hw'x : w' s - x ∈ patBox d := by
                  have := hw'_occ.2.1 ⟨s.1 - t, by omega⟩
                  have hidx : (⟨t + (s.1 - t), by omega⟩ : Fin (n + 3)) = s := Fin.ext (by dsimp; omega)
                  rw [hidx] at this
                  rw [this, add_sub_cancel_left, patOrient_mem_patBox_iff]; dsimp; omega
                exact hdisj_box (w' s) ⟨hw'x, hs_box⟩
            · simp only [w', switchUVRaw, dif_neg hs1, dif_neg hs2] at hs_box
              have ⟨hlo, hhi⟩ := hisoy ⟨s.1 - 2, by omega⟩ hs_box
              dsimp at hlo hhi; omega
    · -- Backward: `y ∈ tauSet d m w' → y ∈ tauSet d m w`
      rintro ⟨ty', diry, hy'_occ⟩
      have hdisj_box : ∀ z : Fin d → ℤ, ¬ (z - x ∈ patBox d ∧ z - y ∈ patBox d) := by
        intro z hz
        have := isOccAt_disjoint_or_eq hd hw'_saw (Or.inr rfl) hm hw'_occ hy'_occ ⟨z, hz.1, hz.2⟩
        exact hyne this.2.2.2.symm
      have hdisj_time : ty' + 2 * m ≤ t ∨ t + 2 * mV d + 1 ≤ ty' + 1 := by
        by_contra hnot
        rw [not_or, not_le, not_le] at hnot
        let s0 := max (t + 1) (ty' + 1)
        have hs0_x : t + 1 ≤ s0 ∧ s0 ≤ t + 2 * mV d :=
          ⟨Nat.le_max_left _ _, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
        have hs0_y : ty' + 1 ≤ s0 ∧ s0 ≤ ty' + 2 * m :=
          ⟨Nat.le_max_right _ _, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
        rcases hy'_occ with ⟨hty', hsuby', _⟩
        have hw'x : w' ⟨s0, by omega⟩ - x ∈ patBox d := by
          have := hw'_occ.2.1 ⟨s0 - t, by omega⟩
          have hidx : (⟨t + (s0 - t), by omega⟩ : Fin (n + 3)) = ⟨s0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx] at this
          rw [this, add_sub_cancel_left, patOrient_mem_patBox_iff]; dsimp; omega
        have hw'y : w' ⟨s0, by omega⟩ - y ∈ patBox d := by
          have := hsuby' ⟨s0 - ty', by omega⟩
          have hidx : (⟨ty' + (s0 - ty'), by omega⟩ : Fin (n + 3)) = ⟨s0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx] at this
          rw [this, add_sub_cancel_left, patOrient_mem_patBox_iff]; dsimp; omega
        exact hdisj_box (w' ⟨s0, by omega⟩) ⟨hw'x, hw'y⟩
      rcases hy'_occ with ⟨hty', hsuby', hisoy'⟩
      rcases hdisj_time with hleft | hright
      · refine ⟨ty', diry, by omega, ?_, ?_⟩
        · intro r
          rw [← hagree_left (ty' + r.1) (by omega)]
          exact hsuby' r
        · intro s hs_box
          by_cases hs1 : s.1 ≤ t
          · have hw's : w' ⟨s.1, by omega⟩ = w s := by simp only [w', switchUVRaw, dif_pos hs1]
            rw [← hw's] at hs_box
            exact hisoy' ⟨s.1, by omega⟩ hs_box
          · by_cases hs2 : s.1 ≤ t + 2 * mU d
            · exfalso
              have hwx : w s - x ∈ patBox d := by
                have := hocc.2.1 ⟨s.1 - t, by omega⟩
                have hidx : (⟨t + (s.1 - t), by omega⟩ : Fin (n + 1)) = s := Fin.ext (by dsimp; omega)
                rw [hidx] at this
                rw [this, add_sub_cancel_left, patOrient_mem_patBox_iff]; dsimp; omega
              exact hdisj_box (w s) ⟨hwx, hs_box⟩
            · have hw's := hagree_right s.1 (by omega) (Nat.le_of_lt_succ s.2)
              rw [← hw's] at hs_box
              have ⟨_, hhi⟩ := hisoy' ⟨s.1 + 2, by omega⟩ hs_box
              dsimp at hhi; omega
      · have hty'_ge : t + 2 * mU d + 2 ≤ ty' := by rw [mV_eq_mU_succ] at hright; omega
        refine ⟨ty' - 2, diry, by omega, ?_, ?_⟩
        · intro r
          have := hagree_right (ty' - 2 + r.1) (by omega) (by omega)
          rw [← this]
          have hidx : (⟨ty' - 2 + r.1 + 2, by omega⟩ : Fin (n + 3)) = ⟨ty' + r.1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx]
          exact hsuby' r
        · intro s hs_box
          by_cases hs1 : s.1 ≤ t
          · have hw's : w' ⟨s.1, by omega⟩ = w s := by simp only [w', switchUVRaw, dif_pos hs1]
            rw [← hw's] at hs_box
            have ⟨hlo, _⟩ := hisoy' ⟨s.1, by omega⟩ hs_box
            dsimp at hlo; omega
          · by_cases hs2 : s.1 ≤ t + 2 * mU d
            · exfalso
              have hwx : w s - x ∈ patBox d := by
                have := hocc.2.1 ⟨s.1 - t, by omega⟩
                have hidx : (⟨t + (s.1 - t), by omega⟩ : Fin (n + 1)) = s := Fin.ext (by dsimp; omega)
                rw [hidx] at this
                rw [this, add_sub_cancel_left, patOrient_mem_patBox_iff]; dsimp; omega
              exact hdisj_box (w s) ⟨hwx, hs_box⟩
            · have hw's := hagree_right s.1 (by omega) (Nat.le_of_lt_succ s.2)
              rw [← hw's] at hs_box
              have ⟨hlo, hhi⟩ := hisoy' ⟨s.1 + 2, by omega⟩ hs_box
              dsimp at hlo hhi; omega
  -- Finish both set equalities!
  have hx_not_U' : x ∉ tauUSet d w' := by
    rintro ⟨tu, diru, hu_occ⟩
    have hm_ne : mU d ≠ mV d := by rw [mV_eq_mU_succ]; omega
    have hz : (x + consCoord 1 0) - x ∈ patBox d := by
      rw [add_sub_cancel_left]
      refine ⟨Or.inl (by simp), fun i hi => ?_⟩
      have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      simp [consCoord, hi0]
    have := isOccAt_disjoint_or_eq hd hw'_saw (Or.inl rfl) (Or.inr rfl) hu_occ hw'_occ
      ⟨x + consCoord 1 0, hz, hz⟩
    exact hm_ne this.1
  have hx_not_V : x ∉ tauVSet d w := by
    rintro ⟨tv, dirv, hv_occ⟩
    have hm_ne : mU d ≠ mV d := by rw [mV_eq_mU_succ]; omega
    have hz : (x + consCoord 1 0) - x ∈ patBox d := by
      rw [add_sub_cancel_left]
      refine ⟨Or.inl (by simp), fun i hi => ?_⟩
      have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      simp [consCoord, hi0]
    have := isOccAt_disjoint_or_eq hd hw (Or.inl rfl) (Or.inr rfl) hocc hv_occ
      ⟨x + consCoord 1 0, hz, hz⟩
    exact hm_ne this.1
  constructor
  · ext y
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases hy : y = x
    · subst hy; simp [hx_not_U']
    · exact ⟨fun h => ⟨(hother (mU d) (Or.inl rfl) y hy).mpr h, hy⟩,
        fun h => (hother (mU d) (Or.inl rfl) y hy).mp h.1⟩
  · ext y
    simp only [Set.mem_insert_iff]
    by_cases hy : y = x
    · subst hy
      have : y ∈ tauVSet d w' := ⟨t, dir, hw'_occ⟩
      simp [this]
    · exact ⟨fun h => Or.inr ((hother (mV d) (Or.inr rfl) y hy).mpr h),
        fun h => (hother (mV d) (Or.inr rfl) y hy).mp (h.resolve_left hy)⟩

lemma switchUVRaw_congr {d n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) (x : Fin d → ℤ)
    {t₁ t₂ : ℕ} {dir₁ dir₂ : Bool} (ht₁ : t₁ + LU d ≤ n) (ht₂ : t₂ + LU d ≤ n)
    (ht : t₁ = t₂) (hdir : dir₁ = dir₂) :
    switchUVRaw d w x t₁ dir₁ ht₁ = switchUVRaw d w x t₂ dir₂ ht₂ := by
  subst ht; subst hdir; rfl

lemma switchVURaw_congr {d n : ℕ} (w' : Fin (n + 2 + 1) → Fin d → ℤ) (x : Fin d → ℤ)
    {t₁ t₂ : ℕ} {dir₁ dir₂ : Bool} (ht₁ : t₁ + LV d ≤ n + 2) (ht₂ : t₂ + LV d ≤ n + 2)
    (ht : t₁ = t₂) (hdir : dir₁ = dir₂) :
    switchVURaw d w' x t₁ dir₁ ht₁ = switchVURaw d w' x t₂ dir₂ ht₂ := by
  subst ht; subst hdir; rfl

/-- Total reversible `(w, x) ↔ (w', x)` bijection between
    `{(w, x) : w ∈ saw d n, x ∈ tauUSet d w}` and `{(w', x) : w' ∈ saw d (n + 2), x ∈ tauVSet d w'}`
    preserving `(tauUSet, tauVSet)` cardinalities as `(a, b) ↔ (a - 1, b + 1)`! -/
noncomputable def switchUV {d n : ℕ} [NeZero d] (w : Fin (n + 1) → Fin d → ℤ) (x : Fin d → ℤ) :
    Fin (n + 2 + 1) → Fin d → ℤ :=
  by
    classical
    exact if hx : x ∈ tauUSet d w then
      switchUVRaw d w x (occTime hx) (occDir hx) (occ_spec hx).1
    else fun _ => 0

noncomputable def switchVU {d n : ℕ} [NeZero d] (w' : Fin (n + 2 + 1) → Fin d → ℤ) (x : Fin d → ℤ) :
    Fin (n + 1) → Fin d → ℤ :=
  by
    classical
    exact if hx : x ∈ tauVSet d w' then
      switchVURaw d w' x (occTime hx) (occDir hx) (occ_spec hx).1
    else fun _ => 0

lemma switchUV_spec {d n : ℕ} (hd : 3 ≤ d) [NeZero d]
    {w : Fin (n + 1) → Fin d → ℤ} (hw : w ∈ saw d n)
    {x : Fin d → ℤ} (hx : x ∈ tauUSet d w) :
    switchUV w x ∈ saw d (n + 2) ∧
    tauUSet d (switchUV w x) = tauUSet d w \ {x} ∧
    tauVSet d (switchUV w x) = insert x (tauVSet d w) ∧
    x ∉ tauVSet d w ∧
    switchVU (switchUV w x) x = w := by
  classical
  have hdef : switchUV w x =
      switchUVRaw d w x (occTime hx) (occDir hx) (occ_spec hx).1 :=
    dif_pos hx
  have hocc : isOccAt d (mU d) w x (occTime hx) (occDir hx) := occ_spec hx
  obtain ⟨ht, hw'_saw_raw, hw'_occ_raw, hinv⟩ := switchUVRaw_mem_saw_and_occ hd hw hocc
  let w' := switchUVRaw d w x (occTime hx) (occDir hx) (occ_spec hx).1
  have hw'_saw : w' ∈ saw d (n + 2) := hw'_saw_raw
  have hw'_occ : isOccAt d (mV d) w' x (occTime hx) (occDir hx) := hw'_occ_raw
  obtain ⟨htauU, htauV⟩ := switchUVRaw_tauSets hd hw hocc (occ_spec hx).1
  rw [hdef]
  have hx_in_V' : x ∈ tauVSet d w' := ⟨occTime hx, occDir hx, hw'_occ⟩
  have hx_not_V : x ∉ tauVSet d w := by
    rintro ⟨tv, dirv, hv_occ⟩
    have hm_ne : mU d ≠ mV d := by rw [mV_eq_mU_succ]; omega
    have hz : (x + consCoord 1 0) - x ∈ patBox d := by
      rw [add_sub_cancel_left]
      refine ⟨Or.inl (by simp), fun i hi => ?_⟩
      have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      simp [consCoord, hi0]
    exact hm_ne (isOccAt_disjoint_or_eq hd hw (Or.inl rfl) (Or.inr rfl) hocc hv_occ
      ⟨x + consCoord 1 0, hz, hz⟩).1
  refine ⟨hw'_saw, htauU, htauV, hx_not_V, ?_⟩
  have hvudef : switchVU w' x =
      switchVURaw d w' x (occTime hx_in_V') (occDir hx_in_V') (occ_spec hx_in_V').1 :=
    dif_pos hx_in_V'
  change switchVU w' x = w
  rw [hvudef]
  have hocc' : isOccAt d (mV d) w' x (occTime hx_in_V') (occDir hx_in_V') := occ_spec hx_in_V'
  have hz : (x + consCoord 1 0) - x ∈ patBox d := by
    rw [add_sub_cancel_left]
    refine ⟨Or.inl (by simp), fun i hi => ?_⟩
    have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    simp [consCoord, hi0]
  obtain ⟨_, ht_eq, hdir_eq, _⟩ :=
    isOccAt_disjoint_or_eq hd hw'_saw (Or.inr rfl) (Or.inr rfl) hocc' hw'_occ
      ⟨x + consCoord 1 0, hz, hz⟩
  rw [switchVURaw_congr w' x (occ_spec hx_in_V').1 hw'_occ.1 ht_eq hdir_eq]
  exact hinv

lemma switchVU_spec {d n : ℕ} (hd : 3 ≤ d) [NeZero d]
    {w' : Fin (n + 2 + 1) → Fin d → ℤ} (hw' : w' ∈ saw d (n + 2))
    {x : Fin d → ℤ} (hx' : x ∈ tauVSet d w') :
    switchVU w' x ∈ saw d n ∧
    x ∈ tauUSet d (switchVU w' x) ∧
    switchUV (switchVU w' x) x = w' := by
  classical
  have hdef : switchVU w' x =
      switchVURaw d w' x (occTime hx') (occDir hx') (occ_spec hx').1 :=
    dif_pos hx'
  have hocc' : isOccAt d (mV d) w' x (occTime hx') (occDir hx') := occ_spec hx'
  obtain ⟨ht', hw_saw_raw, hw_occ_raw, hinv⟩ := switchVURaw_mem_saw_and_occ hd hw' hocc'
  let w := switchVURaw d w' x (occTime hx') (occDir hx') (occ_spec hx').1
  have hw_saw : w ∈ saw d n := hw_saw_raw
  have hw_occ : isOccAt d (mU d) w x (occTime hx') (occDir hx') := hw_occ_raw
  rw [hdef]
  have hx_in_U : x ∈ tauUSet d w := ⟨occTime hx', occDir hx', hw_occ⟩
  refine ⟨hw_saw, hx_in_U, ?_⟩
  have huvdef : switchUV w x =
      switchUVRaw d w x (occTime hx_in_U) (occDir hx_in_U) (occ_spec hx_in_U).1 :=
    dif_pos hx_in_U
  change switchUV w x = w'
  rw [huvdef]
  have hocc₁ : isOccAt d (mU d) w x (occTime hx_in_U) (occDir hx_in_U) := occ_spec hx_in_U
  have hz : (x + consCoord 1 0) - x ∈ patBox d := by
    rw [add_sub_cancel_left]
    refine ⟨Or.inl (by simp), fun i hi => ?_⟩
    have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    simp [consCoord, hi0]
  obtain ⟨_, ht_eq, hdir_eq, _⟩ :=
    isOccAt_disjoint_or_eq hd hw_saw (Or.inl rfl) (Or.inl rfl) hocc₁ hw_occ
      ⟨x + consCoord 1 0, hz, hz⟩
  rw [switchUVRaw_congr w x (occ_spec hx_in_U).1 hw_occ.1 ht_eq hdir_eq]
  exact hinv hw_occ.1

end SAWProof

namespace SAWProof

open Filter Topology BigOperators
open OMA.S_saw_one_step_ratio_limit

/-! ## Part 3b: Irreducible Bridges and Kesten's Pattern Theorem for `tauVSet` (Pure Finite Sums!) -/

section IrreducibleBridges

variable {d : ℕ} [NeZero d]

/-- `k` is a bridge cut time of `w` (`1 ≤ k < m`) if `w|_{[0, k]} ≤ w k 0 < w|_{(k, m]}` in coordinate `0`. -/
def isCutTime {m : ℕ} (w : Fin (m + 1) → Fin d → ℤ) (k : ℕ) : Prop :=
  ∃ hk : 1 ≤ k ∧ k < m,
    (∀ i : Fin (m + 1), i.1 ≤ k → w i 0 ≤ w ⟨k, by omega⟩ 0) ∧
    (∀ j : Fin (m + 1), k < j.1 → w ⟨k, by omega⟩ 0 < w j 0)

/-- An `m`-step bridge (`m ≥ 1`) is irreducible if it has no cut time `1 ≤ k < m`. -/
def irrBridge (d m : ℕ) [NeZero d] : Set (Fin (m + 1) → Fin d → ℤ) :=
  {w | w ∈ bridge d m ∧ 1 ≤ m ∧ ∀ k : ℕ, ¬ isCutTime w k}

noncomputable def iCount (d m : ℕ) [NeZero d] : ℕ := (irrBridge d m).ncard

lemma finite_irrBridge (d m : ℕ) [NeZero d] : (irrBridge d m).Finite :=
  (finite_bridge d m).subset fun _ hw => hw.1

lemma irrBridge_subset_bridge (d m : ℕ) [NeZero d] : irrBridge d m ⊆ bridge d m :=
  fun _ hw => hw.1

/-- Splitting a walk `w ∈ bridge d m` at its smallest cut time `k₁` produces
    `walkHead ∈ irrBridge d k₁` and `walkTail ∈ bridge d (m - k₁)`. -/
lemma split_at_min_cutTime {m k₁ : ℕ} {w : Fin (m + 1) → Fin d → ℤ}
    (hw : w ∈ bridge d m) (hcut : isCutTime w k₁)
    (hmin : ∀ k' : ℕ, k' < k₁ → ¬ isCutTime w k') :
    have hsplit : m = k₁ + (m - k₁) := by have := hcut.choose; omega
    walkHead (m := k₁) (n := m - k₁) (castWalk hsplit w) ∈ irrBridge d k₁ ∧
    walkTail (m := k₁) (n := m - k₁) (castWalk hsplit w) ∈ bridge d (m - k₁) := by
  rcases hcut with ⟨⟨hk1, hkm⟩, hle_k, hgt_k⟩
  have hsplit : m = k₁ + (m - k₁) := by omega
  let w' := castWalk hsplit w
  have hw'_saw : w' ∈ saw d (k₁ + (m - k₁)) := castWalk_mem_saw hsplit hw.1
  constructor
  · refine ⟨⟨walkHead_mem_saw hw'_saw, ?_⟩, hk1, ?_⟩
    · intro i hi
      dsimp [walkHead, w', castWalk, Fin.last]
      exact ⟨(hw.2 ⟨i.1, by omega⟩ hi).1, hle_k ⟨i.1, by omega⟩ (Nat.le_of_lt_succ i.2)⟩
    · intro k' hk'_cut
      apply hmin k' hk'_cut.choose.2
      rcases hk'_cut with ⟨⟨hk'1, hk'lt⟩, hle', hgt'⟩
      refine ⟨⟨hk'1, by omega⟩, ?_, ?_⟩
      · intro i hi
        have := hle' ⟨i.1, by omega⟩ hi
        simpa [walkHead, w', castWalk] using this
      · intro j hj
        by_cases hjk₁ : j.1 ≤ k₁
        · have := hgt' ⟨j.1, by omega⟩ hj
          simpa [walkHead, w', castWalk] using this
        · have h1 : w ⟨k', by omega⟩ 0 < w ⟨k₁, by omega⟩ 0 := by
            have := hgt' ⟨k₁, by omega⟩ hk'lt
            simpa [walkHead, w', castWalk] using this
          have h2 : w ⟨k₁, by omega⟩ 0 < w j 0 := hgt_k j (by omega)
          omega
  · refine ⟨walkTail_mem_saw hw'_saw, ?_⟩
    intro r hr
    dsimp [walkTail, w', castWalk, Fin.last]
    have h1 : w ⟨k₁, by omega⟩ 0 < w ⟨k₁ + r.1, by omega⟩ 0 := hgt_k ⟨k₁ + r.1, by omega⟩ (by dsimp; omega)
    have h2 : w ⟨k₁ + r.1, by omega⟩ 0 ≤ w (Fin.last m) 0 :=
      (hw.2 ⟨k₁ + r.1, by omega⟩ (by dsimp; omega)).2
    have hlast_eq : w ⟨k₁ + (m - k₁), by omega⟩ 0 = w (Fin.last m) 0 :=
      congrFun (congrArg w (Fin.ext (by dsimp; omega))) 0
    rw [hlast_eq]
    omega

/-- Concatenating `u ∈ irrBridge d k₁` and `v ∈ bridge d (m - k₁)` (`1 ≤ m - k₁`) has
    `k₁` as its UNIQUE smallest cut time! -/
lemma concat_irrBridge_cutTime {m k₁ : ℕ} (hk : k₁ < m)
    {u : Fin (k₁ + 1) → Fin d → ℤ} {v : Fin (m - k₁ + 1) → Fin d → ℤ}
    (hu : u ∈ irrBridge d k₁) (hv : v ∈ bridge d (m - k₁)) :
    let w := castWalk (by have := hu.2.1; omega : k₁ + (m - k₁) = m) (walkConcat u v)
    isCutTime w k₁ ∧ ∀ k' : ℕ, k' < k₁ → ¬ isCutTime w k' := by
  intro w
  have hk1 : 1 ≤ k₁ := hu.2.1
  have hu_pos : 0 < u (Fin.last k₁) 0 := (hu.1.2 (Fin.last k₁) (by simp; omega)).1
  have hwk₁ : w ⟨k₁, by omega⟩ 0 = u (Fin.last k₁) 0 := by
    simp [w, castWalk, walkConcat, Fin.last]
  constructor
  · refine ⟨⟨hk1, hk⟩, ?_, ?_⟩
    · intro i hi
      rw [hwk₁]
      simp only [w, castWalk, walkConcat, dif_pos hi]
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · have h0 : (⟨i.1, Nat.lt_succ_of_le hi⟩ : Fin (k₁ + 1)) = 0 := Fin.ext hi0
        rw [h0, hu.1.1.1]; simp; omega
      · exact (hu.1.2 ⟨i.1, Nat.lt_succ_of_le hi⟩ hipos).2
    · intro j hj
      rw [hwk₁]
      have hnot : ¬ (j.1 ≤ k₁) := by omega
      simp only [w, castWalk, walkConcat, dif_neg hnot, Pi.add_apply]
      have hv_pos : 0 < v ⟨j.1 - k₁, by omega⟩ 0 := (hv.2 ⟨j.1 - k₁, by omega⟩ (by dsimp; omega)).1
      omega
  · intro k' hk' hcut'
    apply hu.2.2 k'
    rcases hcut' with ⟨⟨hk'1, _⟩, hle', hgt'⟩
    refine ⟨⟨hk'1, hk'⟩, ?_, ?_⟩
    · intro i hi
      have := hle' ⟨i.1, by omega⟩ hi
      have hi_le : i.1 ≤ k₁ := by omega
      have hk'_le : k' ≤ k₁ := by omega
      simpa [w, castWalk, walkConcat, dif_pos hi_le, dif_pos hk'_le] using this
    · intro j hj
      have := hgt' ⟨j.1, by omega⟩ hj
      have hj_le : j.1 ≤ k₁ := Nat.le_of_lt_succ j.2
      have hk'_le : k' ≤ k₁ := by omega
      simpa [w, castWalk, walkConcat, dif_pos hj_le, dif_pos hk'_le] using this

lemma castWalk_mem_bridge {k₁ k₂ : ℕ} (h : k₁ = k₂)
    {w : Fin (k₁ + 1) → Fin d → ℤ} (hw : w ∈ bridge d k₁) :
    castWalk h w ∈ bridge d k₂ := by
  subst h; exact hw

/-- Lower bound (in fact equality): `iCount d m + ∑_{k₁ ∈ Icc 1 (m - 1)} iCount d k₁ * bCount d (m - k₁) ≤ bCount d m`. -/
lemma iCount_add_conv_le_bCount (m : ℕ) (hm : 1 ≤ m) :
    iCount d m + ∑ k₁ ∈ Finset.Icc 1 (m - 1), iCount d k₁ * bCount d (m - k₁) ≤ bCount d m := by
  classical
  let Img (k₁ : ℕ) : Set (Fin (m + 1) → Fin d → ℤ) :=
    if hk₁ : k₁ ∈ Finset.Icc 1 (m - 1) then
      (fun p : (Fin (k₁ + 1) → Fin d → ℤ) × (Fin (m - k₁ + 1) → Fin d → ℤ) =>
        castWalk (by have := Finset.mem_Icc.mp hk₁; omega) (walkConcat p.1 p.2)) ''
        (irrBridge d k₁ ×ˢ bridge d (m - k₁))
    else ∅
  have hImg_sub : ∀ k₁ ∈ Finset.Icc 1 (m - 1), Img k₁ ⊆ bridge d m \ irrBridge d m := by
    intro k₁ hk₁
    have hb := Finset.mem_Icc.mp hk₁
    simp only [Img, dif_pos hk₁]
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · exact castWalk_mem_bridge (by omega) (walkConcat_mem_bridge hu.1 hv)
    · intro hirr
      have ⟨hcut, _⟩ := concat_irrBridge_cutTime (m := m) (by omega) hu hv
      exact hirr.2.2 k₁ hcut
  have hImg_fin : ∀ k₁ ∈ Finset.Icc 1 (m - 1), (Img k₁).Finite :=
    fun k₁ hk₁ => (finite_bridge d m).subset fun w hw => (hImg_sub k₁ hk₁ hw).1
  have hImg_card : ∀ k₁ ∈ Finset.Icc 1 (m - 1),
      (Img k₁).ncard = iCount d k₁ * bCount d (m - k₁) := by
    intro k₁ hk₁
    simp only [Img, dif_pos hk₁]
    let g : (Fin (k₁ + 1) → Fin d → ℤ) × (Fin (m - k₁ + 1) → Fin d → ℤ) →
        (Fin (m + 1) → Fin d → ℤ) :=
      fun p => castWalk (by have := Finset.mem_Icc.mp hk₁; omega) (walkConcat p.1 p.2)
    have hginj : Set.InjOn g (irrBridge d k₁ ×ˢ bridge d (m - k₁)) := by
      rintro ⟨u₁, v₁⟩ ⟨_, hv₁⟩ ⟨u₂, v₂⟩ ⟨_, hv₂⟩ hEq
      have hcatEq : walkConcat u₁ v₁ = walkConcat u₂ v₂ := by
        ext k i
        have := congrFun (congrFun hEq ⟨k.1, by have := Finset.mem_Icc.mp hk₁; omega⟩) i
        simpa [g, castWalk] using this
      have hH := congrArg walkHead hcatEq
      rw [walkHead_walkConcat, walkHead_walkConcat] at hH
      have hT := congrArg walkTail hcatEq
      rw [walkTail_walkConcat u₁ hv₁.1.1, walkTail_walkConcat u₂ hv₂.1.1] at hT
      exact Prod.ext hH hT
    rw [hginj.ncard_image, Set.ncard_prod]
    rfl
  have hImg_disj : ∀ k₁ ∈ Finset.Icc 1 (m - 1), ∀ k₂ ∈ Finset.Icc 1 (m - 1), k₁ ≠ k₂ →
      Disjoint (Img k₁) (Img k₂) := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Set.disjoint_left]
    simp only [Img, dif_pos hk₁, dif_pos hk₂]
    rintro w ⟨⟨u₁, v₁⟩, ⟨hu₁, hv₁⟩, rfl⟩ ⟨⟨u₂, v₂⟩, ⟨hu₂, hv₂⟩, hEq⟩
    have b₁ := Finset.mem_Icc.mp hk₁
    have b₂ := Finset.mem_Icc.mp hk₂
    have ⟨hc₁, hmin₁⟩ := concat_irrBridge_cutTime (m := m) (by omega) hu₁ hv₁
    have ⟨hc₂, hmin₂⟩ := concat_irrBridge_cutTime (m := m) (by omega) hu₂ hv₂
    dsimp only at hEq
    rw [hEq] at hc₂ hmin₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmin₂ k₁ hlt hc₁
    · exact hmin₁ k₂ hgt hc₂
  let U := ⋃ k₁ ∈ (Finset.Icc 1 (m - 1) : Set ℕ), Img k₁
  have hU_sub : U ⊆ bridge d m \ irrBridge d m := by
    intro w hw
    rcases Set.mem_iUnion₂.mp hw with ⟨k₁, hk₁, hwk₁⟩
    exact hImg_sub k₁ hk₁ hwk₁
  have hU_disj : Disjoint (irrBridge d m) U :=
    Disjoint.mono_right hU_sub disjoint_sdiff_self_right
  have hU_fin : U.Finite := (finite_bridge d m).subset fun w hw => (hU_sub hw).1
  rw [← Finset.sum_congr rfl hImg_card,
    ← ncard_biUnion_finset_eq (Finset.Icc 1 (m - 1)) Img hImg_fin hImg_disj]
  change iCount d m + U.ncard ≤ bCount d m
  unfold iCount bCount
  rw [← Set.ncard_union_eq hU_disj (finite_irrBridge d m) hU_fin]
  refine Set.ncard_le_ncard ?_ (finite_bridge d m)
  rintro w (hw | hw)
  · exact hw.1
  · exact (hU_sub hw).1

/-- Upper bound for `P`-restricted bridges (`m ≥ 1`):
    `(bridge d m ∩ P).ncard ≤ (irrBridge d m ∩ P).ncard + ∑_{k₁ ∈ Icc 1 (m - 1)} (irrBridge d k₁ ∩ P).ncard * (bridge d (m - k₁) ∩ P).ncard`. -/
lemma bridge_P_le_irrBridge_add_conv (P : ∀ {k}, Set (Fin (k + 1) → Fin d → ℤ))
    (hP_cast : ∀ {k₁ k₂} (h : k₁ = k₂) {w}, w ∈ @P k₁ → castWalk h w ∈ @P k₂)
    (hP_head : ∀ {k₁ k₂} {w : Fin (k₁ + k₂ + 1) → Fin d → ℤ}, w ∈ P → walkHead w ∈ P)
    (hP_tail : ∀ {k₁ k₂} {w : Fin (k₁ + k₂ + 1) → Fin d → ℤ}, 1 ≤ k₁ → w ∈ P → walkTail w ∈ P)
    (m : ℕ) (hm : 1 ≤ m) :
    (bridge d m ∩ P).ncard ≤
      (irrBridge d m ∩ P).ncard +
      ∑ k₁ ∈ Finset.Icc 1 (m - 1),
        (irrBridge d k₁ ∩ P).ncard * (bridge d (m - k₁) ∩ P).ncard := by
  classical
  let S_red := (bridge d m ∩ P) \ (irrBridge d m ∩ P)
  have hfin := (finite_bridge d m).subset (Set.inter_subset_left (t := @P m))
  have hcard1 : (bridge d m ∩ P).ncard ≤ (irrBridge d m ∩ P).ncard + S_red.ncard := by
    have hun : bridge d m ∩ P ⊆ (irrBridge d m ∩ P) ∪ S_red := by
      intro w hw
      by_cases h : w ∈ irrBridge d m ∩ P
      · exact Or.inl h
      · exact Or.inr ⟨hw, h⟩
    exact le_trans (Set.ncard_le_ncard hun ((finite_irrBridge d m |>.subset (Set.inter_subset_left (t := @P m))).union
      (hfin.subset Set.sdiff_subset))) (Set.ncard_union_le _ _)
  refine le_trans hcard1 (Nat.add_le_add_left ?_ _)
  -- Every `w ∈ S_red` has a smallest cut time `k₁ ∈ Icc 1 (m - 1)`!
  let cutSet (w : Fin (m + 1) → Fin d → ℤ) : Finset ℕ :=
    (Finset.Icc 1 (m - 1)).filter (fun k => isCutTime w k)
  have hcut_ne : ∀ w ∈ S_red, (cutSet w).Nonempty := by
    rintro w ⟨⟨hwb, hwp⟩, hnot_irr⟩
    have hex : ∃ k, isCutTime w k := by
      by_contra hnone
      rw [not_exists] at hnone
      exact hnot_irr ⟨⟨hwb, hm, hnone⟩, hwp⟩
    obtain ⟨k, hk⟩ := hex
    have hk_bounds := hk.choose
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_bounds.1, by omega⟩, hk⟩⟩
  let S_fib (k₁ : ℕ) : Set (Fin (m + 1) → Fin d → ℤ) :=
    {w ∈ S_red | ∃ hne : (cutSet w).Nonempty, (cutSet w).min' hne = k₁}
  have hcov : S_red ⊆ ⋃ k₁ ∈ (Finset.Icc 1 (m - 1) : Set ℕ), S_fib k₁ := by
    intro w hw
    have hne := hcut_ne w hw
    let k₁ := (cutSet w).min' hne
    have hk₁_mem : k₁ ∈ Finset.Icc 1 (m - 1) :=
      (Finset.mem_filter.mp ((cutSet w).min'_mem hne)).1
    exact Set.mem_biUnion (Finset.mem_coe.mpr hk₁_mem) ⟨hw, hne, rfl⟩
  have hunion : S_red.ncard ≤ ∑ k₁ ∈ Finset.Icc 1 (m - 1), (S_fib k₁).ncard := by
    calc S_red.ncard
        ≤ (⋃ k₁ ∈ (Finset.Icc 1 (m - 1) : Set ℕ), S_fib k₁).ncard :=
          Set.ncard_le_ncard hcov
            ((Finset.Icc 1 (m - 1)).finite_toSet.biUnion fun _ _ => hfin.subset fun _ h => h.1.1)
      _ ≤ ∑ k₁ ∈ Finset.Icc 1 (m - 1), (S_fib k₁).ncard := ncard_biUnion_finset_le _ _
  refine le_trans hunion (Finset.sum_le_sum fun k₁ hk₁_mem => ?_)
  have hk₁_b := Finset.mem_Icc.mp hk₁_mem
  have hsplit : m = k₁ + (m - k₁) := by omega
  let φ : (Fin (m + 1) → Fin d → ℤ) →
      (Fin (k₁ + 1) → Fin d → ℤ) × (Fin (m - k₁ + 1) → Fin d → ℤ) :=
    fun w => (walkHead (castWalk hsplit w), walkTail (castWalk hsplit w))
  have hφ_maps : Set.MapsTo φ (S_fib k₁)
      ((irrBridge d k₁ ∩ P) ×ˢ (bridge d (m - k₁) ∩ P)) := by
    rintro w ⟨⟨⟨hwb, hwp⟩, _⟩, hne, hminEq⟩
    have hk₁_in : k₁ ∈ cutSet w := hminEq ▸ (cutSet w).min'_mem hne
    have hcut : isCutTime w k₁ := (Finset.mem_filter.mp hk₁_in).2
    have hmin : ∀ k' < k₁, ¬ isCutTime w k' := by
      intro k' hk' hcut'
      have hk'_in : k' ∈ cutSet w :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hcut'.choose.1, by omega⟩, hcut'⟩
      have hle := (cutSet w).min'_le k' hk'_in
      omega
    obtain ⟨hH_irr, hT_br⟩ := split_at_min_cutTime hwb hcut hmin
    have hw'_P : castWalk hsplit w ∈ P := hP_cast hsplit hwp
    exact ⟨⟨hH_irr, hP_head hw'_P⟩, ⟨hT_br, hP_tail hk₁_b.1 hw'_P⟩⟩
  have hφ_inj : Set.InjOn φ (S_fib k₁) := by
    intro w₁ _ w₂ _ hEq
    have hH : walkHead (castWalk hsplit w₁) = walkHead (castWalk hsplit w₂) := congrArg Prod.fst hEq
    have hT : walkTail (castWalk hsplit w₁) = walkTail (castWalk hsplit w₂) := congrArg Prod.snd hEq
    ext k i
    by_cases hk : k.1 ≤ k₁
    · have := congrFun (congrFun hH ⟨k.1, Nat.lt_succ_of_le hk⟩) i
      simpa [walkHead, castWalk] using this
    · have h1 := congrFun (congrFun hT ⟨k.1 - k₁, by omega⟩) i
      have h2 := congrFun (congrFun hH ⟨k₁, Nat.lt_succ_self k₁⟩) i
      simp only [walkTail, walkHead, castWalk, Pi.sub_apply] at h1 h2
      have hidx : (⟨k₁ + (k.1 - k₁), by omega⟩ : Fin (m + 1)) = k := Fin.ext (by dsimp; omega)
      rw [hidx] at h1
      omega
  have hprod_fin := ((finite_irrBridge d k₁).subset (Set.inter_subset_left (t := @P k₁))).prod
    ((finite_bridge d (m - k₁)).subset (Set.inter_subset_left (t := @P (m - k₁))))
  have hle := Set.ncard_le_ncard_of_injOn φ hφ_maps hφ_inj hprod_fin
  rw [Set.ncard_prod] at hle
  exact hle

/-- **Fundamental Irreducible-Bridge Renewal Bound (`∑_{m=1}^N iCount d m * μ^{-m} ≤ 1`)**:
    Proved purely via finite sums in `ℝ`! -/
lemma sum_iCount_inv_mu_le_one (hd : 2 ≤ d) {μ : ℝ}
    (hμ : Tendsto (fun n : ℕ => (count d n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ)) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (iCount d m : ℝ) * (1 / μ) ^ m ≤ 1 := by
  have hμ2 : 2 ≤ μ := two_le_mu hd hμ
  have hμ_pos : 0 < μ := by linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp
  -- Step 1: For every `z ∈ (0, 1 / μ)` and every `M : ℕ`,
  -- `(∑_{k=1}^N i_k z^k) * (∑_{r=0}^M b_r z^r) ≤ (∑_{m=0}^{M + N} b_m z^m) - 1`.
  have hconv_z : ∀ {z : ℝ}, 0 ≤ z → ∀ M : ℕ,
      (∑ k ∈ Finset.Icc 1 N, (iCount d k : ℝ) * z ^ k) *
      (∑ r ∈ Finset.range (M + 1), (bCount d r : ℝ) * z ^ r) ≤
      (∑ m ∈ Finset.Icc 1 (M + N), (bCount d m : ℝ) * z ^ m) := by
    intro z hz M
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    -- Group `(k, r) ∈ Icc 1 N × range (M + 1)` by `m = k + r ∈ Icc 1 (M + N)`!
    have hmaps : ∀ p ∈ Finset.Icc 1 N ×ˢ Finset.range (M + 1),
        p.1 + p.2 ∈ Finset.Icc 1 (M + N) := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp ⊢
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun m hm_mem => ?_
    have hm_b := Finset.mem_Icc.mp hm_mem
    -- For fixed `m ≥ 1`, every `(k, r)` with `k + r = m` has either `r = 0` (`k = m`) or `1 ≤ k ≤ m - 1` (`r = m - k`)!
    have hsub_m : ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.range (M + 1)) with p.1 + p.2 = m,
        ((iCount d p.1 : ℝ) * z ^ p.1) * ((bCount d p.2 : ℝ) * z ^ p.2) ≤
        ((iCount d m : ℝ) +
          ∑ k ∈ Finset.Icc 1 (m - 1), (iCount d k : ℝ) * (bCount d (m - k) : ℝ)) * z ^ m := by
      have hterm_eq : ∀ p ∈ Finset.filter (fun p => p.1 + p.2 = m)
          (Finset.Icc 1 N ×ˢ Finset.range (M + 1)),
          ((iCount d p.1 : ℝ) * z ^ p.1) * ((bCount d p.2 : ℝ) * z ^ p.2) =
          ((iCount d p.1 : ℝ) * (bCount d (m - p.1) : ℝ)) * z ^ m := by
        intro p hp
        have hsum : p.1 + p.2 = m := (Finset.mem_filter.mp hp).2
        have hsub_p : m - p.1 = p.2 := by omega
        rw [hsub_p, ← hsum, pow_add]
        ring
      rw [Finset.sum_congr rfl hterm_eq]
      -- Inject fiber into `Icc 1 m` via `p ↦ p.1`!
      have hinj_proj : ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.range (M + 1)) with p.1 + p.2 = m,
          ((iCount d p.1 : ℝ) * (bCount d (m - p.1) : ℝ)) * z ^ m ≤
          ∑ k ∈ Finset.Icc 1 m, ((iCount d k : ℝ) * (bCount d (m - k) : ℝ)) * z ^ m := by
        let F := Finset.filter (fun p => p.1 + p.2 = m) (Finset.Icc 1 N ×ˢ Finset.range (M + 1))
        have hF_inj : Set.InjOn Prod.fst (F : Set (ℕ × ℕ)) := by
          intro p₁ hp₁ p₂ hp₂ hfst
          have h1 : p₁.1 + p₁.2 = m := (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.1 + p₂.2 = m := (Finset.mem_filter.mp hp₂).2
          ext; exact hfst; omega
        change ∑ p ∈ F, ((iCount d p.1 : ℝ) * (bCount d (m - p.1) : ℝ)) * z ^ m ≤ _
        rw [← Finset.sum_image (f := fun k => ((iCount d k : ℝ) * (bCount d (m - k) : ℝ)) * z ^ m) hF_inj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
        have hp' := Finset.mem_filter.mp hp
        have hp_prod := Finset.mem_product.mp hp'.1
        have hp1 := Finset.mem_Icc.mp hp_prod.1
        exact Finset.mem_Icc.mpr ⟨hp1.1, by omega⟩
      refine le_trans hinj_proj ?_
      have hIcc_m : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_m : m ∉ Finset.Icc 1 (m - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hIcc_m, Finset.sum_insert hnot_m, Nat.sub_self, bCount_zero]
      simp [Finset.sum_mul, add_mul]
    refine le_trans hsub_m ?_
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hz m)
    exact_mod_cast iCount_add_conv_le_bCount m hm_b.1
  -- Step 2: For every `z ∈ (0, 1 / μ)`, `∑_{k=1}^N i_k z^k < 1` (hence `≤ 1`)!
  have hle_z : ∀ t : ℝ, 0 < t → t < 1 →
      ∑ k ∈ Finset.Icc 1 N, (iCount d k : ℝ) * (t / μ) ^ k ≤ 1 := by
    intro t ht0 ht1
    by_contra hgt1
    rw [not_le] at hgt1
    let z := t / μ
    have hz0 : 0 ≤ z := by positivity
    let B_sum (K : ℕ) : ℝ := ∑ r ∈ Finset.range (K + 1), (bCount d r : ℝ) * z ^ r
    -- By induction on `q : ℕ`, `B_sum (q * N) ≥ q + 1`!
    have hgrow : ∀ q : ℕ, (q + 1 : ℝ) ≤ B_sum (q * N) := by
      intro q
      induction q with
      | zero =>
        simp [B_sum, bCount_zero]
      | succ q ih =>
        have hstep := hconv_z hz0 (q * N)
        have hB_split : B_sum ((q + 1) * N) =
            1 + ∑ m ∈ Finset.Icc 1 (q * N + N), (bCount d m : ℝ) * z ^ m := by
          dsimp [B_sum]
          rw [show (q + 1) * N = q * N + N by ring, Finset.sum_range_succ']
          simp only [bCount_zero, Nat.cast_one, pow_zero, mul_one, add_comm (1 : ℝ)]
          congr 1
          have hbij : Finset.Icc 1 (q * N + N) = (Finset.range (q * N + N)).image (· + 1) := by
            ext m
            simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            exact ⟨fun ⟨h1, h2⟩ => ⟨m - 1, by omega, by omega⟩, fun ⟨j, hj, hjm⟩ => by omega⟩
          rw [hbij, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
        rw [hB_split]
        have hB_nn : 0 ≤ B_sum (q * N) := Finset.sum_nonneg fun _ _ => by positivity
        have h1 : 1 * B_sum (q * N) ≤
            (∑ k ∈ Finset.Icc 1 N, (iCount d k : ℝ) * z ^ k) * B_sum (q * N) :=
          mul_le_mul_of_nonneg_right (le_of_lt hgt1) hB_nn
        change (∑ k ∈ Finset.Icc 1 N, (iCount d k : ℝ) * z ^ k) * B_sum (q * N) ≤ _ at hstep
        push_cast
        linarith
    -- On the other hand, `b_r ≤ μ^r` implies `B_sum K ≤ 1 / (1 - t)` for all `K`!
    have hub : ∀ K : ℕ, B_sum K ≤ 1 / (1 - t) := by
      intro K
      have hle_t : B_sum K ≤ ∑ r ∈ Finset.range (K + 1), t ^ r := by
        refine Finset.sum_le_sum fun r _ => ?_
        calc (bCount d r : ℝ) * z ^ r ≤ μ ^ r * (t / μ) ^ r :=
            mul_le_mul_of_nonneg_right (bCount_le_mu_pow hd hμ r) (pow_nonneg hz0 r)
          _ = t ^ r := by rw [← mul_pow, mul_div_cancel₀ _ (ne_of_gt hμ_pos)]
      refine le_trans hle_t ?_
      have hgs : (1 - t) * ∑ r ∈ Finset.range (K + 1), t ^ r = 1 - t ^ (K + 1) := by
        simpa [mul_comm] using mul_neg_geom_sum t (K + 1)
      have h1mt : 0 < 1 - t := by linarith
      rw [le_div_iff₀' h1mt, hgs]
      linarith [pow_nonneg (le_of_lt ht0) (K + 1)]
    -- Take `q = Nat.ceil (1 / (1 - t)) + 1` for immediate contradiction!
    let q := Nat.ceil (1 / (1 - t)) + 1
    have hq1 : 1 / (1 - t) < (q + 1 : ℝ) := by
      have : (1 / (1 - t)) ≤ (Nat.ceil (1 / (1 - t)) : ℝ) := Nat.le_ceil _
      push_cast [q]
      linarith
    linarith [hgrow q, hub (q * N)]
  -- Step 3: Let `t_j = 1 - 1 / (j + 2) → 1` as `j → ∞`!
  let tseq (j : ℕ) : ℝ := 1 - 1 / ((j : ℝ) + 2)
  have ht_lim : Tendsto tseq atTop (𝓝 1) := by
    have h0 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr fun j => by
        simp [Function.comp]; ring_nf
    simpa [tseq] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hpoly_lim : Tendsto
      (fun j : ℕ => ∑ k ∈ Finset.Icc 1 N, (iCount d k : ℝ) * (tseq j / μ) ^ k)
      atTop (𝓝 (∑ k ∈ Finset.Icc 1 N, (iCount d k : ℝ) * (1 / μ) ^ k)) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    exact tendsto_const_nhds.mul ((ht_lim.div_const μ).pow k)
  refine le_of_tendsto hpoly_lim ?_
  filter_upwards with j
  have htj0 : 0 < tseq j := by
    dsimp [tseq]
    have : 1 / ((j : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    linarith
  have htj1 : tseq j < 1 := by
    dsimp [tseq]
    have : 0 < 1 / ((j : ℝ) + 2) := by positivity
    linarith
  exact hle_z (tseq j) htj0 htj1

/-! ### Explicit Irreducible Bridge `irrStar d` Containing `p_V` at `t = 2` -/

def LStar (d : ℕ) : ℕ := LV d + 12

def irrStar (d : ℕ) (hd : 3 ≤ d) [NeZero d] : Fin (LStar d + 1) → Fin d → ℤ :=
  fun s =>
    if s.1 ≤ 2 then (s.1 : ℤ) • stdBasis d 0
    else if hs : s.1 ≤ 2 + LV d then
      (2 : ℤ) • stdBasis d 0 +
        patWalk d (mV d) ⟨s.1 - 2, by have : LV d = 2 * mV d + 1 := rfl; omega⟩
    else if s.1 ≤ LV d + 7 then
      (((LV d + 8 - s.1 : ℕ) : ℤ)) • stdBasis d 0 - stdBasis d ⟨1, by omega⟩
    else
      (((s.1 - (LV d + 7) : ℕ) : ℤ)) • stdBasis d 0 - (2 : ℤ) • stdBasis d ⟨1, by omega⟩

lemma irrStar_seg0 {d : ℕ} (hd : 3 ≤ d) [NeZero d] {s : Fin (LStar d + 1)} (hs : s.1 ≤ 2) :
    irrStar d hd s = (s.1 : ℤ) • stdBasis d 0 := by
  simp only [irrStar, if_pos hs]

lemma irrStar_seg1 {d : ℕ} (hd : 3 ≤ d) [NeZero d] {s : Fin (LStar d + 1)}
    (hs1 : 2 < s.1) (hs2 : s.1 ≤ 2 + LV d) :
    irrStar d hd s =
      (2 : ℤ) • stdBasis d 0 +
        patWalk d (mV d) ⟨s.1 - 2, by have : LV d = 2 * mV d + 1 := rfl; omega⟩ := by
  have h1 : ¬ (s.1 ≤ 2) := by omega
  simp only [irrStar, if_neg h1, dif_pos hs2]

lemma irrStar_seg2 {d : ℕ} (hd : 3 ≤ d) [NeZero d] {s : Fin (LStar d + 1)}
    (hs2 : 2 + LV d < s.1) (hs3 : s.1 ≤ LV d + 7) :
    irrStar d hd s =
      (((LV d + 8 - s.1 : ℕ) : ℤ)) • stdBasis d 0 - stdBasis d ⟨1, by omega⟩ := by
  have h1 : ¬ (s.1 ≤ 2) := by omega
  have h2 : ¬ (s.1 ≤ 2 + LV d) := by omega
  simp only [irrStar, if_neg h1, dif_neg h2, if_pos hs3]

lemma irrStar_seg3 {d : ℕ} (hd : 3 ≤ d) [NeZero d] {s : Fin (LStar d + 1)}
    (hs3 : LV d + 7 < s.1) :
    irrStar d hd s =
      (((s.1 - (LV d + 7) : ℕ) : ℤ)) • stdBasis d 0 - (2 : ℤ) • stdBasis d ⟨1, by omega⟩ := by
  have h1 : ¬ (s.1 ≤ 2) := by omega
  have h2 : ¬ (s.1 ≤ 2 + LV d) := by omega
  have h3 : ¬ (s.1 ≤ LV d + 7) := by omega
  simp only [irrStar, if_neg h1, dif_neg h2, if_neg h3]

lemma irrStar_mem_irrBridge {d : ℕ} (hd : 3 ≤ d) [NeZero d] :
    irrStar d hd ∈ irrBridge d (LStar d) := by
  have hmV1 : 1 ≤ mV d := Nat.two_pow_pos _
  have hLV_def : LV d = 2 * mV d + 1 := rfl
  have hLStar_def : LStar d = LV d + 12 := rfl
  have hpV_br := patWalk_mem_bridgeSpan (d := d) (m := mV d) (by omega) hmV1 le_rfl
  have he₀_0 : stdBasis d (0 : Fin d) (0 : Fin d) = 1 := by simp [stdBasis]
  have he₀_1 : stdBasis d (0 : Fin d) (⟨1, by omega⟩ : Fin d) = 0 := by
    have : (⟨1, by omega⟩ : Fin d) ≠ 0 := fun h => by have := congrArg Fin.val h; simp at this
    simp [stdBasis, this]
  have he₁_0 : stdBasis d (⟨1, by omega⟩ : Fin d) (0 : Fin d) = 0 := by
    have : (0 : Fin d) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
    simp [stdBasis, this]
  have he₁_1 : stdBasis d (⟨1, by omega⟩ : Fin d) (⟨1, by omega⟩ : Fin d) = 1 := by simp [stdBasis]
  -- Helper for coordinate `1` of `irrStar`: `≥ 0` on `[0, 2 + LV]`, `-1` on `(2 + LV, LV + 7]`, `-2` on `(LV + 7, LV + 12]`!
  have hcoord1 : ∀ s : Fin (LStar d + 1),
      (s.1 ≤ 2 + LV d → 0 ≤ irrStar d hd s ⟨1, by omega⟩) ∧
      (2 + LV d < s.1 ∧ s.1 ≤ LV d + 7 → irrStar d hd s ⟨1, by omega⟩ = -1) ∧
      (LV d + 7 < s.1 → irrStar d hd s ⟨1, by omega⟩ = -2) := by
    intro s
    refine ⟨?_, ?_, ?_⟩
    · intro hs
      by_cases hs2 : s.1 ≤ 2
      · rw [irrStar_seg0 hd hs2]
        simp [he₀_1]
      · rw [irrStar_seg1 hd (by omega) hs]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he₀_1, mul_zero, zero_add]
        have hs_gt2 : 0 < s.1 - 2 := by omega
        by_cases hr2m : s.1 - 2 ≤ 2 * mV d
        · have hbox : patWalk d (mV d) ⟨s.1 - 2, by omega⟩ ∈ patBox d := by
            have := (patOrient_mem_patBox_iff (d := d) (m := mV d)
              ⟨s.1 - 2, by omega⟩ true).mpr ⟨hs_gt2, hr2m⟩
            simpa [patOrient] using this
          have h1ne0 : (⟨1, by omega⟩ : Fin d) ≠ 0 := fun h => by
            have := congrArg Fin.val h; simp at this
          rcases hbox.2 ⟨1, by omega⟩ h1ne0 with h0 | h1
          · omega
          · omega
        · have hlast : (⟨s.1 - 2, by omega⟩ : Fin (2 * mV d + 2)) = Fin.last (2 * mV d + 1) :=
            Fin.ext (by change s.1 - 2 = 2 * mV d + 1; omega)
          rw [hlast, patWalk_last]
          simp [consCoord]
    · rintro ⟨hlo, hhi⟩
      rw [irrStar_seg2 hd hlo hhi]
      simp [he₀_1, he₁_1]
    · intro hlo
      rw [irrStar_seg3 hd hlo]
      simp [he₀_1, he₁_1]
  -- Helper for coordinate `0` of `irrStar`
  have hcoord0 : ∀ s : Fin (LStar d + 1),
      (s.1 = 0 → irrStar d hd s 0 = 0) ∧
      (0 < s.1 → 1 ≤ irrStar d hd s 0 ∧ irrStar d hd s 0 ≤ 5) := by
    intro s
    refine ⟨fun hs0 => by rw [irrStar_seg0 hd (by omega), hs0]; simp, fun hpos => ?_⟩
    by_cases hs2 : s.1 ≤ 2
    · rw [irrStar_seg0 hd hs2]
      simp only [Pi.smul_apply, smul_eq_mul, he₀_0, mul_one]
      omega
    · by_cases hsLV : s.1 ≤ 2 + LV d
      · rw [irrStar_seg1 hd (by omega) hsLV]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he₀_0, mul_one]
        have ⟨hp_lo, hp_hi⟩ := hpV_br.1.2 ⟨s.1 - 2, by omega⟩ (by change 0 < s.1 - 2; omega)
        rw [hpV_br.2] at hp_hi
        omega
      · by_cases hs7 : s.1 ≤ LV d + 7
        · rw [irrStar_seg2 hd (by omega) hs7]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he₀_0, he₁_0, mul_one, sub_zero]
          omega
        · have hs_max : s.1 ≤ LV d + 12 := by have := s.2; omega
          rw [irrStar_seg3 hd (by omega)]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he₀_0, he₁_0, mul_one, mul_zero, sub_zero]
          omega
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, by omega, ?_⟩
  · -- `irrStar 0 = 0`
    rw [irrStar_seg0 hd (by simp)]
    simp
  · -- `Function.Injective (irrStar d hd)`
    intro a b hab
    have ha1 := hcoord1 a
    have hb1 := hcoord1 b
    have h1_eq := congrFun hab ⟨1, by omega⟩
    have h0_eq := congrFun hab 0
    by_cases ha_A : a.1 ≤ 2 + LV d
    · have hb_A : b.1 ≤ 2 + LV d := by
        by_contra hnot
        by_cases hb_B : b.1 ≤ LV d + 7
        · have := ha1.1 ha_A; have := hb1.2.1 ⟨by omega, hb_B⟩; omega
        · have := ha1.1 ha_A; have := hb1.2.2 (by omega); omega
      by_cases ha2 : a.1 ≤ 2 <;> by_cases hb2 : b.1 ≤ 2
      · rw [irrStar_seg0 hd ha2, irrStar_seg0 hd hb2] at h0_eq
        simp only [Pi.smul_apply, smul_eq_mul, he₀_0, mul_one] at h0_eq
        exact Fin.ext (by omega)
      · exfalso
        have ha_0 : irrStar d hd a 0 ≤ 2 := by
          rw [irrStar_seg0 hd ha2]
          simp only [Pi.smul_apply, smul_eq_mul, he₀_0, mul_one]; omega
        have hb_0 : 3 ≤ irrStar d hd b 0 := by
          rw [irrStar_seg1 hd (by omega) hb_A]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he₀_0, mul_one]
          have := (hpV_br.1.2 ⟨b.1 - 2, by omega⟩ (by change 0 < b.1 - 2; omega)).1
          omega
        omega
      · exfalso
        have hb_0 : irrStar d hd b 0 ≤ 2 := by
          rw [irrStar_seg0 hd hb2]
          simp only [Pi.smul_apply, smul_eq_mul, he₀_0, mul_one]; omega
        have ha_0 : 3 ≤ irrStar d hd a 0 := by
          rw [irrStar_seg1 hd (by omega) ha_A]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he₀_0, mul_one]
          have := (hpV_br.1.2 ⟨a.1 - 2, by omega⟩ (by change 0 < a.1 - 2; omega)).1
          omega
        omega
      · rw [irrStar_seg1 hd (by omega) ha_A, irrStar_seg1 hd (by omega) hb_A] at hab
        have hpEq : patWalk d (mV d) ⟨a.1 - 2, by omega⟩ =
            patWalk d (mV d) ⟨b.1 - 2, by omega⟩ := by
          ext i; have hi := congrFun hab i; simp only [Pi.add_apply] at hi; omega
        have := Fin.mk.inj (hpV_br.1.1.2.1 hpEq)
        exact Fin.ext (by omega)
    · by_cases ha_B : a.1 ≤ LV d + 7
      · have hb_B : 2 + LV d < b.1 ∧ b.1 ≤ LV d + 7 := by
          have := ha1.2.1 ⟨by omega, ha_B⟩
          by_cases h1 : b.1 ≤ 2 + LV d
          · have := hb1.1 h1; omega
          · by_cases h2 : b.1 ≤ LV d + 7
            · exact ⟨by omega, h2⟩
            · have := hb1.2.2 (by omega); omega
        rw [irrStar_seg2 hd (by omega) ha_B, irrStar_seg2 hd hb_B.1 hb_B.2] at h0_eq
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he₀_0, he₁_0, mul_one, sub_zero] at h0_eq
        exact Fin.ext (by omega)
      · have hb_C : LV d + 7 < b.1 := by
          have := ha1.2.2 (by omega)
          by_cases h1 : b.1 ≤ 2 + LV d
          · have := hb1.1 h1; omega
          · by_cases h2 : b.1 ≤ LV d + 7
            · have := hb1.2.1 ⟨by omega, h2⟩; omega
            · omega
        rw [irrStar_seg3 hd (by omega), irrStar_seg3 hd hb_C] at h0_eq
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he₀_0, he₁_0, mul_one, mul_zero, sub_zero] at h0_eq
        exact Fin.ext (by omega)
  · -- Unit `ℓ¹`-steps
    intro j
    by_cases hj1 : j.1 < 2
    · have hs : j.succ.1 ≤ 2 := by rw [Fin.val_succ]; omega
      have hc : j.castSucc.1 ≤ 2 := by rw [Fin.val_castSucc]; omega
      have hdiff : ∀ i, irrStar d hd j.succ i - irrStar d hd j.castSucc i = stdBasis d 0 i := by
        intro i
        rw [irrStar_seg0 hd hs, irrStar_seg0 hd hc]
        simp only [Pi.smul_apply, smul_eq_mul, Fin.val_succ, Fin.val_castSucc]
        push_cast; ring
      simp_rw [hdiff]; exact l1_stdBasis d 0
    · by_cases hj2 : j.1 < 2 + LV d
      · have hs_val : irrStar d hd j.succ =
            (2 : ℤ) • stdBasis d 0 + patWalk d (mV d) ⟨j.1 + 1 - 2, by omega⟩ := by
          rw [irrStar_seg1 hd (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; omega)]
          exact congrArg ((2 : ℤ) • stdBasis d 0 + ·)
            (congrArg (patWalk d (mV d)) (Fin.ext (by change j.succ.1 - 2 = j.1 + 1 - 2; rw [Fin.val_succ])))
        have hc_val : irrStar d hd j.castSucc =
            (2 : ℤ) • stdBasis d 0 + patWalk d (mV d) ⟨j.1 - 2, by omega⟩ := by
          by_cases hjeq2 : j.1 = 2
          · rw [irrStar_seg0 hd (by rw [Fin.val_castSucc]; omega)]
            have h0 : (⟨j.1 - 2, by omega⟩ : Fin (2 * mV d + 2)) = 0 :=
              Fin.ext (by change j.1 - 2 = 0; omega)
            rw [h0, patWalk_zero, add_zero, Fin.val_castSucc, hjeq2]; rfl
          · rw [irrStar_seg1 hd (by rw [Fin.val_castSucc]; omega) (by rw [Fin.val_castSucc]; omega)]
            exact congrArg ((2 : ℤ) • stdBasis d 0 + ·)
              (congrArg (patWalk d (mV d)) (Fin.ext (by change j.castSucc.1 - 2 = j.1 - 2; rw [Fin.val_castSucc])))
        have hdiff : ∀ i, irrStar d hd j.succ i - irrStar d hd j.castSucc i =
            patWalk d (mV d) (⟨j.1 - 2, by omega⟩ : Fin (2 * mV d + 1)).succ i -
            patWalk d (mV d) (⟨j.1 - 2, by omega⟩ : Fin (2 * mV d + 1)).castSucc i := by
          intro i
          rw [hs_val, hc_val]
          simp only [Pi.add_apply]
          have h1 : (⟨j.1 + 1 - 2, by omega⟩ : Fin (2 * mV d + 2)) =
              (⟨j.1 - 2, by omega⟩ : Fin (2 * mV d + 1)).succ :=
            Fin.ext (by change j.1 + 1 - 2 = j.1 - 2 + 1; omega)
          have h2 : (⟨j.1 - 2, by omega⟩ : Fin (2 * mV d + 2)) =
              (⟨j.1 - 2, by omega⟩ : Fin (2 * mV d + 1)).castSucc := Fin.ext rfl
          rw [h1, h2]; ring
        simp_rw [hdiff]
        exact hpV_br.1.1.2.2 ⟨j.1 - 2, by omega⟩
      · by_cases hj3 : j.1 = 2 + LV d
        · -- Step `(5, 0) → (5, -1)`: difference is `-e₁`!
          have hdiff : ∀ i, irrStar d hd j.succ i - irrStar d hd j.castSucc i =
              -stdBasis d ⟨1, by omega⟩ i := by
            intro i
            rw [irrStar_seg2 hd (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; omega),
              irrStar_seg1 hd (by rw [Fin.val_castSucc]; omega) (by rw [Fin.val_castSucc]; omega)]
            have h1 : (⟨j.castSucc.1 - 2, by rw [Fin.val_castSucc]; omega⟩ : Fin (2 * mV d + 2)) =
                Fin.last (2 * mV d + 1) :=
              Fin.ext (by change j.1 - 2 = 2 * mV d + 1; omega)
            have h2 : LV d + 8 - j.succ.1 = 5 := by rw [Fin.val_succ]; omega
            have h3 : consCoord (d := d) 3 0 = (3 : ℤ) • stdBasis d 0 := by
              ext r
              by_cases hr : r = 0
              · subst hr; simp [consCoord, stdBasis]
              · have hr0 : r.1 ≠ 0 := fun h => hr (Fin.ext h)
                simp [consCoord, stdBasis, hr, hr0]
            rw [h1, patWalk_last, h2, h3]
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            push_cast; ring
          simp_rw [hdiff]
          exact l1_neg_stdBasis d ⟨1, by omega⟩
        · by_cases hj4 : j.1 < LV d + 7
          · -- Steps along `z_1 = -1`: difference is `-e₀`!
            have hdiff : ∀ i, irrStar d hd j.succ i - irrStar d hd j.castSucc i =
                -stdBasis d 0 i := by
              intro i
              rw [irrStar_seg2 hd (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; omega),
                irrStar_seg2 hd (by rw [Fin.val_castSucc]; omega) (by rw [Fin.val_castSucc]; omega)]
              simp only [Fin.val_succ, Fin.val_castSucc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              have hsub : ((LV d + 8 - (j.1 + 1) : ℕ) : ℤ) = ((LV d + 8 - j.1 : ℕ) : ℤ) - 1 := by
                omega
              rw [hsub]; ring
            simp_rw [hdiff]
            exact l1_neg_stdBasis d 0
          · by_cases hj5 : j.1 = LV d + 7
            · -- Step `(1, -1) → (1, -2)`: difference is `-e₁`!
              have hdiff : ∀ i, irrStar d hd j.succ i - irrStar d hd j.castSucc i =
                  -stdBasis d ⟨1, by omega⟩ i := by
                intro i
                rw [irrStar_seg3 hd (by rw [Fin.val_succ]; omega),
                  irrStar_seg2 hd (by rw [Fin.val_castSucc]; omega) (by rw [Fin.val_castSucc]; omega)]
                have h1 : j.succ.1 - (LV d + 7) = 1 := by rw [Fin.val_succ]; omega
                have h2 : LV d + 8 - j.castSucc.1 = 1 := by rw [Fin.val_castSucc]; omega
                rw [h1, h2]
                simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                push_cast; ring
              simp_rw [hdiff]
              exact l1_neg_stdBasis d ⟨1, by omega⟩
            · -- Steps along `z_1 = -2`: difference is `+e₀`!
              have hdiff : ∀ i, irrStar d hd j.succ i - irrStar d hd j.castSucc i =
                  stdBasis d 0 i := by
                intro i
                rw [irrStar_seg3 hd (by rw [Fin.val_succ]; omega),
                  irrStar_seg3 hd (by rw [Fin.val_castSucc]; omega)]
                simp only [Fin.val_succ, Fin.val_castSucc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                have hsub : ((j.1 + 1 - (LV d + 7) : ℕ) : ℤ) = ((j.1 - (LV d + 7) : ℕ) : ℤ) + 1 := by
                  omega
                rw [hsub]; ring
              simp_rw [hdiff]
              exact l1_stdBasis d 0
  · -- Bridge condition: `0 < irrStar s 0 ≤ irrStar (Fin.last (LStar d)) 0 = 5`
    intro s hs
    have hlast5 : irrStar d hd (Fin.last (LStar d)) 0 = 5 := by
      rw [irrStar_seg3 hd (by simp [Fin.last]; omega)]
      simp only [Fin.val_last, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he₀_0, he₁_0,
        mul_one, mul_zero, sub_zero]
      omega
    rw [hlast5]
    have ⟨hlo, hhi⟩ := (hcoord0 s).2 hs
    exact ⟨by omega, hhi⟩
  · -- No cut time `1 ≤ k < LStar d`!
    intro k ⟨⟨hk1, hkmax⟩, hle_k, hgt_k⟩
    by_cases hk7 : k < LV d + 7
    · -- Compare with `j = LV d + 7` (`irrStar j 0 = 1`)!
      let j7 : Fin (LStar d + 1) := ⟨LV d + 7, by omega⟩
      have h1 := hgt_k j7 hk7
      have hj_val : irrStar d hd j7 0 = 1 := by
        rw [irrStar_seg2 hd (by change 2 + LV d < LV d + 7; omega) (by change LV d + 7 ≤ LV d + 7; omega)]
        change (((LV d + 8 - (LV d + 7) : ℕ) : ℤ)) * stdBasis d 0 0 - stdBasis d ⟨1, _⟩ 0 = 1
        rw [he₀_0, he₁_0]; omega
      have hk_lo := ((hcoord0 ⟨k, by omega⟩).2 (by change 0 < k; omega)).1
      omega
    · -- `LV d + 7 ≤ k ≤ LV d + 11`: compare with `i = 2 + LV d < k` (`irrStar i 0 = 5`)!
      let i2 : Fin (LStar d + 1) := ⟨2 + LV d, by omega⟩
      have h1 := hle_k i2 (by change 2 + LV d ≤ k; omega)
      have hi_val : irrStar d hd i2 0 = 5 := by
        rw [irrStar_seg1 hd (by change 2 < 2 + LV d; omega) (by change 2 + LV d ≤ 2 + LV d; omega)]
        have hidx : (⟨i2.1 - 2, by change 2 + LV d - 2 < 2 * mV d + 2; omega⟩ : Fin (2 * mV d + 2)) =
            Fin.last (2 * mV d + 1) := Fin.ext (by change 2 + LV d - 2 = 2 * mV d + 1; omega)
        rw [hidx, patWalk_last]
        simp [he₀_0, consCoord]
      have hk_le4 : irrStar d hd ⟨k, by omega⟩ 0 ≤ 4 := by
        by_cases hkeq : k = LV d + 7
        · rw [irrStar_seg2 hd (by change 2 + LV d < k; omega) (by change k ≤ LV d + 7; omega)]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he₀_0, he₁_0, mul_one, sub_zero]
          omega
        · rw [irrStar_seg3 hd (by change LV d + 7 < k; omega)]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he₀_0, he₁_0, mul_one, mul_zero, sub_zero]
          omega
      omega

end IrreducibleBridges

/-! ### Kesten's Pattern Theorem for `tauVSet` -/

/-- `w` contains a translate of `patOrient d (mV d) dir` as a contiguous subwalk at start index `t`. -/
def hasSubPatV (d : ℕ) {n : ℕ} (w : Fin (n + 1) → Fin d → ℤ) (t : ℕ) : Prop :=
  ∃ (ht : t + LV d ≤ n) (x : Fin d → ℤ) (dir : Bool),
    ∀ r : Fin (LV d + 1), w ⟨t + r.1, by omega⟩ = x + patOrient d (mV d) dir r

def avoidsPV0 (d : ℕ) {n : ℕ} : Set (Fin (n + 1) → Fin d → ℤ) :=
  {w | ∀ t : ℕ, ¬ hasSubPatV d w t}

def avoidsPV1 (d : ℕ) {n : ℕ} : Set (Fin (n + 1) → Fin d → ℤ) :=
  {w | ∀ t : ℕ, 1 ≤ t → ¬ hasSubPatV d w t}

lemma avoidsPV0_subset_avoidsPV1 (d n : ℕ) :
    (avoidsPV0 d : Set (Fin (n + 1) → Fin d → ℤ)) ⊆ avoidsPV1 d :=
  fun _ hw t _ => hw t

lemma tauVSet_empty_iff_avoidsPV0 {d n : ℕ} [NeZero d]
    {w : Fin (n + 1) → Fin d → ℤ} (hw : w ∈ saw d n) :
    tauVSet d w = ∅ ↔ w ∈ avoidsPV0 d := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h t ⟨ht, x, dir, hsub⟩
    exact h x ⟨t, dir, isOccAt_mV_of_subwalk hw x t dir ht hsub⟩
  · intro h x ⟨t, dir, ht, hsub, _⟩
    exact h t ⟨ht, x, dir, hsub⟩

lemma irrStar_not_mem_avoidsPV1 {d : ℕ} (hd : 3 ≤ d) [NeZero d] :
    irrStar d hd ∉ (avoidsPV1 d : Set (Fin (LStar d + 1) → Fin d → ℤ)) := by
  intro h
  have hLStar : 2 + LV d ≤ LStar d := by unfold LStar; omega
  refine h 2 (by norm_num) ⟨hLStar, (2 : ℤ) • stdBasis d 0, true, fun r => ?_⟩
  rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
  · have hreq : r = 0 := Fin.ext hr0
    subst hreq
    rw [irrStar_seg0 hd (by change 2 + 0 ≤ 2; omega)]
    have hp0 : patOrient d (mV d) true (0 : Fin (LV d + 1)) = 0 := patWalk_zero d (mV d)
    rw [hp0, add_zero]
    rfl
  · rw [irrStar_seg1 hd (by change 2 < 2 + r.1; omega) (by change 2 + r.1 ≤ 2 + LV d; omega)]
    simp only [patOrient, ↓reduceIte]
    exact congrArg ((2 : ℤ) • stdBasis d 0 + ·)
      (congrArg (patWalk d (mV d)) (Fin.ext (by change 2 + r.1 - 2 = r.1; omega)))

lemma refl0Walk_patOrient_mV {d : ℕ} [NeZero d] (dir : Bool) (r : Fin (LV d + 1)) :
    refl0Walk (d := d) (patOrient d (mV d) dir) r =
      consCoord (-3) 0 + patOrient d (mV d) (!dir) r := by
  ext i
  cases dir
  · -- `dir = false`, `!dir = true`
    simp only [refl0Walk, patOrient, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      Pi.add_apply]
    have hsym := patWalk_symm (d := d) (m := mV d) r i
    by_cases hi : i = 0
    · subst hi; simp at hsym ⊢; linarith
    · have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      simp [hi, hi0, consCoord] at hsym ⊢
      exact hsym
  · -- `dir = true`, `!dir = false`
    simp only [refl0Walk, patOrient, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
      Pi.add_apply]
    have hsym := patWalk_symm (d := d) (m := mV d) r i
    by_cases hi : i = 0
    · subst hi; simp at hsym ⊢; linarith
    · have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      simp [hi, hi0, consCoord] at hsym ⊢
      exact hsym.symm

lemma avoidsPV0_cast {d k₁ k₂ : ℕ} (h : k₁ = k₂) {w : Fin (k₁ + 1) → Fin d → ℤ}
    (hw : w ∈ avoidsPV0 d) : castWalk h w ∈ avoidsPV0 d := by
  subst h; exact hw

lemma avoidsPV1_cast {d k₁ k₂ : ℕ} (h : k₁ = k₂) {w : Fin (k₁ + 1) → Fin d → ℤ}
    (hw : w ∈ avoidsPV1 d) : castWalk h w ∈ avoidsPV1 d := by
  subst h; exact hw

lemma avoidsPV1_head {d k₁ k₂ : ℕ} {w : Fin (k₁ + k₂ + 1) → Fin d → ℤ}
    (hw : w ∈ avoidsPV1 d) : walkHead w ∈ avoidsPV1 d := by
  intro t ht1 ⟨ht, x, dir, hsub⟩
  exact hw t ht1 ⟨by omega, x, dir, fun r => by simpa [walkHead] using hsub r⟩

lemma avoidsPV1_tail {d k₁ k₂ : ℕ} {w : Fin (k₁ + k₂ + 1) → Fin d → ℤ}
    (hk₁ : 1 ≤ k₁) (hw : w ∈ avoidsPV1 d) : walkTail w ∈ avoidsPV0 d := by
  intro t ⟨ht, x, dir, hsub⟩
  refine hw (k₁ + t) (by omega) ⟨by omega, x + w ⟨k₁, by omega⟩, dir, fun r => ?_⟩
  have h1 := hsub r
  ext i
  have hi := congrFun h1 i
  simp only [walkTail, Pi.sub_apply, Pi.add_apply] at hi ⊢
  have hidx : (⟨k₁ + (t + r.1), by omega⟩ : Fin (k₁ + k₂ + 1)) = ⟨k₁ + t + r.1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx] at hi
  omega

lemma avoidsPV0_refl0 {d n : ℕ} [NeZero d] {w : Fin (n + 1) → Fin d → ℤ}
    (hw : w ∈ avoidsPV0 d) : refl0Walk w ∈ avoidsPV0 d := by
  intro t ⟨ht, x, dir, hsub⟩
  refine hw t ⟨ht, refl0Walk (fun _ : Fin 1 => x) 0 + consCoord (-3) 0, !dir, fun r => ?_⟩
  have h1 := hsub r
  ext i
  have hi := congrFun h1 i
  have hpat := congrFun (refl0Walk_patOrient_mV (d := d) (!dir) r) i
  simp only [Bool.not_not] at hpat
  by_cases hi0 : i = 0
  · subst hi0
    simp only [refl0Walk, ↓reduceIte, Pi.add_apply] at hi hpat ⊢
    omega
  · have hi0' : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
    simp only [refl0Walk, if_neg hi0, consCoord, dif_neg hi0', Pi.add_apply, Pi.zero_apply] at hi hpat ⊢
    omega

lemma avoidsPV1_tail_refl {d k₁ k₂ : ℕ} [NeZero d] {w : Fin (k₁ + k₂ + 1) → Fin d → ℤ}
    (hk₁ : 1 ≤ k₁) (hw : w ∈ avoidsPV1 d) : refl0Walk (walkTail w) ∈ avoidsPV1 d :=
  avoidsPV0_subset_avoidsPV1 d k₂ (avoidsPV0_refl0 (avoidsPV1_tail hk₁ hw))

lemma avoidsPV0_head {d k₁ k₂ : ℕ} {w : Fin (k₁ + k₂ + 1) → Fin d → ℤ}
    (hw : w ∈ avoidsPV0 d) : walkHead w ∈ avoidsPV0 d := by
  intro t ⟨ht, x, dir, hsub⟩
  exact hw t ⟨by omega, x, dir, fun r => by simpa [walkHead] using hsub r⟩

lemma avoidsPV0_tail {d k₁ k₂ : ℕ} {w : Fin (k₁ + k₂ + 1) → Fin d → ℤ}
    (hw : w ∈ avoidsPV0 d) : walkTail w ∈ avoidsPV0 d := by
  intro t ⟨ht, x, dir, hsub⟩
  refine hw (k₁ + t) ⟨by omega, x + w ⟨k₁, by omega⟩, dir, fun r => ?_⟩
  have h1 := hsub r
  ext i
  have hi := congrFun h1 i
  simp only [walkTail, Pi.sub_apply, Pi.add_apply] at hi ⊢
  have hidx : (⟨k₁ + (t + r.1), by omega⟩ : Fin (k₁ + k₂ + 1)) = ⟨k₁ + t + r.1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx] at hi
  omega

lemma avoidsPV0_revWalk {d m : ℕ} {w : Fin (m + 1) → Fin d → ℤ}
    (hw : w ∈ avoidsPV0 d) : revWalk w ∈ avoidsPV0 d := by
  intro t ⟨ht, x, dir, hsub⟩
  refine hw (m - t - LV d) ⟨by omega, x + w ⟨m, Nat.lt_succ_self m⟩, !dir, fun r => ?_⟩
  let r' : Fin (LV d + 1) := ⟨LV d - r.1, by omega⟩
  have h1 := hsub r'
  have hpat : patOrient d (mV d) dir r' = patOrient d (mV d) (!dir) r := by
    cases dir
    · simp only [patOrient, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      congr 1; ext; dsimp [r', LV]; omega
    · simp only [patOrient, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      congr 1
  rw [hpat] at h1
  ext i
  have hi := congrFun h1 i
  simp only [revWalk, r', Pi.sub_apply, Pi.add_apply] at hi ⊢
  have hidx : (⟨m - (t + (LV d - r.1)), by omega⟩ : Fin (m + 1)) = ⟨m - t - LV d + r.1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx] at hi
  omega

lemma leftHalfWalk_mem_avoidsPV1 {d n : ℕ} [NeZero d] {w : Fin (n + 1) → Fin d → ℤ}
    (hw : w ∈ avoidsPV0 d) (m : ℕ) (hm : m ≤ n) :
    leftHalfWalk w m hm ∈ avoidsPV1 d := by
  have htail := walkTail_one_leftHalfWalk w m hm
  have hrev : revWalk (walkHead (m := m) (n := n - m) (castWalk (by omega) w)) ∈ avoidsPV0 d :=
    avoidsPV0_revWalk (avoidsPV0_head (avoidsPV0_cast (by omega) hw))
  rw [← htail] at hrev
  intro t ht1 ⟨ht, x, dir, hsub⟩
  refine hrev (t - 1) ⟨by omega, x - leftHalfWalk w m hm ⟨1, by omega⟩, dir, fun r => ?_⟩
  have h1 := hsub r
  ext i
  have hi := congrFun h1 i
  simp only [walkTail, castWalk, Pi.sub_apply, Pi.add_apply] at hi ⊢
  have hidx : (⟨1 + (t - 1 + r.1), by omega⟩ : Fin (m + 2)) = ⟨t + r.1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx]
  omega

/-- Submultiplicativity of `0`-occurrence SAWs `c_n(0, pV)`. -/
noncomputable def countAvoid0 (d n : ℕ) : ℕ := (saw d n ∩ avoidsPV0 d).ncard

lemma countAvoid0_submult (d m n : ℕ) :
    countAvoid0 d (m + n) ≤ countAvoid0 d m * countAvoid0 d n := by
  unfold countAvoid0
  let f : (Fin (m + n + 1) → Fin d → ℤ) → (Fin (m + 1) → Fin d → ℤ) × (Fin (n + 1) → Fin d → ℤ) :=
    fun w => (walkHead w, walkTail w)
  have hmaps : Set.MapsTo f (saw d (m + n) ∩ avoidsPV0 d)
      ((saw d m ∩ avoidsPV0 d) ×ˢ (saw d n ∩ avoidsPV0 d)) :=
    fun w ⟨hw, ha⟩ => ⟨⟨walkHead_mem_saw hw, avoidsPV0_head ha⟩, ⟨walkTail_mem_saw hw, avoidsPV0_tail ha⟩⟩
  have hinj : Set.InjOn f (saw d (m + n) ∩ avoidsPV0 d) := by
    intro w₁ _ w₂ _ hEq
    have hH : walkHead w₁ = walkHead w₂ := congrArg Prod.fst hEq
    have hT : walkTail w₁ = walkTail w₂ := congrArg Prod.snd hEq
    ext k i
    by_cases hk : k.1 ≤ m
    · have := congrFun (congrFun hH ⟨k.1, Nat.lt_succ_of_le hk⟩) i
      simpa [walkHead] using this
    · have h1 := congrFun (congrFun hT ⟨k.1 - m, by omega⟩) i
      have h2 := congrFun (congrFun hH ⟨m, Nat.lt_succ_self m⟩) i
      simp only [walkTail, walkHead, Pi.sub_apply] at h1 h2
      have hidx : (⟨m + (k.1 - m), by omega⟩ : Fin (m + n + 1)) = k := Fin.ext (by dsimp; omega)
      rw [hidx] at h1
      omega
  have hfin := ((finite_saw d m).subset (Set.inter_subset_left (t := avoidsPV0 d))).prod
    ((finite_saw d n).subset (Set.inter_subset_left (t := avoidsPV0 d)))
  have hle := Set.ncard_le_ncard_of_injOn f hmaps hinj hfin
  rw [Set.ncard_prod] at hle
  exact hle

/-- Uniform finite-sum bound `∑_{n=0}^N countAvoid0 d n * μ^{-n} ≤ μ * exp(2 * μ^(LStar d))` for ALL `N : ℕ`! -/
lemma sum_countAvoid0_inv_mu_bounded {d : ℕ} (hd : 3 ≤ d) [NeZero d] {μ : ℝ}
    (hμ : Tendsto (fun n : ℕ => (count d n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ)) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (countAvoid0 d n : ℝ) * (1 / μ) ^ n ≤
      μ * Real.exp (2 * μ ^ (LStar d)) := by
  have hμ2 : 2 ≤ μ := two_le_mu (by omega) hμ
  have hμ_pos : 0 < μ := by linarith
  -- Step 1: Bound `∑_{m=1}^K (bridge d m ∩ avoidsPV1 d).ncard * (1 / μ)^m ≤ μ^(LStar d)` for all `K`!
  have hb_avoid : ∀ K : ℕ,
      ∑ m ∈ Finset.Icc 1 K, ((bridge d m ∩ avoidsPV1 d).ncard : ℝ) * (1 / μ) ^ m ≤
        μ ^ (LStar d) := by
    intro K
    let M := max K (LStar d)
    have hKM : K ≤ M := le_max_left _ _
    have hLM : LStar d ≤ M := le_max_right _ _
    have hL_pos : 1 ≤ LStar d := by unfold LStar; omega
    -- First bound `∑_{k=1}^M (irrBridge d k ∩ avoidsPV1 d).ncard * (1 / μ)^k ≤ 1 - (1 / μ)^(LStar d)`
    have hirr_gap : ∑ k ∈ Finset.Icc 1 M, ((irrBridge d k ∩ avoidsPV1 d).ncard : ℝ) * (1 / μ) ^ k ≤
        1 - (1 / μ) ^ (LStar d) := by
      have htot := sum_iCount_inv_mu_le_one (d := d) (by omega) hμ M
      have hL_mem : LStar d ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hL_pos, hLM⟩
      -- At `k = LStar d`, `(irrBridge d (LStar d) ∩ avoidsPV1 d).ncard + 1 ≤ iCount d (LStar d)` because `irrStar ∉ avoidsPV1`!
      have hstrict : (irrBridge d (LStar d) ∩ avoidsPV1 d).ncard + 1 ≤ iCount d (LStar d) := by
        unfold iCount
        have hsub : insert (irrStar d hd) (irrBridge d (LStar d) ∩ avoidsPV1 d) ⊆
            irrBridge d (LStar d) := by
          intro w hw
          rcases Set.mem_insert_iff.mp hw with rfl | hw'
          · exact irrStar_mem_irrBridge hd
          · exact hw'.1
        have hnot : irrStar d hd ∉ irrBridge d (LStar d) ∩ avoidsPV1 d :=
          fun h => irrStar_not_mem_avoidsPV1 hd h.2
        have hEq : insert (irrStar d hd) (irrBridge d (LStar d) ∩ avoidsPV1 d) =
            {irrStar d hd} ∪ (irrBridge d (LStar d) ∩ avoidsPV1 d) := by ext; simp
        have hdisj : Disjoint ({irrStar d hd} : Set _) (irrBridge d (LStar d) ∩ avoidsPV1 d) := by
          simp [hnot]
        have hle := Set.ncard_le_ncard hsub (finite_irrBridge d (LStar d))
        rw [hEq, Set.ncard_union_eq hdisj (Set.finite_singleton _)
          ((finite_irrBridge d (LStar d)).subset (Set.inter_subset_left (t := avoidsPV1 d))),
          Set.ncard_singleton] at hle
        omega
      have hdiff_sum : ∑ k ∈ Finset.Icc 1 M, ((irrBridge d k ∩ avoidsPV1 d).ncard : ℝ) * (1 / μ) ^ k +
          (1 / μ) ^ (LStar d) ≤
          ∑ k ∈ Finset.Icc 1 M, (iCount d k : ℝ) * (1 / μ) ^ k := by
        have he1 := (Finset.add_sum_erase (Finset.Icc 1 M)
          (fun k => ((irrBridge d k ∩ avoidsPV1 d).ncard : ℝ) * (1 / μ) ^ k) hL_mem).symm
        have he2 := (Finset.add_sum_erase (Finset.Icc 1 M)
          (fun k => (iCount d k : ℝ) * (1 / μ) ^ k) hL_mem).symm
        rw [he1, he2]
        have herase_le : ∑ k ∈ (Finset.Icc 1 M).erase (LStar d),
            ((irrBridge d k ∩ avoidsPV1 d).ncard : ℝ) * (1 / μ) ^ k ≤
            ∑ k ∈ (Finset.Icc 1 M).erase (LStar d), (iCount d k : ℝ) * (1 / μ) ^ k := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_left (t := avoidsPV1 d)) (finite_irrBridge d k)
        have hL_le : ((irrBridge d (LStar d) ∩ avoidsPV1 d).ncard : ℝ) * (1 / μ) ^ (LStar d) +
            (1 / μ) ^ (LStar d) ≤ (iCount d (LStar d) : ℝ) * (1 / μ) ^ (LStar d) := by
          have h1 : ((irrBridge d (LStar d) ∩ avoidsPV1 d).ncard : ℝ) + 1 ≤
              (iCount d (LStar d) : ℝ) := by exact_mod_cast hstrict
          have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (1 / μ) ^ (LStar d) by positivity)
          linarith
        linarith
      linarith
    -- Now use `bridge_P_le_irrBridge_add_conv` for `m ∈ Icc 1 M`!
    let BM : ℝ := ∑ m ∈ Finset.Icc 1 M, ((bridge d m ∩ avoidsPV1 d).ncard : ℝ) * (1 / μ) ^ m
    let IM : ℝ := ∑ k ∈ Finset.Icc 1 M, ((irrBridge d k ∩ avoidsPV1 d).ncard : ℝ) * (1 / μ) ^ k
    have hBM_rec : BM ≤ IM * (1 + BM) := by
      rw [mul_one_add]
      have h1 : BM ≤ IM + ∑ m ∈ Finset.Icc 1 M,
          (∑ k₁ ∈ Finset.Icc 1 (m - 1),
            ((irrBridge d k₁ ∩ avoidsPV1 d).ncard : ℝ) *
            ((bridge d (m - k₁) ∩ avoidsPV1 d).ncard : ℝ)) * (1 / μ) ^ m := by
        dsimp [BM, IM]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun m hm_mem => ?_
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hm1 := (Finset.mem_Icc.mp hm_mem).1
        have := bridge_P_le_irrBridge_add_conv (d := d) (fun {_} => avoidsPV1 d)
          avoidsPV1_cast avoidsPV1_head
          (fun hk₁ hw => avoidsPV0_subset_avoidsPV1 d _ (avoidsPV1_tail hk₁ hw)) m hm1
        exact_mod_cast this
      refine le_trans h1 (add_le_add le_rfl ?_)
      dsimp [IM, BM]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      have hcauchy : ∑ m ∈ Finset.Icc 1 M,
          (∑ k₁ ∈ Finset.Icc 1 (m - 1),
            ((irrBridge d k₁ ∩ avoidsPV1 d).ncard : ℝ) *
            ((bridge d (m - k₁) ∩ avoidsPV1 d).ncard : ℝ)) * (1 / μ) ^ m =
          ∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M) with p.1 + p.2 ≤ M,
            (((irrBridge d p.1 ∩ avoidsPV1 d).ncard : ℝ) * (1 / μ) ^ p.1) *
            (((bridge d p.2 ∩ avoidsPV1 d).ncard : ℝ) * (1 / μ) ^ p.2) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
        · intro p hmem
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hmem
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          omega
        · intro p₁ h₁ p₂ h₂ hEq
          simp only [Finset.mem_sigma, Finset.mem_Icc] at h₁ h₂
          have hk : p₁.2 = p₂.2 := congrArg Prod.fst hEq
          have hr : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd hEq
          exact Sigma.ext (by omega) (heq_of_eq hk)
        · rintro ⟨k₁, r⟩ hmem
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmem
          refine ⟨⟨k₁ + r, k₁⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_Icc]; omega
          · simp
        · intro p hmem
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hmem
          have hmEq : p.1 = p.2 + (p.1 - p.2) := by omega
          calc ((irrBridge d p.2 ∩ avoidsPV1 d).ncard : ℝ) *
                ((bridge d (p.1 - p.2) ∩ avoidsPV1 d).ncard : ℝ) * (1 / μ) ^ p.1
              = ((irrBridge d p.2 ∩ avoidsPV1 d).ncard : ℝ) *
                ((bridge d (p.1 - p.2) ∩ avoidsPV1 d).ncard : ℝ) *
                ((1 / μ) ^ p.2 * (1 / μ) ^ (p.1 - p.2)) := by rw [← pow_add, ← hmEq]
            _ = (((irrBridge d p.2 ∩ avoidsPV1 d).ncard : ℝ) * (1 / μ) ^ p.2) *
                (((bridge d (p.1 - p.2) ∩ avoidsPV1 d).ncard : ℝ) * (1 / μ) ^ (p.1 - p.2)) := by ring
      rw [hcauchy]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => by positivity
    have hBM_nn : 0 ≤ BM := Finset.sum_nonneg fun _ _ => by positivity
    have h1 : BM ≤ (1 - (1 / μ) ^ (LStar d)) * (1 + BM) :=
      le_trans hBM_rec (mul_le_mul_of_nonneg_right hirr_gap (by linarith))
    have h2 : (1 / μ) ^ (LStar d) * (1 + BM) ≤ 1 := by linarith
    have h3 : (1 / μ) ^ (LStar d) * BM ≤ 1 := by
      have : (1 / μ) ^ (LStar d) ≥ 0 := by positivity
      linarith
    have hBM_le : BM ≤ μ ^ (LStar d) := by
      have hmul := mul_le_mul_of_nonneg_left h3 (pow_nonneg (le_of_lt hμ_pos) (LStar d))
      rw [← mul_assoc, ← mul_pow, mul_one_div_cancel (ne_of_gt hμ_pos), one_pow, one_mul, mul_one] at hmul
      exact hmul
    refine le_trans ?_ hBM_le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hKM)
      fun _ _ _ => by positivity
  -- Step 2: Plug into `sum_halfSpace_P_le_exp` at `N + 1`!
  have hH_le : ∑ n ∈ Finset.range (N + 2), ((halfSpace d n ∩ avoidsPV1 d).ncard : ℝ) * (1 / μ) ^ n ≤
      Real.exp (μ ^ (LStar d)) := by
    have h1 := sum_halfSpace_P_le_exp (d := d) (fun {_} => avoidsPV1 d)
      avoidsPV1_cast avoidsPV1_head avoidsPV1_tail_refl (show 0 ≤ 1 / μ by positivity) (N + 1)
    exact le_trans h1 (Real.exp_le_exp.mpr (hb_avoid (N + 1)))
  -- Step 3: Use `saw_split_le_sum_halfSpace` to bound `∑_{n=0}^N countAvoid0 d n * (1 / μ)^n`!
  have hsplit_all : ∀ n : ℕ, (countAvoid0 d n : ℝ) ≤
      ∑ m ∈ Finset.range (n + 1),
        ((halfSpace d (n - m) ∩ avoidsPV1 d).ncard : ℝ) *
        ((halfSpace d (m + 1) ∩ avoidsPV1 d).ncard : ℝ) := by
    intro n
    have := saw_split_le_sum_halfSpace (d := d) (n := n) (avoidsPV0 d)
      (fun {_} => avoidsPV1 d) (fun {_} => avoidsPV1 d)
      (fun w hw => avoidsPV0_subset_avoidsPV1 d _ (avoidsPV0_tail (avoidsPV0_cast _ hw.2)))
      (fun w hw => leftHalfWalk_mem_avoidsPV1 hw.2 _ _)
    exact_mod_cast this
  calc ∑ n ∈ Finset.range (N + 1), (countAvoid0 d n : ℝ) * (1 / μ) ^ n
      ≤ ∑ n ∈ Finset.range (N + 1),
          (∑ m ∈ Finset.range (n + 1),
            ((halfSpace d (n - m) ∩ avoidsPV1 d).ncard : ℝ) *
            ((halfSpace d (m + 1) ∩ avoidsPV1 d).ncard : ℝ)) * (1 / μ) ^ n :=
        Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (hsplit_all n) (by positivity)
    _ ≤ μ * ((∑ a ∈ Finset.range (N + 2), ((halfSpace d a ∩ avoidsPV1 d).ncard : ℝ) * (1 / μ) ^ a) *
             (∑ b ∈ Finset.range (N + 2), ((halfSpace d b ∩ avoidsPV1 d).ncard : ℝ) * (1 / μ) ^ b)) := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        have hcauchy : ∑ n ∈ Finset.range (N + 1),
            (∑ m ∈ Finset.range (n + 1),
              ((halfSpace d (n - m) ∩ avoidsPV1 d).ncard : ℝ) *
              ((halfSpace d (m + 1) ∩ avoidsPV1 d).ncard : ℝ)) * (1 / μ) ^ n =
            ∑ p ∈ (Finset.range (N + 2) ×ˢ Finset.range (N + 2)) with (1 ≤ p.2 ∧ p.1 + p.2 ≤ N + 1),
              μ * ((((halfSpace d p.1 ∩ avoidsPV1 d).ncard : ℝ) * (1 / μ) ^ p.1) *
                   (((halfSpace d p.2 ∩ avoidsPV1 d).ncard : ℝ) * (1 / μ) ^ p.2)) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ => (p.1 - p.2, p.2 + 1)) ?_ ?_ ?_ ?_
          · intro p hmem
            simp only [Finset.mem_sigma, Finset.mem_range] at hmem
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
          · intro p₁ h₁ p₂ h₂ hEq
            simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
            have ha : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.fst hEq
            have hb : p₁.2 + 1 = p₂.2 + 1 := congrArg Prod.snd hEq
            exact Sigma.ext (by omega) (heq_of_eq (by omega))
          · rintro ⟨a, b⟩ hmem
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem
            refine ⟨⟨a + b - 1, b - 1⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_range]; omega
            · dsimp; ext <;> dsimp <;> omega
          · intro p hmem
            simp only [Finset.mem_sigma, Finset.mem_range] at hmem
            have hpow : (1 / μ) ^ (p.1 - p.2) * (1 / μ) ^ (p.2 + 1) = (1 / μ) ^ p.1 * (1 / μ) := by
              rw [← pow_add, show p.1 - p.2 + (p.2 + 1) = p.1 + 1 by omega, pow_succ]
            calc ((halfSpace d (p.1 - p.2) ∩ avoidsPV1 d).ncard : ℝ) *
                  ((halfSpace d (p.2 + 1) ∩ avoidsPV1 d).ncard : ℝ) * (1 / μ) ^ p.1
                = (((halfSpace d (p.1 - p.2) ∩ avoidsPV1 d).ncard : ℝ) *
                   ((halfSpace d (p.2 + 1) ∩ avoidsPV1 d).ncard : ℝ)) *
                  (μ * ((1 / μ) ^ p.1 * (1 / μ))) := by
                    have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
                    field_simp [hμ_ne]
              _ = μ * ((((halfSpace d (p.1 - p.2) ∩ avoidsPV1 d).ncard : ℝ) * (1 / μ) ^ (p.1 - p.2)) *
                       (((halfSpace d (p.2 + 1) ∩ avoidsPV1 d).ncard : ℝ) * (1 / μ) ^ (p.2 + 1))) := by
                    rw [← hpow]; ring
        rw [hcauchy]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity
    _ ≤ μ * (Real.exp (μ ^ (LStar d)) * Real.exp (μ ^ (LStar d))) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hμ_pos)
        exact mul_le_mul hH_le hH_le
          (Finset.sum_nonneg fun _ _ => by positivity) (Real.exp_nonneg _)
    _ = μ * Real.exp (2 * μ ^ (LStar d)) := by
        rw [← Real.exp_add]; ring_nf

/-- Existence of a block length `M ≥ 1` with `countAvoid0 d M ≤ (1 / 2) * μ^M`! -/
lemma exists_block_countAvoid0_le_half {d : ℕ} (hd : 3 ≤ d) [NeZero d] {μ : ℝ}
    (hμ : Tendsto (fun n : ℕ => (count d n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ)) :
    ∃ M : ℕ, 1 ≤ M ∧ (countAvoid0 d M : ℝ) ≤ (1 / 2 : ℝ) * μ ^ M := by
  have hμ2 : 2 ≤ μ := two_le_mu (by omega) hμ
  have hμ_pos : 0 < μ := by linarith
  let K₀ : ℝ := μ * Real.exp (2 * μ ^ (LStar d))
  let N : ℕ := Nat.ceil (2 * K₀) + 1
  by_contra hnone
  simp only [not_exists, not_and, not_le] at hnone
  have hterm : ∀ m ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ≤ (countAvoid0 d m : ℝ) * (1 / μ) ^ m := by
    intro m hm
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hgt := hnone m hm1
    have := mul_le_mul_of_nonneg_right (le_of_lt hgt) (show 0 ≤ (1 / μ) ^ m by positivity)
    rw [mul_assoc, ← mul_pow, mul_one_div_cancel (ne_of_gt hμ_pos), one_pow, mul_one] at this
    exact this
  have hsum_lo : (N : ℝ) * (1 / 2 : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 N, (countAvoid0 d m : ℝ) * (1 / μ) ^ m := by
    calc (N : ℝ) * (1 / 2 : ℝ)
        = ((Finset.Icc 1 N).card : ℝ) * (1 / 2 : ℝ) := by simp
      _ = ∑ _m ∈ Finset.Icc 1 N, (1 / 2 : ℝ) := by simp
      _ ≤ ∑ m ∈ Finset.Icc 1 N, (countAvoid0 d m : ℝ) * (1 / μ) ^ m := Finset.sum_le_sum hterm
  have hsub : Finset.Icc 1 N ⊆ Finset.range (N + 1) := by
    intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
  have hsum_hi : ∑ m ∈ Finset.Icc 1 N, (countAvoid0 d m : ℝ) * (1 / μ) ^ m ≤ K₀ :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      (sum_countAvoid0_inv_mu_bounded hd hμ N)
  have hN_gt : 2 * K₀ < (N : ℝ) := by
    have : 2 * K₀ ≤ (Nat.ceil (2 * K₀) : ℝ) := Nat.le_ceil _
    push_cast [N]; linarith
  linarith

/-- Extract the `j`-th contiguous `M`-step block (`0 ≤ j < q`) from an `n`-step walk (`q * M ≤ n`). -/
def walkBlock {d n : ℕ} (M j : ℕ) (w : Fin (n + 1) → Fin d → ℤ) (hj : (j + 1) * M ≤ n) :
    Fin (M + 1) → Fin d → ℤ :=
  fun k =>
    w ⟨j * M + k.1, by rw [Nat.add_mul, Nat.one_mul] at hj; omega⟩ -
    w ⟨j * M, by rw [Nat.add_mul, Nat.one_mul] at hj; omega⟩

lemma walkBlock_mem_saw {d n M j : ℕ} {w : Fin (n + 1) → Fin d → ℤ} (hw : w ∈ saw d n)
    (hj : (j + 1) * M ≤ n) : walkBlock M j w hj ∈ saw d M := by
  have hsplit1 : (j + 1) * M + (n - (j + 1) * M) = n := by omega
  have hw1 : walkHead (m := (j + 1) * M) (n := n - (j + 1) * M) (castWalk hsplit1.symm w) ∈
      saw d ((j + 1) * M) :=
    walkHead_mem_saw (castWalk_mem_saw hsplit1.symm hw)
  have hsplit2 : j * M + M = (j + 1) * M := by ring
  have hw2 : walkTail (m := j * M) (n := M)
      (castWalk hsplit2.symm (walkHead (m := (j + 1) * M) (n := n - (j + 1) * M) (castWalk hsplit1.symm w))) ∈
      saw d M :=
    walkTail_mem_saw (castWalk_mem_saw hsplit2.symm hw1)
  have hEq : walkBlock M j w hj =
      walkTail (m := j * M) (n := M)
        (castWalk hsplit2.symm (walkHead (m := (j + 1) * M) (n := n - (j + 1) * M) (castWalk hsplit1.symm w))) := by
    ext k i
    simp only [walkBlock, walkTail, walkHead, castWalk, Pi.sub_apply]
  rw [hEq]
  exact hw2

/-- **Kesten's Pattern Theorem for `tauVSet` `(S3)`**:
    There exist `ε > 0` and `0 < ρ < μ` such that for all sufficiently large `n`,
    `(({w ∈ saw d n | ((tauVSet d w).ncard : ℝ) < ε * n}).ncard : ℝ) ≤ ρ ^ n`! -/
lemma kesten_pattern_theorem_tauV {d : ℕ} (hd : 3 ≤ d) [NeZero d] {μ : ℝ}
    (hμ : Tendsto (fun n : ℕ => (count d n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < μ ∧
      ∀ᶠ n : ℕ in atTop,
        (({w ∈ saw d n | ((tauVSet d w).ncard : ℝ) < ε * (n : ℝ)}).ncard : ℝ) ≤ ρ ^ n := by
  have hμ2 : 2 ≤ μ := two_le_mu (by omega) hμ
  have hμ_pos : 0 < μ := by linarith
  obtain ⟨M, hM1, hM_half⟩ := exists_block_countAvoid0_le_half hd hμ
  -- Choose `ε_q ∈ (0, 1 / 2)` small enough via Chernoff binomial bound with `t = 1 / 4`!
  let R : ℝ := max 1 ((count d M : ℝ) / ((1 / 2 : ℝ) * μ ^ M))
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have h4R_pos : 0 < 4 * R := by positivity
  -- Pick `δ > 0` such that `(4 * R) ^ δ ≤ 6 / 5` (take `δ = min (1 / 2) (Real.log (6 / 5) / (Real.log (4 * R) + 1))`)!
  let δ : ℝ := min (1 / 2) (Real.log (6 / 5) / (Real.log (4 * R) + 1))
  have hlog4R_nn : 0 ≤ Real.log (4 * R) := Real.log_nonneg (by linarith)
  have hlog65_pos : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hlog65_pos (by linarith))
  have h4R_δ : (4 * R) ^ δ ≤ 6 / 5 := by
    rw [Real.rpow_def_of_pos h4R_pos]
    have h1 : Real.log (4 * R) * δ ≤ Real.log (6 / 5) := by
      have hle : δ ≤ Real.log (6 / 5) / (Real.log (4 * R) + 1) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_left hle hlog4R_nn
      have hden_pos : 0 < Real.log (4 * R) + 1 := by linarith
      calc Real.log (4 * R) * δ
          ≤ Real.log (4 * R) * (Real.log (6 / 5) / (Real.log (4 * R) + 1)) := hmul
        _ = Real.log (6 / 5) * (Real.log (4 * R) / (Real.log (4 * R) + 1)) := by ring
        _ ≤ Real.log (6 / 5) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hlog65_pos)
            rw [div_le_one hden_pos]; linarith
        _ = Real.log (6 / 5) := mul_one _
    calc Real.exp (Real.log (4 * R) * δ) ≤ Real.exp (Real.log (6 / 5)) := Real.exp_le_exp.mpr h1
      _ = 6 / 5 := Real.exp_log (by norm_num)
  -- Set `ε := δ / (2 * M)` so for `n = q * M + r` (`q ≥ 1`, `r < M`), `n ≤ 2 * q * M` gives `ε * n ≤ δ * q`!
  let ε : ℝ := δ / (2 * (M : ℝ))
  have hε_pos : 0 < ε := by positivity
  -- Set `θ := (3 / 4) ^ (1 / (4 * M : ℝ)) < 1` and `ρ := θ * μ < μ`!
  let θ : ℝ := (3 / 4 : ℝ) ^ (1 / (4 * (M : ℝ)))
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ_lt1 : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  let ρ : ℝ := θ * μ
  have hρ_pos : 0 < ρ := mul_pos hθ_pos hμ_pos
  have hρ_lt : ρ < μ := by
    calc θ * μ < 1 * μ := mul_lt_mul_of_pos_right hθ_lt1 hμ_pos
      _ = μ := one_mul _
  refine ⟨ε, hε_pos, ρ, hρ_pos, hρ_lt, ?_⟩
  -- Bound the remainder factor `C_rem := ∑_{r=0}^{M - 1} count d r`!
  let C_rem : ℝ := 1 + ∑ r ∈ Finset.range M, (count d r : ℝ)
  have hC_rem_pos : 1 ≤ C_rem := by
    have : 0 ≤ ∑ r ∈ Finset.range M, (count d r : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  -- Choose `N₀` so that for `n ≥ N₀`, `q = n / M ≥ 1` AND `C_rem * (3 / 4) ^ (q / 2) ≤ 1`!
  -- Specifically `(3 / 4) ^ q = ((3 / 4)^(1/2))^q * ((3 / 4)^(1/2))^q`:
  -- Wait: `(3 / 4)^q * μ^(q * M) ≤ C_rem * (3 / 4)^q * μ^n` and `(3/4)^q = ((3/4)^(1/2))^q * ((3/4)^(1/2))^q`!
  have hpow_lim : Tendsto (fun q : ℕ => C_rem * ((3 / 4 : ℝ) ^ ((1 / 2 : ℝ))) ^ q) atTop (𝓝 0) := by
    have hr_lt1 : (3 / 4 : ℝ) ^ ((1 / 2 : ℝ)) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    have hr_nn : 0 ≤ (3 / 4 : ℝ) ^ ((1 / 2 : ℝ)) := by positivity
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1)
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (hpow_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  filter_upwards [eventually_ge_atTop ((max Q₀ 2) * M)] with n hn
  let q : ℕ := n / M
  let r_rem : ℕ := n % M
  have hn_div : q * M + r_rem = n := by dsimp [q, r_rem]; rw [Nat.mul_comm]; exact Nat.div_add_mod n M
  have hr_lt : r_rem < M := Nat.mod_lt n hM1
  have hq_ge : max Q₀ 2 ≤ q := by
    have := Nat.div_le_div_right (c := M) hn
    rwa [Nat.mul_div_cancel _ hM1] at this
  have hq_ge2 : 2 ≤ q := le_trans (le_max_right _ _) hq_ge
  have hq_geQ : Q₀ ≤ q := le_trans (le_max_left _ _) hq_ge
  -- Every `w ∈ saw d n` with `(tauVSet d w).ncard < ε * n` has `< δ * q` blocks outside `avoidsPV0 d`!
  let BadSet : Set (Fin (n + 1) → Fin d → ℤ) :=
    {w ∈ saw d n | ((tauVSet d w).ncard : ℝ) < ε * (n : ℝ)}
  -- Inject `BadSet` into `Σ S : {S ∈ (Finset.range q).powerset | (S.card : ℝ) ≤ δ * q}, (Π j : Fin q, saw d M) × saw d r_rem`
  -- where for `j ∉ S`, block `j` is in `saw d M ∩ avoidsPV0 d`!
  classical
  let SubSets : Finset (Finset (Fin q)) :=
    Finset.univ.powerset.filter (fun S : Finset (Fin q) => (S.card : ℝ) ≤ δ * (q : ℝ))
  let BlockFam (S : Finset (Fin q)) : Set ((Fin q → (Fin (M + 1) → Fin d → ℤ)) × (Fin (r_rem + 1) → Fin d → ℤ)) :=
    (Set.pi Set.univ fun j : Fin q => if j ∈ S then saw d M else saw d M ∩ avoidsPV0 d) ×ˢ saw d r_rem
  have hBlockFam_fin : ∀ S, (BlockFam S).Finite := by
    intro S
    refine (Set.Finite.pi fun j => ?_).prod (finite_saw d r_rem)
    split_ifs
    · exact finite_saw d M
    · exact (finite_saw d M).subset (Set.inter_subset_left (t := avoidsPV0 d))
  let chop : (Fin (n + 1) → Fin d → ℤ) →
      (Fin q → (Fin (M + 1) → Fin d → ℤ)) × (Fin (r_rem + 1) → Fin d → ℤ) :=
    fun w =>
      (fun j => walkBlock M j.1 w (by have := j.2; calc (j.1 + 1) * M ≤ q * M := Nat.mul_le_mul_right M (by omega)
        _ ≤ n := by omega),
       walkTail (m := q * M) (n := r_rem) (castWalk hn_div.symm w))
  have hchop_inj : Set.InjOn chop (saw d n) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hB : ∀ j : Fin q, (chop w₁).1 j = (chop w₂).1 j :=
      fun j => congrFun (congrArg Prod.fst hEq) j
    have hRem : (chop w₁).2 = (chop w₂).2 := congrArg Prod.snd hEq
    -- By induction on `j ≤ q`, `w₁ (j * M) = w₂ (j * M)`!
    have hgrid : ∀ j : ℕ, (hj : j ≤ q) →
        w₁ ⟨j * M, by have := Nat.mul_le_mul_right M hj; omega⟩ =
        w₂ ⟨j * M, by have := Nat.mul_le_mul_right M hj; omega⟩ := by
      intro j
      induction j with
      | zero =>
        intro _
        have h0 : (⟨0 * M, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp)
        rw [h0, hw₁.1, hw₂.1]
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hbj := congrFun (hB ⟨j, hj⟩) (Fin.last M)
        simp only [chop, walkBlock, Fin.last] at hbj
        ext i
        have hi := congrFun hbj i
        have hip := congrFun hprev i
        simp only [Pi.sub_apply] at hi
        have hleM : (j + 1) * M ≤ q * M := Nat.mul_le_mul_right M hj
        have haddM : j * M + M = (j + 1) * M := by ring
        have hidx : (⟨j * M + M, by omega⟩ : Fin (n + 1)) = ⟨(j + 1) * M, by omega⟩ :=
          Fin.ext haddM
        rw [hidx] at hi
        omega
    ext k i
    by_cases hkq : k.1 < q * M
    · let j : ℕ := k.1 / M
      let rem : ℕ := k.1 % M
      have hj_lt : j < q := (Nat.div_lt_iff_lt_mul hM1).mpr hkq
      have hrem_lt : rem < M := Nat.mod_lt k.1 hM1
      have hk_eq : j * M + rem = k.1 := by dsimp [j, rem]; rw [Nat.mul_comm]; exact Nat.div_add_mod k.1 M
      have hbj := congrFun (congrFun (hB ⟨j, hj_lt⟩) ⟨rem, Nat.lt_succ_of_le (le_of_lt hrem_lt)⟩) i
      have hgj := congrFun (hgrid j (le_of_lt hj_lt)) i
      simp only [chop, walkBlock, Pi.sub_apply] at hbj
      have hidx : (⟨j * M + rem, by omega⟩ : Fin (n + 1)) = k := Fin.ext hk_eq
      rw [hidx] at hbj
      omega
    · have hr := congrFun (congrFun hRem ⟨k.1 - q * M, by omega⟩) i
      have hgq := congrFun (hgrid q le_rfl) i
      simp only [chop, walkTail, castWalk, Pi.sub_apply] at hr
      have hidx : (⟨q * M + (k.1 - q * M), by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; omega)
      rw [hidx] at hr
      omega
  have hchop_cov : chop '' BadSet ⊆ ⋃ S ∈ (SubSets : Set (Finset (Fin q))), BlockFam S := by
    rintro _ ⟨w, ⟨hw, htau_lt⟩, rfl⟩
    let S_w : Finset (Fin q) := Finset.univ.filter fun j : Fin q =>
      (chop w).1 j ∉ avoidsPV0 d
    -- Show `S_w.card ≤ (tauVSet d w).ncard`!
    have hcard_Sw : S_w.card ≤ (tauVSet d w).ncard := by
      -- For each `j ∈ S_w`, `walkBlock M j w ∉ avoidsPV0 d`, so there exist `t_j`, `x_j`, `dir_j` giving an occurrence `x_j + w (j * M) ∈ tauVSet d w` at time `j * M + t_j`!
      have hex_j : ∀ j ∈ S_w, ∃ t_j : ℕ, ∃ x_j : Fin d → ℤ, ∃ dir_j : Bool,
          t_j + LV d ≤ M ∧
          isOccAt d (mV d) w (x_j + w ⟨j.1 * M, by have := Nat.mul_le_mul_right M (le_of_lt j.2); omega⟩)
            (j.1 * M + t_j) dir_j := by
        intro j hj
        have hnot : (chop w).1 j ∉ avoidsPV0 d := (Finset.mem_filter.mp hj).2
        simp only [avoidsPV0, Set.mem_ofPred_eq, not_forall, not_not] at hnot
        obtain ⟨t_j, ht_j, x_j, dir_j, hsub_j⟩ := hnot
        have hjM : j.1 * M + M ≤ n := by
          have h1 : (j.1 + 1) * M ≤ q * M := Nat.mul_le_mul_right M j.2
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
        have hLV_def : LV d = 2 * mV d + 1 := rfl
        refine ⟨t_j, x_j, dir_j, ht_j, ?_⟩
        refine isOccAt_mV_of_subwalk hw _ (j.1 * M + t_j) dir_j (by omega) ?_
        intro r
        have hr := hsub_j r
        simp only [chop, walkBlock] at hr
        ext i
        have hi := congrFun hr i
        simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
        have hidx : (⟨j.1 * M + (t_j + r.1), by omega⟩ : Fin (n + 1)) =
            ⟨j.1 * M + t_j + r.1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at hi
        omega
      let g_occ (j : Fin q) : Fin d → ℤ :=
        if hj : j ∈ S_w then
          let h := hex_j j hj
          h.choose_spec.choose + w ⟨j.1 * M, by have := Nat.mul_le_mul_right M (le_of_lt j.2); omega⟩
        else 0
      have hg_maps : Set.MapsTo g_occ (S_w : Set (Fin q)) (tauVSet d w) := by
        intro j hj
        simp only [Finset.mem_coe] at hj
        simp only [g_occ, dif_pos hj]
        let h := hex_j j hj
        exact ⟨j.1 * M + h.choose, h.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.2⟩
      have hg_inj : Set.InjOn g_occ (S_w : Set (Fin q)) := by
        intro j₁ hj₁ j₂ hj₂ hEq
        simp only [Finset.mem_coe] at hj₁ hj₂
        simp only [g_occ, dif_pos hj₁, dif_pos hj₂] at hEq
        let h₁ := hex_j j₁ hj₁
        let h₂ := hex_j j₂ hj₂
        have hocc₁ := h₁.choose_spec.choose_spec.choose_spec.2
        have hocc₂ := h₂.choose_spec.choose_spec.choose_spec.2
        have ht₁_le := h₁.choose_spec.choose_spec.choose_spec.1
        let x := h₁.choose_spec.choose + w ⟨j₁.1 * M, by have := Nat.mul_le_mul_right M (le_of_lt j₁.2); omega⟩
        have hz : (x + consCoord 1 0) - x ∈ patBox d := by
          rw [add_sub_cancel_left]
          refine ⟨Or.inl (by simp), fun i hi => ?_⟩
          have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
          simp [consCoord, hi0]
        have hz₂ : (x + consCoord 1 0) -
            (h₂.choose_spec.choose + w ⟨j₂.1 * M, by have := Nat.mul_le_mul_right M (le_of_lt j₂.2); omega⟩) ∈
            patBox d := by
          rw [← hEq]
          exact hz
        obtain ⟨_, ht_eq, _, _⟩ := isOccAt_disjoint_or_eq hd hw (Or.inr rfl) (Or.inr rfl)
          hocc₁ hocc₂ ⟨x + consCoord 1 0, hz, hz₂⟩
        -- Since `t₁ + LV d ≤ M` (`t₁ < M`) and `t₂ + LV d ≤ M` (`t₂ < M`), `j₁ * M + t₁ = j₂ * M + t₂ ⟹ j₁ = j₂`!
        have ht₂_le := h₂.choose_spec.choose_spec.choose_spec.1
        have hLV_pos : 1 ≤ LV d := by unfold LV; omega
        have ht₁_lt : h₁.choose < M := by omega
        have ht₂_lt : h₂.choose < M := by omega
        have hj_eq : j₁.1 = j₂.1 := by
          rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
          · have hmul : (j₁.1 + 1) * M ≤ j₂.1 * M := Nat.mul_le_mul_right M hlt
            rw [Nat.add_mul, Nat.one_mul] at hmul
            omega
          · exact heq
          · have hmul : (j₂.1 + 1) * M ≤ j₁.1 * M := Nat.mul_le_mul_right M hgt
            rw [Nat.add_mul, Nat.one_mul] at hmul
            omega
        exact Fin.ext hj_eq
      rw [← ncard_coe_finset S_w]
      exact Set.ncard_le_ncard_of_injOn g_occ hg_maps hg_inj
        (finite_and_ncard_tauSet_le hd (Or.inr rfl) hw).1
    have hM_le_qM : M ≤ q * M := Nat.le_mul_of_pos_left M (by omega)
    have hSw_in : S_w ∈ SubSets := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      have hn_le : (n : ℝ) ≤ 2 * (q : ℝ) * (M : ℝ) := by
        have : n ≤ 2 * (q * M) := by omega
        rw [← Nat.mul_assoc] at this
        exact_mod_cast this
      have hεn : ε * (n : ℝ) ≤ δ * (q : ℝ) := by
        dsimp [ε]
        have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        calc (δ / (2 * (M : ℝ))) * (n : ℝ)
            ≤ (δ / (2 * (M : ℝ))) * (2 * (q : ℝ) * (M : ℝ)) :=
              mul_le_mul_of_nonneg_left hn_le (by positivity)
          _ = δ * (q : ℝ) := by field_simp [hM_ne]
      have h1 : (S_w.card : ℝ) ≤ ((tauVSet d w).ncard : ℝ) := Nat.cast_le.mpr hcard_Sw
      linarith
    refine Set.mem_biUnion (Finset.mem_coe.mpr hSw_in) ⟨?_, ?_⟩
    · intro j _
      have hjM : (j.1 + 1) * M ≤ n := by
        have := j.2
        calc (j.1 + 1) * M ≤ q * M := Nat.mul_le_mul_right M (by omega)
          _ ≤ n := by omega
      have hbl_saw : (chop w).1 j ∈ saw d M := walkBlock_mem_saw hw hjM
      by_cases hjS : j ∈ S_w
      · simp only [if_pos hjS]; exact hbl_saw
      · simp only [if_neg hjS]
        have hav : (chop w).1 j ∈ avoidsPV0 d := by
          by_contra hnot
          exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩)
        exact ⟨hbl_saw, hav⟩
    · exact walkTail_mem_saw (castWalk_mem_saw hn_div.symm hw)
  -- Bound `BadSet.ncard` by summing `(BlockFam S).ncard` over `S ∈ SubSets`!
  have hBad_card : BadSet.ncard ≤ ∑ S ∈ SubSets, (BlockFam S).ncard := by
    have hinj_bad : Set.InjOn chop BadSet := hchop_inj.mono fun _ hw => hw.1
    rw [← hinj_bad.ncard_image]
    calc (chop '' BadSet).ncard
        ≤ (⋃ S ∈ (SubSets : Set (Finset (Fin q))), BlockFam S).ncard :=
          Set.ncard_le_ncard hchop_cov (SubSets.finite_toSet.biUnion fun S _ => hBlockFam_fin S)
      _ ≤ ∑ S ∈ SubSets, (BlockFam S).ncard := ncard_biUnion_finset_le _ _
  -- Compute `(BlockFam S).ncard ≤ count d r_rem * (count d M)^(|S|) * (countAvoid0 d M)^(q - |S|)`!
  have hBlockFam_card : ∀ S ∈ SubSets,
      ((BlockFam S).ncard : ℝ) ≤
        (count d r_rem : ℝ) * ((1 / 2 : ℝ) * μ ^ M) ^ q * R ^ (δ * (q : ℝ)) := by
    intro S hS
    have hScard_le : (S.card : ℝ) ≤ δ * (q : ℝ) := (Finset.mem_filter.mp hS).2
    -- Prove `(Set.pi Set.univ F).ncard = ∏ j, (F j).ncard` by converting to `Finset.pi` or `Fintype`!
    let F (j : Fin q) : Set (Fin (M + 1) → Fin d → ℤ) :=
      if j ∈ S then saw d M else saw d M ∩ avoidsPV0 d
    have hF_fin : ∀ j, (F j).Finite := fun j => by
      dsimp [F]; split_ifs; exact finite_saw d M; exact (finite_saw d M).subset (Set.inter_subset_left (t := avoidsPV0 d))
    have hpi_card : (Set.pi Set.univ F).ncard = ∏ j : Fin q, (F j).ncard := by
      -- Biject `Set.pi Set.univ F` with `Fintype` pi `∀ j : Fin q, ↥(hF_fin j).toFinset`!
      let T_pi := ∀ j : Fin q, {x // x ∈ (hF_fin j).toFinset}
      let toSet : T_pi → (Fin q → (Fin (M + 1) → Fin d → ℤ)) := fun g j => (g j).1
      have hto_inj : Function.Injective toSet := by
        intro g₁ g₂ hEq
        funext j
        apply Subtype.ext
        exact congrFun hEq j
      have hto_range : Set.range toSet = Set.pi Set.univ F := by
        ext f
        simp only [Set.mem_range, Set.mem_pi, Set.mem_univ, forall_const]
        constructor
        · rintro ⟨g, rfl⟩ j
          exact (Set.Finite.mem_toFinset _).mp (g j).2
        · intro hf
          exact ⟨fun j => ⟨f j, (Set.Finite.mem_toFinset _).mpr (hf j)⟩, rfl⟩
      rw [← hto_range, Set.ncard_range_of_injective hto_inj,
        Nat.card_eq_fintype_card, Fintype.card_pi]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card (F j) (hF_fin j)]
    have hprod_eq : ((BlockFam S).ncard : ℝ) =
        (∏ j : Fin q, ((F j).ncard : ℝ)) * (count d r_rem : ℝ) := by
      dsimp [BlockFam]
      rw [Set.ncard_prod, hpi_card]
      push_cast; rfl
    rw [hprod_eq, mul_comm _ (count d r_rem : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    -- Bound each factor `(F j).ncard`: if `j ∈ S`, `≤ ((1/2)*μ^M) * R`; if `j ∉ S`, `≤ (1/2)*μ^M`!
    have hfac : ∀ j : Fin q, ((F j).ncard : ℝ) ≤
        ((1 / 2 : ℝ) * μ ^ M) * (if j ∈ S then R else 1) := by
      intro j
      dsimp [F]
      by_cases hjS : j ∈ S
      · simp only [if_pos hjS]
        change (count d M : ℝ) ≤ ((1 / 2 : ℝ) * μ ^ M) * R
        have hR_le : (count d M : ℝ) / ((1 / 2 : ℝ) * μ ^ M) ≤ R := le_max_right _ _
        have hden_pos : 0 < (1 / 2 : ℝ) * μ ^ M := by positivity
        rwa [div_le_iff₀' hden_pos] at hR_le
      · simp only [if_neg hjS, mul_one]
        exact hM_half
    calc ∏ j : Fin q, ((F j).ncard : ℝ)
        ≤ ∏ j : Fin q, (((1 / 2 : ℝ) * μ ^ M) * (if j ∈ S then R else 1)) :=
          Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j _ => hfac j)
      _ = ((1 / 2 : ℝ) * μ ^ M) ^ q * ∏ j : Fin q, (if j ∈ S then R else 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ((1 / 2 : ℝ) * μ ^ M) ^ q * R ^ S.card := by
          congr 1
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ ≤ ((1 / 2 : ℝ) * μ ^ M) ^ q * R ^ (δ * (q : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hR_ge1 hScard_le
  -- Bound `SubSets.card` by Chernoff binomial bound `(SubSets.card : ℝ) ≤ 4^(δ * q) * (5 / 4)^q`!
  have hSubSets_card : (SubSets.card : ℝ) ≤ (4 : ℝ) ^ (δ * (q : ℝ)) * (5 / 4 : ℝ) ^ q := by
    have h1 : (SubSets.card : ℝ) * ((1 / 4 : ℝ) ^ (δ * (q : ℝ))) ≤
        ∑ T ∈ (Finset.univ : Finset (Fin q)).powerset, (1 / 4 : ℝ) ^ T.card := by
      calc (SubSets.card : ℝ) * ((1 / 4 : ℝ) ^ (δ * (q : ℝ)))
          = ∑ _S ∈ SubSets, (1 / 4 : ℝ) ^ (δ * (q : ℝ)) := by simp
        _ ≤ ∑ S ∈ SubSets, (1 / 4 : ℝ) ^ S.card := by
            refine Finset.sum_le_sum fun S hS => ?_
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
              (Finset.mem_filter.mp hS).2
        _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin q)).powerset, (1 / 4 : ℝ) ^ T.card :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => by positivity
    have hbinom : ∑ T ∈ (Finset.univ : Finset (Fin q)).powerset, (1 / 4 : ℝ) ^ T.card =
        (5 / 4 : ℝ) ^ q := by
      have h2 := Finset.prod_one_add (s := (Finset.univ : Finset (Fin q))) (f := fun _ => (1 / 4 : ℝ))
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
      rw [← h2]; norm_num
    rw [hbinom] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (4 : ℝ) ^ (δ * (q : ℝ)) by positivity)
    have hcancel : ((1 / 4 : ℝ) ^ (δ * (q : ℝ))) * ((4 : ℝ) ^ (δ * (q : ℝ))) = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    rw [mul_assoc, hcancel, mul_one, mul_comm ((5 / 4 : ℝ) ^ q)] at hmul
    exact hmul
  -- Combine everything!
  have hBad_real : (BadSet.ncard : ℝ) ≤
      (SubSets.card : ℝ) * ((count d r_rem : ℝ) * ((1 / 2 : ℝ) * μ ^ M) ^ q * R ^ (δ * (q : ℝ))) := by
    calc (BadSet.ncard : ℝ)
        ≤ ∑ S ∈ SubSets, ((BlockFam S).ncard : ℝ) := by exact_mod_cast hBad_card
      _ ≤ ∑ _S ∈ SubSets, ((count d r_rem : ℝ) * ((1 / 2 : ℝ) * μ ^ M) ^ q * R ^ (δ * (q : ℝ))) :=
          Finset.sum_le_sum hBlockFam_card
      _ = (SubSets.card : ℝ) * ((count d r_rem : ℝ) * ((1 / 2 : ℝ) * μ ^ M) ^ q * R ^ (δ * (q : ℝ))) := by
          simp
  have hrem_le : (count d r_rem : ℝ) ≤ C_rem := by
    have hr_mem : r_rem ∈ Finset.range M := Finset.mem_range.mpr hr_lt
    have h1 : (count d r_rem : ℝ) ≤ ∑ r ∈ Finset.range M, (count d r : ℝ) :=
      Finset.single_le_sum (f := fun r => (count d r : ℝ)) (fun _ _ => Nat.cast_nonneg _) hr_mem
    dsimp [C_rem]; linarith
  have hcomb1 : (BadSet.ncard : ℝ) ≤
      C_rem * (((1 / 2 : ℝ) * (5 / 4 : ℝ) * ((4 * R) ^ δ)) ^ q) * μ ^ (q * M) := by
    calc (BadSet.ncard : ℝ)
        ≤ ((4 : ℝ) ^ (δ * (q : ℝ)) * (5 / 4 : ℝ) ^ q) *
          (C_rem * ((1 / 2 : ℝ) * μ ^ M) ^ q * R ^ (δ * (q : ℝ))) := by
            refine le_trans hBad_real ?_
            refine mul_le_mul hSubSets_card ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hrem_le (by positivity)) (by positivity)
      _ = C_rem * ((1 / 2 : ℝ) ^ q * (5 / 4 : ℝ) ^ q * ((4 : ℝ) ^ (δ * (q : ℝ)) * R ^ (δ * (q : ℝ)))) *
          (μ ^ M) ^ q := by
            rw [mul_pow (1 / 2 : ℝ) (μ ^ M) q]
            ring
      _ = C_rem * (((1 / 2 : ℝ) * (5 / 4 : ℝ) * ((4 * R) ^ δ)) ^ q) * μ ^ (q * M) := by
            have h4R : (4 : ℝ) ^ (δ * (q : ℝ)) * R ^ (δ * (q : ℝ)) = ((4 * R) ^ δ) ^ q := by
              rw [← Real.mul_rpow (by norm_num) (by positivity), Real.rpow_mul (by positivity),
                Real.rpow_natCast]
            rw [h4R, ← mul_pow, ← mul_pow, ← pow_mul, Nat.mul_comm M q]
  have hbase_le : (1 / 2 : ℝ) * (5 / 4 : ℝ) * ((4 * R) ^ δ) ≤ 3 / 4 := by linarith
  have hcomb2 : (BadSet.ncard : ℝ) ≤ C_rem * (3 / 4 : ℝ) ^ q * μ ^ n := by
    have hμ_le : μ ^ (q * M) ≤ μ ^ n := by
      have : q * M ≤ n := by omega
      exact pow_le_pow_right₀ (by linarith) this
    have hpow_le : ((1 / 2 : ℝ) * (5 / 4 : ℝ) * ((4 * R) ^ δ)) ^ q ≤ (3 / 4 : ℝ) ^ q :=
      pow_le_pow_left₀ (by positivity) hbase_le q
    calc (BadSet.ncard : ℝ)
        ≤ C_rem * (((1 / 2 : ℝ) * (5 / 4 : ℝ) * ((4 * R) ^ δ)) ^ q) * μ ^ (q * M) := hcomb1
      _ ≤ C_rem * (3 / 4 : ℝ) ^ q * μ ^ n := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity))
            hμ_le (by positivity) (by positivity)
  -- Finally, `(3 / 4)^q = ((3 / 4)^(1/2))^q * ((3 / 4)^(1/2))^q`, first factor `* C_rem ≤ 1`,
  -- second factor `((3 / 4)^(q / 2)) ≤ θ^n` since `n ≤ 2 * q * M` (so `n / (2 * M) ≤ q / 2`? Wait: `2 * M ≤ q * M`?! Check exponent carefully!)
  -- WAIT: Let's check `((3 / 4)^(1 / 2))^q ≤ ((3 / 4)^(1 / (2 * M)))^n`? NO: `q / 2` vs `n / (2 * M)`!
  -- `n = q * M + r_rem < (q + 1) * M ≤ (3 / 2) * q * M` (since `q ≥ 2`), so `n / (3 * M) ≤ q / 2`!
  -- Wait: `θ` was `(3 / 4)^(1 / (2 * M))`, where `n / (2 * M) = (q * M + r_rem) / (2 * M) = q / 2 + r_rem / (2 * M)` COULD exceed `q / 2` by `1 / 2`!
  -- Easy fix: split `(3 / 4)^q = ((3 / 4)^(1 / 4))^q * ((3 / 4)^(3 / 4))^q`, since `(3 / 4) * q ≥ (1 / 2) * (q + 1) > n / (2 * M)` for `q ≥ 2`!!
  have hsplit_34 : (3 / 4 : ℝ) ^ q =
      ((3 / 4 : ℝ) ^ (1 / 2 : ℝ)) ^ q * ((3 / 4 : ℝ) ^ (1 / 2 : ℝ)) ^ q := by
    rw [← mul_pow, ← Real.rpow_add (by norm_num)]
    norm_num
  have hfac1 : C_rem * ((3 / 4 : ℝ) ^ (1 / 2 : ℝ)) ^ q ≤ 1 := hQ₀ q hq_geQ
  have hfac2 : ((3 / 4 : ℝ) ^ (1 / 2 : ℝ)) ^ q ≤ θ ^ n := by
    rw [← Real.rpow_natCast ((3 / 4 : ℝ) ^ (1 / 2 : ℝ)) q, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast θ n, ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
    have hM_le_qM : M ≤ q * M := Nat.le_mul_of_pos_left M (by omega)
    have hn_le : (n : ℝ) ≤ 2 * (q : ℝ) * (M : ℝ) := by
      have : n ≤ 2 * (q * M) := by omega
      rw [← Nat.mul_assoc] at this
      exact_mod_cast this
    have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM1
    calc 1 / (4 * (M : ℝ)) * (n : ℝ)
        ≤ 1 / (4 * (M : ℝ)) * (2 * (q : ℝ) * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hn_le (by positivity)
      _ = (1 / 2 : ℝ) * (q : ℝ) := by field_simp [ne_of_gt hM_pos]; ring
  calc (BadSet.ncard : ℝ)
      ≤ C_rem * (3 / 4 : ℝ) ^ q * μ ^ n := hcomb2
    _ = (C_rem * ((3 / 4 : ℝ) ^ (1 / 2 : ℝ)) ^ q) * (((3 / 4 : ℝ) ^ (1 / 2 : ℝ)) ^ q * μ ^ n) := by
        rw [hsplit_34]; ring
    _ ≤ 1 * (θ ^ n * μ ^ n) := by
        refine mul_le_mul hfac1 ?_ (by positivity) (by norm_num)
        exact mul_le_mul_of_nonneg_right hfac2 (by positivity)
    _ = ρ ^ n := by rw [one_mul, ← mul_pow]

end SAWProof

namespace SAWProof

open Filter Topology BigOperators
open OMA.S_saw_one_step_ratio_limit

/-! ## Part 4: Bridge-to-Polygon Joining, Half-Space Arches, and 2-to-1 SAW Splicing -/

section PolygonsAndArches

variable {d : ℕ} [NeZero d]

def e1Idx (hd : 2 ≤ d) : Fin d := ⟨1, by omega⟩

lemma e1Idx_ne_zero (hd : 2 ≤ d) : e1Idx hd ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [e1Idx] at this

def signInt (σ : Bool) : ℤ := if σ then 1 else -1

@[simp] lemma signInt_mul_self (σ : Bool) (z : ℤ) : signInt σ * (signInt σ * z) = z := by
  cases σ <;> simp [signInt]

@[simp] lemma abs_signInt_mul (σ : Bool) (z : ℤ) : |signInt σ * z| = |z| := by
  cases σ <;> simp [signInt]

@[simp] lemma abs_signInt (σ : Bool) : |signInt σ| = 1 := by
  cases σ <;> simp [signInt]

def dirVec (d : ℕ) (r : Fin d) (σ : Bool) : Fin d → ℤ :=
  fun i => signInt σ * stdBasis d r i

lemma l1_dirVec (d : ℕ) (r : Fin d) (σ : Bool) :
    ∑ i : Fin d, |dirVec d r σ i| = 1 := by
  simp only [dirVec, abs_signInt_mul]
  exact l1_stdBasis d r

/-- Involutive `ℓ¹`-isometry of `ℤ^d` fixing coordinate `0` (when `r ≠ 0`) and mapping `e_1 ↦ dirVec d r σ`. -/
def isoVec (hd : 2 ≤ d) (r : Fin d) (σ : Bool) (z : Fin d → ℤ) : Fin d → ℤ :=
  fun i =>
    if r = e1Idx hd then
      (if i = e1Idx hd then signInt σ * z (e1Idx hd) else z i)
    else
      (if i = e1Idx hd then signInt σ * z r
       else if i = r then signInt σ * z (e1Idx hd)
       else z i)

omit [NeZero d] in
lemma isoVec_involutive (hd : 2 ≤ d) (r : Fin d) (σ : Bool) (z : Fin d → ℤ) :
    isoVec hd r σ (isoVec hd r σ z) = z := by
  ext i
  by_cases hr : r = e1Idx hd
  · by_cases hi : i = e1Idx hd
    · simp [isoVec, hr, hi]
    · simp [isoVec, hr, hi]
  · by_cases hi1 : i = e1Idx hd
    · subst hi1; simp [isoVec, hr]
    · by_cases hir : i = r
      · subst hir; simp [isoVec, hr]
      · simp [isoVec, hr, hi1, hir]

omit [NeZero d] in
@[simp] lemma isoVec_zero_vec (hd : 2 ≤ d) (r : Fin d) (σ : Bool) :
    isoVec hd r σ 0 = 0 := by
  ext i
  by_cases hr : r = e1Idx hd <;> by_cases hi1 : i = e1Idx hd <;> by_cases hir : i = r <;>
    simp [isoVec, hr, hi1, hir]

omit [NeZero d] in
lemma isoVec_sub (hd : 2 ≤ d) (r : Fin d) (σ : Bool) (z₁ z₂ : Fin d → ℤ) :
    isoVec hd r σ (z₁ - z₂) = isoVec hd r σ z₁ - isoVec hd r σ z₂ := by
  ext i
  by_cases hr : r = e1Idx hd <;> by_cases hi1 : i = e1Idx hd <;> by_cases hir : i = r <;>
    simp [isoVec, hr, hi1, hir] <;> ring

lemma isoVec_coord0 (hd : 2 ≤ d) {r : Fin d} (hr0 : r ≠ 0) (σ : Bool) (z : Fin d → ℤ) :
    isoVec hd r σ z 0 = z 0 := by
  have h01 : (0 : Fin d) ≠ e1Idx hd := (e1Idx_ne_zero hd).symm
  have h0r : (0 : Fin d) ≠ r := hr0.symm
  by_cases hr : r = e1Idx hd <;> simp [isoVec, hr, h01, h0r]

omit [NeZero d] in
lemma isoVec_e1 (hd : 2 ≤ d) (r : Fin d) (σ : Bool) :
    isoVec hd r σ (stdBasis d (e1Idx hd)) = dirVec d r σ := by
  ext i
  by_cases hr : r = e1Idx hd
  · subst hr
    by_cases hi : i = e1Idx hd <;> simp [isoVec, dirVec, stdBasis, hi]
  · by_cases hi1 : i = e1Idx hd
    · subst hi1; simp [isoVec, hr, dirVec, stdBasis, Ne.symm hr]
    · by_cases hir : i = r
      · subst hir; simp [isoVec, hr, dirVec, stdBasis]
      · simp [isoVec, hr, hi1, hir, dirVec, stdBasis]

omit [NeZero d] in
lemma l1_isoVec (hd : 2 ≤ d) (r : Fin d) (σ : Bool) (z : Fin d → ℤ) :
    ∑ i : Fin d, |isoVec hd r σ z i| = ∑ i : Fin d, |z i| := by
  let π : Fin d ≃ Fin d := Equiv.swap (e1Idx hd) r
  have hterm : ∀ i : Fin d, |isoVec hd r σ z i| = |z (π i)| := by
    intro i
    by_cases hr : r = e1Idx hd
    · subst hr
      by_cases hi : i = e1Idx hd <;> simp [π, isoVec, hi]
    · by_cases hi1 : i = e1Idx hd
      · subst hi1; simp [π, isoVec, hr, Equiv.swap_apply_left]
      · by_cases hir : i = r
        · subst hir; simp [π, isoVec, hr, Equiv.swap_apply_right]
        · simp [π, isoVec, hr, hi1, hir, Equiv.swap_apply_of_ne_of_ne hi1 hir]
  simp_rw [hterm]
  exact Equiv.sum_comp π (fun i => |z i|)

omit [NeZero d] in
/-- Classification of unit `ℓ¹`-vectors in `ℤ^d`. -/
lemma unit_l1_eq_dirVec {u : Fin d → ℤ} (hu : ∑ i : Fin d, |u i| = 1) :
    ∃ r : Fin d, ∃ σ : Bool, u = dirVec d r σ := by
  have hex : ∃ r : Fin d, |u r| ≠ 0 := by
    by_contra h0
    rw [not_exists] at h0
    have hsum0 : ∑ i : Fin d, |u i| = 0 :=
      Finset.sum_eq_zero fun i _ => by have := h0 i; rw [not_ne_iff] at this; exact this
    omega
  obtain ⟨r, hr⟩ := hex
  have hur_ge : 1 ≤ |u r| := by
    have := abs_nonneg (u r); omega
  have hother : ∀ i : Fin d, i ≠ r → u i = 0 := by
    intro i hi
    have hpair : |u r| + |u i| ≤ ∑ j : Fin d, |u j| := by
      have hsub : ({r, i} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum2 : ∑ j ∈ ({r, i} : Finset (Fin d)), |u j| = |u r| + |u i| :=
        Finset.sum_pair hi.symm
      rw [← hsum2]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    have hui_nn := abs_nonneg (u i)
    have : |u i| = 0 := by omega
    exact abs_eq_zero.mp this
  have hur_eq1 : |u r| = 1 := by
    have hsplit : ∑ j : Fin d, |u j| = |u r| + ∑ j ∈ Finset.univ.erase r, |u j| := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have herase0 : ∑ j ∈ Finset.univ.erase r, |u j| = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [hother j (Finset.ne_of_mem_erase hj), abs_zero]
    omega
  rcases eq_or_eq_neg_of_abs_eq hur_eq1 with hpos | hneg
  · refine ⟨r, true, ?_⟩
    ext i
    by_cases hi : i = r
    · subst hi; simp [dirVec, signInt, stdBasis, hpos]
    · simp [dirVec, signInt, stdBasis, hi, hother i hi]
  · refine ⟨r, false, ?_⟩
    ext i
    by_cases hi : i = r
    · subst hi; simp [dirVec, signInt, stdBasis, hneg]
    · simp [dirVec, signInt, stdBasis, hi, hother i hi]

lemma unit_l1_of_coord0_pos {u : Fin d → ℤ} (hu : ∑ i : Fin d, |u i| = 1) (hpos : 0 < u 0) :
    u = stdBasis d 0 := by
  obtain ⟨r, σ, rfl⟩ := unit_l1_eq_dirVec hu
  have hr0 : r = 0 := by
    by_contra hne
    simp [dirVec, stdBasis, Ne.symm hne] at hpos
  subst hr0
  cases σ
  · simp [dirVec, signInt, stdBasis] at hpos
  · ext i; simp [dirVec, signInt]

lemma unit_l1_of_coord0_neg {u : Fin d → ℤ} (hu : ∑ i : Fin d, |u i| = 1) (hneg : u 0 < 0) :
    u = -stdBasis d 0 := by
  obtain ⟨r, σ, rfl⟩ := unit_l1_eq_dirVec hu
  have hr0 : r = 0 := by
    by_contra hne
    simp [dirVec, stdBasis, Ne.symm hne] at hneg
  subst hr0
  cases σ
  · ext i; simp [dirVec, signInt]
  · simp [dirVec, signInt, stdBasis] at hneg

lemma unit_l1_of_coord0_zero {u : Fin d → ℤ} (hu : ∑ i : Fin d, |u i| = 1) (hz : u 0 = 0) :
    ∃ r : Fin d, r ≠ 0 ∧ ∃ σ : Bool, u = dirVec d r σ := by
  obtain ⟨r, σ, rfl⟩ := unit_l1_eq_dirVec hu
  have hr0 : r ≠ 0 := by
    intro h
    subst h
    cases σ <;> simp [dirVec, signInt, stdBasis] at hz
  exact ⟨r, hr0, σ, rfl⟩

/-! ### Step 1: Joining Two `m'`-Step Bridges of Equal Endpoint (`Theorem 2.8`) -/

/-- `L`-step SAWs ending at `e_1`. -/
def endE1Saw (d L : ℕ) (hd : 2 ≤ d) : Set (Fin (L + 1) → Fin d → ℤ) :=
  {ρ ∈ saw d L | ρ (Fin.last L) = stdBasis d (e1Idx hd)}

lemma finite_endE1Saw (d L : ℕ) (hd : 2 ≤ d) : (endE1Saw d L hd).Finite :=
  (finite_saw d L).subset fun _ h => h.1

def proj2 (hd : 2 ≤ d) (x y : Fin d → ℤ) : ℤ :=
  - x (e1Idx hd) * y 0 + x 0 * y (e1Idx hd)

lemma proj2_self (hd : 2 ≤ d) (x : Fin d → ℤ) : proj2 hd x x = 0 := by
  dsimp [proj2]; ring

lemma proj2_add (hd : 2 ≤ d) (x y z : Fin d → ℤ) :
    proj2 hd x (y + z) = proj2 hd x y + proj2 hd x z := by
  dsimp [proj2]; ring

lemma proj2_sub (hd : 2 ≤ d) (x y z : Fin d → ℤ) :
    proj2 hd x (y - z) = proj2 hd x y - proj2 hd x z := by
  dsimp [proj2]; ring

lemma proj2_e1 (hd : 2 ≤ d) (x : Fin d → ℤ) :
    proj2 hd x (stdBasis d (e1Idx hd)) = x 0 := by
  have hne : (0 : Fin d) ≠ e1Idx hd := (e1Idx_ne_zero hd).symm
  simp [proj2, stdBasis, hne]

/-- Swap the prefix `[0, i]` and suffix `[i, m']` of an `m'`-step bridge `ω`. -/
def swapBridge {m' : ℕ} (ω : Fin (m' + 1) → Fin d → ℤ) (i : Fin (m' + 1)) :
    Fin (m' + 1) → Fin d → ℤ :=
  fun s =>
    if hs : s.1 ≤ m' - i.1 then
      ω ⟨i.1 + s.1, by omega⟩ - ω i
    else
      ω ⟨s.1 - (m' - i.1), by omega⟩ + ω (Fin.last m') - ω i

/-- Inverse of `swapBridge · i` on walks with `ω 0 = 0`. -/
def unswapBridge {m' : ℕ} (ωbar : Fin (m' + 1) → Fin d → ℤ) (i : Fin (m' + 1)) :
    Fin (m' + 1) → Fin d → ℤ :=
  fun r =>
    if hr : r.1 < i.1 then
      ωbar ⟨r.1 + (m' - i.1), by omega⟩ - ωbar ⟨m' - i.1, by omega⟩
    else
      ωbar ⟨r.1 - i.1, by omega⟩ + (ωbar (Fin.last m') - ωbar ⟨m' - i.1, by omega⟩)

omit [NeZero d] in
lemma unswapBridge_swapBridge {m' : ℕ} {ω : Fin (m' + 1) → Fin d → ℤ} (h0 : ω 0 = 0)
    (i : Fin (m' + 1)) :
    unswapBridge (swapBridge ω i) i = ω := by
  have hmid : swapBridge ω i ⟨m' - i.1, by omega⟩ = ω (Fin.last m') - ω i := by
    have hle : (⟨m' - i.1, by omega⟩ : Fin (m' + 1)).1 ≤ m' - i.1 := le_rfl
    simp only [swapBridge, dif_pos hle]
    have hidx : (⟨i.1 + (m' - i.1), by omega⟩ : Fin (m' + 1)) = Fin.last m' :=
      Fin.ext (by change i.1 + (m' - i.1) = m'; omega)
    rw [hidx]
  have hlast : swapBridge ω i (Fin.last m') = ω (Fin.last m') := by
    by_cases hi0 : i.1 = 0
    · have hle : (Fin.last m').1 ≤ m' - i.1 := by simp [Fin.last, hi0]
      have hieq : i = 0 := Fin.ext hi0
      have hidx : (⟨i.1 + (Fin.last m').1, by simp [Fin.last, hi0]⟩ : Fin (m' + 1)) = Fin.last m' :=
        Fin.ext (by simp [Fin.last, hi0])
      dsimp only [swapBridge]
      rw [dif_pos hle, hidx, hieq, h0, sub_zero]
    · have hnot : ¬ ((Fin.last m').1 ≤ m' - i.1) := by change ¬ (m' ≤ m' - i.1); omega
      simp only [swapBridge, dif_neg hnot]
      have hidx : (⟨(Fin.last m').1 - (m' - i.1), by change m' - (m' - i.1) < m' + 1; omega⟩ : Fin (m' + 1)) = i :=
        Fin.ext (by change m' - (m' - i.1) = i.1; omega)
      rw [hidx]
      ext k; simp only [Pi.add_apply, Pi.sub_apply]; ring
  ext r k
  by_cases hri : r.1 < i.1
  · simp only [unswapBridge, dif_pos hri]
    rw [hmid]
    rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
    · have hreq : r = 0 := Fin.ext hr0
      have hidx : (⟨r.1 + (m' - i.1), by omega⟩ : Fin (m' + 1)) = ⟨m' - i.1, by omega⟩ :=
        Fin.ext (by change r.1 + (m' - i.1) = m' - i.1; omega)
      rw [hidx, hmid, hreq, h0]; simp
    · have hnot : ¬ (r.1 + (m' - i.1) ≤ m' - i.1) := by omega
      simp only [swapBridge, dif_neg hnot]
      have hidx : (⟨r.1 + (m' - i.1) - (m' - i.1), by omega⟩ : Fin (m' + 1)) = r :=
        Fin.ext (by change r.1 + (m' - i.1) - (m' - i.1) = r.1; omega)
      rw [hidx]
      simp only [Pi.add_apply, Pi.sub_apply]; ring
  · have hle : r.1 - i.1 ≤ m' - i.1 := by omega
    simp only [unswapBridge, dif_neg hri]
    rw [hmid, hlast]
    simp only [swapBridge, dif_pos hle]
    have hidx : (⟨i.1 + (r.1 - i.1), by omega⟩ : Fin (m' + 1)) = r :=
      Fin.ext (by change i.1 + (r.1 - i.1) = r.1; omega)
    rw [hidx]
    simp only [Pi.add_apply, Pi.sub_apply]; ring

lemma swapBridge_mem_saw {m' : ℕ} {ω : Fin (m' + 1) → Fin d → ℤ} (hω : ω ∈ bridge d m')
    (i : Fin (m' + 1)) :
    swapBridge ω i ∈ saw d m' ∧
    swapBridge ω i (Fin.last m') = ω (Fin.last m') ∧
    ∀ hd : 2 ≤ d, ∀ s : Fin (m' + 1),
      proj2 hd (ω (Fin.last m')) (swapBridge ω i s) ∈
        (Finset.univ.image fun r : Fin (m' + 1) =>
          proj2 hd (ω (Fin.last m')) (ω r) - proj2 hd (ω (Fin.last m')) (ω i)) := by
  have h0 : ω 0 = 0 := hω.1.1
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- `swapBridge ω i 0 = 0`
    have hle : (0 : Fin (m' + 1)).1 ≤ m' - i.1 := by simp
    simp only [swapBridge, dif_pos hle]
    have hidx : (⟨i.1 + (0 : Fin (m' + 1)).1, by omega⟩ : Fin (m' + 1)) = i :=
      Fin.ext (by simp)
    rw [hidx, sub_self]
  · -- Injective!
    intro a b hab
    by_cases ha : a.1 ≤ m' - i.1 <;> by_cases hb : b.1 ≤ m' - i.1
    · simp only [swapBridge, dif_pos ha, dif_pos hb] at hab
      have hEq : ω ⟨i.1 + a.1, by omega⟩ = ω ⟨i.1 + b.1, by omega⟩ := sub_left_inj.mp hab
      have := Fin.mk.inj (hω.1.2.1 hEq)
      exact Fin.ext (by omega)
    · simp only [swapBridge, dif_pos ha, dif_neg hb] at hab
      have hEq : ω ⟨i.1 + a.1, by omega⟩ = ω ⟨b.1 - (m' - i.1), by omega⟩ + ω (Fin.last m') := by
        ext k; have hk := congrFun hab k; simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢; omega
      have hbr_b := (hω.2 ⟨b.1 - (m' - i.1), by omega⟩ (by change 0 < b.1 - (m' - i.1); omega)).1
      have hbr_a : ω ⟨i.1 + a.1, by omega⟩ 0 ≤ ω (Fin.last m') 0 := by
        rcases Nat.eq_zero_or_pos (i.1 + a.1) with hza | hpa
        · have hidx : (⟨i.1 + a.1, by omega⟩ : Fin (m' + 1)) = 0 := Fin.ext hza
          rw [hidx, h0]
          rcases Nat.eq_zero_or_pos m' with rfl | hm'pos
          · omega
          · have := (hω.2 (Fin.last m') (by simp [Fin.last]; omega)).1; simp at *; omega
        · exact (hω.2 ⟨i.1 + a.1, by omega⟩ hpa).2
      have h0_eq := congrFun hEq 0
      simp only [Pi.add_apply] at h0_eq
      omega
    · simp only [swapBridge, dif_neg ha, dif_pos hb] at hab
      have hEq : ω ⟨i.1 + b.1, by omega⟩ = ω ⟨a.1 - (m' - i.1), by omega⟩ + ω (Fin.last m') := by
        ext k; have hk := congrFun hab k; simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢; omega
      have hbr_a := (hω.2 ⟨a.1 - (m' - i.1), by omega⟩ (by change 0 < a.1 - (m' - i.1); omega)).1
      have hbr_b : ω ⟨i.1 + b.1, by omega⟩ 0 ≤ ω (Fin.last m') 0 := by
        rcases Nat.eq_zero_or_pos (i.1 + b.1) with hzb | hpb
        · have hidx : (⟨i.1 + b.1, by omega⟩ : Fin (m' + 1)) = 0 := Fin.ext hzb
          rw [hidx, h0]
          rcases Nat.eq_zero_or_pos m' with rfl | hm'pos
          · omega
          · have := (hω.2 (Fin.last m') (by simp [Fin.last]; omega)).1; simp at *; omega
        · exact (hω.2 ⟨i.1 + b.1, by omega⟩ hpb).2
      have h0_eq := congrFun hEq 0
      simp only [Pi.add_apply] at h0_eq
      omega
    · simp only [swapBridge, dif_neg ha, dif_neg hb] at hab
      have hEq : ω ⟨a.1 - (m' - i.1), by omega⟩ = ω ⟨b.1 - (m' - i.1), by omega⟩ := by
        ext k; have hk := congrFun hab k; simp only [Pi.add_apply, Pi.sub_apply] at hk; omega
      have := Fin.mk.inj (hω.1.2.1 hEq)
      exact Fin.ext (by omega)
  · -- Unit `ℓ¹`-steps
    intro j
    by_cases hj : j.1 + 1 ≤ m' - i.1
    · have hs : j.succ.1 ≤ m' - i.1 := by rw [Fin.val_succ]; omega
      have hc : j.castSucc.1 ≤ m' - i.1 := by rw [Fin.val_castSucc]; omega
      have hdiff : ∀ k, swapBridge ω i j.succ k - swapBridge ω i j.castSucc k =
          ω (⟨i.1 + j.1, by omega⟩ : Fin m').succ k -
          ω (⟨i.1 + j.1, by omega⟩ : Fin m').castSucc k := by
        intro k
        simp only [swapBridge, dif_pos hs, dif_pos hc, Pi.sub_apply]
        have h1 : (⟨i.1 + j.succ.1, by omega⟩ : Fin (m' + 1)) =
            (⟨i.1 + j.1, by omega⟩ : Fin m').succ :=
          Fin.ext (by change i.1 + j.succ.1 = i.1 + j.1 + 1; rw [Fin.val_succ]; omega)
        have h2 : (⟨i.1 + j.castSucc.1, by omega⟩ : Fin (m' + 1)) =
            (⟨i.1 + j.1, by omega⟩ : Fin m').castSucc :=
          Fin.ext (by change i.1 + j.castSucc.1 = i.1 + j.1; rw [Fin.val_castSucc])
        rw [h1, h2]; ring
      simp_rw [hdiff]
      exact hω.1.2.2 ⟨i.1 + j.1, by omega⟩
    · have hs : ¬ (j.succ.1 ≤ m' - i.1) := by rw [Fin.val_succ]; omega
      have hwc : swapBridge ω i j.castSucc =
          ω ⟨j.castSucc.1 - (m' - i.1), by omega⟩ + ω (Fin.last m') - ω i := by
        by_cases hjeq : j.1 = m' - i.1
        · have hc : j.castSucc.1 ≤ m' - i.1 := by rw [Fin.val_castSucc]; omega
          simp only [swapBridge, dif_pos hc]
          have h1 : (⟨i.1 + j.castSucc.1, by omega⟩ : Fin (m' + 1)) = Fin.last m' :=
            Fin.ext (by change i.1 + j.castSucc.1 = m'; rw [Fin.val_castSucc]; omega)
          have h2 : (⟨j.castSucc.1 - (m' - i.1), by omega⟩ : Fin (m' + 1)) = 0 :=
            Fin.ext (by change j.castSucc.1 - (m' - i.1) = 0; rw [Fin.val_castSucc]; omega)
          rw [h1, h2, h0, zero_add]
        · have hc : ¬ (j.castSucc.1 ≤ m' - i.1) := by rw [Fin.val_castSucc]; omega
          simp only [swapBridge, dif_neg hc]
      have hdiff : ∀ k, swapBridge ω i j.succ k - swapBridge ω i j.castSucc k =
          ω (⟨j.1 - (m' - i.1), by omega⟩ : Fin m').succ k -
          ω (⟨j.1 - (m' - i.1), by omega⟩ : Fin m').castSucc k := by
        intro k
        rw [hwc]
        simp only [swapBridge, dif_neg hs, Pi.add_apply, Pi.sub_apply]
        have h1 : (⟨j.succ.1 - (m' - i.1), by omega⟩ : Fin (m' + 1)) =
            (⟨j.1 - (m' - i.1), by omega⟩ : Fin m').succ :=
          Fin.ext (by change j.succ.1 - (m' - i.1) = j.1 - (m' - i.1) + 1; rw [Fin.val_succ]; omega)
        have h2 : (⟨j.castSucc.1 - (m' - i.1), by omega⟩ : Fin (m' + 1)) =
            (⟨j.1 - (m' - i.1), by omega⟩ : Fin m').castSucc :=
          Fin.ext (by change j.castSucc.1 - (m' - i.1) = j.1 - (m' - i.1); rw [Fin.val_castSucc])
        rw [h1, h2]; ring
      simp_rw [hdiff]
      exact hω.1.2.2 ⟨j.1 - (m' - i.1), by omega⟩
  · -- `swapBridge ω i (Fin.last m') = ω (Fin.last m')`
    by_cases hi0 : i.1 = 0
    · have hle : (Fin.last m').1 ≤ m' - i.1 := by simp [Fin.last, hi0]
      have hieq : i = 0 := Fin.ext hi0
      have hidx : (⟨i.1 + (Fin.last m').1, by simp [Fin.last, hi0]⟩ : Fin (m' + 1)) = Fin.last m' :=
        Fin.ext (by simp [Fin.last, hi0])
      dsimp only [swapBridge]
      rw [dif_pos hle, hidx, hieq, h0, sub_zero]
    · have hnot : ¬ ((Fin.last m').1 ≤ m' - i.1) := by change ¬ (m' ≤ m' - i.1); omega
      simp only [swapBridge, dif_neg hnot]
      have hidx : (⟨(Fin.last m').1 - (m' - i.1), by change m' - (m' - i.1) < m' + 1; omega⟩ : Fin (m' + 1)) = i :=
        Fin.ext (by change m' - (m' - i.1) = i.1; omega)
      rw [hidx]
      ext k; simp only [Pi.add_apply, Pi.sub_apply]; ring
  · -- `proj2` values are shifts of `proj2 hd x (ω r) - proj2 hd x (ω i)`!
    intro hd s
    rw [Finset.mem_image]
    by_cases hs : s.1 ≤ m' - i.1
    · refine ⟨⟨i.1 + s.1, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only [swapBridge, dif_pos hs, proj2_sub]
    · refine ⟨⟨s.1 - (m' - i.1), by omega⟩, Finset.mem_univ _, ?_⟩
      simp only [swapBridge, dif_neg hs, proj2_sub, proj2_add, proj2_self, add_zero]

/-- Join `ubar` (`0 → x`, `proj2 ≤ 0`) and `vbar` (`0 → x`, `proj2 ≥ 0`) across step `+e_1`. -/
def joinSawE1 {m' : ℕ} (hd : 2 ≤ d) (ubar vbar : Fin (m' + 1) → Fin d → ℤ) :
    Fin (2 * m' + 1 + 1) → Fin d → ℤ :=
  fun s =>
    if hs : s.1 ≤ m' then ubar ⟨s.1, Nat.lt_succ_of_le hs⟩
    else stdBasis d (e1Idx hd) + vbar ⟨2 * m' + 1 - s.1, by omega⟩

lemma joinSawE1_mem_endE1Saw {m' : ℕ} (hd : 2 ≤ d) (hm' : 1 ≤ m')
    {ubar vbar : Fin (m' + 1) → Fin d → ℤ}
    (hu : ubar ∈ saw d m') (hv : vbar ∈ saw d m')
    (hend : ubar (Fin.last m') = vbar (Fin.last m'))
    (hx0 : 1 ≤ ubar (Fin.last m') 0)
    (hu_proj : ∀ s : Fin (m' + 1), proj2 hd (ubar (Fin.last m')) (ubar s) ≤ 0)
    (hv_proj : ∀ s : Fin (m' + 1), 0 ≤ proj2 hd (ubar (Fin.last m')) (vbar s)) :
    joinSawE1 hd ubar vbar ∈ endE1Saw d (2 * m' + 1) hd := by
  let x := ubar (Fin.last m')
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [joinSawE1, hu.1]
  · intro a b hab
    by_cases ha : a.1 ≤ m' <;> by_cases hb : b.1 ≤ m'
    · simp only [joinSawE1, dif_pos ha, dif_pos hb] at hab
      exact Fin.ext (Fin.mk.inj (hu.2.1 hab))
    · exfalso
      simp only [joinSawE1, dif_pos ha, dif_neg hb] at hab
      have hp1 := hu_proj ⟨a.1, Nat.lt_succ_of_le ha⟩
      have hp2 := hv_proj ⟨2 * m' + 1 - b.1, by omega⟩
      have hpeq := congrArg (proj2 hd x) hab
      rw [proj2_add, proj2_e1] at hpeq
      dsimp [x] at hpeq
      omega
    · exfalso
      simp only [joinSawE1, dif_neg ha, dif_pos hb] at hab
      have hp1 := hu_proj ⟨b.1, Nat.lt_succ_of_le hb⟩
      have hp2 := hv_proj ⟨2 * m' + 1 - a.1, by omega⟩
      have hpeq := congrArg (proj2 hd x) hab
      rw [proj2_add, proj2_e1] at hpeq
      dsimp [x] at hpeq
      omega
    · simp only [joinSawE1, dif_neg ha, dif_neg hb] at hab
      have hvEq : vbar ⟨2 * m' + 1 - a.1, by omega⟩ = vbar ⟨2 * m' + 1 - b.1, by omega⟩ :=
        (add_right_inj _).mp hab
      have := Fin.mk.inj (hv.2.1 hvEq)
      exact Fin.ext (by omega)
  · intro j
    by_cases hj1 : j.1 + 1 ≤ m'
    · have hs : j.succ.1 ≤ m' := by rw [Fin.val_succ]; omega
      have hc : j.castSucc.1 ≤ m' := by rw [Fin.val_castSucc]; omega
      have hdiff : ∀ k, joinSawE1 hd ubar vbar j.succ k - joinSawE1 hd ubar vbar j.castSucc k =
          ubar (⟨j.1, by omega⟩ : Fin m').succ k - ubar (⟨j.1, by omega⟩ : Fin m').castSucc k := by
        intro k
        simp only [joinSawE1, dif_pos hs, dif_pos hc]
        rfl
      simp_rw [hdiff]
      exact hu.2.2 ⟨j.1, by omega⟩
    · by_cases hj2 : j.1 = m'
      · have hs : ¬ (j.succ.1 ≤ m') := by rw [Fin.val_succ]; omega
        have hc : j.castSucc.1 ≤ m' := by rw [Fin.val_castSucc]; omega
        have hdiff : ∀ k, joinSawE1 hd ubar vbar j.succ k - joinSawE1 hd ubar vbar j.castSucc k =
            stdBasis d (e1Idx hd) k := by
          intro k
          simp only [joinSawE1, dif_neg hs, dif_pos hc, Pi.add_apply]
          have h1 : (⟨2 * m' + 1 - j.succ.1, by omega⟩ : Fin (m' + 1)) = Fin.last m' :=
            Fin.ext (by change 2 * m' + 1 - j.succ.1 = m'; rw [Fin.val_succ]; omega)
          have h2 : (⟨j.castSucc.1, by omega⟩ : Fin (m' + 1)) = Fin.last m' :=
            Fin.ext (by change j.castSucc.1 = m'; rw [Fin.val_castSucc]; omega)
          rw [h1, h2, hend]; ring
        simp_rw [hdiff]
        exact l1_stdBasis d (e1Idx hd)
      · have hs : ¬ (j.succ.1 ≤ m') := by rw [Fin.val_succ]; omega
        have hc : ¬ (j.castSucc.1 ≤ m') := by rw [Fin.val_castSucc]; omega
        have hdiff : ∀ k, |joinSawE1 hd ubar vbar j.succ k - joinSawE1 hd ubar vbar j.castSucc k| =
            |vbar (⟨2 * m' - j.1, by omega⟩ : Fin m').succ k -
             vbar (⟨2 * m' - j.1, by omega⟩ : Fin m').castSucc k| := by
          intro k
          simp only [joinSawE1, dif_neg hs, dif_neg hc, Pi.add_apply]
          have h1 : (⟨2 * m' + 1 - j.succ.1, by omega⟩ : Fin (m' + 1)) =
              (⟨2 * m' - j.1, by omega⟩ : Fin m').castSucc :=
            Fin.ext (by change 2 * m' + 1 - j.succ.1 = 2 * m' - j.1; rw [Fin.val_succ]; omega)
          have h2 : (⟨2 * m' + 1 - j.castSucc.1, by omega⟩ : Fin (m' + 1)) =
              (⟨2 * m' - j.1, by omega⟩ : Fin m').succ :=
            Fin.ext (by change 2 * m' + 1 - j.castSucc.1 = 2 * m' - j.1 + 1; rw [Fin.val_castSucc]; omega)
          rw [h1, h2]
          rw [show stdBasis d (e1Idx hd) k + vbar (⟨2 * m' - j.1, by omega⟩ : Fin m').castSucc k -
              (stdBasis d (e1Idx hd) k + vbar (⟨2 * m' - j.1, by omega⟩ : Fin m').succ k) =
              -(vbar (⟨2 * m' - j.1, by omega⟩ : Fin m').succ k -
                vbar (⟨2 * m' - j.1, by omega⟩ : Fin m').castSucc k) by ring, abs_neg]
        simp_rw [hdiff]
        exact hv.2.2 ⟨2 * m' - j.1, by omega⟩
  · have hnot : ¬ ((Fin.last (2 * m' + 1)).1 ≤ m') := by simp [Fin.last]; omega
    simp only [joinSawE1, dif_neg hnot]
    have hidx : (⟨2 * m' + 1 - (Fin.last (2 * m' + 1)).1, by omega⟩ : Fin (m' + 1)) = 0 :=
      Fin.ext (by simp [Fin.last])
    rw [hidx, hv.1, add_zero]

/-- Cauchy–Schwarz + Bridge-Joining Lower Bound on `(endE1Saw d (2 * m' + 1) hd).ncard` (`m' ≥ 1`). -/
lemma bCount_sq_le_endE1Saw (hd : 2 ≤ d) (m' : ℕ) (hm' : 1 ≤ m') :
    ((bCount d m' : ℝ)) ^ 2 ≤
      ((m' + 1 : ℝ) ^ 2) * ((2 * (m' : ℝ) + 1) ^ d) * ((endE1Saw d (2 * m' + 1) hd).ncard : ℝ) := by
  classical
  -- Step A: Inject `SameEnd := {(ω, υ) ∈ bridge d m' × bridge d m' | ω m' = υ m'}`
  -- into `endE1Saw d (2 * m' + 1) hd × Fin (m' + 1) × Fin (m' + 1)`!
  let SameEnd : Set ((Fin (m' + 1) → Fin d → ℤ) × (Fin (m' + 1) → Fin d → ℤ)) :=
    {p ∈ bridge d m' ×ˢ bridge d m' | p.1 (Fin.last m') = p.2 (Fin.last m')}
  have hex_max : ∀ ω : Fin (m' + 1) → Fin d → ℤ,
      ∃ i : Fin (m' + 1), ∀ r : Fin (m' + 1),
        proj2 hd (ω (Fin.last m')) (ω r) ≤ proj2 hd (ω (Fin.last m')) (ω i) := by
    intro ω
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
      (fun r : Fin (m' + 1) => proj2 hd (ω (Fin.last m')) (ω r)) Finset.univ_nonempty
    exact ⟨i, fun r => hi r (Finset.mem_univ r)⟩
  have hex_min : ∀ x : Fin d → ℤ, ∀ υ : Fin (m' + 1) → Fin d → ℤ,
      ∃ j : Fin (m' + 1), ∀ r : Fin (m' + 1),
        proj2 hd x (υ j) ≤ proj2 hd x (υ r) := by
    intro x υ
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
      (fun r : Fin (m' + 1) => proj2 hd x (υ r)) Finset.univ_nonempty
    exact ⟨j, fun r => hj r (Finset.mem_univ r)⟩
  let argMaxP (ω : Fin (m' + 1) → Fin d → ℤ) : Fin (m' + 1) := (hex_max ω).choose
  let argMinP (x : Fin d → ℤ) (υ : Fin (m' + 1) → Fin d → ℤ) : Fin (m' + 1) := (hex_min x υ).choose
  let Ψ : ((Fin (m' + 1) → Fin d → ℤ) × (Fin (m' + 1) → Fin d → ℤ)) →
      (Fin (2 * m' + 1 + 1) → Fin d → ℤ) × (Fin (m' + 1) × Fin (m' + 1)) :=
    fun p =>
      let i := argMaxP p.1
      let j := argMinP (p.1 (Fin.last m')) p.2
      (joinSawE1 hd (swapBridge p.1 i) (swapBridge p.2 j), (i, j))
  have hΨ_maps : Set.MapsTo Ψ SameEnd
      (endE1Saw d (2 * m' + 1) hd ×ˢ (Set.univ : Set (Fin (m' + 1) × Fin (m' + 1)))) := by
    rintro ⟨ω, υ⟩ ⟨⟨hω, hυ⟩, hend⟩
    dsimp only at hω hυ hend
    refine ⟨?_, trivial⟩
    let i := argMaxP ω
    let j := argMinP (ω (Fin.last m')) υ
    obtain ⟨hu_saw, hu_end, hu_pr⟩ := swapBridge_mem_saw hω i
    obtain ⟨hv_saw, hv_end, hv_pr⟩ := swapBridge_mem_saw hυ j
    have hx0 : 1 ≤ (swapBridge ω i (Fin.last m')) 0 := by
      rw [hu_end]
      have := (hω.2 (Fin.last m') (by simp [Fin.last]; omega)).1
      omega
    refine joinSawE1_mem_endE1Saw hd hm' hu_saw hv_saw (by rw [hu_end, hv_end, hend]) hx0 ?_ ?_
    · intro s
      rw [hu_end]
      obtain ⟨r, _, hrEq⟩ := Finset.mem_image.mp (hu_pr hd s)
      rw [← hrEq]
      have := (hex_max ω).choose_spec r
      change proj2 hd (ω (Fin.last m')) (ω r) ≤ proj2 hd (ω (Fin.last m')) (ω i) at this
      omega
    · intro s
      rw [hu_end]
      have harg : proj2 hd (ω (Fin.last m')) (swapBridge υ j s) =
          proj2 hd (υ (Fin.last m')) (swapBridge υ j s) := by rw [hend]
      rw [harg]
      obtain ⟨r, _, hrEq⟩ := Finset.mem_image.mp (hv_pr hd s)
      rw [← hrEq, ← hend]
      have := (hex_min (ω (Fin.last m')) υ).choose_spec r
      change proj2 hd (ω (Fin.last m')) (υ j) ≤ proj2 hd (ω (Fin.last m')) (υ r) at this
      omega
  have hΨ_inj : Set.InjOn Ψ SameEnd := by
    rintro ⟨ω₁, υ₁⟩ ⟨⟨hω₁, hυ₁⟩, _⟩ ⟨ω₂, υ₂⟩ ⟨⟨hω₂, hυ₂⟩, _⟩ hEq
    dsimp only at hω₁ hυ₁ hω₂ hυ₂
    have hρ : (Ψ (ω₁, υ₁)).1 = (Ψ (ω₂, υ₂)).1 := congrArg Prod.fst hEq
    have hij : (Ψ (ω₁, υ₁)).2 = (Ψ (ω₂, υ₂)).2 := congrArg Prod.snd hEq
    have hi : argMaxP ω₁ = argMaxP ω₂ := congrArg Prod.fst hij
    have hj : argMinP (ω₁ (Fin.last m')) υ₁ = argMinP (ω₂ (Fin.last m')) υ₂ := congrArg Prod.snd hij
    let i := argMaxP ω₂
    let j := argMinP (ω₂ (Fin.last m')) υ₂
    have hubar : swapBridge ω₁ i = swapBridge ω₂ i := by
      ext s k
      have hs : s.1 ≤ m' := Nat.le_of_lt_succ s.2
      have h1 := congrFun (congrFun hρ ⟨s.1, by omega⟩) k
      simpa [Ψ, hi, i, joinSawE1, dif_pos hs] using h1
    have hvbar : swapBridge υ₁ j = swapBridge υ₂ j := by
      ext r k
      have hr_not : ¬ (2 * m' + 1 - r.1 ≤ m') := by omega
      have h1 := congrFun (congrFun hρ ⟨2 * m' + 1 - r.1, by omega⟩) k
      simp only [Ψ, hj, joinSawE1, dif_neg hr_not, Pi.add_apply] at h1
      have hidx : (⟨2 * m' + 1 - (2 * m' + 1 - r.1), by omega⟩ : Fin (m' + 1)) = r :=
        Fin.ext (by change 2 * m' + 1 - (2 * m' + 1 - r.1) = r.1; omega)
      rw [hidx] at h1
      dsimp only [j] at h1 ⊢
      omega
    have hω_eq : ω₁ = ω₂ := by
      rw [← unswapBridge_swapBridge hω₁.1.1 i, ← unswapBridge_swapBridge hω₂.1.1 i, hubar]
    have hυ_eq : υ₁ = υ₂ := by
      rw [← unswapBridge_swapBridge hυ₁.1.1 j, ← unswapBridge_swapBridge hυ₂.1.1 j, hvbar]
    exact Prod.ext hω_eq hυ_eq
  have hSame_le : SameEnd.ncard ≤ (endE1Saw d (2 * m' + 1) hd).ncard * ((m' + 1) * (m' + 1)) := by
    have hcod_fin := (finite_endE1Saw d (2 * m' + 1) hd).prod
      (Set.toFinite (Set.univ : Set (Fin (m' + 1) × Fin (m' + 1))))
    have hle := Set.ncard_le_ncard_of_injOn Ψ hΨ_maps hΨ_inj hcod_fin
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fin] at hle
    exact hle
  -- Step B: Decompose `bridge d m'` by endpoint `x ∈ BoxFin := (Icc (-m') m')^d` and apply Cauchy–Schwarz!
  let BoxFin : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d => Finset.Icc (-(m' : ℤ)) (m' : ℤ)
  have hBox_card : BoxFin.card = (2 * m' + 1) ^ d := by
    simp only [BoxFin, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1; omega
  let bEnd (x : Fin d → ℤ) : Set (Fin (m' + 1) → Fin d → ℤ) :=
    {ω ∈ bridge d m' | ω (Fin.last m') = x}
  have hbEnd_fin : ∀ x, (bEnd x).Finite :=
    fun x => (finite_bridge d m').subset fun _ h => h.1
  have hb_union : bridge d m' = ⋃ x ∈ (BoxFin : Set (Fin d → ℤ)), bEnd x := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_coe]
    constructor
    · intro hω
      refine ⟨ω (Fin.last m'), ?_, hω, rfl⟩
      rw [Fintype.mem_piFinset]
      intro k
      rw [Finset.mem_Icc]
      exact abs_le.mp (saw_coord_abs_le hω.1 (Fin.last m') k)
    · rintro ⟨_, _, hω, _⟩
      exact hω
  have hbEnd_disj : ∀ x ∈ BoxFin, ∀ y ∈ BoxFin, x ≠ y → Disjoint (bEnd x) (bEnd y) := by
    intro x _ y _ hne
    rw [Set.disjoint_left]
    intro ω hx hy
    exact hne (hx.2.symm.trans hy.2)
  have hbCount_sum : bCount d m' = ∑ x ∈ BoxFin, (bEnd x).ncard := by
    unfold bCount
    rw [hb_union, ncard_biUnion_finset_eq BoxFin bEnd (fun x _ => hbEnd_fin x) hbEnd_disj]
  have hSame_union : ⋃ x ∈ (BoxFin : Set (Fin d → ℤ)), (bEnd x ×ˢ bEnd x) ⊆ SameEnd := by
    intro p hp
    rcases Set.mem_iUnion₂.mp hp with ⟨x, _, hpx1, hpx2⟩
    exact ⟨⟨hpx1.1, hpx2.1⟩, hpx1.2.trans hpx2.2.symm⟩
  have hProd_disj : ∀ x ∈ BoxFin, ∀ y ∈ BoxFin, x ≠ y →
      Disjoint (bEnd x ×ˢ bEnd x) (bEnd y ×ˢ bEnd y) := by
    intro x _ y _ hne
    rw [Set.disjoint_left]
    intro p hx hy
    exact hne (hx.1.2.symm.trans hy.1.2)
  have hsum_sq_le : ∑ x ∈ BoxFin, (bEnd x).ncard * (bEnd x).ncard ≤ SameEnd.ncard := by
    have hprod_card : ∀ x ∈ BoxFin, (bEnd x ×ˢ bEnd x).ncard = (bEnd x).ncard * (bEnd x).ncard :=
      fun x _ => Set.ncard_prod
    rw [← Finset.sum_congr rfl hprod_card,
      ← ncard_biUnion_finset_eq BoxFin (fun x => bEnd x ×ˢ bEnd x)
        (fun x _ => (hbEnd_fin x).prod (hbEnd_fin x)) hProd_disj]
    exact Set.ncard_le_ncard hSame_union ((finite_bridge d m').prod (finite_bridge d m') |>.subset fun _ h => h.1)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq BoxFin (fun x => ((bEnd x).ncard : ℝ)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, hBox_card] at hcs
  have hsum_real : (bCount d m' : ℝ) = ∑ x ∈ BoxFin, ((bEnd x).ncard : ℝ) := by
    rw [hbCount_sum]; push_cast; rfl
  have hsq_real : ∑ x ∈ BoxFin, ((bEnd x).ncard : ℝ) ^ 2 ≤ (SameEnd.ncard : ℝ) := by
    have : ∑ x ∈ BoxFin, ((bEnd x).ncard : ℝ) ^ 2 =
        ((∑ x ∈ BoxFin, (bEnd x).ncard * (bEnd x).ncard : ℕ) : ℝ) := by
      push_cast; refine Finset.sum_congr rfl fun _ _ => sq _
    rw [this]
    exact_mod_cast hsum_sq_le
  have hSame_real : (SameEnd.ncard : ℝ) ≤
      ((endE1Saw d (2 * m' + 1) hd).ncard : ℝ) * ((m' + 1 : ℝ) ^ 2) := by
    have : ((endE1Saw d (2 * m' + 1) hd).ncard : ℝ) * ((m' + 1 : ℝ) ^ 2) =
        (((endE1Saw d (2 * m' + 1) hd).ncard * ((m' + 1) * (m' + 1)) : ℕ) : ℝ) := by
      push_cast; ring
    rw [this]
    exact_mod_cast hSame_le
  rw [← hsum_real] at hcs
  calc ((bCount d m' : ℝ)) ^ 2
      ≤ (∑ x ∈ BoxFin, ((bEnd x).ncard : ℝ) ^ 2) * (((2 * m' + 1) ^ d : ℕ) : ℝ) := hcs
    _ ≤ (((endE1Saw d (2 * m' + 1) hd).ncard : ℝ) * ((m' + 1 : ℝ) ^ 2)) * ((2 * (m' : ℝ) + 1) ^ d) := by
        refine mul_le_mul (le_trans hsq_real hSame_real) ?_ (by positivity) (by positivity)
        push_cast; exact le_rfl
    _ = ((m' + 1 : ℝ) ^ 2) * ((2 * (m' : ℝ) + 1) ^ d) * ((endE1Saw d (2 * m' + 1) hd).ncard : ℝ) := by ring

/-! ### Step 2: Half-Space Arches `arch1Set` via Cyclic Minimum-`z_0` Bond Extraction -/

/-- `L`-step half-space arches from `0` to `e_1` staying in `z_0 ≥ 0`. -/
def arch1Set (d L : ℕ) [NeZero d] (hd : 2 ≤ d) : Set (Fin (L + 1) → Fin d → ℤ) :=
  {α ∈ endE1Saw d L hd | ∀ r : Fin (L + 1), 0 ≤ α r 0}

lemma finite_arch1Set (d L : ℕ) [NeZero d] (hd : 2 ≤ d) : (arch1Set d L hd).Finite :=
  (finite_endE1Saw d L hd).subset fun _ h => h.1

lemma one_le_ncard_arch1Set_one (hd : 2 ≤ d) :
    1 ≤ (arch1Set d 1 hd).ncard := by
  let α₀ : Fin 2 → Fin d → ℤ := fun r => if r.1 = 0 then 0 else stdBasis d (e1Idx hd)
  have hmem : α₀ ∈ arch1Set d 1 hd := by
    refine ⟨⟨⟨by simp [α₀], ?_, ?_⟩, by simp [α₀, Fin.last]⟩, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exfalso
        have := congrFun hab (e1Idx hd)
        simp [α₀, stdBasis] at this
      · exfalso
        have := congrFun hab (e1Idx hd)
        simp [α₀, stdBasis] at this
      · rfl
    · intro j
      have hj0 : j = (0 : Fin 1) := Fin.ext (by omega)
      rw [hj0]
      have hdiff : ∀ i, α₀ (0 : Fin 1).succ i - α₀ (0 : Fin 1).castSucc i =
          stdBasis d (e1Idx hd) i := fun i => by
        change (if (1 : ℕ) = 0 then (0 : Fin d → ℤ) else stdBasis d (e1Idx hd)) i -
               (if (0 : ℕ) = 0 then (0 : Fin d → ℤ) else stdBasis d (e1Idx hd)) i =
               stdBasis d (e1Idx hd) i
        simp
      simp_rw [hdiff]
      exact l1_stdBasis d (e1Idx hd)
    · intro r
      fin_cases r
      · simp [α₀]
      · have hne : (0 : Fin d) ≠ e1Idx hd := (e1Idx_ne_zero hd).symm
        simp [α₀, stdBasis, hne]
  have hsub : ({α₀} : Set _) ⊆ arch1Set d 1 hd := Set.singleton_subset_iff.mpr hmem
  simpa using Set.ncard_le_ncard hsub (finite_arch1Set d 1 hd)

def cycAdd (L a b : ℕ) : Fin (L + 1) :=
  ⟨(a + b) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩

omit [NeZero d] in
lemma cycAdd_step_l1 {L : ℕ} {ρ : Fin (L + 1) → Fin d → ℤ} (hd : 2 ≤ d)
    (hρ : ρ ∈ endE1Saw d L hd) (a : ℕ) (ha : a < L + 1) :
    ∑ i : Fin d, |ρ (cycAdd L a 1) i - ρ ⟨a, ha⟩ i| = 1 := by
  by_cases hlt : a < L
  · have h1 : cycAdd L a 1 = (⟨a, hlt⟩ : Fin L).succ :=
      Fin.ext (by change (a + 1) % (L + 1) = a + 1; exact Nat.mod_eq_of_lt (by omega))
    have h2 : (⟨a, ha⟩ : Fin (L + 1)) = (⟨a, hlt⟩ : Fin L).castSucc := Fin.ext rfl
    rw [h1, h2]
    exact hρ.1.2.2 ⟨a, hlt⟩
  · have haeq : a = L := by omega
    have h1 : cycAdd L a 1 = 0 := Fin.ext (by simp [cycAdd, haeq])
    have h2 : (⟨a, ha⟩ : Fin (L + 1)) = Fin.last L := Fin.ext haeq
    rw [h1, h2, hρ.1.1, hρ.2]
    have : ∀ i, |(0 : Fin d → ℤ) i - stdBasis d (e1Idx hd) i| = |-stdBasis d (e1Idx hd) i| :=
      fun i => by simp
    simp_rw [this]
    exact l1_neg_stdBasis d (e1Idx hd)

/-- Cyclic minimum-`z_0` bond extraction (`L ≥ 3`):
    `(endE1Saw d L hd).ncard ≤ 2 * d * (L + 1) * (arch1Set d L hd).ncard`! -/
lemma endE1Saw_le_arch1Set (hd : 2 ≤ d) (L : ℕ) (hL : 3 ≤ L) :
    (endE1Saw d L hd).ncard ≤ 2 * d * (L + 1) * (arch1Set d L hd).ncard := by
  classical
  -- Every `ρ ∈ endE1Saw d L hd` (`L ≥ 3`) has a cyclic bond `(s₀, cycAdd L s₀ 1)` where BOTH endpoints achieve `min_s ρ s 0`!
  have hex_bond : ∀ ρ ∈ endE1Saw d L hd,
      ∃ (s₀ : Fin (L + 1)) (r_u : Fin d) (σ_u : Bool),
        r_u ≠ 0 ∧
        (∀ s : Fin (L + 1), ρ s₀ 0 ≤ ρ s 0) ∧
        ρ s₀ - ρ (cycAdd L s₀.1 1) = dirVec d r_u σ_u := by
    intro ρ hρ
    obtain ⟨s_min, _, hs_min⟩ := Finset.exists_min_image Finset.univ (fun s : Fin (L + 1) => ρ s 0)
      Finset.univ_nonempty
    have hmin_all : ∀ s : Fin (L + 1), ρ s_min 0 ≤ ρ s 0 := fun s => hs_min s (Finset.mem_univ s)
    let s_next := cycAdd L s_min.1 1
    let s_prev := cycAdd L s_min.1 L
    -- Check that at least one of `s_next` or `s_prev` has `0`-coordinate equal to `ρ s_min 0`!
    have hnext_or_prev : ρ s_next 0 = ρ s_min 0 ∨ ρ s_prev 0 = ρ s_min 0 := by
      by_contra hboth
      rw [not_or] at hboth
      have hgt1 : 0 < (ρ s_next - ρ s_min) 0 := by
        have := hmin_all s_next; simp only [Pi.sub_apply]; omega
      have hgt2 : 0 < (ρ s_prev - ρ s_min) 0 := by
        have := hmin_all s_prev; simp only [Pi.sub_apply]; omega
      have hl1_next : ∑ i : Fin d, |(ρ s_next - ρ s_min) i| = 1 :=
        cycAdd_step_l1 hd hρ s_min.1 s_min.2
      have hprev_next : cycAdd L s_prev.1 1 = s_min := by
        apply Fin.ext
        simp only [s_prev, cycAdd, Fin.val_mk]
        rw [Nat.mod_add_mod]
        have : (s_min.1 + (L + 1)) % (L + 1) = s_min.1 % (L + 1) := Nat.add_mod_right _ _
        rw [show s_min.1 + L + 1 = s_min.1 + (L + 1) by omega, this, Nat.mod_eq_of_lt s_min.2]
      have hl1_prev : ∑ i : Fin d, |(ρ s_prev - ρ s_min) i| = 1 := by
        have h1 := cycAdd_step_l1 hd hρ s_prev.1 s_prev.2
        rw [hprev_next] at h1
        have hsym : ∀ i, |ρ s_prev i - ρ s_min i| = |ρ s_min i - ρ s_prev i| :=
          fun _ => abs_sub_comm _ _
        simpa only [Pi.sub_apply, hsym] using h1
      have heq1 := unit_l1_of_coord0_pos hl1_next hgt1
      have heq2 := unit_l1_of_coord0_pos hl1_prev hgt2
      have hρ_eq : ρ s_next = ρ s_prev := by
        ext i
        have h1 := congrFun heq1 i
        have h2 := congrFun heq2 i
        simp only [Pi.sub_apply] at h1 h2
        omega
      have hs_eq : s_next = s_prev := hρ.1.2.1 hρ_eq
      have hval := congrArg Fin.val hs_eq
      simp only [s_next, s_prev, cycAdd, Fin.val_mk] at hval
      have : s_min.1 < L + 1 := s_min.2
      by_cases h1 : s_min.1 = 0
      · rw [h1, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hval
        omega
      · by_cases h2 : s_min.1 = L
        · rw [h2, Nat.mod_self, show L + L = (L + 1) + (L - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)] at hval
          omega
        · rw [Nat.mod_eq_of_lt (by omega),
            show s_min.1 + L = (L + 1) + (s_min.1 - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)] at hval
          omega
    rcases hnext_or_prev with hnext | hprev
    · have hl1 : ∑ i : Fin d, |(ρ s_min - ρ s_next) i| = 1 := by
        have h1 := cycAdd_step_l1 hd hρ s_min.1 s_min.2
        have hsym : ∀ i, |ρ s_min i - ρ s_next i| = |ρ s_next i - ρ s_min i| :=
          fun _ => abs_sub_comm _ _
        simpa only [s_next, Pi.sub_apply, hsym] using h1
      obtain ⟨r_u, hr0, σ_u, huEq⟩ := unit_l1_of_coord0_zero hl1 (by simp [hnext])
      exact ⟨s_min, r_u, σ_u, hr0, hmin_all, huEq⟩
    · have hprev_next : cycAdd L s_prev.1 1 = s_min := by
        apply Fin.ext
        simp only [s_prev, cycAdd, Fin.val_mk]
        rw [Nat.mod_add_mod, show s_min.1 + L + 1 = s_min.1 + (L + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt s_min.2]
      have hl1 : ∑ i : Fin d, |(ρ s_prev - ρ (cycAdd L s_prev.1 1)) i| = 1 := by
        have h1 := cycAdd_step_l1 hd hρ s_prev.1 s_prev.2
        have hsym : ∀ i, |ρ s_prev i - ρ (cycAdd L s_prev.1 1) i| =
            |ρ (cycAdd L s_prev.1 1) i - ρ s_prev i| := fun _ => abs_sub_comm _ _
        simpa only [Pi.sub_apply, hsym] using h1
      obtain ⟨r_u, hr0, σ_u, huEq⟩ :=
        unit_l1_of_coord0_zero hl1 (by simp [hprev_next, hprev])
      exact ⟨s_prev, r_u, σ_u, hr0, fun s => by rw [hprev]; exact hmin_all s, huEq⟩
  -- Define extraction map `Θ : endE1Saw d L hd → arch1Set d L hd × Fin (L + 1) × Fin d × Bool`!
  let rotWalk (ρ : Fin (L + 1) → Fin d → ℤ) (s₀ : Fin (L + 1)) (r_u : Fin d) (σ_u : Bool) :
      Fin (L + 1) → Fin d → ℤ :=
    fun r => isoVec hd r_u σ_u (ρ (cycAdd L (s₀.1 + 1) r.1) - ρ (cycAdd L s₀.1 1))
  let bndS (ρ : Fin (L + 1) → Fin d → ℤ) (hρ : ρ ∈ endE1Saw d L hd) : Fin (L + 1) :=
    (hex_bond ρ hρ).choose
  let bndR (ρ : Fin (L + 1) → Fin d → ℤ) (hρ : ρ ∈ endE1Saw d L hd) : Fin d :=
    (hex_bond ρ hρ).choose_spec.choose
  let bndSig (ρ : Fin (L + 1) → Fin d → ℤ) (hρ : ρ ∈ endE1Saw d L hd) : Bool :=
    (hex_bond ρ hρ).choose_spec.choose_spec.choose
  let Θ : (Fin (L + 1) → Fin d → ℤ) →
      (Fin (L + 1) → Fin d → ℤ) × (Fin (L + 1) × Fin d × Bool) :=
    fun ρ =>
      if hρ : ρ ∈ endE1Saw d L hd then
        (rotWalk ρ (bndS ρ hρ) (bndR ρ hρ) (bndSig ρ hρ),
         (bndS ρ hρ, bndR ρ hρ, bndSig ρ hρ))
      else (0, (0, 0, true))
  have hΘ_maps : Set.MapsTo Θ (endE1Saw d L hd)
      (arch1Set d L hd ×ˢ (Set.univ : Set (Fin (L + 1) × Fin d × Bool))) := by
    intro ρ hρ
    simp only [Θ, dif_pos hρ]
    refine ⟨?_, trivial⟩
    have hspec :
        bndR ρ hρ ≠ 0 ∧
        (∀ s : Fin (L + 1), ρ (bndS ρ hρ) 0 ≤ ρ s 0) ∧
        ρ (bndS ρ hρ) - ρ (cycAdd L (bndS ρ hρ).1 1) = dirVec d (bndR ρ hρ) (bndSig ρ hρ) :=
      (hex_bond ρ hρ).choose_spec.choose_spec.choose_spec
    obtain ⟨hr0, hmin, huEq⟩ := hspec
    generalize bndS ρ hρ = s₀, bndR ρ hρ = r_u, bndSig ρ hρ = σ_u at hr0 hmin huEq ⊢
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · -- `rotWalk 0 = 0`
      have h0 : cycAdd L (s₀.1 + 1) (0 : Fin (L + 1)).1 = cycAdd L s₀.1 1 :=
        Fin.ext (by simp [cycAdd])
      dsimp only [rotWalk]
      rw [h0, sub_self, isoVec_zero_vec]
    · -- Injective!
      intro a b hab
      have h1 := congrArg (isoVec hd r_u σ_u) hab
      dsimp only [rotWalk] at h1
      rw [isoVec_involutive, isoVec_involutive] at h1
      have hρ_eq : ρ (cycAdd L (s₀.1 + 1) a.1) = ρ (cycAdd L (s₀.1 + 1) b.1) :=
        sub_left_inj.mp h1
      have hcyc_eq : (s₀.1 + 1 + a.1) % (L + 1) = (s₀.1 + 1 + b.1) % (L + 1) :=
        Fin.mk.inj (hρ.1.2.1 hρ_eq)
      have ha_lt := a.2
      have hb_lt := b.2
      have hs_lt := s₀.2
      by_cases hca : s₀.1 + 1 + a.1 < L + 1 <;> by_cases hcb : s₀.1 + 1 + b.1 < L + 1
      · rw [Nat.mod_eq_of_lt hca, Nat.mod_eq_of_lt hcb] at hcyc_eq
        exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt hca,
          show s₀.1 + 1 + b.1 = (L + 1) + (s₀.1 + 1 + b.1 - (L + 1)) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hcyc_eq
        omega
      · rw [Nat.mod_eq_of_lt hcb,
          show s₀.1 + 1 + a.1 = (L + 1) + (s₀.1 + 1 + a.1 - (L + 1)) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hcyc_eq
        omega
      · rw [show s₀.1 + 1 + a.1 = (L + 1) + (s₀.1 + 1 + a.1 - (L + 1)) by omega,
          show s₀.1 + 1 + b.1 = (L + 1) + (s₀.1 + 1 + b.1 - (L + 1)) by omega,
          Nat.add_mod_left, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcyc_eq
        exact Fin.ext (by omega)
    · -- Unit `ℓ¹`-steps!
      intro j
      have hsub_eq : ∀ i, rotWalk ρ s₀ r_u σ_u j.succ i - rotWalk ρ s₀ r_u σ_u j.castSucc i =
          isoVec hd r_u σ_u
            (ρ (cycAdd L (cycAdd L (s₀.1 + 1) j.1).1 1) - ρ (cycAdd L (s₀.1 + 1) j.1)) i := by
        intro i
        have hcyc_succ : cycAdd L (s₀.1 + 1) j.succ.1 = cycAdd L (cycAdd L (s₀.1 + 1) j.1).1 1 := by
          apply Fin.ext
          change (s₀.1 + 1 + j.succ.1) % (L + 1) = ((s₀.1 + 1 + j.1) % (L + 1) + 1) % (L + 1)
          rw [Nat.mod_add_mod, Fin.val_succ]
          exact congrArg (· % (L + 1)) (by omega)
        have hcyc_cast : cycAdd L (s₀.1 + 1) j.castSucc.1 = cycAdd L (s₀.1 + 1) j.1 := rfl
        dsimp only [rotWalk]
        rw [← Pi.sub_apply, ← isoVec_sub, hcyc_succ, hcyc_cast]
        exact congrFun (congrArg (isoVec hd r_u σ_u) (by ext k; simp only [Pi.sub_apply]; ring)) i
      simp_rw [hsub_eq]
      rw [l1_isoVec]
      exact cycAdd_step_l1 hd hρ (cycAdd L (s₀.1 + 1) j.1).1 (cycAdd L (s₀.1 + 1) j.1).2
    · -- Endpoint `Fin.last L` maps to `e_1`!
      have hlast : cycAdd L (s₀.1 + 1) (Fin.last L).1 = s₀ := by
        apply Fin.ext
        change (s₀.1 + 1 + L) % (L + 1) = s₀.1
        rw [show s₀.1 + 1 + L = s₀.1 + (L + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt s₀.2]
      dsimp only [rotWalk]
      rw [hlast, huEq, ← isoVec_e1 hd r_u σ_u, isoVec_involutive]
    · -- Half-space `0 ≤ α r 0`!
      intro r
      dsimp only [rotWalk]
      rw [isoVec_coord0 hd hr0, Pi.sub_apply]
      have h1 := hmin (cycAdd L (s₀.1 + 1) r.1)
      have h3 : ρ (cycAdd L s₀.1 1) 0 = ρ s₀ 0 := by
        have := congrFun huEq 0
        have h0ne : (0 : Fin d) ≠ r_u := hr0.symm
        simp only [Pi.sub_apply, dirVec, stdBasis, if_neg h0ne, mul_zero] at this
        omega
      omega
  have hΘ_inj : Set.InjOn Θ (endE1Saw d L hd) := by
    intro ρ₁ hρ₁ ρ₂ hρ₂ hEq
    simp only [Θ, dif_pos hρ₁, dif_pos hρ₂, Prod.mk.injEq] at hEq
    obtain ⟨hα, hs_eq, hr_eq, hσ_eq⟩ := hEq
    rw [hs_eq, hr_eq, hσ_eq] at hα
    generalize bndS ρ₂ hρ₂ = s₀, bndR ρ₂ hρ₂ = r_u, bndSig ρ₂ hρ₂ = σ_u at hα
    have hβ : ∀ r : Fin (L + 1),
        ρ₁ (cycAdd L (s₀.1 + 1) r.1) - ρ₁ (cycAdd L s₀.1 1) =
        ρ₂ (cycAdd L (s₀.1 + 1) r.1) - ρ₂ (cycAdd L s₀.1 1) := by
      intro r
      have := congrArg (isoVec hd r_u σ_u) (congrFun hα r)
      dsimp only [rotWalk] at this
      rwa [isoVec_involutive, isoVec_involutive] at this
    have hr₀_cyc : cycAdd L (s₀.1 + 1) (L - s₀.1) = 0 := by
      apply Fin.ext
      change (s₀.1 + 1 + (L - s₀.1)) % (L + 1) = 0
      have : s₀.1 < L + 1 := s₀.2
      rw [show s₀.1 + 1 + (L - s₀.1) = L + 1 by omega, Nat.mod_self]
    have hbase : ρ₁ (cycAdd L s₀.1 1) = ρ₂ (cycAdd L s₀.1 1) := by
      have h0 := hβ ⟨L - s₀.1, by omega⟩
      dsimp only at h0
      rw [hr₀_cyc, hρ₁.1.1, hρ₂.1.1, zero_sub, zero_sub, neg_inj] at h0
      exact h0
    ext a i
    let r_a := cycAdd L a.1 (L - s₀.1)
    have hra_cyc : cycAdd L (s₀.1 + 1) r_a.1 = a := by
      apply Fin.ext
      change (s₀.1 + 1 + (a.1 + (L - s₀.1)) % (L + 1)) % (L + 1) = a.1
      rw [Nat.add_mod_mod]
      have : s₀.1 < L + 1 := s₀.2
      rw [show s₀.1 + 1 + (a.1 + (L - s₀.1)) = a.1 + (L + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
    have ha_eq := hβ r_a
    rw [hra_cyc, hbase] at ha_eq
    exact congrFun (sub_left_inj.mp ha_eq) i
  have hcod_fin := (finite_arch1Set d L hd).prod
    (Set.toFinite (Set.univ : Set (Fin (L + 1) × Fin d × Bool)))
  have hle := Set.ncard_le_ncard_of_injOn Θ hΘ_maps hΘ_inj hcod_fin
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool] at hle
  calc (endE1Saw d L hd).ncard
      ≤ (arch1Set d L hd).ncard * ((L + 1) * (d * 2)) := hle
    _ = 2 * d * (L + 1) * (arch1Set d L hd).ncard := by ring

/-! ### Step 3: 2-to-1 SAW Arch Splicing (`count d m * |arch1Set| ≤ 2 * count d (m + 2k)`) -/

noncomputable def max0 {m : ℕ} (w : Fin (m + 1) → Fin d → ℤ) : ℤ :=
  (Finset.univ.image fun s : Fin (m + 1) => w s 0).max' (by simp)

lemma le_max0 {m : ℕ} (w : Fin (m + 1) → Fin d → ℤ) (s : Fin (m + 1)) :
    w s 0 ≤ max0 w :=
  Finset.le_max' (Finset.univ.image fun t : Fin (m + 1) => w t 0) (w s 0)
    (Finset.mem_image_of_mem (fun t : Fin (m + 1) => w t 0) (Finset.mem_univ s))

lemma exists_eq_max0 {m : ℕ} (w : Fin (m + 1) → Fin d → ℤ) :
    ∃ s : Fin (m + 1), w s 0 = max0 w := by
  have := Finset.max'_mem (Finset.univ.image fun s : Fin (m + 1) => w s 0) (by simp)
  rcases Finset.mem_image.mp this with ⟨s, _, hs⟩
  exact ⟨s, hs⟩

/-- SAWs of length `m` that either have a top bond `w(t)_0 = w(t+1)_0 = max0 w` (`t < m`)
    or hit `max0 w` at their final vertex `m` (`w(m)_0 = max0 w`). -/
def sawTopOrEnd (d m : ℕ) [NeZero d] : Set (Fin (m + 1) → Fin d → ℤ) :=
  {w ∈ saw d m |
    (∃ t : ℕ, ∃ ht : t + 1 ≤ m,
      w ⟨t, by omega⟩ 0 = max0 w ∧ w ⟨t + 1, by omega⟩ 0 = max0 w) ∨
    w (Fin.last m) 0 = max0 w}

/-- Every `w ∈ saw d m \ sawTopOrEnd d m` achieves `max0 w` ONLY at `s = 0` (`max0 w = 0`)! -/
lemma max0_eq_zero_of_not_sawTopOrEnd {m : ℕ} {w : Fin (m + 1) → Fin d → ℤ}
    (hw : w ∈ saw d m) (hnot : w ∉ sawTopOrEnd d m) :
    max0 w = 0 ∧ ∀ s : Fin (m + 1), w s 0 ≤ 0 := by
  obtain ⟨s_max, hs_max⟩ := exists_eq_max0 w
  have hs0 : s_max.1 = 0 := by
    by_contra hne0
    by_cases hlast : s_max.1 = m
    · have hfin : s_max = Fin.last m := Fin.ext hlast
      rw [hfin] at hs_max
      exact hnot ⟨hw, Or.inr hs_max⟩
    · -- `0 < s_max.1 < m`: both `s_max - 1` and `s_max + 1` are neighbors of `s_max`!
      have hprev_lt : w ⟨s_max.1 - 1, by omega⟩ 0 < max0 w := by
        have hle := le_max0 w ⟨s_max.1 - 1, by omega⟩
        by_contra hge
        have heq : w ⟨s_max.1 - 1, by omega⟩ 0 = max0 w := by omega
        apply hnot ⟨hw, Or.inl ⟨s_max.1 - 1, by omega, heq, ?_⟩⟩
        have hidx : (⟨s_max.1 - 1 + 1, by omega⟩ : Fin (m + 1)) = s_max :=
          Fin.ext (by change s_max.1 - 1 + 1 = s_max.1; omega)
        rw [hidx]; exact hs_max
      have hnext_lt : w ⟨s_max.1 + 1, by omega⟩ 0 < max0 w := by
        have hle := le_max0 w ⟨s_max.1 + 1, by omega⟩
        by_contra hge
        have heq : w ⟨s_max.1 + 1, by omega⟩ 0 = max0 w := by omega
        exact hnot ⟨hw, Or.inl ⟨s_max.1, by omega, hs_max, heq⟩⟩
      have hl1_prev : ∑ i : Fin d, |(w ⟨s_max.1 - 1, by omega⟩ - w s_max) i| = 1 := by
        have h1 := hw.2.2 ⟨s_max.1 - 1, by omega⟩
        have hs_idx : (⟨s_max.1 - 1, by omega⟩ : Fin m).succ = s_max :=
          Fin.ext (by change s_max.1 - 1 + 1 = s_max.1; omega)
        have hc_idx : (⟨s_max.1 - 1, by omega⟩ : Fin m).castSucc = ⟨s_max.1 - 1, by omega⟩ :=
          Fin.ext rfl
        rw [hs_idx, hc_idx] at h1
        have hsym : ∀ i, |w ⟨s_max.1 - 1, by omega⟩ i - w s_max i| =
            |w s_max i - w ⟨s_max.1 - 1, by omega⟩ i| := fun _ => abs_sub_comm _ _
        simpa only [Pi.sub_apply, hsym] using h1
      have hl1_next : ∑ i : Fin d, |(w ⟨s_max.1 + 1, by omega⟩ - w s_max) i| = 1 := by
        have h1 := hw.2.2 ⟨s_max.1, by omega⟩
        have hs_idx : (⟨s_max.1, by omega⟩ : Fin m).succ = ⟨s_max.1 + 1, by omega⟩ := Fin.ext rfl
        have hc_idx : (⟨s_max.1, by omega⟩ : Fin m).castSucc = s_max := Fin.ext rfl
        rw [hs_idx, hc_idx] at h1
        simpa only [Pi.sub_apply] using h1
      have heq1 := unit_l1_of_coord0_neg hl1_prev (by simp only [Pi.sub_apply, hs_max]; omega)
      have heq2 := unit_l1_of_coord0_neg hl1_next (by simp only [Pi.sub_apply, hs_max]; omega)
      have hw_eq : w ⟨s_max.1 - 1, by omega⟩ = w ⟨s_max.1 + 1, by omega⟩ := by
        ext i
        have h1 := congrFun heq1 i
        have h2 := congrFun heq2 i
        simp only [Pi.sub_apply] at h1 h2
        omega
      have := Fin.mk.inj (hw.2.1 hw_eq)
      omega
  have hs_zero : s_max = 0 := Fin.ext hs0
  rw [hs_zero, hw.1] at hs_max
  have hm0 : max0 w = 0 := hs_max.symm
  exact ⟨hm0, fun s => by rw [← hm0]; exact le_max0 w s⟩

/-- Raw unified splicing formula for BOTH Case 1 (`t < m`) and Case 2 (`t = m`)! -/
def spliceAt {m L : ℕ} (hd : 2 ≤ d) (w : Fin (m + 1) → Fin d → ℤ) (t : ℕ) (ht : t ≤ m)
    (r_u : Fin d) (σ_u : Bool) (α : Fin (L + 1) → Fin d → ℤ) :
    Fin (m + L + 1 + 1) → Fin d → ℤ :=
  fun s =>
    if hs1 : s.1 ≤ t then w ⟨s.1, by omega⟩
    else if hs2 : s.1 ≤ t + L + 1 then
      w ⟨t, Nat.lt_succ_of_le ht⟩ + stdBasis d 0 + isoVec hd r_u σ_u (α ⟨s.1 - t - 1, by omega⟩)
    else w ⟨s.1 - (L + 1), by omega⟩

lemma spliceAt_mem_saw {m L : ℕ} (hd : 2 ≤ d)
    {w : Fin (m + 1) → Fin d → ℤ} (hw : w ∈ saw d m)
    {t : ℕ} (ht : t ≤ m) (hmax_t : w ⟨t, Nat.lt_succ_of_le ht⟩ 0 = max0 w)
    {r_u : Fin d} (hr0 : r_u ≠ 0) {σ_u : Bool}
    (hbond : ∀ hlt : t < m, w ⟨t + 1, Nat.lt_succ_of_le hlt⟩ - w ⟨t, Nat.lt_succ_of_le ht⟩ =
      dirVec d r_u σ_u)
    {α : Fin (L + 1) → Fin d → ℤ} (hα : α ∈ arch1Set d L hd) :
    spliceAt hd w t ht r_u σ_u α ∈ saw d (m + L + 1) ∧
    ∀ s : Fin (m + L + 1 + 1),
      max0 w < spliceAt hd w t ht r_u σ_u α s 0 ↔ (t + 1 ≤ s.1 ∧ s.1 ≤ t + L + 1) := by
  have hgt_iff : ∀ s : Fin (m + L + 1 + 1),
      max0 w < spliceAt hd w t ht r_u σ_u α s 0 ↔ (t + 1 ≤ s.1 ∧ s.1 ≤ t + L + 1) := by
    intro s
    by_cases hs1 : s.1 ≤ t
    · simp only [spliceAt, dif_pos hs1]
      have := le_max0 w ⟨s.1, by omega⟩
      exact ⟨fun h => by omega, fun h => by omega⟩
    · by_cases hs2 : s.1 ≤ t + L + 1
      · simp only [spliceAt, dif_neg hs1, dif_pos hs2, Pi.add_apply, hmax_t,
          stdBasis, ↓reduceIte, isoVec_coord0 hd hr0]
        have := hα.2 ⟨s.1 - t - 1, by omega⟩
        exact ⟨fun _ => ⟨by omega, hs2⟩, fun _ => by omega⟩
      · simp only [spliceAt, dif_neg hs1, dif_neg hs2]
        have := le_max0 w ⟨s.1 - (L + 1), by omega⟩
        exact ⟨fun h => by omega, fun h => by omega⟩
  refine ⟨⟨?_, ?_, ?_⟩, hgt_iff⟩
  · -- `w' 0 = 0`
    have h0 : (0 : Fin (m + L + 2)).1 ≤ t := Nat.zero_le t
    simp only [spliceAt, dif_pos h0]
    exact hw.1
  · -- Injective!
    intro a b hab
    have hgt_a := hgt_iff a
    have hgt_b := hgt_iff b
    by_cases ha_in : t + 1 ≤ a.1 ∧ a.1 ≤ t + L + 1
    · have hb_in : t + 1 ≤ b.1 ∧ b.1 ≤ t + L + 1 := by
        rw [← hgt_b, ← congrFun hab 0, hgt_a]; exact ha_in
      have ha1 : ¬ (a.1 ≤ t) := by omega
      have hb1 : ¬ (b.1 ≤ t) := by omega
      simp only [spliceAt, dif_neg ha1, dif_pos ha_in.2, dif_neg hb1, dif_pos hb_in.2] at hab
      have hiso_eq : isoVec hd r_u σ_u (α ⟨a.1 - t - 1, by omega⟩) =
          isoVec hd r_u σ_u (α ⟨b.1 - t - 1, by omega⟩) := (add_right_inj _).mp hab
      have hα_eq : α ⟨a.1 - t - 1, by omega⟩ = α ⟨b.1 - t - 1, by omega⟩ := by
        have := congrArg (isoVec hd r_u σ_u) hiso_eq
        simpa only [isoVec_involutive] using this
      have := Fin.mk.inj (hα.1.1.2.1 hα_eq)
      exact Fin.ext (by omega)
    · have hb_out : ¬ (t + 1 ≤ b.1 ∧ b.1 ≤ t + L + 1) := by
        rw [← hgt_b, ← congrFun hab 0, hgt_a]; exact ha_in
      by_cases ha1 : a.1 ≤ t <;> by_cases hb1 : b.1 ≤ t
      · simp only [spliceAt, dif_pos ha1, dif_pos hb1] at hab
        have := Fin.mk.inj (hw.2.1 hab)
        exact Fin.ext this
      · have hb2 : ¬ (b.1 ≤ t + L + 1) := by omega
        simp only [spliceAt, dif_pos ha1, dif_neg hb1, dif_neg hb2] at hab
        have := Fin.mk.inj (hw.2.1 hab)
        omega
      · have ha2 : ¬ (a.1 ≤ t + L + 1) := by omega
        simp only [spliceAt, dif_neg ha1, dif_neg ha2, dif_pos hb1] at hab
        have := Fin.mk.inj (hw.2.1 hab)
        omega
      · have ha2 : ¬ (a.1 ≤ t + L + 1) := by omega
        have hb2 : ¬ (b.1 ≤ t + L + 1) := by omega
        simp only [spliceAt, dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_neg hb2] at hab
        have := Fin.mk.inj (hw.2.1 hab)
        exact Fin.ext (by omega)
  · -- Unit `ℓ¹`-steps!
    intro j
    by_cases hj1 : j.1 + 1 ≤ t
    · have hs : j.succ.1 ≤ t := by rw [Fin.val_succ]; omega
      have hc : j.castSucc.1 ≤ t := by rw [Fin.val_castSucc]; omega
      have hdiff : ∀ i, spliceAt hd w t ht r_u σ_u α j.succ i -
          spliceAt hd w t ht r_u σ_u α j.castSucc i =
          w (⟨j.1, by omega⟩ : Fin m).succ i - w (⟨j.1, by omega⟩ : Fin m).castSucc i := by
        intro i
        simp only [spliceAt, dif_pos hs, dif_pos hc]
        rfl
      simp_rw [hdiff]
      exact hw.2.2 ⟨j.1, by omega⟩
    · by_cases hj2 : j.1 = t
      · -- Entry step `t → t + 1`: difference is `+e_0`!
        have hs1 : ¬ (j.succ.1 ≤ t) := by rw [Fin.val_succ]; omega
        have hs2 : j.succ.1 ≤ t + L + 1 := by rw [Fin.val_succ]; omega
        have hc1 : j.castSucc.1 ≤ t := by rw [Fin.val_castSucc]; omega
        have hdiff : ∀ i, spliceAt hd w t ht r_u σ_u α j.succ i -
            spliceAt hd w t ht r_u σ_u α j.castSucc i = stdBasis d 0 i := by
          intro i
          simp only [spliceAt, dif_neg hs1, dif_pos hs2, dif_pos hc1]
          have h1 : (⟨j.succ.1 - t - 1, by omega⟩ : Fin (L + 1)) = 0 :=
            Fin.ext (by change j.succ.1 - t - 1 = 0; rw [Fin.val_succ]; omega)
          have h2 : (⟨j.castSucc.1, by omega⟩ : Fin (m + 1)) = ⟨t, Nat.lt_succ_of_le ht⟩ :=
            Fin.ext (by change j.castSucc.1 = t; rw [Fin.val_castSucc]; omega)
          rw [h1, h2, hα.1.1.1, isoVec_zero_vec, add_zero]
          simp only [Pi.add_apply]; ring
        simp_rw [hdiff]
        exact l1_stdBasis d 0
      · by_cases hj3 : j.1 < t + L + 1
        · -- Arch steps `t + 1 .. t + L + 1`!
          have hs1 : ¬ (j.succ.1 ≤ t) := by rw [Fin.val_succ]; omega
          have hs2 : j.succ.1 ≤ t + L + 1 := by rw [Fin.val_succ]; omega
          have hc1 : ¬ (j.castSucc.1 ≤ t) := by rw [Fin.val_castSucc]; omega
          have hc2 : j.castSucc.1 ≤ t + L + 1 := by rw [Fin.val_castSucc]; omega
          have hsub_eq : spliceAt hd w t ht r_u σ_u α j.succ -
              spliceAt hd w t ht r_u σ_u α j.castSucc =
              isoVec hd r_u σ_u
                (α (⟨j.1 - t - 1, by omega⟩ : Fin L).succ -
                 α (⟨j.1 - t - 1, by omega⟩ : Fin L).castSucc) := by
            have h1 : (⟨j.succ.1 - t - 1, by omega⟩ : Fin (L + 1)) =
                (⟨j.1 - t - 1, by omega⟩ : Fin L).succ :=
              Fin.ext (by change j.succ.1 - t - 1 = j.1 - t - 1 + 1; rw [Fin.val_succ]; omega)
            have h2 : (⟨j.castSucc.1 - t - 1, by omega⟩ : Fin (L + 1)) =
                (⟨j.1 - t - 1, by omega⟩ : Fin L).castSucc :=
              Fin.ext (by change j.castSucc.1 - t - 1 = j.1 - t - 1; rw [Fin.val_castSucc])
            ext i
            simp only [spliceAt, dif_neg hs1, dif_pos hs2, dif_neg hc1, dif_pos hc2,
              h1, h2, Pi.sub_apply, Pi.add_apply]
            rw [isoVec_sub, Pi.sub_apply]
            ring
          have hstep : ∀ i, |spliceAt hd w t ht r_u σ_u α j.succ i -
              spliceAt hd w t ht r_u σ_u α j.castSucc i| =
              |(spliceAt hd w t ht r_u σ_u α j.succ -
                spliceAt hd w t ht r_u σ_u α j.castSucc) i| := fun _ => rfl
          simp_rw [hstep, hsub_eq]
          rw [l1_isoVec]
          exact hα.1.1.2.2 ⟨j.1 - t - 1, by omega⟩
        · by_cases hj4 : j.1 = t + L + 1
          · -- Exit step `t + L + 1 → t + L + 2` (only possible when `t < m`)!
            have hlt : t < m := by have := j.2; omega
            have hs1 : ¬ (j.succ.1 ≤ t) := by rw [Fin.val_succ]; omega
            have hs2 : ¬ (j.succ.1 ≤ t + L + 1) := by rw [Fin.val_succ]; omega
            have hc1 : ¬ (j.castSucc.1 ≤ t) := by rw [Fin.val_castSucc]; omega
            have hc2 : j.castSucc.1 ≤ t + L + 1 := by rw [Fin.val_castSucc]; omega
            have hdiff : ∀ i, spliceAt hd w t ht r_u σ_u α j.succ i -
                spliceAt hd w t ht r_u σ_u α j.castSucc i = -stdBasis d 0 i := by
              intro i
              simp only [spliceAt, dif_neg hs1, dif_neg hs2, dif_neg hc1, dif_pos hc2]
              have h1 : (⟨j.succ.1 - (L + 1), by omega⟩ : Fin (m + 1)) =
                  ⟨t + 1, Nat.lt_succ_of_le hlt⟩ :=
                Fin.ext (by change j.succ.1 - (L + 1) = t + 1; rw [Fin.val_succ]; omega)
              have h2 : (⟨j.castSucc.1 - t - 1, by omega⟩ : Fin (L + 1)) = Fin.last L :=
                Fin.ext (by change j.castSucc.1 - t - 1 = L; rw [Fin.val_castSucc]; omega)
              rw [h1, h2, hα.1.2, isoVec_e1]
              have hb := congrFun (hbond hlt) i
              simp only [Pi.sub_apply] at hb
              simp only [Pi.add_apply]
              omega
            simp_rw [hdiff]
            exact l1_neg_stdBasis d 0
          · -- Tail steps `j.1 > t + L + 1`!
            have hs1 : ¬ (j.succ.1 ≤ t) := by rw [Fin.val_succ]; omega
            have hs2 : ¬ (j.succ.1 ≤ t + L + 1) := by rw [Fin.val_succ]; omega
            have hc1 : ¬ (j.castSucc.1 ≤ t) := by rw [Fin.val_castSucc]; omega
            have hc2 : ¬ (j.castSucc.1 ≤ t + L + 1) := by rw [Fin.val_castSucc]; omega
            have hdiff : ∀ i, spliceAt hd w t ht r_u σ_u α j.succ i -
                spliceAt hd w t ht r_u σ_u α j.castSucc i =
                w (⟨j.1 - (L + 1), by omega⟩ : Fin m).succ i -
                w (⟨j.1 - (L + 1), by omega⟩ : Fin m).castSucc i := by
              intro i
              simp only [spliceAt, dif_neg hs1, dif_neg hs2, dif_neg hc1, dif_neg hc2]
              have h1 : (⟨j.succ.1 - (L + 1), by omega⟩ : Fin (m + 1)) =
                  (⟨j.1 - (L + 1), by omega⟩ : Fin m).succ :=
                Fin.ext (by change j.succ.1 - (L + 1) = j.1 - (L + 1) + 1; rw [Fin.val_succ]; omega)
              have h2 : (⟨j.castSucc.1 - (L + 1), by omega⟩ : Fin (m + 1)) =
                  (⟨j.1 - (L + 1), by omega⟩ : Fin m).castSucc :=
                Fin.ext (by change j.castSucc.1 - (L + 1) = j.1 - (L + 1); rw [Fin.val_castSucc])
              rw [h1, h2]
            simp_rw [hdiff]
            exact hw.2.2 ⟨j.1 - (L + 1), by omega⟩

/-- Case 3 prepending formula for `w ∈ saw d m \ sawTopOrEnd d m` (`∀ s, w s 0 ≤ 0`). -/
def spliceStartMax {m L : ℕ} (hd : 2 ≤ d) (w : Fin (m + 1) → Fin d → ℤ)
    (α : Fin (L + 1) → Fin d → ℤ) : Fin (m + L + 1 + 1) → Fin d → ℤ :=
  fun s =>
    if hs : s.1 ≤ L then
      α ⟨L - s.1, by omega⟩ - stdBasis d (e1Idx hd)
    else
      w ⟨s.1 - (L + 1), by omega⟩ - stdBasis d 0 - stdBasis d (e1Idx hd)

lemma spliceStartMax_mem_saw {m L : ℕ} (hd : 2 ≤ d)
    {w : Fin (m + 1) → Fin d → ℤ} (hw : w ∈ saw d m) (hle0 : ∀ s : Fin (m + 1), w s 0 ≤ 0)
    {α : Fin (L + 1) → Fin d → ℤ} (hα : α ∈ arch1Set d L hd) :
    spliceStartMax hd w α ∈ saw d (m + L + 1) := by
  have h01 : (0 : Fin d) ≠ e1Idx hd := (e1Idx_ne_zero hd).symm
  refine ⟨?_, ?_, ?_⟩
  · -- `w'' 0 = 0`
    have h0 : (0 : Fin (m + L + 2)).1 ≤ L := Nat.zero_le L
    simp only [spliceStartMax, dif_pos h0]
    have hidx : (⟨L - (0 : Fin (m + L + 2)).1, by omega⟩ : Fin (L + 1)) = Fin.last L :=
      Fin.ext (by simp [Fin.last])
    rw [hidx, hα.1.2, sub_self]
  · -- Injective!
    intro a b hab
    by_cases ha : a.1 ≤ L <;> by_cases hb : b.1 ≤ L
    · simp only [spliceStartMax, dif_pos ha, dif_pos hb] at hab
      have := Fin.mk.inj (hα.1.1.2.1 (sub_left_inj.mp hab))
      exact Fin.ext (by omega)
    · exfalso
      have h0_eq := congrFun hab 0
      simp only [spliceStartMax, dif_pos ha, dif_neg hb, Pi.sub_apply, stdBasis, ↓reduceIte,
        if_neg h01, sub_zero] at h0_eq
      have h1 := hα.2 ⟨L - a.1, by omega⟩
      have h2 := hle0 ⟨b.1 - (L + 1), by omega⟩
      omega
    · exfalso
      have h0_eq := congrFun hab 0
      simp only [spliceStartMax, dif_neg ha, dif_pos hb, Pi.sub_apply, stdBasis, ↓reduceIte,
        if_neg h01, sub_zero] at h0_eq
      have h1 := hle0 ⟨a.1 - (L + 1), by omega⟩
      have h2 := hα.2 ⟨L - b.1, by omega⟩
      omega
    · simp only [spliceStartMax, dif_neg ha, dif_neg hb] at hab
      have hw_eq : w ⟨a.1 - (L + 1), by omega⟩ = w ⟨b.1 - (L + 1), by omega⟩ := by
        ext i; have hi := congrFun hab i; simp only [Pi.sub_apply] at hi; omega
      have := Fin.mk.inj (hw.2.1 hw_eq)
      exact Fin.ext (by omega)
  · -- Unit `ℓ¹`-steps!
    intro j
    by_cases hj1 : j.1 + 1 ≤ L
    · have hs : j.succ.1 ≤ L := by rw [Fin.val_succ]; omega
      have hc : j.castSucc.1 ≤ L := by rw [Fin.val_castSucc]; omega
      have hdiff : ∀ i, |spliceStartMax hd w α j.succ i - spliceStartMax hd w α j.castSucc i| =
          |α (⟨L - 1 - j.1, by omega⟩ : Fin L).succ i -
           α (⟨L - 1 - j.1, by omega⟩ : Fin L).castSucc i| := by
        intro i
        simp only [spliceStartMax, dif_pos hs, dif_pos hc, Pi.sub_apply]
        have h1 : (⟨L - j.succ.1, by omega⟩ : Fin (L + 1)) =
            (⟨L - 1 - j.1, by omega⟩ : Fin L).castSucc :=
          Fin.ext (by change L - j.succ.1 = L - 1 - j.1; rw [Fin.val_succ]; omega)
        have h2 : (⟨L - j.castSucc.1, by omega⟩ : Fin (L + 1)) =
            (⟨L - 1 - j.1, by omega⟩ : Fin L).succ :=
          Fin.ext (by change L - j.castSucc.1 = L - 1 - j.1 + 1; rw [Fin.val_castSucc]; omega)
        rw [h1, h2]
        rw [show α (⟨L - 1 - j.1, by omega⟩ : Fin L).castSucc i - stdBasis d (e1Idx hd) i -
            (α (⟨L - 1 - j.1, by omega⟩ : Fin L).succ i - stdBasis d (e1Idx hd) i) =
            -(α (⟨L - 1 - j.1, by omega⟩ : Fin L).succ i -
              α (⟨L - 1 - j.1, by omega⟩ : Fin L).castSucc i) by ring, abs_neg]
      simp_rw [hdiff]
      exact hα.1.1.2.2 ⟨L - 1 - j.1, by omega⟩
    · by_cases hj2 : j.1 = L
      · have hs : ¬ (j.succ.1 ≤ L) := by rw [Fin.val_succ]; omega
        have hc : j.castSucc.1 ≤ L := by rw [Fin.val_castSucc]; omega
        have hdiff : ∀ i, spliceStartMax hd w α j.succ i - spliceStartMax hd w α j.castSucc i =
            -stdBasis d 0 i := by
          intro i
          simp only [spliceStartMax, dif_neg hs, dif_pos hc]
          have h1 : (⟨j.succ.1 - (L + 1), by omega⟩ : Fin (m + 1)) = 0 :=
            Fin.ext (by change j.succ.1 - (L + 1) = 0; rw [Fin.val_succ]; omega)
          have h2 : (⟨L - j.castSucc.1, by omega⟩ : Fin (L + 1)) = 0 :=
            Fin.ext (by change L - j.castSucc.1 = 0; rw [Fin.val_castSucc]; omega)
          rw [h1, h2, hw.1, hα.1.1.1]
          simp only [Pi.sub_apply, Pi.zero_apply]; ring
        simp_rw [hdiff]
        exact l1_neg_stdBasis d 0
      · have hs : ¬ (j.succ.1 ≤ L) := by rw [Fin.val_succ]; omega
        have hc : ¬ (j.castSucc.1 ≤ L) := by rw [Fin.val_castSucc]; omega
        have hdiff : ∀ i, spliceStartMax hd w α j.succ i - spliceStartMax hd w α j.castSucc i =
            w (⟨j.1 - (L + 1), by omega⟩ : Fin m).succ i -
            w (⟨j.1 - (L + 1), by omega⟩ : Fin m).castSucc i := by
          intro i
          simp only [spliceStartMax, dif_neg hs, dif_neg hc, Pi.sub_apply]
          have h1 : (⟨j.succ.1 - (L + 1), by omega⟩ : Fin (m + 1)) =
              (⟨j.1 - (L + 1), by omega⟩ : Fin m).succ :=
            Fin.ext (by change j.succ.1 - (L + 1) = j.1 - (L + 1) + 1; rw [Fin.val_succ]; omega)
          have h2 : (⟨j.castSucc.1 - (L + 1), by omega⟩ : Fin (m + 1)) =
              (⟨j.1 - (L + 1), by omega⟩ : Fin m).castSucc :=
            Fin.ext (by change j.castSucc.1 - (L + 1) = j.1 - (L + 1); rw [Fin.val_castSucc])
          rw [h1, h2]; ring
        simp_rw [hdiff]
        exact hw.2.2 ⟨j.1 - (L + 1), by omega⟩

lemma exists_topOrEnd_param {m : ℕ} (hd : 2 ≤ d)
    {w : Fin (m + 1) → Fin d → ℤ} (hw : w ∈ sawTopOrEnd d m) :
    ∃ (t : ℕ) (ht : t ≤ m) (r_u : Fin d) (σ_u : Bool),
      w ⟨t, Nat.lt_succ_of_le ht⟩ 0 = max0 w ∧
      r_u ≠ 0 ∧
      (∀ hlt : t < m, w ⟨t + 1, Nat.lt_succ_of_le hlt⟩ - w ⟨t, Nat.lt_succ_of_le ht⟩ =
        dirVec d r_u σ_u) := by
  rcases hw with ⟨hwsaw, hcase⟩
  rcases hcase with ⟨t, ht1, hmt, hmt1⟩ | hlast
  · have hl1 : ∑ i : Fin d, |(w ⟨t + 1, by omega⟩ - w ⟨t, by omega⟩) i| = 1 :=
      hwsaw.2.2 ⟨t, by omega⟩
    obtain ⟨r_u, hr0, σ_u, huEq⟩ :=
      unit_l1_of_coord0_zero hl1 (by simp only [Pi.sub_apply]; omega)
    exact ⟨t, by omega, r_u, σ_u, hmt, hr0, fun _ => huEq⟩
  · exact ⟨m, le_rfl, e1Idx hd, true, hlast, e1Idx_ne_zero hd, fun hlt => by omega⟩

noncomputable def topTime {m : ℕ} (hd : 2 ≤ d)
    {w : Fin (m + 1) → Fin d → ℤ} (hw : w ∈ sawTopOrEnd d m) : ℕ :=
  (exists_topOrEnd_param hd hw).choose

lemma topTime_le {m : ℕ} (hd : 2 ≤ d)
    {w : Fin (m + 1) → Fin d → ℤ} (hw : w ∈ sawTopOrEnd d m) :
    topTime hd hw ≤ m :=
  (exists_topOrEnd_param hd hw).choose_spec.choose

noncomputable def topDirR {m : ℕ} (hd : 2 ≤ d)
    {w : Fin (m + 1) → Fin d → ℤ} (hw : w ∈ sawTopOrEnd d m) : Fin d :=
  (exists_topOrEnd_param hd hw).choose_spec.choose_spec.choose

noncomputable def topDirSig {m : ℕ} (hd : 2 ≤ d)
    {w : Fin (m + 1) → Fin d → ℤ} (hw : w ∈ sawTopOrEnd d m) : Bool :=
  (exists_topOrEnd_param hd hw).choose_spec.choose_spec.choose_spec.choose

lemma topParam_spec {m : ℕ} (hd : 2 ≤ d)
    {w : Fin (m + 1) → Fin d → ℤ} (hw : w ∈ sawTopOrEnd d m) :
    w ⟨topTime hd hw, Nat.lt_succ_of_le (topTime_le hd hw)⟩ 0 = max0 w ∧
    topDirR hd hw ≠ 0 ∧
    (∀ hlt : topTime hd hw < m,
      w ⟨topTime hd hw + 1, Nat.lt_succ_of_le hlt⟩ -
        w ⟨topTime hd hw, Nat.lt_succ_of_le (topTime_le hd hw)⟩ =
        dirVec d (topDirR hd hw) (topDirSig hd hw)) :=
  (exists_topOrEnd_param hd hw).choose_spec.choose_spec.choose_spec.choose_spec

/-- **Master 2-to-1 Arch Splicing Inequality**:
    For all `m, L : ℕ` with `d ≥ 2`, `count d m * (arch1Set d L hd).ncard ≤ 2 * count d (m + L + 1)`! -/
lemma count_mul_arch1Set_le (hd : 2 ≤ d) (m L : ℕ) :
    count d m * (arch1Set d L hd).ncard ≤ 2 * count d (m + L + 1) := by
  classical
  let Φ₁₂ : (Fin (m + 1) → Fin d → ℤ) × (Fin (L + 1) → Fin d → ℤ) →
      (Fin (m + L + 1 + 1) → Fin d → ℤ) :=
    fun p =>
      if hw : p.1 ∈ sawTopOrEnd d m then
        spliceAt hd p.1 (topTime hd hw) (topTime_le hd hw)
          (topDirR hd hw) (topDirSig hd hw) p.2
      else 0
  have hΦ₁₂_maps : Set.MapsTo Φ₁₂ (sawTopOrEnd d m ×ˢ arch1Set d L hd) (saw d (m + L + 1)) := by
    rintro ⟨w, α⟩ ⟨hw, hα⟩
    dsimp only at hw hα
    simp only [Φ₁₂, dif_pos hw]
    obtain ⟨hmax_t, hr0, hbond⟩ := topParam_spec hd hw
    exact (spliceAt_mem_saw hd hw.1 (topTime_le hd hw) hmax_t hr0 hbond hα).1
  have hΦ₁₂_inj : Set.InjOn Φ₁₂ (sawTopOrEnd d m ×ˢ arch1Set d L hd) := by
    rintro ⟨w₁, α₁⟩ ⟨hw₁, hα₁⟩ ⟨w₂, α₂⟩ ⟨hw₂, hα₂⟩ hEq
    dsimp only at hw₁ hα₁ hw₂ hα₂
    simp only [Φ₁₂, dif_pos hw₁, dif_pos hw₂] at hEq
    obtain ⟨hmax₁, hr₀₁, hbond₁⟩ := topParam_spec hd hw₁
    obtain ⟨hmax₂, hr₀₂, hbond₂⟩ := topParam_spec hd hw₂
    have ht₁ : topTime hd hw₁ ≤ m := topTime_le hd hw₁
    have ht₂ : topTime hd hw₂ ≤ m := topTime_le hd hw₂
    let w' := spliceAt hd w₁ (topTime hd hw₁) (topTime_le hd hw₁)
      (topDirR hd hw₁) (topDirSig hd hw₁) α₁
    have hw'_eq : spliceAt hd w₂ (topTime hd hw₂) (topTime_le hd hw₂)
        (topDirR hd hw₂) (topDirSig hd hw₂) α₂ = w' := hEq.symm
    have hgt₁ := (spliceAt_mem_saw hd hw₁.1 (topTime_le hd hw₁) hmax₁ hr₀₁ hbond₁ hα₁).2
    have hgt₂ := (spliceAt_mem_saw hd hw₂.1 (topTime_le hd hw₂) hmax₂ hr₀₂ hbond₂ hα₂).2
    change ∀ s, max0 w₁ < w' s 0 ↔ topTime hd hw₁ + 1 ≤ s.1 ∧ s.1 ≤ topTime hd hw₁ + L + 1 at hgt₁
    rw [hw'_eq] at hgt₂
    let S₁ : Finset (Fin (m + L + 2)) :=
      Finset.univ.filter fun s => topTime hd hw₁ + 1 ≤ s.1 ∧ s.1 ≤ topTime hd hw₁ + L + 1
    let S₂ : Finset (Fin (m + L + 2)) :=
      Finset.univ.filter fun s => topTime hd hw₂ + 1 ≤ s.1 ∧ s.1 ≤ topTime hd hw₂ + L + 1
    have hcard_int : ∀ t (ht : t ≤ m),
        (Finset.univ.filter fun s : Fin (m + L + 2) => t + 1 ≤ s.1 ∧ s.1 ≤ t + L + 1).card = L + 1 := by
      intro t ht
      let emb : Fin (L + 1) ↪ Fin (m + L + 2) :=
        ⟨fun r => ⟨t + 1 + r.1, by omega⟩, fun a b h => Fin.ext (by have := Fin.mk.inj h; omega)⟩
      have hEqFin : (Finset.univ.filter fun s : Fin (m + L + 2) => t + 1 ≤ s.1 ∧ s.1 ≤ t + L + 1) =
          Finset.univ.map emb := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rintro ⟨hlo, hhi⟩
          exact ⟨⟨s.1 - (t + 1), by omega⟩,
            Fin.ext (by change t + 1 + (s.1 - (t + 1)) = s.1; omega)⟩
        · rintro ⟨r, rfl⟩
          change t + 1 ≤ t + 1 + r.1 ∧ t + 1 + r.1 ≤ t + L + 1
          omega
      rw [hEqFin, Finset.card_map, Finset.card_fin]
    have hS₁_card : S₁.card = L + 1 := hcard_int (topTime hd hw₁) ht₁
    have hS₂_card : S₂.card = L + 1 := hcard_int (topTime hd hw₂) ht₂
    have hmax_eq : max0 w₁ = max0 w₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : S₂ ⊆ S₁ := by
          intro s hs
          rw [Finset.mem_filter] at hs ⊢
          refine ⟨Finset.mem_univ s, (hgt₁ s).mp ?_⟩
          have := (hgt₂ s).mpr hs.2
          omega
        have ht₂_in_S₁ : (⟨topTime hd hw₂, by omega⟩ : Fin (m + L + 2)) ∈ S₁ := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, (hgt₁ _).mp ?_⟩
          have hw't₂ : w' ⟨topTime hd hw₂, by omega⟩ 0 = max0 w₂ := by
            rw [← hw'_eq]
            have hle : (⟨topTime hd hw₂, by omega⟩ : Fin (m + L + 2)).1 ≤ topTime hd hw₂ := le_rfl
            simp only [spliceAt, dif_pos hle]
            exact hmax₂
          omega
        have ht₂_not_S₂ : (⟨topTime hd hw₂, by omega⟩ : Fin (m + L + 2)) ∉ S₂ := by
          simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hstrict : S₂ ⊂ S₁ := Finset.ssubset_iff_of_subset hsub |>.mpr ⟨_, ht₂_in_S₁, ht₂_not_S₂⟩
        have := Finset.card_lt_card hstrict
        omega
      · have hsub : S₁ ⊆ S₂ := by
          intro s hs
          rw [Finset.mem_filter] at hs ⊢
          refine ⟨Finset.mem_univ s, (hgt₂ s).mp ?_⟩
          have := (hgt₁ s).mpr hs.2
          omega
        have ht₁_in_S₂ : (⟨topTime hd hw₁, by omega⟩ : Fin (m + L + 2)) ∈ S₂ := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, (hgt₂ _).mp ?_⟩
          have hw't₁ : w' ⟨topTime hd hw₁, by omega⟩ 0 = max0 w₁ := by
            have hle : (⟨topTime hd hw₁, by omega⟩ : Fin (m + L + 2)).1 ≤ topTime hd hw₁ := le_rfl
            simp only [w', spliceAt, dif_pos hle]
            exact hmax₁
          omega
        have ht₁_not_S₁ : (⟨topTime hd hw₁, by omega⟩ : Fin (m + L + 2)) ∉ S₁ := by
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hstrict : S₁ ⊂ S₂ := Finset.ssubset_iff_of_subset hsub |>.mpr ⟨_, ht₁_in_S₂, ht₁_not_S₁⟩
        have := Finset.card_lt_card hstrict
        omega
    have ht_eq : topTime hd hw₁ = topTime hd hw₂ := by
      let idx₁ : Fin (m + L + 2) := ⟨topTime hd hw₁ + 1, by omega⟩
      have hin₁ : max0 w₂ < w' idx₁ 0 := by
        rw [← hmax_eq]
        exact (hgt₁ idx₁).mpr ⟨le_rfl, by change topTime hd hw₁ + 1 ≤ topTime hd hw₁ + L + 1; omega⟩
      have h1 : topTime hd hw₂ + 1 ≤ topTime hd hw₁ + 1 := ((hgt₂ idx₁).mp hin₁).1
      let idx₂ : Fin (m + L + 2) := ⟨topTime hd hw₂ + 1, by omega⟩
      have hin₂ : max0 w₁ < w' idx₂ 0 := by
        rw [hmax_eq]
        exact (hgt₂ idx₂).mpr ⟨le_rfl, by change topTime hd hw₂ + 1 ≤ topTime hd hw₂ + L + 1; omega⟩
      have h2 : topTime hd hw₁ + 1 ≤ topTime hd hw₂ + 1 := ((hgt₁ idx₂).mp hin₂).1
      omega
    have hw_eq : w₁ = w₂ := by
      ext s i
      by_cases hs : s.1 ≤ topTime hd hw₁
      · have hs₂ : s.1 ≤ topTime hd hw₂ := by omega
        have h1 := congrFun (congrFun hw'_eq ⟨s.1, by omega⟩) i
        simpa only [w', spliceAt, dif_pos hs, dif_pos hs₂, Fin.eta] using h1.symm
      · have hnot₁ : ¬ (s.1 + (L + 1) ≤ topTime hd hw₁) := by omega
        have hnot₁' : ¬ (s.1 + (L + 1) ≤ topTime hd hw₁ + L + 1) := by omega
        have hnot₂ : ¬ (s.1 + (L + 1) ≤ topTime hd hw₂) := by omega
        have hnot₂' : ¬ (s.1 + (L + 1) ≤ topTime hd hw₂ + L + 1) := by omega
        have h1 := congrFun (congrFun hw'_eq ⟨s.1 + (L + 1), by omega⟩) i
        simp only [w', spliceAt, dif_neg hnot₁, dif_neg hnot₁', dif_neg hnot₂, dif_neg hnot₂'] at h1
        have hidx : (⟨s.1 + (L + 1) - (L + 1), by omega⟩ : Fin (m + 1)) = s :=
          Fin.ext (by change s.1 + (L + 1) - (L + 1) = s.1; omega)
        rw [hidx] at h1
        exact h1.symm
    subst hw_eq
    have hhw : hw₁ = hw₂ := rfl
    subst hhw
    refine Prod.ext rfl ?_
    ext j i
    have hnot : ¬ (topTime hd hw₁ + 1 + j.1 ≤ topTime hd hw₁) := by omega
    have hle : topTime hd hw₁ + 1 + j.1 ≤ topTime hd hw₁ + L + 1 := by omega
    have hj_eq := congrFun hEq ⟨topTime hd hw₁ + 1 + j.1, by omega⟩
    rw [spliceAt, dif_neg hnot, dif_pos hle, spliceAt, dif_neg hnot, dif_pos hle] at hj_eq
    have hidx : (⟨topTime hd hw₁ + 1 + j.1 - topTime hd hw₁ - 1, by omega⟩ : Fin (L + 1)) = j :=
      Fin.ext (by change topTime hd hw₁ + 1 + j.1 - topTime hd hw₁ - 1 = j.1; omega)
    rw [hidx] at hj_eq
    have hiso_eq := (add_right_inj _).mp hj_eq
    have := congrFun (congrArg (isoVec hd (topDirR hd hw₁) (topDirSig hd hw₁)) hiso_eq) i
    simpa only [isoVec_involutive] using this
  -- Step 2: Case 3 map `Φ₃` on `(saw d m \ sawTopOrEnd d m) ×ˢ arch1Set d L hd`!
  let sawStart := saw d m \ sawTopOrEnd d m
  let Φ₃ : (Fin (m + 1) → Fin d → ℤ) × (Fin (L + 1) → Fin d → ℤ) →
      (Fin (m + L + 1 + 1) → Fin d → ℤ) :=
    fun p => spliceStartMax hd p.1 p.2
  have hΦ₃_maps : Set.MapsTo Φ₃ (sawStart ×ˢ arch1Set d L hd) (saw d (m + L + 1)) := by
    rintro ⟨w, α⟩ ⟨⟨hw, hnot⟩, hα⟩
    exact spliceStartMax_mem_saw hd hw (max0_eq_zero_of_not_sawTopOrEnd hw hnot).2 hα
  have hΦ₃_inj : Set.InjOn Φ₃ (sawStart ×ˢ arch1Set d L hd) := by
    rintro ⟨w₁, α₁⟩ _ ⟨w₂, α₂⟩ _ hEq
    have hw_eq : w₁ = w₂ := by
      ext s i
      have hnot : ¬ (s.1 + (L + 1) ≤ L) := by omega
      have h1 := congrFun (congrFun hEq ⟨s.1 + (L + 1), by omega⟩) i
      simp only [Φ₃, spliceStartMax, dif_neg hnot, Pi.sub_apply] at h1
      have hidx : (⟨s.1 + (L + 1) - (L + 1), by omega⟩ : Fin (m + 1)) = s :=
        Fin.ext (by change s.1 + (L + 1) - (L + 1) = s.1; omega)
      rw [hidx] at h1
      omega
    have hα_eq : α₁ = α₂ := by
      ext r i
      have hle : L - r.1 ≤ L := by omega
      have h1 := congrFun (congrFun hEq ⟨L - r.1, by omega⟩) i
      simp only [Φ₃, spliceStartMax, dif_pos hle, Pi.sub_apply] at h1
      have hidx : (⟨L - (L - r.1), by omega⟩ : Fin (L + 1)) = r :=
        Fin.ext (by change L - (L - r.1) = r.1; omega)
      rw [hidx] at h1
      omega
    exact Prod.ext hw_eq hα_eq
  -- Step 3: Combine both cardinalities!
  have hle12 : (sawTopOrEnd d m).ncard * (arch1Set d L hd).ncard ≤ count d (m + L + 1) := by
    rw [← Set.ncard_prod]
    exact Set.ncard_le_ncard_of_injOn Φ₁₂ hΦ₁₂_maps hΦ₁₂_inj (finite_saw d (m + L + 1))
  have hle3 : sawStart.ncard * (arch1Set d L hd).ncard ≤ count d (m + L + 1) := by
    rw [← Set.ncard_prod]
    exact Set.ncard_le_ncard_of_injOn Φ₃ hΦ₃_maps hΦ₃_inj (finite_saw d (m + L + 1))
  have hsum_saw : count d m ≤ (sawTopOrEnd d m).ncard + sawStart.ncard := by
    unfold count
    have hcov : saw d m ⊆ sawTopOrEnd d m ∪ sawStart := fun w hw => by
      by_cases h : w ∈ sawTopOrEnd d m
      · exact Or.inl h
      · exact Or.inr ⟨hw, h⟩
    exact le_trans (Set.ncard_le_ncard hcov
      (((finite_saw d m).subset fun _ h => h.1).union ((finite_saw d m).subset Set.sdiff_subset)))
      (Set.ncard_union_le _ _)
  calc count d m * (arch1Set d L hd).ncard
      ≤ ((sawTopOrEnd d m).ncard + sawStart.ncard) * (arch1Set d L hd).ncard :=
        Nat.mul_le_mul_right _ hsum_saw
    _ = (sawTopOrEnd d m).ncard * (arch1Set d L hd).ncard +
        sawStart.ncard * (arch1Set d L hd).ncard := Nat.add_mul _ _ _
    _ ≤ count d (m + L + 1) + count d (m + L + 1) := Nat.add_le_add hle12 hle3
    _ = 2 * count d (m + L + 1) := (Nat.two_mul _).symm

/-! ### Step 4: Two Main Corollaries for `Part5_RatioBound` -/

/-- Corollary 1 (`k = 1`): `count d m ≤ 2 * count d (m + 2)` for ALL `m : ℕ` and `d ≥ 2`! -/
lemma count_le_two_mul_count_add_two (hd : 2 ≤ d) (m : ℕ) :
    count d m ≤ 2 * count d (m + 2) := by
  have h1 := count_mul_arch1Set_le (d := d) hd m 1
  have h2 := one_le_ncard_arch1Set_one (d := d) hd
  calc count d m = count d m * 1 := (Nat.mul_one _).symm
    _ ≤ count d m * (arch1Set d 1 hd).ncard := Nat.mul_le_mul_left _ h2
    _ ≤ 2 * count d (m + 2) := h1

/-- Corollary 2 (`k ≥ 1`): Uniform lower bound
    `count d m * μ^(2*k) * exp(-C_poly * √k) ≤ count d (m + 2*k)` for ALL `m : ℕ` and `k ≥ 1`! -/
lemma count_add_two_mul_ge_exp_sqrt (hd : 2 ≤ d) {μ : ℝ}
    (hμ : Tendsto (fun n : ℕ => (count d n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ)) :
    ∃ C_poly : ℝ, 0 < C_poly ∧
      ∀ m k : ℕ, 1 ≤ k →
        (count d m : ℝ) * μ ^ (2 * k) * Real.exp (-C_poly * Real.sqrt k) ≤
          (count d (m + 2 * k) : ℝ) := by
  have hμ2 : 2 ≤ μ := two_le_mu hd hμ
  have hμ_pos : 0 < μ := by linarith
  -- Choose `C_poly := 20 + 6 * (d : ℝ) + 4 * μ` (generous explicit positive constant, zero asymptotic fuss!)
  let C_poly : ℝ := 20 + 6 * (d : ℝ) + 4 * μ
  have hC_pos : 0 < C_poly := by positivity
  refine ⟨C_poly, hC_pos, fun m k hk => ?_⟩
  by_cases hk1 : k = 1
  · -- `k = 1`: `count d (m + 2) ≥ (1 / 2) * count d m`, and `2 * μ^2 ≤ exp(C_poly * 1)`!
    subst hk1
    norm_num
    have htwo := count_le_two_mul_count_add_two (d := d) hd m
    have htwo_real : (count d m : ℝ) ≤ 2 * (count d (m + 2) : ℝ) := by exact_mod_cast htwo
    -- Show `2 * μ^2 ≤ exp(C_poly)`: since `1 + x ≤ exp(x)`, `2 ≤ exp(2)` and `μ ≤ exp(μ)`, so `2 * μ^2 ≤ exp(2 + 2 * μ) ≤ exp(C_poly)`!
    have h2_exp : (2 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp 1; linarith [Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2)]
    have hμ_exp : μ ≤ Real.exp μ := by linarith [Real.add_one_le_exp μ]
    have h2μ2_le : 2 * μ ^ 2 ≤ Real.exp C_poly := by
      calc 2 * μ ^ 2 = 2 * (μ * μ) := by ring
        _ ≤ Real.exp 2 * (Real.exp μ * Real.exp μ) := by
            refine mul_le_mul h2_exp (mul_le_mul hμ_exp hμ_exp (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = Real.exp (2 + 2 * μ) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp C_poly := Real.exp_le_exp.mpr
            (by dsimp [C_poly]; linarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d])
    have hexp_inv : μ ^ 2 * Real.exp (-C_poly) ≤ 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_right h2μ2_le (Real.exp_nonneg (-C_poly))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    calc (count d m : ℝ) * μ ^ 2 * Real.exp (-C_poly)
        = (count d m : ℝ) * (μ ^ 2 * Real.exp (-C_poly)) := by ring
      _ ≤ (count d m : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hexp_inv (Nat.cast_nonneg _)
      _ ≤ (2 * (count d (m + 2) : ℝ)) * (1 / 2) := mul_le_mul_of_nonneg_right htwo_real (by norm_num)
      _ = (count d (m + 2) : ℝ) := by ring
  · -- `k ≥ 2`: use `m' = k - 1 ≥ 1` and `L = 2 * k - 1 = 2 * m' + 1 ≥ 3`!
    have hk2 : 2 ≤ k := by omega
    let m' : ℕ := k - 1
    have hm'1 : 1 ≤ m' := by omega
    have hL_eq : 2 * m' + 1 = 2 * k - 1 := by omega
    have hL1_eq : m + (2 * m' + 1) + 1 = m + 2 * k := by omega
    -- 1. Bridge-to-endE1Saw (`bCount_sq_le_endE1Saw` at `m'`):
    have hbr_end := bCount_sq_le_endE1Saw (d := d) hd m' hm'1
    -- 2. endE1Saw-to-arch1Set (`endE1Saw_le_arch1Set` at `L = 2 * m' + 1 ≥ 3`):
    have hend_arch : ((endE1Saw d (2 * m' + 1) hd).ncard : ℝ) ≤
        2 * (d : ℝ) * (2 * (k : ℝ)) * ((arch1Set d (2 * m' + 1) hd).ncard : ℝ) := by
      have hnat := endE1Saw_le_arch1Set (d := d) hd (2 * m' + 1) (by omega)
      have hcast : ((endE1Saw d (2 * m' + 1) hd).ncard : ℝ) ≤
          2 * (d : ℝ) * (2 * (m' : ℝ) + 1 + 1) * ((arch1Set d (2 * m' + 1) hd).ncard : ℝ) := by
        exact_mod_cast hnat
      have hm'_real : (m' : ℝ) + 1 = (k : ℝ) := by
        have : m' + 1 = k := by omega
        exact_mod_cast this
      have h2da_nn : 0 ≤ 2 * (d : ℝ) * ((arch1Set d (2 * m' + 1) hd).ncard : ℝ) := by positivity
      nlinarith
    -- 3. Arch splicing (`count_mul_arch1Set_le` at `(m, 2 * m' + 1)`):
    have hsplice : (count d m : ℝ) * ((arch1Set d (2 * m' + 1) hd).ncard : ℝ) ≤
        2 * (count d (m + 2 * k) : ℝ) := by
      have hnat := count_mul_arch1Set_le (d := d) hd m (2 * m' + 1)
      rw [hL1_eq] at hnat
      exact_mod_cast hnat
    -- 4. Hammersley–Welsh lower bound on `bCount d m'` (`mu_pow_le_exp_mul_bCount` at `n = k - 2`, where `n + 1 = m'`):
    have hhw := mu_pow_le_exp_mul_bCount (d := d) hd hμ (k - 2)
    have hk2_succ : k - 2 + 1 = m' := by omega
    rw [hk2_succ] at hhw
    -- Square `hhw` and multiply by `μ^4`:
    -- `μ^(2*k) = μ^4 * (μ^(k-2))^2 ≤ μ^4 * m'^2 * exp(8 * √m') * (bCount d m')^2`!
    have hμ2k_le : μ ^ (2 * k) ≤
        (μ ^ 4 * (k : ℝ) ^ 2 * Real.exp (8 * Real.sqrt k)) * ((bCount d m' : ℝ) ^ 2) := by
      have hm'_le_k : (m' : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
      have hsqrt_le : Real.sqrt (m' : ℝ) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt hm'_le_k
      have h1 : μ ^ (k - 2) ≤ (k : ℝ) * Real.exp (4 * Real.sqrt k) * (bCount d m' : ℝ) := by
        have hm'_cast : ((k - 2 : ℕ) + 1 : ℝ) ≤ (k : ℝ) := by
          have : (k - 2) + 1 ≤ k := by omega
          exact_mod_cast this
        have hsqrt' : Real.sqrt ((k - 2 : ℕ) + 1 : ℝ) ≤ Real.sqrt (k : ℝ) :=
          Real.sqrt_le_sqrt hm'_cast
        calc μ ^ (k - 2)
            ≤ ((k - 2 : ℕ) + 1 : ℝ) * Real.exp (4 * Real.sqrt ((k - 2 : ℕ) + 1 : ℝ)) *
              (bCount d m' : ℝ) := mu_pow_le_exp_mul_bCount (d := d) hd hμ (k - 2) |>.trans_eq (by rw [hk2_succ])
          _ ≤ (k : ℝ) * Real.exp (4 * Real.sqrt k) * (bCount d m' : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
              exact mul_le_mul hm'_cast (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
      have hsq : (μ ^ (k - 2)) ^ 2 ≤
          ((k : ℝ) * Real.exp (4 * Real.sqrt k) * (bCount d m' : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have hexp_sq : (Real.exp (4 * Real.sqrt k)) ^ 2 = Real.exp (8 * Real.sqrt k) := by
        rw [sq, ← Real.exp_add]; ring_nf
      have hpow_split : μ ^ (2 * k) = μ ^ 4 * (μ ^ (k - 2)) ^ 2 := by
        rw [← pow_mul, ← pow_add]
        congr 1; omega
      rw [hpow_split]
      calc μ ^ 4 * (μ ^ (k - 2)) ^ 2
          ≤ μ ^ 4 * ((k : ℝ) * Real.exp (4 * Real.sqrt k) * (bCount d m' : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (μ ^ 4 * (k : ℝ) ^ 2 * (Real.exp (4 * Real.sqrt k)) ^ 2) * ((bCount d m' : ℝ) ^ 2) := by ring
        _ = (μ ^ 4 * (k : ℝ) ^ 2 * Real.exp (8 * Real.sqrt k)) * ((bCount d m' : ℝ) ^ 2) := by
            rw [hexp_sq]
    -- Combine `hbr_end` and `hend_arch`:
    -- `(bCount d m')^2 ≤ k^2 * (2*k)^d * (4 * d * k) * |arch1Set|`!
    have hm'1_le_k : (m' : ℝ) + 1 ≤ (k : ℝ) := by
      have : m' + 1 = k := by omega
      exact_mod_cast this.le
    have h2m'1_le : 2 * (m' : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
    have hb_to_arch : ((bCount d m' : ℝ)) ^ 2 ≤
        (4 * (d : ℝ) * (k : ℝ) ^ 3 * (2 * (k : ℝ)) ^ d) * ((arch1Set d (2 * m' + 1) hd).ncard : ℝ) := by
      calc ((bCount d m' : ℝ)) ^ 2
          ≤ ((m' + 1 : ℝ) ^ 2) * ((2 * (m' : ℝ) + 1) ^ d) * ((endE1Saw d (2 * m' + 1) hd).ncard : ℝ) := hbr_end
        _ ≤ ((k : ℝ) ^ 2) * ((2 * (k : ℝ)) ^ d) *
            (2 * (d : ℝ) * (2 * (k : ℝ)) * ((arch1Set d (2 * m' + 1) hd).ncard : ℝ)) := by
            refine mul_le_mul ?_ hend_arch (Nat.cast_nonneg _) (by positivity)
            exact mul_le_mul (pow_le_pow_left₀ (by positivity) hm'1_le_k 2)
              (pow_le_pow_left₀ (by positivity) h2m'1_le d) (by positivity) (by positivity)
        _ = (4 * (d : ℝ) * (k : ℝ) ^ 3 * (2 * (k : ℝ)) ^ d) *
            ((arch1Set d (2 * m' + 1) hd).ncard : ℝ) := by ring
    -- Elementary polynomial-vs-`exp(√k)` bound using `x ≤ exp(x)` (`2 * k = (√(2k))^2 ≤ (exp(√(2k)))^2 ≤ exp(3 * √k)`):
    have h2k_le_exp : 2 * (k : ℝ) ≤ Real.exp (3 * Real.sqrt k) := by
      -- `√(2k) ≤ (3/2) * √k` (since `2 ≤ 9/4`), and `u ≤ exp(u)` gives `2k = (√(2k))^2 ≤ exp(2 * √(2k)) ≤ exp(3 * √k)`!
      have hu : Real.sqrt (2 * (k : ℝ)) ≤ Real.exp ((3 / 2 : ℝ) * Real.sqrt k) := by
        have h1 : Real.sqrt (2 * (k : ℝ)) ≤ (3 / 2 : ℝ) * Real.sqrt k := by
          rw [Real.sqrt_mul (by norm_num)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
          exact Real.sqrt_le_sqrt (by norm_num)
        exact le_trans h1 (by linarith [Real.add_one_le_exp ((3 / 2 : ℝ) * Real.sqrt k)])
      have hsq : (Real.sqrt (2 * (k : ℝ))) ^ 2 ≤ (Real.exp ((3 / 2 : ℝ) * Real.sqrt k)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 2
      rw [Real.sq_sqrt (by positivity), sq, ← Real.exp_add] at hsq
      exact le_trans hsq (Real.exp_le_exp.mpr (by linarith))
    have hk_le_exp : (k : ℝ) ≤ Real.exp (2 * Real.sqrt k) := by
      have hu : Real.sqrt k ≤ Real.exp (Real.sqrt k) := by
        linarith [Real.add_one_le_exp (Real.sqrt k)]
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg k) hu 2
      rw [Real.sq_sqrt (Nat.cast_nonneg k), sq, ← Real.exp_add] at hsq
      exact le_trans hsq (Real.exp_le_exp.mpr (by linarith))
    have hd_le_exp : 8 * (d : ℝ) ≤ Real.exp (3 * (d : ℝ)) := by
      -- For `d ≥ 2`, `8 * d = 4 * (2 * d)`: `8 ≤ exp(3) ≤ exp(d + 1)`? Simpler: `4 ≤ exp(2)` and `2*d ≤ exp(2*d)`, so `8*d = 4 * (2*d) ≤ exp(2 + 2*d) ≤ exp(3*d)` (since `d ≥ 2`)!
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        have := mul_le_mul h2 h2 (by norm_num) (by positivity)
        rw [← Real.exp_add] at this
        norm_num at this ⊢; exact this
      have h2d : 2 * (d : ℝ) ≤ Real.exp (2 * (d : ℝ)) := by
        linarith [Real.add_one_le_exp (2 * (d : ℝ))]
      have hd2_real : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
      calc 8 * (d : ℝ) = 4 * (2 * (d : ℝ)) := by ring
        _ ≤ Real.exp 2 * Real.exp (2 * (d : ℝ)) :=
            mul_le_mul h4 h2d (by positivity) (by positivity)
        _ = Real.exp (2 + 2 * (d : ℝ)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (3 * (d : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have hμ4_le_exp : μ ^ 4 ≤ Real.exp (4 * μ) := by
      have h1 : μ ≤ Real.exp μ := by linarith [Real.add_one_le_exp μ]
      have h4 := pow_le_pow_left₀ (by positivity) h1 4
      rw [← Real.exp_nat_mul] at h4
      simpa using h4
    -- Total factor in front of `|arch1Set| / 2`:
    -- `F := 8 * d * μ^4 * k^5 * (2*k)^d * exp(8 * √k) ≤ exp(C_poly * √k)` (since `1 ≤ √k`)!
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt k := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
    have hFactor_le :
        (μ ^ 4 * (k : ℝ) ^ 2 * Real.exp (8 * Real.sqrt k)) *
        (8 * (d : ℝ) * (k : ℝ) ^ 3 * (2 * (k : ℝ)) ^ d) ≤
        Real.exp (C_poly * Real.sqrt k) := by
      have hk5 : (k : ℝ) ^ 5 ≤ Real.exp (10 * Real.sqrt k) := by
        calc (k : ℝ) ^ 5 ≤ (Real.exp (2 * Real.sqrt k)) ^ 5 :=
            pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_exp 5
          _ = Real.exp (10 * Real.sqrt k) := by rw [← Real.exp_nat_mul]; ring_nf
      have h2kd : (2 * (k : ℝ)) ^ d ≤ Real.exp (3 * (d : ℝ) * Real.sqrt k) := by
        calc (2 * (k : ℝ)) ^ d ≤ (Real.exp (3 * Real.sqrt k)) ^ d :=
            pow_le_pow_left₀ (by positivity) h2k_le_exp d
          _ = Real.exp (3 * (d : ℝ) * Real.sqrt k) := by rw [← Real.exp_nat_mul]; ring_nf
      calc (μ ^ 4 * (k : ℝ) ^ 2 * Real.exp (8 * Real.sqrt k)) *
            (8 * (d : ℝ) * (k : ℝ) ^ 3 * (2 * (k : ℝ)) ^ d)
          = μ ^ 4 * (8 * (d : ℝ)) * ((k : ℝ) ^ 5 * (2 * (k : ℝ)) ^ d) *
            Real.exp (8 * Real.sqrt k) := by ring
        _ ≤ Real.exp (4 * μ) * Real.exp (3 * (d : ℝ)) *
            (Real.exp (10 * Real.sqrt k) * Real.exp (3 * (d : ℝ) * Real.sqrt k)) *
            Real.exp (8 * Real.sqrt k) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
            refine mul_le_mul (mul_le_mul hμ4_le_exp hd_le_exp (by positivity) (by positivity))
              (mul_le_mul hk5 h2kd (by positivity) (by positivity)) (by positivity) (by positivity)
        _ = Real.exp (4 * μ + 3 * (d : ℝ) + 18 * Real.sqrt k + 3 * (d : ℝ) * Real.sqrt k) := by
            simp only [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (C_poly * Real.sqrt k) := by
            refine Real.exp_le_exp.mpr ?_
            dsimp [C_poly]
            nlinarith [hsqrt_ge1, show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d, hμ_pos]
    -- Finish!
    have hμ2k_to_arch :
        μ ^ (2 * k) ≤ Real.exp (C_poly * Real.sqrt k) *
          (((arch1Set d (2 * m' + 1) hd).ncard : ℝ) / 2) := by
      calc μ ^ (2 * k)
          ≤ (μ ^ 4 * (k : ℝ) ^ 2 * Real.exp (8 * Real.sqrt k)) * ((bCount d m' : ℝ) ^ 2) := hμ2k_le
        _ ≤ (μ ^ 4 * (k : ℝ) ^ 2 * Real.exp (8 * Real.sqrt k)) *
            ((4 * (d : ℝ) * (k : ℝ) ^ 3 * (2 * (k : ℝ)) ^ d) *
             ((arch1Set d (2 * m' + 1) hd).ncard : ℝ)) :=
            mul_le_mul_of_nonneg_left hb_to_arch (by positivity)
        _ = ((μ ^ 4 * (k : ℝ) ^ 2 * Real.exp (8 * Real.sqrt k)) *
             (8 * (d : ℝ) * (k : ℝ) ^ 3 * (2 * (k : ℝ)) ^ d)) *
            (((arch1Set d (2 * m' + 1) hd).ncard : ℝ) / 2) := by ring
        _ ≤ Real.exp (C_poly * Real.sqrt k) * (((arch1Set d (2 * m' + 1) hd).ncard : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hFactor_le (by positivity)
    have hμ2k_exp : μ ^ (2 * k) * Real.exp (-C_poly * Real.sqrt k) ≤
        ((arch1Set d (2 * m' + 1) hd).ncard : ℝ) / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hμ2k_to_arch (Real.exp_nonneg (-C_poly * Real.sqrt k))
      calc μ ^ (2 * k) * Real.exp (-C_poly * Real.sqrt k)
          ≤ Real.exp (C_poly * Real.sqrt k) * (((arch1Set d (2 * m' + 1) hd).ncard : ℝ) / 2) *
            Real.exp (-C_poly * Real.sqrt k) := hmul
        _ = (Real.exp (C_poly * Real.sqrt k) * Real.exp (-C_poly * Real.sqrt k)) *
            (((arch1Set d (2 * m' + 1) hd).ncard : ℝ) / 2) := by ring
        _ = ((arch1Set d (2 * m' + 1) hd).ncard : ℝ) / 2 := by
            rw [← Real.exp_add, show C_poly * Real.sqrt k + -C_poly * Real.sqrt k = 0 by ring,
              Real.exp_zero, one_mul]
    calc (count d m : ℝ) * μ ^ (2 * k) * Real.exp (-C_poly * Real.sqrt k)
        = (count d m : ℝ) * (μ ^ (2 * k) * Real.exp (-C_poly * Real.sqrt k)) := by ring
      _ ≤ (count d m : ℝ) * (((arch1Set d (2 * m' + 1) hd).ncard : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hμ2k_exp (Nat.cast_nonneg _)
      _ = ((count d m : ℝ) * ((arch1Set d (2 * m' + 1) hd).ncard : ℝ)) / 2 := by ring
      _ ≤ (2 * (count d (m + 2 * k) : ℝ)) / 2 := by linarith
      _ = (count d (m + 2 * k) : ℝ) := by ring

end PolygonsAndArches

end SAWProof

namespace SAWProof

open Filter Topology BigOperators
open OMA.S_saw_one_step_ratio_limit

/-! ## Part 5: Madras–Kesten Switching Cauchy–Schwarz, Almost-Monotonicity, and `O(n^{-1/3})` Ratio Bound -/

section RatioBound

/-- `n`-step SAWs with `i` occurrences of `U` and `j` occurrences of `V`. -/
def sawIJ (d n i j : ℕ) [NeZero d] : Set (Fin (n + 1) → Fin d → ℤ) :=
  {w ∈ saw d n | (tauUSet d w).ncard = i ∧ (tauVSet d w).ncard = j}

noncomputable def cIJ (d n i j : ℕ) [NeZero d] : ℕ := (sawIJ d n i j).ncard

lemma finite_sawIJ (d n i j : ℕ) [NeZero d] : (sawIJ d n i j).Finite :=
  (finite_saw d n).subset fun _ h => h.1

lemma sawIJ_disjoint {d n i₁ j₁ i₂ j₂ : ℕ} [NeZero d] (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (sawIJ d n i₁ j₁) (sawIJ d n i₂ j₂) := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  apply hne
  exact Prod.ext (hw₁.2.1.symm.trans hw₂.2.1) (hw₁.2.2.symm.trans hw₂.2.2)

/-- Helper for fiberwise pair counting: if every `w ∈ S` (`S.Finite`) has `(F w).Finite` and `(F w).ncard = k`,
    then `{p : α × β | p.1 ∈ S ∧ p.2 ∈ F p.1}` is finite of `ncard = k * S.ncard`. -/
lemma ncard_sigma_eq_mul {α β : Type*} {S : Set α} (hS : S.Finite)
    (F : α → Set β) (hF_fin : ∀ w ∈ S, (F w).Finite)
    (k : ℕ) (hF_card : ∀ w ∈ S, (F w).ncard = k) :
    ({p : α × β | p.1 ∈ S ∧ p.2 ∈ F p.1}).Finite ∧
    ({p : α × β | p.1 ∈ S ∧ p.2 ∈ F p.1}).ncard = k * S.ncard := by
  classical
  let Sf := hS.toFinset
  let Fib (w : α) : Set (α × β) := ({w} : Set α) ×ˢ F w
  have hFib_fin : ∀ w ∈ Sf, (Fib w).Finite := by
    intro w hw
    exact (Set.finite_singleton w).prod (hF_fin w ((Set.Finite.mem_toFinset hS).mp hw))
  have hFib_disj : ∀ w₁ ∈ Sf, ∀ w₂ ∈ Sf, w₁ ≠ w₂ → Disjoint (Fib w₁) (Fib w₂) := by
    intro w₁ _ w₂ _ hne
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    have h1 : p.1 = w₁ := Set.mem_singleton_iff.mp hp₁.1
    have h2 : p.1 = w₂ := Set.mem_singleton_iff.mp hp₂.1
    exact hne (h1.symm.trans h2)
  have hEq : {p : α × β | p.1 ∈ S ∧ p.2 ∈ F p.1} = ⋃ w ∈ (Sf : Set α), Fib w := by
    ext ⟨w, x⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, Sf, Set.Finite.mem_toFinset,
      Fib, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hw, hx⟩
      exact ⟨w, hw, rfl, hx⟩
    · rintro ⟨w', hw', rfl, hx⟩
      exact ⟨hw', hx⟩
  have hfin_tot : ({p : α × β | p.1 ∈ S ∧ p.2 ∈ F p.1}).Finite := by
    rw [hEq]
    exact Sf.finite_toSet.biUnion hFib_fin
  refine ⟨hfin_tot, ?_⟩
  rw [hEq, ncard_biUnion_finset_eq Sf Fib hFib_fin hFib_disj]
  have hcard_each : ∀ w ∈ Sf, (Fib w).ncard = k := by
    intro w hw
    have hwS : w ∈ S := (Set.Finite.mem_toFinset hS).mp hw
    dsimp only [Fib]
    rw [Set.ncard_prod, Set.ncard_singleton, one_mul, hF_card w hwS]
  rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul, Nat.mul_comm,
    ← Set.ncard_eq_toFinset_card S hS]

/-- **Exact Reversible Switching Double-Counting Identity**:
    `(i + 1) * cIJ d n (i + 1) j = (j + 1) * cIJ d (n + 2) i (j + 1)`. -/
lemma switching_cIJ_eq {d : ℕ} (hd : 3 ≤ d) [NeZero d] (n i j : ℕ) :
    (i + 1) * cIJ d n (i + 1) j = (j + 1) * cIJ d (n + 2) i (j + 1) := by
  classical
  let PairsU : Set ((Fin (n + 1) → Fin d → ℤ) × (Fin d → ℤ)) :=
    {p | p.1 ∈ sawIJ d n (i + 1) j ∧ p.2 ∈ tauUSet d p.1}
  let PairsV : Set ((Fin (n + 2 + 1) → Fin d → ℤ) × (Fin d → ℤ)) :=
    {q | q.1 ∈ sawIJ d (n + 2) i (j + 1) ∧ q.2 ∈ tauVSet d q.1}
  obtain ⟨hPU_fin, hPU_card⟩ := ncard_sigma_eq_mul (finite_sawIJ d n (i + 1) j)
    (fun w => tauUSet d w)
    (fun _ hw => (finite_and_ncard_tauSet_le hd (Or.inl rfl) hw.1).1)
    (i + 1) (fun _ hw => hw.2.1)
  obtain ⟨hPV_fin, hPV_card⟩ := ncard_sigma_eq_mul (finite_sawIJ d (n + 2) i (j + 1))
    (fun w' => tauVSet d w')
    (fun _ hw' => (finite_and_ncard_tauSet_le hd (Or.inr rfl) hw'.1).1)
    (j + 1) (fun _ hw' => hw'.2.2)
  let φUV : (Fin (n + 1) → Fin d → ℤ) × (Fin d → ℤ) →
      (Fin (n + 2 + 1) → Fin d → ℤ) × (Fin d → ℤ) :=
    fun p => (switchUV p.1 p.2, p.2)
  let φVU : (Fin (n + 2 + 1) → Fin d → ℤ) × (Fin d → ℤ) →
      (Fin (n + 1) → Fin d → ℤ) × (Fin d → ℤ) :=
    fun q => (switchVU q.1 q.2, q.2)
  have hUV_maps : Set.MapsTo φUV PairsU PairsV := by
    rintro ⟨w, x⟩ ⟨⟨hw, hU, hV⟩, hx⟩
    dsimp only [φUV] at hw hU hV hx ⊢
    obtain ⟨hw', htauU', htauV', hx_not_V, _⟩ := switchUV_spec hd hw hx
    have hV_fin := (finite_and_ncard_tauSet_le hd (Or.inr rfl) hw).1
    have hcardU' : (tauUSet d (switchUV w x)).ncard = i := by
      rw [htauU', Set.ncard_sdiff (Set.singleton_subset_iff.mpr hx) (Set.finite_singleton x),
        hU, Set.ncard_singleton, Nat.add_sub_cancel]
    have hcardV' : (tauVSet d (switchUV w x)).ncard = j + 1 := by
      rw [htauV', Set.ncard_insert_of_notMem hx_not_V hV_fin, hV]
    have hx_in_V' : x ∈ tauVSet d (switchUV w x) := by
      rw [htauV']; exact Set.mem_insert x _
    exact ⟨⟨hw', hcardU', hcardV'⟩, hx_in_V'⟩
  have hVU_maps : Set.MapsTo φVU PairsV PairsU := by
    rintro ⟨w', x⟩ ⟨⟨hw', hU', hV'⟩, hx'⟩
    dsimp only [φVU] at hw' hU' hV' hx' ⊢
    obtain ⟨hw, hx_U, hinv⟩ := switchVU_spec hd hw' hx'
    let w := switchVU w' x
    have hw_saw : w ∈ saw d n := hw
    have hx_in_U : x ∈ tauUSet d w := hx_U
    obtain ⟨_, htauU', htauV', hx_not_V, _⟩ := switchUV_spec hd hw_saw hx_in_U
    rw [hinv] at htauU' htauV'
    have hU_fin := (finite_and_ncard_tauSet_le hd (Or.inl rfl) hw_saw).1
    have hV_fin := (finite_and_ncard_tauSet_le hd (Or.inr rfl) hw_saw).1
    have hcardU : (tauUSet d w).ncard = i + 1 := by
      have h1 : (tauUSet d w').ncard = (tauUSet d w).ncard - 1 := by
        rw [htauU', Set.ncard_sdiff (Set.singleton_subset_iff.mpr hx_in_U) (Set.finite_singleton x),
          Set.ncard_singleton]
      have hpos : 1 ≤ (tauUSet d w).ncard := by
        have hsub : ({x} : Set _) ⊆ tauUSet d w := Set.singleton_subset_iff.mpr hx_in_U
        simpa using Set.ncard_le_ncard hsub hU_fin
      omega
    have hcardV : (tauVSet d w).ncard = j := by
      have h1 : (tauVSet d w').ncard = (tauVSet d w).ncard + 1 := by
        rw [htauV', Set.ncard_insert_of_notMem hx_not_V hV_fin]
      omega
    exact ⟨⟨hw_saw, hcardU, hcardV⟩, hx_in_U⟩
  have hUV_inj : Set.InjOn φUV PairsU := by
    rintro ⟨w₁, x₁⟩ ⟨⟨hw₁, _⟩, hx₁⟩ ⟨w₂, x₂⟩ ⟨⟨hw₂, _⟩, hx₂⟩ hEq
    dsimp only [φUV] at hw₁ hx₁ hw₂ hx₂ hEq
    have hx_eq : x₁ = x₂ := congrArg Prod.snd hEq
    subst hx_eq
    have hw'_eq : switchUV w₁ x₁ = switchUV w₂ x₁ := congrArg Prod.fst hEq
    have h1 := (switchUV_spec hd hw₁ hx₁).2.2.2.2
    have h2 := (switchUV_spec hd hw₂ hx₂).2.2.2.2
    have hw_eq : w₁ = w₂ := by rw [← h1, ← h2, hw'_eq]
    exact Prod.ext hw_eq rfl
  have hVU_inj : Set.InjOn φVU PairsV := by
    rintro ⟨w₁', x₁⟩ ⟨⟨hw₁', _⟩, hx₁'⟩ ⟨w₂', x₂⟩ ⟨⟨hw₂', _⟩, hx₂'⟩ hEq
    dsimp only [φVU] at hw₁' hx₁' hw₂' hx₂' hEq
    have hx_eq : x₁ = x₂ := congrArg Prod.snd hEq
    subst hx_eq
    have hw_eq : switchVU w₁' x₁ = switchVU w₂' x₁ := congrArg Prod.fst hEq
    have h1 := (switchVU_spec hd hw₁' hx₁').2.2
    have h2 := (switchVU_spec hd hw₂' hx₂').2.2
    have hw'_eq : w₁' = w₂' := by rw [← h1, ← h2, hw_eq]
    exact Prod.ext hw'_eq rfl
  have hle1 : PairsU.ncard ≤ PairsV.ncard :=
    Set.ncard_le_ncard_of_injOn φUV hUV_maps hUV_inj hPV_fin
  have hle2 : PairsV.ncard ≤ PairsU.ncard :=
    Set.ncard_le_ncard_of_injOn φVU hVU_maps hVU_inj hPU_fin
  have hEq_card : PairsU.ncard = PairsV.ncard := le_antisymm hle1 hle2
  rw [hPU_card, hPV_card] at hEq_card
  exact hEq_card

lemma cIJ_step1_real {d : ℕ} (hd : 3 ≤ d) [NeZero d] (n i j : ℕ) (hi : 1 ≤ i) :
    (cIJ d (n + 2) (i - 1) (j + 1) : ℝ) =
      (cIJ d n i j : ℝ) * ((i : ℝ) / ((j : ℝ) + 1)) := by
  have hnat := switching_cIJ_eq hd n (i - 1) j
  have hi_eq : i - 1 + 1 = i := by omega
  rw [hi_eq] at hnat
  have hreal : ((i : ℝ)) * (cIJ d n i j : ℝ) =
      ((j : ℝ) + 1) * (cIJ d (n + 2) (i - 1) (j + 1) : ℝ) := by
    exact_mod_cast hnat
  have hj_ne : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hj_ne]
  linarith

lemma cIJ_step2_real {d : ℕ} (hd : 3 ≤ d) [NeZero d] (n i j : ℕ) (hi : 2 ≤ i) :
    (cIJ d (n + 4) (i - 2) (j + 2) : ℝ) =
      (cIJ d n i j : ℝ) * (((i : ℝ) * ((i : ℝ) - 1)) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by
  have h1 := cIJ_step1_real hd (n + 2) (i - 1) (j + 1) (by omega)
  have h2 := cIJ_step1_real hd n i j (by omega)
  have hsub2 : i - 1 - 1 = i - 2 := by omega
  rw [show n + 2 + 2 = n + 4 by omega, hsub2, show j + 1 + 1 = j + 2 by omega] at h1
  rw [h1, h2]
  have hi_cast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hj_cast : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
  rw [hi_cast, hj_cast]
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hj1, hj2]

/-- Partition of `count d n` over `(i, j) ∈ range (n + 1) ×ˢ range (n + 1)`. -/
lemma sum_cIJ_eq_count {d : ℕ} (hd : 3 ≤ d) [NeZero d] (n : ℕ) :
    ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), cIJ d n p.1 p.2 = count d n := by
  classical
  let Grid := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  have hEq : saw d n = ⋃ p ∈ (Grid : Set (ℕ × ℕ)), sawIJ d n p.1 p.2 := by
    ext w
    simp only [Set.mem_iUnion, Finset.mem_coe, Grid, Finset.mem_product, Finset.mem_range,
      sawIJ, Set.mem_ofPred_eq]
    constructor
    · intro hw
      have hU : (tauUSet d w).ncard ≤ n := (finite_and_ncard_tauSet_le hd (Or.inl rfl) hw).2
      have hV : (tauVSet d w).ncard ≤ n := (finite_and_ncard_tauSet_le hd (Or.inr rfl) hw).2
      exact ⟨((tauUSet d w).ncard, (tauVSet d w).ncard), ⟨by omega, by omega⟩, hw, rfl, rfl⟩
    · rintro ⟨_, _, hw, _, _⟩
      exact hw
  unfold count cIJ
  rw [hEq, ncard_biUnion_finset_eq Grid (fun p => sawIJ d n p.1 p.2)
    (fun p _ => finite_sawIJ d n p.1 p.2)
    (fun p₁ _ p₂ _ hne => sawIJ_disjoint hne)]

/-- Exact expression for `c_{n+2}(|τ_V| ≥ 1)` in terms of `cIJ d n`. -/
lemma count_add_two_posV_eq_sum {d : ℕ} (hd : 3 ≤ d) [NeZero d] (n : ℕ) :
    (({w' ∈ saw d (n + 2) | 1 ≤ (tauVSet d w').ncard}).ncard : ℝ) =
      ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        (cIJ d n p.1 p.2 : ℝ) * ((p.1 : ℝ) / ((p.2 : ℝ) + 1)) := by
  classical
  let PosGrid := Finset.Icc 1 n ×ˢ Finset.range (n + 1)
  have hPos_eq : {w' ∈ saw d (n + 2) | 1 ≤ (tauVSet d w').ncard} =
      ⋃ p ∈ (PosGrid : Set (ℕ × ℕ)), sawIJ d (n + 2) (p.1 - 1) (p.2 + 1) := by
    ext w'
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, PosGrid, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_range, sawIJ]
    constructor
    · rintro ⟨hw', hV1⟩
      have hne : (tauVSet d w').Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨x, hx'⟩ := hne
      obtain ⟨hw, hx_U, hinv⟩ := switchVU_spec hd hw' hx'
      let w := switchVU w' x
      have hw_saw : w ∈ saw d n := hw
      have hx_in_U : x ∈ tauUSet d w := hx_U
      obtain ⟨_, htauU', htauV', hx_not_V, _⟩ := switchUV_spec hd hw_saw hx_in_U
      rw [hinv] at htauU' htauV'
      obtain ⟨hU_fin, hU_le⟩ := finite_and_ncard_tauSet_le hd (Or.inl rfl) hw_saw
      obtain ⟨hV_fin, hV_le⟩ := finite_and_ncard_tauSet_le hd (Or.inr rfl) hw_saw
      change (tauUSet d w).ncard ≤ n at hU_le
      change (tauVSet d w).ncard ≤ n at hV_le
      have hU_pos : 1 ≤ (tauUSet d w).ncard := by
        have hsub : ({x} : Set _) ⊆ tauUSet d w := Set.singleton_subset_iff.mpr hx_in_U
        simpa using Set.ncard_le_ncard hsub hU_fin
      have hU'_eq : (tauUSet d w').ncard = (tauUSet d w).ncard - 1 := by
        rw [htauU', Set.ncard_sdiff (Set.singleton_subset_iff.mpr hx_in_U) (Set.finite_singleton x),
          Set.ncard_singleton]
      have hV'_eq : (tauVSet d w').ncard = (tauVSet d w).ncard + 1 := by
        rw [htauV', Set.ncard_insert_of_notMem hx_not_V hV_fin]
      exact ⟨((tauUSet d w).ncard, (tauVSet d w).ncard), ⟨⟨hU_pos, hU_le⟩, by omega⟩,
        hw', hU'_eq, hV'_eq⟩
    · rintro ⟨p, _, hw', _, hV'⟩
      exact ⟨hw', by omega⟩
  have hdisj : ∀ p₁ ∈ PosGrid, ∀ p₂ ∈ PosGrid, p₁ ≠ p₂ →
      Disjoint (sawIJ d (n + 2) (p₁.1 - 1) (p₁.2 + 1))
               (sawIJ d (n + 2) (p₂.1 - 1) (p₂.2 + 1)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    have h1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp₁).1).1
    have h2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp₂).1).1
    refine sawIJ_disjoint fun hEq => hne ?_
    have ha : p₁.1 - 1 = p₂.1 - 1 := congrArg Prod.fst hEq
    have hb : p₁.2 + 1 = p₂.2 + 1 := congrArg Prod.snd hEq
    exact Prod.ext (by omega) (by omega)
  have hcard_nat : ({w' ∈ saw d (n + 2) | 1 ≤ (tauVSet d w').ncard}).ncard =
      ∑ p ∈ PosGrid, cIJ d (n + 2) (p.1 - 1) (p.2 + 1) := by
    rw [hPos_eq, ncard_biUnion_finset_eq PosGrid
      (fun p => sawIJ d (n + 2) (p.1 - 1) (p.2 + 1))
      (fun p _ => finite_sawIJ d (n + 2) (p.1 - 1) (p.2 + 1)) hdisj]
    rfl
  rw [hcard_nat]
  push_cast
  have hterm : ∀ p ∈ PosGrid,
      (cIJ d (n + 2) (p.1 - 1) (p.2 + 1) : ℝ) =
        (cIJ d n p.1 p.2 : ℝ) * ((p.1 : ℝ) / ((p.2 : ℝ) + 1)) := by
    intro p hp
    exact cIJ_step1_real hd n p.1 p.2 (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_subset ?_ ?_
  · intro p hp
    simp only [PosGrid, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp ⊢
    omega
  · intro p hp hnot
    simp only [PosGrid, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp hnot
    have hp0 : p.1 = 0 := by omega
    simp [hp0]

/-- Lower bound on `count d (n + 4)` in terms of `cIJ d n`. -/
lemma count_add_four_ge_sum {d : ℕ} (hd : 3 ≤ d) [NeZero d] (n : ℕ) :
    ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
      (cIJ d n p.1 p.2 : ℝ) *
        (((p.1 : ℝ) * ((p.1 : ℝ) - 1)) / (((p.2 : ℝ) + 1) * ((p.2 : ℝ) + 2))) ≤
      (count d (n + 4) : ℝ) := by
  classical
  let Grid2 := Finset.Icc 2 n ×ˢ Finset.range (n + 1)
  have hdisj : ∀ p₁ ∈ Grid2, ∀ p₂ ∈ Grid2, p₁ ≠ p₂ →
      Disjoint (sawIJ d (n + 4) (p₁.1 - 2) (p₁.2 + 2))
               (sawIJ d (n + 4) (p₂.1 - 2) (p₂.2 + 2)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    have h1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp₁).1).1
    have h2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp₂).1).1
    refine sawIJ_disjoint fun hEq => hne ?_
    have ha : p₁.1 - 2 = p₂.1 - 2 := congrArg Prod.fst hEq
    have hb : p₁.2 + 2 = p₂.2 + 2 := congrArg Prod.snd hEq
    exact Prod.ext (by omega) (by omega)
  have hunion_sub : (⋃ p ∈ (Grid2 : Set (ℕ × ℕ)), sawIJ d (n + 4) (p.1 - 2) (p.2 + 2)) ⊆
      saw d (n + 4) := by
    intro w'' hw''
    rcases Set.mem_iUnion₂.mp hw'' with ⟨_, _, h⟩
    exact h.1
  have hle_nat : ∑ p ∈ Grid2, cIJ d (n + 4) (p.1 - 2) (p.2 + 2) ≤ count d (n + 4) := by
    unfold count cIJ
    rw [← ncard_biUnion_finset_eq Grid2
      (fun p => sawIJ d (n + 4) (p.1 - 2) (p.2 + 2))
      (fun p _ => finite_sawIJ d (n + 4) (p.1 - 2) (p.2 + 2)) hdisj]
    exact Set.ncard_le_ncard hunion_sub (finite_saw d (n + 4))
  have hle_real : ∑ p ∈ Grid2, (cIJ d (n + 4) (p.1 - 2) (p.2 + 2) : ℝ) ≤
      (count d (n + 4) : ℝ) := by exact_mod_cast hle_nat
  have hterm : ∀ p ∈ Grid2,
      (cIJ d (n + 4) (p.1 - 2) (p.2 + 2) : ℝ) =
        (cIJ d n p.1 p.2 : ℝ) *
          (((p.1 : ℝ) * ((p.1 : ℝ) - 1)) / (((p.2 : ℝ) + 1) * ((p.2 : ℝ) + 2))) := by
    intro p hp
    exact cIJ_step2_real hd n p.1 p.2 (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1
  rw [Finset.sum_congr rfl hterm] at hle_real
  have hEq_sum : ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
      (cIJ d n p.1 p.2 : ℝ) *
        (((p.1 : ℝ) * ((p.1 : ℝ) - 1)) / (((p.2 : ℝ) + 1) * ((p.2 : ℝ) + 2))) =
      ∑ p ∈ Grid2,
      (cIJ d n p.1 p.2 : ℝ) *
        (((p.1 : ℝ) * ((p.1 : ℝ) - 1)) / (((p.2 : ℝ) + 1) * ((p.2 : ℝ) + 2))) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      simp only [Grid2, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp ⊢
      omega
    · intro p hp hnot
      simp only [Grid2, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp hnot
      have hp01 : p.1 = 0 ∨ p.1 = 1 := by omega
      rcases hp01 with h0 | h1
      · simp [h0]
      · simp [h1]
  rwa [hEq_sum]

/-- Elementary polynomial-vs-geometric decay bound: for `0 < ρ < μ`, there exists `K > 0`
    such that `((n : ℝ) ^ 2) * (ρ / μ) ^ n ≤ K / ((n : ℝ) + 1)` for ALL `n ≥ 1`! -/
lemma sq_mul_geom_le_inv_succ {ρ μ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < μ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      ((n : ℝ) ^ 2) * (ρ / μ) ^ n ≤ K / ((n : ℝ) + 1) := by
  have hμ_pos : 0 < μ := lt_trans hρ_pos hρ_lt
  have hq_gt1 : 1 < μ / ρ := (one_lt_div hρ_pos).mpr hρ_lt
  let α : ℝ := Real.log (μ / ρ)
  have hα_pos : 0 < α := Real.log_pos hq_gt1
  refine ⟨2 * (3 / α) ^ 3, by positivity, fun n hn => ?_⟩
  let y : ℝ := (α / 3) * (n : ℝ)
  have hy_nn : 0 ≤ y := by positivity
  have hy_exp : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hy3 : y ^ 3 ≤ (μ / ρ) ^ n := by
    calc y ^ 3 ≤ (Real.exp y) ^ 3 := pow_le_pow_left₀ hy_nn hy_exp 3
      _ = Real.exp ((n : ℕ) * α) := by rw [← Real.exp_nat_mul]; dsimp [y]; ring_nf
      _ = (Real.exp α) ^ n := Real.exp_nat_mul α n
      _ = (μ / ρ) ^ n := by rw [Real.exp_log (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hy3 (show 0 ≤ (ρ / μ) ^ n by positivity)
  have hcancel : (μ / ρ) ^ n * (ρ / μ) ^ n = 1 := by
    rw [← mul_pow]
    have : (μ / ρ) * (ρ / μ) = 1 := by field_simp [ne_of_gt hρ_pos, ne_of_gt hμ_pos]
    rw [this, one_pow]
  rw [hcancel] at hmul
  -- `hmul : ((α / 3) * n) ^ 3 * (ρ / μ) ^ n ≤ 1`!
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hstep1 : ((n : ℝ) ^ 2) * (ρ / μ) ^ n ≤ ((3 / α) ^ 3) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have hα_ne : α ≠ 0 := ne_of_gt hα_pos
    have h1 : (n : ℝ) ^ 2 * (ρ / μ) ^ n * (n : ℝ) =
        ((3 / α) ^ 3) * (y ^ 3 * (ρ / μ) ^ n) := by
      dsimp [y]; field_simp [hα_ne]
    rw [h1]
    calc ((3 / α) ^ 3) * (y ^ 3 * (ρ / μ) ^ n)
        ≤ ((3 / α) ^ 3) * 1 := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (3 / α) ^ 3 := mul_one _
  calc ((n : ℝ) ^ 2) * (ρ / μ) ^ n
      ≤ ((3 / α) ^ 3) / (n : ℝ) := hstep1
    _ = (2 * (3 / α) ^ 3) / (2 * (n : ℝ)) := by field_simp [ne_of_gt hn_pos]
    _ ≤ (2 * (3 / α) ^ 3) / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hn1_le

/-- **Madras (1999) Proposition 4.1 & Almost-Monotonicity of `r_m := c_{m+2} / c_m`**:
    For `d ≥ 3`, there exist `C₀ > 0` and `N₀ ≥ 1` such that for all `m ≥ N₀`,
    `r m - C₀ / ((m : ℝ) + 1) ≤ r (m + 2)`! -/
lemma ratio_almost_monotone {d : ℕ} (hd : 3 ≤ d) [NeZero d] {μ : ℝ}
    (hμ : Tendsto (fun n : ℕ => (count d n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ m : ℕ, N₀ ≤ m →
      (count d (m + 2) : ℝ) / (count d m : ℝ) - C₀ / ((m : ℝ) + 1) ≤
        (count d (m + 4) : ℝ) / (count d (m + 2) : ℝ) := by
  have hd2 : 2 ≤ d := by omega
  have hμ2 : 2 ≤ μ := two_le_mu hd2 hμ
  have hμ_pos : 0 < μ := by linarith
  obtain ⟨ε, hε_pos, ρ, hρ_pos, hρ_lt, hpat⟩ := kesten_pattern_theorem_tauV hd hμ
  obtain ⟨N_pat, hN_pat⟩ := eventually_atTop.mp hpat
  obtain ⟨K_geom, hK_pos, hK_bound⟩ := sq_mul_geom_le_inv_succ hρ_pos hρ_lt
  let Γ₀ : ℝ := 3 * K_geom + 6 / (ε ^ 3) + (2 * ρ ^ 2 * (count d 2 : ℝ)) * K_geom
  have hΓ₀_pos : 0 < Γ₀ := by positivity
  refine ⟨2 * Γ₀, by positivity, max N_pat 1, le_max_right _ _, fun n hn => ?_⟩
  have hn_pat : N_pat ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hcn_pos : (0 : ℝ) < (count d n : ℝ) :=
    lt_of_lt_of_le (pow_pos hμ_pos n) (mu_pow_le_count hd2 hμ n)
  have hcn2_pos : (0 : ℝ) < (count d (n + 2) : ℝ) :=
    lt_of_lt_of_le (pow_pos hμ_pos (n + 2)) (mu_pow_le_count hd2 hμ (n + 2))
  let Grid := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  let S0 : Set (Fin (n + 2 + 1) → Fin d → ℤ) :=
    {w' ∈ saw d (n + 2) | (tauVSet d w').ncard = 0}
  let S1 : Set (Fin (n + 2 + 1) → Fin d → ℤ) :=
    {w' ∈ saw d (n + 2) | 1 ≤ (tauVSet d w').ncard}
  let c1 : ℝ := (S1.ncard : ℝ)
  let c0 : ℝ := (S0.ncard : ℝ)
  -- Step 1: `(count d (n + 2) : ℝ) = c0 + c1` and `c0 ≤ ρ ^ (n + 2)`!
  have hcn2_split : (count d (n + 2) : ℝ) = c0 + c1 := by
    have hdisj : Disjoint S0 S1 := by
      rw [Set.disjoint_left]
      intro w' h0 h1
      have h0' : (tauVSet d w').ncard = 0 := h0.2
      have h1' : 1 ≤ (tauVSet d w').ncard := h1.2
      omega
    have hun : saw d (n + 2) = S0 ∪ S1 := by
      ext w'
      simp only [S0, S1, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro hw'
        by_cases h : (tauVSet d w').ncard = 0
        · exact Or.inl ⟨hw', h⟩
        · exact Or.inr ⟨hw', by omega⟩
      · rintro (h0 | h1)
        · exact h0.1
        · exact h1.1
    have hnat : count d (n + 2) = S0.ncard + S1.ncard := by
      change (saw d (n + 2)).ncard = S0.ncard + S1.ncard
      rw [hun, Set.ncard_union_eq hdisj
        ((finite_saw d (n + 2)).subset fun _ h => h.1)
        ((finite_saw d (n + 2)).subset fun _ h => h.1)]
    dsimp only [c0, c1]
    exact_mod_cast hnat
  have hc0_le : c0 ≤ ρ ^ (n + 2) := by
    have hsub : S0 ⊆
        {w' ∈ saw d (n + 2) | ((tauVSet d w').ncard : ℝ) < ε * ((n + 2 : ℕ) : ℝ)} := by
      intro w' ⟨hw', h0⟩
      refine ⟨hw', ?_⟩
      rw [h0]; push_cast; positivity
    have hle_nat := Set.ncard_le_ncard hsub
      ((finite_saw d (n + 2)).subset fun _ h => h.1)
    have hle_real : c0 ≤
        (({w' ∈ saw d (n + 2) | ((tauVSet d w').ncard : ℝ) < ε * ((n + 2 : ℕ) : ℝ)}).ncard : ℝ) := by
      dsimp only [c0]
      exact_mod_cast hle_nat
    exact le_trans hle_real (hN_pat (n + 2) (by omega))
  -- Step 2: Cauchy–Schwarz on `c1`!
  have hc1_cs : (c1 / (count d n : ℝ)) ^ 2 ≤
      (1 / (count d n : ℝ)) *
        ∑ p ∈ Grid, (cIJ d n p.1 p.2 : ℝ) * (((p.1 : ℝ) ^ 2) / (((p.2 : ℝ) + 1) ^ 2)) := by
    let u (p : ℕ × ℕ) : ℝ := Real.sqrt (cIJ d n p.1 p.2 : ℝ)
    let v (p : ℕ × ℕ) : ℝ := Real.sqrt (cIJ d n p.1 p.2 : ℝ) * ((p.1 : ℝ) / ((p.2 : ℝ) + 1))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Grid u v
    have huv : ∑ p ∈ Grid, u p * v p = c1 := by
      dsimp only [c1, S1]
      rw [count_add_two_posV_eq_sum hd n]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [u, v]
      rw [← mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hu2 : ∑ p ∈ Grid, (u p) ^ 2 = (count d n : ℝ) := by
      have h1 : ∀ p ∈ Grid, (u p) ^ 2 = (cIJ d n p.1 p.2 : ℝ) :=
        fun p _ => Real.sq_sqrt (Nat.cast_nonneg _)
      rw [Finset.sum_congr rfl h1]
      exact_mod_cast sum_cIJ_eq_count hd n
    have hv2 : ∑ p ∈ Grid, (v p) ^ 2 =
        ∑ p ∈ Grid, (cIJ d n p.1 p.2 : ℝ) * (((p.1 : ℝ) ^ 2) / (((p.2 : ℝ) + 1) ^ 2)) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [v]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_pow]
    rw [huv, hu2, hv2] at hcs
    have hdiv := div_le_div_of_nonneg_right hcs (sq_nonneg (count d n : ℝ))
    rw [← div_pow] at hdiv
    refine le_trans hdiv (le_of_eq ?_)
    field_simp [ne_of_gt hcn_pos]
  -- Step 3: Subtract from `(count d (n + 4) : ℝ) / (count d n : ℝ)`!
  have hdiff_c1 : (c1 / (count d n : ℝ)) ^ 2 - (count d (n + 4) : ℝ) / (count d n : ℝ) ≤
      (1 / (count d n : ℝ)) *
        ∑ p ∈ Grid, (cIJ d n p.1 p.2 : ℝ) *
          (((p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.1 : ℝ)) /
           ((((p.2 : ℝ) + 1) ^ 2) * ((p.2 : ℝ) + 2))) := by
    have hc4 := div_le_div_of_nonneg_right (count_add_four_ge_sum hd n) (le_of_lt hcn_pos)
    have h1 : (c1 / (count d n : ℝ)) ^ 2 - (count d (n + 4) : ℝ) / (count d n : ℝ) ≤
        (1 / (count d n : ℝ)) *
          (∑ p ∈ Grid, (cIJ d n p.1 p.2 : ℝ) * (((p.1 : ℝ) ^ 2) / (((p.2 : ℝ) + 1) ^ 2)) -
           ∑ p ∈ Grid, (cIJ d n p.1 p.2 : ℝ) *
             (((p.1 : ℝ) * ((p.1 : ℝ) - 1)) / (((p.2 : ℝ) + 1) * ((p.2 : ℝ) + 2)))) := by
      have hrw : (∑ p ∈ Grid, (cIJ d n p.1 p.2 : ℝ) *
            (((p.1 : ℝ) * ((p.1 : ℝ) - 1)) / (((p.2 : ℝ) + 1) * ((p.2 : ℝ) + 2)))) /
            (count d n : ℝ) =
          (1 / (count d n : ℝ)) *
            ∑ p ∈ Grid, (cIJ d n p.1 p.2 : ℝ) *
              (((p.1 : ℝ) * ((p.1 : ℝ) - 1)) / (((p.2 : ℝ) + 1) * ((p.2 : ℝ) + 2))) := by
        ring
      rw [hrw] at hc4
      linarith
    refine le_trans h1 (le_of_eq ?_)
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hj1 : (p.2 : ℝ) + 1 ≠ 0 := by positivity
    have hj2 : (p.2 : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hj1, hj2]
    ring
  -- Step 4: Bound the sum over `Grid` by splitting on `(p.2 : ℝ) < ε * (n : ℝ)`!
  have hGrid_bound : (1 / (count d n : ℝ)) *
        ∑ p ∈ Grid, (cIJ d n p.1 p.2 : ℝ) *
          (((p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.1 : ℝ)) /
           ((((p.2 : ℝ) + 1) ^ 2) * ((p.2 : ℝ) + 2))) ≤
      (3 * K_geom + 6 / (ε ^ 3)) / ((n : ℝ) + 1) := by
    let Low := Grid.filter fun p : ℕ × ℕ => (p.2 : ℝ) < ε * (n : ℝ)
    let High := Grid.filter fun p : ℕ × ℕ => ¬ ((p.2 : ℝ) < ε * (n : ℝ))
    have hnum_le : ∀ p ∈ Grid,
        (p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.1 : ℝ) ≤ 3 * ((n : ℝ) ^ 2) := by
      intro p hp
      simp only [Grid, Finset.mem_product, Finset.mem_range] at hp
      have hi : (p.1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      have hj : (p.2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      have hi_nn : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
      have hj_nn : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsplit_sum :
        ∑ p ∈ Grid, (cIJ d n p.1 p.2 : ℝ) *
          (((p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.1 : ℝ)) /
           ((((p.2 : ℝ) + 1) ^ 2) * ((p.2 : ℝ) + 2))) =
        (∑ p ∈ Low, (cIJ d n p.1 p.2 : ℝ) *
          (((p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.1 : ℝ)) /
           ((((p.2 : ℝ) + 1) ^ 2) * ((p.2 : ℝ) + 2)))) +
        (∑ p ∈ High, (cIJ d n p.1 p.2 : ℝ) *
          (((p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.1 : ℝ)) /
           ((((p.2 : ℝ) + 1) ^ 2) * ((p.2 : ℝ) + 2)))) :=
      (Finset.sum_filter_add_sum_filter_not Grid _ _).symm
    -- Piece A (`Low`):
    have hLow_le : (1 / (count d n : ℝ)) *
        (∑ p ∈ Low, (cIJ d n p.1 p.2 : ℝ) *
          (((p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.1 : ℝ)) /
           ((((p.2 : ℝ) + 1) ^ 2) * ((p.2 : ℝ) + 2)))) ≤
        (3 * K_geom) / ((n : ℝ) + 1) := by
      have hLow_sum_cIJ : ∑ p ∈ Low, (cIJ d n p.1 p.2 : ℝ) ≤ ρ ^ n := by
        have hunion_low : (⋃ p ∈ (Low : Set (ℕ × ℕ)), sawIJ d n p.1 p.2) ⊆
            {w ∈ saw d n | ((tauVSet d w).ncard : ℝ) < ε * (n : ℝ)} := by
          intro w hw
          rcases Set.mem_iUnion₂.mp hw with ⟨p, hp, hwIJ⟩
          have hp_lt := (Finset.mem_filter.mp hp).2
          refine ⟨hwIJ.1, ?_⟩
          rwa [hwIJ.2.2]
        have hnat : ∑ p ∈ Low, cIJ d n p.1 p.2 ≤
            ({w ∈ saw d n | ((tauVSet d w).ncard : ℝ) < ε * (n : ℝ)}).ncard := by
          unfold cIJ
          rw [← ncard_biUnion_finset_eq Low (fun p => sawIJ d n p.1 p.2)
            (fun p _ => finite_sawIJ d n p.1 p.2)
            (fun p₁ _ p₂ _ hne => sawIJ_disjoint hne)]
          exact Set.ncard_le_ncard hunion_low
            ((finite_saw d n).subset fun _ h => h.1)
        exact le_trans (by exact_mod_cast hnat) (hN_pat n hn_pat)
      have hterm_low : ∀ p ∈ Low,
          (cIJ d n p.1 p.2 : ℝ) *
            (((p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.1 : ℝ)) /
             ((((p.2 : ℝ) + 1) ^ 2) * ((p.2 : ℝ) + 2))) ≤
          (cIJ d n p.1 p.2 : ℝ) * (3 * ((n : ℝ) ^ 2)) := by
        intro p hp
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hden_ge1 : (1 : ℝ) ≤ (((p.2 : ℝ) + 1) ^ 2) * ((p.2 : ℝ) + 2) := by
          have hj_nn : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
          nlinarith
        calc ((p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.1 : ℝ)) /
              ((((p.2 : ℝ) + 1) ^ 2) * ((p.2 : ℝ) + 2))
            ≤ ((p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.1 : ℝ)) / 1 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge1
          _ = (p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.1 : ℝ) := div_one _
          _ ≤ 3 * ((n : ℝ) ^ 2) := hnum_le p (Finset.mem_of_mem_filter p hp)
      have hsum_le1 : ∑ p ∈ Low, (cIJ d n p.1 p.2 : ℝ) *
            (((p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.1 : ℝ)) /
             ((((p.2 : ℝ) + 1) ^ 2) * ((p.2 : ℝ) + 2))) ≤
          (3 * ((n : ℝ) ^ 2)) * (ρ ^ n) := by
        calc ∑ p ∈ Low, (cIJ d n p.1 p.2 : ℝ) *
              (((p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.1 : ℝ)) /
               ((((p.2 : ℝ) + 1) ^ 2) * ((p.2 : ℝ) + 2)))
            ≤ ∑ p ∈ Low, (cIJ d n p.1 p.2 : ℝ) * (3 * ((n : ℝ) ^ 2)) :=
              Finset.sum_le_sum hterm_low
          _ = (∑ p ∈ Low, (cIJ d n p.1 p.2 : ℝ)) * (3 * ((n : ℝ) ^ 2)) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (ρ ^ n) * (3 * ((n : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hLow_sum_cIJ (by positivity)
          _ = (3 * ((n : ℝ) ^ 2)) * (ρ ^ n) := mul_comm _ _
      have hcn_ge : μ ^ n ≤ (count d n : ℝ) := mu_pow_le_count hd2 hμ n
      calc (1 / (count d n : ℝ)) *
            (∑ p ∈ Low, (cIJ d n p.1 p.2 : ℝ) *
              (((p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.1 : ℝ)) /
               ((((p.2 : ℝ) + 1) ^ 2) * ((p.2 : ℝ) + 2))))
          ≤ (1 / (μ ^ n)) * ((3 * ((n : ℝ) ^ 2)) * (ρ ^ n)) := by
            refine mul_le_mul (one_div_le_one_div_of_le (pow_pos hμ_pos n) hcn_ge)
              hsum_le1 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 3 * (((n : ℝ) ^ 2) * (ρ / μ) ^ n) := by
            rw [div_pow]; field_simp [ne_of_gt (pow_pos hμ_pos n)]
        _ ≤ 3 * (K_geom / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (hK_bound n hn1) (by norm_num)
        _ = (3 * K_geom) / ((n : ℝ) + 1) := by ring
    -- Piece B (`High`):
    have hHigh_le : (1 / (count d n : ℝ)) *
        (∑ p ∈ High, (cIJ d n p.1 p.2 : ℝ) *
          (((p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.1 : ℝ)) /
           ((((p.2 : ℝ) + 1) ^ 2) * ((p.2 : ℝ) + 2)))) ≤
        (6 / (ε ^ 3)) / ((n : ℝ) + 1) := by
      have hterm_high : ∀ p ∈ High,
          (cIJ d n p.1 p.2 : ℝ) *
            (((p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.1 : ℝ)) /
             ((((p.2 : ℝ) + 1) ^ 2) * ((p.2 : ℝ) + 2))) ≤
          (cIJ d n p.1 p.2 : ℝ) * ((6 / (ε ^ 3)) / ((n : ℝ) + 1)) := by
        intro p hp
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hge : ε * (n : ℝ) ≤ (p.2 : ℝ) := not_lt.mp (Finset.mem_filter.mp hp).2
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
        have h1 : ε * (n : ℝ) ≤ (p.2 : ℝ) + 1 := by linarith
        have h2 : ε * (((n : ℝ) + 1) / 2) ≤ (p.2 : ℝ) + 2 := by
          have : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) := by linarith
          have := mul_le_mul_of_nonneg_left this (le_of_lt hε_pos)
          linarith
        have hden : (ε ^ 3 / 2) * ((n : ℝ) ^ 2) * ((n : ℝ) + 1) ≤
            (((p.2 : ℝ) + 1) ^ 2) * ((p.2 : ℝ) + 2) := by
          have hsq : (ε * (n : ℝ)) ^ 2 ≤ ((p.2 : ℝ) + 1) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          calc (ε ^ 3 / 2) * ((n : ℝ) ^ 2) * ((n : ℝ) + 1)
              = ((ε * (n : ℝ)) ^ 2) * (ε * (((n : ℝ) + 1) / 2)) := by ring
            _ ≤ (((p.2 : ℝ) + 1) ^ 2) * ((p.2 : ℝ) + 2) :=
                mul_le_mul hsq h2 (by positivity) (by positivity)
        calc ((p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.1 : ℝ)) /
              ((((p.2 : ℝ) + 1) ^ 2) * ((p.2 : ℝ) + 2))
            ≤ (3 * ((n : ℝ) ^ 2)) / (((p.2 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 2)) :=
              div_le_div_of_nonneg_right (hnum_le p (Finset.mem_of_mem_filter p hp)) (by positivity)
          _ ≤ (3 * ((n : ℝ) ^ 2)) / ((ε ^ 3 / 2) * ((n : ℝ) ^ 2) * ((n : ℝ) + 1)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = (6 / (ε ^ 3)) / ((n : ℝ) + 1) := by
              have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
              have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
              have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hε_ne, hn_ne, hn1_ne]; ring
      have hHigh_sum_cIJ : ∑ p ∈ High, (cIJ d n p.1 p.2 : ℝ) ≤ (count d n : ℝ) := by
        calc ∑ p ∈ High, (cIJ d n p.1 p.2 : ℝ)
            ≤ ∑ p ∈ Grid, (cIJ d n p.1 p.2 : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => Nat.cast_nonneg _
          _ = (count d n : ℝ) := by exact_mod_cast sum_cIJ_eq_count hd n
      calc (1 / (count d n : ℝ)) *
            (∑ p ∈ High, (cIJ d n p.1 p.2 : ℝ) *
              (((p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.1 : ℝ)) /
               ((((p.2 : ℝ) + 1) ^ 2) * ((p.2 : ℝ) + 2))))
          ≤ (1 / (count d n : ℝ)) *
            (∑ p ∈ High, (cIJ d n p.1 p.2 : ℝ) * ((6 / (ε ^ 3)) / ((n : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_high) (by positivity)
        _ = ((1 / (count d n : ℝ)) * (∑ p ∈ High, (cIJ d n p.1 p.2 : ℝ))) *
            ((6 / (ε ^ 3)) / ((n : ℝ) + 1)) := by rw [← Finset.sum_mul]; ring
        _ ≤ 1 * ((6 / (ε ^ 3)) / ((n : ℝ) + 1)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [one_div_mul_eq_div, div_le_one hcn_pos]
            exact hHigh_sum_cIJ
        _ = (6 / (ε ^ 3)) / ((n : ℝ) + 1) := one_mul _
    rw [hsplit_sum, mul_add]
    calc (1 / (count d n : ℝ)) * _ + (1 / (count d n : ℝ)) * _
        ≤ (3 * K_geom) / ((n : ℝ) + 1) + (6 / (ε ^ 3)) / ((n : ℝ) + 1) :=
          add_le_add hLow_le hHigh_le
      _ = (3 * K_geom + 6 / (ε ^ 3)) / ((n : ℝ) + 1) := by ring
  -- Step 5: Bound `((count d (n + 2) : ℝ) / count d n)^2 - (c1 / count d n)^2`!
  have hsq_gap : ((count d (n + 2) : ℝ) / (count d n : ℝ)) ^ 2 -
      (c1 / (count d n : ℝ)) ^ 2 ≤
      ((2 * ρ ^ 2 * (count d 2 : ℝ)) * K_geom) / ((n : ℝ) + 1) := by
    have hc1_le : c1 ≤ (count d (n + 2) : ℝ) := by
      have : (0 : ℝ) ≤ c0 := Nat.cast_nonneg _
      linarith
    have hcn2_ub : (count d (n + 2) : ℝ) ≤ (count d n : ℝ) * (count d 2 : ℝ) := by
      exact_mod_cast count_submult d n 2
    have hsum_ratio : ((count d (n + 2) : ℝ) + c1) / (count d n : ℝ) ≤ 2 * (count d 2 : ℝ) := by
      rw [div_le_iff₀ hcn_pos]
      linarith
    have hdiff_ratio : ((count d (n + 2) : ℝ) - c1) / (count d n : ℝ) ≤
        (ρ ^ 2) * (ρ / μ) ^ n := by
      have hsub_c0 : (count d (n + 2) : ℝ) - c1 = c0 := by linarith
      rw [hsub_c0]
      calc c0 / (count d n : ℝ)
          ≤ (ρ ^ (n + 2)) / (μ ^ n) :=
            div_le_div₀ (by positivity) hc0_le (pow_pos hμ_pos n) (mu_pow_le_count hd2 hμ n)
        _ = (ρ ^ 2) * (ρ / μ) ^ n := by
            rw [pow_add, div_pow]
            field_simp [ne_of_gt (pow_pos hμ_pos n)]
    have hn_sq_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      nlinarith
    have hgeom1 : (ρ / μ) ^ n ≤ K_geom / ((n : ℝ) + 1) := by
      calc (ρ / μ) ^ n = 1 * (ρ / μ) ^ n := (one_mul _).symm
        _ ≤ ((n : ℝ) ^ 2) * (ρ / μ) ^ n :=
            mul_le_mul_of_nonneg_right hn_sq_ge1 (by positivity)
        _ ≤ K_geom / ((n : ℝ) + 1) := hK_bound n hn1
    calc ((count d (n + 2) : ℝ) / (count d n : ℝ)) ^ 2 - (c1 / (count d n : ℝ)) ^ 2
        = (((count d (n + 2) : ℝ) - c1) / (count d n : ℝ)) *
          (((count d (n + 2) : ℝ) + c1) / (count d n : ℝ)) := by ring
      _ ≤ ((ρ ^ 2) * (ρ / μ) ^ n) * (2 * (count d 2 : ℝ)) :=
          mul_le_mul hdiff_ratio hsum_ratio (by dsimp [c1]; positivity) (by positivity)
      _ = (2 * ρ ^ 2 * (count d 2 : ℝ)) * (ρ / μ) ^ n := by ring
      _ ≤ (2 * ρ ^ 2 * (count d 2 : ℝ)) * (K_geom / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hgeom1 (by positivity)
      _ = ((2 * ρ ^ 2 * (count d 2 : ℝ)) * K_geom) / ((n : ℝ) + 1) := by ring
  -- Step 6: Combine to get `r_n ^ 2 - r_{n+2} * r_n ≤ Γ₀ / (n + 1)`, then divide by `r_n ≥ 1 / 2`!
  have hprod_eq : (count d (n + 4) : ℝ) / (count d n : ℝ) =
      ((count d (n + 4) : ℝ) / (count d (n + 2) : ℝ)) *
      ((count d (n + 2) : ℝ) / (count d n : ℝ)) := by
    field_simp [ne_of_gt hcn_pos, ne_of_gt hcn2_pos]
  have htotal_sq :
      ((count d (n + 2) : ℝ) / (count d n : ℝ)) ^ 2 -
      ((count d (n + 4) : ℝ) / (count d (n + 2) : ℝ)) *
        ((count d (n + 2) : ℝ) / (count d n : ℝ)) ≤
      Γ₀ / ((n : ℝ) + 1) := by
    rw [← hprod_eq]
    have h1 := le_trans hdiff_c1 hGrid_bound
    have h2 : (3 * K_geom + 6 / (ε ^ 3)) / ((n : ℝ) + 1) +
        ((2 * ρ ^ 2 * (count d 2 : ℝ)) * K_geom) / ((n : ℝ) + 1) =
        Γ₀ / ((n : ℝ) + 1) := by dsimp [Γ₀]; ring
    linarith
  -- Use `(1 / 2 : ℝ) ≤ r_n` (`count_le_two_mul_count_add_two`)!
  let rn := (count d (n + 2) : ℝ) / (count d n : ℝ)
  let rn2 := (count d (n + 4) : ℝ) / (count d (n + 2) : ℝ)
  have hrn_half : (1 / 2 : ℝ) ≤ rn := by
    dsimp [rn]
    rw [div_le_div_iff₀ (by norm_num) hcn_pos]
    have : (count d n : ℝ) ≤ 2 * (count d (n + 2) : ℝ) := by
      exact_mod_cast count_le_two_mul_count_add_two hd2 n
    linarith
  have hrn_pos : 0 < rn := by linarith
  have hmul2 : rn * (rn - rn2) ≤ rn * ((2 * Γ₀) / ((n : ℝ) + 1)) := by
    calc rn * (rn - rn2)
        = rn ^ 2 - rn2 * rn := by ring
      _ ≤ Γ₀ / ((n : ℝ) + 1) := htotal_sq
      _ = (1 / 2 : ℝ) * ((2 * Γ₀) / ((n : ℝ) + 1)) := by ring
      _ ≤ rn * ((2 * Γ₀) / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hrn_half (by positivity)
  have hgap : rn - rn2 ≤ (2 * Γ₀) / ((n : ℝ) + 1) :=
    le_of_mul_le_mul_left hmul2 hrn_pos
  linarith

/-- Inductive multi-step telescoping of almost-monotonicity:
    For `m₀ ≥ N₀` and any `j : ℕ`, `r m₀ - (j : ℝ) * (C₀ / (m₀ + 1)) ≤ r (m₀ + 2 * j)`. -/
lemma ratio_almost_monotone_iter {d : ℕ} {C₀ : ℝ} (hC₀ : 0 < C₀) {N₀ : ℕ}
    (hstep : ∀ m : ℕ, N₀ ≤ m →
      (count d (m + 2) : ℝ) / (count d m : ℝ) - C₀ / ((m : ℝ) + 1) ≤
        (count d (m + 4) : ℝ) / (count d (m + 2) : ℝ))
    {m₀ : ℕ} (hm₀ : N₀ ≤ m₀) (j : ℕ) :
    (count d (m₀ + 2) : ℝ) / (count d m₀ : ℝ) - (j : ℝ) * (C₀ / ((m₀ : ℝ) + 1)) ≤
      (count d (m₀ + 2 * j + 2) : ℝ) / (count d (m₀ + 2 * j) : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := hstep (m₀ + 2 * j) (by omega)
    have hden : C₀ / (((m₀ + 2 * j : ℕ) : ℝ) + 1) ≤ C₀ / ((m₀ : ℝ) + 1) := by
      refine div_le_div_of_nonneg_left (le_of_lt hC₀) (by positivity) ?_
      have : m₀ ≤ m₀ + 2 * j := by omega
      exact_mod_cast Nat.add_le_add_right this 1
    rw [show m₀ + 2 * (j + 1) = m₀ + 2 * j + 2 by omega,
        show m₀ + 2 * j + 2 + 2 = m₀ + 2 * j + 4 by omega]
    push_cast
    linarith

/-- Telescoping product of two-step ratios:
    `∏_{j ∈ range k} (count d (m₀ + 2 * j + 2) / count d (m₀ + 2 * j)) = count d (m₀ + 2 * k) / count d m₀`. -/
lemma prod_two_step_ratios {d : ℕ} (hd : 2 ≤ d) (m₀ k : ℕ) :
    ∏ j ∈ Finset.range k,
      ((count d (m₀ + 2 * j + 2) : ℝ) / (count d (m₀ + 2 * j) : ℝ)) =
    (count d (m₀ + 2 * k) : ℝ) / (count d m₀ : ℝ) := by
  have hpos : ∀ m : ℕ, (count d m : ℝ) ≠ 0 := by
    intro m
    have h1 : 1 ≤ count d m := le_trans (Nat.one_le_two_pow) (two_pow_le_count hd m)
    exact Nat.cast_ne_zero.mpr (by omega)
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Nat.mul_zero, Nat.add_zero]
    exact (div_self (hpos m₀)).symm
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, show m₀ + 2 * (k + 1) = m₀ + 2 * k + 2 by omega]
    have hne1 := hpos m₀
    have hne2 := hpos (m₀ + 2 * k)
    field_simp [hne1, hne2]

/-- Elementary upper bound `Real.exp u ≤ 1 + 2 * u` for `0 ≤ u ≤ 1 / 2` (from `1 - u ≤ exp (-u)`). -/
lemma exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h1_pos : 0 < 1 - u := by linarith
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg u)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  -- `hmul : Real.exp u * (1 - u) ≤ 1`
  have hdiv : Real.exp u ≤ 1 / (1 - u) := (le_div_iff₀ h1_pos).mpr hmul
  refine le_trans hdiv ?_
  rw [div_le_iff₀ h1_pos]
  nlinarith

/-- **Kesten's Two-Step Ratio Theorem (`|c_{n+2}/c_n - μ^2| ≤ A / (n + 1)^(1/3)`)**:
    Proved by forward & backward `k = ⌊(n + 1)^{2/3}⌋` telescoping! -/
lemma kesten_two_step_ratio_bound {d : ℕ} (hd : 3 ≤ d) [NeZero d] {μ : ℝ}
    (hμ : Tendsto (fun n : ℕ => (count d n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      |(count d (n + 2) : ℝ) / (count d n : ℝ) - μ ^ 2| ≤
        A / ((n : ℝ) + 1) ^ (1 / 3 : ℝ) := by
  have hd2 : 2 ≤ d := by omega
  have hμ2 : 2 ≤ μ := two_le_mu hd2 hμ
  have hμ_pos : 0 < μ := by linarith
  obtain ⟨C₀, hC₀_pos, N₀, hN₀_ge1, halmost⟩ := ratio_almost_monotone hd hμ
  obtain ⟨C_poly, hC_poly_pos, hpoly_lb⟩ := count_add_two_mul_ge_exp_sqrt hd2 hμ
  let C_hw : ℝ := 12 + μ
  have hC_hw_pos : 0 < C_hw := by positivity
  let A : ℝ := (2 * C₀ + 4 * C_hw * μ ^ 2) + (2 * C₀ + 2 * C_poly * μ ^ 2)
  have hA_pos : 0 < A := by positivity
  refine ⟨A, hA_pos, ?_⟩
  -- Choose threshold `X₀` for `x = (n + 1)^(1/3)` so all smallness & backward-step inequalities hold cleanly!
  let X₀ : ℝ := 4 + 2 * ((N₀ : ℝ) + 1) + 4 * C₀ + 4 * C_hw
  have hX₀_ge4 : 4 ≤ X₀ := by
    have : 0 ≤ 2 * ((N₀ : ℝ) + 1) + 4 * C₀ + 4 * C_hw := by positivity
    dsimp [X₀]; linarith
  let N_thresh : ℕ := Nat.ceil (X₀ ^ 3) + N₀
  filter_upwards [eventually_ge_atTop N_thresh] with n hn
  let x : ℝ := ((n : ℝ) + 1) ^ (1 / 3 : ℝ)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos (by positivity) _
  have hx3 : x ^ 3 = (n : ℝ) + 1 := by
    dsimp [x]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hx_ge_X₀ : X₀ ≤ x := by
    have h1 : X₀ ^ 3 ≤ (n : ℝ) + 1 := by
      have hceil : X₀ ^ 3 ≤ (Nat.ceil (X₀ ^ 3) : ℝ) := Nat.le_ceil _
      have hnat : Nat.ceil (X₀ ^ 3) ≤ n := by omega
      have hcast : (Nat.ceil (X₀ ^ 3) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnat
      linarith
    rw [← hx3] at h1
    by_contra hlt
    have hlt' : x < X₀ := not_le.mp hlt
    have hpow_lt : x ^ 3 < X₀ ^ 3 := pow_lt_pow_left₀ hlt' (le_of_lt hx_pos) (by norm_num)
    linarith
  have hx_ge4 : 4 ≤ x := le_trans hX₀_ge4 hx_ge_X₀
  let k : ℕ := Nat.floor (x ^ 2)
  have hk_le_x2 : (k : ℝ) ≤ x ^ 2 := Nat.floor_le (sq_nonneg x)
  have hx2_lt_k1 : x ^ 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one (x ^ 2)
  have hk_ge_half_x2 : (1 / 2 : ℝ) * x ^ 2 ≤ (k : ℝ) := by
    nlinarith [hx_ge4]
  have hk_ge1 : 1 ≤ k := by
    have : (8 : ℝ) ≤ (k : ℝ) := by nlinarith [hx_ge4]
    exact_mod_cast (show (1 : ℝ) ≤ (k : ℝ) by linarith)
  have hk_ne0 : k ≠ 0 := by omega
  have hsqrt_k_ge : (1 / 2 : ℝ) * x ≤ Real.sqrt k := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [hk_ge_half_x2]
  have hsqrt_k_pos : 0 < Real.sqrt k := lt_of_lt_of_le (by positivity) hsqrt_k_ge
  let rn : ℝ := (count d (n + 2) : ℝ) / (count d n : ℝ)
  rw [abs_le]
  constructor
  · -- ========================================================================
    -- DIRECTION 2 (Lower bound): `-(A / x) ≤ rn - μ ^ 2`, i.e., `μ ^ 2 - rn ≤ A / x`!
    -- Step backward by `2 * k` to `m₀ := n - 2 * k`!
    -- ========================================================================
    have h2k_le_half : 2 * (k : ℝ) ≤ (1 / 2 : ℝ) * ((n : ℝ) + 1) := by
      rw [← hx3]
      calc 2 * (k : ℝ) ≤ 2 * x ^ 2 := by linarith
        _ ≤ (1 / 2 : ℝ) * x ^ 3 := by nlinarith [hx_ge4]
    have hhalf_ge_N0 : (N₀ : ℝ) + 1 ≤ (1 / 2 : ℝ) * ((n : ℝ) + 1) := by
      rw [← hx3]
      have hN_le_x : 2 * ((N₀ : ℝ) + 1) ≤ x := by
        dsimp [X₀] at hx_ge_X₀
        linarith [hC₀_pos, hC_hw_pos]
      nlinarith [hx_ge4]
    have h2k_le_n : 2 * k ≤ n := by
      have : (2 * k : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    let m₀ : ℕ := n - 2 * k
    have hm₀_eq : m₀ + 2 * k = n := Nat.sub_add_cancel h2k_le_n
    have hm₀_cast : (m₀ : ℝ) = (n : ℝ) - 2 * (k : ℝ) := by
      have : (m₀ : ℝ) + 2 * (k : ℝ) = (n : ℝ) := by exact_mod_cast hm₀_eq
      linarith
    have hm₀_ge_N₀ : N₀ ≤ m₀ := by
      have : (N₀ : ℝ) ≤ (m₀ : ℝ) := by linarith
      exact_mod_cast this
    have hm₀1_ge_half : (1 / 2 : ℝ) * ((n : ℝ) + 1) ≤ (m₀ : ℝ) + 1 := by linarith
    -- For every `j ∈ range k`, `r (m₀ + 2 * j) ≤ rn + (2 * C₀) / x`!
    have hrj_ub : ∀ j ∈ Finset.range k,
        (count d (m₀ + 2 * j + 2) : ℝ) / (count d (m₀ + 2 * j) : ℝ) ≤
          rn + (2 * C₀) / x := by
      intro j hj_mem
      have hj_lt : j < k := Finset.mem_range.mp hj_mem
      have hiter := ratio_almost_monotone_iter hC₀_pos halmost
        (m₀ := m₀ + 2 * j) (by omega) (k - j)
      have hend_idx : m₀ + 2 * j + 2 * (k - j) = n := by omega
      rw [hend_idx] at hiter
      change _ ≤ rn at hiter
      have herr_le : ((k - j : ℕ) : ℝ) * (C₀ / (((m₀ + 2 * j : ℕ) : ℝ) + 1)) ≤
          (2 * C₀) / x := by
        have hkj_le : ((k - j : ℕ) : ℝ) ≤ x ^ 2 := by
          have : ((k - j : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k j)
          linarith
        have hden_ge : (1 / 2 : ℝ) * x ^ 3 ≤ ((m₀ + 2 * j : ℕ) : ℝ) + 1 := by
          have h1 : (m₀ : ℝ) + 1 ≤ ((m₀ + 2 * j : ℕ) : ℝ) + 1 := by
            have : m₀ ≤ m₀ + 2 * j := by omega
            exact_mod_cast Nat.add_le_add_right this 1
          rw [hx3]; linarith
        calc ((k - j : ℕ) : ℝ) * (C₀ / (((m₀ + 2 * j : ℕ) : ℝ) + 1))
            ≤ (x ^ 2) * (C₀ / ((1 / 2 : ℝ) * x ^ 3)) := by
              refine mul_le_mul hkj_le
                (div_le_div_of_nonneg_left (le_of_lt hC₀_pos) (by positivity) hden_ge)
                (by positivity) (by positivity)
          _ = (2 * C₀) / x := by field_simp [ne_of_gt hx_pos]
      linarith
    -- Multiply over `j ∈ range k`!
    have hprod_ub : (count d n : ℝ) / (count d m₀ : ℝ) ≤ (rn + (2 * C₀) / x) ^ k := by
      rw [← hm₀_eq, ← prod_two_step_ratios hd2 m₀ k]
      calc ∏ j ∈ Finset.range k,
            ((count d (m₀ + 2 * j + 2) : ℝ) / (count d (m₀ + 2 * j) : ℝ))
          ≤ ∏ _j ∈ Finset.range k, (rn + (2 * C₀) / x) :=
            Finset.prod_le_prod (fun _ _ => by positivity) hrj_ub
        _ = (rn + (2 * C₀) / x) ^ k := by simp
    -- Lower bound `(count d n : ℝ) / (count d m₀ : ℝ)` by `(μ^2 * exp(-C_poly / √k))^k`!
    have hcm₀_pos : (0 : ℝ) < (count d m₀ : ℝ) :=
      lt_of_lt_of_le (pow_pos hμ_pos m₀) (mu_pow_le_count hd2 hμ m₀)
    have hprod_lb : (μ ^ 2 * Real.exp (-C_poly / Real.sqrt k)) ^ k ≤
        (count d n : ℝ) / (count d m₀ : ℝ) := by
      have h1 := hpoly_lb m₀ k hk_ge1
      rw [hm₀_eq] at h1
      rw [le_div_iff₀ hcm₀_pos, mul_comm _ (count d m₀ : ℝ)]
      have hpow_eq : (count d m₀ : ℝ) * (μ ^ 2 * Real.exp (-C_poly / Real.sqrt k)) ^ k =
          (count d m₀ : ℝ) * μ ^ (2 * k) * Real.exp (-C_poly * Real.sqrt k) := by
        rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
        have hexp_arg : (k : ℝ) * (-C_poly / Real.sqrt k) = -C_poly * Real.sqrt k := by
          apply mul_right_cancel₀ (ne_of_gt hsqrt_k_pos)
          have ha : (k : ℝ) * (-C_poly / Real.sqrt k) * Real.sqrt k = (k : ℝ) * (-C_poly) := by
            field_simp [ne_of_gt hsqrt_k_pos]
          have hb : -C_poly * Real.sqrt k * Real.sqrt k = -C_poly * ((Real.sqrt k) ^ 2) := by ring
          rw [ha, hb, Real.sq_sqrt (Nat.cast_nonneg k)]; ring
        rw [hexp_arg, mul_assoc]
      rw [hpow_eq]; exact h1
    have hpow_cmp : (μ ^ 2 * Real.exp (-C_poly / Real.sqrt k)) ^ k ≤
        (rn + (2 * C₀) / x) ^ k := le_trans hprod_lb hprod_ub
    have hrn_plus_nn : 0 ≤ rn + (2 * C₀) / x := by
      dsimp [rn]; positivity
    have hroot : μ ^ 2 * Real.exp (-C_poly / Real.sqrt k) ≤ rn + (2 * C₀) / x :=
      le_of_pow_le_pow_left₀ hk_ne0 hrn_plus_nn hpow_cmp
    -- Use `1 - u ≤ exp(-u)` and `C_poly / √k ≤ 2 * C_poly / x`!
    have hexp_lb : 1 - (2 * C_poly) / x ≤ Real.exp (-C_poly / Real.sqrt k) := by
      have h1 : 1 - C_poly / Real.sqrt k ≤ Real.exp (-C_poly / Real.sqrt k) := by
        have h_exp := Real.add_one_le_exp (-C_poly / Real.sqrt k)
        have h_neg : -C_poly / Real.sqrt k + 1 = 1 - C_poly / Real.sqrt k := by ring
        linarith
      have h2 : C_poly / Real.sqrt k ≤ (2 * C_poly) / x := by
        calc C_poly / Real.sqrt k
            ≤ C_poly / ((1 / 2 : ℝ) * x) :=
              div_le_div_of_nonneg_left (le_of_lt hC_poly_pos) (by positivity) hsqrt_k_ge
          _ = (2 * C_poly) / x := by field_simp [ne_of_gt hx_pos]
      linarith
    have hμ_lb : μ ^ 2 - (2 * C_poly * μ ^ 2) / x ≤ rn + (2 * C₀) / x := by
      calc μ ^ 2 - (2 * C_poly * μ ^ 2) / x
          = μ ^ 2 * (1 - (2 * C_poly) / x) := by field_simp [ne_of_gt hx_pos]
        _ ≤ μ ^ 2 * Real.exp (-C_poly / Real.sqrt k) :=
            mul_le_mul_of_nonneg_left hexp_lb (by positivity)
        _ ≤ rn + (2 * C₀) / x := hroot
    have hfinal_lb : -(((2 * C₀ + 2 * C_poly * μ ^ 2)) / x) ≤ rn - μ ^ 2 := by
      have : (2 * C_poly * μ ^ 2) / x + (2 * C₀) / x =
          (2 * C₀ + 2 * C_poly * μ ^ 2) / x := by ring
      linarith
    have hA_ge : (2 * C₀ + 2 * C_poly * μ ^ 2) / x ≤ A / x := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hx_pos)
      dsimp [A]; linarith [show 0 ≤ 2 * C₀ + 4 * C_hw * μ ^ 2 by positivity]
    linarith
  · -- ========================================================================
    -- DIRECTION 1 (Upper bound): `rn - μ ^ 2 ≤ A / x`!
    -- Step forward by `2 * k` from `n` using `count_submult` + `hammersley_welsh_count (2 * k)`!
    -- ========================================================================
    by_cases hrn_le : rn ≤ μ ^ 2
    · have : 0 ≤ A / x := by positivity
      linarith
    · have hrn_gt : μ ^ 2 < rn := not_le.mp hrn_le
      have hn_ge_N₀ : N₀ ≤ n := by omega
      have hshift_le : (k : ℝ) * (C₀ / ((n : ℝ) + 1)) ≤ C₀ / x := by
        rw [← hx3]
        calc (k : ℝ) * (C₀ / x ^ 3)
            ≤ (x ^ 2) * (C₀ / x ^ 3) :=
              mul_le_mul_of_nonneg_right hk_le_x2 (by positivity)
          _ = C₀ / x := by field_simp [ne_of_gt hx_pos]
      have hC₀_div_x_le1 : C₀ / x ≤ 1 := by
        rw [div_le_one hx_pos]
        dsimp [X₀] at hx_ge_X₀
        linarith [show (0 : ℝ) ≤ (N₀ : ℝ) from Nat.cast_nonneg N₀, hC₀_pos, hC_hw_pos]
      let B : ℝ := rn - (k : ℝ) * (C₀ / ((n : ℝ) + 1))
      have hB_pos : 0 < B := by
        have hμ2_ge4 : 4 ≤ μ ^ 2 := by nlinarith
        dsimp [B]; linarith
      -- Every `j ∈ range k` satisfies `B ≤ r (n + 2 * j)`!
      have hrj_lb : ∀ j ∈ Finset.range k,
          B ≤ (count d (n + 2 * j + 2) : ℝ) / (count d (n + 2 * j) : ℝ) := by
        intro j hj_mem
        have hj_le : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_of_lt (Finset.mem_range.mp hj_mem))
        have hiter := ratio_almost_monotone_iter hC₀_pos halmost hn_ge_N₀ j
        have hj_mul : (j : ℝ) * (C₀ / ((n : ℝ) + 1)) ≤ (k : ℝ) * (C₀ / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hj_le (by positivity)
        dsimp [B, rn]
        linarith
      -- Multiply over `j ∈ range k` and apply `count_submult d n (2 * k)`!
      have hBk_le_c2k : B ^ k ≤ (count d (2 * k) : ℝ) := by
        have hprod : B ^ k ≤ (count d (n + 2 * k) : ℝ) / (count d n : ℝ) := by
          rw [← prod_two_step_ratios hd2 n k]
          calc B ^ k = ∏ _j ∈ Finset.range k, B := by simp
            _ ≤ ∏ j ∈ Finset.range k,
                  ((count d (n + 2 * j + 2) : ℝ) / (count d (n + 2 * j) : ℝ)) :=
                Finset.prod_le_prod (fun _ _ => le_of_lt hB_pos) hrj_lb
        have hcn_pos : (0 : ℝ) < (count d n : ℝ) :=
          lt_of_lt_of_le (pow_pos hμ_pos n) (mu_pow_le_count hd2 hμ n)
        have hsub : (count d (n + 2 * k) : ℝ) / (count d n : ℝ) ≤ (count d (2 * k) : ℝ) := by
          rw [div_le_iff₀ hcn_pos, mul_comm ((count d (2 * k) : ℝ))]
          exact_mod_cast count_submult d n (2 * k)
        exact le_trans hprod hsub
      -- Bound `(count d (2 * k) : ℝ) ≤ (Real.exp (C_hw / √k) * μ ^ 2) ^ k`!
      have hc2k_ub : (count d (2 * k) : ℝ) ≤
          (Real.exp (C_hw / Real.sqrt k) * μ ^ 2) ^ k := by
        have hhw := hammersley_welsh_count hd2 hμ (2 * k)
        have hk1_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_ge1
        have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt k := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk1_real
        have hsqrt_2k1 : Real.sqrt (((2 * k : ℕ) : ℝ) + 1) ≤ 2 * Real.sqrt k := by
          rw [show (2 : ℝ) * Real.sqrt k = Real.sqrt 4 * Real.sqrt k by norm_num,
            ← Real.sqrt_mul (by norm_num)]
          refine Real.sqrt_le_sqrt ?_
          push_cast; linarith
        have h2k1_exp : (((2 * k : ℕ) : ℝ) + 1) ≤ Real.exp (4 * Real.sqrt k) := by
          have h1 : (((2 * k : ℕ) : ℝ) + 1) ≤ 4 * (k : ℝ) := by push_cast; linarith
          have h2 : 2 * Real.sqrt k ≤ Real.exp (2 * Real.sqrt k) := by
            linarith [Real.add_one_le_exp (2 * Real.sqrt k)]
          have hsq := mul_le_mul h2 h2 (by positivity) (by positivity)
          rw [← Real.exp_add] at hsq
          have h4k : 4 * (k : ℝ) ≤ Real.exp (4 * Real.sqrt k) := by
            have hlhs : (2 * Real.sqrt k) * (2 * Real.sqrt k) = 4 * (k : ℝ) := by
              calc (2 * Real.sqrt k) * (2 * Real.sqrt k) = 4 * ((Real.sqrt k) ^ 2) := by ring
                _ = 4 * (k : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg k)]
            rw [hlhs] at hsq
            exact le_trans hsq (Real.exp_le_exp.mpr (by linarith))
          exact le_trans h1 h4k
        have hμ_exp : μ ≤ Real.exp (μ * Real.sqrt k) := by
          have h1 : μ ≤ Real.exp μ := by linarith [Real.add_one_le_exp μ]
          have h2 : μ ≤ μ * Real.sqrt k := le_mul_of_one_le_right (le_of_lt hμ_pos) hsqrt_ge1
          exact le_trans h1 (Real.exp_le_exp.mpr h2)
        calc (count d (2 * k) : ℝ)
            ≤ (((2 * k : ℕ) : ℝ) + 1) *
              Real.exp (4 * Real.sqrt (((2 * k : ℕ) : ℝ) + 1)) * μ ^ (2 * k + 1) := hhw
          _ = ((((2 * k : ℕ) : ℝ) + 1) * Real.exp (4 * Real.sqrt (((2 * k : ℕ) : ℝ) + 1)) * μ) *
              (μ ^ 2) ^ k := by rw [pow_succ, pow_mul]; ring
          _ ≤ (Real.exp (4 * Real.sqrt k) * Real.exp (8 * Real.sqrt k) * Real.exp (μ * Real.sqrt k)) *
              (μ ^ 2) ^ k := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              refine mul_le_mul
                (mul_le_mul h2k1_exp (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity))
                hμ_exp (le_of_lt hμ_pos) (by positivity)
          _ = Real.exp (C_hw * Real.sqrt k) * (μ ^ 2) ^ k := by
              simp only [← Real.exp_add]; congr 1; congr 1; dsimp [C_hw]; ring
          _ = (Real.exp (C_hw / Real.sqrt k) * μ ^ 2) ^ k := by
              rw [mul_pow, ← Real.exp_nat_mul]
              congr 2
              apply mul_right_cancel₀ (ne_of_gt hsqrt_k_pos)
              have ha : C_hw * Real.sqrt k * Real.sqrt k = C_hw * ((Real.sqrt k) ^ 2) := by ring
              have hb : (k : ℝ) * (C_hw / Real.sqrt k) * Real.sqrt k = (k : ℝ) * C_hw := by
                field_simp [ne_of_gt hsqrt_k_pos]
              rw [ha, hb, Real.sq_sqrt (Nat.cast_nonneg k)]; ring
      -- Take `k`-th root!
      have hB_root : B ≤ Real.exp (C_hw / Real.sqrt k) * μ ^ 2 :=
        le_of_pow_le_pow_left₀ hk_ne0 (by positivity) (le_trans hBk_le_c2k hc2k_ub)
      -- Use `exp u ≤ 1 + 2 * u` for `u = C_hw / √k ≤ 1 / 2`!
      have hu_le : C_hw / Real.sqrt k ≤ (2 * C_hw) / x := by
        calc C_hw / Real.sqrt k
            ≤ C_hw / ((1 / 2 : ℝ) * x) :=
              div_le_div_of_nonneg_left (le_of_lt hC_hw_pos) (by positivity) hsqrt_k_ge
          _ = (2 * C_hw) / x := by field_simp [ne_of_gt hx_pos]
      have hu_half : C_hw / Real.sqrt k ≤ 1 / 2 := by
        refine le_trans hu_le ?_
        rw [div_le_div_iff₀ hx_pos (by norm_num)]
        dsimp [X₀] at hx_ge_X₀
        linarith [show (0 : ℝ) ≤ (N₀ : ℝ) from Nat.cast_nonneg N₀, hC₀_pos]
      have hexp_ub : Real.exp (C_hw / Real.sqrt k) ≤ 1 + (4 * C_hw) / x := by
        calc Real.exp (C_hw / Real.sqrt k)
            ≤ 1 + 2 * (C_hw / Real.sqrt k) :=
              exp_le_one_add_two_mul (by positivity) hu_half
          _ ≤ 1 + 2 * ((2 * C_hw) / x) := by linarith
          _ = 1 + (4 * C_hw) / x := by ring
      have hB_ub : B ≤ μ ^ 2 + (4 * C_hw * μ ^ 2) / x := by
        calc B ≤ Real.exp (C_hw / Real.sqrt k) * μ ^ 2 := hB_root
          _ ≤ (1 + (4 * C_hw) / x) * μ ^ 2 :=
              mul_le_mul_of_nonneg_right hexp_ub (by positivity)
          _ = μ ^ 2 + (4 * C_hw * μ ^ 2) / x := by ring
      have hrn_ub : rn - μ ^ 2 ≤ (C₀ + 4 * C_hw * μ ^ 2) / x := by
        have h1 : rn - μ ^ 2 ≤ (k : ℝ) * (C₀ / ((n : ℝ) + 1)) + (4 * C_hw * μ ^ 2) / x := by
          dsimp [B] at hB_ub; linarith
        have h2 : C₀ / x + (4 * C_hw * μ ^ 2) / x = (C₀ + 4 * C_hw * μ ^ 2) / x := by ring
        linarith
      have hA_ge : (C₀ + 4 * C_hw * μ ^ 2) / x ≤ A / x := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hx_pos)
        dsimp [A]; linarith [hC₀_pos, show 0 ≤ 2 * C₀ + 2 * C_poly * μ ^ 2 by positivity]
      exact le_trans hrn_ub hA_ge

end RatioBound

end SAWProof

theorem OMA.solution : OMA.R_saw_one_step_ratio_limit_R1.H1 := by
  intro d hd_or μ hμ
  have : NeZero d := ⟨by omega⟩
  have hd2 : 2 ≤ d := by omega
  have hd3 : 3 ≤ d := by omega
  have hμ2 : 2 ≤ μ := SAWProof.two_le_mu hd2 hμ
  have hμ_pos : 0 < μ := by linarith
  dsimp only
  refine ⟨hμ_pos, ?_⟩
  obtain ⟨A, hA_pos, hrat⟩ := SAWProof.kesten_two_step_ratio_bound hd3 hμ
  let C : ℝ := A / (μ ^ 2)
  have hC_pos : 0 < C := div_pos hA_pos (pow_pos hμ_pos 2)
  refine ⟨C, hC_pos, ?_⟩
  have hstep_a : ∀ᶠ m : ℕ in Filter.atTop,
      |((OMA.S_saw_one_step_ratio_limit.count d (m + 2) : ℝ) / μ ^ (m + 2)) -
       ((OMA.S_saw_one_step_ratio_limit.count d m : ℝ) / μ ^ m)| ≤
      C * (1 / ((m : ℝ) + 1) ^ (1 / 3 : ℝ)) *
        ((OMA.S_saw_one_step_ratio_limit.count d m : ℝ) / μ ^ m) := by
    filter_upwards [hrat] with m hm
    have ham_ge1 : 1 ≤ (OMA.S_saw_one_step_ratio_limit.count d m : ℝ) / μ ^ m :=
      SAWProof.one_le_a hd2 hμ m
    have hcm_pos : (0 : ℝ) < (OMA.S_saw_one_step_ratio_limit.count d m : ℝ) :=
      lt_of_lt_of_le (pow_pos hμ_pos m) (SAWProof.mu_pow_le_count hd2 hμ m)
    have hμm_ne : μ ^ m ≠ 0 := ne_of_gt (pow_pos hμ_pos m)
    have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
    have hcm_ne : (OMA.S_saw_one_step_ratio_limit.count d m : ℝ) ≠ 0 := ne_of_gt hcm_pos
    have hfactor :
        ((OMA.S_saw_one_step_ratio_limit.count d (m + 2) : ℝ) / μ ^ (m + 2)) -
        ((OMA.S_saw_one_step_ratio_limit.count d m : ℝ) / μ ^ m) =
        (((OMA.S_saw_one_step_ratio_limit.count d m : ℝ) / μ ^ m) / (μ ^ 2)) *
        ((OMA.S_saw_one_step_ratio_limit.count d (m + 2) : ℝ) /
         (OMA.S_saw_one_step_ratio_limit.count d m : ℝ) - μ ^ 2) := by
      rw [pow_add]
      field_simp [hμm_ne, hμ_ne, hcm_ne]
    have hk_pos : 0 < ((OMA.S_saw_one_step_ratio_limit.count d m : ℝ) / μ ^ m) / (μ ^ 2) :=
      div_pos (by linarith) (pow_pos hμ_pos 2)
    rw [hfactor, abs_mul, abs_of_pos hk_pos]
    calc (((OMA.S_saw_one_step_ratio_limit.count d m : ℝ) / μ ^ m) / (μ ^ 2)) *
          |(OMA.S_saw_one_step_ratio_limit.count d (m + 2) : ℝ) /
           (OMA.S_saw_one_step_ratio_limit.count d m : ℝ) - μ ^ 2|
        ≤ (((OMA.S_saw_one_step_ratio_limit.count d m : ℝ) / μ ^ m) / (μ ^ 2)) *
          (A / ((m : ℝ) + 1) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hm (le_of_lt hk_pos)
      _ = C * (1 / ((m : ℝ) + 1) ^ (1 / 3 : ℝ)) *
          ((OMA.S_saw_one_step_ratio_limit.count d m : ℝ) / μ ^ m) := by
          dsimp [C]; ring
  have hstep_a1 : ∀ᶠ n : ℕ in Filter.atTop,
      |((OMA.S_saw_one_step_ratio_limit.count d (n + 3) : ℝ) / μ ^ (n + 3)) -
       ((OMA.S_saw_one_step_ratio_limit.count d (n + 1) : ℝ) / μ ^ (n + 1))| ≤
      C * (1 / (((n + 1 : ℕ) : ℝ) + 1) ^ (1 / 3 : ℝ)) *
        ((OMA.S_saw_one_step_ratio_limit.count d (n + 1) : ℝ) / μ ^ (n + 1)) :=
    (Filter.tendsto_add_atTop_nat 1).eventually hstep_a
  filter_upwards [hstep_a, hstep_a1] with n hn0 hn1
  refine ⟨SAWProof.one_le_a hd2 hμ n, hn0, ?_⟩
  have hw_mono : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ^ (1 / 3 : ℝ) ≤
      1 / ((n : ℝ) + 1) ^ (1 / 3 : ℝ) := by
    refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _) ?_
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    push_cast; linarith
  have ha1_nn : 0 ≤ (OMA.S_saw_one_step_ratio_limit.count d (n + 1) : ℝ) / μ ^ (n + 1) := by
    have := SAWProof.one_le_a hd2 hμ (n + 1)
    linarith
  refine le_trans hn1 ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw_mono (le_of_lt hC_pos)) ha1_nn
