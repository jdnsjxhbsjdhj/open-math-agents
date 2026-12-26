import OMAStatements.S_recaman_witness_descent

-- Reduction recaman-witness-descent.R2 of The witness-descent conjecture for ±1 walks (Recamán's sequence)
-- Credit: @lania980
-- uses note #3129679
-- See also the different suffix-area split by @Hiphex in #370530.
-- Original formal statement by @cenyejinxi. Independent proof details by @lania980 with OpenAI Codex (GPT-6).

/-!
# A local matching and the remaining obstruction at a balanced record

Chardine, arXiv:2612.03291, Conjecture 7.3.
The nondecreasing quantity in record_height is the budget used by
@vavo in Left to Solve desk note 3129679. The height cut below is chosen
at the last maximum of a signed cumulative count.

H1 covers every witness window of drawdown at most three, and more
generally every window without the ordered visits p+2, p-2. Compare the
AFTD drawdown-two injection in OP-2872 (8 December 2026).
H1 is a local unit-coefficient statement. The general bounds by AFTD
and by Sarvesh Kapre concern all witnesses, with larger coefficients.
H2 asks only about an earlier deep witness in the upper part of this
particular cut. It imposes no extra Hall condition on arbitrary bands.
-/

namespace OMA.R_recaman_witness_descent_R2

open OMA.S_recaman_witness_descent

/-- All rises with a witness avoiding the ordered pair of levels p+2 and p-2
have a simultaneous matching to earlier descents from their own or the preceding level. -/
def H1 : Prop :=
  ∀ u : ℕ → ℤ, IsWalk u → ∀ T : Finset ℕ,
    (∀ t ∈ T, u (t + 1) = u t + 1 ∧
      ∃ s < t, WitnessCond u s t ∧
        ∀ i j : ℕ, s ≤ i → i ≤ j → j < t → u i = u s + 2 → u s - 1 ≤ u j) →
    ∃ f : ℕ → ℕ, (∀ t ∈ T, f t < t ∧ u (f t + 1) = u (f t) - 1 ∧
        u t - 1 ≤ u (f t) ∧ u (f t) ≤ u t) ∧ Set.InjOn f (T : Set ℕ)

/-- The only remaining obstruction at a balanced record is an earlier deep
rise in the upper part of the height range. The cut is the last maximum of
the surplus of lower descents over lower witnessed rises, with descent
heights shifted up by one. -/
def H2 : Prop :=
  ∀ u : ℕ → ℤ, IsWalk u → ∀ n : ℕ,
    (∀ m ≤ n, W u m ≤ D u m) → W u n = D u n →
    (∀ m ≤ n, u m ≤ u n) → u (n+1) = u n + 1 →
    let R := (Finset.range n).filter fun t => u (t+1) = u t + 1 ∧ HasWitness u t
    let B := (Finset.range n).filter fun d => u (d+1) = u d - 1
    let Φ := fun z : ℤ =>
      ((B.filter fun d => u d + 1 < z).card : ℤ) - (R.filter fun t => u t < z).card
    ∀ a : ℤ, a ≤ u n → 0 ≤ Φ a →
      (∀ z ≤ a, Φ z ≤ Φ a) → (∀ z, a < z → z ≤ u n → Φ z < Φ a) →
      (∃ t ∈ R, a ≤ u t ∧ ∀ s < t, WitnessCond u s t →
        ∃ i j, s ≤ i ∧ i ≤ j ∧ j < t ∧ u i = u s + 2 ∧ u j ≤ u s - 2) →
      ¬ HasWitness u n

lemma one_step {u : ℕ → ℤ} (hw : IsWalk u) (n : ℕ) :
    (D u (n+1) = D u n + 1 ∧ W u (n+1) = W u n ∧ u (n+1) = u n - 1) ∨
    (u (n+1) = u n + 1 ∧ D u (n+1) = D u n ∧
      ((HasWitness u n ∧ W u (n+1) = W u n + 1) ∨ W u (n+1) = W u n)) := by
  unfold W D
  rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
  have fresh : ∀ p : ℕ → Prop, ∀ [DecidablePred p], n ∉ (Finset.range n).filter p := by
    intros
    simp
  rcases hw n with up | down
  · right
    have nd : ¬ u (n+1) = u n - 1 := by omega
    refine ⟨up, by rw [if_neg nd], ?_⟩
    by_cases h : HasWitness u n
    · left
      exact ⟨h, by rw [if_pos ⟨up,h⟩, Finset.card_insert_of_notMem (fresh _)]⟩
    · right
      rw [if_neg (fun hi => h hi.2)]
  · left
    have nu : ¬ (u (n+1) = u n + 1 ∧ HasWitness u n) := by omega
    exact ⟨by rw [if_pos down, Finset.card_insert_of_notMem (fresh _)], by rw [if_neg nu], down⟩

lemma record_height {u : ℕ → ℤ} (hw : IsWalk u) {n : ℕ}
    (good : ∀ m ≤ n, W u m ≤ D u m) (bal : W u n = D u n) :
    ∀ m ≤ n, u m ≤ u n := by
  intro m hm
  have credit : ∀ i, m ≤ i → u m + D u m - W u m ≤ u i + D u i - W u i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      have := one_step hw k
      omega
  have := credit n hm
  have := good m hm
  omega

lemma last_maximum (u : ℕ → ℤ) (R B : Finset ℕ) (n : ℕ)
    (hR : ∀ t ∈ R, u t ≤ u n) :
    let Φ := fun z : ℤ =>
      ((B.filter fun d => u d + 1 < z).card : ℤ) - (R.filter fun t => u t < z).card
    ∃ a : ℤ, a ≤ u n ∧ 0 ≤ Φ a ∧
      (∀ z ≤ a, Φ z ≤ Φ a) ∧ (∀ z, a < z → z ≤ u n → Φ z < Φ a) := by
  intro Φ
  let A := insert (u n) (R.image u)
  have ne : A.Nonempty := ⟨u n,Finset.mem_insert_self _ _⟩
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image A Φ ne
  let L := A.filter fun z => Φ z = Φ m
  have nl : L.Nonempty := ⟨m,Finset.mem_filter.mpr ⟨hm,rfl⟩⟩
  let a := L.max' nl
  obtain ⟨ha,ea⟩ := Finset.mem_filter.mp (L.max'_mem nl)
  have top : a ≤ u n := by
    rcases Finset.mem_insert.mp ha with h | h
    · exact h.le
    obtain ⟨t,ht,et⟩ := Finset.mem_image.mp h
    exact et.ge.trans (hR t ht)
  have bot : 0 ≤ Φ a := by
    let x := A.min' ne
    have h := hmax x (A.min'_mem ne)
    have empty : (R.filter fun t => u t < x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨hr,lt⟩ := Finset.mem_filter.mp ht
      exact lt.not_ge (A.min'_le _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨t,hr,rfl⟩)))
    have small : 0 ≤ Φ x := by
      dsimp only [Φ]
      rw [empty,Finset.card_empty]
      omega
    exact small.trans (h.trans ea.ge)
  have lift : ∀ z ≤ u n, ∃ y ∈ A, z ≤ y ∧ Φ z ≤ Φ y := by
    intro z hz
    let Z := A.filter fun i => z ≤ i
    have nz : Z.Nonempty := ⟨u n, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,hz⟩⟩
    let y := Z.min' nz
    obtain ⟨hy,zy⟩ := Finset.mem_filter.mp (Z.min'_mem nz)
    refine ⟨y,hy,zy,?_⟩
    have db : (B.filter fun d => u d + 1 < z).card ≤ (B.filter fun d => u d + 1 < y).card := by
      apply Finset.card_le_card
      intro d hd
      obtain ⟨h,lt⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨h,lt.trans_le zy⟩
    have rr : (R.filter fun t => u t < y).card ≤ (R.filter fun t => u t < z).card := by
      apply Finset.card_le_card
      intro t ht
      obtain ⟨h,lt⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨h,?_⟩
      by_contra! ge
      have mem : u t ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨t,h,rfl⟩),ge⟩
      exact lt.not_ge (Z.min'_le _ mem)
    dsimp only [Φ]
    omega
  refine ⟨a,top,bot,?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,_,h⟩ := lift z (hz.trans top)
    exact h.trans ((hmax y hy).trans ea.ge)
  · intro z az hz
    obtain ⟨y,hy,zy,h⟩ := lift z hz
    have lt : Φ y < Φ m := by
      refine lt_of_le_of_ne (hmax y hy) ?_
      intro eq
      have mem : y ∈ L := Finset.mem_filter.mpr ⟨hy,eq⟩
      exact (az.trans_le zy).not_ge (L.le_max' y mem)
    exact lt_of_le_of_lt h (lt.trans_le ea.ge)

/-- At a balanced record the upper part at this cut already has at least
as many witnessed rises as eligible descents. If its rises all allow the
local matching, the next rise cannot have a witness. -/
lemma balanced_barrier (hm : H1) (hd : H2) {u : ℕ → ℤ} (hw : IsWalk u)
    (n : ℕ) (good : ∀ m ≤ n, W u m ≤ D u m)
    (bal : W u n = D u n) (up : u (n+1) = u n + 1) : ¬ HasWitness u n := by
  intro wh
  classical
  let R := (Finset.range n).filter fun t => u (t+1) = u t + 1 ∧ HasWitness u t
  let B := (Finset.range n).filter fun d => u (d+1) = u d - 1
  have recd := record_height hw good bal
  have earlier : ∀ t ∈ R, t < n := fun t ht =>
    Finset.mem_range.mp (Finset.mem_filter.mp ht).1
  obtain ⟨a,top,bot,low,high⟩ := last_maximum u R B n
    (fun t ht => recd t (earlier t ht).le)
  let U := R.filter fun t => ¬ u t < a
  let V := B.filter fun d => ¬ u d + 1 < a
  have upper : V.card ≤ U.card := by
    have r := Finset.card_filter_add_card_filter_not (s := R) (fun t => u t < a)
    have b := Finset.card_filter_add_card_filter_not (s := B) (fun d => u d + 1 < a)
    change R.card = B.card at bal
    dsimp only at bot
    dsimp only [U,V]
    omega
  have shallow : ∀ t ∈ insert n U, u (t+1) = u t + 1 ∧
      ∃ s < t, WitnessCond u s t ∧
        ∀ i j, s ≤ i → i ≤ j → j < t → u i = u s + 2 → u s - 1 ≤ u j := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | hu
    · obtain ⟨s,hs,w⟩ := wh
      refine ⟨up,s,hs,w,?_⟩
      intro i j hi hij hj eq
      have := w.1
      have := recd i (by omega)
      omega
    · obtain ⟨hr,ge⟩ := Finset.mem_filter.mp hu
      refine ⟨(Finset.mem_filter.mp hr).2.1,?_⟩
      by_contra! deep
      apply hd u hw n good bal recd up a top bot low high _ wh
      refine ⟨t,hr,by omega,?_⟩
      intro s hs w
      obtain ⟨i,j,hi,hij,hj,e,lt⟩ := deep s hs w
      exact ⟨i,j,hi,hij,hj,e,by omega⟩
  obtain ⟨f,pay,inj⟩ := hm u hw (insert n U) shallow
  have le : (insert n U).card ≤ V.card := by
    apply Finset.card_le_card_of_injOn f _ inj
    intro t ht
    obtain ⟨lt,down,lo,_⟩ := pay t ht
    have cover : t ≤ n ∧ a ≤ u t := by
      rcases Finset.mem_insert.mp ht with rfl | hu
      · exact ⟨le_rfl,top⟩
      · obtain ⟨hr,ge⟩ := Finset.mem_filter.mp hu
        exact ⟨(earlier t hr).le,not_lt.mp ge⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),down⟩,by omega⟩
  have fresh : n ∉ U := fun hn =>
    (lt_irrefl n) (earlier n (Finset.mem_filter.mp hn).1)
  rw [Finset.card_insert_of_notMem fresh] at le
  omega

theorem main : H1 → H2 → type_of% @OMA.S_recaman_witness_descent.main := by
  intro hm hd u hw n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [W,D]
    | succ n =>
      have good : ∀ m ≤ n, W u m ≤ D u m := fun m h => ih m (by omega)
      have cur := good n le_rfl
      rcases one_step hw n with d | ⟨up,eq,⟨w,s⟩ | un⟩
      · omega
      · by_contra! bad
        exact balanced_barrier hm hd hw n good (by omega) up w
      · omega

end OMA.R_recaman_witness_descent_R2
