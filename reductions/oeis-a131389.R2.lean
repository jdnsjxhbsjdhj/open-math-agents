import OMAStatements.S_oeis_a131389

-- Credit: @vavo
-- Uses: @jh005479-sudo, #153683 (desk note 690276), for the Rule 1 lemmas,
-- injectivity and nonpositive coverage. Inversion viewpoint related to
-- @BeiningWu's note 2897987 on skipped predecessors for unused negative jumps.
/-!
Reduce positive coverage to sign balance and an estimate on visit order.
Count a defect of stride h whenever z > h is visited before z-h, including
the case where z-h is never visited. If +h is missing, every upward departure
of length at least h must have its translate by h already occupied. That earlier
visit is a defect. The assignment is injective, and all other upward departures
cost distinct integers in the interval (0,h).

The cut T in the second estimate can depend on h. Neither estimate assumes
that a prescribed difference occurs or that all positions are visited.
-/

namespace OMA.R_oeis_a131389_R2

open OMA.S_oeis_a131389 Finset

/-- At least half the moves in each prefix go up. -/
def H1 : Prop := ∀ T : ℕ, T ≤ 2 * ((range T).filter fun i =>
    0 < (state (i+1)).2.headD 0).card

/-- For each stride h there is a cut where the number of defects plus h
is at most the ceiling of half the prefix length. -/
def H2 : Prop := ∀ h : ℤ, 0 < h → ∃ T : ℕ,
    2 * (h + (((range T).filter fun j =>
      h < (state j).1.headD 0 ∧ (state j).1.headD 0 - h ∉ (state j).1).card : ℤ))
      ≤ (T : ℤ) + 1

-- The following KimberlingWalk lemmas are from the merged R1 file.
-- Root reductions import the statement directly.
namespace KimberlingWalk
open Set

/-- An injective sequence visits any bounded integer interval only finitely often. -/
theorem leaves_interval (v : ℕ → ℤ) (inj : Function.Injective v) (l u : ℤ) :
    ∃ T : ℕ, ∀ i, T ≤ i → v i < l ∨ u < v i := by
  have fin : (v ⁻¹' Set.Icc l u).Finite := (finite_Icc l u).preimage inj.injOn
  obtain ⟨T,bd⟩ := fin.bddAbove
  refine ⟨T+1,fun i hi => ?_⟩
  by_contra! hit
  have := bd (show i ∈ v ⁻¹' Set.Icc l u from ⟨hit.1,hit.2⟩)
  omega

/-- A prerequisite one step down on every late vertex forces temporal order
along each arithmetic progression above the initial threshold. -/
theorem progression_order (v : ℕ → ℤ) (inj : Function.Injective v) (d A : ℤ) (dp : 0 < d)
    (pred : ∀ j, A < v j → ∃ k < j, v k = v j - d)
    {i : ℕ} (high : A < v i) (m : ℕ) : ∀ j, v j = v i + (m : ℤ)*d → i ≤ j ∧ (0 < m → i < j) := by
  induction m with
  | zero =>
    intro j eq
    have same : j = i := inj (by simpa using eq)
    subst j
    simp
  | succ m ih =>
    intro j eq
    have greater : A < v j := by rw [eq]; have := mul_nonneg (Int.natCast_nonneg (m+1)) dp.le; omega
    obtain ⟨k,lt,ek⟩ := pred j greater
    have val : v k = v i + (m : ℤ)*d := by rw [ek,eq]; push_cast; ring
    have earlier := (ih k val).1
    exact ⟨by omega,fun _ => by omega⟩

/-- In an injective walk on positive integers, preferring the greatest unused
negative jump and then the least admissible positive jump forces every
negative integer to occur as a difference. -/
theorem all_negative (v jmp : ℕ → ℤ) (positive : ∀ i, 0 < v i)
    (vinj : Function.Injective v) (dinj : Function.Injective jmp)
    (move : ∀ i, v (i+1) = v i + jmp i)
    (negativeChoice : ∀ i h, 1-v i < h → h < 0 → (∀ j < i, jmp j ≠ h) →
      (∀ j ≤ i, v j ≠ v i+h) → h ≤ jmp i ∧ jmp i < 0)
    (positiveChoice : ∀ i h, 0 < jmp i → 0 < h → (∀ j < i, jmp j ≠ h) →
      (∀ j ≤ i, v j ≠ v i+h) → jmp i ≤ h)
    (d : ℤ) (dp : 0 < d) : ∃ i, jmp i = -d := by
  classical
  by_contra! missing
  obtain ⟨T,leave⟩ := leaves_interval jmp dinj (-d) 0
  obtain ⟨A0,bA⟩ := ((finite_lt_nat T).image v).bddAbove
  let A := max (d+1) A0
  have pred (i) (above : A < v i) : ∃ j < i, v j = v i-d := by
    have early : T ≤ i := by
      by_contra! e
      have b := bA (show v i ∈ v '' {j | j < T} from ⟨i,e,rfl⟩)
      have := le_max_right (d+1) A0
      dsimp [A] at above
      omega
    by_contra! noPred
    have legal : 1-v i < -d := by have := le_max_left (d+1) A0; dsimp [A] at above; omega
    have notSeen : ∀ j ≤ i, v j ≠ v i + -d := by
      intro j hj eq
      rcases lt_or_eq_of_le hj with lt|rfl
      · exact noPred j lt (by omega)
      · omega
    have choice := negativeChoice i (-d) legal (by omega) (fun j _ => missing j) notSeen
    exact (leave i early).elim (by omega) (by omega)
  obtain ⟨T',large⟩ := leaves_interval v vinj 0 A
  have high (i) (hi : T' ≤ i) : A < v i := (large i hi).resolve_left (by have := positive i; omega)
  obtain ⟨J,bJ⟩ := ((finite_lt_nat T').image jmp).bddAbove
  let m := J.toNat+2
  let h := (m : ℤ)*d
  have mp : 2 ≤ m := by dsimp [m]; omega
  have hbig : J < h := by
    have lower : (m : ℤ) ≤ (m : ℤ)*d := by have := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) (Int.natCast_nonneg m); linarith
    dsimp [m,h] at *
    omega
  have hp : 0 < h := mul_pos (show 0 < (m : ℤ) by omega) dp
  have absent (i) : jmp i ≠ h := by
    intro e
    by_cases hi : i < T'
    · have b := bJ (show jmp i ∈ jmp '' {j | j < T'} from ⟨i,hi,rfl⟩)
      omega
    have highi := high i (by omega)
    have val : v (i+1) = v i + (m : ℤ)*d := by rw [move,e]
    have highNext : A < v (i+1) := by rw [move,e]; omega
    obtain ⟨j,lt,eq⟩ := pred (i+1) highNext
    have en : v j = v i + ((m-1 : ℕ) : ℤ)*d := by
      rw [eq,val,Nat.cast_sub (by omega : 1 ≤ m)]
      push_cast; ring
    have := (progression_order v vinj d A dp pred highi (m-1) j en).2 (by omega)
    omega
  obtain ⟨U,cap⟩ := leaves_interval jmp dinj 1 h
  let W := max T' U
  have desc (i) (hi : W ≤ i) : v (i+1) ≤ v i := by
    have hT : T' ≤ i := (le_max_left ..).trans hi
    have hU : U ≤ i := (le_max_right ..).trans hi
    rw [move]
    by_contra! inc
    have jp : 0 < jmp i := by omega
    have unseen : ∀ j ≤ i, v j ≠ v i+h := by
      intro j le eq
      have := (progression_order v vinj d A dp pred (high i hT) m j eq).2 (by omega)
      omega
    have small := positiveChoice i h jp hp (fun j _ => absent j) unseen
    exact (cap i hU).elim (by omega) (by omega)
  have bounded (k : ℕ) : v (W+k) ≤ v W := by
    induction k with
    | zero => simp
    | succ k ih => exact (desc (W+k) (by omega)).trans ih
  obtain ⟨L,escape⟩ := leaves_interval v vinj 0 (v W)
  have := bounded L
  have := positive (W+L)
  exact (escape (W+L) (by omega)).elim (by omega) (by omega)

end KimberlingWalk

namespace KimberlingWalk
open OMA.S_oeis_a131389

/-- Step two always has candidates: a large enough jump exceeds all prior
differences and lands above every previous position. -/
theorem positive_candidates (A D : List ℤ) (x : ℤ) : Set.Nonempty {h : ℕ | 0 < h ∧
    (h : ℤ) ∉ D ∧ x+(h : ℤ) ∉ A} := by
  obtain ⟨M,ma⟩ := A.toFinset.finite_toSet.bddAbove
  obtain ⟨N,md⟩ := D.toFinset.finite_toSet.bddAbove
  obtain ⟨h,large⟩ := exists_nat_gt (max 0 (max N (M-x)))
  have gN : N < (h : ℤ) := (le_max_left ..).trans_lt ((le_max_right ..).trans_lt large)
  have gM : M-x < (h : ℤ) := (le_max_right ..).trans_lt ((le_max_right ..).trans_lt large)
  have g0 : (0 : ℤ) < h := (le_max_left ..).trans_lt large
  exact ⟨h,by exact_mod_cast g0,fun hD => (gN.not_ge (md (List.mem_toFinset.mpr hD))),
    fun hA => by have b := ma (List.mem_toFinset.mpr hA); omega⟩

theorem step_facts (A D : List ℤ) (x : ℤ) (hx : x = A.headD 0) : ∃ h : ℤ,
    step (A,D) = ((x+h)::A,h::D) ∧ h ∉ D ∧ x+h ∉ A ∧ (0 < h ∨ 1 < x+h) ∧
    (∀ b : ℤ, 1-x < b → b < 0 → b ∉ D → x+b ∉ A → b ≤ h ∧ h < 0) ∧
    (∀ b : ℤ, 0 < h → 0 < b → b ∉ D → x+b ∉ A → h ≤ b) := by
  classical
  subst x
  dsimp only [step,Prod.fst,Prod.snd]
  split
  next nonempty =>
    let S := (Finset.Ioo (1-A.headD 0) 0).filter (fun h => h ∉ D ∧ A.headD 0+h ∉ A)
    have hin := Finset.mem_filter.mp (S.max'_mem nonempty)
    have bounds := Finset.mem_Ioo.mp hin.1
    refine ⟨S.max' nonempty,rfl,hin.2.1,hin.2.2,Or.inr (by omega),?_,?_⟩
    · intro b l u free land
      exact ⟨S.le_max' b (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨l,u⟩,free,land⟩),bounds.2⟩
    · intro b pos
      omega
  next empty =>
    let P := {h : ℕ | 0 < h ∧ (h : ℤ) ∉ D ∧ A.headD 0+(h : ℤ) ∉ A}
    obtain ⟨pos,free,land⟩ := Nat.sInf_mem (positive_candidates A D (A.headD 0))
    refine ⟨(sInf P : ℕ),rfl,free,land,Or.inl (by exact_mod_cast pos),?_,?_⟩
    · intro b l u unused fresh
      exact (empty ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨l,u⟩,unused,fresh⟩⟩).elim
    · intro b _ pos unused fresh
      have castb : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg pos.le
      have mem : b.toNat ∈ P := ⟨by omega,by rwa [castb],by rwa [castb]⟩
      exact (show ((sInf P : ℕ) : ℤ) ≤ b.toNat by exact_mod_cast Nat.sInf_le mem).trans_eq castb

/-- Read the two new entries from the catalog state after one greedy move. -/

theorem state_facts (i : ℕ) :
    state (i+1) = (((state (i+1)).1.headD 0)::(state i).1,((state (i+1)).2.headD 0)::(state i).2) ∧
    ((state (i+1)).1.headD 0) = ((state i).1.headD 0) + ((state (i+1)).2.headD 0) ∧ ((state (i+1)).2.headD 0) ∉ (state i).2 ∧ ((state (i+1)).1.headD 0) ∉ (state i).1 ∧
    (0 < ((state (i+1)).2.headD 0) ∨ 1 < ((state (i+1)).1.headD 0)) ∧
    (∀ b : ℤ, 1-((state i).1.headD 0) < b → b < 0 → b ∉ (state i).2 → ((state i).1.headD 0)+b ∉ (state i).1 →
      b ≤ ((state (i+1)).2.headD 0) ∧ ((state (i+1)).2.headD 0) < 0) ∧
    (∀ b : ℤ, 0 < ((state (i+1)).2.headD 0) → 0 < b → b ∉ (state i).2 → ((state i).1.headD 0)+b ∉ (state i).1 →
      ((state (i+1)).2.headD 0) ≤ b) := by
  obtain ⟨h,eq,free,land,positive,neg,least⟩ := step_facts (state i).1 (state i).2 (((state i).1.headD 0)) rfl
  change state (i+1) = _ at eq
  simp only [eq, List.headD_cons, true_and]
  exact ⟨free,land,positive,neg,least⟩

theorem history (i : ℕ) (z : ℤ) :
    (z ∈ (state i).1 ↔ ∃ k ≤ i, ((state k).1.headD 0)=z) ∧
    (z ∈ (state i).2 ↔ z=0 ∨ ∃ k < i, ((state (k+1)).2.headD 0)=z) := by
  induction i with
  | zero => simp [state,eq_comm]
  | succ i ih =>
    obtain ⟨eq,_⟩ := state_facts i
    constructor
    · rw [show (state (i+1)).1 = ((state (i+1)).1.headD 0)::(state i).1 from congrArg Prod.fst eq]
      constructor
      · intro hm
        rcases List.mem_cons.mp hm with e|old
        · exact ⟨i+1,le_rfl,e.symm⟩
        · obtain ⟨k,le,e⟩ := ih.1.mp old
          exact ⟨k,by omega,e⟩
      · rintro ⟨k,le,e⟩
        rcases lt_or_eq_of_le le with lt|rfl
        · exact List.mem_cons.mpr (Or.inr (ih.1.mpr ⟨k,by omega,e⟩))
        · exact List.mem_cons.mpr (Or.inl e.symm)
    · rw [show (state (i+1)).2 = ((state (i+1)).2.headD 0)::(state i).2 from congrArg Prod.snd eq]
      constructor
      · intro hm
        rcases List.mem_cons.mp hm with e|old
        · exact Or.inr ⟨i,by omega,e.symm⟩
        · rcases ih.2.mp old with zero|⟨k,lt,e⟩
          · exact Or.inl zero
          · exact Or.inr ⟨k,by omega,e⟩
      · rintro (zero|⟨k,lt,e⟩)
        · exact List.mem_cons.mpr (Or.inr (ih.2.mpr (Or.inl zero)))
        · rcases lt_or_eq_of_le (show k ≤ i by omega) with lt|rfl
          · exact List.mem_cons.mpr (Or.inr (ih.2.mpr (Or.inr ⟨k,lt,e⟩)))
          · exact List.mem_cons.mpr (Or.inl e.symm)

end KimberlingWalk

namespace KimberlingWalk
open OMA.S_oeis_a131389


theorem distinct_visits : Function.Injective (fun i : ℕ => (state i).1.headD 0) := by
  have fresh (i k : ℕ) (lt : i < k) : ((state i).1.headD 0) ≠ ((state k).1.headD 0) := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    intro eq
    exact (state_facts t).2.2.2.1 ((history t _).1.mpr ⟨i,by omega,eq⟩)
  intro i k eq
  exact le_antisymm (le_of_not_gt fun lt => fresh k i lt eq.symm) (le_of_not_gt fun lt => fresh i k lt eq)

theorem distinct_jumps : Function.Injective (fun i : ℕ => (state (i+1)).2.headD 0) := by
  have fresh (i k : ℕ) (lt : i < k) : ((state (i+1)).2.headD 0) ≠ ((state (k+1)).2.headD 0) := by
    intro eq
    exact (state_facts k).2.2.1 ((history k _).2.mpr (Or.inr ⟨i,lt,eq⟩))
  intro i k eq
  exact le_antisymm (le_of_not_gt fun lt => fresh k i lt eq.symm) (le_of_not_gt fun lt => fresh i k lt eq)

theorem jump_nonzero (i : ℕ) : ((state (i+1)).2.headD 0) ≠ 0 := by
  intro eq
  exact (state_facts i).2.2.1 ((history i _).2.mpr (Or.inl eq))

theorem positive_visits (i : ℕ) : 0 < ((state i).1.headD 0) := by
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨_,move,_,_,pos,_⟩ := state_facts i
    rcases pos with pa|pa <;> omega

/-- Every negative value occurs in the catalog difference sequence. -/
theorem negative_range (z : ℤ) (neg : z < 0) : ∃ n : ℕ, 1 ≤ n ∧ d n = z := by
  have go := all_negative (fun i : ℕ => (state i).1.headD 0) (fun i : ℕ => (state (i+1)).2.headD 0) positive_visits distinct_visits distinct_jumps
    (fun i => (state_facts i).2.1)
  have unused (i : ℕ) (h : ℤ) (nz : h ≠ 0) (no : ∀ j < i, ((state (j+1)).2.headD 0) ≠ h) : h ∉ (state i).2 := by
    intro mem
    rcases (history i h).2.mp mem with zero|⟨j,lt,eq⟩
    · exact nz zero
    · exact no j lt eq
  have fresh (i : ℕ) (h : ℤ) (no : ∀ j ≤ i, ((state j).1.headD 0) ≠ ((state i).1.headD 0)+h) : ((state i).1.headD 0)+h ∉ (state i).1 := by
    intro mem
    obtain ⟨j,lt,eq⟩ := (history i _).1.mp mem
    exact no j lt eq
  obtain ⟨i,eq⟩ := go (fun i h small hn no old =>
    (state_facts i).2.2.2.2.2.1 h small hn (unused i h hn.ne no) (fresh i h old))
    (fun i h step pos no old => (state_facts i).2.2.2.2.2.2 h step pos
      (unused i h pos.ne' no) (fresh i h old)) (-z) (by omega)
  refine ⟨i+2,by omega,?_⟩
  change ((state (i+1)).2.headD 0) = z
  simpa using eq

theorem catalog_injective : Set.InjOn d {n : ℕ | 1 ≤ n} := by
  intro n hn m hm eq
  change 1 ≤ n at hn
  change 1 ≤ m at hm
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rcases i with _|i <;> rcases j with _|j
  · rfl
  · change 0 = ((state (j+1)).2.headD 0) at eq
    exact (jump_nonzero j eq.symm).elim
  · change ((state (i+1)).2.headD 0) = 0 at eq
    exact (jump_nonzero i eq).elim
  · change ((state (i+1)).2.headD 0) = ((state (j+1)).2.headD 0) at eq
    have := distinct_jumps eq
    omega

end KimberlingWalk

open KimberlingWalk

/-- With h absent, charge each long ascent to the earlier visit h above its source. -/
theorem count_ascents (T : ℕ) {h : ℤ} (hp : 0 < h)
    (miss : ∀ n : ℕ, 1 ≤ n → d n ≠ h) :
    (((range T).filter fun i => 0 < (state (i+1)).2.headD 0).card : ℤ) ≤
      h - 1 + (((range T).filter fun j =>
        h < (state j).1.headD 0 ∧ (state j).1.headD 0 - h ∉ (state j).1).card : ℤ) := by
  let v := fun i : ℕ => (state i).1.headD 0
  let jump := fun i : ℕ => (state (i+1)).2.headD 0
  let U := (range T).filter fun i => 0 < jump i
  let D := (range T).filter fun j => h < v j ∧ v j - h ∉ (state j).1
  change (U.card : ℤ) ≤ h - 1 + D.card
  let A := U.filter fun i => jump i < h
  let B := U.filter fun i => h ≤ jump i
  have hh : U ⊆ A ∪ B := by
    intro i hi
    rcases lt_or_ge (jump i) h with h1|h1
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hi,h1⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi,h1⟩))
  have hs : A.image jump ⊆ Ioo 0 h := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨h0,h1⟩ := mem_filter.mp hi
    exact mem_Ioo.mpr ⟨(mem_filter.mp h0).2,h1⟩
  have hb : B.image (fun i => v i + h) ⊆ D.image v := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨h0,h1⟩ := mem_filter.mp hi
    obtain ⟨ht,hu⟩ := mem_filter.mp h0
    have hit := mem_range.mp ht
    have hm : v i + h ∈ (state i).1 := by
      by_contra hf
      have hn : h ∉ (state i).2 := by
        intro hx
        rcases (history i h).2.mp hx with he|⟨j,_,he⟩
        · omega
        · exact miss (j+2) (by omega) he
      have hl : jump i ≤ h := (state_facts i).2.2.2.2.2.2 h hu hp hn hf
      exact miss (i+2) (by omega) (le_antisymm hl h1)
    obtain ⟨j,hj,hje⟩ := (history i _).1.mp hm
    change v j = v i + h at hje
    have pos : 0 < v i := positive_visits i
    refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (hj.trans_lt hit),by omega,?_⟩,hje⟩
    rw [hje,add_sub_cancel_right]
    intro h2
    obtain ⟨k,hk,hke⟩ := (history j _).1.mp h2
    have hki : k = i := distinct_visits hke
    have hhj : j ≠ i := by rintro rfl; omega
    omega
  have hx := (card_le_card hh).trans (card_union_le _ _)
  have hc := card_le_card hs
  have hd := (card_le_card hb).trans card_image_le
  have hi : Function.Injective jump := distinct_jumps
  have hv : Function.Injective (fun i => v i + h) :=
    fun _ _ he => distinct_visits (add_right_cancel he)
  rw [card_image_of_injective _ hi, Int.card_Ioo] at hc
  rw [card_image_of_injective _ hv] at hd
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a131389.main := by
  intro balance order
  refine ⟨fun _ _ => Set.mem_univ _,catalog_injective,?_⟩
  intro h _
  rcases lt_trichotomy h 0 with hn|hz|hp
  · exact negative_range h hn
  · exact ⟨1,by decide,hz.symm⟩
  obtain ⟨T,ht⟩ := order h hp
  have hu := balance T
  by_contra hm
  have hc := count_ascents T hp fun n h1 he => hm ⟨n,h1,he⟩
  omega

end OMA.R_oeis_a131389_R2
