import OMAStatements.S_oeis_a117150

-- Credit: @vavo
/-!
Source: https://oeis.org/A117150
The even terms in a finite orbit through 4 would have frequency close to
log(2)/(2 log(1+√2)). The error in the logarithmic product is at most
log(1 + p/4) for p distinct values. A chain of 100 forward images
(including 4) makes the lower bound strictly greater than 35 percent.

The two hypotheses bound the shares of the two even residue classes
among distinct values of arbitrarily long inverse prefixes. The prefixes
may be different. In a finite orbit both sets of values stabilize.

Beatty split from @nijv (desk #558662). The proof of the Beatty formula
adapts @para1lel's argument for the forward sequence in
https://github.com/lefttosolve2/open-math-agents/pull/333438 to the list state.
-/

namespace OMA.R_oeis_a117150_R2
open Finset OMA.S_oeis_a117150

def H1 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N,
    let s := (range n).image a
    5 * (s.filter fun x => x % 4 = 0).card ≤ s.card

def H2 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N,
    let s := (range n).image a
    20 * (s.filter fun x => x % 4 = 2).card ≤ 3 * s.card

open scoped symmDiff

lemma beatty_lo (k : ℕ) :
    beattySeq (Real.sqrt 2) k = (Nat.sqrt (2*k^2) : ℤ) := by
  rw [beattySeq, Int.floor_eq_iff]
  push_cast
  have he : ((k : ℝ) * Real.sqrt 2)^2 = 2 * (k : ℝ)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), mul_comm]
  have hl : (↑(Nat.sqrt (2*k^2)) : ℝ) * ↑(Nat.sqrt (2*k^2)) ≤ 2 * (k : ℝ)^2 := by
    exact_mod_cast Nat.sqrt_le (2*k^2)
  have hu : 2 * (k : ℝ)^2 < (↑(Nat.sqrt (2*k^2)) + (1 : ℝ)) * (↑(Nat.sqrt (2*k^2)) + 1) := by
    exact_mod_cast Nat.lt_succ_sqrt (2*k^2)
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hl, he]
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    nlinarith only [hu, he]

lemma beatty_hi (k : ℕ) :
    beattySeq (Real.sqrt 2 + 2) k = ((Nat.sqrt (2*k^2) + 2*k : ℕ) : ℤ) := by
  have h := beatty_lo k
  unfold beattySeq at *
  rw [show ((k : ℤ) : ℝ) * (Real.sqrt 2 + 2) =
      ((k : ℤ) : ℝ) * Real.sqrt 2 + ((2*k : ℕ) : ℝ) by push_cast; ring,
    Int.floor_add_natCast, h, Nat.cast_add]

lemma beatty_split :
    let L := fun k : ℕ => Nat.sqrt (2*k^2)
    ∀ x : ℕ, 0 < x →
      ((∃ k > 0, L k = x) ∧ ¬∃ k > 0, L k + 2*k = x) ∨
      ((∃ k > 0, L k + 2*k = x) ∧ ¬∃ k > 0, L k = x) := by
  intro L x hx
  have hc : Real.HolderConjugate (Real.sqrt 2) (Real.sqrt 2 + 2) := by
    rw [Real.holderConjugate_iff]
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    constructor
    · nlinarith [Real.sqrt_nonneg 2]
    · field_simp
      nlinarith
  have hi : (x : ℤ) ∈ {beattySeq (Real.sqrt 2) k | k > 0} ∆
      {beattySeq (Real.sqrt 2 + 2) k | k > 0} := by
    rw [Irrational.beattySeq_symmDiff_beattySeq_pos hc irrational_sqrt_two]
    change (0:ℤ) < x
    omega
  have conv : ∀ (r : ℝ) (f : ℕ → ℕ), (∀ k : ℕ, beattySeq r k = (f k : ℤ)) →
      ((x : ℤ) ∈ {beattySeq r k | k > 0} ↔ ∃ k > 0, f k = x) := by
    intro r f hr
    constructor
    · rintro ⟨k,hk,h⟩
      refine ⟨k.toNat, by omega, ?_⟩
      have he := hr k.toNat
      rw [Int.toNat_of_nonneg hk.le, h] at he
      omega
    · rintro ⟨k,hk,rfl⟩
      exact ⟨k, by omega, hr k⟩
  simpa only [Set.mem_symmDiff, conv _ L beatty_lo, conv _ (fun k => L k + 2*k) beatty_hi] using hi

lemma lo_increasing : StrictMono (fun k : ℕ => Nat.sqrt (2*k^2)) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h := Nat.sqrt_le (2*k^2)
  have ha : Nat.sqrt (2*k^2) ≤ 2*k := by nlinarith
  by_contra! he
  have hu := Nat.lt_succ_sqrt (2*(k+1)^2)
  nlinarith [Nat.mul_self_le_mul_self (Nat.succ_le_succ he)]

lemma state_pair (k : ℕ) :
    let st := fun n : ℕ => ((build n).getLastD 0, (build n).toFinset)
    let L := fun j : ℕ => Nat.sqrt (2*j^2)
    (st (2*k)).1 = L (k+1) ∧ (st (2*k+1)).1 = L (k+1) + 2*(k+1) ∧
    ∀ x, x ∈ (st (2*k+1)).2 ↔
      ∃ j, 0 < j ∧ j ≤ k+1 ∧ (L j = x ∨ L j + 2*j = x) := by
  intro st L
  have st_zero : st 0 = (1, {1}) := by simp [st, build]

  have st_succ (m : ℕ) :
      st (m + 1) =
        let p := st m
        let v := if (m + 2) % 2 = 0 then p.1 + (m + 2) else sInf {x : ℕ | 0 < x ∧ x ∉ p.2}
        (v, insert v p.2) := by
    have hl : (build m).length = m + 1 := by
      induction m with
      | zero => simp [build]
      | succ n ih => rw [build, step]; split <;> simp [ih]
    simp only [st, build, step, hl, List.mem_toFinset]
    split <;> simp
  have mono : StrictMono L := lo_increasing
  induction k with
  | zero =>
    have h0 : st 0 = (1,{1}) := by rw [st_zero]
    have h1 : st 1 = (3,{3,1}) := by rw [st_succ, h0]; rfl
    have hl : L 1 = 1 := by
      apply le_antisymm
      · exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide))
      · exact Nat.le_sqrt.mpr (by decide)
    simp only [Nat.mul_zero, h0, h1, Nat.zero_add, hl, mem_insert, mem_singleton]
    refine ⟨trivial, trivial, fun x => ⟨fun h => ⟨1, by decide, by decide, ?_⟩, ?_⟩⟩
    · omega
    · rintro ⟨j,hj,hk,he⟩
      have : j = 1 := by omega
      subst j
      omega
  | succ k ih =>
    let S := (st (2*k+1)).2
    have hpos : 0 < L (k+2) := Nat.zero_le _ |>.trans_lt (mono (show 0 < k+2 by omega))
    have miss : L (k+2) ∉ S := by
      intro h
      obtain ⟨j,hj,hle,he⟩ := (ih.2.2 _).mp h
      rcases he with he | he
      · exact (mono (show j < k+2 by omega)).ne he
      · rcases beatty_split (L (k+2)) hpos with ⟨_,h⟩ | ⟨_,h⟩
        · exact h ⟨j,hj,he⟩
        · exact h ⟨k+2,by omega,rfl⟩
    have cover : ∀ x, 0 < x → x < L (k+2) → x ∈ S := by
      intro x hx hlt
      apply (ih.2.2 x).mpr
      rcases beatty_split x hx with ⟨⟨j,hj,he⟩,_⟩ | ⟨⟨j,hj,he⟩,_⟩
      · have hjk : j < k+2 := mono.lt_iff_lt.mp (lt_of_eq_of_lt he hlt)
        exact ⟨j,hj,by omega, Or.inl he⟩
      · change L j + 2*j = x at he
        have hjk : j < k+2 := mono.lt_iff_lt.mp (by omega)
        exact ⟨j,hj,by omega, Or.inr he⟩
    have mex : sInf {x : ℕ | 0 < x ∧ x ∉ S} = L (k+2) := by
      let P := {x : ℕ | 0 < x ∧ x ∉ S}
      have hm : L (k+2) ∈ P := ⟨hpos,miss⟩
      have ha := Nat.sInf_mem (show P.Nonempty from ⟨_,hm⟩)
      exact le_antisymm (Nat.sInf_le hm) (le_of_not_gt (fun e => ha.2 (cover _ ha.1 e)))
    have hodd : st (2*(k+1)) = (L (k+2), insert (L (k+2)) S) := by
      rw [show 2*(k+1) = (2*k+1)+1 by omega, st_succ]
      simp only [show ¬(2*k+1+2)%2 = 0 by omega, if_false]
      change (sInf {x : ℕ | 0 < x ∧ x ∉ S}, insert (sInf {x : ℕ | 0 < x ∧ x ∉ S}) S) = _
      rw [mex]
    have heven : st (2*(k+1)+1) =
        (L (k+2) + 2*(k+2), insert (L (k+2) + 2*(k+2)) (insert (L (k+2)) S)) := by
      rw [st_succ, hodd]
      simp only [show (2*(k+2))%2 = 0 by omega, if_true, show 2*(k+1)+2 = 2*(k+2) by omega]
    rw [hodd, heven]
    refine ⟨rfl,rfl,fun x => ?_⟩
    simp only [mem_insert, S, ih.2.2]
    constructor
    · rintro (he|he|⟨j,hj,hle,h⟩)
      · exact ⟨k+2,by omega,le_rfl,Or.inr he.symm⟩
      · exact ⟨k+2,by omega,le_rfl,Or.inl he.symm⟩
      · exact ⟨j,hj,by omega,h⟩
    · rintro ⟨j,hj,hle,h⟩
      by_cases e : j = k+2
      · subst j; omega
      · exact Or.inr (Or.inr ⟨j,hj,by omega,h⟩)

lemma formula {x : ℕ} (hx : 0 < x) :
    A094077 x = Nat.sqrt (2*((x+1)/2)^2) + (if x%2 = 0 then x else 0) := by
  unfold A094077
  by_cases h : x%2 = 0
  · let k := x/2-1
    have hr : (build (2*k+1)).getLastD 0 = Nat.sqrt (2*(k+1)^2) + 2*(k+1) := (state_pair k).2.1
    rw [if_pos h, show x-1 = 2*k+1 by dsimp [k]; omega, hr]
    rw [show (x+1)/2 = k+1 by dsimp [k]; omega, show 2*(k+1) = x by dsimp [k]; omega]
  · let k := x/2
    have hr : (build (2*k)).getLastD 0 = Nat.sqrt (2*(k+1)^2) := (state_pair k).1
    rw [if_neg h, Nat.add_zero, show x-1 = 2*k by dsimp [k]; omega, hr]
    rw [show (x+1)/2 = k+1 by dsimp [k]; omega]

lemma pre (m : ℕ) (hm : 0 < m) : ∃ k : ℕ, 0 < k ∧ A094077 k = m := by
  rcases beatty_split m hm with ⟨⟨j,hj,hl⟩,_⟩ | ⟨⟨j,hj,hh⟩,_⟩
  · refine ⟨2*j-1, by omega, ?_⟩
    rw [formula (by omega), if_neg (by omega), Nat.add_zero, show (2*j-1+1)/2=j by omega]
    exact hl
  · refine ⟨2*j, by omega, ?_⟩
    rw [formula (by omega), if_pos (by omega), show (2*j+1)/2=j by omega]
    exact hh

lemma valid (n : ℕ) : 4 ≤ a n ∧ A094077 (a (n+1)) = a n := by
  have h : ∀ j : ℕ, 4 ≤ a j := by
    intro j
    induction j with
    | zero => rw [a]
    | succ j ih =>
      have hm : 0 < a (j+1) ∧ A094077 (a (j+1)) = a j := by
        rw [a]
        exact Nat.sInf_mem (s := {k | 0 < k ∧ A094077 k = a j}) (pre (a j) (by omega))
      obtain ⟨hp,he⟩ := hm
      have hb : 4 ≤ A094077 (a (j+1)) := he.symm ▸ ih
      rw [formula hp] at hb
      generalize a (j+1) = m at *
      by_contra! hc
      interval_cases m <;> norm_num at hb
  refine ⟨h n, ?_⟩
  have ht := h n
  rw [a]
  exact (Nat.sInf_mem (s := {k | 0 < k ∧ A094077 k = a n}) (pre (a n) (by omega))).2

lemma bounds (x : ℕ) (hx : 4 ≤ x) :
    (Real.sqrt 2 / 2 + if x % 2 = 0 then 1 else 0) * x ≤ (A094077 x : ℝ) + 1 ∧ (A094077 x : ℝ) ≤ (Real.sqrt 2 / 2 + if x % 2 = 0 then 1 else 0) * (x + 1 : ℝ) := by
  let k := (x+1)/2
  let q := Nat.sqrt (2*k^2)
  have he : ((k : ℝ) * Real.sqrt 2)^2 = 2 * (k : ℝ)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), mul_comm]
  have hl : (q : ℝ) * q ≤ 2 * (k : ℝ)^2 := by exact_mod_cast Nat.sqrt_le (2*k^2)
  have hu : 2 * (k : ℝ)^2 < ((q : ℝ)+1) * (q+1) := by exact_mod_cast Nat.lt_succ_sqrt (2*k^2)
  have l : (q : ℝ) ≤ k * Real.sqrt 2 :=
    le_of_sq_le_sq (by nlinarith [hl, he]) (by positivity)
  have u : (k : ℝ) * Real.sqrt 2 ≤ (q : ℝ)+1 :=
    le_of_sq_le_sq (by nlinarith [hu, he]) (by positivity)
  rw [formula (by omega)]
  change (Real.sqrt 2 / 2 + if x % 2 = 0 then 1 else 0) * x ≤ ((q + if x%2=0 then x else 0 : ℕ) : ℝ) + 1 ∧
    ((q + if x%2=0 then x else 0 : ℕ) : ℝ) ≤ (Real.sqrt 2 / 2 + if x % 2 = 0 then 1 else 0) * (x + 1 : ℝ)
  by_cases e : x%2 = 0
  · have hk : (x : ℝ) = 2 * k := by exact_mod_cast (show x = 2*k by dsimp [k]; omega)
    simp only [if_pos e, Nat.cast_add, hk]
    constructor <;> nlinarith [Real.sqrt_nonneg 2]
  · have hk : (x : ℝ) + 1 = 2 * k := by exact_mod_cast (show x+1 = 2*k by dsimp [k]; omega)
    simp only [if_neg e, add_zero]
    rw [show (x : ℝ) = 2*k - 1 by linarith]
    constructor <;> nlinarith [Real.sqrt_nonneg 2]

lemma stretch (s : Finset ℕ) (hs : ∀ x ∈ s, 4 ≤ x) :
    4 * (∏ x ∈ s, ((x : ℝ) + 1)) ≤ (s.card + 4 : ℝ) * ∏ x ∈ s, (x : ℝ) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert m s hmax ih =>
    have hn : m ∉ s := fun h => lt_irrefl _ (hmax m h)
    have h4 := hs m (mem_insert_self ..)
    have hsub : s ⊆ Ico 4 m := fun x hx =>
      mem_Ico.mpr ⟨hs x (mem_insert_of_mem hx), hmax x hx⟩
    have hc := card_le_card hsub
    rw [Nat.card_Ico] at hc
    have hm : (s.card : ℝ) + 4 ≤ m := by exact_mod_cast (show s.card + 4 ≤ m by omega)
    have hi := ih (fun x hx => hs x (mem_insert_of_mem hx))
    rw [prod_insert hn, prod_insert hn, card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    calc
      _ = ((m : ℝ) + 1) * (4 * ∏ x ∈ s, ((x : ℝ) + 1)) := by ring
      _ ≤ ((m : ℝ) + 1) * ((s.card + 4 : ℝ) * ∏ x ∈ s, (x : ℝ)) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
      _ = (((m : ℝ)+1) * (s.card+4)) * ∏ x ∈ s, (x : ℝ) := by ring
      _ ≤ (((s.card : ℝ)+1+4) * m) * ∏ x ∈ s, (x : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring

lemma cycle_band (s : Finset ℕ) (hs : ∀ x ∈ s, 4 ≤ x)
    (f : ℕ → ℕ) (hf : Set.BijOn f ↑s ↑s) (b : ℕ → ℝ)
    (hb : ∀ x ∈ s, 0 ≤ b x)
    (hlo : ∀ x ∈ s, b x * x ≤ (f x : ℝ) + 1)
    (hhi : ∀ x ∈ s, (f x : ℝ) ≤ b x * (x + 1 : ℝ)) :
    4 ≤ (s.card + 4 : ℝ) * (∏ x ∈ s, b x) ∧
    4 * (∏ x ∈ s, b x) ≤ (s.card + 4 : ℝ) := by
  have hperm : ∀ g : ℕ → ℝ, ∏ x ∈ s, g (f x) = ∏ x ∈ s, g x := by
    intro g
    exact prod_bij (fun x _ => f x) (fun x h => hf.mapsTo h)
      (fun _ h _ h' eq => hf.injOn h h' eq)
      (fun y h => by obtain ⟨x,hx,he⟩ := hf.surjOn h; exact ⟨x,hx,he⟩) (fun _ _ => rfl)
  have hp : 0 < ∏ x ∈ s, (x : ℝ) := prod_pos fun x h => by
    exact_mod_cast (show 0 < x by have := hs x h; omega)
  have h₁ := prod_le_prod (fun x h => mul_nonneg (hb x h) (Nat.cast_nonneg x)) hlo
  have h₂ := prod_le_prod (fun x _ => Nat.cast_nonneg (f x)) hhi
  rw [prod_mul_distrib, hperm (fun x => (x : ℝ) + 1)] at h₁
  rw [prod_mul_distrib, hperm (fun x => (x : ℝ))] at h₂
  have hs' := stretch s hs
  constructor
  · apply le_of_mul_le_mul_right _ hp
    have aux := mul_le_mul_of_nonneg_left hs' (prod_nonneg hb)
    linarith only [aux, h₂]
  · apply le_of_mul_le_mul_right _ hp
    linarith only [h₁, hs']
theorem return_band {p : ℕ} (hp : 0 < p) (he : a p = 4) :
    let s := (range p).image a
    4 ≤ (s.card + 4 : ℝ) * (∏ x ∈ s, (Real.sqrt 2 / 2 + if x % 2 = 0 then 1 else 0)) ∧
    4 * (∏ x ∈ s, (Real.sqrt 2 / 2 + if x % 2 = 0 then 1 else 0)) ≤ (s.card + 4 : ℝ) := by
  intro s
  have cyc : a p = a 0 := by rw [he, a]
  have hs : ∀ x ∈ s, 4 ≤ x := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (valid i).1
  have maps : Set.MapsTo A094077 ↑s ↑s := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    cases i with
    | zero =>
      rw [← cyc, show p = p-1+1 from by omega, (valid _).2]
      exact mem_image.mpr ⟨p-1,mem_range.mpr (by omega),rfl⟩
    | succ i =>
      rw [(valid i).2]
      exact mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
  have bij : Set.BijOn A094077 ↑s ↑s := by
    apply (s.finite_toSet.surjOn_iff_bijOn_of_mapsTo maps).mp
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    refine ⟨a (i+1), ?_, (valid i).2⟩
    by_cases h : i+1 < p
    · exact mem_image.mpr ⟨i+1,mem_range.mpr h,rfl⟩
    · rw [show i+1=p by omega,cyc]
      exact mem_image.mpr ⟨0,mem_range.mpr hp,rfl⟩
  exact cycle_band s hs _ bij (fun x : ℕ => Real.sqrt 2 / 2 + if x % 2 = 0 then 1 else 0) (fun x _ => by split <;> positivity)
    (fun x h => (bounds x (hs x h)).1) (fun x h => (bounds x (hs x h)).2)

lemma factor_rate (s : Finset ℕ) :
    ∏ x ∈ s, (Real.sqrt 2 / 2 + if x % 2 = 0 then 1 else 0) = (Real.sqrt 2 / 2) ^ s.card *
      (1 + Real.sqrt 2) ^ (s.filter fun x => x % 2 = 0).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hn ih =>
    rw [prod_insert hn, card_insert_of_notMem hn, ih, filter_insert, pow_succ]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp [hn]), pow_succ]
      have he : Real.sqrt 2 / 2 + 1 = Real.sqrt 2 / 2 * (1 + Real.sqrt 2) := by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      rw [he];ring
    · ring

theorem frequency {p : ℕ} (hp : 0 < p) (he : a p = 4) :
    let s := (range p).image a
    let e := (s.filter fun x => x % 2 = 0).card
    |(e : ℝ) * Real.log (1 + Real.sqrt 2) - s.card * Real.log 2 / 2| ≤
      Real.log (1 + (s.card : ℝ)/4) := by
  intro s e
  have hb : 4 ≤ (s.card + 4 : ℝ) * (∏ x ∈ s, (Real.sqrt 2 / 2 + if x % 2 = 0 then 1 else 0)) ∧
      4 * (∏ x ∈ s, (Real.sqrt 2 / 2 + if x % 2 = 0 then 1 else 0)) ≤ (s.card + 4 : ℝ) := return_band hp he
  rw [factor_rate] at hb
  let t := (Real.sqrt 2 / 2) ^ s.card * (1 + Real.sqrt 2) ^ e
  have ht : 0 < t := by unfold t; positivity
  have hlog : Real.log t = (e : ℝ) * Real.log (1 + Real.sqrt 2) -
      s.card * Real.log 2 / 2 := by
    unfold t
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_div (by positivity) (by positivity), Real.log_sqrt (by norm_num)]
    ring
  rw [← hlog, abs_le]
  change 4 ≤ (s.card + 4 : ℝ) * t ∧ 4 * t ≤ (s.card + 4 : ℝ) at hb
  constructor
  · rw [neg_le, ← Real.log_inv]
    apply Real.log_le_log (by positivity)
    rw [inv_le_iff_one_le_mul₀ ht]
    nlinarith [hb.1]
  · exact Real.log_le_log ht (by linarith [hb.2])

lemma cutoff (n e : ℕ) (hn : 100 ≤ n) (he : 20 * e ≤ 7 * n) :
    Real.log (1 + (n : ℝ)/4) <
      |(e : ℝ) * Real.log (1 + Real.sqrt 2) - n * Real.log 2 / 2| := by
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have he' : 20 * (e:ℝ) ≤ 7 * n := by exact_mod_cast he
  have hr : Real.log (1 + Real.sqrt 2) < 0.886 := by
    apply (Real.log_lt_iff_lt_exp (by positivity)).mpr
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.886) 6)
    norm_num [Finset.sum_range_succ, Nat.factorial]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h32 : Real.log 32 < 3.5 := by
    rw [show (32:ℝ) = 2^5 by norm_num,Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hu := Real.log_le_sub_one_of_pos (show (0:ℝ) < (1 + (n:ℝ)/4)/32 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at hu
  apply lt_of_lt_of_le _ (neg_le_abs _)
  nlinarith only [hu, h32, hn', he',
    mul_le_mul_of_nonneg_left hr.le (Nat.cast_nonneg (α := ℝ) e),
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) n)]

lemma many (s : Finset ℕ) (h4 : 4 ∈ s) (h : Set.MapsTo A094077 ↑s ↑s) : 100 ≤ s.card := by
  let edge := fun x y : ℕ =>
    let k := (x+1)/2
    let d := if x%2=0 then x else 0
    let q := y-d
    0 < x ∧ d ≤ y ∧ q*q ≤ 2*k^2 ∧ 2*k^2 < (q+1)*(q+1)
  have step' : ∀ x y, edge x y → A094077 x = y := by
    intro x y he
    dsimp [edge] at he
    obtain ⟨hx,hd,hlo,hhi⟩ := he
    rw [formula hx, show Nat.sqrt (2*((x+1)/2)^2) = y - (if x%2=0 then x else 0) from
      le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr hhi)) (Nat.le_sqrt.mpr hlo)]
    omega
  have walk : ∀ (l : List ℕ) (x : ℕ), x ∈ s → (x :: l).IsChain edge → (x :: l).toFinset ⊆ s := by
    intro l
    induction l with
    | nil => intro x hx _; simpa using hx
    | cons y l ih =>
      intro x hx hc
      obtain ⟨he,ht⟩ := List.isChain_cons_cons.mp hc
      have hy : y ∈ s := step' x y he ▸ (show A094077 x ∈ s from h hx)
      rw [List.toFinset_cons]
      exact insert_subset hx (ih y hy ht)
  let tail : List ℕ := [6, 10, 17, 12, 20, 34, 58, 99, 70, 119, 84, 143, 101, 72, 122, 208, 355, 251, 178, 303, 214, 365, 258, 440, 751, 531, 376, 641, 453, 321, 227, 161, 114, 194, 331, 234, 399, 282, 481, 340, 580, 990, 1690, 2885, 2040, 3482, 5944, 10147, 7175, 5074, 8661, 6124, 10454, 17846, 30465, 21542, 36774, 62777, 44390, 75778, 129361, 91472, 156152, 266568, 455060, 776836, 1326142, 2263866, 3864661, 2732728, 4665058, 7963752, 13594975, 9613099, 6797488, 11604037, 8205293, 5802019, 4102647, 2901010, 4952333, 3501828, 5977994, 10205074, 17421151, 12318614, 21029189, 14869882, 25384476, 43334011, 30641773, 21667006, 36987892, 63142281, 44648335, 31571141, 22324168, 38109738, 65057392]
  have hc : (4::tail).IsChain edge := by
    unfold tail edge
    decide +kernel
  have hn : (4::tail).Nodup := by
    unfold tail
    decide +kernel
  have hcard := card_le_card (walk tail 4 h4 hc)
  rw [List.toFinset_card_of_nodup hn] at hcard
  exact hcard

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a117150.main := by
  rintro h₀ h₂ ⟨p, hp, h⟩
  let s := (range p).image a
  have h4 : 4 ∈ s := mem_image.mpr ⟨0, mem_range.mpr hp, by rw [a]⟩
  have cyc : a p = 4 := by simpa only [zero_add, show a 0 = 4 by rw [a]] using h 0
  have maps : Set.MapsTo A094077 ↑s ↑s := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    cases i with
    | zero =>
      have hlast : a 0 = a (p-1+1) := by rw [show p-1+1=p by omega,cyc,a]
      rw [hlast, (valid _).2]
      exact mem_image.mpr ⟨p-1,mem_range.mpr (by omega),rfl⟩
    | succ i =>
      rw [(valid i).2]
      exact mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
  have covered (i : ℕ) : a i ∈ s := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < p
      · exact mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
      · rw [show a i = a (i-p) from by simpa [Nat.sub_add_cancel (le_of_not_gt hi)] using h (i-p)]
        exact ih (i-p) (by omega)
  have stable (n : ℕ) (hn : p ≤ n) : (range n).image a = s := by
    apply Subset.antisymm _ (image_subset_image (range_mono hn))
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact covered i
  obtain ⟨u,hu,h0⟩ := h₀ p
  obtain ⟨v,hv,h2⟩ := h₂ p
  dsimp only at h0 h2
  rw [stable u hu] at h0
  rw [stable v hv] at h2
  have hsub : (s.filter fun x => x%2=0) ⊆
      (s.filter fun x => x%4=0) ∪ (s.filter fun x => x%4=2) := by
    intro x hx
    simp only [mem_filter, mem_union] at hx ⊢
    obtain ⟨hs,heven⟩ := hx
    rcases (show x%4 = 0 ∨ x%4 = 2 by omega) with h | h
    · exact Or.inl ⟨hs,h⟩
    · exact Or.inr ⟨hs,h⟩
  have he := (card_le_card hsub).trans (card_union_le _ _)
  exact (not_lt_of_ge (frequency hp cyc)) (cutoff s.card (s.filter fun x => x%2=0).card
    (many s h4 maps) (by omega))

end OMA.R_oeis_a117150_R2
