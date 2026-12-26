import OMAReductions.R_oeis_a117150_R1

-- Reduction oeis-a117150.R1.H2.R1 of step oeis-a117150.R1.H2
-- Credit: @czm111111
-- Source: https://oeis.org/A117150 and https://oeis.org/A117149
-- Source: https://oeis.org/A094077

/-!
Count adjacent parities along the forward trajectory using only integer square
roots. Each distinct starting value in a prefix contributes its outgoing edge,
including the last value. The two prefixes need not have the same length.

On x ≥ 4, the potential x - 1 grows by at least 5/3 on even inputs and 2/3
on odd inputs. A mixed pair therefore contributes a factor 10/9. An even-even
pair improves this by 5/2, while an odd-odd pair costs a factor 5/2.
On a cycle the net loss allowed by H1 and H2 is at most one such factor per
ten pairs, which is impossible since (10/9)^10 > 5/2.
-/

namespace OMA.R_oeis_a117150_R1_H2_R1
open Finset OMA.S_oeis_a117150

/-- At least a fifth of the starting values give two consecutive evens. -/
def H1 : Prop :=
  let f := fun x : ℕ => Nat.sqrt (2*((x+1)/2)^2) + (if x%2 = 0 then x else 0)
  ∀ N : ℕ, ∃ n ≥ N,
    let s := (range n).image (fun i => f^[i] 4)
    s.card ≤ 5 * (s.filter fun x => x%2 = 0 ∧ f x%2 = 0).card

/-- At most three tenths of the starting values give two consecutive odds. -/
def H2 : Prop :=
  let f := fun x : ℕ => Nat.sqrt (2*((x+1)/2)^2) + (if x%2 = 0 then x else 0)
  ∀ N : ℕ, ∃ n ≥ N,
    let s := (range n).image (fun i => f^[i] 4)
    10 * (s.filter fun x => x%2 = 1 ∧ f x%2 = 1).card ≤ 3 * s.card

-- Credit: @vavo
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/reductions/oeis-a117150.R2.lean#L33-L193 (via LTS Wiki)
-- The next six lemmas are the Beatty evaluation of the greedy list from R2.
-- That argument credits @nijv and @para1lel (https://github.com/lefttosolve2/open-math-agents/pull/333438).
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

/-- A shifted lower bound, with equality possible at 4, 7 and 13. -/
lemma step_growth (x : ℕ) (hx : 4 ≤ x) :
    let y := Nat.sqrt (2*((x+1)/2)^2) + (if x%2 = 0 then x else 0)
    4 ≤ y ∧ (if x%2 = 0 then 5 else 2) * (x-1) ≤ 3 * (y-1) := by
  let k := (x+1)/2
  let z := Nat.sqrt (2*k^2)
  have h : 2*k^2 < (z+1)*(z+1) := Nat.lt_succ_sqrt _
  change 4 ≤ z + (if x%2 = 0 then x else 0) ∧
    (if x%2 = 0 then 5 else 2) * (x-1) ≤ 3 * (z + (if x%2 = 0 then x else 0) - 1)
  by_cases he : x%2 = 0
  · have h₁ : 3*z + 2 ≥ 4*k := by
      by_contra! hn
      have hh := Nat.mul_self_le_mul_self (show 3*(z+1) ≤ 4*k by omega)
      nlinarith
    rw [if_pos he, if_pos he]
    omega
  · have h₁ : 4*k ≤ 3*z + 1 := by
      by_cases hk : k < 5
      · have hl : 3 ≤ k := by omega
        by_cases hs : k = 3
        · have hb : 4 ≤ z := Nat.le_sqrt.mpr (by rw [hs]; norm_num)
          omega
        · have hb : 5 ≤ z := Nat.le_sqrt.mpr (by rw [show k = 4 by omega]; norm_num)
          omega
      by_contra! hn
      have hh := Nat.mul_self_le_mul_self (show 3*(z+1) ≤ 4*k + 1 by omega)
      nlinarith [Nat.mul_le_mul_left k (show 5 ≤ k by omega)]
    rw [if_neg he, if_neg he]
    omega

lemma strict_gain (n e o : ℕ) (hn : 0 < n) (he : n ≤ 5*e) (ho : 10*o ≤ 3*n) :
    (5/2 : ℚ)^o < (10/9 : ℚ)^n * (5/2 : ℚ)^e := by
  apply (pow_lt_pow_iff_left₀ (n := 10) (by positivity) (by positivity) (by decide)).mp
  calc
    _ = (5/2 : ℚ)^(o*10) := (pow_mul _ _ _).symm
    _ ≤ (5/2 : ℚ)^(n+e*10) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = (5/2 : ℚ)^n * ((5/2 : ℚ)^e)^10 := by rw [pow_add, pow_mul]
    _ < ((10/9 : ℚ)^10)^n * ((5/2 : ℚ)^e)^10 := by
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by norm_num) (by norm_num) hn.ne') (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm 10 n, pow_mul]

/-- On a finite invariant set the product of the two-step growth factors is at most one. -/
lemma cycle_bound (s : Finset ℕ) (f : ℕ → ℕ) (hs : ∀ x ∈ s, 4 ≤ x)
    (hf : Set.BijOn f ↑s ↑s)
    (hg : ∀ x ∈ s, (if x%2 = 0 then 5 else 2) * (x-1) ≤ 3 * (f x-1)) :
    (10/9 : ℚ)^s.card * (5/2 : ℚ)^(s.filter fun x => x%2 = 0 ∧ f x%2 = 0).card ≤
    (5/2 : ℚ)^(s.filter fun x => x%2 = 1 ∧ f x%2 = 1).card := by
  let w := fun x : ℕ => ((x-1 : ℕ) : ℚ)
  let E := fun x => x%2 = 0 ∧ f x%2 = 0
  let O := fun x => x%2 = 1 ∧ f x%2 = 1
  have step (x : ℕ) (h : x ∈ s) :
      (if x%2 = 0 then (5:ℚ) else 2) * w x ≤ 3 * w (f x) := by
    have ht := hg x h
    unfold w
    split_ifs at ht ⊢ <;> exact_mod_cast ht
  have two (x : ℕ) (h : x ∈ s) :
      ((10/9 : ℚ) * (if E x then 5/2 else 1)) * w x ≤
        (if O x then (5/2 : ℚ) else 1) * w (f (f x)) := by
    have h₁ := step x h
    have h₂ := step (f x) (hf.mapsTo h)
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one (f x) with hy | hy <;>
      norm_num [E, O, hx, hy] at h₁ h₂ ⊢ <;> linarith
  have perm (u : ℕ → ℚ) : ∏ x ∈ s, u (f x) = ∏ x ∈ s, u x :=
    prod_nbij f (fun _ h => hf.mapsTo h) hf.injOn hf.surjOn (fun _ _ => rfl)
  have hpos : 0 < ∏ x ∈ s, w x := by
    refine prod_pos fun x hx => ?_
    have := hs x hx
    exact Nat.cast_pos.mpr (by omega : 0 < x-1)
  have hprod := prod_le_prod (fun x _ => by
    show 0 ≤ ((10/9 : ℚ) * (if E x then 5/2 else 1)) * w x
    unfold w
    split <;> positivity) two
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib,
    perm (fun x => w (f x)), perm w,
    ← prod_filter E (fun _ => (5/2 : ℚ)), ← prod_filter O (fun _ => (5/2 : ℚ)),
    prod_const, prod_const, prod_const] at hprod
  exact le_of_mul_le_mul_right hprod hpos

theorem main : H1 → H2 → OMA.R_oeis_a117150_R1.H2 := by
  intro h₁ h₂
  rintro ⟨p, hp, hperiod⟩
  let f := fun x : ℕ => Nat.sqrt (2*((x+1)/2)^2) + (if x%2 = 0 then x else 0)
  let t := fun i : ℕ => f^[i] 4
  have succ (i : ℕ) : t (i+1) = f (t i) := Function.iterate_succ_apply' f i 4
  have orbit (i : ℕ) : 4 ≤ t i ∧ A094077^[i] 4 = t i := by
    induction i with
    | zero => exact ⟨le_rfl, rfl⟩
    | succ i ih =>
      rw [succ, Function.iterate_succ_apply', ih.2]
      exact ⟨(step_growth _ ih.1).1, formula (by have := ih.1; omega)⟩
  have per : Function.Periodic t p := fun i => by
    rw [← (orbit (i+p)).2, hperiod, (orbit i).2]
  let s := (range p).image t
  have mem (i : ℕ) : t i ∈ s :=
    mem_image.mpr ⟨i%p, mem_range.mpr (Nat.mod_lt _ hp), per.map_mod_nat i⟩
  have stable (n : ℕ) (hn : p ≤ n) : (range n).image t = s := by
    refine Subset.antisymm ?_ (image_subset_image (range_mono hn))
    intro y hy
    obtain ⟨i, -, rfl⟩ := mem_image.mp hy
    exact mem i
  have low : ∀ x ∈ s, 4 ≤ x := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    exact (orbit i).1
  have maps : Set.MapsTo f ↑s ↑s := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    rw [← succ]
    exact mem _
  have bij : Set.BijOn f ↑s ↑s := by
    apply (s.finite_toSet.surjOn_iff_bijOn_of_mapsTo maps).mp
    intro y hy
    obtain ⟨i, -, rfl⟩ := mem_image.mp hy
    exact ⟨t (i+p-1), mem _, by rw [← succ, Nat.sub_add_cancel (by omega), per i]⟩
  obtain ⟨m, hm, he⟩ := h₁ p
  obtain ⟨n, hn, ho⟩ := h₂ p
  change ((range m).image t).card ≤
    5 * (((range m).image t).filter fun x => x%2 = 0 ∧ f x%2 = 0).card at he
  change 10 * (((range n).image t).filter fun x => x%2 = 1 ∧ f x%2 = 1).card ≤
    3 * ((range n).image t).card at ho
  rw [stable m hm] at he
  rw [stable n hn] at ho
  have hpos : 0 < s.card := card_pos.mpr ⟨_, mem 0⟩
  exact (strict_gain _ _ _ hpos he ho).not_ge
    (cycle_bound s f low bij fun x hx => (step_growth x (low x hx)).2)

end OMA.R_oeis_a117150_R1_H2_R1
