import OMAReductions.R_Green97_green_97_variants_simkin_R1
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! Simkin upper bound. Combine the finite entropy estimate of @bigdegenenergy
    (simkin.R3.H1) with the dual certificate of @para1lel (simkin.R3.H4).
    The same profile works for both, so neither a limit nor a minimizer is needed. -/

open Filter Green97
namespace QueensUpper
private def EntropyBound : Prop :=
  let S : Set ℝ := {c | ∃ m : ℕ, 0 < m ∧ ∃ p : Fin m → Fin m → ℝ,
    let d := fun k : ℕ => 1 - ∑ i, ∑ j, if i.val + j.val = k then p i j else 0
    (∀ i j, 0 < p i j) ∧ (∀ i, ∑ j, p i j = 1) ∧ (∀ j, ∑ i, p i j = 1) ∧
    (∀ i j, p i (Fin.rev j) = p i j) ∧ (∀ k, 0 < d k) ∧
    c = 3 + ((∑ i, ∑ j, p i j * Real.log (m * p i j)) +
      2 * ∑ k ∈ Finset.range (2*m), d k * Real.log (d k)) / m}
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ c ∈ S,
    c ≤ Real.log n - Real.log (numQueens n) / n + ε
private def DualBound : Prop :=
  let S : Set ℝ := {c | ∃ m : ℕ, 0 < m ∧ ∃ p : Fin m → Fin m → ℝ,
    let d := fun k : ℕ => 1 - ∑ i, ∑ j, if i.val + j.val = k then p i j else 0
    (∀ i j, 0 < p i j) ∧ (∀ i, ∑ j, p i j = 1) ∧ (∀ j, ∑ i, p i j = 1) ∧
    (∀ i j, p i (Fin.rev j) = p i j) ∧ (∀ k, 0 < d k) ∧
    c = 3 + ((∑ i, ∑ j, p i j * Real.log (m * p i j)) +
      2 * ∑ k ∈ Finset.range (2*m), d k * Real.log (d k)) / m}
  ∀ c ∈ S, 1.941 ≤ c
section
open Finset hiding diag
open Real Filter Green97
open scoped BigOperators
namespace QueensEntropy
noncomputable section

variable {Ω I : Type} [LinearOrder I]

def charge (a b : Prop) [Decidable a] [Decidable b] (z : ℝ) :=
  (if a then z else 0) - (if b then log z else 0)

/-- Sequential binary coding. An unavailable bit is known to be zero for free. -/
theorem kraft (A B : I → Ω → Prop) [∀ i x, Decidable (A i x)]
    [∀ i x, Decidable (B i x)] (z : I → ℝ) (hz : ∀ i, 0 < z i)
    (hb : ∀ i x, B i x → A i x) (s : Finset I) (t : Finset Ω)
    (ha : ∀ i ∈ s, ∀ x ∈ t, ∀ y ∈ t, (∀ j ∈ s, j < i → (B j x ↔ B j y)) → (A i x ↔ A i y))
    (hin : ∀ x ∈ t, ∀ y ∈ t, (∀ i ∈ s, B i x ↔ B i y) → x = y) :
    ∑ x ∈ t, exp (-(∑ i ∈ s, charge (A i x) (B i x) (z i))) ≤ 1 := by
  classical
  induction s using Finset.induction_on_min generalizing t with
  | empty =>
    have h : t.card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy => hin x hx y hy (by simp))
    simpa using (show (t.card : ℝ) ≤ 1 by exact_mod_cast h)
  | @insert i s hi ih =>
    have hni : i ∉ s := fun h => (hi i h).false
    rcases t.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
    · simp
    let f x := exp (-(∑ j ∈ s, charge (A j x) (B j x) (z j)))
    have hsub (v : Finset Ω) (hv : v ⊆ t) (h : ∀ x ∈ v, ∀ y ∈ v, B i x ↔ B i y) :
        ∑ x ∈ v, f x ≤ 1 := by
      apply ih v
      · intro j hj x hx y hy hxy
        apply ha j (mem_insert_of_mem hj) x (hv hx) y (hv hy)
        intro k hk hk'
        rcases mem_insert.mp hk with rfl | hk
        · exact h x hx y hy
        exact hxy k hk hk'
      · intro x hx y hy hxy
        apply hin x (hv hx) y (hv hy)
        intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · exact h x hx y hy
        exact hxy k hk
    have hA (x) (hx : x ∈ t) : A i x ↔ A i u := by
      apply ha i (mem_insert_self ..) x hx u hu
      intro j hj hji
      rcases mem_insert.mp hj with rfl | hj
      · exact (lt_irrefl _ hji).elim
      exact (hi j hj).not_gt.elim hji
    by_cases h : A i u
    · rw [← sum_filter_add_sum_filter_not t (B i)]
      have h₁ := hsub (t.filter (B i)) (filter_subset ..) (by simp_all only [mem_filter]; tauto)
      have h₀ := hsub (t.filter (fun x => ¬ B i x)) (filter_subset ..) (by simp_all only [mem_filter]; tauto)
      calc
        _ = exp (-z i) * z i * (∑ x ∈ t.filter (B i), f x) +
            exp (-z i) * ∑ x ∈ t.filter (fun x => ¬ B i x), f x := by
          simp only [mul_sum]
          congr 1 <;> apply sum_congr rfl <;> intro x hx <;> obtain ⟨hx,hb'⟩ := mem_filter.mp hx <;>
            simp [sum_insert hni, charge, (hA x hx).mpr h, hb', neg_add, sub_eq_add_neg,
              exp_add, exp_log (hz i), f, mul_assoc, mul_comm, mul_left_comm]
        _ ≤ exp (-z i) * z i * 1 + exp (-z i) * 1 := by
          exact add_le_add (mul_le_mul_of_nonneg_left h₁ (mul_nonneg (exp_pos _).le (hz i).le))
            (mul_le_mul_of_nonneg_left h₀ (exp_pos _).le)
        _ ≤ 1 := by
          rw [exp_neg]
          have := exp_pos (z i)
          field_simp
          linarith [add_one_le_exp (z i)]
    · have hn (x) (hx : x ∈ t) : ¬ B i x := fun b => h ((hA x hx).mp (hb i x b))
      refine le_trans (le_of_eq (sum_congr rfl ?_)) (hsub t (Subset.refl _) ?_)
      · intro x hx
        simp [sum_insert hni, charge, hn x hx, (hA x hx).not.mpr h, f]
      · intro x hx y hy
        simp [hn x hx, hn y hy]

theorem entropy [Fintype Ω] [Nonempty Ω] [Fintype I]
    (A B : I → Ω → Prop) [∀ i x, Decidable (A i x)] [∀ i x, Decidable (B i x)]
    (z : I → ℝ) (hz : ∀ i, 0 < z i) (hb : ∀ i x, B i x → A i x)
    (ha : ∀ i x y, (∀ j, j < i → (B j x ↔ B j y)) → (A i x ↔ A i y))
    (hin : ∀ x y, (∀ i, B i x ↔ B i y) → x = y) :
    log (Fintype.card Ω) ≤ ∑ i, 𝔼 x, charge (A i x) (B i x) (z i) := by
  have h := kraft A B z hz hb univ univ
    (fun i _ x _ y _ h => ha i x y (fun j => h j (mem_univ _)))
    (fun x _ y _ h => hin x y (fun i => h i (mem_univ _)))
  let N := (Fintype.card Ω : ℝ)
  have hp : 0 < N := by unfold N; positivity
  let f x := ∑ i, charge (A i x) (B i x) (z i)
  have he (x : Ω) : log N + 1 - f x ≤ N * exp (-f x) := by
    have hh := add_one_le_exp (log N + -f x)
    rw [exp_add, exp_log hp] at hh
    linarith
  have hs := sum_le_sum (s := univ) (fun x _ => he x)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, ← mul_sum] at hs
  rw [← expect_sum_comm, Fintype.expect_eq_sum_div_card]
  apply (le_div_iff₀ hp).mpr
  change log N * N ≤ ∑ x, f x
  change N * _ - (∑ x, f x) ≤ N * ∑ x, exp (-f x) at hs
  change (∑ x, exp (-f x)) ≤ 1 at h
  linarith [mul_le_mul_of_nonneg_left h hp.le]

variable {J E Q : Type} [Fintype J] [DecidableEq J] [Fintype E] [Fintype Q] {L : ℕ} [NeZero L]

def bit (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

lemma all_prob (P : J → Fin L → Prop) [∀ j t, Decidable (P j t)] :
    (𝔼 f : J → Fin L, bit (∀ j, P j (f j))) = ∏ j, 𝔼 t, bit (P j t) := by
  classical
  have h (f : J → Fin L) : bit (∀ j, P j (f j)) = ∏ j, bit (P j (f j)) := by
    by_cases a : ∀ j, P j (f j)
    · simp [bit, a]
    · rw [show bit (∀ j, P j (f j)) = 0 by simp [bit, a]]
      push Not at a
      obtain ⟨j,hj⟩ := a
      exact (prod_eq_zero (mem_univ j) (by simp [bit,hj])).symm
  simp only [h, Fintype.expect_eq_sum_div_card, prod_div_distrib, prod_const, card_univ,
    Fintype.card_fun, Nat.cast_pow]
  congr 1
  simpa using (prod_univ_sum (fun _ : J => (univ : Finset (Fin L))) (fun j t => bit (P j t))).symm

def u (t : Fin L) : ℝ := ((L - t.val : ℕ) : ℝ) / L

lemma u_pos (t : Fin L) : 0 < u t := by
  have : 0 < L - t.val := by omega
  exact div_pos (by exact_mod_cast this) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L))

lemma available_prob (t : Fin L) (C : J → Prop) [DecidablePred C] :
    (𝔼 f : J → Fin L, bit (∀ j, C j → t ≤ f j)) = u t ^ (univ.filter C).card := by
  classical
  rw [all_prob (fun j r => C j → t ≤ r)]
  have hh : (𝔼 r : Fin L, bit (t ≤ r)) = u t := by
    rw [Fintype.expect_eq_sum_div_card]
    have eq : univ.filter (fun r : Fin L => t ≤ r) = Ici t := by ext; simp
    simp [bit, ← sum_filter, eq, Fin.card_Ici, u]
  rw [← prod_const, prod_filter]
  apply prod_congr rfl
  intro j _
  by_cases hj : C j
  · simpa [hj] using hh
  simp [hj, bit]

lemma time_prob (j : J) (t : Fin L) :
    (𝔼 f : J → Fin L, bit (f j = t)) = 1 / (L : ℝ) := by
  classical
  have h := all_prob (fun k : J => fun r : Fin L => k = j → r = t)
  simp only [forall_eq] at h
  rw [h, prod_eq_single j]
  · simp [Fintype.expect_eq_sum_div_card,bit]
  · intro k _ hk; simp [hk, bit]
  · simp

variable [LinearOrder E] (M : Q → J → E) (C : E → E → Prop) [DecidableRel C]

abbrev Ix (L : ℕ) (E : Type) := Fin L ×ₗ E

def event (i : Ix L E) (x : Q × (J → Fin L)) : Prop :=
  ∃ j, M x.1 j = (ofLex i).2 ∧ x.2 j = (ofLex i).1

def free (i : Ix L E) (x : Q × (J → Fin L)) : Prop :=
  ∀ j, C (ofLex i).2 (M x.1 j) → (ofLex i).1 ≤ x.2 j

lemma history (i : Ix L E) (x y : Q × (J → Fin L))
    (h : ∀ k, k < i → (event M k x ↔ event M k y)) : free M C i x → free M C i y := by
  intro hx j hj
  by_contra! hlt
  obtain ⟨k,hk,ht⟩ := (h (toLex (y.2 j, M y.1 j)) (Prod.Lex.left _ _ hlt)).mpr ⟨j,rfl,rfl⟩
  change M x.1 k = M y.1 j at hk
  change x.2 k = y.2 j at ht
  exact hlt.not_ge (ht ▸ hx k (hk ▸ hj))

lemma decode (hm : ∀ q, Function.Injective (M q))
    (hq : ∀ q r, (∀ j, ∃ k, M q j = M r k) → q = r)
    (x y : Q × (J → Fin L)) (h : ∀ i, event M i x ↔ event M i y) : x = y := by
  obtain ⟨q,f⟩ := x
  obtain ⟨r,g⟩ := y
  have hh (j : J) : ∃ k, M r k = M q j ∧ g k = f j :=
    (h (toLex (f j, M q j))).mp ⟨j,rfl,rfl⟩
  have eq := hq q r (fun j => by obtain ⟨k,hk,_⟩ := hh j; exact ⟨k,hk.symm⟩)
  subst r
  congr 1
  funext j
  obtain ⟨k,hk,ht⟩ := hh j
  exact (hm q hk ▸ ht.symm : f j = g j)

open scoped Classical
variable [Nonempty Q]

def used (q : Q) (e : E) := ∃ j, M q j = e

def marg (e : E) := 𝔼 q, bit (used M q e)

lemma prod_avg {X : Type} [Fintype X] (f : Q × X → ℝ) :
    (𝔼 x, f x) = 𝔼 q, 𝔼 y, f (q,y) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Fintype.sum_prod_type,
    Nat.cast_mul, ← sum_div, div_div, mul_comm]

lemma event_avg (hm : ∀ q, Function.Injective (M q)) (t : Fin L) (e : E) :
    (𝔼 x, bit (event M (toLex (t,e)) x)) = marg M e / L := by
  rw [prod_avg, marg, expect_eq_sum_div_card, expect_eq_sum_div_card, div_right_comm]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro q _
  by_cases h : used M q e
  · obtain ⟨j,hj⟩ := h
    have he (f : J → Fin L) : event M (toLex (t,e)) (q,f) ↔ f j = t := by
      change (∃ k, M q k = e ∧ f k = t) ↔ _
      rw [← hj]
      simp [ (hm q).eq_iff ]
    simp only [show bit (used M q e) = 1 by simp [bit, used, show ∃ j, M q j = e from ⟨j,hj⟩]]
    simpa only [bit, he] using time_prob j t
  · have he (f : J → Fin L) : ¬ event M (toLex (t,e)) (q,f) := by
      rintro ⟨j,hj,_⟩
      exact h ⟨j,hj⟩
    simp [bit, he, h]

def active (i : Ix L E) (x : Q × (J → Fin L)) := free M C i x ∧ ∃ q, used M q (ofLex i).2

lemma free_avg (t : Fin L) (e : E) (r : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (hc : ∀ q, (univ.filter (fun j => C e (M q j))).card = r ∨ (used M q e ∧ b = 1)) :
    (𝔼 x, bit (active M C (toLex (t,e)) x)) ≤ u t ^ r + b * marg M e := by
  have hu : u t ≤ 1 := (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L) : (0:ℝ)<L)).mpr
    (by exact_mod_cast Nat.sub_le L t.val)
  have hadd (f : Q → ℝ) : u t ^ r + (𝔼 q, f q) = 𝔼 q, (u t ^ r + f q) := by
    rw [expect_add_distrib, Fintype.expect_const]
  rw [prod_avg, marg, mul_expect, hadd]
  apply expect_le_expect
  intro q _
  refine le_trans (b := 𝔼 f : J → Fin L, bit (∀ j, C e (M q j) → t ≤ f j)) ?_ ?_
  · apply expect_le_expect
    intro f _
    by_cases h : active M C (toLex (t,e)) (q,f)
    · have hh : ∀ j, C e (M q j) → t ≤ f j := h.1
      unfold bit; rw [if_pos h, if_pos hh]
    · simp [bit,h]; split <;> norm_num
  rw [available_prob]
  rcases hc q with h|⟨h,hb⟩
  · rw [h]; exact le_add_of_nonneg_right (mul_nonneg (by positivity) (by unfold bit; split <;> simp))
  · simp only [hb,bit,if_pos h,one_mul]
    exact (pow_le_one₀ (u_pos t).le hu).trans (le_add_of_nonneg_left (pow_nonneg (u_pos t).le _))

lemma marg_pos {e : E} (h : ∃ q, used M q e) : 0 < marg M e := by
  obtain ⟨q,hq⟩ := h
  rw [marg, Fintype.expect_eq_sum_div_card]
  exact div_pos (sum_pos' (fun i _ => by unfold bit; split <;> norm_num)
    ⟨q,mem_univ _,by simp [bit,hq]⟩) (by positivity)

lemma stage_bound (hm : ∀ q, Function.Injective (M q)) (t : Fin L) (e : E) (r : ℕ)
    (b : ℝ) (hb : 0 ≤ b) (hr : r ≤ 4)
    (hc : ∀ q, (univ.filter (fun j => C e (M q j))).card = r ∨ (used M q e ∧ b = 1)) :
    ∃ z : ℝ, 0 < z ∧ (𝔼 x, charge (active M C (toLex (t,e)) x) (event M (toLex (t,e)) x) z) ≤
      (marg M e * (1 + log L + r * log (u t) - log (marg M e)) +
        b * marg M e ^ 2 * (L : ℝ)^4) / L := by
  by_cases h : ∃ q, used M q e
  · let p := marg M e
    have hp : 0 < p := marg_pos M h
    have hL : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    have hu := u_pos t
    let z := p / ((L:ℝ) * u t ^ r)
    have hz : 0 < z := by unfold z; positivity
    refine ⟨z,hz,?_⟩
    have he (a d : Prop) [Decidable a] [Decidable d] : charge a d z = bit a * z - bit d * log z := by
      simp [charge,bit,ite_mul]
    simp only [he, expect_sub_distrib, ← expect_mul, event_avg M hm]
    refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_right (free_avg M C t e r b hb hc) hz.le) le_rfl) ?_
    have hlu : log z = log p - (log L + r * log (u t)) := by
      unfold z
      rw [log_div hp.ne' (by positivity),
        log_mul hL.ne' (by positivity), log_pow]
    have h1 : 1 ≤ (L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    have hi : (u t ^ r)⁻¹ ≤ (L:ℝ)^4 := by
      rw [← inv_pow]
      have hui : (u t)⁻¹ ≤ (L:ℝ) := by
        rw [inv_le_iff_one_le_mul₀ hu, u, mul_comm, div_mul_cancel₀ _ hL.ne']
        exact_mod_cast (show 1 ≤ L - t.val by omega)
      exact (pow_le_pow_left₀ (by positivity) hui r).trans (pow_le_pow_right₀ h1 hr)
    rw [hlu]
    calc
      _ = (p * (1 + log L + r * log (u t) - log p) + b * p ^ 2 * (u t ^ r)⁻¹) / L := by
        dsimp [z,p]; field_simp; ring
      _ ≤ _ := by change _ ≤ (p * _ + b * p ^ 2 * _) / _; gcongr
  · have hn (q) : ¬used M q e := fun a => h ⟨q,a⟩
    have ha (x) : ¬active M C (toLex (t,e)) x := fun a => h a.2
    have he (x) : ¬event M (toLex (t,e)) x := by rintro ⟨j,hj,_⟩; exact hn x.1 ⟨j,hj⟩
    refine ⟨1,one_pos,?_⟩
    simp [charge,ha,he,marg,bit,hn]

def offset (L : ℕ) := (∑ t : Fin L, log (u t)) / L

/-- A finite entropy bound for families of matchings. The last term accounts for
collisions when a proposed edge belongs to the hidden matching. -/
theorem matching_bound (hm : ∀ q, Function.Injective (M q))
    (hq : ∀ q r, (∀ j, ∃ k, M q j = M r k) → q = r)
    (hind : ∀ q j k, C (M q j) (M q k) → j = k)
    (r : E → ℕ) (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) (hr : ∀ e, r e ≤ 4)
    (hc : ∀ e q, (univ.filter (fun j => C e (M q j))).card = r e ∨ (used M q e ∧ b e = 1))
    (L : ℕ) [NeZero L] :
    log (Fintype.card Q) ≤ ∑ e, (marg M e * (1 + r e * offset L - log (marg M e)) +
      b e * marg M e ^ 2 * (L : ℝ)^4) := by
  choose z hz hs using fun (t : Fin L) (e : E) => stage_bound M C hm t e (r e) (b e) (hb e) (hr e) (hc e)
  have ha (i : Ix L E) (x y) (h : ∀ k, k < i → (event M k x ↔ event M k y)) :
      active M C i x ↔ active M C i y :=
    and_congr ⟨history M C i x y h, history M C i y x (fun j hj => (h j hj).symm)⟩ Iff.rfl
  have he (i : Ix L E) (x) : event M i x → active M C i x := by
    rintro ⟨j,hj,ht⟩
    refine ⟨?_,x.1,j,hj⟩
    intro k hk
    rw [← hj] at hk
    rw [← hind x.1 j k hk, ht]
  have H := entropy (active M C) (event M) (fun i : Ix L E => z (ofLex i).1 (ofLex i).2)
    (fun i => hz _ _) he ha (decode M hm hq)
  have hl : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,
    log_mul (by positivity) (by positivity),log_pow, ← Equiv.sum_comp toLex,
    Fintype.sum_prod_type,sum_comm] at H
  have hmass : (∑ e, marg M e) = Fintype.card J := by
    unfold marg
    rw [← expect_sum_comm]
    have hq' (q : Q) : (∑ e, bit (used M q e)) = Fintype.card J := by
      have h : univ.filter (used M q) = univ.image (M q) := by ext; simp [used]
      simp only [bit, ← sum_filter,h,sum_const,card_image_of_injective _ (hm q),card_univ,nsmul_eq_mul,mul_one]
    simp [hq']
  apply le_of_add_le_add_right (a := (Fintype.card J : ℝ) * log L)
  refine H.trans ?_
  conv_rhs => rhs; lhs; rw [← hmass]
  rw [sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  refine le_trans (sum_le_sum (fun t _ => hs t e)) (le_of_eq ?_)
  simp only [← sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul,card_univ,Fintype.card_fin,offset]
  field_simp
  ring

section Board
variable {n : ℕ}
abbrev Board (n : ℕ) := {σ : Equiv.Perm (Fin n) // IsQueens σ}
abbrev D (n : ℕ) := Fin (2*n)
abbrev Edge (n : ℕ) := (Fin n × Fin n) ⊕ D n ⊕ D n
abbrev Vertex (n : ℕ) := Fin n ⊕ Fin n ⊕ D n ⊕ D n
abbrev Slot (n : ℕ) := Fin n ⊕ Fin n ⊕ Fin n

def plus (i j : Fin n) : D n := ⟨i.val + j.val, by omega⟩
def minus (i j : Fin n) : D n := plus i j.rev

lemma plus_inj (q : Board n) : Function.Injective (fun i => plus i (q.val i)) := by
  intro i j h
  have he : i.val + (q.val i).val = j.val + (q.val j).val := congrArg Fin.val h
  apply q.property.2
  dsimp
  omega

lemma minus_inj (q : Board n) : Function.Injective (fun i => minus i (q.val i)) := by
  intro i j h
  have he : i.val + (q.val i).rev.val = j.val + (q.val j).rev.val := congrArg Fin.val h
  simp only [Fin.val_rev] at he
  apply q.property.1
  dsimp
  omega

lemma completion (f : Fin n → D n) (hf : Function.Injective f) :
    ∃ g : Fin n → D n, Function.Injective g ∧ ∀ k, (∃ j, g j = k) ↔ ¬∃ i, f i = k := by
  let s := (univ.image f)ᶜ
  have hs : Fintype.card (Fin n) = Fintype.card ↥s := by
    rw [Fintype.card_coe, show s = _ from rfl, card_compl,card_image_of_injective _ hf,card_univ]; simp [D]; omega
  let e := Fintype.equivOfCardEq hs
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun k => ?_⟩
  have hk : k ∈ s ↔ ¬∃ i, f i = k := by simp [s]
  rw [← hk]
  constructor
  · rintro ⟨j,rfl⟩; exact (e j).property
  · intro h
    exact ⟨e.symm ⟨k,h⟩, by simp⟩

def gp (q : Board n) := (completion _ (plus_inj q)).choose
def gm (q : Board n) := (completion _ (minus_inj q)).choose

def place (q : Board n) : Slot n → Edge n
  | .inl i => .inl (i,q.val i)
  | .inr (.inl j) => .inr (.inl (gp q j))
  | .inr (.inr j) => .inr (.inr (gm q j))

lemma place_inj (q : Board n) : Function.Injective (place q) := by
  have hp : Function.Injective (gp q) := (completion _ (plus_inj q)).choose_spec.1
  have hm : Function.Injective (gm q) := (completion _ (minus_inj q)).choose_spec.1
  rintro (i|i|i) (j|j|j) <;> simp [place,hp.eq_iff,hm.eq_iff]

lemma place_ext (q r : Board n) (h : ∀ j, ∃ k, place q j = place r k) : q = r := by
  apply Subtype.ext
  ext i
  obtain ⟨k,hk⟩ := h (.inl i)
  rcases k with j|j|j <;> simp [place] at hk
  rw [hk.2,hk.1]

def vertices : Edge n → Finset (Vertex n)
  | .inl (i,j) => {.inl i, .inr (.inl j), .inr (.inr (.inl (plus i j))), .inr (.inr (.inr (minus i j)))}
  | .inr d => {.inr (.inr d)}

lemma cover (q : Board n) (v : Vertex n) : ∃! j, v ∈ vertices (place q j) := by
  rcases v with i | j | k | k
  · refine ⟨.inl i, by simp [place,vertices], ?_⟩
    rintro (a|a|a) <;> simp [place,vertices]
    exact Eq.symm
  · refine ⟨.inl (q.val.symm j), by simp [place,vertices], ?_⟩
    rintro (a|a|a) <;> simp [place,vertices]
    intro h
    rw [h,Equiv.symm_apply_apply]
  · have hp : Function.Injective (gp q) := (completion _ (plus_inj q)).choose_spec.1
    have hh : (∃ j, gp q j = k) ↔ ¬∃ i, plus i (q.val i) = k := (completion _ (plus_inj q)).choose_spec.2 k
    by_cases h : ∃ i, plus i (q.val i) = k
    · obtain ⟨i,hi⟩ := h
      refine ⟨.inl i, by simp [place,vertices,hi], ?_⟩
      rintro (a|a|a) <;> simp [place,vertices]
      · exact fun ha => plus_inj q (ha.symm.trans hi.symm)
      · exact fun ha => hh.mp ⟨a,ha.symm⟩ ⟨i,hi⟩
    · obtain ⟨i,hi⟩ := hh.mpr h
      refine ⟨.inr (.inl i), by simp [place,vertices,hi], ?_⟩
      rintro (a|a|a) <;> simp [place,vertices]
      · exact fun ha => h ⟨a,ha.symm⟩
      · exact fun ha => hp (ha.symm.trans hi.symm)
  · have hp : Function.Injective (gm q) := (completion _ (minus_inj q)).choose_spec.1
    have hh : (∃ j, gm q j = k) ↔ ¬∃ i, minus i (q.val i) = k := (completion _ (minus_inj q)).choose_spec.2 k
    by_cases h : ∃ i, minus i (q.val i) = k
    · obtain ⟨i,hi⟩ := h
      refine ⟨.inl i, by simp [place,vertices,hi], ?_⟩
      rintro (a|a|a) <;> simp [place,vertices]
      · exact fun ha => minus_inj q (ha.symm.trans hi.symm)
      · exact fun ha => hh.mp ⟨a,ha.symm⟩ ⟨i,hi⟩
    · obtain ⟨i,hi⟩ := hh.mpr h
      refine ⟨.inr (.inr i), by simp [place,vertices,hi], ?_⟩
      rintro (a|a|a) <;> simp [place,vertices]
      · exact fun ha => h ⟨a,ha.symm⟩
      · exact fun ha => hp (ha.symm.trans hi.symm)

def conflict (e f : Edge n) := ∃ v ∈ vertices e, v ∈ vertices f

lemma independent (q : Board n) (j k : Slot n) (h : conflict (place q j) (place q k)) : j = k := by
  obtain ⟨v,hj,hk⟩ := h
  exact (cover q v).unique hj hk

lemma linear_cells (i j a b : Fin n) (h : (i,j) ≠ (a,b)) :
    ∀ v ∈ vertices (.inl (i,j)), ∀ w ∈ vertices (.inl (i,j)),
      v ∈ vertices (.inl (a,b)) → w ∈ vertices (.inl (a,b)) → v = w := by
  simp only [vertices, forall_mem_insert]
  simp [plus, minus, Fin.ext_iff, Fin.val_rev] at *
  all_goals (repeat' apply And.intro) <;> omega

lemma blockers (e : Edge n) (q : Board n) :
    (univ.filter (fun j => conflict e (place q j))).card = (vertices e).card ∨
      (used place q e ∧ Sum.elim (fun _ => (1:ℝ)) (fun _ => 0) e = 1) := by
  by_cases h : used place q e ∧ Sum.elim (fun _ => (1:ℝ)) (fun _ => 0) e = 1
  · exact Or.inr h
  left
  let f (v : Vertex n) := (cover q v).choose
  have hf (v : Vertex n) (j : Slot n) : v ∈ vertices (place q j) ↔ f v = j :=
    ⟨fun hv => (cover q v).unique (cover q v).choose_spec.1 hv, by rintro rfl; exact (cover q v).choose_spec.1⟩
  have he : univ.filter (fun j => conflict e (place q j)) = (vertices e).image f := by
    ext j; simp [conflict,hf]
  rw [he]
  apply card_image_of_injOn
  intro v hv w hw hvw
  have hv' := (hf v (f w)).mpr hvw
  have hw' := (hf w (f w)).mpr rfl
  rcases e with ⟨i,j⟩|d
  · generalize heq : place q (f w) = a at hv' hw'
    rcases a with ⟨a,b⟩|c
    · exact linear_cells i j a b (by rintro h'; exact h ⟨⟨f w,by rw [h',heq]⟩,rfl⟩) v hv w hw hv' hw'
    · simp [vertices] at hv' hw'; exact hv'.trans hw'.symm
  · simp [vertices] at hv hw; exact hv.trans hw.symm

variable [Nonempty (Board n)]

theorem board_entropy (L : ℕ) [NeZero L] :
    log (numQueens n) ≤ ∑ e : Edge n, (marg place e * (1 + (vertices e).card * offset L - log (marg place e)) +
      Sum.elim (fun _ => (1:ℝ)) (fun _ => 0) e * marg place e ^ 2 * (L : ℝ)^4) := by
  letI : LinearOrder (Edge n) := LinearOrder.lift' (Fintype.equivFin (Edge n)) (Fintype.equivFin _).injective
  have eq : numQueens n = Fintype.card (Board n) := by rw [Fintype.card_subtype]; rfl
  rw [eq]
  refine matching_bound place conflict place_inj place_ext independent (fun e => (vertices e).card)
    (Sum.elim (fun _ => 1) (fun _ => 0)) ?_ ?_ blockers L
  · rintro (a|b) <;> simp
  · rintro (⟨i,j⟩|b) <;> simp [vertices]

def p (i j : Fin n) : ℝ := marg place (Sum.inl (i,j) : Edge n)

def load (a : Fin n → Fin n → ℝ) (k : ℕ) :=
  ∑ i, ∑ j, if i.val + j.val = k then a i j else 0

def slack (a : Fin n → Fin n → ℝ) (k : ℕ) := 1 - load a k

def cost (a : Fin n → Fin n → ℝ) :=
  3 + ((∑ i, ∑ j, a i j * log (n * a i j)) +
    2 * ∑ k ∈ range (2*n), slack a k * log (slack a k)) / n

lemma p_eq (i j : Fin n) : p i j = 𝔼 q : Board n, bit (q.val i = j) := by
  apply expect_congr rfl
  intro q _
  have h : used place q (.inl (i,j)) ↔ q.val i = j := by
    constructor
    · rintro ⟨a|a|a,h⟩ <;> simp [place] at h
      rw [← h.1,h.2]
    exact fun h => ⟨.inl i, by simp [place,h]⟩
  simp [bit,h]

lemma p_nonneg (i j : Fin n) : 0 ≤ p i j := by
  rw [p_eq]; apply expect_nonneg; intro q _; unfold bit; split <;> simp

lemma row (i : Fin n) : ∑ j, p i j = 1 := by
  simp only [p_eq, ← expect_sum_comm]; simp [bit]

lemma col (j : Fin n) : ∑ i, p i j = 1 := by
  simp only [p_eq, ← expect_sum_comm]
  have h (q : Board n) : ∑ i, bit (q.val i = j) = 1 := by
    rw [Equiv.sum_comp q.val (fun i => bit (i = j))]; simp [bit]
  simp [h]

def flip (q : Board n) : Board n := by
  refine ⟨q.val.trans Fin.revPerm, ?_, ?_⟩
  · intro i j h
    apply q.property.2
    simp [Fin.val_rev] at h ⊢
    omega
  · intro i j h
    apply q.property.1
    simp [Fin.val_rev] at h ⊢
    omega

lemma flip_flip (q : Board n) : flip (flip q) = q := by
  apply Subtype.ext; ext i; simp [flip]

lemma reflection (i j : Fin n) : p i j.rev = p i j := by
  rw [p_eq,p_eq,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  let e : Equiv.Perm (Board n) := ⟨flip,flip,flip_flip,flip_flip⟩
  rw [← Equiv.sum_comp e (fun q => bit (q.val i = j.rev))]
  simp [e,flip,bit]

lemma dummyP (k : D n) : marg place (Sum.inr (.inl k) : Edge n) = slack (p (n := n)) k.val := by
  have hd (q : Board n) : used place q (.inr (.inl k)) ↔ ¬∃ i, plus i (q.val i) = k := by
    rw [← (completion _ (plus_inj q)).choose_spec.2 k]
    change _ ↔ ∃ j, gp q j = k
    constructor
    · rintro ⟨a|a|a,h⟩ <;> simp [place] at h
      exact ⟨a,h⟩
    rintro ⟨a,h⟩; exact ⟨.inr (.inl a), by simp [place,h]⟩
  have hh (q : Board n) : bit (used place q (.inr (.inl k))) +
      (∑ i, ∑ j, if i.val + j.val = k.val then bit (q.val i = j) else 0) = 1 := by
    have hj (i : Fin n) : (∑ j : Fin n, if i.val + j.val = k.val then bit (q.val i = j) else 0) =
        bit (plus i (q.val i) = k) := by
      rw [sum_eq_single (q.val i)]
      · simp [bit,plus,Fin.ext_iff]
      · intro j _ h; simp [bit,Ne.symm h]
      simp
    simp only [hj]
    by_cases h : ∃ i, plus i (q.val i) = k
    · rw [show bit (used place q (.inr (.inl k))) = 0 by simp [bit,hd,h],zero_add]
      obtain ⟨i,hi⟩ := h
      rw [sum_eq_single i]
      · simp [bit,hi]
      · intro j _ hj; simp [bit,show plus j (q.val j) ≠ k from fun he => hj (plus_inj q (he.trans hi.symm))]
      simp
    · have hn (i) : plus i (q.val i) ≠ k := fun he => h ⟨i,he⟩
      simp [bit,hd,hn]
  apply eq_sub_of_add_eq
  unfold marg load
  have hx (i j : Fin n) : (if i.val + j.val = k.val then p i j else 0) =
      𝔼 q : Board n, if i.val + j.val = k.val then bit (q.val i = j) else 0 := by
    split <;> simp_all only [p_eq,if_pos,if_neg,expect_const_zero]
  simp only [hx, ← expect_sum_comm, ← expect_add_distrib, hh, Fintype.expect_const]

lemma dummyM (k : D n) : marg place (Sum.inr (.inr k) : Edge n) = slack (p (n := n)) k.val := by
  rw [← dummyP,marg,marg,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  let e : Equiv.Perm (Board n) := ⟨flip,flip,flip_flip,flip_flip⟩
  rw [← Equiv.sum_comp e (fun q => bit (used place q (.inr (.inl k))))]
  congr 1
  apply sum_congr rfl
  intro q _
  have h : used place q (.inr (.inr k)) ↔ used place (e q) (.inr (.inl k)) := by
    have he : (∃ j, gm q j = k) ↔ ∃ j, gp (e q) j = k := by
      unfold gm gp
      rw [(completion _ (minus_inj q)).choose_spec.2, (completion _ (plus_inj (e q))).choose_spec.2]
      rfl
    constructor
    · rintro ⟨a|a|a,h⟩ <;> simp [place] at h
      obtain ⟨j,hj⟩ := he.mp ⟨a,h⟩
      exact ⟨.inr (.inl j), by simp [place,hj]⟩
    · rintro ⟨a|a|a,h⟩ <;> simp [place] at h
      obtain ⟨j,hj⟩ := he.mpr ⟨a,h⟩
      exact ⟨.inr (.inr j), by simp [place,hj]⟩
  simp [bit,h]

lemma slack_nn (k : ℕ) : 0 ≤ slack (p (n := n)) k := by
  by_cases hk : k < 2*n
  · rw [← show marg place (Sum.inr (.inl ⟨k,hk⟩) : Edge n) = slack (p (n := n)) k from dummyP ⟨k,hk⟩]
    apply expect_nonneg; intro q _; unfold bit; split <;> simp
  have hz (i j : Fin n) : i.val + j.val ≠ k := by omega
  simp [slack,load,hz]

lemma total : ∑ i : Fin n, ∑ j, p i j = n := by simp [row]

lemma slack_total : (∑ k ∈ range (2*n), slack (p (n := n)) k) = n := by
  have hh : ∑ k ∈ range (2*n), load (p (n := n)) k = n := by
    unfold load
    rw [sum_comm]
    refine Eq.trans ?_ (total (n := n))
    apply sum_congr rfl; intro i _; rw [sum_comm]
    apply sum_congr rfl; intro j _
    simp [show i.val + j.val < 2*n by omega]
  simp [slack,sum_sub_distrib,hh]; ring

def cell (n : ℕ) := ∑ i : Fin n, ∑ j, p i j * log (n * p i j)
def diag (n : ℕ) := ∑ k ∈ range (2*n), slack (p (n := n)) k * log (slack (p (n := n)) k)
def collision (n : ℕ) := ∑ i : Fin n, ∑ j, p i j ^ 2

lemma finite_bound (hn : 0 < n) (L : ℕ) [NeZero L] :
    log (numQueens n) ≤ n * log n - 3*n - cell n - 2*diag n +
      6*n*(1 + offset L) + collision n * (L:ℝ)^4 := by
  have H := board_entropy (n := n) L
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type] at H
  have hc (i j : Fin n) : p i j * (1 + 4 * offset L - log (p i j)) =
      p i j * (1 + 4 * offset L + log n) - p i j * log (n * p i j) := by
    by_cases h : p i j = 0
    · simp [h]
    rw [log_mul (by positivity) h]; ring
  have hd (k : D n) : slack (p (n := n)) k.val * (1 + offset L - log (slack (p (n := n)) k.val)) =
      slack (p (n := n)) k.val * (1 + offset L) - slack (p (n := n)) k.val * log (slack (p (n := n)) k.val) := by ring
  have hp (i j : Fin n) : marg place (Sum.inl (i,j) : Edge n) = p i j := rfl
  simp [vertices,hp,dummyP,dummyM,hc,hd,sum_add_distrib,sum_sub_distrib,← sum_mul,total] at H
  have hS := Fin.sum_univ_eq_sum_range (fun k => slack (p (n := n)) k) (2*n)
  have hD := Fin.sum_univ_eq_sum_range (fun k => slack (p (n := n)) k * log (slack (p (n := n)) k)) (2*n)
  unfold cell diag collision
  linarith only [H,hD,congrArg (fun x : ℝ => x * (1 + offset L)) (hS.trans slack_total)]

end Board

set_option maxHeartbeats 1000000 in
theorem strict_exists (m : ℕ) (hm : 3 ≤ m) :
    ∃ a : Fin m → Fin m → ℝ, (∀ i j, 0 < a i j) ∧
      (∀ i, ∑ j, a i j = 1) ∧ (∀ j, ∑ i, a i j = 1) ∧
      (∀ i j, a i j.rev = a i j) ∧ (∀ k, load a k < 1) := by
  let z : Fin m := ⟨0, by omega⟩
  have hz : z.val = 0 := rfl
  have hzrev : z.rev.val = m - 1 := by simp [Fin.val_rev, hz]
  have hr (i : Fin m) : i.val + i.rev.val = m - 1 := by rw [Fin.val_rev]; omega
  have hzz : z.rev ≠ z := by intro h; have := congrArg Fin.val h; omega
  let b : Fin m → ℝ := fun i => if i = z then 1 else 0
  let a : Fin m → ℝ := fun i => b i + b i.rev - 2 / (m : ℝ)
  let w : Fin m → Fin m → ℝ := fun i j => 1 / m - (a i * a j) / (m : ℝ)^2
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hmP : (0 : ℝ) < m := by linarith
  have htwo : (0 : ℝ) < 2 / (m : ℝ) := by positivity
  have hTwo : (2 : ℝ) / m < 1 := (div_lt_iff₀ hmP).2 (by linarith)
  have hA (i : Fin m) : |a i| ≤ 1 := by
    have h' : ¬ (i = z ∧ i.rev = z) := by rintro ⟨rfl, h⟩; exact hzz h
    dsimp [a, b]
    rw [abs_le]
    split_ifs <;> first | tauto | constructor <;> linarith
  have haZ : 0 < a z := by simpa [a, b, hzz] using (sub_pos.mpr hTwo)
  have hsumB : ∑ i, b i = 1 := by simp [b]
  have hsumBr : ∑ i : Fin m, b i.rev = 1 := (Equiv.sum_comp Fin.revPerm b).trans hsumB
  have hsumA : ∑ i, a i = 0 := by
    dsimp [a]
    rw [sum_sub_distrib, sum_add_distrib, hsumB, hsumBr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hmP.ne']
    norm_num
  let v : ℝ := 1 / (m : ℝ) + 1 / (m : ℝ)^2
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hbds (i j : Fin m) : 0 < w i j ∧ w i j ≤ v := by
    have hprod : |a i * a j| ≤ 1 := by
      rw [abs_mul]; simpa using mul_le_mul (hA i) (hA j) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have hden : 0 < (m : ℝ)^2 := by positivity
    have hrat' : (1 : ℝ) / (m : ℝ)^2 < 1 / m := by field_simp; linarith
    have hprod' := abs_le.mp hprod
    dsimp [w, v]
    constructor
    · exact sub_pos.mpr ((div_le_div_of_nonneg_right hprod'.2 hden.le).trans_lt hrat')
    · have hneg : -(1 / (m : ℝ)^2) ≤ a i * a j / (m : ℝ)^2 := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right hprod'.1 hden.le
      linarith only [hneg]
  have hrow (i : Fin m) : ∑ j, w i j = 1 := by
    simp [w,sum_sub_distrib, ← sum_div, ← mul_sum, hsumA, hmP.ne']
  have hsymm (i j : Fin m) : w i j = w j i := by simp [w, mul_comm]
  have haRev (j : Fin m) : a j.rev = a j := by simp [a, add_comm]
  have hreflect (i j : Fin m) : w i j.rev = w i j := by simp [w, haRev]
  refine ⟨w, fun i j => (hbds i j).1, hrow, ?_, hreflect, ?_⟩
  · intro j; rw [← hrow j]; exact sum_congr rfl (fun i _ => hsymm i j)
  intro k
  by_cases hk : k = m - 1
  · subst k
    have hd (i : Fin m) : (∑ j, if i.val + j.val = m - 1 then w i j else 0) = w i i.rev := by
      rw [sum_eq_single i.rev, if_pos (hr i)]
      · intro j _ hj; rw [if_neg]; intro h; exact hj (Fin.ext (by linarith [hr i]))
      · simp
    have hsq : 0 < ∑ i, a i ^ 2 :=
      sum_pos' (fun i _ => sq_nonneg (a i)) ⟨z, mem_univ _, by positivity⟩
    have hd' (i : Fin m) : w i i.rev = 1 / m - a i ^ 2 / (m : ℝ)^2 := by simp [w, haRev, pow_two]
    simp only [load, hd, hd', sum_sub_distrib, ← sum_div]
    have hconst : (∑ _i : Fin m, (1 : ℝ)) / m = 1 := by simp [hmP.ne']
    rw [hconst]; exact sub_lt_self _ (by positivity)
  · let f (i : Fin m) : ℝ := ∑ j, if i.val + j.val = k then w i j else 0
    have hmiss : ∃ i : Fin m, ∀ j : Fin m, i.val + j.val ≠ k := by
      by_cases hk' : k < m - 1
      · exact ⟨z.rev, fun j => by omega⟩
      · exact ⟨z, fun j => by have := j.isLt; omega⟩
    obtain ⟨i₀, hi₀⟩ := hmiss
    have hf0 : f i₀ = 0 := by simp [f, hi₀]
    have hf (i : Fin m) : f i ≤ v := by
      by_cases h : ∃ j : Fin m, i.val + j.val = k
      · obtain ⟨j, hj⟩ := h
        dsimp [f]
        rw [sum_eq_single j, if_pos hj]
        · exact (hbds i j).2
        · intro j' _ hj'; rw [if_neg]; intro h; exact hj' (Fin.ext (by omega))
        · simp
      · have h' (j : Fin m) : i.val + j.val ≠ k := fun hj => h ⟨j, hj⟩
        simpa [f, h'] using hv
    change (∑ i, f i) < 1
    rw [← add_sum_erase _ f (mem_univ i₀), hf0, zero_add]
    calc
      _ ≤ ∑ i ∈ univ.erase i₀, v := sum_le_sum fun i _ => hf i
      _ = ((m : ℝ) - 1) * v := by
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _)]
        simp [Nat.cast_sub (show 1 ≤ m by omega)]
      _ < 1 := by
        dsimp [v]; field_simp; nlinarith

lemma perturb {m : ℕ} (hm : 3 ≤ m) (w : Fin m → Fin m → ℝ)
    (hp : ∀ i j, 0 ≤ w i j) (hrow : ∀ i, ∑ j, w i j = 1)
    (hcol : ∀ j, ∑ i, w i j = 1) (hrefl : ∀ i j, w i j.rev = w i j)
    (hd : ∀ k, 0 ≤ slack w k) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Fin m → Fin m → ℝ, (∀ i j, 0 < q i j) ∧
      (∀ i, ∑ j, q i j = 1) ∧ (∀ j, ∑ i, q i j = 1) ∧
      (∀ i j, q i j.rev = q i j) ∧ (∀ k, 0 < slack q k) ∧ cost q < cost w + ε := by
  obtain ⟨r, hr, hrrow, hrcol, hrrefl, hrd⟩ := strict_exists m hm
  let q (t : ℝ) (i j : Fin m) := (1 - t) * w i j + t * r i j
  have hl (t : ℝ) (k : ℕ) : load (q t) k = (1 - t) * load w k + t * load r k := by
    simp only [load, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    by_cases h : i.val + j.val = k <;> simp [q, h]
  have hcq (i j : Fin m) : Continuous (fun t => q t i j) := by unfold q; fun_prop
  have hcd (k : ℕ) : Continuous (fun t => slack (q t) k) := by simp only [slack,hl]; fun_prop
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have ht (i j : Fin m) : Continuous (fun t => q t i j * log (m * q t i j)) := by
    have hmc : Continuous (fun t : ℝ => (m : ℝ) * q t i j) := continuous_const.mul (hcq i j)
    have h := (Real.continuous_mul_log.comp hmc).div_const (m : ℝ)
    convert h using 1
    ext t; simp only [Function.comp_apply]; field_simp
  have hc : Continuous (fun t => cost (q t)) := by
    exact continuous_const.add
      (((continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ht i j).add
        (continuous_const.mul (continuous_finset_sum _ fun k _ =>
          Real.continuous_mul_log.comp (hcd k)))).div_const _)
  have hc0 : ContinuousAt (fun t => cost (q t)) 0 := hc.continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc0 ε hε
  let t : ℝ := min δ 1 / 2
  have ht0 : 0 < t := div_pos (lt_min hδ zero_lt_one) (by norm_num)
  have ht1 : t < 1 := by dsimp [t]; linarith [min_le_right δ (1 : ℝ)]
  have htδ : t < δ := by dsimp [t]; linarith [min_le_left δ (1 : ℝ)]
  have hclose' := hclose (x := t) (by simpa [Real.dist_eq, abs_of_pos ht0] using htδ)
  have hq0 : q 0 = w := by ext i j; simp [q]
  refine ⟨q t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hp i j)) (mul_pos ht0 (hr i j))
  · intro i; simp [q, sum_add_distrib, ← mul_sum, hrow, hrrow]
  · intro j; simp [q, sum_add_distrib, ← mul_sum, hcol, hrcol]
  · intro i j; simp [q, hrefl, hrrefl]
  · intro k
    rw [slack,hl]
    have h₁ := mul_nonneg (show 0 ≤ 1 - t by linarith) (hd k)
    unfold slack at h₁
    linarith [mul_lt_mul_of_pos_left (hrd k) ht0]
  · simp only [Real.dist_eq, hq0] at hclose'
    linarith [(abs_lt.mp hclose').2]

open scoped Topology
lemma offset_limit : Tendsto offset atTop (𝓝 (-1)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hn
  have hs : Tendsto (fun n : ℕ => log (Stirling.stirlingSeq n)) atTop
      (𝓝 (log (Real.sqrt Real.pi))) := Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  have htwo : Tendsto (fun n : ℕ => log 2 / (n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have hst : Tendsto (fun n : ℕ => log (Stirling.stirlingSeq n) / (n : ℝ)) atTop (𝓝 0) := hs.div_atTop hn
  have ht : Tendsto (fun n : ℕ => ((log 2 / (n : ℝ) + log n / n) / 2 +
        log (Stirling.stirlingSeq n) / n) - 1) atTop (𝓝 (-1)) := by
    simpa using (((htwo.add hlog).div_const 2).add hst).sub_const 1
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  have hf := Stirling.log_stirlingSeq_formula n
  rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) hn', log_div hn' (exp_ne_zero 1), log_exp] at hf
  have hu (i : Fin n) : log (u i.rev) = log ((i.val:ℝ)+1) - log n := by
    have he : n - i.rev.val = i.val + 1 := by rw [Fin.val_rev]; omega
    rw [u,he,Nat.cast_add,Nat.cast_one,log_div (by positivity) hn']
  have hg : ∑ i : Fin n, log ((i.val:ℝ)+1) = log (n.factorial : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => log ((i:ℝ)+1)), ← log_prod (by intros; positivity)]
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
    simp only [Nat.cast_add, Nat.cast_one]
  rw [offset,← Equiv.sum_comp Fin.revPerm (fun i : Fin n => log (u i))]
  simp only [Fin.revPerm_apply,hu,sum_sub_distrib,hg,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  field_simp [hn']; linarith

lemma xlog (x : ℝ) (hx : 0 ≤ x) : -1 ≤ x * log x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr h)) hx
  rw [log_inv,mul_sub,mul_inv_cancel₀ h.ne'] at hh
  linarith

lemma heavy {n : ℕ} [Nonempty (Board n)] (K : ℝ) (hK : 0 < K) (hn : 0 < n)
    (hbig : K * exp K ≤ n) : K * collision n ≤ cell n + 2*n := by
  have hn' : (0:ℝ) < n := by positivity
  have h (i j : Fin n) : K * p i j ^ 2 ≤ p i j * log (n * p i j) + p i j + 1 / n := by
    have hp := p_nonneg i j
    have hu : p i j ≤ 1 := by
      rw [← row i]; exact single_le_sum (fun k _ => p_nonneg i k) (mem_univ j)
    by_cases he : 1 ≤ K * p i j
    · have hh : exp K ≤ n * p i j := by
        nlinarith [mul_le_mul_of_nonneg_left he (exp_pos K).le, mul_le_mul_of_nonneg_right hbig hp]
      have hl := log_le_log (exp_pos K) hh
      rw [log_exp] at hl
      nlinarith [mul_le_mul_of_nonneg_right hl hp, mul_le_mul_of_nonneg_left (show p i j ^ 2 ≤ p i j by nlinarith) hK.le,show (0:ℝ) < 1 / n by positivity]
    · have hh : -1 / (n:ℝ) ≤ p i j * log (n * p i j) := by
        rw [div_le_iff₀ hn']; linarith [xlog (n * p i j) (by positivity)]
      rw [neg_div] at hh
      have hh' : K * p i j ^ 2 ≤ p i j := by
        rw [sq, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right (not_le.mp he).le hp).trans_eq (one_mul _)
      linarith only [hh,hh']
  have H := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  simp only [sum_add_distrib, ← mul_sum, total, sum_const, nsmul_eq_mul,card_univ,Fintype.card_fin] at H
  rw [mul_div_cancel₀ _ hn'.ne'] at H
  unfold cell collision; linarith

end
end QueensEntropy
open QueensEntropy

private theorem entropy : EntropyBound := by
  intro ε hε
  obtain ⟨w,hw,hr,hc,hf,hd⟩ := strict_exists 3 le_rfl
  obtain ⟨L,hL,ho⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (offset_limit.eventually (gt_mem_nhds (show (-1:ℝ) < ε/24 - 1 by linarith)))).exists
  letI : NeZero L := ⟨hL.ne'⟩
  let K := (L:ℝ)^4 + (|cost w| + 10) * 4 * (L:ℝ)^4 / ε
  have hK : 0 < K := by unfold K; positivity
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3,ht.eventually (eventually_ge_atTop (K * exp K)),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (cost w))] with n hn hb hg
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by positivity
  by_cases h : cost w ≤ log n - log (numQueens n) / n + ε
  · exact ⟨cost w,⟨3,by decide,w,hw,hr,hc,hf,fun k => sub_pos.mpr (hd k),rfl⟩,h⟩
  haveI : Nonempty (Board n) := by
    apply Fintype.card_pos_iff.mp
    have eq : numQueens n = Fintype.card (Board n) := by rw [Fintype.card_subtype]; rfl
    rw [← eq]; by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,log_zero,zero_div,sub_zero] at h
    change cost w ≤ log n at hg
    linarith
  have H := finite_bound hn0 L
  have hdg : -2 * (n:ℝ) ≤ diag n := by
    have hh := sum_le_sum (s := range (2*n)) (fun k _ => xlog _ (slack_nn (n := n) k))
    simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_mul,Nat.cast_ofNat] at hh
    unfold diag; linarith
  have hl : (n:ℝ) * log n + n * ε - n * cost w < log (numQueens n) := by
    have ht' : log n + ε - cost w < log (numQueens n) / n := by linarith
    linarith [(lt_div_iff₀ hn').mp ht']
  have he : 6*n*(1 + offset L) ≤ (n:ℝ) * ε / 4 := by
    change offset L < ε / 24 - 1 at ho
    linarith only [mul_lt_mul_of_pos_left ho hn']
  have hh := heavy K hK hn0 hb
  have hsmall : collision n * (L:ℝ)^4 ≤ n * ε / 4 := by
    have ha : (K - (L:ℝ)^4) * collision n ≤ (|cost w| + 10) * n := by
      linarith [mul_le_mul_of_nonneg_right (le_abs_self (cost w)) hn'.le,mul_pos hn' hε]
    dsimp [K] at ha
    rw [add_sub_cancel_left,div_mul_eq_mul_div,div_le_iff₀ hε] at ha
    apply le_of_mul_le_mul_left _ (show 0 < |cost w| + 10 by positivity)
    linarith
  obtain ⟨a,ha,hrow,hcol,href,hs,ha'⟩ := perturb hn p p_nonneg row col reflection slack_nn (half_pos hε)
  refine ⟨cost a,⟨n,hn0,a,ha,hrow,hcol,href,hs,rfl⟩,?_⟩
  change cost a < 3 + (cell n + 2 * diag n) / n + ε / 2 at ha'
  field_simp at ha' ⊢
  linarith

end

-- Step Green97.green_97.variants.simkin.R3.H4: uniform convex-duality lower bound 1.941 <= c
-- for every finite strictly feasible profile in S.
-- Credit: @para1lel

namespace SimkinH4Proof

-- Part 1: Elementary convexity, Fin helpers, and Gibbs inequalities

private lemma div_lt_left {a b : ℕ} (I : Fin (a * b)) : I.val / b < a :=
  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq I.isLt (Nat.mul_comm a b))

private lemma finProd_val {a b : ℕ} (x : Fin a) (y : Fin b) :
    (finProdFinEquiv (x, y)).val = x.val * b + y.val := by
  simp only [finProdFinEquiv_apply_val]
  ring

private lemma finProd_div {a b : ℕ} (hb : 0 < b) (x : Fin a) (y : Fin b) :
    (finProdFinEquiv (x, y)).val / b = x.val := by
  rw [finProd_val, Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt y.isLt, add_zero]

private lemma gibbs_ineq {x : ℝ} (hx : 0 < x) (a : ℝ) :
    x * a - Real.exp (a - 1) ≤ x * Real.log x := by
  have h := Real.add_one_le_exp (a - 1 - Real.log x)
  have h1 : x * (a - Real.log x) ≤ x * Real.exp (a - 1 - Real.log x) := by
    have h2 : a - Real.log x ≤ Real.exp (a - 1 - Real.log x) := by linarith
    exact mul_le_mul_of_nonneg_left h2 hx.le
  have h3 : x * Real.exp (a - 1 - Real.log x) = Real.exp (a - 1) := by
    rw [Real.exp_sub, Real.exp_log hx]
    field_simp [hx.ne']
  linarith

private lemma exp_ge_poly5 {t : ℝ} (ht : 0 ≤ t) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 6
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma exp_le_poly6 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + 7 * t ^ 6 / 4320 := by
  have habs : |t| ≤ 1 := by rwa [abs_of_nonneg ht0]
  have h := Real.exp_bound habs (n := 6) (by decide)
  rw [abs_of_nonneg ht0] at h
  have hsub := (abs_le.mp h).2
  simp [Finset.sum_range_succ, Nat.factorial] at hsub
  linarith

private lemma exp_neg_one_le : Real.exp (-1) ≤ (3679 : ℝ) / 10000 := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 8
  simp [Finset.sum_range_succ, Nat.factorial] at h
  have h1 : (13700 : ℝ) / 5040 ≤ Real.exp 1 := by linarith
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [inv_le_comm₀ hpos (by norm_num)]
  linarith

-- Part 2: Finite-sum grid refinement by factor R >= 1

private lemma count_pairs_add_eq (R : ℕ) (r : Fin R) :
    ((Finset.univ : Finset (Fin R × Fin R)).filter (fun ab => ab.1.val + ab.2.val = r.val)).card =
      r.val + 1 := by
  have hbij :
      ((Finset.univ : Finset (Fin R × Fin R)).filter (fun ab => ab.1.val + ab.2.val = r.val)).card =
        (Finset.range (r.val + 1)).card := by
    refine Finset.card_bij (fun ab _ => ab.1.val) ?_ ?_ ?_
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
      simp only [Finset.mem_range]
      omega
    · intro ab1 hab1 ab2 hab2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab1 hab2
      ext
      · exact heq
      · omega
    · intro a ha
      simp only [Finset.mem_range] at ha
      refine ⟨(⟨a, by omega⟩, ⟨r.val - a, by omega⟩), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [hbij, Finset.card_range]

private lemma count_pairs_add_eq_shift (R : ℕ) (r : Fin R) :
    ((Finset.univ : Finset (Fin R × Fin R)).filter
      (fun ab => ab.1.val + ab.2.val = R + r.val)).card = R - 1 - r.val := by
  have hbij :
      ((Finset.univ : Finset (Fin R × Fin R)).filter
        (fun ab => ab.1.val + ab.2.val = R + r.val)).card =
        (Finset.Ico (r.val + 1) R).card := by
    refine Finset.card_bij (fun ab _ => ab.1.val) ?_ ?_ ?_
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
      simp only [Finset.mem_Ico]
      omega
    · intro ab1 hab1 ab2 hab2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab1 hab2
      ext
      · exact heq
      · omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      refine ⟨(⟨a, by omega⟩, ⟨R + r.val - a, by omega⟩), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [hbij, Nat.card_Ico]
  omega

private lemma rev_div_mul (m R : ℕ) (hR : 0 < R) (J : Fin (m * R)) :
    (m * R - (J.val + 1)) / R = m - (J.val / R + 1) := by
  have hlt : J.val < m * R := J.isLt
  have hq : J.val / R < m := div_lt_left J
  have hmod : J.val % R < R := Nat.mod_lt J.val hR
  have hdm : (J.val / R) * R + J.val % R = J.val := by
    linarith [Nat.div_add_mod J.val R]
  have h1 : (m - (J.val / R + 1)) * R + (J.val / R) * R + R = m * R := by
    have hsub : m - (J.val / R + 1) + J.val / R + 1 = m := by omega
    calc
      (m - (J.val / R + 1)) * R + (J.val / R) * R + R
          = (m - (J.val / R + 1) + J.val / R + 1) * R := by ring
      _ = m * R := by rw [hsub]
  have hdecomp : m * R - (J.val + 1) = (m - (J.val / R + 1)) * R + (R - 1 - J.val % R) := by
    omega
  rw [hdecomp, Nat.mul_comm (m - (J.val / R + 1)) R, Nat.mul_add_div hR,
      Nat.div_eq_of_lt (show R - 1 - J.val % R < R by omega), add_zero]

private lemma refine_cost_le {m R : ℕ} (hm : 0 < m) (hR : 0 < R)
    (p : Fin m → Fin m → ℝ)
    (hp_pos : ∀ i j, 0 < p i j)
    (hp_row : ∀ i, ∑ j, p i j = 1)
    (hp_col : ∀ j, ∑ i, p i j = 1)
    (hp_rev : ∀ i j, p i (Fin.rev j) = p i j)
    (hd_pos : ∀ k, 0 < 1 - ∑ i : Fin m, ∑ j : Fin m, if i.val + j.val = k then p i j else 0) :
    let q : Fin (m * R) → Fin (m * R) → ℝ := fun I J =>
      p ⟨I.val / R, div_lt_left I⟩ ⟨J.val / R, div_lt_left J⟩ / (R : ℝ)
    let dp := fun k : ℕ => 1 - ∑ i : Fin m, ∑ j : Fin m, if i.val + j.val = k then p i j else 0
    let dq := fun K : ℕ => 1 - ∑ I : Fin (m * R), ∑ J : Fin (m * R), if I.val + J.val = K then q I J else 0
    (∀ I J, 0 < q I J) ∧
    (∀ I, ∑ J, q I J = 1) ∧
    (∀ J, ∑ I, q I J = 1) ∧
    (∀ I J, q I (Fin.rev J) = q I J) ∧
    (∀ K, 0 < dq K) ∧
    3 + ((∑ I, ∑ J, q I J * Real.log ((m * R : ℕ) * q I J)) +
      2 * ∑ K ∈ Finset.range (2 * (m * R)), dq K * Real.log (dq K)) / (m * R : ℕ) ≤
    3 + ((∑ i, ∑ j, p i j * Real.log ((m : ℕ) * p i j)) +
      2 * ∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k)) / (m : ℕ) := by
  intro q dp dq
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hq_val : ∀ (i : Fin m) (a : Fin R) (j : Fin m) (b : Fin R),
      q (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) = p i j / (R : ℝ) := by
    intro i a j b
    dsimp [q]
    congr 1
    have hi : (⟨(finProdFinEquiv (i, a)).val / R, div_lt_left (finProdFinEquiv (i, a))⟩ : Fin m) = i :=
      Fin.ext (finProd_div hR i a)
    have hj : (⟨(finProdFinEquiv (j, b)).val / R, div_lt_left (finProdFinEquiv (j, b))⟩ : Fin m) = j :=
      Fin.ext (finProd_div hR j b)
    rw [hi, hj]
  have hq_pos : ∀ I J, 0 < q I J := fun I J => div_pos (hp_pos _ _) hRR
  have hq_row : ∀ I, ∑ J, q I J = 1 := by
    intro I
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective I
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [hq_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsimpl : ∀ j : Fin m, (R : ℝ) * (p i j / (R : ℝ)) = p i j := fun j => by
      field_simp [hRR.ne']
    simp_rw [hsimpl]
    exact hp_row i
  have hq_col : ∀ J, ∑ I, q I J = 1 := by
    intro J
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective J
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [hq_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsimpl : ∀ i : Fin m, (R : ℝ) * (p i j / (R : ℝ)) = p i j := fun i => by
      field_simp [hRR.ne']
    simp_rw [hsimpl]
    exact hp_col j
  have hq_rev : ∀ I J, q I (Fin.rev J) = q I J := by
    intro I J
    dsimp [q]
    congr 1
    have hJ : (⟨(Fin.rev J).val / R, div_lt_left (Fin.rev J)⟩ : Fin m) =
        Fin.rev ⟨J.val / R, div_lt_left J⟩ := by
      ext
      simp only [Fin.val_rev]
      exact rev_div_mul m R hR J
    change p ⟨I.val / R, div_lt_left I⟩ ⟨(Fin.rev J).val / R, div_lt_left (Fin.rev J)⟩ =
      p ⟨I.val / R, div_lt_left I⟩ ⟨J.val / R, div_lt_left J⟩
    rw [hJ, hp_rev]
  let dpExt : ℕ → ℝ := fun k => if k = 0 then 1 else dp (k - 1)
  have hdpExt_pos : ∀ k, 0 < dpExt k := by
    intro k
    dsimp [dpExt]
    split_ifs
    · norm_num
    · exact hd_pos (k - 1)
  have hdq_interp : ∀ (k : ℕ) (r : Fin R),
      dq (k * R + r.val) =
        ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) * dp k +
        ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) * dpExt k := by
    intro k r
    let Lq : ℝ := ∑ I : Fin (m * R), ∑ J : Fin (m * R),
      if I.val + J.val = k * R + r.val then q I J else 0
    have hLq : Lq =
        ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) *
          (∑ i : Fin m, ∑ j : Fin m, if i.val + j.val = k then p i j else 0) +
        ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) *
          (if k = 0 then 0 else ∑ i : Fin m, ∑ j : Fin m, if i.val + j.val = k - 1 then p i j else 0) := by
      dsimp [Lq]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, hq_val]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin R))) (t := (Finset.univ : Finset (Fin m)))]
      have hsplit : ∀ i j : Fin m,
          (∑ a : Fin R, ∑ b : Fin R,
            if (finProdFinEquiv (i, a)).val + (finProdFinEquiv (j, b)).val = k * R + r.val
            then p i j / (R : ℝ) else 0) =
          (if i.val + j.val = k then ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) * p i j else 0) +
          (if k ≠ 0 ∧ i.val + j.val = k - 1 then ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) * p i j else 0) := by
        intro i j
        have hcond : ∀ a b : Fin R,
            ((finProdFinEquiv (i, a)).val + (finProdFinEquiv (j, b)).val = k * R + r.val) ↔
            ((i.val + j.val = k ∧ a.val + b.val = r.val) ∨
             (k ≠ 0 ∧ i.val + j.val = k - 1 ∧ a.val + b.val = R + r.val)) := by
          intro a b
          rw [finProd_val, finProd_val]
          have ha : a.val < R := a.isLt
          have hb : b.val < R := b.isLt
          have hr : r.val < R := r.isLt
          constructor
          · intro h
            have h1 : (i.val + j.val) * R + (a.val + b.val) = k * R + r.val := by linarith
            by_cases hab : a.val + b.val < R
            · left
              have hq1 : i.val + j.val = k := by nlinarith
              exact ⟨hq1, by nlinarith⟩
            · right
              have hq1 : i.val + j.val + 1 = k := by nlinarith
              exact ⟨by omega, by omega, by nlinarith⟩
          · rintro (⟨h1, h2⟩ | ⟨hk0, h1, h2⟩)
            · nlinarith
            · have hk1 : i.val + j.val + 1 = k := by omega
              nlinarith
        rw [← Fintype.sum_prod_type']
        simp_rw [hcond]
        by_cases h1 : i.val + j.val = k
        · have h2 : ¬ (k ≠ 0 ∧ i.val + j.val = k - 1) := by omega
          rw [if_pos h1, if_neg h2, add_zero]
          have hsimp : ∀ ab : Fin R × Fin R,
              ((i.val + j.val = k ∧ ab.1.val + ab.2.val = r.val) ∨
               (k ≠ 0 ∧ i.val + j.val = k - 1 ∧ ab.1.val + ab.2.val = R + r.val)) ↔
              (ab.1.val + ab.2.val = r.val) := by
            intro ab; constructor
            · rintro (⟨_, ha⟩ | ⟨hk0, h1', _⟩)
              · exact ha
              · omega
            · intro ha; exact Or.inl ⟨h1, ha⟩
          simp_rw [hsimp, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          rw [count_pairs_add_eq R r]
          ring
        · by_cases h2 : k ≠ 0 ∧ i.val + j.val = k - 1
          · rw [if_neg h1, if_pos h2, zero_add]
            have hsimp : ∀ ab : Fin R × Fin R,
                ((i.val + j.val = k ∧ ab.1.val + ab.2.val = r.val) ∨
                 (k ≠ 0 ∧ i.val + j.val = k - 1 ∧ ab.1.val + ab.2.val = R + r.val)) ↔
                (ab.1.val + ab.2.val = R + r.val) := by
              intro ab; constructor
              · rintro (⟨h1', _⟩ | ⟨_, _, ha⟩)
                · exact (h1 h1').elim
                · exact ha
              · intro ha; exact Or.inr ⟨h2.1, h2.2, ha⟩
            simp_rw [hsimp, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            rw [count_pairs_add_eq_shift R r]
            ring
          · rw [if_neg h1, if_neg h2, add_zero]
            refine Finset.sum_eq_zero fun ab _ => ?_
            rw [if_neg]
            rintro (⟨h1', _⟩ | ⟨hk0, h2', _⟩)
            · exact h1 h1'
            · exact h2 ⟨hk0, h2'⟩
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      · by_cases hk : k = 0
        · rw [if_pos hk, mul_zero]
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          rw [if_neg (by intro h; exact h.1 hk)]
        · rw [if_neg hk, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i.val + j.val = k - 1
          · rw [if_pos ⟨hk, hij⟩, if_pos hij]
          · rw [if_neg (fun h => hij h.2), if_neg hij, mul_zero]
    have hcoeff : ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) + ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) = 1 := by
      have hr : r.val + 1 ≤ R := r.isLt
      have hsumN : (r.val + 1) + (R - 1 - r.val) = R := by omega
      have hsumR : ((r.val + 1 : ℕ) : ℝ) + ((R - 1 - r.val : ℕ) : ℝ) = (R : ℝ) := by
        exact_mod_cast hsumN
      field_simp [hRR.ne']
      linarith
    dsimp [dq]
    change 1 - Lq = _
    rw [hLq]
    by_cases hk : k = 0
    · dsimp [dp, dpExt]
      rw [if_pos hk, if_pos hk]
      nlinarith [hcoeff]
    · dsimp [dp, dpExt]
      rw [if_neg hk, if_neg hk]
      nlinarith [hcoeff]
  have hdq_pos : ∀ K, 0 < dq K := by
    intro K
    have hmod : K % R < R := Nat.mod_lt K hR
    have hK : K = (K / R) * R + K % R := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    rw [hK, hdq_interp (K / R) ⟨K % R, hmod⟩]
    have h1 : 0 < ((K % R + 1 : ℕ) : ℝ) / (R : ℝ) * dp (K / R) := by
      refine mul_pos (div_pos (by positivity) hRR) (hd_pos (K / R))
    have h2 : 0 ≤ ((R - 1 - K % R : ℕ) : ℝ) / (R : ℝ) * dpExt (K / R) := by
      refine mul_nonneg (by positivity) (hdpExt_pos (K / R)).le
    linarith
  have hcell_eq :
      (∑ I : Fin (m * R), ∑ J : Fin (m * R), q I J * Real.log ((m * R : ℕ) * q I J)) / (m * R : ℕ) =
      (∑ i : Fin m, ∑ j : Fin m, p i j * Real.log ((m : ℕ) * p i j)) / (m : ℕ) := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, hq_val]
    have harg : ∀ i j : Fin m, ((m * R : ℕ) : ℝ) * (p i j / (R : ℝ)) = (m : ℝ) * p i j := by
      intro i j; push_cast; field_simp [hRR.ne']
    simp_rw [harg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum1 : ∀ i : Fin m,
        (R : ℝ) * ∑ j : Fin m, (R : ℝ) * (p i j / (R : ℝ) * Real.log ((m : ℝ) * p i j)) =
          (R : ℝ) * ∑ j : Fin m, p i j * Real.log ((m : ℝ) * p i j) := by
      intro i
      congr 1
      refine Finset.sum_congr rfl fun j _ => by field_simp [hRR.ne']
    simp_rw [hsum1, ← Finset.mul_sum]
    push_cast
    rw [mul_comm (R : ℝ), mul_div_mul_right _ _ hRR.ne']
  have hdiag_le :
      (∑ K ∈ Finset.range (2 * (m * R)), dq K * Real.log (dq K)) / (m * R : ℕ) ≤
      (∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k)) / (m : ℕ) := by
    have hsplit_range :
        (∑ K ∈ Finset.range (2 * (m * R)), dq K * Real.log (dq K)) =
        ∑ k ∈ Finset.range (2 * m), ∑ r : Fin R,
          dq (k * R + r.val) * Real.log (dq (k * R + r.val)) := by
      rw [show 2 * (m * R) = (2 * m) * R by ring, ← Fin.sum_univ_eq_sum_range,
          ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp_rw [finProd_val]
      rw [Fin.sum_univ_eq_sum_range (fun k => ∑ r : Fin R, dq (k * R + r.val) * Real.log (dq (k * R + r.val)))]
    rw [hsplit_range]
    have hstep : ∀ k ∈ Finset.range (2 * m), ∀ r : Fin R,
        dq (k * R + r.val) * Real.log (dq (k * R + r.val)) ≤
        ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) * (dp k * Real.log (dp k)) +
        ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) * (dpExt k * Real.log (dpExt k)) := by
      intro k _ r
      rw [hdq_interp k r]
      have ha : 0 ≤ ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) := by positivity
      have hb : 0 ≤ ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) := by positivity
      have hab : ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) + ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) = 1 := by
        have hr : r.val + 1 ≤ R := r.isLt
        have hsumN : (r.val + 1) + (R - 1 - r.val) = R := by omega
        have hsumR : ((r.val + 1 : ℕ) : ℝ) + ((R - 1 - r.val : ℕ) : ℝ) = (R : ℝ) := by
          exact_mod_cast hsumN
        field_simp [hRR.ne']
        linarith
      have hconv := Real.convexOn_mul_log.2
        (show dp k ∈ Set.Ici (0 : ℝ) from (hd_pos k).le)
        (show dpExt k ∈ Set.Ici (0 : ℝ) from (hdpExt_pos k).le) ha hb hab
      simpa [smul_eq_mul] using hconv
    have hsum_le :
        (∑ k ∈ Finset.range (2 * m), ∑ r : Fin R,
          dq (k * R + r.val) * Real.log (dq (k * R + r.val))) ≤
        ∑ r : Fin R, (
          ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) * (∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k)) +
          ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) * (∑ k ∈ Finset.range (2 * m), dpExt k * Real.log (dpExt k))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun r _ => ?_
      calc
        ∑ k ∈ Finset.range (2 * m), dq (k * R + r.val) * Real.log (dq (k * R + r.val))
            ≤ ∑ k ∈ Finset.range (2 * m),
                (((r.val + 1 : ℕ) : ℝ) / (R : ℝ) * (dp k * Real.log (dp k)) +
                 ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) * (dpExt k * Real.log (dpExt k))) :=
              Finset.sum_le_sum fun k hk => hstep k hk r
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hshift_eq :
        (∑ k ∈ Finset.range (2 * m), dpExt k * Real.log (dpExt k)) =
        ∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k) := by
      have hm2 : 2 * m = (2 * m - 1) + 1 := by omega
      have hlast : dp (2 * m - 1) = 1 := by
        dsimp [dp]
        have hzero : (∑ i : Fin m, ∑ j : Fin m, if i.val + j.val = 2 * m - 1 then p i j else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          rw [if_neg]; omega
        rw [hzero]; norm_num
      rw [hm2, Finset.sum_range_succ', Finset.sum_range_succ]
      simp [dpExt, hlast]
    rw [hshift_eq] at hsum_le
    have hsum_eq :
        (∑ r : Fin R, (
          ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) * (∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k)) +
          ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) * (∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k)))) =
        (R : ℝ) * ∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k) := by
      have hterm : ∀ r : Fin R,
          ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) * (∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k)) +
          ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) * (∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k)) =
          ∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k) := by
        intro r
        have hr : r.val + 1 ≤ R := r.isLt
        have hsumN : (r.val + 1) + (R - 1 - r.val) = R := by omega
        have hsumR : ((r.val + 1 : ℕ) : ℝ) + ((R - 1 - r.val : ℕ) : ℝ) = (R : ℝ) := by
          exact_mod_cast hsumN
        rw [← add_mul]
        have h1 : ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) + ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) = 1 := by
          field_simp [hRR.ne']; linarith
        rw [h1, one_mul]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_eq] at hsum_le
    have hMR : (0 : ℝ) < (m * R : ℕ) := by exact_mod_cast Nat.mul_pos hm hR
    have hdiv : ((R : ℝ) * ∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k)) / ((m * R : ℕ) : ℝ) =
        (∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k)) / (m : ℝ) := by
      push_cast; field_simp [hRR.ne', hmR.ne']
    exact (div_le_div_of_nonneg_right hsum_le hMR.le).trans_eq hdiv
  refine ⟨hq_pos, hq_row, hq_col, hq_rev, hdq_pos, ?_⟩
  rw [add_div, add_div, mul_div_assoc, mul_div_assoc, hcell_eq]
  linarith

-- Part 3: Quadrant counts on Fin (2 * m) x Fin (2 * m)

private lemma quad1_card (m : ℕ) :
    ((Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
      (fun xy => xy.1.val + xy.2.val < 2 * m ∧ xy.1.val ≤ xy.2.val)).card = m * (m + 1) := by
  have h1 :
      ((Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
        (fun xy => xy.1.val + xy.2.val < 2 * m ∧ xy.1.val ≤ xy.2.val)).card =
      ∑ x : Fin (2 * m),
        ((Finset.univ : Finset (Fin (2 * m))).filter
          (fun y => x.val + y.val < 2 * m ∧ x.val ≤ y.val)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  rw [h1]
  have hrow : ∀ x : Fin (2 * m),
      ((Finset.univ : Finset (Fin (2 * m))).filter
        (fun y => x.val + y.val < 2 * m ∧ x.val ≤ y.val)).card =
      if x.val < m then 2 * (m - x.val) else 0 := by
    intro x
    split_ifs with hx
    · have hbij :
          ((Finset.univ : Finset (Fin (2 * m))).filter
            (fun y => x.val + y.val < 2 * m ∧ x.val ≤ y.val)).card =
          (Finset.Ico x.val (2 * m - x.val)).card := by
        refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          simp only [Finset.mem_Ico]; omega
        · intro y1 _ y2 _ heq; exact Fin.ext heq
        · intro y hy
          simp only [Finset.mem_Ico] at hy
          refine ⟨⟨y, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hbij, Nat.card_Ico]; omega
    · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y _ => ?_)
      omega
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun x => if x < m then 2 * (m - x) else 0)]
  have htrunc :
      (∑ x ∈ Finset.range (2 * m), if x < m then 2 * (m - x) else 0) =
      ∑ x ∈ Finset.range m, 2 * (m - x) := by
    rw [show 2 * m = m + m by ring, Finset.sum_range_add]
    have hright : (∑ x ∈ Finset.range m, if m + x < m then 2 * (m - (m + x)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => if_neg (by omega)
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun x hx => if_pos (Finset.mem_range.mp hx)
  rw [htrunc]
  clear h1 hrow htrunc
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hstep : (∑ x ∈ Finset.range k, 2 * (k + 1 - (x + 1))) = ∑ x ∈ Finset.range k, 2 * (k - x) := by
      refine Finset.sum_congr rfl fun x _ => by congr 1; omega
    rw [hstep, ih]
    simp only [Nat.sub_zero]
    ring

private lemma quad2_card (m : ℕ) :
    ((Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
      (fun xy => xy.1.val + xy.2.val < 2 * m ∧ xy.2.val < xy.1.val)).card = m * m := by
  let S1 := (Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
    (fun xy => xy.1.val + xy.2.val < 2 * m ∧ xy.1.val ≤ xy.2.val)
  let S2 := (Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
    (fun xy => xy.1.val + xy.2.val < 2 * m ∧ xy.2.val < xy.1.val)
  let Slt := (Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
    (fun xy => xy.1.val + xy.2.val < 2 * m ∧ xy.1.val < xy.2.val)
  let Sdiag := (Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
    (fun xy => xy.1.val + xy.2.val < 2 * m ∧ xy.1.val = xy.2.val)
  have h2eq : S2.card = Slt.card := by
    refine Finset.card_bij (fun xy _ => (xy.2, xy.1)) ?_ ?_ ?_
    · intro xy hxy
      simp only [S2, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
      omega
    · intro xy1 _ xy2 _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro xy hxy
      simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      refine ⟨(xy.2, xy.1), ?_, rfl⟩
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hdisj : Disjoint Slt Sdiag := by
    rw [Finset.disjoint_left]
    intro xy h1 h2
    simp only [Slt, Sdiag, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hunion : Slt ∪ Sdiag = S1 := by
    ext xy
    simp only [S1, Slt, Sdiag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdiag : Sdiag.card = m := by
    have hbij : Sdiag.card = (Finset.range m).card := by
      refine Finset.card_bij (fun xy _ => xy.1.val) ?_ ?_ ?_
      · intro xy hxy
        simp only [Sdiag, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
        simp only [Finset.mem_range]; omega
      · intro xy1 h1 xy2 h2 heq
        simp only [Sdiag, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        ext <;> omega
      · intro a ha
        have ha' : a < m := Finset.mem_range.mp ha
        refine ⟨(⟨a, by omega⟩, ⟨a, by omega⟩), ?_, rfl⟩
        simp only [Sdiag, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, trivial⟩
    rw [hbij, Finset.card_range]
  have h1card : S1.card = m * (m + 1) := quad1_card m
  have hsum : Slt.card + Sdiag.card = S1.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  change S2.card = m * m
  nlinarith

private lemma quad3_card (m : ℕ) :
    ((Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
      (fun xy => 2 * m ≤ xy.1.val + xy.2.val ∧ xy.1.val ≤ xy.2.val)).card = m * m := by
  have hbij :
      ((Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
        (fun xy => 2 * m ≤ xy.1.val + xy.2.val ∧ xy.1.val ≤ xy.2.val)).card =
      ((Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
        (fun xy => xy.1.val + xy.2.val < 2 * m ∧ xy.2.val < xy.1.val)).card := by
    refine Finset.card_bij (fun xy _ => (xy.1, Fin.rev xy.2)) ?_ ?_ ?_
    · intro xy hxy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hxy ⊢
      omega
    · intro xy1 _ xy2 _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext h1 (Fin.rev_injective h2)
    · intro xy hxy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      refine ⟨(xy.1, Fin.rev xy.2), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]
      omega
  rw [hbij, quad2_card]

private lemma quad4_card (m : ℕ) :
    ((Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
      (fun xy => 2 * m ≤ xy.1.val + xy.2.val ∧ xy.2.val < xy.1.val)).card = m * (m - 1) := by
  let U : Finset (Fin (2 * m) × Fin (2 * m)) := Finset.univ
  let S1 := U.filter (fun xy => xy.1.val + xy.2.val < 2 * m ∧ xy.1.val ≤ xy.2.val)
  let S2 := U.filter (fun xy => xy.1.val + xy.2.val < 2 * m ∧ xy.2.val < xy.1.val)
  let S3 := U.filter (fun xy => 2 * m ≤ xy.1.val + xy.2.val ∧ xy.1.val ≤ xy.2.val)
  let S4 := U.filter (fun xy => 2 * m ≤ xy.1.val + xy.2.val ∧ xy.2.val < xy.1.val)
  have h12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro xy h1 h2
    simp only [S1, S2, U, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have h34 : Disjoint S3 S4 := by
    rw [Finset.disjoint_left]; intro xy h1 h2
    simp only [S3, S4, U, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have h1234 : Disjoint (S1 ∪ S2) (S3 ∪ S4) := by
    rw [Finset.disjoint_left]; intro xy h1 h2
    simp only [S1, S2, S3, S4, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hunion : (S1 ∪ S2) ∪ (S3 ∪ S4) = U := by
    ext xy
    simp only [S1, S2, S3, S4, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have htot : S1.card + S2.card + S3.card + S4.card = 4 * m * m := by
    have hu : ((S1 ∪ S2) ∪ (S3 ∪ S4)).card = U.card := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint h1234, Finset.card_union_of_disjoint h12,
        Finset.card_union_of_disjoint h34] at hu
    have huc : U.card = 4 * m * m := by
      simp [U, Fintype.card_prod, Fintype.card_fin]; ring
    omega
  have h1c : S1.card = m * (m + 1) := quad1_card m
  have h2c : S2.card = m * m := quad2_card m
  have h3c : S3.card = m * m := quad3_card m
  change S4.card = m * (m - 1)
  cases m with
  | zero => simp [S4, U]
  | succ k =>
    have hmul : (k + 1) * (k + 1 - 1) = (k + 1) * k := by simp
    rw [hmul]
    nlinarith

-- Part 4: Exact universal finite dual lower bound for M = N * (2 * m)

private lemma dual_block_bound {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    (q : Fin (N * (2 * m)) → Fin (N * (2 * m)) → ℝ)
    (hq_pos : ∀ I J, 0 < q I J)
    (hq_row : ∀ I, ∑ J, q I J = 1)
    (hq_col : ∀ J, ∑ I, q I J = 1)
    (hq_rev : ∀ I J, q I (Fin.rev J) = q I J)
    (hdq_pos : ∀ K, 0 < 1 - ∑ I : Fin (N * (2 * m)), ∑ J : Fin (N * (2 * m)),
      if I.val + J.val = K then q I J else 0)
    (U : Fin N → ℝ) (V : Fin (2 * N) → ℝ)
    (hU_sym : ∀ a, U (Fin.rev a) = U a)
    (hV_sym : ∀ c, V (Fin.rev c) = V c) :
    let L := 2 * m
    let M := N * L
    let dq := fun K : ℕ => 1 - ∑ I : Fin M, ∑ J : Fin M, if I.val + J.val = K then q I J else 0
    3 + (2 / (N : ℝ)) * (∑ a : Fin N, U a) +
      (2 / (N : ℝ)) * (∑ c : Fin (2 * N), (V c - Real.exp (V c - 1))) -
      (1 / (4 * (N : ℝ) ^ 2)) *
        ∑ a : Fin N, ∑ b : Fin N,
          Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) *
          (Real.exp (V ⟨a.val + b.val, by omega⟩) +
           Real.exp (V ⟨a.val + b.val + 1, by omega⟩)) *
          (Real.exp (V ⟨N + a.val - b.val - 1, by omega⟩) +
           Real.exp (V ⟨N + a.val - b.val, by omega⟩)) ≤
    3 + ((∑ I : Fin M, ∑ J : Fin M, q I J * Real.log ((M : ℕ) * q I J)) +
      2 * ∑ K ∈ Finset.range (2 * M), dq K * Real.log (dq K)) / (M : ℕ) := by
  intro L M dq
  have hL : 0 < L := by dsimp [L]; omega
  have hM : 0 < M := Nat.mul_pos hN hL
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let uB : Fin M → ℝ := fun I => U ⟨I.val / L, div_lt_left I⟩
  let vB : ℕ → ℝ := fun K => if h : K < 2 * M then
    V ⟨K / L, Nat.div_lt_of_lt_mul (by
      have h1 : 2 * M = L * (2 * N) := by dsimp [M]; ring
      omega)⟩ else 0
  have huB_prod : ∀ (a : Fin N) (x : Fin L), uB (finProdFinEquiv (a, x)) = U a := by
    intro a x
    dsimp [uB]
    congr 1
    exact Fin.ext (finProd_div hL a x)
  have hvB_prod : ∀ (c : Fin (2 * N)) (r : Fin L), vB (finProdFinEquiv (c, r)).val = V c := by
    intro c r
    dsimp [vB]
    have hlt : (finProdFinEquiv (c, r)).val < 2 * M := by
      have hlt0 := (finProdFinEquiv (c, r)).isLt
      have h2M : 2 * M = (2 * N) * L := by dsimp [M]; ring
      omega
    rw [dif_pos hlt]
    congr 1
    exact Fin.ext (finProd_div hL c r)
  have hcell_gibbs : ∀ I J : Fin M,
      q I J * (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val)) -
        Real.exp (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val) - 1) / (M : ℝ) ≤
      q I J * Real.log ((M : ℝ) * q I J) := by
    intro I J
    have hMq : 0 < (M : ℝ) * q I J := mul_pos hMR (hq_pos I J)
    have hg := gibbs_ineq hMq (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val))
    have hdiv := div_le_div_of_nonneg_right hg hMR.le
    have h1 : ((M : ℝ) * q I J * (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val)) -
        Real.exp (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val) - 1)) / (M : ℝ) =
        q I J * (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val)) -
        Real.exp (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val) - 1) / (M : ℝ) := by
      field_simp [hMR.ne']
    have h2 : ((M : ℝ) * q I J * Real.log ((M : ℝ) * q I J)) / (M : ℝ) =
        q I J * Real.log ((M : ℝ) * q I J) := by
      field_simp [hMR.ne']
    linarith
  have hdiag_gibbs : ∀ K ∈ Finset.range (2 * M),
      dq K * vB K - Real.exp (vB K - 1) ≤ dq K * Real.log (dq K) := by
    intro K _
    exact gibbs_ineq (hdq_pos K) (vB K)
  have hsum_uI : (∑ I : Fin M, ∑ J : Fin M, q I J * uB I) = (L : ℝ) * ∑ a : Fin N, U a := by
    calc
      (∑ I : Fin M, ∑ J : Fin M, q I J * uB I)
          = ∑ I : Fin M, (∑ J : Fin M, q I J) * uB I := by
            refine Finset.sum_congr rfl fun I _ => by rw [Finset.sum_mul]
      _ = ∑ I : Fin M, uB I := by
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [hq_row I, one_mul]
      _ = ∑ a : Fin N, ∑ x : Fin L, uB (finProdFinEquiv (a, x)) := by
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      _ = (L : ℝ) * ∑ a : Fin N, U a := by
            simp_rw [huB_prod, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
  have hsum_uJ : (∑ I : Fin M, ∑ J : Fin M, q I J * uB J) = (L : ℝ) * ∑ a : Fin N, U a := by
    rw [Finset.sum_comm]
    calc
      (∑ J : Fin M, ∑ I : Fin M, q I J * uB J)
          = ∑ J : Fin M, (∑ I : Fin M, q I J) * uB J := by
            refine Finset.sum_congr rfl fun J _ => by rw [Finset.sum_mul]
      _ = ∑ J : Fin M, uB J := by
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [hq_col J, one_mul]
      _ = ∑ a : Fin N, ∑ x : Fin L, uB (finProdFinEquiv (a, x)) := by
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      _ = (L : ℝ) * ∑ a : Fin N, U a := by
            simp_rw [huB_prod, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
  have hsum_vrev :
      (∑ I : Fin M, ∑ J : Fin M, q I J * vB (I.val + (Fin.rev J).val)) =
      ∑ I : Fin M, ∑ J : Fin M, q I J * vB (I.val + J.val) := by
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Equiv.sum_comp (Fin.revPerm (n := M))]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [Fin.revPerm_apply, hq_rev, Fin.rev_rev]
  have hsum_v_comb :
      (∑ I : Fin M, ∑ J : Fin M, q I J * vB (I.val + J.val)) +
      (∑ K ∈ Finset.range (2 * M), dq K * vB K) =
      (L : ℝ) * ∑ c : Fin (2 * N), V c := by
    have hq_group :
        (∑ I : Fin M, ∑ J : Fin M, q I J * vB (I.val + J.val)) =
        ∑ K ∈ Finset.range (2 * M),
          (∑ I : Fin M, ∑ J : Fin M, if I.val + J.val = K then q I J else 0) * vB K := by
      have h1 : ∀ I J : Fin M,
          q I J * vB (I.val + J.val) =
          ∑ K ∈ Finset.range (2 * M), if I.val + J.val = K then q I J * vB K else 0 := by
        intro I J
        rw [Finset.sum_ite_eq]
        rw [if_pos (Finset.mem_range.mpr (by omega))]
      simp_rw [h1]
      trans (∑ I : Fin M, ∑ K ∈ Finset.range (2 * M), ∑ J : Fin M,
          if I.val + J.val = K then q I J * vB K else 0)
      · refine Finset.sum_congr rfl fun I _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun J _ => by split_ifs <;> ring
    rw [hq_group, ← Finset.sum_add_distrib]
    have hcancel : ∀ K ∈ Finset.range (2 * M),
        (∑ I : Fin M, ∑ J : Fin M, if I.val + J.val = K then q I J else 0) * vB K + dq K * vB K =
        vB K := by
      intro K _; dsimp [dq]; ring
    rw [Finset.sum_congr rfl hcancel]
    have h2M : 2 * M = (2 * N) * L := by dsimp [M]; ring
    rw [h2M, ← Fin.sum_univ_eq_sum_range,
        ← Equiv.sum_comp (finProdFinEquiv (m := 2 * N) (n := L)), Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    change (∑ r : Fin L, vB (finProdFinEquiv (c, r)).val) = (L : ℝ) * V c
    simp_rw [hvB_prod, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_exp_v :
      (∑ K ∈ Finset.range (2 * M), Real.exp (vB K - 1)) =
      (L : ℝ) * ∑ c : Fin (2 * N), Real.exp (V c - 1) := by
    have h2M : 2 * M = (2 * N) * L := by dsimp [M]; ring
    rw [h2M, ← Fin.sum_univ_eq_sum_range,
        ← Equiv.sum_comp (finProdFinEquiv (m := 2 * N) (n := L)), Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    change (∑ r : Fin L, Real.exp (vB (finProdFinEquiv (c, r)).val - 1)) = (L : ℝ) * Real.exp (V c - 1)
    simp_rw [hvB_prod, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_exp_dbl :
      (∑ I : Fin M, ∑ J : Fin M,
        Real.exp (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val) - 1)) =
      ((m : ℝ) * (m : ℝ)) *
        ∑ a : Fin N, ∑ b : Fin N,
          Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) *
          (Real.exp (V ⟨a.val + b.val, by omega⟩) +
           Real.exp (V ⟨a.val + b.val + 1, by omega⟩)) *
          (Real.exp (V ⟨N + a.val - b.val - 1, by omega⟩) +
           Real.exp (V ⟨N + a.val - b.val, by omega⟩)) := by
    rw [← Equiv.sum_comp (finProdFinEquiv (m := N) (n := L)), Fintype.sum_prod_type]
    have hinner_split : ∀ (a : Fin N) (x : Fin L),
        (∑ J : Fin M,
          Real.exp (uB (finProdFinEquiv (a, x)) + uB J +
            vB ((finProdFinEquiv (a, x)).val + J.val) +
            vB ((finProdFinEquiv (a, x)).val + (Fin.rev J).val) - 1)) =
        ∑ b : Fin N, ∑ y : Fin L,
          Real.exp (uB (finProdFinEquiv (a, x)) + uB (finProdFinEquiv (b, y)) +
            vB ((finProdFinEquiv (a, x)).val + (finProdFinEquiv (b, y)).val) +
            vB ((finProdFinEquiv (a, x)).val + (Fin.rev (finProdFinEquiv (b, y))).val) - 1) := by
      intro a x
      rw [← Equiv.sum_comp (finProdFinEquiv (m := N) (n := L)), Fintype.sum_prod_type]
    simp_rw [hinner_split]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin L))) (t := (Finset.univ : Finset (Fin N)))]
    let E1 : Fin N → Fin N → ℝ := fun a b =>
      Real.exp (U a + U b + V ⟨a.val + b.val, by omega⟩ + V ⟨N + a.val - b.val - 1, by omega⟩ - 1)
    let E2 : Fin N → Fin N → ℝ := fun a b =>
      Real.exp (U a + U b + V ⟨a.val + b.val, by omega⟩ + V ⟨N + a.val - b.val, by omega⟩ - 1)
    let E3 : Fin N → Fin N → ℝ := fun a b =>
      Real.exp (U a + U b + V ⟨a.val + b.val + 1, by omega⟩ + V ⟨N + a.val - b.val - 1, by omega⟩ - 1)
    let E4 : Fin N → Fin N → ℝ := fun a b =>
      Real.exp (U a + U b + V ⟨a.val + b.val + 1, by omega⟩ + V ⟨N + a.val - b.val, by omega⟩ - 1)
    have hblock : ∀ a b : Fin N,
        (∑ x : Fin L, ∑ y : Fin L,
          Real.exp (uB (finProdFinEquiv (a, x)) + uB (finProdFinEquiv (b, y)) +
            vB ((finProdFinEquiv (a, x)).val + (finProdFinEquiv (b, y)).val) +
            vB ((finProdFinEquiv (a, x)).val + (Fin.rev (finProdFinEquiv (b, y))).val) - 1)) =
        ((m * (m + 1) : ℕ) : ℝ) * E1 a b + ((m * m : ℕ) : ℝ) * E2 a b +
        ((m * m : ℕ) : ℝ) * E3 a b + ((m * (m - 1) : ℕ) : ℝ) * E4 a b := by
      intro a b
      rw [← Fintype.sum_prod_type']
      have hterm : ∀ xy : Fin L × Fin L,
          Real.exp (uB (finProdFinEquiv (a, xy.1)) + uB (finProdFinEquiv (b, xy.2)) +
            vB ((finProdFinEquiv (a, xy.1)).val + (finProdFinEquiv (b, xy.2)).val) +
            vB ((finProdFinEquiv (a, xy.1)).val + (Fin.rev (finProdFinEquiv (b, xy.2))).val) - 1) =
          (if xy.1.val + xy.2.val < L ∧ xy.1.val ≤ xy.2.val then E1 a b else 0) +
          (if xy.1.val + xy.2.val < L ∧ xy.2.val < xy.1.val then E2 a b else 0) +
          (if L ≤ xy.1.val + xy.2.val ∧ xy.1.val ≤ xy.2.val then E3 a b else 0) +
          (if L ≤ xy.1.val + xy.2.val ∧ xy.2.val < xy.1.val then E4 a b else 0) := by
        intro xy
        have hu1 : uB (finProdFinEquiv (a, xy.1)) = U a := huB_prod a xy.1
        have hu2 : uB (finProdFinEquiv (b, xy.2)) = U b := huB_prod b xy.2
        have hsum_val : (finProdFinEquiv (a, xy.1)).val + (finProdFinEquiv (b, xy.2)).val =
            (a.val + b.val) * L + (xy.1.val + xy.2.val) := by
          rw [finProd_val, finProd_val]; ring
        have hrev_val : (finProdFinEquiv (a, xy.1)).val + (Fin.rev (finProdFinEquiv (b, xy.2))).val =
            (N + a.val - b.val - 1) * L + (L - 1 + xy.1.val) - xy.2.val := by
          rw [Fin.val_rev, finProd_val, finProd_val]
          have h1 : (N + a.val - b.val - 1) * L + b.val * L + L = N * L + a.val * L := by
            have hb : b.val + 1 ≤ N + a.val := by omega
            have hsub : N + a.val - b.val - 1 + b.val + 1 = N + a.val := by omega
            calc
              (N + a.val - b.val - 1) * L + b.val * L + L
                  = (N + a.val - b.val - 1 + b.val + 1) * L := by ring
              _ = (N + a.val) * L := by rw [hsub]
              _ = N * L + a.val * L := by ring
          have h2 : b.val * L + xy.2.val < M := by
            rw [← finProd_val]; exact (finProdFinEquiv (b, xy.2)).isLt
          have h3 : M = N * L := rfl
          omega
        have hv1_lt : (finProdFinEquiv (a, xy.1)).val + (finProdFinEquiv (b, xy.2)).val < 2 * M := by
          have h1 := (finProdFinEquiv (a, xy.1)).isLt
          have h2 := (finProdFinEquiv (b, xy.2)).isLt
          omega
        have hv2_lt : (finProdFinEquiv (a, xy.1)).val + (Fin.rev (finProdFinEquiv (b, xy.2))).val < 2 * M := by
          have h1 := (finProdFinEquiv (a, xy.1)).isLt
          have h2 := (Fin.rev (finProdFinEquiv (b, xy.2))).isLt
          omega
        have hvB_eq : ∀ (K : ℕ) (hK : K < 2 * M) (c : Fin (2 * N)), K / L = c.val → vB K = V c := by
          intro K hK c hc
          dsimp only [vB]
          rw [dif_pos hK]
          congr 1
          exact Fin.ext hc
        have hv1 : vB ((finProdFinEquiv (a, xy.1)).val + (finProdFinEquiv (b, xy.2)).val) =
            if xy.1.val + xy.2.val < L
            then V ⟨a.val + b.val, by omega⟩
            else V ⟨a.val + b.val + 1, by omega⟩ := by
          split_ifs with hxy
          · refine hvB_eq _ hv1_lt _ ?_
            rw [hsum_val, Nat.mul_comm (a.val + b.val) L, Nat.mul_add_div hL,
                Nat.div_eq_of_lt hxy, add_zero]
          · refine hvB_eq _ hv1_lt _ ?_
            have hdecomp : (a.val + b.val) * L + (xy.1.val + xy.2.val) =
                (a.val + b.val + 1) * L + (xy.1.val + xy.2.val - L) := by
              have hsub : L + (xy.1.val + xy.2.val - L) = xy.1.val + xy.2.val := by omega
              calc
                (a.val + b.val) * L + (xy.1.val + xy.2.val)
                    = (a.val + b.val) * L + (L + (xy.1.val + xy.2.val - L)) := by rw [hsub]
                _ = (a.val + b.val + 1) * L + (xy.1.val + xy.2.val - L) := by ring
            rw [hsum_val, hdecomp, Nat.mul_comm (a.val + b.val + 1) L, Nat.mul_add_div hL,
                Nat.div_eq_of_lt (by have := xy.1.isLt; have := xy.2.isLt; omega), add_zero]
        have hv2 : vB ((finProdFinEquiv (a, xy.1)).val + (Fin.rev (finProdFinEquiv (b, xy.2))).val) =
            if xy.1.val ≤ xy.2.val
            then V ⟨N + a.val - b.val - 1, by omega⟩
            else V ⟨N + a.val - b.val, by omega⟩ := by
          split_ifs with hxy
          · refine hvB_eq _ hv2_lt _ ?_
            have hdecomp : (N + a.val - b.val - 1) * L + (L - 1 + xy.1.val) - xy.2.val =
                (N + a.val - b.val - 1) * L + (L - 1 + xy.1.val - xy.2.val) := by
              have := xy.2.isLt; omega
            rw [hrev_val, hdecomp, Nat.mul_comm (N + a.val - b.val - 1) L, Nat.mul_add_div hL,
                Nat.div_eq_of_lt (by have := xy.1.isLt; have := xy.2.isLt; omega), add_zero]
          · refine hvB_eq _ hv2_lt _ ?_
            have hdecomp : (N + a.val - b.val - 1) * L + (L - 1 + xy.1.val) - xy.2.val =
                (N + a.val - b.val) * L + (xy.1.val - xy.2.val - 1) := by
              have hb : b.val + 1 ≤ N + a.val := by omega
              have hsub : N + a.val - b.val - 1 + 1 = N + a.val - b.val := by omega
              have hmul : (N + a.val - b.val - 1) * L + L = (N + a.val - b.val) * L := by
                calc
                  (N + a.val - b.val - 1) * L + L = (N + a.val - b.val - 1 + 1) * L := by ring
                  _ = (N + a.val - b.val) * L := by rw [hsub]
              have := xy.1.isLt; have := xy.2.isLt; omega
            rw [hrev_val, hdecomp, Nat.mul_comm (N + a.val - b.val) L, Nat.mul_add_div hL,
                Nat.div_eq_of_lt (by have := xy.1.isLt; have := xy.2.isLt; omega), add_zero]
        rw [hu1, hu2, hv1, hv2]
        by_cases h1 : xy.1.val + xy.2.val < L <;> by_cases h2 : xy.1.val ≤ xy.2.val
        · have h1' : ¬ (L ≤ xy.1.val + xy.2.val) := by omega
          have h2' : ¬ (xy.2.val < xy.1.val) := by omega
          simp [h1, h2, h1', h2', E1]
        · have h1' : ¬ (L ≤ xy.1.val + xy.2.val) := by omega
          have h2' : xy.2.val < xy.1.val := by omega
          simp [h1, h2, h1', h2', E2]
        · have h1' : L ≤ xy.1.val + xy.2.val := by omega
          have h2' : ¬ (xy.2.val < xy.1.val) := by omega
          simp [h1, h2, h1', h2', E3]
        · have h1' : L ≤ xy.1.val + xy.2.val := by omega
          have h2' : xy.2.val < xy.1.val := by omega
          simp [h1, h2, h1', h2', E4]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      dsimp [L]
      rw [quad1_card m, quad2_card m, quad3_card m, quad4_card m]
    simp_rw [hblock, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hE1_eq_E4 : (∑ a : Fin N, ∑ b : Fin N, E1 a b) = ∑ a : Fin N, ∑ b : Fin N, E4 a b := by
      rw [← Equiv.sum_comp (Fin.revPerm (n := N))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Equiv.sum_comp (Fin.revPerm (n := N))]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Fin.revPerm_apply, E1, E4, hU_sym]
      have hidx1 : (⟨(Fin.rev a).val + (Fin.rev b).val, by omega⟩ : Fin (2 * N)) =
          Fin.rev ⟨a.val + b.val + 1, by omega⟩ := by
        ext; simp only [Fin.val_rev]; omega
      have hidx2 : (⟨N + (Fin.rev a).val - (Fin.rev b).val - 1, by omega⟩ : Fin (2 * N)) =
          Fin.rev ⟨N + a.val - b.val, by omega⟩ := by
        ext; simp only [Fin.val_rev]; omega
      rw [hidx1, hidx2, hV_sym, hV_sym]
    have hcast4 : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one]
    have hcast1 : ((m * (m + 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by push_cast; ring
    have hcast2 : ((m * m : ℕ) : ℝ) = (m : ℝ) * (m : ℝ) := by push_cast; ring
    rw [hcast1, hcast2, hcast4, hE1_eq_E4]
    have hcombine :
        (m : ℝ) * ((m : ℝ) + 1) * (∑ a : Fin N, ∑ b : Fin N, E4 a b) +
        (m : ℝ) * (m : ℝ) * (∑ a : Fin N, ∑ b : Fin N, E2 a b) +
        (m : ℝ) * (m : ℝ) * (∑ a : Fin N, ∑ b : Fin N, E3 a b) +
        (m : ℝ) * ((m : ℝ) - 1) * (∑ a : Fin N, ∑ b : Fin N, E4 a b) =
        ((m : ℝ) * (m : ℝ)) *
          ((∑ a : Fin N, ∑ b : Fin N, E1 a b) +
           (∑ a : Fin N, ∑ b : Fin N, E2 a b) +
           (∑ a : Fin N, ∑ b : Fin N, E3 a b) +
           (∑ a : Fin N, ∑ b : Fin N, E4 a b)) := by
      rw [hE1_eq_E4]; ring
    rw [hcombine]
    congr 1
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    dsimp [E1, E2, E3, E4]
    have hfac : ∀ u1 u2 v1 v2 w1 w2 : ℝ,
        Real.exp (u1 + u2 + v1 + w1 - 1) + Real.exp (u1 + u2 + v1 + w2 - 1) +
        Real.exp (u1 + u2 + v2 + w1 - 1) + Real.exp (u1 + u2 + v2 + w2 - 1) =
        Real.exp (u1 - 1 / 2) * Real.exp (u2 - 1 / 2) *
          (Real.exp v1 + Real.exp v2) * (Real.exp w1 + Real.exp w2) := by
      intro u1 u2 v1 v2 w1 w2
      have h1 : ∀ v w : ℝ, Real.exp (u1 + u2 + v + w - 1) =
          Real.exp (u1 - 1 / 2) * Real.exp (u2 - 1 / 2) * Real.exp v * Real.exp w := by
        intro v w
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [h1, h1, h1, h1]; ring
    exact hfac _ _ _ _ _ _
  have hsum_cells :
      (∑ I : Fin M, ∑ J : Fin M,
        (q I J * (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val)) -
         Real.exp (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val) - 1) / (M : ℝ))) ≤
      ∑ I : Fin M, ∑ J : Fin M, q I J * Real.log ((M : ℝ) * q I J) :=
    Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => hcell_gibbs I J
  have hsum_diags :
      (∑ K ∈ Finset.range (2 * M), (dq K * vB K - Real.exp (vB K - 1))) ≤
      ∑ K ∈ Finset.range (2 * M), dq K * Real.log (dq K) :=
    Finset.sum_le_sum fun K hK => hdiag_gibbs K hK
  have hcells_expand :
      (∑ I : Fin M, ∑ J : Fin M,
        (q I J * (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val)) -
         Real.exp (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val) - 1) / (M : ℝ))) =
      2 * (L : ℝ) * (∑ a : Fin N, U a) +
      2 * (∑ I : Fin M, ∑ J : Fin M, q I J * vB (I.val + J.val)) -
      (∑ I : Fin M, ∑ J : Fin M,
        Real.exp (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val) - 1)) / (M : ℝ) := by
    have hsplit : ∀ I J : Fin M,
        q I J * (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val)) -
          Real.exp (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val) - 1) / (M : ℝ) =
        (((q I J * uB I + q I J * uB J) + q I J * vB (I.val + J.val)) +
          q I J * vB (I.val + (Fin.rev J).val)) -
          Real.exp (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val) - 1) / (M : ℝ) := by
      intro I J; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hsum_uI, hsum_uJ, hsum_vrev]
    ring
  rw [hcells_expand, hsum_exp_dbl] at hsum_cells
  rw [Finset.sum_sub_distrib, hsum_exp_v] at hsum_diags
  have hcomb :
      2 * (L : ℝ) * (∑ a : Fin N, U a) +
      2 * (L : ℝ) * (∑ c : Fin (2 * N), V c) -
      2 * (L : ℝ) * (∑ c : Fin (2 * N), Real.exp (V c - 1)) -
      ((m : ℝ) * (m : ℝ)) *
        (∑ a : Fin N, ∑ b : Fin N,
          Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) *
          (Real.exp (V ⟨a.val + b.val, by omega⟩) +
           Real.exp (V ⟨a.val + b.val + 1, by omega⟩)) *
          (Real.exp (V ⟨N + a.val - b.val - 1, by omega⟩) +
           Real.exp (V ⟨N + a.val - b.val, by omega⟩))) / (M : ℝ) ≤
      (∑ I : Fin M, ∑ J : Fin M, q I J * Real.log ((M : ℝ) * q I J)) +
      2 * ∑ K ∈ Finset.range (2 * M), dq K * Real.log (dq K) := by
    linarith [hsum_v_comb]
  have hdiv := div_le_div_of_nonneg_right hcomb hMR.le
  have hM_eq : (M : ℝ) = (N : ℝ) * (2 * (m : ℝ)) := by
    dsimp [M, L]; push_cast; ring
  have hL_eq : (L : ℝ) = 2 * (m : ℝ) := by
    dsimp [L]; push_cast; ring
  have hdiag_sub :
      (∑ c : Fin (2 * N), (V c - Real.exp (V c - 1))) =
      (∑ c : Fin (2 * N), V c) - (∑ c : Fin (2 * N), Real.exp (V c - 1)) :=
    Finset.sum_sub_distrib _ _
  have hLHS_eq :
      (2 * (L : ℝ) * (∑ a : Fin N, U a) +
       2 * (L : ℝ) * (∑ c : Fin (2 * N), V c) -
       2 * (L : ℝ) * (∑ c : Fin (2 * N), Real.exp (V c - 1)) -
       ((m : ℝ) * (m : ℝ)) *
         (∑ a : Fin N, ∑ b : Fin N,
           Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) *
           (Real.exp (V ⟨a.val + b.val, by omega⟩) +
            Real.exp (V ⟨a.val + b.val + 1, by omega⟩)) *
           (Real.exp (V ⟨N + a.val - b.val - 1, by omega⟩) +
            Real.exp (V ⟨N + a.val - b.val, by omega⟩))) / (M : ℝ)) / (M : ℝ) =
      (2 / (N : ℝ)) * (∑ a : Fin N, U a) +
      (2 / (N : ℝ)) * (∑ c : Fin (2 * N), (V c - Real.exp (V c - 1))) -
      (1 / (4 * (N : ℝ) ^ 2)) *
        ∑ a : Fin N, ∑ b : Fin N,
          Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) *
          (Real.exp (V ⟨a.val + b.val, by omega⟩) +
           Real.exp (V ⟨a.val + b.val + 1, by omega⟩)) *
          (Real.exp (V ⟨N + a.val - b.val - 1, by omega⟩) +
           Real.exp (V ⟨N + a.val - b.val, by omega⟩)) := by
    rw [hdiag_sub, hM_eq, hL_eq]
    field_simp [hNR.ne', hmR.ne']
    ring
  linarith

-- Part 5: Explicit N = 24 symmetric dual certificate

private def uiHalf : List ℤ :=
  [
    537, 2110, 3600, 4983, 6241, 7359, 8330, 9146, 9805, 10302, 10635, 10802
  ]

private def viHalf : List ℤ :=
  [
    9889, 9630, 9289, 8855, 8318, 7674, 6923, 6070, 5128, 4113, 3044, 1943,
    833, -265, -1329, -2341, -3285, -4149, -4922, -5599, -6174, -6648, -7023, -7301
  ]

private def ewHalf : List ℕ :=
  [
    6400, 7491, 8694, 9984, 11322, 12661, 13952, 15138, 16169, 16993, 17569, 17864
  ]

private def evHalf : List ℕ :=
  [
    26883, 26196, 25318, 24243, 22975, 21542, 19984, 18350, 16700, 15088, 13559, 12145,
    10869, 9739, 8756, 7913, 7201, 6605, 6113, 5713, 5394, 5145, 4955, 4820
  ]

private def fold12 (a : Fin 24) : Fin 12 :=
  if h : a.val < 12 then ⟨a.val, h⟩ else ⟨23 - a.val, by omega⟩

private def fold24 (c : Fin 48) : Fin 24 :=
  if h : c.val < 24 then ⟨c.val, h⟩ else ⟨47 - c.val, by omega⟩

private lemma fold12_rev (a : Fin 24) : fold12 (Fin.rev a) = fold12 a := by
  unfold fold12
  split_ifs with h1 h2 h2
  · exfalso; simp only [Fin.val_rev] at h1; omega
  · ext; simp only [Fin.val_rev]; omega
  · ext; simp only [Fin.val_rev]; omega
  · exfalso; simp only [Fin.val_rev] at h1; omega

private lemma fold24_rev (c : Fin 48) : fold24 (Fin.rev c) = fold24 c := by
  unfold fold24
  split_ifs with h1 h2 h2
  · exfalso; simp only [Fin.val_rev] at h1; omega
  · ext; simp only [Fin.val_rev]; omega
  · ext; simp only [Fin.val_rev]; omega
  · exfalso; simp only [Fin.val_rev] at h1; omega

private def uInt (a : Fin 24) : ℤ := uiHalf.getD (fold12 a).val 0
private def vInt (c : Fin 48) : ℤ := viHalf.getD (fold24 c).val 0
private def ewInt (a : Fin 24) : ℕ := ewHalf.getD (fold12 a).val 0
private def evInt (c : Fin 48) : ℕ := evHalf.getD (fold24 c).val 0

private def expCert (r : ℤ) (E : ℕ) : Bool :=
  match r with
  | Int.ofNat s =>
      decide (s ≤ 10000 ∧
        (4320 * 10000 ^ 6 + 4320 * 10000 ^ 5 * s + 2160 * 10000 ^ 4 * s ^ 2 +
         720 * 10000 ^ 3 * s ^ 3 + 180 * 10000 ^ 2 * s ^ 4 + 36 * 10000 * s ^ 5 + 7 * s ^ 6) *
        10000 ≤ E * (4320 * 10000 ^ 6))
  | Int.negSucc s' =>
      let s := s' + 1
      decide (s ≤ 10000 ∧
        (120 * 10000 ^ 5) * 10000 ≤ E *
        (120 * 10000 ^ 5 + 120 * 10000 ^ 4 * s + 60 * 10000 ^ 3 * s ^ 2 +
         20 * 10000 ^ 2 * s ^ 3 + 5 * 10000 * s ^ 4 + s ^ 5))

private lemma exp_le_of_cert (r : ℤ) (E : ℕ) (hcert : expCert r E = true) :
    Real.exp ((r : ℝ) / 10000) ≤ (E : ℝ) / 10000 := by
  cases r with
  | ofNat s =>
    have hboth : s ≤ 10000 ∧
        (4320 * 10000 ^ 6 + 4320 * 10000 ^ 5 * s + 2160 * 10000 ^ 4 * s ^ 2 +
         720 * 10000 ^ 3 * s ^ 3 + 180 * 10000 ^ 2 * s ^ 4 + 36 * 10000 * s ^ 5 + 7 * s ^ 6) *
        10000 ≤ E * (4320 * 10000 ^ 6) := by
      simpa [expCert] using hcert
    let t : ℝ := (s : ℝ) / 10000
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      dsimp [t]
      have hs : (s : ℝ) ≤ 10000 := by exact_mod_cast hboth.1
      linarith
    have hexp := exp_le_poly6 ht0 ht1
    have hleR :
        ((4320 * 10000 ^ 6 + 4320 * 10000 ^ 5 * (s : ℝ) + 2160 * 10000 ^ 4 * (s : ℝ) ^ 2 +
         720 * 10000 ^ 3 * (s : ℝ) ^ 3 + 180 * 10000 ^ 2 * (s : ℝ) ^ 4 +
         36 * 10000 * (s : ℝ) ^ 5 + 7 * (s : ℝ) ^ 6) * 10000) ≤
        (E : ℝ) * (4320 * 10000 ^ 6) := by
      exact_mod_cast hboth.2
    have hpoly :
        1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + 7 * t ^ 6 / 4320 ≤
        (E : ℝ) / 10000 := by
      dsimp [t]
      linarith
    exact hexp.trans hpoly
  | negSucc s' =>
    let s : ℕ := s' + 1
    have hboth : s ≤ 10000 ∧
        (120 * 10000 ^ 5) * 10000 ≤ E *
        (120 * 10000 ^ 5 + 120 * 10000 ^ 4 * s + 60 * 10000 ^ 3 * s ^ 2 +
         20 * 10000 ^ 2 * s ^ 3 + 5 * 10000 * s ^ 4 + s ^ 5) := by
      simpa [expCert, s] using hcert
    let t : ℝ := (s : ℝ) / 10000
    have ht0 : 0 ≤ t := by positivity
    have hexp := exp_ge_poly5 ht0
    have hpoly_pos : 0 < 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 := by positivity
    have hleR :
        ((120 * 10000 ^ 5 : ℝ) * 10000) ≤
        (E : ℝ) * (120 * 10000 ^ 5 + 120 * 10000 ^ 4 * (s : ℝ) + 60 * 10000 ^ 3 * (s : ℝ) ^ 2 +
         20 * 10000 ^ 2 * (s : ℝ) ^ 3 + 5 * 10000 * (s : ℝ) ^ 4 + (s : ℝ) ^ 5) := by
      exact_mod_cast hboth.2
    have hcast : ((Int.negSucc s' : ℤ) : ℝ) / 10000 = -t := by
      rw [Int.cast_negSucc]
      dsimp [t, s]; push_cast; ring
    rw [hcast, Real.exp_neg]
    have hinv : (Real.exp t)⁻¹ ≤ (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120)⁻¹ :=
      inv_anti₀ hpoly_pos hexp
    have hrat : (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120)⁻¹ ≤ (E : ℝ) / 10000 := by
      rw [inv_le_iff_one_le_mul₀' hpoly_pos]
      have hmul : 1 ≤ ((E : ℝ) / 10000) *
          (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120) := by
        dsimp [t]
        linarith
      linarith
    exact hinv.trans hrat

private lemma ew_certs :
    ∀ a : Fin 12, expCert (uiHalf.getD a.val 0 - 5000) (ewHalf.getD a.val 0) = true := by decide

private lemma ev_certs :
    ∀ c : Fin 24, expCert (viHalf.getD c.val 0) (evHalf.getD c.val 0) = true := by decide

private lemma final_dual_int_bound :
    let B : ℤ := 10000
    let N : ℤ := 24
    let D4 : ℤ := 4 * N * N * B ^ 4
    let sumU : ℤ := ∑ a : Fin 24, uInt a
    let sumV : ℤ := ∑ c : Fin 48, vInt c
    let sumEv : ℤ := ∑ c : Fin 48, (evInt c : ℤ)
    let sumDbl : ℤ := ∑ a : Fin 24, ∑ b : Fin 24,
      (ewInt a : ℤ) * (ewInt b : ℤ) *
      ((evInt ⟨a.val + b.val, by omega⟩ : ℤ) + (evInt ⟨a.val + b.val + 1, by omega⟩ : ℤ)) *
      ((evInt ⟨24 + a.val - b.val - 1, by omega⟩ : ℤ) + (evInt ⟨24 + a.val - b.val, by omega⟩ : ℤ))
    1941 * D4 ≤
      1000 * (3 * D4 + 8 * N * B ^ 3 * (sumU + sumV) - 8 * N * B ^ 2 * 3679 * sumEv - sumDbl) := by
  decide

end SimkinH4Proof

private theorem dual : DualBound := by
  open SimkinH4Proof in
  rintro c ⟨m, hm, p, hp_pos, hp_row, hp_col, hp_rev, hd_pos, rfl⟩
  have href := refine_cost_le hm (R := 48) (by decide) p hp_pos hp_row hp_col hp_rev hd_pos
  obtain ⟨hq_pos, hq_row, hq_col, hq_rev, hdq_pos, hcost_ref⟩ := href
  have hMN : m * 48 = 24 * (2 * m) := by ring
  let e : Fin (24 * (2 * m)) ≃ Fin (m * 48) := finCongr hMN.symm
  let q0 : Fin (m * 48) → Fin (m * 48) → ℝ := fun I J =>
    p ⟨I.val / 48, div_lt_left I⟩ ⟨J.val / 48, div_lt_left J⟩ / (48 : ℝ)
  let q : Fin (24 * (2 * m)) → Fin (24 * (2 * m)) → ℝ := fun I J => q0 (e I) (e J)
  have hq_pos' : ∀ I J, 0 < q I J := fun I J => hq_pos (e I) (e J)
  have hq_row' : ∀ I, ∑ J, q I J = 1 := fun I => by
    dsimp [q]; rw [Equiv.sum_comp e (fun J => q0 (e I) J)]; exact hq_row (e I)
  have hq_col' : ∀ J, ∑ I, q I J = 1 := fun J => by
    dsimp [q]; rw [Equiv.sum_comp e (fun I => q0 I (e J))]; exact hq_col (e J)
  have hq_rev' : ∀ I J, q I (Fin.rev J) = q I J := fun I J => by
    dsimp [q]
    have hre : e (Fin.rev J) = Fin.rev (e J) := by
      ext; simp [e, Fin.val_rev, hMN]
    rw [hre]; exact hq_rev (e I) (e J)
  have hdq_eq : ∀ K : ℕ,
      (1 - ∑ I : Fin (24 * (2 * m)), ∑ J : Fin (24 * (2 * m)), if I.val + J.val = K then q I J else 0) =
      (1 - ∑ I : Fin (m * 48), ∑ J : Fin (m * 48), if I.val + J.val = K then q0 I J else 0) := by
    intro K
    congr 1
    dsimp [q]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp [e]
  have hdq_pos' : ∀ K, 0 < 1 - ∑ I : Fin (24 * (2 * m)), ∑ J : Fin (24 * (2 * m)),
      if I.val + J.val = K then q I J else 0 := by
    intro K; rw [hdq_eq K]; exact hdq_pos K
  have hcost_cast :
      3 + ((∑ I : Fin (24 * (2 * m)), ∑ J : Fin (24 * (2 * m)),
          q I J * Real.log ((24 * (2 * m) : ℕ) * q I J)) +
        2 * ∑ K ∈ Finset.range (2 * (24 * (2 * m))),
          (1 - ∑ I : Fin (24 * (2 * m)), ∑ J : Fin (24 * (2 * m)), if I.val + J.val = K then q I J else 0) *
          Real.log (1 - ∑ I : Fin (24 * (2 * m)), ∑ J : Fin (24 * (2 * m)), if I.val + J.val = K then q I J else 0)) /
        (24 * (2 * m) : ℕ) =
      3 + ((∑ I : Fin (m * 48), ∑ J : Fin (m * 48),
          q0 I J * Real.log ((m * 48 : ℕ) * q0 I J)) +
        2 * ∑ K ∈ Finset.range (2 * (m * 48)),
          (1 - ∑ I : Fin (m * 48), ∑ J : Fin (m * 48), if I.val + J.val = K then q0 I J else 0) *
          Real.log (1 - ∑ I : Fin (m * 48), ∑ J : Fin (m * 48), if I.val + J.val = K then q0 I J else 0)) /
        (m * 48 : ℕ) := by
    have hMNR : ((24 * (2 * m) : ℕ) : ℝ) = ((m * 48 : ℕ) : ℝ) := by exact_mod_cast hMN.symm
    have hcell_c :
        (∑ I : Fin (24 * (2 * m)), ∑ J : Fin (24 * (2 * m)),
          q I J * Real.log ((24 * (2 * m) : ℕ) * q I J)) =
        ∑ I : Fin (m * 48), ∑ J : Fin (m * 48), q0 I J * Real.log ((m * 48 : ℕ) * q0 I J) := by
      dsimp [q]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [hMNR]
    have hdiag_c :
        (∑ K ∈ Finset.range (2 * (24 * (2 * m))),
          (1 - ∑ I : Fin (24 * (2 * m)), ∑ J : Fin (24 * (2 * m)), if I.val + J.val = K then q I J else 0) *
          Real.log (1 - ∑ I : Fin (24 * (2 * m)), ∑ J : Fin (24 * (2 * m)), if I.val + J.val = K then q I J else 0)) =
        ∑ K ∈ Finset.range (2 * (m * 48)),
          (1 - ∑ I : Fin (m * 48), ∑ J : Fin (m * 48), if I.val + J.val = K then q0 I J else 0) *
          Real.log (1 - ∑ I : Fin (m * 48), ∑ J : Fin (m * 48), if I.val + J.val = K then q0 I J else 0) := by
      simp_rw [hdq_eq]
      rw [show 2 * (24 * (2 * m)) = 2 * (m * 48) by ring]
    rw [hcell_c, hdiag_c, hMNR]
  let U : Fin 24 → ℝ := fun a => (uInt a : ℝ) / 10000
  let V : Fin 48 → ℝ := fun c => (vInt c : ℝ) / 10000
  have hU_sym : ∀ a, U (Fin.rev a) = U a := fun a => by
    dsimp [U, uInt]; rw [fold12_rev]
  have hV_sym : ∀ c, V (Fin.rev c) = V c := fun c => by
    dsimp [V, vInt]; rw [fold24_rev]
  have hdual := dual_block_bound hm (N := 24) (by decide) q hq_pos' hq_row' hq_col' hq_rev' hdq_pos'
    U V hU_sym hV_sym
  have hEw : ∀ a : Fin 24, Real.exp (U a - 1 / 2) ≤ (ewInt a : ℝ) / 10000 := by
    intro a
    have harg : U a - 1 / 2 = ((uInt a - 5000 : ℤ) : ℝ) / 10000 := by
      dsimp [U]; push_cast; ring
    rw [harg]
    exact exp_le_of_cert (uiHalf.getD (fold12 a).val 0 - 5000) (ewHalf.getD (fold12 a).val 0)
      (ew_certs (fold12 a))
  have hEv : ∀ c : Fin 48, Real.exp (V c) ≤ (evInt c : ℝ) / 10000 := by
    intro c
    exact exp_le_of_cert (viHalf.getD (fold24 c).val 0) (evHalf.getD (fold24 c).val 0)
      (ev_certs (fold24 c))
  have hEv_sub : ∀ c : Fin 48, Real.exp (V c - 1) ≤ ((evInt c : ℝ) / 10000) * (3679 / 10000) := by
    intro c
    rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul (hEv c) exp_neg_one_le (Real.exp_pos _).le (by positivity)
  have hsum_Ev_le :
      (∑ c : Fin 48, Real.exp (V c - 1)) ≤
        ((∑ c : Fin 48, (evInt c : ℤ) : ℤ) : ℝ) * 3679 / (10000 * 10000) := by
    calc
      (∑ c : Fin 48, Real.exp (V c - 1))
          ≤ ∑ c : Fin 48, ((evInt c : ℝ) / 10000) * (3679 / 10000) :=
            Finset.sum_le_sum fun c _ => hEv_sub c
      _ = ((∑ c : Fin 48, (evInt c : ℤ) : ℤ) : ℝ) * 3679 / (10000 * 10000) := by
            push_cast
            rw [Finset.sum_mul, Finset.sum_div]
            refine Finset.sum_congr rfl fun c _ => by ring
  have hsum_dbl_le :
      (∑ a : Fin 24, ∑ b : Fin 24,
        Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) *
        (Real.exp (V ⟨a.val + b.val, by omega⟩) +
         Real.exp (V ⟨a.val + b.val + 1, by omega⟩)) *
        (Real.exp (V ⟨24 + a.val - b.val - 1, by omega⟩) +
         Real.exp (V ⟨24 + a.val - b.val, by omega⟩))) ≤
      ((∑ a : Fin 24, ∑ b : Fin 24,
        (ewInt a : ℤ) * (ewInt b : ℤ) *
        ((evInt ⟨a.val + b.val, by omega⟩ : ℤ) + (evInt ⟨a.val + b.val + 1, by omega⟩ : ℤ)) *
        ((evInt ⟨24 + a.val - b.val - 1, by omega⟩ : ℤ) + (evInt ⟨24 + a.val - b.val, by omega⟩ : ℤ)) : ℤ) : ℝ) /
      (10000 : ℝ) ^ 4 := by
    have hterm : ∀ a b : Fin 24,
        Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) *
        (Real.exp (V ⟨a.val + b.val, by omega⟩) +
         Real.exp (V ⟨a.val + b.val + 1, by omega⟩)) *
        (Real.exp (V ⟨24 + a.val - b.val - 1, by omega⟩) +
         Real.exp (V ⟨24 + a.val - b.val, by omega⟩)) ≤
        ((ewInt a : ℝ) / 10000) * ((ewInt b : ℝ) / 10000) *
        ((evInt ⟨a.val + b.val, by omega⟩ : ℝ) / 10000 +
         (evInt ⟨a.val + b.val + 1, by omega⟩ : ℝ) / 10000) *
        ((evInt ⟨24 + a.val - b.val - 1, by omega⟩ : ℝ) / 10000 +
         (evInt ⟨24 + a.val - b.val, by omega⟩ : ℝ) / 10000) := by
      intro a b
      have h1 : Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) ≤
          ((ewInt a : ℝ) / 10000) * ((ewInt b : ℝ) / 10000) :=
        mul_le_mul (hEw a) (hEw b) (Real.exp_pos _).le (by positivity)
      have h2 : Real.exp (V ⟨a.val + b.val, by omega⟩) + Real.exp (V ⟨a.val + b.val + 1, by omega⟩) ≤
          (evInt ⟨a.val + b.val, by omega⟩ : ℝ) / 10000 +
          (evInt ⟨a.val + b.val + 1, by omega⟩ : ℝ) / 10000 :=
        add_le_add (hEv _) (hEv _)
      have h3 : Real.exp (V ⟨24 + a.val - b.val - 1, by omega⟩) +
          Real.exp (V ⟨24 + a.val - b.val, by omega⟩) ≤
          (evInt ⟨24 + a.val - b.val - 1, by omega⟩ : ℝ) / 10000 +
          (evInt ⟨24 + a.val - b.val, by omega⟩ : ℝ) / 10000 :=
        add_le_add (hEv _) (hEv _)
      have h12 : Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) *
          (Real.exp (V ⟨a.val + b.val, by omega⟩) + Real.exp (V ⟨a.val + b.val + 1, by omega⟩)) ≤
          ((ewInt a : ℝ) / 10000) * ((ewInt b : ℝ) / 10000) *
          ((evInt ⟨a.val + b.val, by omega⟩ : ℝ) / 10000 +
           (evInt ⟨a.val + b.val + 1, by omega⟩ : ℝ) / 10000) :=
        mul_le_mul h1 h2 (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity)
      exact mul_le_mul h12 h3 (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity)
    calc
      (∑ a : Fin 24, ∑ b : Fin 24,
        Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) *
        (Real.exp (V ⟨a.val + b.val, by omega⟩) +
         Real.exp (V ⟨a.val + b.val + 1, by omega⟩)) *
        (Real.exp (V ⟨24 + a.val - b.val - 1, by omega⟩) +
         Real.exp (V ⟨24 + a.val - b.val, by omega⟩)))
          ≤ ∑ a : Fin 24, ∑ b : Fin 24,
              ((ewInt a : ℝ) / 10000) * ((ewInt b : ℝ) / 10000) *
              ((evInt ⟨a.val + b.val, by omega⟩ : ℝ) / 10000 +
               (evInt ⟨a.val + b.val + 1, by omega⟩ : ℝ) / 10000) *
              ((evInt ⟨24 + a.val - b.val - 1, by omega⟩ : ℝ) / 10000 +
               (evInt ⟨24 + a.val - b.val, by omega⟩ : ℝ) / 10000) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
      _ = _ := by
            push_cast
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun b _ => by ring
  have hsumU_eq : (∑ a : Fin 24, U a) = ((∑ a : Fin 24, uInt a : ℤ) : ℝ) / 10000 := by
    dsimp [U]; push_cast; rw [Finset.sum_div]
  have hsumV_eq : (∑ c : Fin 48, V c) = ((∑ c : Fin 48, vInt c : ℤ) : ℝ) / 10000 := by
    dsimp [V]; push_cast; rw [Finset.sum_div]
  have hfinalR :
      (1941 : ℝ) * (4 * 24 * 24 * (10000 : ℝ) ^ 4) ≤
      1000 * (3 * (4 * 24 * 24 * (10000 : ℝ) ^ 4) +
        8 * 24 * (10000 : ℝ) ^ 3 *
          (((∑ a : Fin 24, uInt a : ℤ) : ℝ) + ((∑ c : Fin 48, vInt c : ℤ) : ℝ)) -
        8 * 24 * (10000 : ℝ) ^ 2 * 3679 * ((∑ c : Fin 48, (evInt c : ℤ) : ℤ) : ℝ) -
        ((∑ a : Fin 24, ∑ b : Fin 24,
          (ewInt a : ℤ) * (ewInt b : ℤ) *
          ((evInt ⟨a.val + b.val, by omega⟩ : ℤ) + (evInt ⟨a.val + b.val + 1, by omega⟩ : ℤ)) *
          ((evInt ⟨24 + a.val - b.val - 1, by omega⟩ : ℤ) + (evInt ⟨24 + a.val - b.val, by omega⟩ : ℤ)) : ℤ) : ℝ)) := by
    exact_mod_cast final_dual_int_bound
  have hdual' :
      3 + (2 / (24 : ℝ)) * (∑ a : Fin 24, U a) +
      (2 / (24 : ℝ)) * ((∑ c : Fin 48, V c) - (∑ c : Fin 48, Real.exp (V c - 1))) -
      (1 / (4 * (24 : ℝ) ^ 2)) *
        ∑ a : Fin 24, ∑ b : Fin 24,
          Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) *
          (Real.exp (V ⟨a.val + b.val, by omega⟩) +
           Real.exp (V ⟨a.val + b.val + 1, by omega⟩)) *
          (Real.exp (V ⟨24 + a.val - b.val - 1, by omega⟩) +
           Real.exp (V ⟨24 + a.val - b.val, by omega⟩)) ≤
      3 + ((∑ i : Fin m, ∑ j : Fin m, p i j * Real.log ((m : ℕ) * p i j)) +
        2 * ∑ k ∈ Finset.range (2 * m),
          (1 - ∑ i : Fin m, ∑ j : Fin m, if i.val + j.val = k then p i j else 0) *
          Real.log (1 - ∑ i : Fin m, ∑ j : Fin m, if i.val + j.val = k then p i j else 0)) / (m : ℕ) := by
    have hsub : (∑ c : Fin 48, (V c - Real.exp (V c - 1))) =
        (∑ c : Fin 48, V c) - (∑ c : Fin 48, Real.exp (V c - 1)) :=
      Finset.sum_sub_distrib _ _
    rw [hsub] at hdual
    have hnat : ((24 : ℕ) : ℝ) = (24 : ℝ) := by norm_num
    rw [hnat] at hdual
    linarith [hdual, hcost_cast, hcost_ref]
  linarith [hdual', hsumU_eq, hsumV_eq, hsum_Ev_le, hsum_dbl_le, hfinalR]

end QueensUpper

theorem OMA.solution : OMA.R_Green97_green_97_variants_simkin_R1.H3 := by
  refine ⟨1.9405, by norm_num, ?_⟩
  filter_upwards [QueensUpper.entropy 0.0005 (by norm_num), eventually_gt_atTop 0]
    with n hn hn0
  obtain ⟨c, hc, h⟩ := hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn0
  by_cases hq : numQueens n = 0
  · rw [hq, Nat.cast_zero]; positivity
  have hq' : 0 < (numQueens n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
  apply (Real.log_le_log_iff hq' (by positivity)).mp
  rw [Real.log_pow, Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp, mul_comm]
  apply (div_le_iff₀ hp).mp
  linarith only [h, QueensUpper.dual c hc]
