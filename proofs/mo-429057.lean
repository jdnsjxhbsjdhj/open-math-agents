import OMAStatements.S_mo_429057
import Mathlib

open OMA.S_mo_429057

private lemma hcoinc {K : Type*} [Field K] (p q : K × K) (x : K) (hne : p.1 ≠ q.1) :
    aff p x = aff q x ↔ x = (q.2 - p.2) / (p.1 - q.1) := by
  have hd : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr hne
  unfold aff
  rw [eq_div_iff hd]
  constructor <;> intro h <;> linear_combination h

private lemma hword {K : Type*} [Field K] (ws : List (K × K)) (hnz : ∀ p ∈ ws, p.1 ≠ 0) :
    (∀ y, applyWord ws (invWord ws y) = y) ∧ (∀ x, invWord ws (applyWord ws x) = x) := by
  induction ws with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons p ps ih =>
    have hp : p.1 ≠ 0 := hnz p (by simp)
    have hps : ∀ r ∈ ps, r.1 ≠ 0 := fun r hr => hnz r (by simp [hr])
    obtain ⟨ih1, ih2⟩ := ih hps
    refine ⟨fun y => ?_, fun x => ?_⟩
    · simp only [invWord, applyWord]
      have hcancel : aff p (affInv p (invWord ps y)) = invWord ps y := by
        unfold aff affInv; field_simp [hp]; ring
      rw [hcancel, ih1]
    · simp only [applyWord, invWord, ih2]
      unfold aff affInv; field_simp [hp]; ring

theorem OMA.solution : type_of% @OMA.S_mo_429057.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Pairwise coincidence point and symmetry
    intro K _ p q x hne
    refine ⟨hcoinc p q x hne, ?_⟩
    have h1 : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr hne
    have h2 : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp [h1, h2]; ring
  · -- (2) Word inverse laws
    intro K _ ws x y hnz
    obtain ⟨h1, h2⟩ := hword ws hnz
    refine ⟨h1 y, h2 x, ?_⟩
    constructor
    · intro hx; rw [hx, h1 y]
    · intro hx; rw [← hx, h2 x]
  · -- (3) Singularity pullback equivalence
    intro K _ ws p q x hnz hne
    obtain ⟨h1, h2⟩ := hword ws hnz
    have heq : x = invWord ws ((q.2 - p.2) / (p.1 - q.1)) ↔
        applyWord ws x = (q.2 - p.2) / (p.1 - q.1) :=
      ⟨fun hx => by rw [hx, h1], fun hx => by rw [← hx, h2]⟩
    exact heq.trans (hcoinc p q (applyWord ws x) hne).symm
  · -- (4) Fixed-point distance scaling and divergence for |a| < 1
    intro a b y ha0 ha1
    dsimp only
    have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
    have hstep : ∀ z : ℝ, affInv (a, b) z - b / (1 - a) = (z - b / (1 - a)) / a := fun z => by
      unfold affInv; field_simp [ha0, h1a]; ring
    have hiter : ∀ n : ℕ, |(affInv (a, b))^[n] y - b / (1 - a)| = |y - b / (1 - a)| / |a| ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', hstep, abs_div, ih, pow_succ, div_div]
    refine ⟨hiter, fun halt hne => ?_⟩
    have hdist_pos : 0 < |y - b / (1 - a)| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have ha_pos : 0 < |a| := abs_pos.mpr ha0
    have hgt1 : 1 < |a|⁻¹ := (one_lt_inv₀ ha_pos).mpr halt
    have htend : Filter.Tendsto (fun n : ℕ => |y - b / (1 - a)| * |a|⁻¹ ^ n)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hdist_pos (tendsto_pow_atTop_atTop_of_one_lt hgt1)
    refine htend.congr fun n => ?_
    rw [hiter n, inv_pow, ← div_eq_mul_inv]
