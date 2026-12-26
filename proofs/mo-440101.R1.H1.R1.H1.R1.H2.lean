import OMAReductions.R_mo_440101_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_440101_R1_H1_R1_H1_R1_H2

open OMA.R_mo_440101_R1_H1_R1_H1_R1

def ExhaustsAvoidance (G : Type) [Group G] (a : G) : Prop :=
  ∀ H : Subgroup G, Maximal (fun K : Subgroup G => a ∉ K) H →
    Monoid.exponent H ≠ 0

def generated {G : Type} [Group G] (l : List G) : Subgroup G :=
  Subgroup.closure {x | x ∈ l}

def growsAvoiding {G : Type} [Group G] (a : G) (new old : List G) : Prop :=
  ∃ x, new = x :: old ∧ x ^ Monoid.exponent (generated old) ≠ 1 ∧
    a ∉ generated new

private theorem wellFounded_of_maximal_avoidance {G : Type} [Group G] (a : G)
    (hmax : ExhaustsAvoidance G a) : WellFounded (growsAvoiding a) := by
  classical
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨u, hu⟩
  let A : ℕ → Subgroup G := fun n => generated (u (n + 1))
  have hmono : Monotone A := by
    apply monotone_nat_of_le_succ
    intro n
    obtain ⟨x, hx, _, _⟩ := hu (n + 1)
    change generated (u (n + 1)) ≤ generated (u (n + 1 + 1))
    rw [hx]
    exact Subgroup.closure_mono (fun _ hy => List.mem_cons_of_mem _ hy)
  let H : Subgroup G := ⨆ n, A n
  have hAvoid : a ∉ H := by
    intro ha
    obtain ⟨n, hn⟩ := (Subgroup.mem_iSup_of_directed hmono.directed_le).mp ha
    exact (hu n).choose_spec.2.2 hn
  obtain ⟨M, hHM, hM⟩ :=
    zorn_le_nonempty₀ {K : Subgroup G | a ∉ K} (by
      intro c hc hchain K hK
      refine ⟨sSup c, ?_, fun L hL => le_sSup hL⟩
      intro ha
      obtain ⟨L, hL, haL⟩ := (Subgroup.mem_sSup_of_directedOn ⟨K, hK⟩
        hchain.directedOn).mp ha
      exact hc hL haL) H hAvoid
  have hPos : 0 < Monoid.exponent M := Nat.pos_of_ne_zero (hmax M hM)
  let e : ℕ → ℕ := fun n => Monoid.exponent (A n)
  have hDiv (n : ℕ) : e n ∣ Monoid.exponent M :=
    Monoid.exponent_dvd_of_monoidHom (Subgroup.inclusion ((le_iSup A n).trans hHM))
      (Subgroup.inclusion_injective _)
  have hGrow (n : ℕ) : e n < e (n + 1) := by
    have hNextDiv : e n ∣ e (n + 1) :=
      Monoid.exponent_dvd_of_monoidHom (Subgroup.inclusion (hmono (Nat.le_succ n)))
        (Subgroup.inclusion_injective _)
    have hNextPos : 0 < e (n + 1) := Nat.pos_of_ne_zero fun he =>
      (Nat.ne_of_gt hPos) (Nat.zero_dvd.mp (he ▸ hDiv (n + 1)))
    apply lt_of_le_of_ne (Nat.le_of_dvd hNextPos hNextDiv)
    intro he
    obtain ⟨x, hx, hpow, _⟩ := hu (n + 1)
    have hxm : x ∈ A (n + 1) := by
      change x ∈ generated (u (n + 1 + 1))
      rw [hx]
      exact Subgroup.subset_closure (List.mem_cons_self ..)
    change x ^ e n ≠ 1 at hpow
    apply hpow
    rw [he]
    exact Subgroup.pow_exponent_eq_one hxm
  have hIndex (n : ℕ) : n ≤ e n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n hn => exact hn.trans_lt (hGrow n)
  exact (Nat.not_succ_le_self _) ((hIndex _).trans (Nat.le_of_dvd hPos (hDiv _)))

end OMA.P_mo_440101_R1_H1_R1_H1_R1_H2

open OMA.P_mo_440101_R1_H1_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_mo_440101_R1_H1_R1_H1_R1.H2 :=
  fun _ _ a h => wellFounded_of_maximal_avoidance a h
