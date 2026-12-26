import OMAStatements.S_mo_251126
import Mathlib

namespace OMA_Helpers
open Cardinal Ordinal OMA.S_mo_251126

theorem codes_le {x : Real2} {α β : Ordinal.{0}} (h1 : Codes x α) (h2 : Codes x β) : α ≤ β := by
  obtain ⟨g, gi, gr, gl⟩ := h1
  obtain ⟨h, hi, hr, hl⟩ := h2
  have key : ∀ γ : Ordinal.{0}, ∀ m, x m m = true → g m = γ → γ ≤ h m := by
    intro γ
    induction γ using WellFoundedLT.induction with
    | ind γ ih =>
      intro m hm hg
      by_contra hlt
      push Not at hlt
      have hma : g m < α := by
        have : g m ∈ Set.Iio α := gr ▸ ⟨m, hm, rfl⟩
        exact this
      have : h m ∈ g '' {n | x n n = true} := by
        rw [gr]; exact hlt.trans (hg ▸ hma)
      obtain ⟨m', hm', he⟩ := this
      have h3 := ih (g m') (by rw [he]; exact hlt) m' hm' rfl
      have h4 : x m m' = true := (hl m m').2 ⟨hm, hm', by rw [← he]; exact h3⟩
      have h5 := ((gl m m').1 h4).2.2
      rw [he, hg] at h5
      exact absurd hlt (not_lt.2 h5)
  by_contra hlt
  push Not at hlt
  have : β ∈ g '' {n | x n n = true} := by rw [gr]; exact hlt
  obtain ⟨m, hm, he⟩ := this
  have h3 := key _ m hm he
  have : h m ∈ Set.Iio β := hr ▸ ⟨m, hm, rfl⟩
  exact absurd h3 (not_le.2 this)

theorem countable_Iio_of_lt {α : Ordinal.{0}} (h : α < ω₁) : (Set.Iio α).Countable := by
  rw [countable_iff_lt_aleph_one, Cardinal.mk_Iio_ordinal]
  have : α.card < ℵ₁ := lt_omega_iff_card_lt.1 h
  simpa using (Cardinal.lift_lt.{0, 1}).2 this

theorem exists_code (α : CO) : ∃ x, Codes x α := by
  classical
  obtain ⟨α, hα⟩ := α
  have := (countable_Iio_of_lt hα).to_subtype
  obtain ⟨e, he⟩ := exists_injective_nat (Set.Iio α)
  let F : Set ℕ := Set.range e
  let g : ℕ → Ordinal.{0} := fun n => if h : ∃ a, e a = n then (h.choose : Ordinal) else 0
  have ge : ∀ a, g (e a) = a := by
    intro a
    have h : ∃ b, e b = e a := ⟨a, rfl⟩
    simp only [g, dif_pos h]
    rw [he h.choose_spec]
  let x : Real2 := fun m n => decide (m ∈ F ∧ n ∈ F ∧ g m ≤ g n)
  have hf : {n | x n n = true} = F := by ext n; simp [x]
  refine ⟨x, g, ?_, ?_, ?_⟩
  · rw [hf]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    rw [ge, ge] at h
    rw [Subtype.ext h]
  · rw [hf]
    ext γ
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      rw [ge]; exact a.2
    · intro h
      exact ⟨e ⟨γ, h⟩, ⟨_, rfl⟩, ge _⟩
  · intro m n
    simp [x]

theorem definable_univ (X : Set CO) : X ∈ DefinableSets Set.univ := by
  refine ⟨{x | ∃ α ∈ X, Codes x α}, trivial, fun x ⟨α, _, h⟩ => ⟨α, h⟩, ?_⟩
  ext α
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_code α
    exact ⟨x, ⟨α, h, hx⟩, hx⟩
  · rintro ⟨x, ⟨β, hβ, h1⟩, h2⟩
    have : α = β := Subtype.ext (le_antisymm (codes_le h2 h1) (codes_le h1 h2))
    exact this ▸ hβ

theorem cof_CO : Order.cof CO ≠ ℵ₀ := by
  rw [Ordinal.cof_Iio]
  simp only [Ordinal.lift_omega, Ordinal.lift_one, Cardinal.cof_omega_one]
  exact Cardinal.aleph0_lt_aleph_one.ne'

theorem exists_gt_CO (a : CO) : ∃ b : CO, a < b :=
  ⟨⟨Order.succ a.1, (isSuccLimit_omega 1).succ_lt a.2⟩, Subtype.coe_lt_coe.1 (Order.lt_succ a.1)⟩

theorem const_on_club (D : Set (Set CO)) (hD : Dichotomy D) (r : CO → ℕ → Bool)
    (hr : ∀ n, {α | r α n = true} ∈ D) :
    (∃ C, IsClub C ∧ ∀ α ∈ C, ∀ β ∈ C, r α = r β) ∧ ¬ Function.Injective r := by
  have h1 : ∃ C, IsClub C ∧ ∀ α ∈ C, ∀ β ∈ C, r α = r β := by
    have : ∀ n, ∃ C : Set CO, IsClub C ∧ ∀ α ∈ C, ∀ β ∈ C, r α n = r β n := by
      intro n
      rcases hD _ (hr n) with ⟨C, hC, h⟩ | ⟨C, hC, h⟩
      · exact ⟨C, hC, fun a ha b hb => (h ha : r a n = true).trans (h hb : r b n = true).symm⟩
      · refine ⟨C, hC, fun a ha b hb => ?_⟩
        have h2 : ∀ a ∈ C, r a n = false := fun a ha => by
          have := Set.disjoint_left.1 h ha
          simpa using this
        rw [h2 a ha, h2 b hb]
    choose C hC h using this
    refine ⟨⋂ n, C n, IsClub.iInter_of_countable cof_CO hC, fun a ha b hb => funext fun n => ?_⟩
    exact h n a (Set.mem_iInter.1 ha n) b (Set.mem_iInter.1 hb n)
  refine ⟨h1, fun hi => ?_⟩
  obtain ⟨C, hC, h⟩ := h1
  obtain ⟨a, ha, -⟩ := hC.isCofinal ⟨0, omega_pos 1⟩
  obtain ⟨b, hb⟩ := exists_gt_CO a
  obtain ⟨c, hc, hbc⟩ := hC.isCofinal b
  exact absurd (hi (h a ha c hc)) (hb.trans_le hbc).ne

theorem exists_inj : ∃ r : CO → ℕ → Bool, Function.Injective r := by
  have : Cardinal.lift.{0} #CO ≤ Cardinal.lift.{1} #(ℕ → Bool) := by
    rw [Cardinal.mk_Iio_ordinal]
    have h : ℵ₁ ≤ #(ℕ → Bool) := by simpa using Cardinal.aleph_one_le_continuum
    simpa using (Cardinal.lift_le.{1, 0}).2 h
  obtain ⟨f⟩ := Cardinal.lift_mk_le'.1 this
  exact ⟨f, f.injective⟩

theorem rank_lt {N : Type} [Countable N] (R : N → N → Prop) [IsWellFounded N R] (a : N) :
    IsWellFounded.rank R a < ω₁ := by
  induction a using IsWellFounded.induction R with
  | ind a ih =>
    rw [IsWellFounded.rank_eq]
    exact Ordinal.iSup_lt_omega_one fun b => (isSuccLimit_omega 1).succ_lt (ih b.1 b.2)

/-- strictly below, in the coded order -/
def L (y : Real2) (m n : ℕ) : Prop := y m n = true ∧ y n m = false

def R (f : (ℕ → ℕ) → Real2) (q p : List ℕ × List ℕ) : Prop :=
  ∃ k x u, q = (PiNat.res x (k+1), PiNat.res u (k+1)) ∧ p = (PiNat.res x k, PiNat.res u k) ∧
    ∀ i < k, L (f x) (u (i+1)) (u i)

theorem R_wf (f : (ℕ → ℕ) → Real2) (hf : Continuous f) (hc : ∀ x, ∃ α : CO, Codes (f x) α) :
    WellFounded (R f) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨q, hq⟩ => ?_⟩
  choose k x u h1 h2 h3 using hq
  have hk : ∀ n, k n = k 0 + n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have := congrArg (fun p => p.1.length) ((h1 n).symm.trans (h2 (n+1)))
      simp only [PiNat.res_length] at this
      omega
  have step : ∀ n, (∀ i < k n + 1, x (n+1) i = x n i) ∧ (∀ i < k n + 1, u (n+1) i = u n i) := by
    intro n
    have := (h1 n).symm.trans (h2 (n+1))
    rw [show k (n+1) = k n + 1 by rw [hk, hk n]; rfl] at this
    have a := PiNat.res_eq_res.1 (Prod.ext_iff.1 this).1
    have b := PiNat.res_eq_res.1 (Prod.ext_iff.1 this).2
    exact ⟨fun i hi => (a hi).symm, fun i hi => (b hi).symm⟩
  have stab : ∀ n d, (∀ i < k n + 1, x (n+d) i = x n i) ∧ (∀ i < k n + 1, u (n+d) i = u n i) := by
    intro n d
    induction d with
    | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    | succ d ih =>
      have := step (n+d)
      have e := hk (n+d)
      have e' := hk n
      exact ⟨fun i hi => (this.1 i (by omega)).trans (ih.1 i hi),
        fun i hi => (this.2 i (by omega)).trans (ih.2 i hi)⟩
  let y : ℕ → ℕ := fun i => x i i
  let v : ℕ → ℕ := fun i => u i i
  have hy : ∀ n i, i ≤ n → x n i = y i := by
    intro n i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact (stab i d).1 i (by rw [hk]; omega)
  have hv : ∀ n i, i ≤ n → u n i = v i := by
    intro n i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact (stab i d).2 i (by rw [hk]; omega)
  have ht : Filter.Tendsto x Filter.atTop (nhds y) := by
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop i] with n hn
    exact (hy n i hn).symm
  have hft := (hf.tendsto y).comp ht
  have hev : ∀ a b, ∀ᶠ n in Filter.atTop, f (x n) a b = f y a b := by
    intro a b
    have := (tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hft) a)) b
    rw [nhds_discrete, Filter.tendsto_pure] at this
    exact this
  have hL : ∀ i, L (f y) (v (i+1)) (v i) := by
    intro i
    obtain ⟨n, a, b, c⟩ := ((hev (v (i+1)) (v i)).and ((hev (v i) (v (i+1))).and
      (Filter.eventually_ge_atTop (i+1)))).exists
    have := h3 n i (by rw [hk]; omega)
    rw [hv n _ c, hv n i (by omega)] at this
    exact ⟨a ▸ this.1, b ▸ this.2⟩
  obtain ⟨α, g, gi, gr, gl⟩ := hc y
  refine (wellFounded_iff_isEmpty_descending_chain.1 (wellFounded_lt (α := Ordinal.{0}))).false
    ⟨fun n => g (v n), fun n => ?_⟩
  by_contra hlt
  push Not at hlt
  have a := (gl _ _).1 (hL n).1
  have := (gl (v n) (v (n+1))).2 ⟨a.2.1, a.1, hlt⟩
  rw [(hL n).2] at this
  exact absurd this (by simp)

theorem res_congr {x y : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, x i = y i) : PiNat.res x n = PiNat.res y n :=
  PiNat.res_eq_res.2 fun {_} hi => h _ hi

theorem le_rank (f : (ℕ → ℕ) → Real2) [IsWellFounded _ (R f)] (x : ℕ → ℕ) (α : Ordinal.{0})
    (h : Codes (f x) α) : α ≤ IsWellFounded.rank (R f) ([], []) := by
  obtain ⟨g, gi, gr, gl⟩ := h
  have key : ∀ γ : Ordinal.{0}, ∀ k u, (∀ i < k, L (f x) (u (i+1)) (u i)) →
      f x (u k) (u k) = true → g (u k) = γ →
      γ ≤ IsWellFounded.rank (R f) (PiNat.res x (k+1), PiNat.res u (k+1)) := by
    intro γ
    induction γ using WellFoundedLT.induction with
    | ind γ ih =>
      intro k u hu hk hg
      refine le_of_forall_lt fun δ hδ => ?_
      have hma : g (u k) ∈ Set.Iio α := gr ▸ ⟨u k, hk, rfl⟩
      have : δ ∈ g '' {n | f x n n = true} := by
        rw [gr]; exact hδ.trans (hg ▸ hma)
      obtain ⟨m, hm, he⟩ := this
      let u' := Function.update u (k+1) m
      have e1 : u' (k+1) = m := by simp [u']
      have e2 : ∀ i ≤ k, u' i = u i := fun i hi => by
        simp [u', Function.update_of_ne (show i ≠ k+1 by omega)]
      have hch : ∀ i < k+1, L (f x) (u' (i+1)) (u' i) := by
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · rw [e2 _ (by omega), e2 _ (by omega)]; exact hu i hi
        · rw [e1, e2 _ le_rfl]
          refine ⟨(gl _ _).2 ⟨hm, hk, by rw [he, hg]; exact hδ.le⟩, ?_⟩
          by_contra hc
          have := ((gl _ _).1 (Bool.eq_true_of_not_eq_false hc)).2.2
          rw [he, hg] at this
          exact absurd hδ (not_lt.2 this)
      have h1 := ih δ hδ (k+1) u' hch (by rw [e1]; exact hm) (by rw [e1]; exact he)
      refine h1.trans_lt (IsWellFounded.rank_lt_of_rel ⟨k+1, x, u', rfl, ?_, hch⟩)
      rw [res_congr (fun i hi => e2 i (by omega) : ∀ i < k+1, u' i = u i)]
  refine le_of_forall_lt fun δ hδ => ?_
  have : δ ∈ g '' {n | f x n n = true} := by rw [gr]; exact hδ
  obtain ⟨m, hm, he⟩ := this
  refine (key δ 0 (fun _ => m) (by simp) hm he).trans_lt
    (IsWellFounded.rank_lt_of_rel ⟨0, x, fun _ => m, rfl, rfl, by simp⟩)

theorem bounded (X : Set CO) (hX : X ∈ DefinableSets {A | MeasureTheory.AnalyticSet A}) :
    ∃ β : CO, ∀ α ∈ X, α < β := by
  obtain ⟨A, hA, hc, rfl⟩ := hX
  rw [Set.mem_setOf_eq, MeasureTheory.AnalyticSet] at hA
  rcases hA with rfl | ⟨f, hf, rfl⟩
  · exact ⟨⟨0, omega_pos 1⟩, by simp⟩
  · haveI : IsWellFounded _ (R f) := ⟨R_wf f hf fun x => hc _ ⟨x, rfl⟩⟩
    obtain ⟨b, hb⟩ := exists_gt_CO ⟨_, rank_lt (R f) ([], [])⟩
    refine ⟨b, ?_⟩
    rintro α ⟨_, ⟨x, rfl⟩, h⟩
    exact lt_of_le_of_lt (Subtype.coe_le_coe.1 (le_rank f x α h)) hb

theorem isClub_Ici (b : CO) : IsClub (Set.Ici b) := by
  refine ⟨?_, fun a => ⟨max a b, Set.mem_Ici.2 (le_max_right a b), le_max_left a b⟩⟩
  intro d hd hne _ a ha
  obtain ⟨c, hc⟩ := hne
  exact (Set.mem_Ici.1 (hd hc)).trans (ha.1 hc)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_251126.main := by
  refine ⟨OMA_Helpers.bounded, ?_, OMA_Helpers.const_on_club, ?_⟩
  · intro X hX
    obtain ⟨b, hb⟩ := OMA_Helpers.bounded X hX
    exact Or.inr ⟨_, OMA_Helpers.isClub_Ici b,
      Set.disjoint_left.2 fun a ha h => absurd (hb a h) (not_lt.2 ha)⟩
  · intro h
    obtain ⟨r, hr⟩ := OMA_Helpers.exists_inj
    exact (OMA_Helpers.const_on_club _ h r fun n => OMA_Helpers.definable_univ _).2 hr
