import OMAReductions.R_arxiv_2003_09162_R3

-- Credit: @longvvy

/-!
# Nowhere-zero 3-flows and modular orientations (Tutte's lifting for k = 3)

Forward: a nowhere-zero integer 3-flow takes values `±1, ±2`; modulo 3 these are `±1`, so the
orientation `o e := (z e ≡ 1 mod 3)` has vanishing signed coboundary sums.

Backward: an orientation gives a `ZMod 3`-flow with values `±1`. Among integer lifts
`f e ∈ {1, -2}` (if `o e`) or `f e ∈ {-1, 2}` (otherwise), every boundary `∂f(v)` is a
multiple of 3. While some boundary is nonzero, pick `x` with `∂f(x) > 0`. A cut argument shows
that a residual path leads from `x` to a vertex with negative boundary. Shifting the excess one
residual edge at a time (replace `f e` by `f e ∓ 3`) along a shortest such path lowers
`∑ |∂f(v)|` by 6, so a lift with zero boundary exists.
-/

open Finset

namespace OMA.P_arxiv_2003_09162_R3_H1

section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V)

/-- Net inflow at `v`. -/
def bd (f : E → ℤ) (v : V) : ℤ :=
  (∑ e ∈ univ.filter (fun e => head e = v), f e) - ∑ e ∈ univ.filter (fun e => tail e = v), f e

/-- Admissible integer lifts of the orientation `o`. -/
def Adm (o : E → Bool) (f : E → ℤ) : Prop :=
  ∀ e, (o e = true ∧ (f e = 1 ∨ f e = -2)) ∨ (o e = false ∧ (f e = -1 ∨ f e = 2))

/-- One residual step: an edge with positive value can move excess from its head to its tail,
an edge with negative value from its tail to its head. -/
def Step (f : E → ℤ) (u w : V) : Prop :=
  ∃ e, (0 < f e ∧ head e = u ∧ tail e = w) ∨ (f e < 0 ∧ tail e = u ∧ head e = w)

/-- `u` reaches a vertex of negative boundary in at most `n` residual steps. -/
def Reach (f : E → ℤ) : ℕ → V → Prop
  | 0, u => bd tail head f u < 0
  | n + 1, u => Reach f n u ∨ ∃ w, Step tail head f u w ∧ Reach f n w

/-- Total absolute boundary. -/
def Phi (f : E → ℤ) : ℤ := ∑ v, |bd tail head f v|

theorem swap_ite (X : Finset V) (g : E → V) (f : E → ℤ) :
    ∑ u ∈ X, ∑ e, (if g e = u then f e else 0) = ∑ e, if g e ∈ X then f e else 0 := by
  rw [sum_comm]
  simp only [sum_ite_eq]

theorem sum_bd (f : E → ℤ) (X : Finset V) :
    ∑ u ∈ X, bd tail head f u =
      ∑ e, ((if head e ∈ X then f e else 0) - (if tail e ∈ X then f e else 0)) := by
  simp only [bd, sum_filter, sum_sub_distrib, swap_ite]

theorem sum_bd_univ (f : E → ℤ) : ∑ v, bd tail head f v = 0 := by
  rw [sum_bd]
  simp

theorem adm_cast {o : E → Bool} {f : E → ℤ} (hf : Adm o f) (e : E) :
    ((f e : ℤ) : ZMod 3) = if o e then 1 else -1 := by
  rcases hf e with ⟨ho, h1 | h1⟩ | ⟨ho, h1 | h1⟩ <;> rw [h1, ho] <;> decide

theorem cob (f : E → ℤ) (c : V → ZMod 3) :
    ∑ e, ((f e : ℤ) : ZMod 3) * (c (tail e) - c (head e)) =
      -∑ v, c v * ((bd tail head f v : ℤ) : ZMod 3) := by
  have h1 : ∀ g : E → V, ∑ v, c v * ∑ e, (if g e = v then ((f e : ℤ) : ZMod 3) else 0) =
      ∑ e, ((f e : ℤ) : ZMod 3) * c (g e) := by
    intro g
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq]
    simp [mul_comm]
  unfold bd
  push_cast
  simp only [sum_filter, mul_sub, sum_sub_distrib, h1]
  ring

theorem bd_dvd {o : E → Bool}
    (ho : ∀ c : V → ZMod 3,
      (∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e))) = 0)
    {f : E → ℤ} (hf : Adm o f) (v : V) : (3 : ℤ) ∣ bd tail head f v := by
  have key : ((bd tail head f v : ℤ) : ZMod 3) = 0 := by
    have hc := ho (fun u => if u = v then 1 else 0)
    have h2 := cob tail head f (fun u => if u = v then 1 else 0)
    simp only [adm_cast hf] at h2
    rw [hc] at h2
    simpa using h2.symm
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp key

theorem reach_of_rtg (f : E → ℤ) {a b : V} (h : Relation.ReflTransGen (Step tail head f) a b)
    {m : ℕ} (hb : Reach tail head f m b) : ∃ n, Reach tail head f n a := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨m, hb⟩
  | head hst _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, Or.inr ⟨_, hst, hn⟩⟩

/-- Cut argument: positive excess always reaches negative excess. -/
theorem cut (f : E → ℤ) (x : V) (hx : 0 < bd tail head f x) : ∃ n, Reach tail head f n x := by
  classical
  by_contra hno
  let X := univ.filter (fun u => Relation.ReflTransGen (Step tail head f) x u)
  have hmem : ∀ u, u ∈ X ↔ Relation.ReflTransGen (Step tail head f) x u := by
    intro u; simp [X]
  have hgood : ∀ u ∈ X, 0 ≤ bd tail head f u := by
    intro u hu
    by_contra hneg
    push_neg at hneg
    exact hno (reach_of_rtg tail head f ((hmem u).mp hu) (m := 0) hneg)
  have hterm : ∀ e, ((if head e ∈ X then f e else 0) - (if tail e ∈ X then f e else 0)) ≤ 0 := by
    intro e
    by_cases hh : head e ∈ X <;> by_cases ht : tail e ∈ X
    · simp [hh, ht]
    · rw [if_pos hh, if_neg ht, sub_zero]
      by_contra hp
      push_neg at hp
      exact ht ((hmem _).mpr (((hmem _).mp hh).tail ⟨e, Or.inl ⟨hp, rfl, rfl⟩⟩))
    · rw [if_neg hh, if_pos ht, zero_sub, neg_nonpos]
      by_contra hp
      push_neg at hp
      exact hh ((hmem _).mpr (((hmem _).mp ht).tail ⟨e, Or.inr ⟨hp, rfl, rfl⟩⟩))
    · simp [hh, ht]
  have hle : ∑ u ∈ X, bd tail head f u ≤ 0 := by
    rw [sum_bd]
    exact sum_nonpos fun e _ => hterm e
  have hxX : x ∈ X := (hmem x).mpr Relation.ReflTransGen.refl
  have hge : bd tail head f x ≤ ∑ u ∈ X, bd tail head f u := single_le_sum hgood hxX
  linarith

variable [DecidableEq E]

/-- Shift 3 units of excess across the edge `e`. -/
def flipE (f : E → ℤ) (e : E) : E → ℤ :=
  fun j => f j + if j = e then (if 0 < f e then -3 else 3) else 0

theorem flipE_ne (f : E → ℤ) {e j : E} (h : j ≠ e) : flipE f e j = f j := by
  simp [flipE, h]

theorem flipE_adm {o : E → Bool} {f : E → ℤ} (hf : Adm o f) (e : E) : Adm o (flipE f e) := by
  intro j
  by_cases hj : j = e
  · subst hj
    rcases hf j with ⟨ho, h1 | h1⟩ | ⟨ho, h1 | h1⟩ <;> simp [flipE, h1, ho]
  · rw [flipE_ne f hj]
    exact hf j

theorem flipE_bd (f : E → ℤ) (e : E) (v : V) :
    bd tail head (flipE f e) v = bd tail head f v
      + (if head e = v then (if 0 < f e then -3 else 3) else 0)
      - (if tail e = v then (if 0 < f e then -3 else 3) else 0) := by
  unfold bd flipE
  simp only [sum_add_distrib, sum_ite_eq', mem_filter, mem_univ, true_and]
  ring

theorem step_cases (f : E → ℤ) (e : E) (x y : V)
    (hs : (0 < f e ∧ head e = x ∧ tail e = y) ∨ (f e < 0 ∧ tail e = x ∧ head e = y))
    (hxy : x ≠ y) :
    bd tail head (flipE f e) x = bd tail head f x - 3 ∧
    bd tail head (flipE f e) y = bd tail head f y + 3 ∧
    ∀ v, v ≠ x → v ≠ y → bd tail head (flipE f e) v = bd tail head f v := by
  refine ⟨?_, ?_, fun v hvx hvy => ?_⟩ <;> rw [flipE_bd]
  · rcases hs with ⟨hf, hh, ht⟩ | ⟨hf, ht, hh⟩
    · rw [if_pos hf, if_pos hh, if_neg (by rw [ht]; exact hxy.symm)]; ring
    · rw [if_neg (not_lt.mpr hf.le), if_pos ht, if_neg (by rw [hh]; exact hxy.symm)]; ring
  · rcases hs with ⟨hf, hh, ht⟩ | ⟨hf, ht, hh⟩
    · rw [if_pos hf, if_pos ht, if_neg (by rw [hh]; exact hxy)]; ring
    · rw [if_neg (not_lt.mpr hf.le), if_pos hh, if_neg (by rw [ht]; exact hxy)]; ring
  · rcases hs with ⟨hf, hh, ht⟩ | ⟨hf, ht, hh⟩
    · rw [if_neg (by rw [hh]; exact fun h => hvx h.symm),
        if_neg (by rw [ht]; exact fun h => hvy h.symm)]; ring
    · rw [if_neg (by rw [hh]; exact fun h => hvy h.symm),
        if_neg (by rw [ht]; exact fun h => hvx h.symm)]; ring

theorem transfer (f : E → ℤ) (e : E) (x y : V)
    (hs : (0 < f e ∧ head e = x ∧ tail e = y) ∨ (f e < 0 ∧ tail e = x ∧ head e = y))
    (hxy : x ≠ y) (hx : 0 < bd tail head f x) (hy : 0 ≤ bd tail head f y) :
    ∀ k, ¬ Reach tail head f k x → ∀ u, Reach tail head f k u →
      Reach tail head (flipE f e) k u := by
  obtain ⟨-, -, hother⟩ := step_cases tail head f e x y hs hxy
  intro k
  induction k with
  | zero =>
    intro _ u hu
    have hu' : bd tail head f u < 0 := hu
    have hux : u ≠ x := by rintro rfl; linarith
    have huy : u ≠ y := by rintro rfl; linarith
    show bd tail head (flipE f e) u < 0
    rw [hother u hux huy]
    exact hu'
  | succ k ih =>
    intro hnx u hu
    have hnx' : ¬ Reach tail head f k x := fun h => hnx (Or.inl h)
    rcases hu with hu | ⟨w, ⟨e', he'⟩, hw⟩
    · exact Or.inl (ih hnx' u hu)
    · by_cases hee : e' = e
      · subst hee
        have hux : u = x := by
          rcases he' with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;>
            rcases hs with ⟨h3, h4, -⟩ | ⟨h3, h4, -⟩
          · exact h2.symm.trans h4
          · exact absurd h1 (not_lt.mpr h3.le)
          · exact absurd h1 (not_lt.mpr h3.le)
          · exact h2.symm.trans h4
        subst hux
        exact absurd (Or.inr ⟨w, ⟨e', he'⟩, hw⟩) hnx
      · refine Or.inr ⟨w, ⟨e', ?_⟩, ih hnx' w hw⟩
        rw [flipE_ne f hee]
        exact he'

theorem descent {o : E → Bool}
    (hmod : ∀ f, Adm o f → ∀ v, (3 : ℤ) ∣ bd tail head f v) :
    ∀ n, ∀ f, Adm o f → ∀ x, 0 < bd tail head f x → Reach tail head f n x →
      ∃ f', Adm o f' ∧ Phi tail head f' < Phi tail head f := by
  intro n
  induction n with
  | zero =>
    intro f _ x hx hr
    have : bd tail head f x < 0 := hr
    linarith
  | succ n ih =>
    intro f hf x hx hr
    by_cases hn : Reach tail head f n x
    · exact ih f hf x hx hn
    rcases hr with hr | ⟨y, ⟨e, hs⟩, hy⟩
    · exact absurd hr hn
    have hxy : x ≠ y := by
      rintro rfl
      exact hn hy
    obtain ⟨ha, hb, hc⟩ := step_cases tail head f e x y hs hxy
    have hf1 := flipE_adm hf e
    obtain ⟨kx, hkx⟩ := hmod f hf x
    obtain ⟨ky, hky⟩ := hmod f hf y
    have h3x : 3 ≤ bd tail head f x := by omega
    have hΦ : Phi tail head (flipE f e) = Phi tail head f
        + (|bd tail head f x - 3| - |bd tail head f x|)
        + (|bd tail head f y + 3| - |bd tail head f y|) := by
      unfold Phi
      have hv : ∀ v, |bd tail head (flipE f e) v| = |bd tail head f v|
          + (if v = x then (|bd tail head f x - 3| - |bd tail head f x|) else 0)
          + (if v = y then (|bd tail head f y + 3| - |bd tail head f y|) else 0) := by
        intro v
        by_cases h1 : v = x
        · subst h1
          rw [ha, if_pos rfl, if_neg hxy]
          ring
        · by_cases h2 : v = y
          · subst h2
            rw [hb, if_neg h1, if_pos rfl]
            ring
          · rw [hc v h1 h2, if_neg h1, if_neg h2]
            ring
      rw [sum_congr rfl fun v _ => hv v, sum_add_distrib, sum_add_distrib, sum_ite_eq',
        sum_ite_eq']
      simp only [mem_univ, if_true]
    have e1 : |bd tail head f x - 3| = bd tail head f x - 3 := abs_of_nonneg (by linarith)
    have e2 : |bd tail head f x| = bd tail head f x := abs_of_pos hx
    by_cases hyneg : bd tail head f y < 0
    · have h3y : bd tail head f y ≤ -3 := by omega
      refine ⟨flipE f e, hf1, ?_⟩
      have e3 : |bd tail head f y + 3| = -(bd tail head f y + 3) := abs_of_nonpos (by linarith)
      have e4 : |bd tail head f y| = -bd tail head f y := abs_of_neg hyneg
      rw [hΦ, e1, e2, e3, e4]
      linarith
    · push_neg at hyneg
      have hR : Reach tail head (flipE f e) n y :=
        transfer tail head f e x y hs hxy hx hyneg n hn y hy
      obtain ⟨f', hf', hlt⟩ := ih (flipE f e) hf1 y (by rw [hb]; linarith) hR
      refine ⟨f', hf', ?_⟩
      have e3 : |bd tail head f y + 3| = bd tail head f y + 3 := abs_of_nonneg (by linarith)
      have e4 : |bd tail head f y| = bd tail head f y := abs_of_nonneg hyneg
      rw [hΦ, e1, e2, e3, e4] at hlt
      linarith

theorem exists_zero {o : E → Bool}
    (hmod : ∀ f, Adm o f → ∀ v, (3 : ℤ) ∣ bd tail head f v) {f0 : E → ℤ} (h0 : Adm o f0) :
    ∃ f, Adm o f ∧ ∀ v, bd tail head f v = 0 := by
  suffices H : ∀ N : ℕ, ∀ f, Adm o f → (Phi tail head f).toNat = N →
      ∃ g, Adm o g ∧ ∀ v, bd tail head g v = 0 from H _ f0 h0 rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro f hf hN
    by_cases hz : ∀ v, bd tail head f v = 0
    · exact ⟨f, hf, hz⟩
    push_neg at hz
    obtain ⟨v, hv⟩ := hz
    have hpos : ∃ x, 0 < bd tail head f x := by
      by_contra hno
      push_neg at hno
      have := (sum_eq_zero_iff_of_nonpos (s := univ) fun i _ => hno i).mp (sum_bd_univ tail head f)
      exact hv (this v (mem_univ v))
    obtain ⟨x, hx⟩ := hpos
    obtain ⟨n, hr⟩ := cut tail head f x hx
    obtain ⟨f', hf', hlt⟩ := descent tail head hmod n f hf x hx hr
    have hnn : 0 ≤ Phi tail head f' := sum_nonneg fun v _ => abs_nonneg _
    exact ih _ (by omega) f' hf' rfl

end

end OMA.P_arxiv_2003_09162_R3_H1

open OMA.P_arxiv_2003_09162_R3_H1 in
theorem OMA.solution : OMA.R_arxiv_2003_09162_R3.H1 := by
  intro V E _ _ _ tail head
  classical
  constructor
  · rintro ⟨z, hz, hcons⟩
    refine ⟨fun e => decide (z e = 1 ∨ z e = -2), fun c => ?_⟩
    have key : ∀ e, (if decide (z e = 1 ∨ z e = -2) then (1 : ZMod 3) else -1) =
        ((z e : ℤ) : ZMod 3) := by
      intro e
      have h1 := abs_pos.mp (hz e).1
      have h2 := abs_lt.mp (hz e).2
      have h4 : z e = 1 ∨ z e = -2 ∨ z e = -1 ∨ z e = 2 := by omega
      rcases h4 with h | h | h | h <;> rw [h] <;> decide
    have hb : ∀ v, bd tail head z v = 0 := fun v => sub_eq_zero.mpr (hcons v)
    calc (∑ e, (if (fun e => decide (z e = 1 ∨ z e = -2)) e then (1 : ZMod 3) else -1)
            * (c (tail e) - c (head e)))
        = ∑ e, ((z e : ℤ) : ZMod 3) * (c (tail e) - c (head e)) :=
          sum_congr rfl fun e _ => congrArg (fun t => t * (c (tail e) - c (head e))) (key e)
      _ = 0 := by
          rw [cob]
          simp [hb]
  · rintro ⟨o, ho⟩
    have h0 : Adm o (fun e => if o e then 1 else -1) := by
      intro e
      cases h : o e <;> simp [h]
    obtain ⟨f, hf, hb⟩ := exists_zero tail head (fun f hf v => bd_dvd tail head ho hf v) h0
    refine ⟨f, fun e => ?_, fun v => sub_eq_zero.mp (hb v)⟩
    rcases hf e with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> rw [h] <;> norm_num
