import OMAReductions.R_arxiv_2405_09134_R2

/-!
# Contractibility of integer-lattice Vietoris-Rips complexes for n = 4, 5, 6

We prove `OMA.R_arxiv_2405_09134_R2.H1`: for all integers `n, t` with `4 ≤ n`,
`(n ≤ 5 ∨ n = 6 ∧ 10 ≤ t)`, `n ≤ t`, and `2 * t < n * (n - 1)`, the realization
`Realization n t` is contractible.

Architecture (completely self-contained, without Whitehead's theorem):
1. Topological strong deformation retraction (SDR) engine on induced subcomplexes
   `SubReal n t V`: vertex domination SDRs (`SDR.dom`), batch domination
   (`nonempty_sdr_dom_batch`), cone contractions (`SDR.cone`), zero-singularity
   two-stage contractible-link vertex removal (`SDR.of_contractible_link`),
   isometry transport (`SDR.equiv`), and an infinite box-shrinking contraction
   (`contractible_of_box_shrink`) whose local continuity follows from `finite_star`.
2. Combinatorial dismantling of anti-lexicographic positive links `Γ(l, u)`
   following Gupta, Sarkar, and Shukla (arXiv:2511.04238v1, Section 3, Lemmas
   3.2-3.16), using a parity refinement for Lemma 3.6 Step III.
3. Face peeling of boxes `[-m, m]^n` down to `[-(m-1), m-1]^n` via coordinate-swap
   and sign-flip isometries, yielding `ContractibleSpace (Realization n t)`.
-/

open OMA.S_arxiv_2405_09134 OMA.R_arxiv_2405_09134_R2
open Finset Filter Topology
open scoped unitInterval BigOperators

namespace Arxiv2405_09134_H1

/-! ## Part 1: Topological SDR & Box-Shrinking Engine -/

section TopEngine

variable {n t : ℕ}

lemma l1Distance_self (x : Lattice n) : l1Distance x x = 0 := by
  simp [l1Distance]

lemma l1Distance_comm (x y : Lattice n) : l1Distance x y = l1Distance y x := by
  unfold l1Distance
  refine Finset.sum_congr rfl fun i _ => ?_
  omega

lemma l1Distance_triangle (x y z : Lattice n) :
    l1Distance x z ≤ l1Distance x y + l1Distance y z := by
  unfold l1Distance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  omega

lemma near_nat (p : Realization n (t : ℝ)) {x y : Lattice n}
    (hx : p.val x ≠ 0) (hy : p.val y ≠ 0) : l1Distance x y ≤ t := by
  exact_mod_cast near p hx hy

lemma nonneg_of_mem {r : ℝ} (p : Realization n r) (x : Lattice n) : 0 ≤ p.val x := by
  obtain ⟨s, -, ho, hn, -⟩ := p.property
  by_cases h : x ∈ s
  · exact hn x h
  · rw [ho x h]

lemma le_one_of_mem {r : ℝ} (p : Realization n r) (x : Lattice n) : p.val x ≤ 1 := by
  obtain ⟨s, -, ho, hn, he⟩ := p.property
  by_cases h : x ∈ s
  · calc p.val x ≤ ∑ y ∈ s, p.val y := Finset.single_le_sum (fun y hy => hn y hy) h
      _ = 1 := he
  · rw [ho x h]
    norm_num

noncomputable def dirac (n t : ℕ) (c : Lattice n) : Realization n (t : ℝ) :=
  ⟨fun x => if x = c then 1 else 0, by
    refine ⟨{c}, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy
      simp only [Finset.mem_singleton] at hx hy
      subst hx; subst hy
      simp [l1Distance_self]
    · intro x hx
      simp only [Finset.mem_singleton] at hx
      exact if_neg hx
    · intro x hx
      simp only [Finset.mem_singleton] at hx
      simp [hx]
    · simp⟩

@[simp] lemma dirac_apply (c x : Lattice n) :
    (dirac n t c).val x = if x = c then 1 else 0 := rfl

lemma eq_dirac_of_val_eq_one (p : Realization n (t : ℝ)) {c : Lattice n}
    (hc : p.val c = 1) : p = dirac n t c := by
  obtain ⟨s, -, ho, hn, he⟩ := p.property
  have hcs : c ∈ s := by
    by_contra h
    have := ho c h
    linarith
  apply Subtype.ext
  funext x
  rw [dirac_apply]
  split_ifs with h
  · subst h; exact hc
  · by_cases hxs : x ∈ s
    · have hsum : ∑ y ∈ s.erase c, p.val y = 0 := by
        have := Finset.add_sum_erase s p.val hcs
        linarith
      have h0 : p.val x = 0 := by
        have hmem : x ∈ s.erase c := Finset.mem_erase.mpr ⟨h, hxs⟩
        have hle : p.val x ≤ ∑ y ∈ s.erase c, p.val y :=
          Finset.single_le_sum (fun y hy => hn y (Finset.mem_of_mem_erase hy)) hmem
        linarith [hn x hxs]
      exact h0
    · exact ho x hxs

lemma eq_dirac_of_supp_singleton (p : Realization n (t : ℝ)) {c : Lattice n}
    (hsupp : ∀ x, p.val x ≠ 0 → x = c) : p = dirac n t c := by
  obtain ⟨s, -, ho, hn, he⟩ := p.property
  have hcs : c ∈ s := by
    obtain ⟨a, ha⟩ := nz p
    have hac : a = c := hsupp a ha.ne'
    subst hac
    by_contra h
    linarith [ho a h]
  have hval : p.val c = 1 := by
    calc p.val c = ∑ y ∈ s, p.val y := by
          symm
          refine Finset.sum_eq_single c ?_ ?_
          · intro b _ hbc
            by_contra hb
            exact hbc (hsupp b hb)
          · intro hc'; exact absurd hcs hc'
      _ = 1 := he
  exact eq_dirac_of_val_eq_one p hval

abbrev SubReal (n t : ℕ) (V : Set (Lattice n)) :=
  {p : Realization n (t : ℝ) // ∀ x, p.val x ≠ 0 → x ∈ V}

lemma subReal_eval_cont {V : Set (Lattice n)} (x : Lattice n) :
    Continuous (fun p : SubReal n t V => p.val.val x) :=
  (eval_cont (r := (t : ℝ)) x).comp continuous_subtype_val

lemma continuous_to_subReal_iff {X : Type*} [TopologicalSpace X] {V : Set (Lattice n)}
    (f : X → SubReal n t V) :
    Continuous f ↔ ∀ x : Lattice n, Continuous (fun a => (f a).val.val x) := by
  constructor
  · intro hf x
    exact (subReal_eval_cont x).comp hf
  · intro h
    exact (continuous_pi h).subtype_mk _ |>.subtype_mk _

lemma continuousAt_to_subReal_iff {X : Type*} [TopologicalSpace X] {V : Set (Lattice n)}
    (f : X → SubReal n t V) (a : X) :
    ContinuousAt f a ↔ ∀ x : Lattice n, ContinuousAt (fun b => (f b).val.val x) a := by
  constructor
  · intro hf x
    exact ((subReal_eval_cont x).continuousAt).comp hf
  · intro h
    rw [ContinuousAt, tendsto_subtype_rng, tendsto_subtype_rng, tendsto_pi_nhds]
    exact h

noncomputable def diracSub {V : Set (Lattice n)} (c : Lattice n) (hc : c ∈ V) :
    SubReal n t V :=
  ⟨dirac n t c, fun x hx => by
    rw [dirac_apply] at hx
    split_ifs at hx with h
    · exact h ▸ hc
    · exact absurd rfl hx⟩

def subRealEmbed {V W : Set (Lattice n)} (hWV : W ⊆ V) :
    SubReal n t W → SubReal n t V :=
  fun p => ⟨p.val, fun x hx => hWV (p.property x hx)⟩

lemma continuous_subRealEmbed {V W : Set (Lattice n)} (hWV : W ⊆ V) :
    Continuous (subRealEmbed (n := n) (t := t) hWV) :=
  (continuous_to_subReal_iff _).mpr fun x => subReal_eval_cont x

/-- Clamp a real number into the unit interval `I = [0, 1]`. -/
def clampI (r : ℝ) : I :=
  ⟨max 0 (min 1 r), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma continuous_clampI : Continuous clampI := by
  unfold clampI
  fun_prop

@[simp] lemma clampI_of_le_zero {r : ℝ} (h : r ≤ 0) : clampI r = 0 := by
  apply Subtype.ext
  change max 0 (min 1 r) = 0
  rw [min_eq_right (h.trans (by norm_num)), max_eq_left h]

@[simp] lemma clampI_of_one_le {r : ℝ} (h : 1 ≤ r) : clampI r = 1 := by
  apply Subtype.ext
  change max 0 (min 1 r) = 1
  rw [min_eq_left h, max_eq_right (by norm_num)]

lemma clampI_val_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (clampI r : ℝ) = r := by
  change max 0 (min 1 r) = r
  rw [min_eq_right h1, max_eq_right h0]

/-- A strong deformation retraction of `SubReal n t V` onto `SubReal n t W`. -/
structure SDR (n t : ℕ) (V W : Set (Lattice n)) where
  toFun : I × SubReal n t V → SubReal n t V
  continuous_toFun : Continuous toFun
  map_zero : ∀ p, toFun (0, p) = p
  rel : ∀ s p, (∀ x, p.val.val x ≠ 0 → x ∈ W) → toFun (s, p) = p
  end_mem : ∀ p x, (toFun (1, p)).val.val x ≠ 0 → x ∈ W

def SDR.retract {V W : Set (Lattice n)} (h : SDR n t V W) :
    SubReal n t V → SubReal n t W :=
  fun p => ⟨(h.toFun (1, p)).val, h.end_mem p⟩

lemma SDR.continuous_retract {V W : Set (Lattice n)} (h : SDR n t V W) :
    Continuous h.retract :=
  (continuous_to_subReal_iff _).mpr fun x =>
    (subReal_eval_cont (V := V) x).comp
      (h.continuous_toFun.comp ((continuous_const (y := (1 : I))).prodMk continuous_id))

def SDR.refl (V : Set (Lattice n)) : SDR n t V V where
  toFun := fun sp => sp.2
  continuous_toFun := continuous_snd
  map_zero := fun _ => rfl
  rel := fun _ _ _ => rfl
  end_mem := fun p x hx => p.property x hx

noncomputable def SDR.trans {U V W : Set (Lattice n)} (hVU : V ⊆ U) (hWV : W ⊆ V)
    (h₁ : SDR n t U V) (h₂ : SDR n t V W) : SDR n t U W where
  toFun := fun sp =>
    if (sp.1 : ℝ) ≤ 1 / 2 then
      h₁.toFun (clampI (2 * (sp.1 : ℝ)), sp.2)
    else
      subRealEmbed hVU (h₂.toFun (clampI (2 * (sp.1 : ℝ) - 1), h₁.retract sp.2))
  continuous_toFun := by
    refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    · exact h₁.continuous_toFun.comp
        ((continuous_clampI.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk
          continuous_snd)
    · exact (continuous_subRealEmbed hVU).comp
        (h₂.continuous_toFun.comp
          ((continuous_clampI.comp
            ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk
            (h₁.continuous_retract.comp continuous_snd)))
    · intro sp hsp
      have h1 : clampI (2 * (sp.1 : ℝ)) = 1 := clampI_of_one_le (by linarith)
      have h0 : clampI (2 * (sp.1 : ℝ) - 1) = 0 := clampI_of_le_zero (by linarith)
      rw [h1, h0, h₂.map_zero]
      rfl
  map_zero := fun p => by
    have hle : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    rw [if_pos hle]
    have h0 : clampI (2 * ((0 : I) : ℝ)) = 0 := clampI_of_le_zero (by norm_num)
    rw [h0, h₁.map_zero]
  rel := fun s p hp => by
    have hpV : ∀ x, p.val.val x ≠ 0 → x ∈ V := fun x hx => hWV (hp x hx)
    split_ifs with hs
    · exact h₁.rel _ p hpV
    · have hret : h₁.retract p = ⟨p.val, hpV⟩ := by
        apply Subtype.ext
        change (h₁.toFun (1, p)).val = p.val
        exact congrArg Subtype.val (h₁.rel 1 p hpV)
      rw [hret, h₂.rel _ _ hp]
      rfl
  end_mem := fun p x hx => by
    have hnot : ¬ (((1 : I) : ℝ) ≤ 1 / 2) := by norm_num
    rw [if_neg hnot] at hx
    have h1 : clampI (2 * ((1 : I) : ℝ) - 1) = 1 := clampI_of_one_le (by norm_num)
    rw [h1] at hx
    exact h₂.end_mem (h₁.retract p) x hx

/-- Linear contraction of a cone with apex `c ∈ V`. -/
noncomputable def SDR.cone {V : Set (Lattice n)} (c : Lattice n) (hc : c ∈ V)
    (hcone : ∀ z ∈ V, l1Distance z c ≤ t) : SDR n t V {c} := by
  classical
  let w (s : I) (p : SubReal n t V) : Lattice n → ℝ :=
    (1 - (s : ℝ)) • p.val.val + (s : ℝ) • (dirac n t c).val
  have hw_prob : ∀ s p,
      ∃ S : Finset (Lattice n), Small (t : ℝ) S ∧
        (∀ x ∉ S, w s p x = 0) ∧ (∀ x ∈ S, 0 ≤ w s p x) ∧ ∑ x ∈ S, w s p x = 1 := by
    intro s p
    let A (x : Lattice n) : Prop := p.val.val x ≠ 0 ∨ x = c
    refine realize (A := A) (conv_probs A (prob_of p.val A fun _ h => Or.inl h)
      (prob_of (dirac n t c) A fun x hx => Or.inr (by
        rw [dirac_apply] at hx; split_ifs at hx with h; exact h; exact absurd rfl hx))
      (sub_nonneg.mpr s.property.2) s.property.1 (sub_add_cancel _ _)) ?_
    rintro x (hx | rfl) y (hy | rfl)
    · exact near p.val hx hy
    · exact_mod_cast hcone x (p.property x hx)
    · rw [l1Distance_comm]
      exact_mod_cast hcone y (p.property y hy)
    · simp [l1Distance_self]
  have hw_supp : ∀ s p x, w s p x ≠ 0 → x ∈ V := by
    intro s p x hx
    by_contra h
    have hpx : p.val.val x = 0 := by
      by_contra h0; exact h (p.property x h0)
    have hxc : x ≠ c := fun e => h (e ▸ hc)
    apply hx
    simp [w, hpx, hxc]
  refine
    { toFun := fun sp => ⟨⟨w sp.1 sp.2, hw_prob sp.1 sp.2⟩, hw_supp sp.1 sp.2⟩
      continuous_toFun := ?_
      map_zero := ?_
      rel := ?_
      end_mem := ?_ }
  · rw [continuous_to_subReal_iff]
    intro x
    change Continuous (fun sp : I × SubReal n t V =>
      (1 - (sp.1 : ℝ)) * sp.2.val.val x + (sp.1 : ℝ) * (dirac n t c).val x)
    have h1 : Continuous (fun sp : I × SubReal n t V => (sp.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous (fun sp : I × SubReal n t V => sp.2.val.val x) :=
      (subReal_eval_cont x).comp continuous_snd
    fun_prop
  · intro p
    apply Subtype.ext; apply Subtype.ext; funext x
    simp [w]
  · intro s p hp
    have hpc : p.val = dirac n t c := eq_dirac_of_supp_singleton p.val fun x hx => by
      simpa using hp x hx
    apply Subtype.ext; apply Subtype.ext; funext x
    change (1 - (s : ℝ)) * p.val.val x + (s : ℝ) * (dirac n t c).val x = p.val.val x
    rw [hpc]
    ring
  · intro p x hx
    change (1 - (1 : ℝ)) * p.val.val x + (1 : ℝ) * (dirac n t c).val x ≠ 0 at hx
    simp only [sub_self, zero_mul, zero_add, one_mul, dirac_apply] at hx
    split_ifs at hx with h
    · exact h
    · exact absurd rfl hx

/-- Linear SDR removing a dominated vertex `a` (dominated by `b` in `V`). -/
noncomputable def SDR.dom {V : Set (Lattice n)} (a b : Lattice n)
    (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b)
    (hdom : ∀ z ∈ V, l1Distance a z ≤ t → l1Distance b z ≤ t) :
    SDR n t V (V \ {a}) := by
  classical
  let w (s : I) (p : SubReal n t V) (z : Lattice n) : ℝ :=
    if z = a then (1 - (s : ℝ)) * p.val.val a
    else if z = b then p.val.val b + (s : ℝ) * p.val.val a
    else p.val.val z
  have hw_prob : ∀ s p,
      ∃ S : Finset (Lattice n), Small (t : ℝ) S ∧
        (∀ x ∉ S, w s p x = 0) ∧ (∀ x ∈ S, 0 ≤ w s p x) ∧ ∑ x ∈ S, w s p x = 1 := by
    intro s p
    let A (z : Lattice n) : Prop := p.val.val z ≠ 0 ∨ (z = b ∧ p.val.val a ≠ 0)
    obtain ⟨S₀, -, ho, hn, he⟩ := p.val.property
    refine realize (A := A) ?_ ?_
    · refine ⟨?_, ?_, insert a (insert b S₀), ?_, ?_⟩
      · intro z
        dsimp [w]
        split_ifs
        · exact mul_nonneg (sub_nonneg.mpr s.property.2) (nonneg_of_mem p.val a)
        · exact add_nonneg (nonneg_of_mem p.val b)
            (mul_nonneg s.property.1 (nonneg_of_mem p.val a))
        · exact nonneg_of_mem p.val z
      · intro z hz
        dsimp [w] at hz
        split_ifs at hz with hza hzb
        · subst hza
          left
          intro h0; rw [h0, mul_zero] at hz; exact hz rfl
        · subst hzb
          by_cases hpa : p.val.val a = 0
          · rw [hpa, mul_zero, add_zero] at hz
            exact Or.inl hz
          · exact Or.inr ⟨rfl, hpa⟩
        · exact Or.inl hz
      · intro z hz
        simp only [Finset.mem_insert, not_or] at hz
        dsimp [w]
        rw [if_neg hz.1, if_neg hz.2.1]
        exact ho z hz.2.2
      · let S₁ := insert a (insert b S₀)
        have haS : a ∈ S₁ := Finset.mem_insert_self a _
        have hbS : b ∈ S₁.erase a :=
          Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩
        have hsum_w : ∑ z ∈ S₁, w s p z =
            w s p a + w s p b + ∑ z ∈ (S₁.erase a).erase b, w s p z := by
          rw [← Finset.add_sum_erase _ _ haS, ← Finset.add_sum_erase _ _ hbS, add_assoc]
        have hsum_p : ∑ z ∈ S₁, p.val.val z =
            p.val.val a + p.val.val b + ∑ z ∈ (S₁.erase a).erase b, p.val.val z := by
          rw [← Finset.add_sum_erase _ _ haS, ← Finset.add_sum_erase _ _ hbS, add_assoc]
        have hrest : ∑ z ∈ (S₁.erase a).erase b, w s p z =
            ∑ z ∈ (S₁.erase a).erase b, p.val.val z := by
          refine Finset.sum_congr rfl fun z hz => ?_
          have hzb : z ≠ b := (Finset.mem_erase.mp hz).1
          have hza : z ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
          dsimp [w]
          rw [if_neg hza, if_neg hzb]
        have hwa : w s p a = (1 - (s : ℝ)) * p.val.val a := if_pos rfl
        have hwb : w s p b = p.val.val b + (s : ℝ) * p.val.val a := by
          dsimp [w]; rw [if_neg hab.symm, if_pos rfl]
        have hS₁ : ∑ z ∈ S₁, p.val.val z = 1 := by
          calc ∑ z ∈ S₁, p.val.val z = ∑ z ∈ S₀, p.val.val z := by
                symm
                refine Finset.sum_subset (fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))
                  fun z _ hzs => ho z hzs
            _ = 1 := he
        linarith
    · rintro x (hx | ⟨rfl, ha0⟩) y (hy | ⟨rfl, ha0'⟩)
      · exact near p.val hx hy
      · rw [l1Distance_comm]
        exact_mod_cast hdom x (p.property x hx) (near_nat p.val ha0' hx)
      · exact_mod_cast hdom y (p.property y hy) (near_nat p.val ha0 hy)
      · simp [l1Distance_self]
  have hw_supp : ∀ s p z, w s p z ≠ 0 → z ∈ V := by
    intro s p z hz
    dsimp [w] at hz
    split_ifs at hz with hza hzb
    · exact hza ▸ ha
    · exact hzb ▸ hb
    · exact p.property z hz
  refine
    { toFun := fun sp => ⟨⟨w sp.1 sp.2, hw_prob sp.1 sp.2⟩, hw_supp sp.1 sp.2⟩
      continuous_toFun := ?_
      map_zero := ?_
      rel := ?_
      end_mem := ?_ }
  · rw [continuous_to_subReal_iff]
    intro z
    change Continuous (fun sp : I × SubReal n t V => w sp.1 sp.2 z)
    dsimp [w]
    have h1 : Continuous (fun sp : I × SubReal n t V => (sp.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have ha_c : Continuous (fun sp : I × SubReal n t V => sp.2.val.val a) :=
      (subReal_eval_cont a).comp continuous_snd
    have hb_c : Continuous (fun sp : I × SubReal n t V => sp.2.val.val b) :=
      (subReal_eval_cont b).comp continuous_snd
    have hz_c : Continuous (fun sp : I × SubReal n t V => sp.2.val.val z) :=
      (subReal_eval_cont z).comp continuous_snd
    split_ifs <;> fun_prop
  · intro p
    apply Subtype.ext; apply Subtype.ext; funext z
    change w 0 p z = p.val.val z
    dsimp [w]
    split_ifs with hza hzb
    · subst hza; simp
    · subst hzb; simp
    · rfl
  · intro s p hp
    have hpa : p.val.val a = 0 := by
      by_contra h0
      exact (hp a h0).2 rfl
    apply Subtype.ext; apply Subtype.ext; funext z
    change w s p z = p.val.val z
    dsimp [w]
    split_ifs with hza hzb
    · subst hza; simp [hpa]
    · subst hzb; simp [hpa]
    · rfl
  · intro p z hz
    refine ⟨hw_supp 1 p z hz, ?_⟩
    intro hza
    subst hza
    apply hz
    change w 1 p z = 0
    simp [w]

/-- Batch removal of a finite set of vertices `V \ W`, each dominated by some vertex in `W`. -/
lemma nonempty_sdr_dom_batch {V W : Set (Lattice n)}
    (hWV : W ⊆ V) (hfin : (V \ W).Finite)
    (hdom : ∀ a ∈ V \ W, ∃ b ∈ W, ∀ z ∈ V, l1Distance a z ≤ t → l1Distance b z ≤ t) :
    Nonempty (SDR n t V W) := by
  classical
  suffices ∀ k : ℕ, ∀ V : Set (Lattice n), W ⊆ V →
      ∀ (hfin : (V \ W).Finite), hfin.toFinset.card = k →
      (∀ a ∈ V \ W, ∃ b ∈ W, ∀ z ∈ V, l1Distance a z ≤ t → l1Distance b z ≤ t) →
      Nonempty (SDR n t V W) from this hfin.toFinset.card V hWV hfin rfl hdom
  intro k
  induction k with
  | zero =>
    intro V hWV hfin hcard _
    have hempty : V \ W = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hmem : x ∈ hfin.toFinset := hfin.mem_toFinset.mpr hx
      rw [Finset.card_eq_zero.mp hcard] at hmem
      exact Finset.notMem_empty x hmem
    have hVW : V = W := Set.Subset.antisymm (Set.sdiff_eq_empty.mp hempty) hWV
    subst hVW
    exact ⟨SDR.refl V⟩
  | succ k ih =>
    intro V hWV hfin hcard hdom
    have hne : hfin.toFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha_mem⟩ := hne
    have ha : a ∈ V \ W := hfin.mem_toFinset.mp ha_mem
    obtain ⟨b, hbW, hdom_a⟩ := hdom a ha
    have hab : a ≠ b := fun h => ha.2 (h ▸ hbW)
    have hstep : SDR n t V (V \ {a}) := SDR.dom a b ha.1 (hWV hbW) hab hdom_a
    let V' : Set (Lattice n) := V \ {a}
    have hWV' : W ⊆ V' := fun x hx => ⟨hWV hx, fun h => ha.2 (h ▸ hx)⟩
    have hdiff : V' \ W = (V \ W) \ {a} := by
      ext x; simp only [V', Set.mem_sdiff, Set.mem_singleton_iff]; tauto
    have hfin' : (V' \ W).Finite := by
      rw [hdiff]; exact hfin.subset Set.sdiff_subset
    have hcard' : hfin'.toFinset.card = k := by
      have hset : hfin'.toFinset = hfin.toFinset.erase a := by
        ext x
        simp only [Set.Finite.mem_toFinset, Finset.mem_erase, hdiff, Set.mem_sdiff,
          Set.mem_singleton_iff]
        tauto
      rw [hset, Finset.card_erase_of_mem ha_mem, hcard]
      omega
    obtain ⟨hrest⟩ := ih V' hWV' hfin' hcard' (fun a' ha' => by
      obtain ⟨b', hb'W, hdb⟩ := hdom a' ⟨ha'.1.1, ha'.2⟩
      exact ⟨b', hb'W, fun z hz => hdb z hz.1⟩)
    exact ⟨SDR.trans Set.sdiff_subset hWV' hstep hrest⟩

/-- Transport an SDR along an `l1Distance`-preserving bijection of `Lattice n`. -/
noncomputable def mapReal (e : Lattice n ≃ Lattice n)
    (he : ∀ x y, l1Distance (e x) (e y) = l1Distance x y) :
    Realization n (t : ℝ) → Realization n (t : ℝ) :=
  fun p => ⟨fun y => p.val (e.symm y), by
    obtain ⟨s, hs, ho, hn, hsum⟩ := p.property
    refine ⟨s.map e.toEmbedding, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy
      rw [Finset.mem_map] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      simpa [he] using hs x' hx' y' hy'
    · intro y hy
      apply ho (e.symm y)
      intro hmem
      apply hy
      rw [Finset.mem_map]
      exact ⟨e.symm y, hmem, e.apply_symm_apply y⟩
    · intro y hy
      rw [Finset.mem_map] at hy
      obtain ⟨x', hx', rfl⟩ := hy
      simpa using hn x' hx'
    · rw [Finset.sum_map]
      simpa using hsum⟩

noncomputable def SDR.equiv {V W : Set (Lattice n)} (e : Lattice n ≃ Lattice n)
    (he : ∀ x y, l1Distance (e x) (e y) = l1Distance x y)
    (h : SDR n t V W) : SDR n t (e '' V) (e '' W) := by
  have he_symm : ∀ x y, l1Distance (e.symm x) (e.symm y) = l1Distance x y := fun x y => by
    have := he (e.symm x) (e.symm y)
    simpa using this.symm
  let fwd : SubReal n t V → SubReal n t (e '' V) := fun p =>
    ⟨mapReal e he p.val, fun y hy => ⟨e.symm y, p.property (e.symm y) hy, e.apply_symm_apply y⟩⟩
  let bwd : SubReal n t (e '' V) → SubReal n t V := fun p =>
    ⟨mapReal e.symm he_symm p.val, fun x hx => by
      have hmem := p.property (e x) (by simpa [mapReal] using hx)
      obtain ⟨x', hx', hxx'⟩ := hmem
      exact e.injective hxx' ▸ hx'⟩
  have hfwd_cont : Continuous fwd :=
    (continuous_to_subReal_iff _).mpr fun y => subReal_eval_cont (e.symm y)
  have hbwd_cont : Continuous bwd :=
    (continuous_to_subReal_iff _).mpr fun x => subReal_eval_cont (e x)
  have hfb : ∀ p, fwd (bwd p) = p := fun p => by
    apply Subtype.ext; apply Subtype.ext; funext y
    simp [fwd, bwd, mapReal]
  refine
    { toFun := fun sp => fwd (h.toFun (sp.1, bwd sp.2))
      continuous_toFun := hfwd_cont.comp (h.continuous_toFun.comp (continuous_fst.prodMk (hbwd_cont.comp continuous_snd)))
      map_zero := fun p => by rw [h.map_zero, hfb]
      rel := fun s p hp => by
        have hbp : ∀ x, (bwd p).val.val x ≠ 0 → x ∈ W := fun x hx => by
          obtain ⟨x', hx', hxx'⟩ := hp (e x) (by simpa [bwd, mapReal] using hx)
          exact e.injective hxx' ▸ hx'
        rw [h.rel s (bwd p) hbp, hfb]
      end_mem := fun p y hy => by
        exact ⟨e.symm y, h.end_mem (bwd p) (e.symm y) hy, e.apply_symm_apply y⟩ }

/-- Project a point `p ∈ SubReal n t V` with `0 < p(x) < 1` onto the link of `x`. -/
noncomputable def linkProj {V : Set (Lattice n)} (x : Lattice n)
    (p : SubReal n t V) (hp0 : 0 < p.val.val x) (hp1 : p.val.val x < 1) :
    SubReal n t {y ∈ V | y ≠ x ∧ l1Distance x y ≤ t} := by
  classical
  refine ⟨⟨fun y => if y = x then 0 else p.val.val y / (1 - p.val.val x), ?_⟩, ?_⟩
  · have hden : 0 < 1 - p.val.val x := sub_pos.mpr hp1
    obtain ⟨s, hs, ho, hn, hsum⟩ := p.val.property
    refine ⟨s.erase x, ?_, ?_, ?_, ?_⟩
    · intro u hu v hv
      exact hs u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
    · intro y hy
      dsimp only
      split_ifs with hyx
      · rfl
      · have hys : y ∉ s := fun h => hy (Finset.mem_erase.mpr ⟨hyx, h⟩)
        rw [ho y hys, zero_div]
    · intro y hy
      dsimp only
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      rw [if_neg hyx]
      exact div_nonneg (hn y (Finset.mem_of_mem_erase hy)) hden.le
    · have hxs : x ∈ s := by
        by_contra h
        linarith [ho x h]
      have hsum_er : ∑ y ∈ s.erase x, p.val.val y = 1 - p.val.val x := by
        have := Finset.add_sum_erase s p.val.val hxs
        linarith
      have hcongr : ∑ y ∈ s.erase x, (if y = x then (0 : ℝ) else p.val.val y / (1 - p.val.val x)) =
          (∑ y ∈ s.erase x, p.val.val y) / (1 - p.val.val x) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [if_neg (Finset.mem_erase.mp hy).1]
      rw [hcongr, hsum_er, div_self hden.ne']
  · intro y hy
    dsimp only at hy
    split_ifs at hy with hyx
    · exact absurd rfl hy
    · have hpy : p.val.val y ≠ 0 := fun h0 => hy (by rw [h0, zero_div])
      exact ⟨p.property y hpy, hyx, near_nat p.val hp0.ne' hpy⟩

@[simp] lemma linkProj_apply {V : Set (Lattice n)} (x : Lattice n)
    (p : SubReal n t V) (hp0 : 0 < p.val.val x) (hp1 : p.val.val x < 1) (y : Lattice n) :
    (linkProj x p hp0 hp1).val.val y =
      if y = x then 0 else p.val.val y / (1 - p.val.val x) := rfl

/-- Convex combination `α • e_x + (1 - α) • q` for `q` supported in the link of `x`. -/
noncomputable def linkMix {V : Set (Lattice n)} (x : Lattice n) (hx : x ∈ V)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (q : SubReal n t {y ∈ V | y ≠ x ∧ l1Distance x y ≤ t}) : SubReal n t V := by
  classical
  refine ⟨⟨α • (dirac n t x).val + (1 - α) • q.val.val, ?_⟩, ?_⟩
  · let A (z : Lattice n) : Prop := z = x ∨ q.val.val z ≠ 0
    refine realize (A := A) (conv_probs A
      (prob_of (dirac n t x) A fun z hz => Or.inl (by
        rw [dirac_apply] at hz; split_ifs at hz with h; exact h; exact absurd rfl hz))
      (prob_of q.val A fun _ hz => Or.inr hz)
      hα0 (sub_nonneg.mpr hα1) (add_sub_cancel _ _)) ?_
    rintro u (rfl | hu) v (rfl | hv)
    · simp [l1Distance_self]
    · exact_mod_cast (q.property v hv).2.2
    · rw [l1Distance_comm]
      exact_mod_cast (q.property u hu).2.2
    · exact near q.val hu hv
  · intro z hz
    by_contra h
    have hzx : z ≠ x := fun e => h (e ▸ hx)
    have hqz : q.val.val z = 0 := by
      by_contra h0; exact h (q.property z h0).1
    apply hz
    simp [hzx, hqz]

lemma linkMix_apply {V : Set (Lattice n)} (x : Lattice n) (hx : x ∈ V)
    {α : ℝ} {hα0 : 0 ≤ α} {hα1 : α ≤ 1}
    {q : SubReal n t {y ∈ V | y ≠ x ∧ l1Distance x y ≤ t}} {z : Lattice n} :
    (linkMix x hx α hα0 hα1 q).val.val z =
      α * (if z = x then 1 else 0) + (1 - α) * q.val.val z := rfl

lemma linkMix_proj {V : Set (Lattice n)} (x : Lattice n) (hx : x ∈ V)
    (p : SubReal n t V) (hp0 : 0 < p.val.val x) (hp1 : p.val.val x < 1) :
    linkMix x hx (p.val.val x) (nonneg_of_mem p.val x) (le_one_of_mem p.val x)
      (linkProj x p hp0 hp1) = p := by
  apply Subtype.ext; apply Subtype.ext; funext z
  simp only [linkMix_apply]
  have hden : 1 - p.val.val x ≠ 0 := (sub_pos.mpr hp1).ne'
  by_cases hzx : z = x
  · subst hzx; simp [linkProj_apply]
  · simp only [if_neg hzx, mul_zero, zero_add, linkProj_apply]
    exact mul_div_cancel₀ _ hden

lemma linkProj_continuousOn {V : Set (Lattice n)} (x : Lattice n)
    (q₀ : SubReal n t {y ∈ V | y ≠ x ∧ l1Distance x y ≤ t}) :
    ContinuousOn
      (fun up : I × SubReal n t V =>
        if h : 0 < up.2.val.val x ∧ up.2.val.val x < 1 then linkProj x up.2 h.1 h.2 else q₀)
      {up : I × SubReal n t V | 0 < up.2.val.val x ∧ up.2.val.val x < 1} := by
  classical
  let U : Set (I × SubReal n t V) := {up | 0 < up.2.val.val x ∧ up.2.val.val x < 1}
  rw [continuousOn_iff_continuous_domRestrict, continuous_to_subReal_iff]
  intro y
  have heq : (fun up : U =>
      (U.domRestrict (fun up : I × SubReal n t V =>
        if h : 0 < up.2.val.val x ∧ up.2.val.val x < 1 then linkProj x up.2 h.1 h.2 else q₀) up).val.val y) =
      fun up : U => if y = x then (0 : ℝ) else up.1.2.val.val y / (1 - up.1.2.val.val x) := by
    funext ⟨up, hup⟩
    have hup' : 0 < up.2.val.val x ∧ up.2.val.val x < 1 := hup
    simp only [Set.domRestrict_apply, dif_pos hup', linkProj_apply]
  rw [heq]
  split_ifs
  · exact continuous_const
  · refine ((subReal_eval_cont y).comp (continuous_snd.comp continuous_subtype_val)).div ?_ ?_
    · exact continuous_const.sub ((subReal_eval_cont x).comp (continuous_snd.comp continuous_subtype_val))
    · intro ⟨up, hup⟩; exact (sub_pos.mpr hup.2).ne'

lemma linkProj_tendsto_zero {V : Set (Lattice n)} (x : Lattice n)
    (t₀ : I) (p₀ : SubReal n t V) (hzero' : p₀.val.val x = 0)
    (hp₀L : ∀ y, p₀.val.val y ≠ 0 → y ∈ {y ∈ V | y ≠ x ∧ l1Distance x y ≤ t}) :
    let p₀L : SubReal n t {y ∈ V | y ≠ x ∧ l1Distance x y ≤ t} := ⟨p₀.val, hp₀L⟩
    Tendsto
      (fun up : I × SubReal n t V =>
        if h : 0 < up.2.val.val x ∧ up.2.val.val x < 1 then linkProj x up.2 h.1 h.2 else p₀L)
      (𝓝[{up : I × SubReal n t V | 0 < up.2.val.val x}] (t₀, p₀)) (𝓝 p₀L) := by
  classical
  intro p₀L
  let S₁ : Set (I × SubReal n t V) := {up | 0 < up.2.val.val x}
  let qfun : I × SubReal n t V → SubReal n t {y ∈ V | y ≠ x ∧ l1Distance x y ≤ t} := fun up =>
    if h : 0 < up.2.val.val x ∧ up.2.val.val x < 1 then linkProj x up.2 h.1 h.2 else p₀L
  have hlt1_ev : ∀ᶠ up : I × SubReal n t V in 𝓝[S₁] (t₀, p₀),
      0 < up.2.val.val x ∧ up.2.val.val x < 1 := by
    have h1ev : ∀ᶠ up : I × SubReal n t V in 𝓝 (t₀, p₀), up.2.val.val x < 1 :=
      (isOpen_lt ((subReal_eval_cont x).comp continuous_snd) continuous_const).mem_nhds
        (show p₀.val.val x < 1 by linarith)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1ev] with up h1 h2
    exact ⟨h1, h2⟩
  rw [tendsto_subtype_rng, tendsto_subtype_rng, tendsto_pi_nhds]
  intro y
  by_cases hyx : y = x
  · subst hyx
    have hev : (fun up => (qfun up).val.val y) =ᶠ[𝓝[S₁] (t₀, p₀)] fun _ => (0 : ℝ) := by
      filter_upwards [hlt1_ev] with up hup
      simp [qfun, dif_pos hup, linkProj_apply]
    simpa [p₀L, hzero'] using tendsto_const_nhds.congr' hev.symm
  · have hev : (fun up => (qfun up).val.val y) =ᶠ[𝓝[S₁] (t₀, p₀)]
        fun up => up.2.val.val y / (1 - up.2.val.val x) := by
      filter_upwards [hlt1_ev] with up hup
      simp [qfun, dif_pos hup, linkProj_apply, if_neg hyx]
    have hdiv : Tendsto (fun up : I × SubReal n t V => up.2.val.val y / (1 - up.2.val.val x))
        (𝓝[S₁] (t₀, p₀)) (𝓝 (p₀.val.val y / (1 - p₀.val.val x))) :=
      (((subReal_eval_cont y).comp continuous_snd).continuousAt.div
        (continuous_const.sub ((subReal_eval_cont x).comp continuous_snd)).continuousAt
        (show (1 : ℝ) - p₀.val.val x ≠ 0 by linarith)).mono_left nhdsWithin_le_nhds
    rw [hzero', sub_zero, div_one] at hdiv
    exact hdiv.congr' hev.symm

noncomputable def linkStage1 {V : Set (Lattice n)} (x : Lattice n) (hx : x ∈ V) {c : Lattice n}
    (hL : SDR n t {y ∈ V | y ≠ x ∧ l1Distance x y ≤ t} {c})
    (u : I) (p : SubReal n t V) : SubReal n t V := by
  classical
  exact if h : 0 < p.val.val x ∧ p.val.val x < 1 then
    linkMix x hx (p.val.val x) (nonneg_of_mem p.val x) (le_one_of_mem p.val x)
      (hL.toFun (clampI (2 * p.val.val x * (u : ℝ)), linkProj x p h.1 h.2))
  else p

lemma linkStage1_continuous {V : Set (Lattice n)} (x : Lattice n) (hx : x ∈ V)
    (c : Lattice n) (hcL : c ∈ {y ∈ V | y ≠ x ∧ l1Distance x y ≤ t})
    (hL : SDR n t {y ∈ V | y ≠ x ∧ l1Distance x y ≤ t} {c}) :
    Continuous (fun up : I × SubReal n t V => linkStage1 x hx hL up.1 up.2) := by
  classical
  let L : Set (Lattice n) := {y ∈ V | y ≠ x ∧ l1Distance x y ≤ t}
  rw [continuous_iff_continuousAt]
  rintro ⟨u₀, p₀⟩
  have h0 : 0 ≤ p₀.val.val x := nonneg_of_mem p₀.val x
  have h1 : p₀.val.val x ≤ 1 := le_one_of_mem p₀.val x
  rcases lt_or_eq_of_le h0 with hpos | hzero
  · rcases lt_or_eq_of_le h1 with hlt1 | heq1
    · let U : Set (I × SubReal n t V) := {up | 0 < up.2.val.val x ∧ up.2.val.val x < 1}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const ((subReal_eval_cont x).comp continuous_snd)).inter
          (isOpen_lt ((subReal_eval_cont x).comp continuous_snd) continuous_const)
      rw [continuousAt_to_subReal_iff]
      intro z
      have hproj_cont := linkProj_continuousOn (n := n) (t := t) x (diracSub c hcL)
      have hclamp_cont : Continuous (fun up : I × SubReal n t V =>
          clampI (2 * up.2.val.val x * (up.1 : ℝ))) :=
        continuous_clampI.comp
          ((continuous_const.mul ((subReal_eval_cont x).comp continuous_snd)).mul
            (continuous_subtype_val.comp continuous_fst))
      have hH_cont : ContinuousOn (fun up : I × SubReal n t V =>
          (hL.toFun (clampI (2 * up.2.val.val x * (up.1 : ℝ)),
            if h : 0 < up.2.val.val x ∧ up.2.val.val x < 1 then linkProj x up.2 h.1 h.2 else diracSub c hcL)).val.val z) U :=
        ((subReal_eval_cont z).comp hL.continuous_toFun).comp_continuousOn
          (hclamp_cont.continuousOn.prodMk hproj_cont)
      let f_aux : I × SubReal n t V → ℝ := fun up =>
        up.2.val.val x * (if z = x then (1 : ℝ) else 0) +
          (1 - up.2.val.val x) * (hL.toFun (clampI (2 * up.2.val.val x * (up.1 : ℝ)),
            if h : 0 < up.2.val.val x ∧ up.2.val.val x < 1 then linkProj x up.2 h.1 h.2 else diracSub c hcL)).val.val z
      have hf_aux : ContinuousOn f_aux U :=
        (((subReal_eval_cont x).comp continuous_snd).continuousOn.mul continuousOn_const).add
          ((continuousOn_const.sub ((subReal_eval_cont x).comp continuous_snd).continuousOn).mul hH_cont)
      have hmix_cont : ContinuousOn (fun up : I × SubReal n t V => (linkStage1 x hx hL up.1 up.2).val.val z) U :=
        hf_aux.congr fun up hup => by
          have hup' : 0 < up.2.val.val x ∧ up.2.val.val x < 1 := hup
          simp only [linkStage1, f_aux, dif_pos hup', linkMix_apply]
      exact hmix_cont.continuousAt (hU_open.mem_nhds ⟨hpos, hlt1⟩)
    · rw [continuousAt_to_subReal_iff]
      intro z
      by_cases hzx : z = x
      · subst hzx
        have heq : (fun up : I × SubReal n t V => (linkStage1 z hx hL up.1 up.2).val.val z) =
            fun up => up.2.val.val z := by
          funext ⟨u, p⟩
          dsimp only [linkStage1]
          split_ifs with h
          · simp only [linkMix_apply, if_true, mul_one]
            have hq0 : (hL.toFun (clampI (2 * p.val.val z * (u : ℝ)), linkProj z p h.1 h.2)).val.val z = 0 := by
              by_contra hne
              exact ((hL.toFun _).property z hne).2.1 rfl
            rw [hq0, mul_zero, add_zero]
          · rfl
        rw [heq]
        exact ((subReal_eval_cont z).comp continuous_snd).continuousAt
      · have hval0 : (linkStage1 x hx hL u₀ p₀).val.val z = 0 := by
          have hnot : ¬ (0 < p₀.val.val x ∧ p₀.val.val x < 1) := fun h => by linarith [h.2]
          simp only [linkStage1, dif_neg hnot]
          have hp0 := eq_dirac_of_val_eq_one p₀.val heq1
          rw [hp0, dirac_apply, if_neg hzx]
        rw [ContinuousAt, hval0]
        refine squeeze_zero (g := fun up : I × SubReal n t V => 1 - up.2.val.val x)
          (fun up => nonneg_of_mem (linkStage1 x hx hL up.1 up.2).val z) (fun up => ?_) ?_
        · dsimp only [linkStage1]
          split_ifs with h
          · simp only [linkMix_apply, if_neg hzx, mul_zero, zero_add]
            calc (1 - up.2.val.val x) * (hL.toFun _).val.val z
                ≤ (1 - up.2.val.val x) * 1 :=
                  mul_le_mul_of_nonneg_left (le_one_of_mem _ z) (sub_nonneg.mpr (le_one_of_mem _ x))
              _ = 1 - up.2.val.val x := mul_one _
          · obtain ⟨s, -, ho, hn, hsum⟩ := up.2.val.property
            by_cases hzs : z ∈ s
            · by_cases hxs : x ∈ s
              · have hsub : ({x, z} : Finset (Lattice n)) ⊆ s := by
                  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl <;> assumption
                have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ => hn w hw
                rw [Finset.sum_pair (Ne.symm hzx), hsum] at hle
                linarith
              · rw [ho x hxs, sub_zero]
                exact le_one_of_mem up.2.val z
            · rw [ho z hzs]; linarith [le_one_of_mem up.2.val x]
        · have htend : Tendsto (fun up : I × SubReal n t V => 1 - up.2.val.val x) (𝓝 (u₀, p₀)) (𝓝 (1 - p₀.val.val x)) :=
            (continuous_const.sub ((subReal_eval_cont x).comp continuous_snd)).continuousAt
          simpa [heq1] using htend
  · have hzero' : p₀.val.val x = 0 := hzero.symm
    by_cases hpL : ∀ y, p₀.val.val y ≠ 0 → l1Distance x y ≤ t
    · have hp₀L : ∀ y, p₀.val.val y ≠ 0 → y ∈ L := fun y hy =>
        ⟨p₀.property y hy, fun e => hy (e ▸ hzero'), hpL y hy⟩
      let p₀L : SubReal n t L := ⟨p₀.val, hp₀L⟩
      have hval : linkStage1 x hx hL u₀ p₀ = p₀ := by
        have hnot : ¬ (0 < p₀.val.val x ∧ p₀.val.val x < 1) := fun h => by linarith [h.1]
        simp [linkStage1, dif_neg hnot]
      rw [ContinuousAt, hval]
      let S₀ : Set (I × SubReal n t V) := {up | up.2.val.val x = 0}
      let S₁ : Set (I × SubReal n t V) := {up | 0 < up.2.val.val x}
      have hcov : S₀ ∪ S₁ = Set.univ := by
        ext up; simp only [S₀, S₁, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact (eq_or_lt_of_le (nonneg_of_mem up.2.val x)).imp Eq.symm id
      have hnhds : 𝓝 (u₀, p₀) = 𝓝[S₀] (u₀, p₀) ⊔ 𝓝[S₁] (u₀, p₀) := by
        rw [← nhdsWithin_union, hcov, nhdsWithin_univ]
      rw [hnhds, tendsto_sup]
      constructor
      · have hev : (fun up : I × SubReal n t V => linkStage1 x hx hL up.1 up.2) =ᶠ[𝓝[S₀] (u₀, p₀)] Prod.snd := by
          filter_upwards [self_mem_nhdsWithin] with up hup
          change up.2.val.val x = 0 at hup
          have hnot : ¬ (0 < up.2.val.val x ∧ up.2.val.val x < 1) := fun h => by linarith [h.1]
          simp [linkStage1, dif_neg hnot]
        exact (continuous_snd.continuousAt.mono_left nhdsWithin_le_nhds).congr' hev.symm
      · let qfun : I × SubReal n t V → SubReal n t L := fun up =>
          if h : 0 < up.2.val.val x ∧ up.2.val.val x < 1 then linkProj x up.2 h.1 h.2 else p₀L
        have hlt1_ev : ∀ᶠ up : I × SubReal n t V in 𝓝[S₁] (u₀, p₀),
            0 < up.2.val.val x ∧ up.2.val.val x < 1 := by
          have h1ev : ∀ᶠ up : I × SubReal n t V in 𝓝 (u₀, p₀), up.2.val.val x < 1 :=
            (isOpen_lt ((subReal_eval_cont x).comp continuous_snd) continuous_const).mem_nhds
              (show p₀.val.val x < 1 by linarith)
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1ev] with up h1 h2
          exact ⟨h1, h2⟩
        have hq_tend : Tendsto qfun (𝓝[S₁] (u₀, p₀)) (𝓝 p₀L) :=
          linkProj_tendsto_zero x u₀ p₀ hzero' hp₀L
        have hclamp_tend : Tendsto (fun up : I × SubReal n t V =>
            clampI (2 * up.2.val.val x * (up.1 : ℝ))) (𝓝[S₁] (u₀, p₀)) (𝓝 0) := by
          have h0c : clampI (2 * p₀.val.val x * (u₀ : ℝ)) = 0 := by rw [hzero']; simp
          rw [← h0c]
          exact (continuous_clampI.comp
            ((continuous_const.mul ((subReal_eval_cont x).comp continuous_snd)).mul
              (continuous_subtype_val.comp continuous_fst))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hH_tend : Tendsto (fun up => hL.toFun (clampI (2 * up.2.val.val x * (up.1 : ℝ)), qfun up))
            (𝓝[S₁] (u₀, p₀)) (𝓝 p₀L) := by
          have h2 := (hL.continuous_toFun.continuousAt (x := (0, p₀L))).tendsto.comp
            (hclamp_tend.prodMk_nhds hq_tend)
          rw [hL.map_zero] at h2
          exact h2
        rw [tendsto_subtype_rng, tendsto_subtype_rng, tendsto_pi_nhds]
        intro z
        have hev : (fun up => (linkStage1 x hx hL up.1 up.2).val.val z) =ᶠ[𝓝[S₁] (u₀, p₀)]
            fun up => up.2.val.val x * (if z = x then (1 : ℝ) else 0) +
              (1 - up.2.val.val x) * (hL.toFun (clampI (2 * up.2.val.val x * (up.1 : ℝ)), qfun up)).val.val z := by
          filter_upwards [hlt1_ev] with up hup
          simp only [linkStage1, dif_pos hup, linkMix_apply, qfun]
        have hα_tend : Tendsto (fun up : I × SubReal n t V => up.2.val.val x) (𝓝[S₁] (u₀, p₀)) (𝓝 0) := by
          have h1 := ((subReal_eval_cont x).comp continuous_snd).continuousAt (x := (u₀, p₀))
          rw [ContinuousAt] at h1
          change Tendsto (fun up : I × SubReal n t V => up.2.val.val x) (𝓝 (u₀, p₀)) (𝓝 (p₀.val.val x)) at h1
          rw [hzero'] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        have hHz_tend : Tendsto (fun up => (hL.toFun (clampI (2 * up.2.val.val x * (up.1 : ℝ)), qfun up)).val.val z)
            (𝓝[S₁] (u₀, p₀)) (𝓝 (p₀.val.val z)) :=
          ((subReal_eval_cont z).continuousAt (x := p₀L)).tendsto.comp hH_tend
        have hcomb := (hα_tend.mul (tendsto_const_nhds (x := if z = x then (1 : ℝ) else 0))).add
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hα_tend).mul hHz_tend)
        simp only [zero_mul, zero_add, sub_zero, one_mul] at hcomb
        exact hcomb.congr' hev.symm
    · push Not at hpL
      obtain ⟨y, hpy, hgt⟩ := hpL
      have hev : (fun up : I × SubReal n t V => linkStage1 x hx hL up.1 up.2) =ᶠ[𝓝 (u₀, p₀)] Prod.snd := by
        have hop : ∀ᶠ up : I × SubReal n t V in 𝓝 (u₀, p₀), up.2.val.val y ≠ 0 :=
          (isOpen_ne_fun ((subReal_eval_cont y).comp continuous_snd) continuous_const).mem_nhds hpy
        filter_upwards [hop] with up hup
        have hpx0 : up.2.val.val x = 0 := by
          by_contra hne
          have := near_nat up.2.val hne hup
          omega
        have hnot : ¬ (0 < up.2.val.val x ∧ up.2.val.val x < 1) := fun h => by linarith [h.1]
        simp [linkStage1, dif_neg hnot]
      exact continuous_snd.continuousAt.congr hev.symm

noncomputable def linkStage2 {V : Set (Lattice n)} (x : Lattice n) (hx : x ∈ V)
    (c : Lattice n) (hcL : c ∈ {y ∈ V | y ≠ x ∧ l1Distance x y ≤ t})
    (hL : SDR n t {y ∈ V | y ≠ x ∧ l1Distance x y ≤ t} {c})
    (v : I) (p : SubReal n t V) : SubReal n t V := by
  classical
  exact if h : 0 < p.val.val x ∧ p.val.val x < 1 then
    linkMix x hx ((1 - (v : ℝ)) * p.val.val x)
      (mul_nonneg (sub_nonneg.mpr v.property.2) (nonneg_of_mem p.val x))
      (by nlinarith [v.property.1, v.property.2, nonneg_of_mem p.val x, le_one_of_mem p.val x])
      (hL.toFun (clampI (2 * p.val.val x), linkProj x p h.1 h.2))
  else if p.val.val x = 1 then
    linkMix x hx (1 - (v : ℝ)) (sub_nonneg.mpr v.property.2) (by linarith [v.property.1]) (diracSub c hcL)
  else p

lemma linkStage2_continuous {V : Set (Lattice n)} (x : Lattice n) (hx : x ∈ V)
    (c : Lattice n) (hcL : c ∈ {y ∈ V | y ≠ x ∧ l1Distance x y ≤ t})
    (hL : SDR n t {y ∈ V | y ≠ x ∧ l1Distance x y ≤ t} {c}) :
    Continuous (fun vp : I × SubReal n t V => linkStage2 x hx c hcL hL vp.1 vp.2) := by
  classical
  let L : Set (Lattice n) := {y ∈ V | y ≠ x ∧ l1Distance x y ≤ t}
  have hL_end : ∀ q : SubReal n t L, (hL.toFun (1, q)).val = dirac n t c := fun q =>
    eq_dirac_of_supp_singleton _ fun y hy => by simpa using hL.end_mem q y hy
  rw [continuous_iff_continuousAt]
  rintro ⟨v₀, p₀⟩
  have h0 : 0 ≤ p₀.val.val x := nonneg_of_mem p₀.val x
  have h1 : p₀.val.val x ≤ 1 := le_one_of_mem p₀.val x
  rcases lt_or_eq_of_le h0 with hpos | hzero
  · rcases lt_or_eq_of_le h1 with hlt1 | heq1
    · let U : Set (I × SubReal n t V) := {vp | 0 < vp.2.val.val x ∧ vp.2.val.val x < 1}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const ((subReal_eval_cont x).comp continuous_snd)).inter
          (isOpen_lt ((subReal_eval_cont x).comp continuous_snd) continuous_const)
      rw [continuousAt_to_subReal_iff]
      intro z
      have hproj_cont := linkProj_continuousOn (n := n) (t := t) x (diracSub c hcL)
      have hclamp_cont : Continuous (fun vp : I × SubReal n t V => clampI (2 * vp.2.val.val x)) :=
        continuous_clampI.comp (continuous_const.mul ((subReal_eval_cont x).comp continuous_snd))
      have hH_cont : ContinuousOn (fun vp : I × SubReal n t V =>
          (hL.toFun (clampI (2 * vp.2.val.val x),
            if h : 0 < vp.2.val.val x ∧ vp.2.val.val x < 1 then linkProj x vp.2 h.1 h.2 else diracSub c hcL)).val.val z) U :=
        ((subReal_eval_cont z).comp hL.continuous_toFun).comp_continuousOn
          (hclamp_cont.continuousOn.prodMk hproj_cont)
      have hcoeff_cont : Continuous (fun vp : I × SubReal n t V => (1 - (vp.1 : ℝ)) * vp.2.val.val x) :=
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          ((subReal_eval_cont x).comp continuous_snd)
      let f_aux : I × SubReal n t V → ℝ := fun vp =>
        ((1 - (vp.1 : ℝ)) * vp.2.val.val x) * (if z = x then (1 : ℝ) else 0) +
          (1 - (1 - (vp.1 : ℝ)) * vp.2.val.val x) *
            (hL.toFun (clampI (2 * vp.2.val.val x),
              if h : 0 < vp.2.val.val x ∧ vp.2.val.val x < 1 then linkProj x vp.2 h.1 h.2 else diracSub c hcL)).val.val z
      have hf_aux : ContinuousOn f_aux U :=
        (hcoeff_cont.continuousOn.mul continuousOn_const).add
          ((continuousOn_const.sub hcoeff_cont.continuousOn).mul hH_cont)
      have hmix_cont : ContinuousOn (fun vp : I × SubReal n t V => (linkStage2 x hx c hcL hL vp.1 vp.2).val.val z) U :=
        hf_aux.congr fun vp hvp => by
          have hvp' : 0 < vp.2.val.val x ∧ vp.2.val.val x < 1 := hvp
          simp only [linkStage2, f_aux, dif_pos hvp', linkMix_apply]
      exact hmix_cont.continuousAt (hU_open.mem_nhds ⟨hpos, hlt1⟩)
    · rw [continuousAt_to_subReal_iff]
      intro z
      have hev : (fun vp : I × SubReal n t V => (linkStage2 x hx c hcL hL vp.1 vp.2).val.val z) =ᶠ[𝓝 (v₀, p₀)]
          fun vp => ((1 - (vp.1 : ℝ)) * vp.2.val.val x) * (if z = x then 1 else 0) +
            (1 - (1 - (vp.1 : ℝ)) * vp.2.val.val x) * (dirac n t c).val z := by
        have hop : ∀ᶠ vp : I × SubReal n t V in 𝓝 (v₀, p₀), (1 / 2 : ℝ) < vp.2.val.val x :=
          (isOpen_lt continuous_const ((subReal_eval_cont x).comp continuous_snd)).mem_nhds
            (show (1 / 2 : ℝ) < p₀.val.val x by linarith)
        filter_upwards [hop] with vp hvp
        have hle1 : vp.2.val.val x ≤ 1 := le_one_of_mem vp.2.val x
        rcases lt_or_eq_of_le hle1 with hlt1 | heq1'
        · have hcond : 0 < vp.2.val.val x ∧ vp.2.val.val x < 1 := ⟨by linarith, hlt1⟩
          simp only [linkStage2, dif_pos hcond, linkMix_apply]
          have hcl : clampI (2 * vp.2.val.val x) = 1 := clampI_of_one_le (by linarith)
          rw [hcl, hL_end]
        · have hnot : ¬ (0 < vp.2.val.val x ∧ vp.2.val.val x < 1) := fun h => by linarith [h.2]
          simp only [linkStage2, dif_neg hnot, if_pos heq1', linkMix_apply]
          rw [heq1', mul_one]
          rfl
      have hcont : Continuous (fun vp : I × SubReal n t V =>
          ((1 - (vp.1 : ℝ)) * vp.2.val.val x) * (if z = x then (1 : ℝ) else 0) +
            (1 - (1 - (vp.1 : ℝ)) * vp.2.val.val x) * (dirac n t c).val z) := by
        have h1 : Continuous (fun vp : I × SubReal n t V => (vp.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have h2 : Continuous (fun vp : I × SubReal n t V => vp.2.val.val x) :=
          (subReal_eval_cont x).comp continuous_snd
        fun_prop
      exact hcont.continuousAt.congr hev.symm
  · have hzero' : p₀.val.val x = 0 := hzero.symm
    by_cases hpL : ∀ y, p₀.val.val y ≠ 0 → l1Distance x y ≤ t
    · have hp₀L : ∀ y, p₀.val.val y ≠ 0 → y ∈ L := fun y hy =>
        ⟨p₀.property y hy, fun e => hy (e ▸ hzero'), hpL y hy⟩
      let p₀L : SubReal n t L := ⟨p₀.val, hp₀L⟩
      have hval : linkStage2 x hx c hcL hL v₀ p₀ = p₀ := by
        have hnot : ¬ (0 < p₀.val.val x ∧ p₀.val.val x < 1) := fun h => by linarith [h.1]
        have hne1 : p₀.val.val x ≠ 1 := by linarith
        simp [linkStage2, dif_neg hnot, if_neg hne1]
      rw [ContinuousAt, hval]
      let S₀ : Set (I × SubReal n t V) := {vp | vp.2.val.val x = 0}
      let S₁ : Set (I × SubReal n t V) := {vp | 0 < vp.2.val.val x}
      have hcov : S₀ ∪ S₁ = Set.univ := by
        ext vp; simp only [S₀, S₁, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact (eq_or_lt_of_le (nonneg_of_mem vp.2.val x)).imp Eq.symm id
      have hnhds : 𝓝 (v₀, p₀) = 𝓝[S₀] (v₀, p₀) ⊔ 𝓝[S₁] (v₀, p₀) := by
        rw [← nhdsWithin_union, hcov, nhdsWithin_univ]
      rw [hnhds, tendsto_sup]
      constructor
      · have hev : (fun vp : I × SubReal n t V => linkStage2 x hx c hcL hL vp.1 vp.2) =ᶠ[𝓝[S₀] (v₀, p₀)] Prod.snd := by
          filter_upwards [self_mem_nhdsWithin] with vp hvp
          change vp.2.val.val x = 0 at hvp
          have hnot : ¬ (0 < vp.2.val.val x ∧ vp.2.val.val x < 1) := fun h => by linarith [h.1]
          have hne1 : vp.2.val.val x ≠ 1 := by linarith
          simp [linkStage2, dif_neg hnot, if_neg hne1]
        exact (continuous_snd.continuousAt.mono_left nhdsWithin_le_nhds).congr' hev.symm
      · let qfun : I × SubReal n t V → SubReal n t L := fun vp =>
          if h : 0 < vp.2.val.val x ∧ vp.2.val.val x < 1 then linkProj x vp.2 h.1 h.2 else p₀L
        have hlt1_ev : ∀ᶠ vp : I × SubReal n t V in 𝓝[S₁] (v₀, p₀),
            0 < vp.2.val.val x ∧ vp.2.val.val x < 1 := by
          have h1ev : ∀ᶠ vp : I × SubReal n t V in 𝓝 (v₀, p₀), vp.2.val.val x < 1 :=
            (isOpen_lt ((subReal_eval_cont x).comp continuous_snd) continuous_const).mem_nhds
              (show p₀.val.val x < 1 by linarith)
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1ev] with vp h1 h2
          exact ⟨h1, h2⟩
        have hq_tend : Tendsto qfun (𝓝[S₁] (v₀, p₀)) (𝓝 p₀L) :=
          linkProj_tendsto_zero x v₀ p₀ hzero' hp₀L
        have hclamp_tend : Tendsto (fun vp : I × SubReal n t V =>
            clampI (2 * vp.2.val.val x)) (𝓝[S₁] (v₀, p₀)) (𝓝 0) := by
          have h0c : clampI (2 * p₀.val.val x) = 0 := by rw [hzero']; simp
          rw [← h0c]
          exact (continuous_clampI.comp (continuous_const.mul ((subReal_eval_cont x).comp continuous_snd))).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        have hH_tend : Tendsto (fun vp => hL.toFun (clampI (2 * vp.2.val.val x), qfun vp))
            (𝓝[S₁] (v₀, p₀)) (𝓝 p₀L) := by
          have h2 := (hL.continuous_toFun.continuousAt (x := (0, p₀L))).tendsto.comp
            (hclamp_tend.prodMk_nhds hq_tend)
          rw [hL.map_zero] at h2
          exact h2
        rw [tendsto_subtype_rng, tendsto_subtype_rng, tendsto_pi_nhds]
        intro z
        have hev : (fun vp => (linkStage2 x hx c hcL hL vp.1 vp.2).val.val z) =ᶠ[𝓝[S₁] (v₀, p₀)]
            fun vp => ((1 - (vp.1 : ℝ)) * vp.2.val.val x) * (if z = x then (1 : ℝ) else 0) +
              (1 - (1 - (vp.1 : ℝ)) * vp.2.val.val x) * (hL.toFun (clampI (2 * vp.2.val.val x), qfun vp)).val.val z := by
          filter_upwards [hlt1_ev] with vp hvp
          simp only [linkStage2, dif_pos hvp, linkMix_apply, qfun]
        have hcoeff_tend : Tendsto (fun vp : I × SubReal n t V => (1 - (vp.1 : ℝ)) * vp.2.val.val x)
            (𝓝[S₁] (v₀, p₀)) (𝓝 0) := by
          have h1 := (((continuous_const (y := (1 : ℝ))).sub (continuous_subtype_val.comp continuous_fst)).mul
            ((subReal_eval_cont x).comp continuous_snd)).continuousAt (x := (v₀, p₀))
          rw [ContinuousAt] at h1
          change Tendsto (fun vp : I × SubReal n t V => (1 - (vp.1 : ℝ)) * vp.2.val.val x)
            (𝓝 (v₀, p₀)) (𝓝 ((1 - (v₀ : ℝ)) * p₀.val.val x)) at h1
          rw [hzero', mul_zero] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        have hHz_tend : Tendsto (fun vp => (hL.toFun (clampI (2 * vp.2.val.val x), qfun vp)).val.val z)
            (𝓝[S₁] (v₀, p₀)) (𝓝 (p₀.val.val z)) :=
          ((subReal_eval_cont z).continuousAt (x := p₀L)).tendsto.comp hH_tend
        have hcomb := (hcoeff_tend.mul (tendsto_const_nhds (x := if z = x then (1 : ℝ) else 0))).add
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hcoeff_tend).mul hHz_tend)
        simp only [zero_mul, zero_add, sub_zero, one_mul] at hcomb
        exact hcomb.congr' hev.symm
    · push Not at hpL
      obtain ⟨y, hpy, hgt⟩ := hpL
      have hev : (fun vp : I × SubReal n t V => linkStage2 x hx c hcL hL vp.1 vp.2) =ᶠ[𝓝 (v₀, p₀)] Prod.snd := by
        have hop : ∀ᶠ vp : I × SubReal n t V in 𝓝 (v₀, p₀), vp.2.val.val y ≠ 0 :=
          (isOpen_ne_fun ((subReal_eval_cont y).comp continuous_snd) continuous_const).mem_nhds hpy
        filter_upwards [hop] with vp hvp
        have hpx0 : vp.2.val.val x = 0 := by
          by_contra hne
          have := near_nat vp.2.val hne hvp
          omega
        have hnot : ¬ (0 < vp.2.val.val x ∧ vp.2.val.val x < 1) := fun h => by linarith [h.1]
        have hne1 : vp.2.val.val x ≠ 1 := by linarith
        simp [linkStage2, dif_neg hnot, if_neg hne1]
      exact continuous_snd.continuousAt.congr hev.symm

/-- Two-stage zero-singularity SDR removing a vertex `x ∈ V` whose link
`L = {y ∈ V | y ≠ x ∧ l1Distance x y ≤ t}` contracts to `c ∈ L`. -/
noncomputable def SDR.of_contractible_link {V : Set (Lattice n)} (x : Lattice n) (hx : x ∈ V)
    (c : Lattice n) (hcV : c ∈ V) (hcx : c ≠ x) (hc_dist : l1Distance x c ≤ t)
    (hL : SDR n t {y ∈ V | y ≠ x ∧ l1Distance x y ≤ t} {c}) :
    SDR n t V (V \ {x}) := by
  classical
  let L : Set (Lattice n) := {y ∈ V | y ≠ x ∧ l1Distance x y ≤ t}
  have hcL : c ∈ L := ⟨hcV, hcx, hc_dist⟩
  have hL_sub : L ⊆ V \ {x} := fun y hy => ⟨hy.1, hy.2.1⟩
  have hΦ₁_cont := linkStage1_continuous x hx c hcL hL
  have hΦ₂_cont := linkStage2_continuous x hx c hcL hL
  refine
    { toFun := fun sp =>
        if (sp.1 : ℝ) ≤ 1 / 2 then linkStage1 x hx hL (clampI (2 * (sp.1 : ℝ))) sp.2
        else linkStage2 x hx c hcL hL (clampI (2 * (sp.1 : ℝ) - 1)) sp.2
      continuous_toFun := ?_
      map_zero := ?_
      rel := ?_
      end_mem := ?_ }
  · refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    · exact hΦ₁_cont.comp
        ((continuous_clampI.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk
          continuous_snd)
    · exact hΦ₂_cont.comp
        ((continuous_clampI.comp
          ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk
          continuous_snd)
    · intro sp hsp
      have h1 : clampI (2 * (sp.1 : ℝ)) = 1 := clampI_of_one_le (by linarith)
      have h0 : clampI (2 * (sp.1 : ℝ) - 1) = 0 := clampI_of_le_zero (by linarith)
      rw [h1, h0]
      dsimp only [linkStage1, linkStage2]
      split_ifs with h h1'
      · apply Subtype.ext; apply Subtype.ext; funext z
        simp [linkMix_apply]
      · apply Subtype.ext; apply Subtype.ext; funext z
        have hp1 := eq_dirac_of_val_eq_one sp.2.val h1'
        simp only [linkMix_apply]
        rw [hp1]
        simp
      · rfl
  · intro p
    have hle : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    rw [if_pos hle]
    have h0 : clampI (2 * ((0 : I) : ℝ)) = 0 := clampI_of_le_zero (by norm_num)
    rw [h0]
    dsimp only [linkStage1]
    split_ifs with h
    · have hc0 : clampI (2 * p.val.val x * ((0 : I) : ℝ)) = 0 := by simp
      rw [hc0, hL.map_zero]
      exact linkMix_proj x hx p h.1 h.2
    · rfl
  · intro s p hp
    have hpx0 : p.val.val x = 0 := by
      by_contra h0; exact (hp x h0).2 rfl
    have hnot : ¬ (0 < p.val.val x ∧ p.val.val x < 1) := fun h => by linarith [h.1]
    have hne1 : p.val.val x ≠ 1 := by linarith
    split_ifs
    · simp [linkStage1, dif_neg hnot]
    · simp [linkStage2, dif_neg hnot, if_neg hne1]
  · intro p z hz
    have hnot : ¬ (((1 : I) : ℝ) ≤ 1 / 2) := by norm_num
    rw [if_neg hnot] at hz
    have h1 : clampI (2 * ((1 : I) : ℝ) - 1) = 1 := clampI_of_one_le (by norm_num)
    rw [h1] at hz
    dsimp only [linkStage2] at hz
    have hcoe1 : ((1 : I) : ℝ) = 1 := by norm_num
    split_ifs at hz with h h1'
    · simp only [linkMix_apply, hcoe1, sub_self, zero_mul, zero_add, sub_zero, one_mul] at hz
      exact hL_sub ((hL.toFun _).property z hz)
    · simp only [linkMix_apply, hcoe1, sub_self, zero_mul, zero_add, sub_zero, one_mul] at hz
      exact hL_sub ((diracSub c hcL).property z hz)
    · have hpx0 : p.val.val x = 0 := by
        have hle1 := le_one_of_mem p.val x
        have hge0 := nonneg_of_mem p.val x
        push Not at h
        by_contra hne0
        have hpos : 0 < p.val.val x := lt_of_le_of_ne hge0 (Ne.symm hne0)
        exact h1' (le_antisymm hle1 (h hpos))
      exact ⟨p.property z hz, fun hzx => hz (hzx ▸ hpx0)⟩

/-- Peeling a finite list of vertices sequentially, given contractible links at each step. -/
lemma nonempty_sdr_peel_list : ∀ (xs : List (Lattice n)) (W : Set (Lattice n)),
    (∀ x ∈ xs, x ∉ W) →
    xs.Nodup →
    (∀ (k : ℕ) (hk : k < xs.length),
      let x := xs[k]
      let V_k : Set (Lattice n) := W ∪ {y | y ∈ xs.drop (k + 1)}
      ∃ c ∈ V_k, l1Distance x c ≤ t ∧
        Nonempty (SDR n t {y ∈ V_k | l1Distance x y ≤ t} {c})) →
    Nonempty (SDR n t (W ∪ {y | y ∈ xs}) W) := by
  intro xs
  induction xs with
  | nil =>
    intro W _ _ _
    have : W ∪ {y : Lattice n | y ∈ ([] : List (Lattice n))} = W := by simp
    rw [this]
    exact ⟨SDR.refl W⟩
  | cons x rest ih =>
    intro W hdisj hnodup hlinks
    have hxW : x ∉ W := hdisj x (List.mem_cons_self ..)
    have hxrest : x ∉ rest := (List.nodup_cons.mp hnodup).1
    have hnodup' : rest.Nodup := (List.nodup_cons.mp hnodup).2
    let V_tail : Set (Lattice n) := W ∪ {y | y ∈ rest}
    let V_all : Set (Lattice n) := W ∪ {y | y ∈ x :: rest}
    have hx_not_tail : x ∉ V_tail := by
      rintro (h | h)
      · exact hxW h
      · exact hxrest h
    have hx_in_all : x ∈ V_all := Or.inr (List.mem_cons_self ..)
    have hdiff : V_all \ {x} = V_tail := by
      ext y
      simp only [V_all, V_tail, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq,
        List.mem_cons, Set.mem_singleton_iff]
      constructor
      · rintro ⟨(h | rfl | h), hne⟩
        · exact Or.inl h
        · exact absurd rfl hne
        · exact Or.inr h
      · rintro (h | h)
        · exact ⟨Or.inl h, fun e => hxW (e ▸ h)⟩
        · exact ⟨Or.inr (Or.inr h), fun e => hxrest (e ▸ h)⟩
    obtain ⟨c, hc_tail, hc_dist, ⟨hL⟩⟩ := hlinks 0 (by simp)
    have hlink_eq : {y ∈ V_all | y ≠ x ∧ l1Distance x y ≤ t} = {y ∈ V_tail | l1Distance x y ≤ t} := by
      ext y
      have : y ∈ V_all ∧ y ≠ x ↔ y ∈ V_tail := by
        rw [← hdiff]; rfl
      simp only [Set.mem_ofPred_eq]
      tauto
    have hcx : c ≠ x := fun e => hx_not_tail (e ▸ hc_tail)
    have hc_all : c ∈ V_all := by
      have hc_tail' : c ∈ V_tail := hc_tail
      rw [← hdiff] at hc_tail'; exact hc_tail'.1
    have hstep : SDR n t V_all V_tail := by
      rw [← hdiff]
      exact SDR.of_contractible_link x hx_in_all c hc_all hcx hc_dist (hlink_eq.symm ▸ hL)
    obtain ⟨hrest⟩ := ih W (fun y hy => hdisj y (List.mem_cons_of_mem x hy)) hnodup'
      (fun k hk => by
        simpa using hlinks (k + 1) (Nat.succ_lt_succ hk))
    have hsub : V_tail ⊆ V_all := by
      rw [← hdiff]; exact Set.sdiff_subset
    exact ⟨SDR.trans hsub Set.subset_union_left hstep hrest⟩

/-- Closed `L∞` box `[-m, m]^n`. -/
def Box (n m : ℕ) : Set (Lattice n) :=
  {x : Lattice n | ∀ i, |x i| ≤ (m : ℤ)}

lemma box_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : Box n m₁ ⊆ Box n m₂ :=
  fun _ hx i => (hx i).trans (Int.ofNat_le.mpr h)

lemma box_zero_eq : Box n 0 = {(0 : Lattice n)} := by
  ext x
  simp only [Box, Set.mem_ofPred_eq, Nat.cast_zero, abs_nonpos_iff, Set.mem_singleton_iff]
  exact ⟨fun h => funext h, fun h i => by rw [h]; rfl⟩

/-- Recursive contraction of `SubReal n t (Box n M)` onto `{0}` from layer-by-layer SDRs,
stabilizing identically on `[0, 1/(M+1)]` so all `M` agree on their overlaps. -/
noncomputable def boxHomotopy (h : ∀ m : ℕ, SDR n t (Box n (m + 1)) (Box n m)) :
    (M : ℕ) → I × SubReal n t (Box n M) → Realization n (t : ℝ)
  | 0, (_, p) => p.val
  | M + 1, (s, p) =>
    let a : ℝ := 1 / ((M : ℝ) + 2)
    let b : ℝ := 1 / ((M : ℝ) + 1)
    if (s : ℝ) ≤ a then
      p.val
    else if (s : ℝ) ≤ b then
      ((h M).toFun (clampI (((s : ℝ) - a) / (b - a)), p)).val
    else
      boxHomotopy h M (s, (h M).retract p)

lemma boxHomotopy_le (h : ∀ m : ℕ, SDR n t (Box n (m + 1)) (Box n m)) :
    ∀ (M : ℕ) (s : I) (p : SubReal n t (Box n M)),
      (s : ℝ) ≤ 1 / ((M : ℝ) + 1) → boxHomotopy h M (s, p) = p.val
  | 0, _, _, _ => rfl
  | M + 1, s, p, hs => by
    simp only [boxHomotopy]
    have hs' : (s : ℝ) ≤ 1 / ((M : ℝ) + 2) := by
      have heq : (((M + 1 : ℕ) : ℝ) + 1) = (M : ℝ) + 2 := by push_cast; ring
      rwa [heq] at hs
    rw [if_pos hs']

lemma boxHomotopy_one (h : ∀ m : ℕ, SDR n t (Box n (m + 1)) (Box n m)) :
    ∀ (M : ℕ) (p : SubReal n t (Box n M)), boxHomotopy h M (1, p) = dirac n t 0
  | 0, p => eq_dirac_of_supp_singleton p.val fun x hx => by
      have := p.property x hx
      rw [box_zero_eq] at this
      simpa using this
  | M + 1, p => by
    simp only [boxHomotopy]
    by_cases hM : M = 0
    · subst hM
      simp only [Nat.cast_zero, zero_add, div_one, Set.Icc.coe_one]
      rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2)), if_pos (le_refl (1 : ℝ))]
      have hcl : clampI ((1 - 1 / (2 : ℝ)) / (1 - 1 / 2)) = 1 :=
        clampI_of_one_le (by norm_num)
      rw [hcl]
      exact eq_dirac_of_supp_singleton _ fun x hx => by
        have := (h 0).end_mem p x hx
        rw [box_zero_eq] at this
        simpa using this
    · have h1 : ¬ ((1 : ℝ) ≤ 1 / ((M : ℝ) + 2)) := by
        rw [one_le_div (by positivity)]; linarith
      have h2 : ¬ ((1 : ℝ) ≤ 1 / ((M : ℝ) + 1)) := by
        rw [one_le_div (by positivity)]
        have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hM
        linarith
      simp only [Set.Icc.coe_one]
      rw [if_neg h1, if_neg h2]
      exact boxHomotopy_one h M ((h M).retract p)

lemma boxHomotopy_continuous (h : ∀ m : ℕ, SDR n t (Box n (m + 1)) (Box n m)) :
    ∀ M : ℕ, Continuous (boxHomotopy h M)
  | 0 => continuous_subtype_val.comp continuous_snd
  | M + 1 => by
    have ih := boxHomotopy_continuous h M
    let a : ℝ := 1 / ((M : ℝ) + 2)
    let b : ℝ := 1 / ((M : ℝ) + 1)
    have hab : a < b := by
      dsimp [a, b]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hba : 0 < b - a := sub_pos.mpr hab
    have hmid : Continuous (fun sp : I × SubReal n t (Box n (M + 1)) =>
        ((h M).toFun (clampI (((sp.1 : ℝ) - a) / (b - a)), sp.2)).val) :=
      continuous_subtype_val.comp ((h M).continuous_toFun.comp
        ((continuous_clampI.comp
          (((continuous_subtype_val.comp continuous_fst).sub continuous_const).div_const _)).prodMk
          continuous_snd))
    have hhi : Continuous (fun sp : I × SubReal n t (Box n (M + 1)) =>
        boxHomotopy h M (sp.1, (h M).retract sp.2)) :=
      ih.comp (continuous_fst.prodMk ((h M).continuous_retract.comp continuous_snd))
    have hright : Continuous (fun sp : I × SubReal n t (Box n (M + 1)) =>
        if (sp.1 : ℝ) ≤ b then ((h M).toFun (clampI (((sp.1 : ℝ) - a) / (b - a)), sp.2)).val
        else boxHomotopy h M (sp.1, (h M).retract sp.2)) := by
      refine Continuous.if_le hmid hhi (continuous_subtype_val.comp continuous_fst) continuous_const ?_
      intro sp hsp
      have hcl : clampI (((sp.1 : ℝ) - a) / (b - a)) = 1 :=
        clampI_of_one_le (by rw [hsp, div_self hba.ne'])
      rw [hcl]
      symm
      exact boxHomotopy_le h M sp.1 ((h M).retract sp.2) (le_of_eq hsp)
    refine Continuous.if_le (continuous_subtype_val.comp continuous_snd) hright
      (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    intro sp hsp
    rw [if_pos (hsp.le.trans hab.le)]
    have hcl : clampI (((sp.1 : ℝ) - a) / (b - a)) = 0 :=
      clampI_of_le_zero (by rw [hsp, sub_self, zero_div])
    rw [hcl, (h M).map_zero]

lemma boxHomotopy_succ_eq (h : ∀ m : ℕ, SDR n t (Box n (m + 1)) (Box n m))
    (M : ℕ) (s : I) (p : SubReal n t (Box n M)) :
    boxHomotopy h (M + 1) (s, subRealEmbed (box_mono (Nat.le_succ M)) p) =
      boxHomotopy h M (s, p) := by
  let a : ℝ := 1 / ((M : ℝ) + 2)
  let b : ℝ := 1 / ((M : ℝ) + 1)
  have hab : a ≤ b := (one_div_lt_one_div_of_lt (by positivity) (by linarith)).le
  change (if (s : ℝ) ≤ a then p.val
    else if (s : ℝ) ≤ b then
      ((h M).toFun (clampI (((s : ℝ) - a) / (b - a)), subRealEmbed (box_mono (Nat.le_succ M)) p)).val
    else boxHomotopy h M (s, (h M).retract (subRealEmbed (box_mono (Nat.le_succ M)) p))) = _
  split_ifs with h1 h2
  · exact (boxHomotopy_le h M s p (h1.trans hab)).symm
  · have hfix := (h M).rel (clampI (((s : ℝ) - a) / (b - a)))
      (subRealEmbed (box_mono (Nat.le_succ M)) p) p.property
    rw [hfix]
    exact (boxHomotopy_le h M s p h2).symm
  · have hret : (h M).retract (subRealEmbed (box_mono (Nat.le_succ M)) p) = p := by
      apply Subtype.ext
      change ((h M).toFun (1, subRealEmbed (box_mono (Nat.le_succ M)) p)).val = p.val
      exact congrArg Subtype.val ((h M).rel 1 (subRealEmbed (box_mono (Nat.le_succ M)) p) p.property)
    rw [hret]

lemma boxHomotopy_agree (h : ∀ m : ℕ, SDR n t (Box n (m + 1)) (Box n m))
    {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (s : I) (p : Realization n (t : ℝ))
    (hp₁ : ∀ x, p.val x ≠ 0 → x ∈ Box n M₁) (hp₂ : ∀ x, p.val x ≠ 0 → x ∈ Box n M₂) :
    boxHomotopy h M₁ (s, ⟨p, hp₁⟩) = boxHomotopy h M₂ (s, ⟨p, hp₂⟩) := by
  induction hM with
  | refl => rfl
  | @step m hm ih =>
    have hpm : ∀ x, p.val x ≠ 0 → x ∈ Box n m := fun x hx => box_mono hm (hp₁ x hx)
    rw [ih hpm]
    exact (boxHomotopy_succ_eq h m s ⟨p, hpm⟩).symm

/-- From a sequence of box-shrinking SDRs `Box (m+1) → Box m`, `Realization n t` is contractible. -/
theorem contractible_of_box_shrink
    (h : ∀ m : ℕ, Nonempty (SDR n t (Box n (m + 1)) (Box n m))) :
    ContractibleSpace (Realization n (t : ℝ)) := by
  classical
  let hs : ∀ m : ℕ, SDR n t (Box n (m + 1)) (Box n m) := fun m => Classical.choice (h m)
  have finset_in_box : ∀ B : Finset (Lattice n), ∃ M : ℕ, ∀ x ∈ B, x ∈ Box n M := by
    intro B
    refine ⟨B.sup (fun x => Finset.univ.sup fun i : Fin n => (x i).natAbs), fun x hx i => ?_⟩
    have h1 : (x i).natAbs ≤ Finset.univ.sup (fun j : Fin n => (x j).natAbs) :=
      Finset.le_sup (f := fun j : Fin n => (x j).natAbs) (Finset.mem_univ i)
    have h2 : Finset.univ.sup (fun j : Fin n => (x j).natAbs) ≤
        B.sup (fun y => Finset.univ.sup fun j : Fin n => (y j).natAbs) :=
      Finset.le_sup (f := fun y => Finset.univ.sup fun j : Fin n => (y j).natAbs) hx
    have h3 : (x i).natAbs ≤ B.sup (fun y => Finset.univ.sup fun j : Fin n => (y j).natAbs) :=
      h1.trans h2
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr h3
  have pt_in_box : ∀ p : Realization n (t : ℝ), ∃ M : ℕ, ∀ x, p.val x ≠ 0 → x ∈ Box n M := by
    intro p
    obtain ⟨s, -, ho, -, -⟩ := p.property
    obtain ⟨M, hM⟩ := finset_in_box s
    exact ⟨M, fun x hx => hM x (by_contra fun h => hx (ho x h))⟩
  let F : I × Realization n (t : ℝ) → Realization n (t : ℝ) := fun sp =>
    let M := Classical.choose (pt_in_box sp.2)
    boxHomotopy hs M (sp.1, ⟨sp.2, Classical.choose_spec (pt_in_box sp.2)⟩)
  have hF_eq : ∀ (M : ℕ) (s : I) (p : Realization n (t : ℝ))
      (hp : ∀ x, p.val x ≠ 0 → x ∈ Box n M),
      F (s, p) = boxHomotopy hs M (s, ⟨p, hp⟩) := by
    intro M s p hp
    dsimp [F]
    set M₀ := Classical.choose (pt_in_box p)
    have hp₀ := Classical.choose_spec (pt_in_box p)
    rcases le_total M₀ M with hle | hle
    · exact boxHomotopy_agree hs hle s p hp₀ hp
    · exact (boxHomotopy_agree hs hle s p hp hp₀).symm
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    rintro ⟨s₀, p₀⟩
    obtain ⟨B, hB⟩ := finite_star p₀
    obtain ⟨M, hM⟩ := finset_in_box B
    have hmem_ev : ∀ᶠ q : Realization n (t : ℝ) in 𝓝 p₀, ∀ x, q.val x ≠ 0 → x ∈ Box n M :=
      hB.mono fun q hq x hx => hM x (hq x hx)
    have hp₀M : ∀ x, p₀.val x ≠ 0 → x ∈ Box n M := hmem_ev.self_of_nhds
    let g : I × Realization n (t : ℝ) → SubReal n t (Box n M) := fun sp =>
      if hp : ∀ x, sp.2.val x ≠ 0 → x ∈ Box n M then ⟨sp.2, hp⟩ else ⟨p₀, hp₀M⟩
    have hg_cont : ContinuousAt g (s₀, p₀) := by
      rw [continuousAt_to_subReal_iff]
      intro z
      have hev : (fun sp : I × Realization n (t : ℝ) => (g sp).val.val z) =ᶠ[𝓝 (s₀, p₀)]
          fun sp => sp.2.val z := by
        filter_upwards [(continuous_snd.continuousAt (x := (s₀, p₀))) hmem_ev] with sp hsp
        have hsp' : ∀ x, sp.2.val x ≠ 0 → x ∈ Box n M := hsp
        dsimp only [g]
        rw [dif_pos hsp']
      exact ((eval_cont z).comp continuous_snd).continuousAt.congr hev.symm
    have hcomp : ContinuousAt (fun sp => boxHomotopy hs M (sp.1, g sp)) (s₀, p₀) :=
      (boxHomotopy_continuous hs M).continuousAt.comp (continuous_fst.continuousAt.prodMk hg_cont)
    have hev : F =ᶠ[𝓝 (s₀, p₀)] fun sp => boxHomotopy hs M (sp.1, g sp) := by
      filter_upwards [(continuous_snd.continuousAt (x := (s₀, p₀))) hmem_ev] with sp hsp
      have hsp' : ∀ x, sp.2.val x ≠ 0 → x ∈ Box n M := hsp
      dsimp only [g]
      rw [dif_pos hsp']
      exact hF_eq M sp.1 sp.2 hsp'
    exact hcomp.congr hev.symm
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨dirac n t 0, ⟨⟨⟨F, hF_cont⟩, ?_, ?_⟩⟩⟩
  · intro p
    obtain ⟨M, hM⟩ := pt_in_box p
    change F (0, p) = p
    rw [hF_eq M 0 p hM]
    exact boxHomotopy_le hs M 0 ⟨p, hM⟩ (by positivity)
  · intro p
    obtain ⟨M, hM⟩ := pt_in_box p
    change F (1, p) = dirac n t 0
    rw [hF_eq M 1 p hM]
    exact boxHomotopy_one hs M ⟨p, hM⟩

end TopEngine

/-! ## Part 2: Combinatorial Dismantling of Anti-Lexicographic Links -/

section Dismantling

variable {n t : ℕ}

def l1Norm (x : Lattice n) : ℕ :=
  ∑ i, (x i).natAbs

lemma l1Distance_zero_left (x : Lattice n) : l1Distance 0 x = l1Norm x := by
  unfold l1Distance l1Norm
  refine Finset.sum_congr rfl fun i _ => ?_
  change (0 - x i).natAbs = (x i).natAbs
  omega

lemma l1Distance_zero_right (x : Lattice n) : l1Distance x 0 = l1Norm x := by
  rw [l1Distance_comm, l1Distance_zero_left]

lemma natAbs_le_l1Norm (x : Lattice n) (i : Fin n) : (x i).natAbs ≤ l1Norm x := by
  unfold l1Norm
  exact Finset.single_le_sum (f := fun j => (x j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

lemma pair_le_l1Norm (x : Lattice n) {i j : Fin n} (hij : i ≠ j) :
    (x i).natAbs + (x j).natAbs ≤ l1Norm x := by
  unfold l1Norm
  have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  calc (x i).natAbs + (x j).natAbs = ∑ k ∈ ({i, j} : Finset (Fin n)), (x k).natAbs :=
        (Finset.sum_pair (f := fun k => (x k).natAbs) hij).symm
    _ ≤ ∑ k : Fin n, (x k).natAbs := Finset.sum_le_sum_of_subset hsub

lemma sum_sub_l1Norm_erase (x : Lattice n) (s : Fin n) :
    (x s).natAbs + ∑ j ∈ Finset.univ.erase s, (x j).natAbs = l1Norm x :=
  Finset.add_sum_erase Finset.univ (fun j => (x j).natAbs) (Finset.mem_univ s)

/-- Anti-lexicographic positivity: the largest nonzero coordinate is strictly positive. -/
def antiLexPos (x : Lattice n) : Prop :=
  ∃ i : Fin n, 0 < x i ∧ ∀ j : Fin n, i < j → x j = 0

/-- Strict anti-lexicographic order on `Lattice n`. -/
def antiLex (x y : Lattice n) : Prop :=
  antiLexPos (fun i => y i - x i)

lemma antiLexPos_last_nonneg (x : Lattice n) (hx : antiLexPos x) (hn : 0 < n) :
    0 ≤ x ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
  obtain ⟨i, hi, hhi⟩ := hx
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  change 0 ≤ x last
  by_cases hil : i = last
  · subst hil; exact hi.le
  · have hlt : i < last := lt_of_le_of_ne (by show i.1 ≤ n - 1; omega) hil
    rw [hhi last hlt]

lemma antiLexPos_of_hi_zero {x : Lattice n} (hx : antiLexPos x) {k : Fin n}
    (hk : ∀ j : Fin n, k < j → x j = 0) : 0 ≤ x k := by
  obtain ⟨i, hi, hhi⟩ := hx
  rcases lt_trichotomy i k with hlt | rfl | hgt
  · rw [hhi k hlt]
  · omega
  · exfalso; have := hk i hgt; omega

lemma antiLex_irrefl (x : Lattice n) : ¬ antiLex x x := by
  rintro ⟨i, hi, -⟩
  simp at hi

lemma antiLex_asymm {x y : Lattice n} (hxy : antiLex x y) : ¬ antiLex y x := by
  rintro hyx
  obtain ⟨i, hi, hhi⟩ := hxy
  obtain ⟨j, hj, hhj⟩ := hyx
  dsimp only at hi hhi hj hhj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have := hhi j hlt; omega
  · omega
  · have := hhj i hgt; omega

lemma antiLex_trans {x y z : Lattice n} (hxy : antiLex x y) (hyz : antiLex y z) :
    antiLex x z := by
  obtain ⟨i, hi, hhi⟩ := hxy
  obtain ⟨j, hj, hhj⟩ := hyz
  dsimp only at hi hhi hj hhj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · refine ⟨j, ?_, fun k hk => ?_⟩
    · dsimp only; have := hhi j hlt; omega
    · dsimp only; have h1 := hhi k (hlt.trans hk); have h2 := hhj k hk; omega
  · refine ⟨i, by dsimp only; omega, fun k hk => ?_⟩
    dsimp only; have h1 := hhi k hk; have h2 := hhj k hk; omega
  · refine ⟨i, ?_, fun k hk => ?_⟩
    · dsimp only; have := hhj i hgt; omega
    · dsimp only; have h1 := hhi k hk; have h2 := hhj k (hgt.trans hk); omega

lemma antiLex_trichotomous (x y : Lattice n) : antiLex x y ∨ x = y ∨ antiLex y x := by
  classical
  by_cases hxy : x = y
  · exact Or.inr (Or.inl hxy)
  · have hne : (Finset.univ.filter fun i : Fin n => x i ≠ y i).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hxy
      funext i
      by_contra h
      have : i ∈ Finset.univ.filter fun i : Fin n => x i ≠ y i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
      rw [hempty] at this
      exact Finset.notMem_empty i this
    let S := Finset.univ.filter fun i : Fin n => x i ≠ y i
    let m := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    have hm_ne : x m ≠ y m := (Finset.mem_filter.mp hm_mem).2
    have hgt_eq : ∀ j : Fin n, m < j → x j = y j := by
      intro j hj
      by_contra hne'
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne'⟩
      have hle : j ≤ m := Finset.le_max' S j hjS
      exact not_lt_of_ge hle hj
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · left
      exact ⟨m, by dsimp only; omega, fun j hj => by dsimp only; have := hgt_eq j hj; omega⟩
    · right; right
      exact ⟨m, by dsimp only; omega, fun j hj => by dsimp only; have := hgt_eq j hj; omega⟩

/-- One step toward `0` on a single integer coordinate. -/
def shrink1 (a : ℤ) : ℤ :=
  if 0 < a then a - 1 else if a < 0 then a + 1 else 0

@[simp] lemma shrink1_zero : shrink1 0 = 0 := rfl

lemma shrink1_natAbs (a : ℤ) : (shrink1 a).natAbs = a.natAbs - 1 := by
  unfold shrink1; split_ifs <;> omega

lemma shrink1_natAbs_le (a : ℤ) : (shrink1 a).natAbs ≤ a.natAbs := by
  rw [shrink1_natAbs]; omega

lemma shrink1_mem_Icc {a : ℤ} {l u : ℕ} (hl : -(l : ℤ) ≤ a) (hu : a ≤ (u : ℤ)) :
    -(l : ℤ) ≤ shrink1 a ∧ shrink1 a ≤ (u : ℤ) := by
  unfold shrink1; split_ifs <;> omega

lemma shrink1_pos_of_two_le {a : ℤ} (h : 2 ≤ a) : 0 < shrink1 a := by
  unfold shrink1; split_ifs <;> omega

/-- Coordinate shrinking map `λ[x; S]`. -/
def lam (x : Lattice n) (S : Finset (Fin n)) : Lattice n :=
  fun j => if j ∈ S then shrink1 (x j) else x j

lemma lam_natAbs_le (x : Lattice n) (S : Finset (Fin n)) (j : Fin n) :
    (lam x S j).natAbs ≤ (x j).natAbs := by
  unfold lam
  split_ifs
  · exact shrink1_natAbs_le _
  · exact le_refl _

lemma lam_natAbs_mem (x : Lattice n) (S : Finset (Fin n)) {j : Fin n} (hj : j ∈ S) :
    (lam x S j).natAbs = (x j).natAbs - 1 := by
  unfold lam; rw [if_pos hj, shrink1_natAbs]

lemma lam_apply_not_mem (x : Lattice n) (S : Finset (Fin n)) {j : Fin n} (hj : j ∉ S) :
    lam x S j = x j := by
  unfold lam; rw [if_neg hj]

lemma l1Norm_lam_le (x : Lattice n) (S : Finset (Fin n)) :
    l1Norm (lam x S) ≤ l1Norm x :=
  Finset.sum_le_sum fun j _ => lam_natAbs_le x S j

lemma l1Distance_self_lam (x : Lattice n) (S : Finset (Fin n)) (hS : ∀ i ∈ S, x i ≠ 0) :
    l1Distance x (lam x S) = S.card := by
  unfold l1Distance
  have h1 : ∀ i : Fin n, (x i - lam x S i).natAbs = if i ∈ S then 1 else 0 := by
    intro i
    unfold lam
    split_ifs with hi
    · have hx := hS i hi
      unfold shrink1; split_ifs <;> omega
    · omega
  simp_rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]

lemma antiLexPos_lam {x : Lattice n} {S : Finset (Fin n)} (hx : antiLexPos x)
    (hrule : ∀ i : Fin n, (0 < x i ∧ ∀ j : Fin n, i < j → x j = 0) → i ∉ S ∨ 2 ≤ x i) :
    antiLexPos (lam x S) := by
  obtain ⟨i, hi, hhi⟩ := hx
  refine ⟨i, ?_, fun j hj => ?_⟩
  · rcases hrule i ⟨hi, hhi⟩ with hnot | h2
    · rw [lam_apply_not_mem x S hnot]; exact hi
    · unfold lam
      split_ifs
      · exact shrink1_pos_of_two_le h2
      · exact hi
  · unfold lam
    rw [hhi j hj]
    split_ifs <;> rfl

/-- Coordinate `i` strictly moves closer to `z` when shrinking `x i` toward `0`. -/
def isCloser (x z : Lattice n) (i : Fin n) : Prop :=
  (z i).natAbs < (x i).natAbs ∨ ((x i).natAbs ≤ (z i).natAbs ∧ x i * z i < 0)

instance (x z : Lattice n) (i : Fin n) : Decidable (isCloser x z i) := by
  unfold isCloser; infer_instance

lemma shrink1_dist_step (a b : ℤ) :
    (b - shrink1 a).natAbs ≤ (b - a).natAbs + 1 := by
  unfold shrink1; split_ifs <;> omega

lemma shrink1_dist_dec (a b : ℤ) (ha : a ≠ 0)
    (h : b.natAbs < a.natAbs ∨ (a.natAbs ≤ b.natAbs ∧ a * b < 0)) :
    (b - shrink1 a).natAbs + 1 = (b - a).natAbs := by
  unfold shrink1
  rcases h with hlt | ⟨hle, hneg⟩
  · split_ifs <;> omega
  · have hcases : (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) := by
      rcases lt_trichotomy a 0 with ha' | rfl | ha'
      · right; exact ⟨ha', by nlinarith⟩
      · exact absurd rfl ha
      · left; exact ⟨ha', by nlinarith⟩
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> omega

lemma shrink1_dist_not_dec (a b : ℤ) (ha : a ≠ 0)
    (h : ¬ (b.natAbs < a.natAbs ∨ (a.natAbs ≤ b.natAbs ∧ a * b < 0))) :
    a.natAbs ≤ b.natAbs ∧ 0 < a * b ∧ (b - shrink1 a).natAbs = b.natAbs - a.natAbs + 1 := by
  push Not at h
  have hle : a.natAbs ≤ b.natAbs := h.1
  have hnonneg : 0 ≤ a * b := h.2 hle
  have hpos : 0 < a * b := by
    have hb0 : b ≠ 0 := by omega
    have hmul : a * b ≠ 0 := mul_ne_zero ha hb0
    omega
  have hcases : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) := by
    rcases lt_trichotomy a 0 with ha' | rfl | ha'
    · right; exact ⟨ha', by nlinarith⟩
    · exact absurd rfl ha
    · left; exact ⟨ha', by nlinarith⟩
  refine ⟨hle, hpos, ?_⟩
  unfold shrink1
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> omega

lemma same_of_not_closer_eq {a b : ℤ} (ha : a ≠ 0)
    (h : ¬ (b.natAbs < a.natAbs ∨ (a.natAbs ≤ b.natAbs ∧ a * b < 0)))
    (heq : b.natAbs = a.natAbs) : b = a := by
  have ⟨_, hpos, _⟩ := shrink1_dist_not_dec a b ha h
  rcases lt_trichotomy a 0 with ha' | rfl | ha'
  · have hb' : b < 0 := by nlinarith
    omega
  · exact absurd rfl ha
  · have hb' : 0 < b := by nlinarith
    omega

/-- Master distance-change inequality replacing Lemmas 3.2, 3.4, 3.7, and 3.10 simultaneously. -/
lemma l1Distance_lam_master (x z : Lattice n) (S : Finset (Fin n)) (hS : ∀ i ∈ S, x i ≠ 0) :
    l1Distance z (lam x S) + (S.filter (isCloser x z)).card ≤
      l1Distance z x + (S.filter (fun i => ¬ isCloser x z i)).card := by
  classical
  let Sd := S.filter (isCloser x z)
  let Si := S.filter (fun i => ¬ isCloser x z i)
  have hpart : ∀ i : Fin n,
      (z i - lam x S i).natAbs + (if i ∈ Sd then 1 else 0) ≤
        (z i - x i).natAbs + (if i ∈ Si then 1 else 0) := by
    intro i
    by_cases hiS : i ∈ S
    · by_cases hc : isCloser x z i
      · have h1 : i ∈ Sd := Finset.mem_filter.mpr ⟨hiS, hc⟩
        have h2 : i ∉ Si := fun h => (Finset.mem_filter.mp h).2 hc
        rw [if_pos h1, if_neg h2, add_zero]
        unfold lam; rw [if_pos hiS]
        exact (shrink1_dist_dec (x i) (z i) (hS i hiS) hc).le
      · have h1 : i ∉ Sd := fun h => hc (Finset.mem_filter.mp h).2
        have h2 : i ∈ Si := Finset.mem_filter.mpr ⟨hiS, hc⟩
        rw [if_neg h1, if_pos h2, add_zero]
        unfold lam; rw [if_pos hiS]
        exact shrink1_dist_step (x i) (z i)
    · have h1 : i ∉ Sd := fun h => hiS (Finset.mem_filter.mp h).1
      have h2 : i ∉ Si := fun h => hiS (Finset.mem_filter.mp h).1
      rw [if_neg h1, if_neg h2, add_zero, add_zero, lam_apply_not_mem x S hiS]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpart i
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Nat.cast_id] at hsum
  exact hsum

lemma sum_split_compl (S : Finset (Fin n)) (f : Fin n → ℕ) :
    ∑ i : Fin n, f i = (∑ i ∈ S, f i) + ∑ i ∈ Finset.univ \ S, f i := by
  have hd : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
  have hu : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  rw [← Finset.sum_union hd, hu]

lemma l1Distance_lam_singleton_closer (x z : Lattice n) (s : Fin n) (hx : x s ≠ 0)
    (hc : isCloser x z s) : l1Distance z (lam x {s}) + 1 ≤ l1Distance z x := by
  have hmast := l1Distance_lam_master x z {s} (by simpa using hx)
  have h1 : ({s} : Finset (Fin n)).filter (isCloser x z) = {s} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨And.left, fun h => ⟨h, h ▸ hc⟩⟩
  have h2 : ({s} : Finset (Fin n)).filter (fun r => ¬ isCloser x z r) = ∅ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl; exact not_not.mpr hc
  rw [h1, h2] at hmast
  simp only [Finset.card_singleton, Finset.card_empty] at hmast
  omega

lemma card_filter_add_not {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (S.filter p).card + (S.filter (fun r => ¬ p r)).card = S.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn => hn h)]
  congr 1
  ext r
  by_cases hp : p r <;> simp [hp]

lemma l1Distance_lam_pair_closer (x z : Lattice n) {i j : Fin n} (hij : i ≠ j)
    (hi : x i ≠ 0) (hj : x j ≠ 0) (hc : isCloser x z i ∨ isCloser x z j) :
    l1Distance z (lam x {i, j}) ≤ l1Distance z x := by
  have hmast := l1Distance_lam_master x z {i, j} (by
    intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption)
  have htot := card_filter_add_not ({i, j} : Finset (Fin n)) (isCloser x z)
  have hcard2 : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair hij
  have hge1 : 1 ≤ (({i, j} : Finset (Fin n)).filter (isCloser x z)).card := by
    refine Finset.card_pos.mpr ?_
    rcases hc with hci | hcj
    · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., hci⟩⟩
    · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self ..), hcj⟩⟩
  omega

/-- Master bound when `S.filter (isCloser x z)` is a singleton `{p}`: unifies the
`(|z_p| < |x_p|)` and `(sgn = -1)` cases of Lemmas 3.8, 3.11, and 3.12! -/
lemma l1Distance_lam_single_closer (x z : Lattice n) (S : Finset (Fin n)) (hS : ∀ i ∈ S, x i ≠ 0)
    (p : Fin n) (hp : p ∈ S) (hpc : isCloser x z p)
    (hother : ∀ i ∈ S.erase p, ¬ isCloser x z i) :
    l1Distance z (lam x S) + (∑ i ∈ S.erase p, (x i).natAbs) + 1 ≤
      l1Norm z + (x p).natAbs + (S.erase p).card + ∑ i ∈ Finset.univ \ S, (x i).natAbs := by
  have hsum_split : ∀ f : Fin n → ℕ,
      ∑ i : Fin n, f i = f p + (∑ i ∈ S.erase p, f i) + ∑ i ∈ Finset.univ \ S, f i := by
    intro f
    rw [sum_split_compl S f, ← Finset.add_sum_erase S f hp]
  have h1 : (z p - lam x S p).natAbs + 1 ≤ (z p).natAbs + (x p).natAbs := by
    unfold lam; rw [if_pos hp]
    have hdec := shrink1_dist_dec (x p) (z p) (hS p hp) hpc
    omega
  have h2 : ∑ i ∈ S.erase p, ((z i - lam x S i).natAbs + (x i).natAbs) =
      (∑ i ∈ S.erase p, (z i).natAbs) + (S.erase p).card := by
    have hpt : ∀ i ∈ S.erase p, (z i - lam x S i).natAbs + (x i).natAbs = (z i).natAbs + 1 := by
      intro i hi
      have hiS : i ∈ S := Finset.mem_of_mem_erase hi
      have ⟨hle, _, heq⟩ := shrink1_dist_not_dec (x i) (z i) (hS i hiS) (hother i hi)
      unfold lam; rw [if_pos hiS, heq]
      omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.sum_add_distrib] at h2
  have h3 : ∑ i ∈ Finset.univ \ S, (z i - lam x S i).natAbs ≤
      (∑ i ∈ Finset.univ \ S, (z i).natAbs) + ∑ i ∈ Finset.univ \ S, (x i).natAbs := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
    rw [lam_apply_not_mem x S hiS]
    omega
  unfold l1Distance l1Norm
  rw [hsum_split (fun i => (z i - lam x S i).natAbs), hsum_split (fun i => (z i).natAbs)]
  omega

/-- Rectangular link `Γ(lo, hi) = {x ∈ ∏ [-lo_i, hi_i] | ‖x‖₁ ≤ t ∧ 0 ≺ x}`. -/
def GammaBox (n t : ℕ) (lo hi : Fin n → ℕ) : Set (Lattice n) :=
  {x | l1Norm x ≤ t ∧ antiLexPos x ∧ ∀ i, -(lo i : ℤ) ≤ x i ∧ x i ≤ (hi i : ℤ)}

lemma gammaBox_finite (lo hi : Fin n → ℕ) : (GammaBox n t lo hi).Finite := by
  let B : Finset (Lattice n) := Finset.Icc (fun i => -(lo i : ℤ)) (fun i => (hi i : ℤ))
  refine B.finite_toSet.subset fun x hx => ?_
  rw [Finset.mem_coe, Finset.mem_Icc]
  exact ⟨fun i => (hx.2.2 i).1, fun i => (hx.2.2 i).2⟩

lemma lam_mem_gammaBox {lo hi : Fin n → ℕ} {x : Lattice n} {S : Finset (Fin n)}
    (hx : x ∈ GammaBox n t lo hi) (hpos : antiLexPos (lam x S)) :
    lam x S ∈ GammaBox n t lo hi := by
  refine ⟨(l1Norm_lam_le x S).trans hx.1, hpos, fun i => ?_⟩
  unfold lam
  split_ifs
  · exact shrink1_mem_Icc (hx.2.2 i).1 (hx.2.2 i).2
  · exact hx.2.2 i

/-- Standard basis vector `e_i` in `Lattice n`. -/
def basisVec (i : Fin n) : Lattice n :=
  fun j => if j = i then 1 else 0

lemma basisVec_l1Norm (i : Fin n) : l1Norm (basisVec i) = 1 := by
  unfold l1Norm basisVec
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma basisVec_antiLexPos (i : Fin n) : antiLexPos (basisVec i) :=
  ⟨i, by simp [basisVec], fun j hj => by simp [basisVec, ne_of_gt hj]⟩

lemma basisVec_mem_gammaBox {lo hi : Fin n → ℕ} (ht : 1 ≤ t) (i : Fin n) (hhi : 1 ≤ hi i) :
    basisVec i ∈ GammaBox n t lo hi := by
  refine ⟨by rw [basisVec_l1Norm]; exact ht, basisVec_antiLexPos i, fun j => ?_⟩
  unfold basisVec
  split_ifs with hji
  · subst hji; omega
  · omega

/-- **Lemma 3.3**: Dismantle `GammaBox n t lo hi` down to `{|x i| ≤ t / 2}`. -/
lemma dismantle_coord_le_half (lo hi : Fin n → ℕ) (ht : 2 ≤ t) :
    Nonempty (SDR n t (GammaBox n t lo hi)
      {x ∈ GammaBox n t lo hi | ∀ i, (x i).natAbs ≤ t / 2}) := by
  let S (M : ℕ) : Set (Lattice n) := {x ∈ GammaBox n t lo hi | ∀ i, (x i).natAbs ≤ M}
  have hstep : ∀ M : ℕ, t / 2 ≤ M → Nonempty (SDR n t (S (M + 1)) (S M)) := by
    intro M hM
    refine nonempty_sdr_dom_batch (fun x hx => ⟨hx.1, fun i => (hx.2 i).trans (Nat.le_succ M)⟩)
      ((gammaBox_finite lo hi).subset fun x hx => hx.1.1) ?_
    intro a ha
    have ha_gt : ∃ s : Fin n, M < (a s).natAbs := by
      by_contra h; push Not at h; exact ha.2 ⟨ha.1.1, h⟩
    obtain ⟨s, hs_gt⟩ := ha_gt
    have hs_eq : (a s).natAbs = M + 1 := by have := ha.1.2 s; omega
    have has_ne : a s ≠ 0 := by omega
    let b : Lattice n := lam a {s}
    have hb_pos : antiLexPos b := antiLexPos_lam ha.1.1.2.1 fun i ⟨hi, _⟩ => by
      by_cases his : i = s
      · right; subst his; omega
      · left; simpa using his
    have hb_box : b ∈ GammaBox n t lo hi := lam_mem_gammaBox ha.1.1 hb_pos
    have hb_mem : b ∈ S M := by
      refine ⟨hb_box, fun j => ?_⟩
      dsimp only [b]
      by_cases hjs : j = s
      · subst hjs; rw [lam_natAbs_mem a {j} (Finset.mem_singleton_self _)]; omega
      · rw [lam_apply_not_mem a {s} (by simpa using hjs)]
        have hpair := pair_le_l1Norm a hjs
        have hnorm := ha.1.1.1
        omega
    refine ⟨b, hb_mem, fun z hz haz => ?_⟩
    rw [l1Distance_comm] at haz ⊢
    by_cases hc : isCloser a z s
    · have := l1Distance_lam_singleton_closer a z s has_ne hc
      dsimp only [b]; omega
    · have hzeq : z s = a s := same_of_not_closer_eq has_ne hc (by
        have := (shrink1_dist_not_dec (a s) (z s) has_ne hc).1
        have := hz.2 s
        omega)
      have hrest_a : ∑ j ∈ Finset.univ.erase s, (a j).natAbs ≤ t - (M + 1) := by
        have := sum_sub_l1Norm_erase a s; have := ha.1.1.1; omega
      have hrest_z : ∑ j ∈ Finset.univ.erase s, (z j).natAbs ≤ t - (M + 1) := by
        have := sum_sub_l1Norm_erase z s; have := hz.1.1; omega
      have hdist : l1Distance z b ≤ 1 + (∑ j ∈ Finset.univ.erase s, (z j).natAbs) +
          ∑ j ∈ Finset.univ.erase s, (a j).natAbs := by
        unfold l1Distance
        rw [← Finset.add_sum_erase Finset.univ (fun j => (z j - b j).natAbs) (Finset.mem_univ s)]
        have hself : (z s - b s).natAbs = 1 := by
          rw [hzeq]; unfold b lam; rw [if_pos (Finset.mem_singleton_self _)]
          unfold shrink1; split_ifs <;> omega
        have hoth : ∑ j ∈ Finset.univ.erase s, (z j - b j).natAbs ≤
            (∑ j ∈ Finset.univ.erase s, (z j).natAbs) + ∑ j ∈ Finset.univ.erase s, (a j).natAbs := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j hj => ?_
          have hjs : j ≠ s := (Finset.mem_erase.mp hj).1
          dsimp only [b]; rw [lam_apply_not_mem a {s} (by simpa using hjs)]
          omega
        omega
      omega
  have hchain : ∀ k : ℕ, Nonempty (SDR n t (S (t / 2 + k)) (S (t / 2))) := by
    intro k
    induction k with
    | zero => simpa using (⟨SDR.refl (S (t / 2))⟩ : Nonempty (SDR n t (S (t / 2)) (S (t / 2))))
    | succ k ih =>
      obtain ⟨h1⟩ := hstep (t / 2 + k) (Nat.le_add_right _ _)
      obtain ⟨h2⟩ := ih
      have hVU : S (t / 2 + k) ⊆ S (t / 2 + k + 1) := fun x hx => ⟨hx.1, fun i => (hx.2 i).trans (Nat.le_succ _)⟩
      have hWV : S (t / 2) ⊆ S (t / 2 + k) := fun x hx => ⟨hx.1, fun i => (hx.2 i).trans (Nat.le_add_right _ _)⟩
      exact ⟨SDR.trans hVU hWV h1 h2⟩
  have htop : S (t / 2 + (t - t / 2)) = GammaBox n t lo hi := by
    ext x
    simp only [S, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hx i
    have := natAbs_le_l1Norm x i
    have := hx.1
    omega
  simpa [htop] using hchain (t - t / 2)

/-- **Lemma 3.5**: Dismantle `{|x i| ≤ t / 2}` down to `{|x i| ≤ t / 2 ∧ ∀ i ≠ j, |x i| + |x j| ≤ (t + 1) / 2}`. -/
lemma dismantle_pair_le_ceil_half (lo hi : Fin n → ℕ) (ht : 4 ≤ t) :
    Nonempty (SDR n t
      {x ∈ GammaBox n t lo hi | ∀ i, (x i).natAbs ≤ t / 2}
      {x ∈ GammaBox n t lo hi | (∀ i, (x i).natAbs ≤ t / 2) ∧
        ∀ i j : Fin n, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2}) := by
  let Base : Set (Lattice n) := {x ∈ GammaBox n t lo hi | ∀ i, (x i).natAbs ≤ t / 2}
  let P (k : ℕ) : Set (Lattice n) :=
    {x ∈ Base | ∀ i j : Fin n, i < j → i.1 * n + j.1 < k → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2}
  have hpair_step : ∀ k : ℕ, k < n * n → Nonempty (SDR n t (P k) (P (k + 1))) := by
    intro k hk
    by_cases hvalid : k / n < k % n
    · have hi_lt : k / n < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hj_lt : k % n < n := Nat.mod_lt k (by nlinarith)
      let i : Fin n := ⟨k / n, hi_lt⟩
      let j : Fin n := ⟨k % n, hj_lt⟩
      have hij : i < j := hvalid
      have hij_ne : i ≠ j := ne_of_lt hij
      have hk_eq : i.1 * n + j.1 = k := by
        change (k / n) * n + k % n = k
        rw [mul_comm]; exact Nat.div_add_mod k n
      let Q (S : ℕ) : Set (Lattice n) := {x ∈ P k | (x i).natAbs + (x j).natAbs ≤ S}
      have hQstep : ∀ S : ℕ, (t + 1) / 2 ≤ S → Nonempty (SDR n t (Q (S + 1)) (Q S)) := by
        intro S hS
        refine nonempty_sdr_dom_batch (fun x hx => ⟨hx.1, hx.2.trans (Nat.le_succ S)⟩)
          ((gammaBox_finite lo hi).subset fun x hx => hx.1.1.1.1) ?_
        intro a ha
        have ha_eq : (a i).natAbs + (a j).natAbs = S + 1 := by
          by_contra hne
          apply ha.2
          refine ⟨ha.1.1, by have := ha.1.2; omega⟩
        have hai_le : (a i).natAbs ≤ t / 2 := ha.1.1.1.2 i
        have haj_le : (a j).natAbs ≤ t / 2 := ha.1.1.1.2 j
        have hai_ne : a i ≠ 0 := by omega
        have haj_ne : a j ≠ 0 := by omega
        by_cases hcase1 : 2 ≤ a j ∨ ∃ r : Fin n, j < r ∧ 0 < a r
        · -- Case (i): dominate by `lam a {i, j}`
          let b : Lattice n := lam a {i, j}
          have hb_pos : antiLexPos b := antiLexPos_lam ha.1.1.1.1.2.1 fun r ⟨hr, hhr⟩ => by
            rcases hcase1 with h2 | ⟨r', hr', har'⟩
            · by_cases hrj : r = j
              · right; subst hrj; exact h2
              · left
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                refine ⟨fun e => ?_, hrj⟩
                subst e
                have := hhr j hij
                omega
            · left
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              constructor
              · intro e; subst e; have := hhr r' (hij.trans hr'); omega
              · intro e; subst e; have := hhr r' hr'; omega
          have hb_mem : b ∈ Q S := by
            refine ⟨⟨⟨lam_mem_gammaBox ha.1.1.1.1 hb_pos,
              fun r => (lam_natAbs_le a {i, j} r).trans (ha.1.1.1.2 r)⟩,
              fun u v huv huvk => (Nat.add_le_add (lam_natAbs_le _ _ u) (lam_natAbs_le _ _ v)).trans
                (ha.1.1.2 u v huv huvk)⟩, ?_⟩
            dsimp only [b]
            rw [lam_natAbs_mem a {i, j} (Finset.mem_insert_self ..),
              lam_natAbs_mem a {i, j} (Finset.mem_insert_of_mem (Finset.mem_singleton_self ..))]
            omega
          refine ⟨b, hb_mem, fun z hz haz => ?_⟩
          rw [l1Distance_comm] at haz ⊢
          by_cases hc : isCloser a z i ∨ isCloser a z j
          · have := l1Distance_lam_pair_closer a z hij_ne hai_ne haj_ne hc
            dsimp only [b]; omega
          · push Not at hc
            have hzi_ge := (shrink1_dist_not_dec (a i) (z i) hai_ne hc.1).1
            have hzj_ge := (shrink1_dist_not_dec (a j) (z j) haj_ne hc.2).1
            have hz_sum := hz.2
            have hzi_eq : z i = a i := same_of_not_closer_eq hai_ne hc.1 (by omega)
            have hzj_eq : z j = a j := same_of_not_closer_eq haj_ne hc.2 (by omega)
            let U : Finset (Fin n) := Finset.univ \ {i, j}
            have hsplit : ∀ f : Fin n → ℕ, ∑ r : Fin n, f r = f i + f j + ∑ r ∈ U, f r := fun f => by
              rw [sum_split_compl ({i, j} : Finset (Fin n)) f, Finset.sum_pair hij_ne]
            have hUa : ∑ r ∈ U, (a r).natAbs ≤ t - (S + 1) := by
              have := hsplit (fun r => (a r).natAbs)
              have : l1Norm a ≤ t := ha.1.1.1.1.1
              unfold l1Norm at this; omega
            have hUz : ∑ r ∈ U, (z r).natAbs ≤ t - (S + 1) := by
              have := hsplit (fun r => (z r).natAbs)
              have : l1Norm z ≤ t := hz.1.1.1.1
              unfold l1Norm at this; omega
            have hdist : l1Distance z b ≤ 2 + (∑ r ∈ U, (z r).natAbs) + ∑ r ∈ U, (a r).natAbs := by
              unfold l1Distance
              rw [hsplit (fun r => (z r - b r).natAbs)]
              have hdi : (z i - b i).natAbs = 1 := by
                rw [hzi_eq]; unfold b lam; rw [if_pos (Finset.mem_insert_self ..)]
                unfold shrink1; split_ifs <;> omega
              have hdj : (z j - b j).natAbs = 1 := by
                rw [hzj_eq]; unfold b lam
                rw [if_pos (Finset.mem_insert_of_mem (Finset.mem_singleton_self ..))]
                unfold shrink1; split_ifs <;> omega
              have hdu : ∑ r ∈ U, (z r - b r).natAbs ≤ (∑ r ∈ U, (z r).natAbs) + ∑ r ∈ U, (a r).natAbs := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_le_sum fun r hr => ?_
                have hrnot : r ∉ ({i, j} : Finset (Fin n)) := (Finset.mem_sdiff.mp hr).2
                dsimp only [b]; rw [lam_apply_not_mem a {i, j} hrnot]
                omega
              omega
            omega
        · -- Case (ii): `a j < 2 ∧ ∀ r > j, a r ≤ 0` -> `a j = 1`, `t` even, `|a i| = t/2`, `a r = 0` for `r ∉ {i, j}`
          push Not at hcase1
          have hhi_zero : ∀ r : Fin n, j < r → a r = 0 := by
            intro r hr
            obtain ⟨m, hm, hhm⟩ := ha.1.1.1.1.2.1
            have hmj : ¬ j < m := fun h => by have := hcase1.2 m h; omega
            have hmr : m < r := lt_of_le_of_lt (not_lt.mp hmj) hr
            exact hhm r hmr
          have haj_eq1 : a j = 1 := by
            have := antiLexPos_of_hi_zero ha.1.1.1.1.2.1 hhi_zero
            omega
          have hai_half : (a i).natAbs = t / 2 ∧ t % 2 = 0 ∧ S = t / 2 := by omega
          have hother_zero : ∀ r : Fin n, r ≠ i → r ≠ j → a r = 0 := by
            intro r hri hrj
            rcases lt_or_gt_of_ne hrj with hr_lt | hr_gt
            · rcases lt_or_gt_of_ne hri with hri_lt | hri_gt
              · have hkey : r.1 * n + i.1 < k := by
                  rw [← hk_eq]
                  have h1 : r.1 + 1 ≤ i.1 := hri_lt
                  have h2 : (r.1 + 1) * n ≤ i.1 * n := Nat.mul_le_mul_right n h1
                  have h3 : i.1 < n := i.2
                  have h4 : (r.1 + 1) * n = r.1 * n + n := by ring
                  omega
                have hbd := ha.1.1.2 r i hri_lt hkey
                omega
              · have hkey : i.1 * n + r.1 < k := by
                  rw [← hk_eq]
                  have h1 : r.1 < j.1 := hr_lt
                  omega
                have hbd := ha.1.1.2 i r hri_gt hkey
                omega
            · exact hhi_zero r hr_gt
          let b : Lattice n := lam a {i}
          have hb_pos : antiLexPos b := antiLexPos_lam ha.1.1.1.1.2.1 fun r ⟨hr, hhr⟩ => by
            left
            simp only [Finset.mem_singleton]
            intro e; subst e
            have := hhr j hij
            omega
          have hb_mem : b ∈ Q S := by
            refine ⟨⟨⟨lam_mem_gammaBox ha.1.1.1.1 hb_pos,
              fun r => (lam_natAbs_le a {i} r).trans (ha.1.1.1.2 r)⟩,
              fun u v huv huvk => (Nat.add_le_add (lam_natAbs_le _ _ u) (lam_natAbs_le _ _ v)).trans
                (ha.1.1.2 u v huv huvk)⟩, ?_⟩
            dsimp only [b]
            rw [lam_natAbs_mem a {i} (Finset.mem_singleton_self _),
              lam_apply_not_mem a {i} (by simpa using hij_ne.symm)]
            omega
          refine ⟨b, hb_mem, fun z hz haz => ?_⟩
          rw [l1Distance_comm] at haz ⊢
          by_cases hci : isCloser a z i
          · have := l1Distance_lam_singleton_closer a z i hai_ne hci
            dsimp only [b]; omega
          · have hzi_eq : z i = a i := same_of_not_closer_eq hai_ne hci (by
              have := (shrink1_dist_not_dec (a i) (z i) hai_ne hci).1
              have := hz.1.1.2 i
              omega)
            have hrest_z : ∑ r ∈ Finset.univ.erase i, (z r).natAbs ≤ t / 2 := by
              have := sum_sub_l1Norm_erase z i; have := hz.1.1.1.1; omega
            have hrest_a : ∑ r ∈ Finset.univ.erase i, (a r).natAbs = 1 := by
              rw [Finset.sum_eq_single j]
              · omega
              · intro r hr hrj
                have hri : r ≠ i := (Finset.mem_erase.mp hr).1
                rw [hother_zero r hri hrj]; rfl
              · intro hj'; exact absurd (Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩) hj'
            have hdist : l1Distance z b ≤ 1 + (∑ r ∈ Finset.univ.erase i, (z r).natAbs) +
                ∑ r ∈ Finset.univ.erase i, (a r).natAbs := by
              unfold l1Distance
              rw [← Finset.add_sum_erase Finset.univ (fun r => (z r - b r).natAbs) (Finset.mem_univ i)]
              have hself : (z i - b i).natAbs = 1 := by
                rw [hzi_eq]; unfold b lam; rw [if_pos (Finset.mem_singleton_self _)]
                unfold shrink1; split_ifs <;> omega
              have hoth : ∑ r ∈ Finset.univ.erase i, (z r - b r).natAbs ≤
                  (∑ r ∈ Finset.univ.erase i, (z r).natAbs) + ∑ r ∈ Finset.univ.erase i, (a r).natAbs := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_le_sum fun r hr => ?_
                have hri : r ≠ i := (Finset.mem_erase.mp hr).1
                dsimp only [b]; rw [lam_apply_not_mem a {i} (by simpa using hri)]
                omega
              omega
            omega
      have hQchain : ∀ m : ℕ, Nonempty (SDR n t (Q ((t + 1) / 2 + m)) (Q ((t + 1) / 2))) := by
        intro m
        induction m with
        | zero => simpa using (⟨SDR.refl (Q ((t + 1) / 2))⟩ : Nonempty (SDR n t (Q ((t + 1) / 2)) (Q ((t + 1) / 2))))
        | succ m ih =>
          obtain ⟨h1⟩ := hQstep ((t + 1) / 2 + m) (Nat.le_add_right _ _)
          obtain ⟨h2⟩ := ih
          have hVU : Q ((t + 1) / 2 + m) ⊆ Q ((t + 1) / 2 + m + 1) := fun x hx => ⟨hx.1, hx.2.trans (Nat.le_succ _)⟩
          have hWV : Q ((t + 1) / 2) ⊆ Q ((t + 1) / 2 + m) := fun x hx => ⟨hx.1, hx.2.trans (Nat.le_add_right _ _)⟩
          exact ⟨SDR.trans hVU hWV h1 h2⟩
      have hQtop : Q ((t + 1) / 2 + (t - (t + 1) / 2)) = P k := by
        ext x
        simp only [Q, Set.mem_ofPred_eq, and_iff_left_iff_imp]
        intro hx
        have := pair_le_l1Norm x hij_ne
        have := hx.1.1.1
        omega
      have hQbot : Q ((t + 1) / 2) = P (k + 1) := by
        ext x
        simp only [Q, P, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hxB, hlt⟩, hcur⟩
          refine ⟨hxB, fun u v huv huvk => ?_⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp huvk) with h1 | h2
          · exact hlt u v huv h1
          · have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 u
            have hu : u = i := Fin.ext (by
              have hv : v.1 < n := v.2
              have : (u.1 * n + v.1) / n = u.1 := by
                rw [mul_comm u.1 n, Nat.mul_add_div hn0, Nat.div_eq_of_lt hv, add_zero]
              rw [h2] at this; exact this.symm)
            have hv : v = j := Fin.ext (by
              have hv' : v.1 < n := v.2
              have : (u.1 * n + v.1) % n = v.1 := by
                rw [mul_comm u.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt hv']
              rw [h2] at this; exact this.symm)
            subst hu; subst hv; exact hcur
        · rintro ⟨hxB, hall⟩
          exact ⟨⟨hxB, fun u v huv huvk => hall u v huv (Nat.lt_succ_of_lt huvk)⟩,
            hall i j hij (by rw [hk_eq]; exact Nat.lt_succ_self k)⟩
      have hres := hQchain (t - (t + 1) / 2)
      rwa [hQtop, hQbot] at hres
    · have heq : P k = P (k + 1) := by
        ext x
        simp only [P, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hxB, hlt⟩
          refine ⟨hxB, fun u v huv huvk => ?_⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp huvk) with h1 | h2
          · exact hlt u v huv h1
          · exfalso
            have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 u)
            have hu_eq : k / n = u.1 := by
              rw [← h2, mul_comm u.1 n, Nat.mul_add_div hn0, Nat.div_eq_of_lt v.2, add_zero]
            have hv_eq : k % n = v.1 := by
              rw [← h2, mul_comm u.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]
            exact hvalid (by rw [hu_eq, hv_eq]; exact huv)
        · rintro ⟨hxB, hall⟩
          exact ⟨hxB, fun u v huv huvk => hall u v huv (Nat.lt_succ_of_lt huvk)⟩
      rw [heq]
      exact ⟨SDR.refl _⟩
  have hPchain : ∀ k : ℕ, k ≤ n * n → Nonempty (SDR n t (P 0) (P k)) := by
    intro k hk
    induction k with
    | zero => exact ⟨SDR.refl (P 0)⟩
    | succ k ih =>
      obtain ⟨h1⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨h2⟩ := hpair_step k hk
      have hVU : P k ⊆ P 0 := fun x hx => ⟨hx.1, fun _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
      have hWV : P (k + 1) ⊆ P k := fun x hx => ⟨hx.1, fun u v huv hlt => hx.2 u v huv (Nat.lt_succ_of_lt hlt)⟩
      exact ⟨SDR.trans hVU hWV h1 h2⟩
  have hP0 : P 0 = Base := by
    ext x; simp [P]
  have hPtop : P (n * n) = {x ∈ GammaBox n t lo hi | (∀ i, (x i).natAbs ≤ t / 2) ∧
      ∀ i j : Fin n, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2} := by
    ext x
    simp only [P, Base, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hxG, hx1⟩, hx2⟩
      refine ⟨hxG, hx1, fun i j hij => ?_⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine hx2 i j hlt ?_
        have h1 : i.1 + 1 ≤ n := i.2
        have h2 : j.1 < n := j.2
        nlinarith
      · rw [add_comm]
        refine hx2 j i hgt ?_
        have h1 : j.1 + 1 ≤ n := j.2
        have h2 : i.1 < n := i.2
        nlinarith
    · rintro ⟨hxG, hx1, hx2⟩
      exact ⟨⟨hxG, hx1⟩, fun i j hij _ => hx2 i j (ne_of_lt hij)⟩
  have hres := hPchain (n * n) (le_refl _)
  rwa [hP0, hPtop] at hres

lemma natAbs_sub_mod_two (a b : ℤ) : (a - b).natAbs % 2 = (a.natAbs + b.natAbs) % 2 := by
  omega

lemma sum_mod_two {α : Type*} (s : Finset α) (f g : α → ℕ)
    (h : ∀ i ∈ s, f i % 2 = g i % 2) : (∑ i ∈ s, f i) % 2 = (∑ i ∈ s, g i) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod,
      h a (Finset.mem_insert_self a s), ih fun i hi => h i (Finset.mem_insert_of_mem hi), ← Nat.add_mod]

/-- **Lemma 3.6**: Dismantle `{|x i| ≤ t/2 ∧ |x i| + |x j| ≤ (t+1)/2}` down to `{|x i| < t/2 ∧ |x i| + |x j| ≤ (t+1)/2}`.
Uses a clean parity proof for Step III. -/
lemma dismantle_coord_lt_half (lo hi : Fin n → ℕ) (ht : 4 ≤ t) :
    Nonempty (SDR n t
      {x ∈ GammaBox n t lo hi | (∀ i, (x i).natAbs ≤ t / 2) ∧
        ∀ i j : Fin n, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2}
      {x ∈ GammaBox n t lo hi | (∀ i, (x i).natAbs < t / 2) ∧
        ∀ i j : Fin n, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2}) := by
  let D0 : Set (Lattice n) :=
    {x ∈ GammaBox n t lo hi | (∀ i, (x i).natAbs ≤ t / 2) ∧
      ∀ i j : Fin n, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2}
  let D3 : Set (Lattice n) :=
    {x ∈ GammaBox n t lo hi | (∀ i, (x i).natAbs < t / 2) ∧
      ∀ i j : Fin n, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2}
  let D1 : Set (Lattice n) :=
    {x ∈ D0 | ∀ s : Fin n, (x s).natAbs = t / 2 → (t + 1) / 2 - 1 ≤ ∑ k ∈ Finset.univ.erase s, (x k).natAbs}
  let D2 : Set (Lattice n) :=
    {x ∈ D0 | ∀ s : Fin n, (x s).natAbs = t / 2 → (t + 1) / 2 ≤ ∑ k ∈ Finset.univ.erase s, (x k).natAbs}
  have hD3_D2 : D3 ⊆ D2 := fun x hx =>
    ⟨⟨hx.1, fun i => (hx.2.1 i).le, hx.2.2⟩, fun s hs => by have := hx.2.1 s; omega⟩
  have hD2_D1 : D2 ⊆ D1 := fun x hx =>
    ⟨hx.1, fun s hs => by have := hx.2 s hs; omega⟩
  have hD1_D0 : D1 ⊆ D0 := fun x hx => hx.1
  -- Helper: if `x ∈ D0` has `|x s| = t/2`, then `|x k| ≤ 1` for all `k ≠ s`.
  have h_other_le1 : ∀ x ∈ D0, ∀ s : Fin n, (x s).natAbs = t / 2 →
      ∀ k : Fin n, k ≠ s → (x k).natAbs ≤ 1 := by
    intro x hx s hs k hks
    have := hx.2.2 s k hks.symm
    omega
  -- Step I: `D0 → D1`
  have hStep1 : Nonempty (SDR n t D0 D1) := by
    refine nonempty_sdr_dom_batch hD1_D0 ((gammaBox_finite lo hi).subset fun x hx => hx.1.1) ?_
    intro a ha
    have hex : ∃ s : Fin n, (a s).natAbs = t / 2 ∧
        ∑ k ∈ Finset.univ.erase s, (a k).natAbs + 2 ≤ (t + 1) / 2 := by
      by_contra h
      push Not at h
      apply ha.2
      exact ⟨ha.1, fun s hs => by have := h s hs; omega⟩
    obtain ⟨s, hs, hrest_a⟩ := hex
    have has_ne : a s ≠ 0 := by omega
    let b : Lattice n := lam a {s}
    have hb_pos : antiLexPos b := antiLexPos_lam ha.1.1.2.1 fun i ⟨hi, _⟩ => by
      by_cases his : i = s
      · right; subst his; omega
      · left; simpa using his
    have hb_D3 : b ∈ D3 := by
      refine ⟨lam_mem_gammaBox ha.1.1 hb_pos, fun k => ?_,
        fun i j hij => (Nat.add_le_add (lam_natAbs_le _ _ i) (lam_natAbs_le _ _ j)).trans (ha.1.2.2 i j hij)⟩
      dsimp only [b]
      by_cases hks : k = s
      · subst hks; rw [lam_natAbs_mem a {k} (Finset.mem_singleton_self _)]; omega
      · rw [lam_apply_not_mem a {s} (by simpa using hks)]
        have := h_other_le1 a ha.1 s hs k hks
        omega
    refine ⟨b, hD2_D1 (hD3_D2 hb_D3), fun z hz haz => ?_⟩
    rw [l1Distance_comm] at haz ⊢
    by_cases hc : isCloser a z s
    · have := l1Distance_lam_singleton_closer a z s has_ne hc
      dsimp only [b]; omega
    · have hzs_eq : z s = a s := same_of_not_closer_eq has_ne hc (by
        have := (shrink1_dist_not_dec (a s) (z s) has_ne hc).1
        have := hz.2.1 s
        omega)
      have hrest_z : ∑ k ∈ Finset.univ.erase s, (z k).natAbs ≤ (t + 1) / 2 := by
        have := sum_sub_l1Norm_erase z s; have := hz.1.1; omega
      have hdist : l1Distance z b ≤ 1 + (∑ k ∈ Finset.univ.erase s, (z k).natAbs) +
          ∑ k ∈ Finset.univ.erase s, (a k).natAbs := by
        unfold l1Distance
        rw [← Finset.add_sum_erase Finset.univ (fun k => (z k - b k).natAbs) (Finset.mem_univ s)]
        have hself : (z s - b s).natAbs = 1 := by
          rw [hzs_eq]; unfold b lam; rw [if_pos (Finset.mem_singleton_self _)]
          unfold shrink1; split_ifs <;> omega
        have hoth : ∑ k ∈ Finset.univ.erase s, (z k - b k).natAbs ≤
            (∑ k ∈ Finset.univ.erase s, (z k).natAbs) + ∑ k ∈ Finset.univ.erase s, (a k).natAbs := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun k hk => ?_
          have hks : k ≠ s := (Finset.mem_erase.mp hk).1
          dsimp only [b]; rw [lam_apply_not_mem a {s} (by simpa using hks)]
          omega
        omega
      omega
  -- Step II: `D1 → D2`
  have hStep2 : Nonempty (SDR n t D1 D2) := by
    refine nonempty_sdr_dom_batch hD2_D1 ((gammaBox_finite lo hi).subset fun x hx => hx.1.1.1) ?_
    intro a ha
    have hex : ∃ s : Fin n, (a s).natAbs = t / 2 ∧
        ∑ k ∈ Finset.univ.erase s, (a k).natAbs = (t + 1) / 2 - 1 := by
      by_contra h
      push Not at h
      apply ha.2
      exact ⟨ha.1.1, fun s hs => by have := ha.1.2 s hs; have := h s hs; omega⟩
    obtain ⟨s, hs, hrest_a⟩ := hex
    have has_ne : a s ≠ 0 := by omega
    -- `t` must be odd (if `t` even and `k ≠ s` has `a k ≠ 0`, `|a s| + |a k| > t/2 = (t+1)/2`)
    let Nz : Finset (Fin n) := (Finset.univ.erase s).filter fun k => a k ≠ 0
    have hNz_sum : ∑ k ∈ Finset.univ.erase s, (a k).natAbs = Nz.card := by
      have h1 : ∑ k ∈ Finset.univ.erase s, (a k).natAbs = ∑ k ∈ Nz, (a k).natAbs := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
        simp only [Nz, Finset.mem_filter, not_and, not_not] at hnot
        rw [hnot hk]; rfl
      rw [h1]
      have h2 : ∀ k ∈ Nz, (a k).natAbs = 1 := by
        intro k hk
        have hks : k ≠ s := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
        have hne : a k ≠ 0 := (Finset.mem_filter.mp hk).2
        have hle := h_other_le1 a ha.1.1 s hs k hks
        omega
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one]
    have ht_odd : t % 2 = 1 := by
      by_contra hev
      have hcard_pos : 0 < Nz.card := by omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard_pos
      have hks : k ≠ s := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
      have hne : a k ≠ 0 := (Finset.mem_filter.mp hk).2
      have hbd := ha.1.1.2.2 s k hks.symm
      omega
    have hNz_ge2 : 2 ≤ Nz.card := by omega
    have hNz_ne : Nz.Nonempty := Finset.card_pos.mp (by omega)
    let j : Fin n := Nz.min' hNz_ne
    have hj_mem : j ∈ Nz := Finset.min'_mem Nz hNz_ne
    have hjs : j ≠ s := (Finset.mem_erase.mp (Finset.mem_filter.mp hj_mem).1).1
    have haj_ne : a j ≠ 0 := (Finset.mem_filter.mp hj_mem).2
    have haj_abs : (a j).natAbs = 1 := by have := h_other_le1 a ha.1.1 s hs j hjs; omega
    have hex_gt : ∃ l ∈ Nz, j < l := by
      have hne2 : (Nz.erase j).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hj_mem]; omega)
      obtain ⟨l, hl⟩ := hne2
      have hlN : l ∈ Nz := Finset.mem_of_mem_erase hl
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      exact ⟨l, hlN, lt_of_le_of_ne (Finset.min'_le Nz l hlN) hlj.symm⟩
    obtain ⟨l, hl_mem, hjl⟩ := hex_gt
    have hal_ne : a l ≠ 0 := (Finset.mem_filter.mp hl_mem).2
    let b : Lattice n := lam a {s, j}
    have hb_pos : antiLexPos b := antiLexPos_lam ha.1.1.1.2.1 fun r ⟨hr, hhr⟩ => by
      by_cases hrs : r = s
      · right; subst hrs; omega
      · left
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨hrs, fun hrj => ?_⟩
        subst hrj
        exact hal_ne (hhr l hjl)
    have hb_D3 : b ∈ D3 := by
      refine ⟨lam_mem_gammaBox ha.1.1.1 hb_pos, fun k => ?_,
        fun u v huv => (Nat.add_le_add (lam_natAbs_le _ _ u) (lam_natAbs_le _ _ v)).trans (ha.1.1.2.2 u v huv)⟩
      dsimp only [b]
      by_cases hks : k = s
      · subst hks; rw [lam_natAbs_mem a {k, j} (Finset.mem_insert_self ..)]; omega
      · exact (lam_natAbs_le a {s, j} k).trans_lt (by have := h_other_le1 a ha.1.1 s hs k hks; omega)
    refine ⟨b, hD3_D2 hb_D3, fun z hz haz => ?_⟩
    rw [l1Distance_comm] at haz ⊢
    by_cases hc : isCloser a z s ∨ isCloser a z j
    · have := l1Distance_lam_pair_closer a z hjs.symm has_ne haj_ne hc
      dsimp only [b]; omega
    · push Not at hc
      have hzs_ge := (shrink1_dist_not_dec (a s) (z s) has_ne hc.1).1
      have hzj_ge := (shrink1_dist_not_dec (a j) (z j) haj_ne hc.2).1
      have hz_pair := hz.1.2.2 s j hjs.symm
      have hzs_eq : z s = a s := same_of_not_closer_eq has_ne hc.1 (by omega)
      have hzj_eq : z j = a j := same_of_not_closer_eq haj_ne hc.2 (by omega)
      let U : Finset (Fin n) := Finset.univ \ {s, j}
      have hsplit : ∀ f : Fin n → ℕ, ∑ r : Fin n, f r = f s + f j + ∑ r ∈ U, f r := fun f => by
        rw [sum_split_compl ({s, j} : Finset (Fin n)) f, Finset.sum_pair hjs.symm]
      have hUa : ∑ r ∈ U, (a r).natAbs = (t + 1) / 2 - 2 := by
        have h1 := hsplit (fun r => (a r).natAbs)
        have h2 := sum_sub_l1Norm_erase a s
        unfold l1Norm at h2; omega
      have hUz : ∑ r ∈ U, (z r).natAbs ≤ t / 2 := by
        have h1 := hsplit (fun r => (z r).natAbs)
        have h2 : l1Norm z ≤ t := hz.1.1.1
        unfold l1Norm at h2; omega
      have hdist : l1Distance z b ≤ 2 + (∑ r ∈ U, (z r).natAbs) + ∑ r ∈ U, (a r).natAbs := by
        unfold l1Distance
        rw [hsplit (fun r => (z r - b r).natAbs)]
        have hds : (z s - b s).natAbs = 1 := by
          rw [hzs_eq]; unfold b lam; rw [if_pos (Finset.mem_insert_self ..)]
          unfold shrink1; split_ifs <;> omega
        have hdj : (z j - b j).natAbs = 1 := by
          rw [hzj_eq]; unfold b lam
          rw [if_pos (Finset.mem_insert_of_mem (Finset.mem_singleton_self ..))]
          unfold shrink1; split_ifs <;> omega
        have hdu : ∑ r ∈ U, (z r - b r).natAbs ≤ (∑ r ∈ U, (z r).natAbs) + ∑ r ∈ U, (a r).natAbs := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun r hr => ?_
          have hrnot : r ∉ ({s, j} : Finset (Fin n)) := (Finset.mem_sdiff.mp hr).2
          dsimp only [b]; rw [lam_apply_not_mem a {s, j} hrnot]
          omega
        omega
      omega
  -- Step III: `D2 → D3` via our 3-line parity argument!
  have hStep3 : Nonempty (SDR n t D2 D3) := by
    refine nonempty_sdr_dom_batch hD3_D2 ((gammaBox_finite lo hi).subset fun x hx => hx.1.1.1) ?_
    intro a ha
    have hex : ∃ s : Fin n, (a s).natAbs = t / 2 := by
      by_contra h; push Not at h
      apply ha.2
      exact ⟨ha.1.1.1, fun i => lt_of_le_of_ne (ha.1.1.2.1 i) (h i), ha.1.1.2.2⟩
    obtain ⟨s, hs⟩ := hex
    have has_ne : a s ≠ 0 := by omega
    have hrest_a : ∑ k ∈ Finset.univ.erase s, (a k).natAbs = (t + 1) / 2 := by
      have h1 := ha.1.2 s hs
      have h2 := sum_sub_l1Norm_erase a s
      have h3 := ha.1.1.1.1
      omega
    have ht_odd : t % 2 = 1 := by
      by_contra hev
      have hpos : 0 < ∑ k ∈ Finset.univ.erase s, (a k).natAbs := by omega
      obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      have hks : k ≠ s := (Finset.mem_erase.mp hk).1
      have hbd := ha.1.1.2.2 s k hks.symm
      omega
    let b : Lattice n := lam a {s}
    have hb_pos : antiLexPos b := antiLexPos_lam ha.1.1.1.2.1 fun i ⟨hi, _⟩ => by
      by_cases his : i = s
      · right; subst his; omega
      · left; simpa using his
    have hb_D3 : b ∈ D3 := by
      refine ⟨lam_mem_gammaBox ha.1.1.1 hb_pos, fun k => ?_,
        fun i j hij => (Nat.add_le_add (lam_natAbs_le _ _ i) (lam_natAbs_le _ _ j)).trans (ha.1.1.2.2 i j hij)⟩
      dsimp only [b]
      by_cases hks : k = s
      · subst hks; rw [lam_natAbs_mem a {k} (Finset.mem_singleton_self _)]; omega
      · rw [lam_apply_not_mem a {s} (by simpa using hks)]
        have := h_other_le1 a ha.1.1 s hs k hks
        omega
    refine ⟨b, hb_D3, fun z hz haz => ?_⟩
    rw [l1Distance_comm] at haz ⊢
    by_cases hc : isCloser a z s
    · have := l1Distance_lam_singleton_closer a z s has_ne hc
      dsimp only [b]; omega
    · have hzs_eq : z s = a s := same_of_not_closer_eq has_ne hc (by
        have := (shrink1_dist_not_dec (a s) (z s) has_ne hc).1
        have := hz.1.2.1 s
        omega)
      have hrest_z : ∑ k ∈ Finset.univ.erase s, (z k).natAbs = (t + 1) / 2 := by
        have h1 := hz.2 s (by rw [hzs_eq]; exact hs)
        have h2 := sum_sub_l1Norm_erase z s
        have h3 := hz.1.1.1
        omega
      -- Parity argument: `d(z, a) ≡ (t+1)/2 + (t+1)/2 = t + 1 (mod 2)`, so `d(z, a) ≤ t - 1`!
      have hpar : l1Distance z a % 2 = (t + 1) % 2 := by
        unfold l1Distance
        rw [← Finset.add_sum_erase Finset.univ (fun k => (z k - a k).natAbs) (Finset.mem_univ s),
          hzs_eq, sub_self, Int.natAbs_zero, zero_add]
        rw [sum_mod_two (Finset.univ.erase s) (fun k => (z k - a k).natAbs)
          (fun k => (z k).natAbs + (a k).natAbs) fun k _ => natAbs_sub_mod_two (z k) (a k)]
        rw [Finset.sum_add_distrib, hrest_z, hrest_a]
        have : (t + 1) / 2 + (t + 1) / 2 = t + 1 := by omega
        rw [this]
      have hlt : l1Distance z a ≤ t - 1 := by omega
      have htri := l1Distance_triangle z a b
      have hab : l1Distance a b = 1 := by
        simpa using l1Distance_self_lam a {s} (by simpa using has_ne)
      omega
  obtain ⟨h1⟩ := hStep1
  obtain ⟨h2⟩ := hStep2
  obtain ⟨h3⟩ := hStep3
  exact ⟨SDR.trans hD1_D0 (hD3_D2.trans hD2_D1) h1 (SDR.trans hD2_D1 hD3_D2 h2 h3)⟩

/-- **Lemma 3.8**: For `5 ≤ t`, dismantle `Gamma6` down to `{∀ distinct i j k, |x i| + |x j| + |x k| ≤ t - 2}`.
Only `t = 7` has any vertices to remove! -/
lemma dismantle_triple_le_sub_two (lo hi : Fin n → ℕ) (ht : 5 ≤ t) :
    Nonempty (SDR n t
      {x ∈ GammaBox n t lo hi | (∀ i, (x i).natAbs < t / 2) ∧
        ∀ i j : Fin n, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2}
      {x ∈ GammaBox n t lo hi | (∀ i, (x i).natAbs < t / 2) ∧
        (∀ i j : Fin n, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2) ∧
        ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
          (x i).natAbs + (x j).natAbs + (x k).natAbs ≤ t - 2}) := by
  let D : Set (Lattice n) :=
    {x ∈ GammaBox n t lo hi | (∀ i, (x i).natAbs < t / 2) ∧
      ∀ i j : Fin n, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2}
  let D' : Set (Lattice n) :=
    {x ∈ D | ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
      (x i).natAbs + (x j).natAbs + (x k).natAbs ≤ t - 2}
  have hD'_eq : D' = {x ∈ GammaBox n t lo hi | (∀ i, (x i).natAbs < t / 2) ∧
      (∀ i j : Fin n, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2) ∧
      ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
        (x i).natAbs + (x j).natAbs + (x k).natAbs ≤ t - 2} := by
    ext x; simp only [D, D', Set.mem_ofPred_eq]; tauto
  rw [← hD'_eq]
  refine nonempty_sdr_dom_batch (fun x hx => hx.1) ((gammaBox_finite lo hi).subset fun x hx => hx.1.1) ?_
  intro a ha
  have hex : ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      t - 1 ≤ (a i).natAbs + (a j).natAbs + (a k).natAbs := by
    by_contra h; push Not at h
    apply ha.2
    exact ⟨ha.1, fun i j k hij hik hjk => by have := h i j k hij hik hjk; omega⟩
  obtain ⟨i, j, k, hij, hik, hjk, hsum⟩ := hex
  have hi_lt := ha.1.2.1 i
  have hj_lt := ha.1.2.1 j
  have hk_lt := ha.1.2.1 k
  have hij_le := ha.1.2.2 i j hij
  have hik_le := ha.1.2.2 i k hik
  have hjk_le := ha.1.2.2 j k hjk
  -- Arithmetic forces `t = 7` and `|a i| = |a j| = |a k| = 2`!
  have ht7 : t = 7 ∧ (a i).natAbs = 2 ∧ (a j).natAbs = 2 ∧ (a k).natAbs = 2 := by omega
  obtain ⟨rfl, hai2, haj2, hak2⟩ := ht7
  let S : Finset (Fin n) := {i, j, k}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]
  have hS_abs : ∀ r ∈ S, (a r).natAbs = 2 := by
    intro r hr
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  have hS_ne : ∀ r ∈ S, a r ≠ 0 := fun r hr => by have := hS_abs r hr; omega
  have hS_sum : ∑ r ∈ S, (a r).natAbs = 6 := by
    rw [Finset.sum_congr rfl hS_abs, Finset.sum_const, hScard, smul_eq_mul]
  have hrest_a : ∑ r ∈ Finset.univ \ S, (a r).natAbs ≤ 1 := by
    have hd : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
    have hu : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hnorm : ∑ r ∈ S, (a r).natAbs + ∑ r ∈ Finset.univ \ S, (a r).natAbs = l1Norm a := by
      unfold l1Norm; rw [← Finset.sum_union hd, hu]
    have := ha.1.1.1; omega
  let b : Lattice n := lam a S
  have hb_pos : antiLexPos b := antiLexPos_lam ha.1.1.2.1 fun r ⟨hr, _⟩ => by
    by_cases hrS : r ∈ S
    · right; have := hS_abs r hrS; omega
    · left; exact hrS
  have hb_norm : l1Norm b ≤ 4 := by
    have hd : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
    have hu : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have h1 : l1Norm b = ∑ r ∈ S, (b r).natAbs + ∑ r ∈ Finset.univ \ S, (b r).natAbs := by
      unfold l1Norm; rw [← Finset.sum_union hd, hu]
    have h2 : ∑ r ∈ S, (b r).natAbs = 3 := by
      have hpt : ∀ r ∈ S, (b r).natAbs = 1 := fun r hr => by
        dsimp only [b]; rw [lam_natAbs_mem a S hr, hS_abs r hr]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, hScard, smul_eq_mul, mul_one]
    have h3 : ∑ r ∈ Finset.univ \ S, (b r).natAbs ≤ 1 := by
      calc ∑ r ∈ Finset.univ \ S, (b r).natAbs ≤ ∑ r ∈ Finset.univ \ S, (a r).natAbs :=
            Finset.sum_le_sum fun r _ => lam_natAbs_le a S r
        _ ≤ 1 := hrest_a
    omega
  have hb_D' : b ∈ D' := by
    refine ⟨⟨lam_mem_gammaBox ha.1.1 hb_pos,
      fun r => (lam_natAbs_le a S r).trans_lt (ha.1.2.1 r),
      fun u v huv => (Nat.add_le_add (lam_natAbs_le _ _ u) (lam_natAbs_le _ _ v)).trans (ha.1.2.2 u v huv)⟩,
      fun u v w huv huw hvw => ?_⟩
    have hsub : ({u, v, w} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum3 : (b u).natAbs + (b v).natAbs + (b w).natAbs ≤ l1Norm b := by
      have : (b u).natAbs + (b v).natAbs + (b w).natAbs = ∑ r ∈ ({u, v, w} : Finset (Fin n)), (b r).natAbs := by
        rw [Finset.sum_insert (by simp [huv, huw]), Finset.sum_pair hvw]; omega
      rw [this]; exact Finset.sum_le_sum_of_subset hsub
    omega
  refine ⟨b, hb_D', fun z hz haz => ?_⟩
  rw [l1Distance_comm] at haz ⊢
  let Sd := S.filter (isCloser a z)
  let Si := S.filter (fun r => ¬ isCloser a z r)
  have htot : Sd.card + Si.card = 3 := by
    rw [card_filter_add_not, hScard]
  by_cases h2 : 2 ≤ Sd.card
  · have hmast := l1Distance_lam_master a z S hS_ne
    dsimp only [b, Sd, Si] at *; omega
  · by_cases h1 : Sd.card = 1
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
      have hp_mem : p ∈ Sd := by rw [hp_eq]; exact Finset.mem_singleton_self p
      have hpS : p ∈ S := (Finset.mem_filter.mp hp_mem).1
      have hpc : isCloser a z p := (Finset.mem_filter.mp hp_mem).2
      have hother : ∀ r ∈ S.erase p, ¬ isCloser a z r := by
        intro r hr hc
        have hrS : r ∈ S := Finset.mem_of_mem_erase hr
        have hrp : r ≠ p := (Finset.mem_erase.mp hr).1
        have hrm : r ∈ Sd := Finset.mem_filter.mpr ⟨hrS, hc⟩
        rw [hp_eq, Finset.mem_singleton] at hrm
        exact hrp hrm
      have hsing := l1Distance_lam_single_closer a z S hS_ne p hpS hpc hother
      have hcard_er : (S.erase p).card = 2 := by rw [Finset.card_erase_of_mem hpS, hScard]
      have hsum_er : ∑ r ∈ S.erase p, (a r).natAbs = 4 := by
        have := Finset.add_sum_erase S (fun r => (a r).natAbs) hpS
        have := hS_abs p hpS; omega
      have hxp : (a p).natAbs = 2 := hS_abs p hpS
      have hzn : l1Norm z ≤ 7 := hz.1.1
      dsimp only [b]; omega
    · -- `Sd.card = 0`: every `r ∈ S` has `z r = a r`!
      have hSd0 : Sd = ∅ := Finset.card_eq_zero.mp (by omega)
      have hzS : ∀ r ∈ S, z r = a r := by
        intro r hr
        have hnot : ¬ isCloser a z r := fun hc => by
          have : r ∈ Sd := Finset.mem_filter.mpr ⟨hr, hc⟩
          rw [hSd0] at this; exact Finset.notMem_empty r this
        have hge := (shrink1_dist_not_dec (a r) (z r) (hS_ne r hr) hnot).1
        have hlt := hz.2.1 r
        have har := hS_abs r hr
        exact same_of_not_closer_eq (hS_ne r hr) hnot (by omega)
      have hrest_z : ∑ r ∈ Finset.univ \ S, (z r).natAbs ≤ 1 := by
        have hnorm : ∑ r ∈ S, (z r).natAbs + ∑ r ∈ Finset.univ \ S, (z r).natAbs = l1Norm z :=
          (sum_split_compl S (fun r => (z r).natAbs)).symm
        have hSz : ∑ r ∈ S, (z r).natAbs = 6 := by
          rw [Finset.sum_congr rfl fun r hr => by rw [hzS r hr], hS_sum]
        have := hz.1.1; omega
      have hdist : l1Distance z b ≤ 3 + (∑ r ∈ Finset.univ \ S, (z r).natAbs) +
          ∑ r ∈ Finset.univ \ S, (a r).natAbs := by
        unfold l1Distance
        rw [sum_split_compl S (fun r => (z r - b r).natAbs)]
        have h1 : ∑ r ∈ S, (z r - b r).natAbs = 3 := by
          have hpt : ∀ r ∈ S, (z r - b r).natAbs = 1 := fun r hr => by
            rw [hzS r hr]; unfold b lam; rw [if_pos hr]
            have := hS_ne r hr; unfold shrink1; split_ifs <;> omega
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, hScard, smul_eq_mul, mul_one]
        have h2 : ∑ r ∈ Finset.univ \ S, (z r - b r).natAbs ≤
            (∑ r ∈ Finset.univ \ S, (z r).natAbs) + ∑ r ∈ Finset.univ \ S, (a r).natAbs := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun r hr => ?_
          dsimp only [b]; rw [lam_apply_not_mem a S (Finset.mem_sdiff.mp hr).2]
          omega
        omega
      omega

/-- **Lemma 3.11**: For `5 ≤ t`, dismantle `Gamma8` down to `{∀ S : Finset (Fin n), S.card = 4 → ∑ r ∈ S, |x r| ≤ t - 1}`. -/
lemma dismantle_quad_le_sub_one (lo hi : Fin n → ℕ) (ht : 5 ≤ t) :
    Nonempty (SDR n t
      {x ∈ GammaBox n t lo hi | (∀ i, (x i).natAbs < t / 2) ∧
        (∀ i j : Fin n, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2) ∧
        ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
          (x i).natAbs + (x j).natAbs + (x k).natAbs ≤ t - 2}
      {x ∈ GammaBox n t lo hi | (∀ i, (x i).natAbs < t / 2) ∧
        (∀ i j : Fin n, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2) ∧
        (∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
          (x i).natAbs + (x j).natAbs + (x k).natAbs ≤ t - 2) ∧
        ∀ S : Finset (Fin n), S.card = 4 → ∑ r ∈ S, (x r).natAbs ≤ t - 1}) := by
  let D : Set (Lattice n) :=
    {x ∈ GammaBox n t lo hi | (∀ i, (x i).natAbs < t / 2) ∧
      (∀ i j : Fin n, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2) ∧
      ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
        (x i).natAbs + (x j).natAbs + (x k).natAbs ≤ t - 2}
  let D' : Set (Lattice n) :=
    {x ∈ D | ∀ S : Finset (Fin n), S.card = 4 → ∑ r ∈ S, (x r).natAbs ≤ t - 1}
  have hD'_eq : D' = {x ∈ GammaBox n t lo hi | (∀ i, (x i).natAbs < t / 2) ∧
      (∀ i j : Fin n, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2) ∧
      (∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
        (x i).natAbs + (x j).natAbs + (x k).natAbs ≤ t - 2) ∧
      ∀ S : Finset (Fin n), S.card = 4 → ∑ r ∈ S, (x r).natAbs ≤ t - 1} := by
    ext x; simp only [D, D', Set.mem_ofPred_eq]; tauto
  rw [← hD'_eq]
  refine nonempty_sdr_dom_batch (fun x hx => hx.1) ((gammaBox_finite lo hi).subset fun x hx => hx.1.1) ?_
  intro a ha
  have hex : ∃ S : Finset (Fin n), S.card = 4 ∧ ∑ r ∈ S, (a r).natAbs = t := by
    by_contra h; push Not at h
    apply ha.2
    refine ⟨ha.1, fun S hS => ?_⟩
    have hle : ∑ r ∈ S, (a r).natAbs ≤ l1Norm a := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    have hnorm := ha.1.1.1
    have hne := h S hS
    omega
  obtain ⟨S, hScard, hSsum⟩ := hex
  -- Every `r ∈ S` has `2 ≤ |a r|` (else remaining 3 sum to `≥ t - 1`, contradicting `D`!)
  have hS_ge2 : ∀ r ∈ S, 2 ≤ (a r).natAbs := by
    intro r hr
    have her_card : (S.erase r).card = 3 := by rw [Finset.card_erase_of_mem hr, hScard]
    obtain ⟨u, v, w, huv, huw, hvw, heq⟩ := Finset.card_eq_three.mp her_card
    have hsum3 : ∑ s ∈ S.erase r, (a s).natAbs = (a u).natAbs + (a v).natAbs + (a w).natAbs := by
      rw [heq, Finset.sum_insert (by simp [huv, huw]), Finset.sum_pair hvw]; omega
    have hbd := ha.1.2.2.2 u v w huv huw hvw
    have hadd := Finset.add_sum_erase S (fun s => (a s).natAbs) hr
    omega
  have hS_ne : ∀ r ∈ S, a r ≠ 0 := fun r hr => by have := hS_ge2 r hr; omega
  have hrest_zero : ∑ r ∈ Finset.univ \ S, (a r).natAbs = 0 := by
    have hd : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
    have hu : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hnorm : ∑ r ∈ S, (a r).natAbs + ∑ r ∈ Finset.univ \ S, (a r).natAbs = l1Norm a := by
      unfold l1Norm; rw [← Finset.sum_union hd, hu]
    have := ha.1.1.1; omega
  have ht8 : 8 ≤ t := by
    have hle : ∑ _r ∈ S, (2 : ℕ) ≤ ∑ r ∈ S, (a r).natAbs := Finset.sum_le_sum hS_ge2
    rw [Finset.sum_const, hScard, smul_eq_mul] at hle
    omega
  let b : Lattice n := lam a S
  have hb_pos : antiLexPos b := antiLexPos_lam ha.1.1.2.1 fun r ⟨hr, _⟩ => by
    by_cases hrS : r ∈ S
    · right; have := hS_ge2 r hrS; omega
    · left; exact hrS
  have hb_norm : l1Norm b = t - 4 := by
    have hd : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
    have hu : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have h1 : l1Norm b = ∑ r ∈ S, (b r).natAbs + ∑ r ∈ Finset.univ \ S, (b r).natAbs := by
      unfold l1Norm; rw [← Finset.sum_union hd, hu]
    have h2 : ∑ r ∈ S, (b r).natAbs + 4 = ∑ r ∈ S, (a r).natAbs := by
      have hpt : ∀ r ∈ S, (b r).natAbs + 1 = (a r).natAbs := fun r hr => by
        dsimp only [b]; rw [lam_natAbs_mem a S hr]; have := hS_ge2 r hr; omega
      have := Finset.sum_congr rfl hpt
      rw [Finset.sum_add_distrib, Finset.sum_const, hScard, smul_eq_mul, mul_one] at this
      exact this
    have h3 : ∑ r ∈ Finset.univ \ S, (b r).natAbs = 0 := by
      have : ∑ r ∈ Finset.univ \ S, (b r).natAbs ≤ ∑ r ∈ Finset.univ \ S, (a r).natAbs :=
        Finset.sum_le_sum fun r _ => lam_natAbs_le a S r
      omega
    omega
  have hb_D' : b ∈ D' := by
    refine ⟨⟨lam_mem_gammaBox ha.1.1 hb_pos,
      fun r => (lam_natAbs_le a S r).trans_lt (ha.1.2.1 r),
      fun u v huv => (Nat.add_le_add (lam_natAbs_le _ _ u) (lam_natAbs_le _ _ v)).trans (ha.1.2.2.1 u v huv),
      fun u v w huv huw hvw =>
        (Nat.add_le_add (Nat.add_le_add (lam_natAbs_le _ _ u) (lam_natAbs_le _ _ v))
          (lam_natAbs_le _ _ w)).trans (ha.1.2.2.2 u v w huv huw hvw)⟩,
      fun T _ => (Finset.sum_le_sum_of_subset (Finset.subset_univ T)).trans (by change l1Norm b ≤ t - 1; omega)⟩
  refine ⟨b, hb_D', fun z hz haz => ?_⟩
  rw [l1Distance_comm] at haz ⊢
  let Sd := S.filter (isCloser a z)
  let Si := S.filter (fun r => ¬ isCloser a z r)
  have htot : Sd.card + Si.card = 4 := by
    rw [card_filter_add_not, hScard]
  by_cases h2 : 2 ≤ Sd.card
  · have hmast := l1Distance_lam_master a z S hS_ne
    dsimp only [b, Sd, Si] at *; omega
  · by_cases h1 : Sd.card = 1
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
      have hp_mem : p ∈ Sd := by rw [hp_eq]; exact Finset.mem_singleton_self p
      have hpS : p ∈ S := (Finset.mem_filter.mp hp_mem).1
      have hpc : isCloser a z p := (Finset.mem_filter.mp hp_mem).2
      have hother : ∀ r ∈ S.erase p, ¬ isCloser a z r := by
        intro r hr hc
        have hrm : r ∈ Sd := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hr, hc⟩
        rw [hp_eq, Finset.mem_singleton] at hrm
        exact (Finset.mem_erase.mp hr).1 hrm
      have hsing := l1Distance_lam_single_closer a z S hS_ne p hpS hpc hother
      have hcard_er : (S.erase p).card = 3 := by rw [Finset.card_erase_of_mem hpS, hScard]
      have hsum_er : (a p).natAbs + ∑ r ∈ S.erase p, (a r).natAbs = t := by
        rw [Finset.add_sum_erase S (fun r => (a r).natAbs) hpS, hSsum]
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (S.erase p).card by omega)
      have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
      have hqS : q ∈ S := Finset.mem_of_mem_erase hq
      have hpair := ha.1.2.2.1 p q hqp.symm
      have hq2 := hS_ge2 q hqS
      have hzn := hz.1.1
      dsimp only [b]; omega
    · -- `Sd.card = 0`: every `r ∈ S` has `|z r| ≥ |a r|` and same sign; since `∑ |z r| ≤ t = ∑ |a r|`, `z = a`!
      have hSd0 : Sd = ∅ := Finset.card_eq_zero.mp (by omega)
      have hge : ∀ r ∈ S, (a r).natAbs ≤ (z r).natAbs := fun r hr => by
        have hnot : ¬ isCloser a z r := fun hc => by
          have : r ∈ Sd := Finset.mem_filter.mpr ⟨hr, hc⟩
          rw [hSd0] at this; exact Finset.notMem_empty r this
        exact (shrink1_dist_not_dec (a r) (z r) (hS_ne r hr) hnot).1
      have hSz_le : ∑ r ∈ S, (z r).natAbs ≤ t :=
        (Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans hz.1.1
      have hSz_eq : ∑ r ∈ S, (z r).natAbs = ∑ r ∈ S, (a r).natAbs := by
        have := Finset.sum_le_sum hge; omega
      have hza_S : ∀ r ∈ S, z r = a r := fun r hr => by
        have hnot : ¬ isCloser a z r := fun hc => by
          have : r ∈ Sd := Finset.mem_filter.mpr ⟨hr, hc⟩
          rw [hSd0] at this; exact Finset.notMem_empty r this
        have heq_abs : (z r).natAbs = (a r).natAbs := by
          by_contra hne
          have hgt : (a r).natAbs < (z r).natAbs := lt_of_le_of_ne (hge r hr) (Ne.symm hne)
          have := Finset.sum_lt_sum hge ⟨r, hr, hgt⟩
          omega
        exact same_of_not_closer_eq (hS_ne r hr) hnot heq_abs
      have hrest_z : ∑ r ∈ Finset.univ \ S, (z r).natAbs = 0 := by
        have hd : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
        have hu : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
        have hnorm : ∑ r ∈ S, (z r).natAbs + ∑ r ∈ Finset.univ \ S, (z r).natAbs = l1Norm z := by
          unfold l1Norm; rw [← Finset.sum_union hd, hu]
        have := hz.1.1; omega
      have hza : z = a := by
        funext r
        by_cases hrS : r ∈ S
        · exact hza_S r hrS
        · have hrU : r ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrS⟩
          have hz0 : (z r).natAbs = 0 := Nat.eq_zero_of_le_zero
            ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hrU).trans hrest_z.le)
          have ha0 : (a r).natAbs = 0 := Nat.eq_zero_of_le_zero
            ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hrU).trans hrest_zero.le)
          omega
      dsimp only [b]
      rw [hza, l1Distance_self_lam a S hS_ne, hScard]
      omega

/-- **Lemma 3.12**: For `10 ≤ t`, dismantle `Gamma11` down to `{¬ (l1Norm x = t - 1 ∧ (supp x).card = 4)}`. -/
lemma dismantle_quad_le_sub_two (lo hi : Fin n → ℕ) (ht : 10 ≤ t) :
    Nonempty (SDR n t
      {x ∈ GammaBox n t lo hi | (∀ i, (x i).natAbs < t / 2) ∧
        (∀ i j : Fin n, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2) ∧
        (∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
          (x i).natAbs + (x j).natAbs + (x k).natAbs ≤ t - 2) ∧
        ∀ S : Finset (Fin n), S.card = 4 → ∑ r ∈ S, (x r).natAbs ≤ t - 1}
      {x ∈ GammaBox n t lo hi | (∀ i, (x i).natAbs < t / 2) ∧
        (∀ i j : Fin n, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2) ∧
        (∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
          (x i).natAbs + (x j).natAbs + (x k).natAbs ≤ t - 2) ∧
        (∀ S : Finset (Fin n), S.card = 4 → ∑ r ∈ S, (x r).natAbs ≤ t - 1) ∧
        ¬ (l1Norm x = t - 1 ∧ (Finset.univ.filter fun r : Fin n => x r ≠ 0).card = 4)}) := by
  let D1 : Set (Lattice n) :=
    {x ∈ GammaBox n t lo hi | (∀ i, (x i).natAbs < t / 2) ∧
      (∀ i j : Fin n, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2) ∧
      (∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
        (x i).natAbs + (x j).natAbs + (x k).natAbs ≤ t - 2) ∧
      ∀ S : Finset (Fin n), S.card = 4 → ∑ r ∈ S, (x r).natAbs ≤ t - 1}
  let supp (x : Lattice n) : Finset (Fin n) := Finset.univ.filter fun r => x r ≠ 0
  let isB (x : Lattice n) : Prop :=
    l1Norm x = t - 1 ∧ (supp x).card = 4 ∧ ∃ m ∈ supp x, (∀ r ∈ supp x, r ≤ m) ∧ 2 ≤ x m
  let isA (x : Lattice n) : Prop := l1Norm x = t - 1 ∧ (supp x).card = 4
  let D2 : Set (Lattice n) := {x ∈ D1 | ¬ isB x}
  let D3 : Set (Lattice n) := {x ∈ D1 | ¬ isA x}
  have hD3_eq : D3 = {x ∈ GammaBox n t lo hi | (∀ i, (x i).natAbs < t / 2) ∧
      (∀ i j : Fin n, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2) ∧
      (∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
        (x i).natAbs + (x j).natAbs + (x k).natAbs ≤ t - 2) ∧
      (∀ S : Finset (Fin n), S.card = 4 → ∑ r ∈ S, (x r).natAbs ≤ t - 1) ∧
      ¬ (l1Norm x = t - 1 ∧ (Finset.univ.filter fun r : Fin n => x r ≠ 0).card = 4)} := by
    ext x; simp only [D1, D3, isA, supp, Set.mem_ofPred_eq]; tauto
  rw [← hD3_eq]
  have hD3_D2 : D3 ⊆ D2 := fun x hx => ⟨hx.1, fun hb => hx.2 ⟨hb.1, hb.2.1⟩⟩
  have hD2_D1 : D2 ⊆ D1 := fun x hx => hx.1
  -- Helper: `l1Norm x = ∑ r ∈ supp x, |x r|` and `∑ r ∉ supp x, |x r| = 0`
  have hsupp_sum : ∀ x : Lattice n, ∑ r ∈ supp x, (x r).natAbs = l1Norm x := by
    intro x
    unfold l1Norm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hnot => ?_
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    rw [hnot]; rfl
  have hsupp_comp : ∀ x : Lattice n, ∑ r ∈ Finset.univ \ supp x, (x r).natAbs = 0 := by
    intro x
    refine Finset.sum_eq_zero fun r hr => ?_
    have hnot := (Finset.mem_sdiff.mp hr).2
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    rw [hnot]; rfl
  -- Step I: `D1 → D2` (remove `B` via `lam a (supp a)`)
  have hStep1 : Nonempty (SDR n t D1 D2) := by
    refine nonempty_sdr_dom_batch hD2_D1 ((gammaBox_finite lo hi).subset fun x hx => hx.1.1) ?_
    intro a ha
    have haB : isB a := by by_contra h; exact ha.2 ⟨ha.1, h⟩
    obtain ⟨ha_norm, hScard, l, hl_mem, hl_max, hl_ge2⟩ := haB
    let S := supp a
    have hS_ne : ∀ r ∈ S, a r ≠ 0 := fun r hr => (Finset.mem_filter.mp hr).2
    have hSsum : ∑ r ∈ S, (a r).natAbs = t - 1 := (hsupp_sum a).trans ha_norm
    let b : Lattice n := lam a S
    have hb_pos : antiLexPos b := antiLexPos_lam ha.1.1.2.1 fun r ⟨hr, hhr⟩ => by
      have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩
      have hrl : r = l := le_antisymm (hl_max r hrS) (by
        by_contra hlt; push Not at hlt
        exact hS_ne l hl_mem (hhr l hlt))
      right; subst hrl; exact hl_ge2
    have hb_norm : l1Norm b = t - 5 := by
      have hd : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
      have hu : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have h1 : l1Norm b = ∑ r ∈ S, (b r).natAbs + ∑ r ∈ Finset.univ \ S, (b r).natAbs := by
        unfold l1Norm; rw [← Finset.sum_union hd, hu]
      have h2 : ∑ r ∈ S, (b r).natAbs + 4 = ∑ r ∈ S, (a r).natAbs := by
        have hpt : ∀ r ∈ S, (b r).natAbs + 1 = (a r).natAbs := fun r hr => by
          dsimp only [b]; rw [lam_natAbs_mem a S hr]; have := hS_ne r hr; omega
        have := Finset.sum_congr rfl hpt
        rw [Finset.sum_add_distrib, Finset.sum_const, hScard, smul_eq_mul, mul_one] at this
        exact this
      have h3 : ∑ r ∈ Finset.univ \ S, (b r).natAbs = 0 := by
        have : ∑ r ∈ Finset.univ \ S, (b r).natAbs ≤ ∑ r ∈ Finset.univ \ S, (a r).natAbs :=
          Finset.sum_le_sum fun r _ => lam_natAbs_le a S r
        have hcomp : ∑ r ∈ Finset.univ \ S, (a r).natAbs = 0 := hsupp_comp a
        omega
      omega
    have hb_D3 : b ∈ D3 := by
      refine ⟨⟨lam_mem_gammaBox ha.1.1 hb_pos,
        fun r => (lam_natAbs_le a S r).trans_lt (ha.1.2.1 r),
        fun u v huv => (Nat.add_le_add (lam_natAbs_le _ _ u) (lam_natAbs_le _ _ v)).trans (ha.1.2.2.1 u v huv),
        fun u v w huv huw hvw =>
          (Nat.add_le_add (Nat.add_le_add (lam_natAbs_le _ _ u) (lam_natAbs_le _ _ v))
            (lam_natAbs_le _ _ w)).trans (ha.1.2.2.2.1 u v w huv huw hvw),
        fun T hT => (Finset.sum_le_sum fun r _ => lam_natAbs_le a S r).trans (ha.1.2.2.2.2 T hT)⟩,
        fun hA => by omega⟩
    refine ⟨b, hD3_D2 hb_D3, fun z hz haz => ?_⟩
    rw [l1Distance_comm] at haz ⊢
    let Sd := S.filter (isCloser a z)
    let Si := S.filter (fun r => ¬ isCloser a z r)
    have htot : Sd.card + Si.card = 4 := by
      rw [card_filter_add_not, hScard]
    by_cases h2 : 2 ≤ Sd.card
    · have hmast := l1Distance_lam_master a z S hS_ne
      dsimp only [b, Sd, Si] at *; omega
    · by_cases h1 : Sd.card = 1
      · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
        have hp_mem : p ∈ Sd := by rw [hp_eq]; exact Finset.mem_singleton_self p
        have hpS : p ∈ S := (Finset.mem_filter.mp hp_mem).1
        have hpc : isCloser a z p := (Finset.mem_filter.mp hp_mem).2
        have hother : ∀ r ∈ S.erase p, ¬ isCloser a z r := by
          intro r hr hc
          have hrm : r ∈ Sd := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hr, hc⟩
          rw [hp_eq, Finset.mem_singleton] at hrm
          exact (Finset.mem_erase.mp hr).1 hrm
        have hsing := l1Distance_lam_single_closer a z S hS_ne p hpS hpc hother
        have hcard_er : (S.erase p).card = 3 := by rw [Finset.card_erase_of_mem hpS, hScard]
        have hsum_er : (a p).natAbs + ∑ r ∈ S.erase p, (a r).natAbs = t - 1 := by
          rw [Finset.add_sum_erase S (fun r => (a r).natAbs) hpS, hSsum]
        have hcomp0 : ∑ r ∈ Finset.univ \ S, (a r).natAbs = 0 := hsupp_comp a
        have hzn : l1Norm z ≤ t := hz.1.1
        have hap_lt : (a p).natAbs < t / 2 := ha.1.2.1 p
        -- `d(z, b) ≤ 2 * |a p| + 3`; only way `> t` is `t` even & `|a p| = t/2 - 1` -> pigeonhole on `S.erase p`!
        by_cases hle : 2 * (a p).natAbs + 3 ≤ t
        · dsimp only [b]; omega
        · have hge2_ex : ∃ q ∈ S.erase p, 2 ≤ (a q).natAbs := by
            by_contra hall; push Not at hall
            have hle3 : ∑ r ∈ S.erase p, (a r).natAbs ≤ ∑ _r ∈ S.erase p, (1 : ℕ) :=
              Finset.sum_le_sum fun r hr => by have := hall r hr; omega
            rw [Finset.sum_const, hcard_er, smul_eq_mul, mul_one] at hle3
            omega
          obtain ⟨q, hq, hq2⟩ := hge2_ex
          have hpair := ha.1.2.2.1 p q (Finset.mem_erase.mp hq).1.symm
          omega
      · -- `Sd.card = 0`: `∑_{r ∈ S} |z r| ≤ t - 1` (by `D1`) and `≥ ∑_{r ∈ S} |a r| = t - 1` ⇒ `z r = a r` on `S`, `∑_{r ∉ S} |z r| ≤ 1` ⇒ `d(z, b) ≤ 5 ≤ t`!
        have hSd0 : Sd = ∅ := Finset.card_eq_zero.mp (by omega)
        have hge : ∀ r ∈ S, (a r).natAbs ≤ (z r).natAbs := fun r hr => by
          have hnot : ¬ isCloser a z r := fun hc => by
            have : r ∈ Sd := Finset.mem_filter.mpr ⟨hr, hc⟩
            rw [hSd0] at this; exact Finset.notMem_empty r this
          exact (shrink1_dist_not_dec (a r) (z r) (hS_ne r hr) hnot).1
        have hSz_le : ∑ r ∈ S, (z r).natAbs ≤ t - 1 := hz.2.2.2.2 S hScard
        have hSz_eq : ∑ r ∈ S, (z r).natAbs = ∑ r ∈ S, (a r).natAbs := by
          have := Finset.sum_le_sum hge; omega
        have hza_S : ∀ r ∈ S, z r = a r := fun r hr => by
          have hnot : ¬ isCloser a z r := fun hc => by
            have : r ∈ Sd := Finset.mem_filter.mpr ⟨hr, hc⟩
            rw [hSd0] at this; exact Finset.notMem_empty r this
          have heq_abs : (z r).natAbs = (a r).natAbs := by
            by_contra hne
            have := Finset.sum_lt_sum hge ⟨r, hr, lt_of_le_of_ne (hge r hr) (Ne.symm hne)⟩
            omega
          exact same_of_not_closer_eq (hS_ne r hr) hnot heq_abs
        have hrest_z : ∑ r ∈ Finset.univ \ S, (z r).natAbs ≤ 1 := by
          have hnorm : ∑ r ∈ S, (z r).natAbs + ∑ r ∈ Finset.univ \ S, (z r).natAbs = l1Norm z :=
            (sum_split_compl S (fun r => (z r).natAbs)).symm
          have := hz.1.1; omega
        have hdist : l1Distance z b ≤ 4 + ∑ r ∈ Finset.univ \ S, (z r).natAbs := by
          unfold l1Distance
          rw [sum_split_compl S (fun r => (z r - b r).natAbs)]
          have h1 : ∑ r ∈ S, (z r - b r).natAbs = 4 := by
            have hpt : ∀ r ∈ S, (z r - b r).natAbs = 1 := fun r hr => by
              rw [hza_S r hr]; unfold b lam; rw [if_pos hr]
              have := hS_ne r hr; unfold shrink1; split_ifs <;> omega
            rw [Finset.sum_congr rfl hpt, Finset.sum_const, hScard, smul_eq_mul, mul_one]
          have h2 : ∑ r ∈ Finset.univ \ S, (z r - b r).natAbs = ∑ r ∈ Finset.univ \ S, (z r).natAbs := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrS : r ∉ S := (Finset.mem_sdiff.mp hr).2
            dsimp only [b]; rw [lam_apply_not_mem a S hrS]
            have ha0 : a r = 0 := by
              simp only [S, supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hrS
              exact hrS
            rw [ha0, sub_zero]
          omega
        omega
  -- Step II: `D2 → D3` (remove `C = A \ B` via `lam a (supp a \ {l})`)
  have hStep2 : Nonempty (SDR n t D2 D3) := by
    refine nonempty_sdr_dom_batch hD3_D2 ((gammaBox_finite lo hi).subset fun x hx => hx.1.1.1) ?_
    intro a ha
    have haA : isA a := by by_contra h; exact ha.2 ⟨ha.1.1, h⟩
    obtain ⟨ha_norm, hScard⟩ := haA
    let Sfull := supp a
    have hSfull_card : Sfull.card = 4 := hScard
    have hSfull_ne : Sfull.Nonempty := Finset.card_pos.mp (by omega)
    let l : Fin n := Sfull.max' hSfull_ne
    have hl_mem : l ∈ Sfull := Finset.max'_mem Sfull hSfull_ne
    have hl_max : ∀ r ∈ Sfull, r ≤ l := fun r hr => Finset.le_max' Sfull r hr
    have hl_pos : 0 < a l := by
      obtain ⟨m, hm, hhm⟩ := ha.1.1.1.2.1
      have hmS : m ∈ Sfull := Finset.mem_filter.mpr ⟨Finset.mem_univ m, by omega⟩
      have hml : m = l := le_antisymm (hl_max m hmS) (by
        by_contra hlt; push Not at hlt
        exact (Finset.mem_filter.mp hl_mem).2 (hhm l hlt))
      exact hml ▸ hm
    have hl_eq1 : a l = 1 := by
      by_contra hne
      apply ha.1.2
      exact ⟨ha_norm, hScard, l, hl_mem, hl_max, by omega⟩
    let S : Finset (Fin n) := Sfull.erase l
    have hS_card : S.card = 3 := by rw [Finset.card_erase_of_mem hl_mem, hSfull_card]
    have hS_ne : ∀ r ∈ S, a r ≠ 0 := fun r hr => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
    have hS_sum : ∑ r ∈ S, (a r).natAbs = t - 2 := by
      have h1 : (a l).natAbs + ∑ r ∈ S, (a r).natAbs = ∑ r ∈ Sfull, (a r).natAbs :=
        Finset.add_sum_erase Sfull (fun r => (a r).natAbs) hl_mem
      have h2 : ∑ r ∈ Sfull, (a r).natAbs = t - 1 := (hsupp_sum a).trans ha_norm
      omega
    have hrest_a : ∑ r ∈ Finset.univ \ S, (a r).natAbs = 1 := by
      have hd : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
      have hu : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hnorm : ∑ r ∈ S, (a r).natAbs + ∑ r ∈ Finset.univ \ S, (a r).natAbs = l1Norm a := by
        unfold l1Norm; rw [← Finset.sum_union hd, hu]
      omega
    let b : Lattice n := lam a S
    have hb_pos : antiLexPos b := antiLexPos_lam ha.1.1.1.2.1 fun r ⟨hr, hhr⟩ => by
      have hrS : r ∈ Sfull := Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩
      have hrl : r = l := le_antisymm (hl_max r hrS) (by
        by_contra hlt; push Not at hlt
        exact (Finset.mem_filter.mp hl_mem).2 (hhr l hlt))
      left; subst hrl; exact Finset.notMem_erase l Sfull
    have hb_norm : l1Norm b = t - 4 := by
      have hd : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
      have hu : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have h1 : l1Norm b = ∑ r ∈ S, (b r).natAbs + ∑ r ∈ Finset.univ \ S, (b r).natAbs := by
        unfold l1Norm; rw [← Finset.sum_union hd, hu]
      have h2 : ∑ r ∈ S, (b r).natAbs + 3 = ∑ r ∈ S, (a r).natAbs := by
        have hpt : ∀ r ∈ S, (b r).natAbs + 1 = (a r).natAbs := fun r hr => by
          dsimp only [b]; rw [lam_natAbs_mem a S hr]; have := hS_ne r hr; omega
        have := Finset.sum_congr rfl hpt
        rw [Finset.sum_add_distrib, Finset.sum_const, hS_card, smul_eq_mul, mul_one] at this
        exact this
      have h3 : ∑ r ∈ Finset.univ \ S, (b r).natAbs = 1 := by
        have hpt : ∀ r ∈ Finset.univ \ S, (b r).natAbs = (a r).natAbs := fun r hr => by
          dsimp only [b]; rw [lam_apply_not_mem a S (Finset.mem_sdiff.mp hr).2]
        rw [Finset.sum_congr rfl hpt, hrest_a]
      omega
    have hb_D3 : b ∈ D3 := by
      refine ⟨⟨lam_mem_gammaBox ha.1.1.1 hb_pos,
        fun r => (lam_natAbs_le a S r).trans_lt (ha.1.1.2.1 r),
        fun u v huv => (Nat.add_le_add (lam_natAbs_le _ _ u) (lam_natAbs_le _ _ v)).trans (ha.1.1.2.2.1 u v huv),
        fun u v w huv huw hvw =>
          (Nat.add_le_add (Nat.add_le_add (lam_natAbs_le _ _ u) (lam_natAbs_le _ _ v))
            (lam_natAbs_le _ _ w)).trans (ha.1.1.2.2.2.1 u v w huv huw hvw),
        fun T hT => (Finset.sum_le_sum fun r _ => lam_natAbs_le a S r).trans (ha.1.1.2.2.2.2 T hT)⟩,
        fun hA => by omega⟩
    refine ⟨b, hb_D3, fun z hz haz => ?_⟩
    rw [l1Distance_comm] at haz ⊢
    let Sd := S.filter (isCloser a z)
    let Si := S.filter (fun r => ¬ isCloser a z r)
    have htot : Sd.card + Si.card = 3 := by
      rw [card_filter_add_not, hS_card]
    by_cases h2 : 2 ≤ Sd.card
    · have hmast := l1Distance_lam_master a z S hS_ne
      dsimp only [b, Sd, Si] at *; omega
    · by_cases h1 : Sd.card = 1
      · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
        have hp_mem : p ∈ Sd := by rw [hp_eq]; exact Finset.mem_singleton_self p
        have hpS : p ∈ S := (Finset.mem_filter.mp hp_mem).1
        have hpc : isCloser a z p := (Finset.mem_filter.mp hp_mem).2
        have hother : ∀ r ∈ S.erase p, ¬ isCloser a z r := by
          intro r hr hc
          have hrm : r ∈ Sd := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hr, hc⟩
          rw [hp_eq, Finset.mem_singleton] at hrm
          exact (Finset.mem_erase.mp hr).1 hrm
        have hsing := l1Distance_lam_single_closer a z S hS_ne p hpS hpc hother
        have hcard_er : (S.erase p).card = 2 := by rw [Finset.card_erase_of_mem hpS, hS_card]
        have hsum_er : (a p).natAbs + ∑ r ∈ S.erase p, (a r).natAbs = t - 2 := by
          rw [Finset.add_sum_erase S (fun r => (a r).natAbs) hpS, hS_sum]
        have hzn : l1Norm z ≤ t := hz.1.1.1
        have hap_lt : (a p).natAbs < t / 2 := ha.1.1.2.1 p
        -- `d(z, b) ≤ 2 * |a p| + 4`; if `> t`, then `|a p| = t/2 - 1`:
        by_cases hle : 2 * (a p).natAbs + 4 ≤ t
        · dsimp only [b]; omega
        · obtain ⟨q1, q2, hq12, hq_eq⟩ := Finset.card_eq_two.mp hcard_er
          have hq1_mem : q1 ∈ S.erase p := by rw [hq_eq]; exact Finset.mem_insert_self ..
          have hq2_mem : q2 ∈ S.erase p := by rw [hq_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self ..)
          have hsum2 : ∑ r ∈ S.erase p, (a r).natAbs = (a q1).natAbs + (a q2).natAbs := by
            rw [hq_eq, Finset.sum_pair hq12]
          have hpair1 := ha.1.1.2.2.1 p q1 (Finset.mem_erase.mp hq1_mem).1.symm
          have hpair2 := ha.1.1.2.2.1 p q2 (Finset.mem_erase.mp hq2_mem).1.symm
          omega
      · -- `Sd.card = 0`: `∑_{r ∈ S} |z r| ≤ t - 2` (by `D1` triple bound!) and `≥ ∑_{r ∈ S} |a r| = t - 2` ⇒ `z = a` on `S`, `∑_{r ∉ S} |z r| ≤ 2` ⇒ `d(z, b) ≤ 6 ≤ t`!
        have hSd0 : Sd = ∅ := Finset.card_eq_zero.mp (by omega)
        have hge : ∀ r ∈ S, (a r).natAbs ≤ (z r).natAbs := fun r hr => by
          have hnot : ¬ isCloser a z r := fun hc => by
            have : r ∈ Sd := Finset.mem_filter.mpr ⟨hr, hc⟩
            rw [hSd0] at this; exact Finset.notMem_empty r this
          exact (shrink1_dist_not_dec (a r) (z r) (hS_ne r hr) hnot).1
        obtain ⟨u, v, w, huv, huw, hvw, hS_eq3⟩ := Finset.card_eq_three.mp hS_card
        have hSz_le : ∑ r ∈ S, (z r).natAbs ≤ t - 2 := by
          rw [hS_eq3, Finset.sum_insert (by simp [huv, huw]), Finset.sum_pair hvw]
          have := hz.1.2.2.2.1 u v w huv huw hvw; omega
        have hSz_eq : ∑ r ∈ S, (z r).natAbs = ∑ r ∈ S, (a r).natAbs := by
          have := Finset.sum_le_sum hge; omega
        have hza_S : ∀ r ∈ S, z r = a r := fun r hr => by
          have hnot : ¬ isCloser a z r := fun hc => by
            have : r ∈ Sd := Finset.mem_filter.mpr ⟨hr, hc⟩
            rw [hSd0] at this; exact Finset.notMem_empty r this
          have heq_abs : (z r).natAbs = (a r).natAbs := by
            by_contra hne
            have := Finset.sum_lt_sum hge ⟨r, hr, lt_of_le_of_ne (hge r hr) (Ne.symm hne)⟩
            omega
          exact same_of_not_closer_eq (hS_ne r hr) hnot heq_abs
        have hrest_z : ∑ r ∈ Finset.univ \ S, (z r).natAbs ≤ 2 := by
          have hnorm : ∑ r ∈ S, (z r).natAbs + ∑ r ∈ Finset.univ \ S, (z r).natAbs = l1Norm z :=
            (sum_split_compl S (fun r => (z r).natAbs)).symm
          have := hz.1.1.1; omega
        have hdist : l1Distance z b ≤ 3 + (∑ r ∈ Finset.univ \ S, (z r).natAbs) +
            ∑ r ∈ Finset.univ \ S, (a r).natAbs := by
          unfold l1Distance
          rw [sum_split_compl S (fun r => (z r - b r).natAbs)]
          have h1 : ∑ r ∈ S, (z r - b r).natAbs = 3 := by
            have hpt : ∀ r ∈ S, (z r - b r).natAbs = 1 := fun r hr => by
              rw [hza_S r hr]; unfold b lam; rw [if_pos hr]
              have := hS_ne r hr; unfold shrink1; split_ifs <;> omega
            rw [Finset.sum_congr rfl hpt, Finset.sum_const, hS_card, smul_eq_mul, mul_one]
          have h2 : ∑ r ∈ Finset.univ \ S, (z r - b r).natAbs ≤
              (∑ r ∈ Finset.univ \ S, (z r).natAbs) + ∑ r ∈ Finset.univ \ S, (a r).natAbs := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun r hr => ?_
            dsimp only [b]; rw [lam_apply_not_mem a S (Finset.mem_sdiff.mp hr).2]
            omega
          omega
        omega
  obtain ⟨h1⟩ := hStep1
  obtain ⟨h2⟩ := hStep2
  exact ⟨SDR.trans hD2_D1 hD3_D2 h1 h2⟩

/-- **Theorems 3.15 & 3.16**: Every link `GammaBox n t lo hi` with `1 ≤ hi (n - 1)` is contractible
to a single vertex `c ∈ GammaBox n t lo hi` for all 12 `(n, t)` pairs of `H1`. -/
theorem gammaBox_contractible (n t : ℕ) (lo hi : Fin n → ℕ)
    (hn4 : 4 ≤ n) (hn6 : n ≤ 5 ∨ n = 6 ∧ 10 ≤ t) (hnt : n ≤ t) (hup : 2 * t < n * (n - 1))
    (hhi_last : 1 ≤ hi ⟨n - 1, by omega⟩) :
    ∃ c ∈ GammaBox n t lo hi, Nonempty (SDR n t (GammaBox n t lo hi) {c}) := by
  have ht4 : 4 ≤ t := by omega
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlast_pos : ∀ x ∈ GammaBox n t lo hi, 0 ≤ x last := fun x hx =>
    antiLexPos_last_nonneg x hx.2.1 (by omega)
  obtain ⟨h33⟩ := dismantle_coord_le_half (n := n) (t := t) lo hi (by omega)
  obtain ⟨h35⟩ := dismantle_pair_le_ceil_half (n := n) (t := t) lo hi ht4
  obtain ⟨h36⟩ := dismantle_coord_lt_half (n := n) (t := t) lo hi ht4
  let G3 : Set (Lattice n) := {x ∈ GammaBox n t lo hi | ∀ i, (x i).natAbs ≤ t / 2}
  let G5 : Set (Lattice n) :=
    {x ∈ GammaBox n t lo hi | (∀ i, (x i).natAbs ≤ t / 2) ∧
      ∀ i j : Fin n, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2}
  let G6 : Set (Lattice n) :=
    {x ∈ GammaBox n t lo hi | (∀ i, (x i).natAbs < t / 2) ∧
      ∀ i j : Fin n, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2}
  have hG3_sub : G3 ⊆ GammaBox n t lo hi := fun x hx => hx.1
  have hG5_sub : G5 ⊆ G3 := fun x hx => ⟨hx.1, hx.2.1⟩
  have hG6_G5 : G6 ⊆ G5 := fun x hx => ⟨hx.1, fun i => (hx.2.1 i).le, hx.2.2⟩
  have hG6_sub : G6 ⊆ GammaBox n t lo hi := fun x hx => hx.1
  have htoG6 : SDR n t (GammaBox n t lo hi) G6 :=
    SDR.trans hG3_sub (hG6_G5.trans hG5_sub) h33 (SDR.trans hG5_sub hG6_G5 h35 h36)
  -- Split into `n = 4`, `n = 5`, `n = 6`
  have hncases : n = 4 ∨ n = 5 ∨ (n = 6 ∧ 10 ≤ t) := by omega
  rcases hncases with rfl | rfl | ⟨rfl, ht10⟩
  · -- `n = 4`: `t ∈ {4, 5}`, `G6` is already a cone with apex `basisVec last`!
    have ht5 : t ≤ 5 := by omega
    let c : Lattice 4 := basisVec last
    have hc_box : c ∈ GammaBox 4 t lo hi := basisVec_mem_gammaBox (by omega) last hhi_last
    have hc_G6 : c ∈ G6 := by
      refine ⟨hc_box, fun i => ?_, fun i j hij => ?_⟩
      · unfold c basisVec; split_ifs <;> omega
      · unfold c basisVec; split_ifs <;> omega
    have hcone : SDR 4 t G6 {c} := SDR.cone c hc_G6 fun z hz => by
      have hz_le1 : ∀ i : Fin 4, (z i).natAbs ≤ 1 := fun i => by have := hz.2.1 i; omega
      have hzl : 0 ≤ z last := hlast_pos z hz.1
      unfold l1Distance c basisVec
      have hpt : ∀ i : Fin 4, (z i - if i = last then 1 else 0).natAbs ≤ 1 := by
        intro i; have := hz_le1 i
        split_ifs with hil
        · subst hil; omega
        · omega
      calc ∑ i : Fin 4, (z i - if i = last then 1 else 0).natAbs ≤ ∑ _i : Fin 4, (1 : ℕ) :=
            Finset.sum_le_sum fun i _ => hpt i
        _ = 4 := by simp
        _ ≤ t := ht4
    exact ⟨c, hc_box, ⟨SDR.trans hG6_sub (Set.singleton_subset_iff.mpr hc_G6) htoG6 hcone⟩⟩
  · -- `n = 5`: `5 ≤ t ≤ 9`, use Lemmas 3.8 + 3.11 -> cone with apex `basisVec last`!
    have ht5 : 5 ≤ t := by omega
    obtain ⟨h38⟩ := dismantle_triple_le_sub_two (n := 5) (t := t) lo hi ht5
    obtain ⟨h311⟩ := dismantle_quad_le_sub_one (n := 5) (t := t) lo hi ht5
    let G8 : Set (Lattice 5) :=
      {x ∈ GammaBox 5 t lo hi | (∀ i, (x i).natAbs < t / 2) ∧
        (∀ i j : Fin 5, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2) ∧
        ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
          (x i).natAbs + (x j).natAbs + (x k).natAbs ≤ t - 2}
    let G11 : Set (Lattice 5) :=
      {x ∈ GammaBox 5 t lo hi | (∀ i, (x i).natAbs < t / 2) ∧
        (∀ i j : Fin 5, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2) ∧
        (∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
          (x i).natAbs + (x j).natAbs + (x k).natAbs ≤ t - 2) ∧
        ∀ S : Finset (Fin 5), S.card = 4 → ∑ r ∈ S, (x r).natAbs ≤ t - 1}
    have hG8_G6 : G8 ⊆ G6 := fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩
    have hG11_G8 : G11 ⊆ G8 := fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
    have hG11_sub : G11 ⊆ G6 := hG11_G8.trans hG8_G6
    have htoG11 : SDR 5 t (GammaBox 5 t lo hi) G11 :=
      SDR.trans hG6_sub hG11_sub htoG6 (SDR.trans hG8_G6 hG11_G8 h38 h311)
    let c : Lattice 5 := basisVec last
    have hc_box : c ∈ GammaBox 5 t lo hi := basisVec_mem_gammaBox (by omega) last hhi_last
    have hc_G11 : c ∈ G11 := by
      refine ⟨hc_box, fun i => ?_, fun i j hij => ?_, fun i j k hij hik hjk => ?_, fun S _ => ?_⟩
      · unfold c basisVec; split_ifs <;> omega
      · unfold c basisVec; split_ifs <;> omega
      · unfold c basisVec; split_ifs <;> omega
      · exact (Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans
          (by change l1Norm c ≤ t - 1; rw [basisVec_l1Norm]; omega)
    have hcone : SDR 5 t G11 {c} := SDR.cone c hc_G11 fun z hz => by
      have hzl : 0 ≤ z last := hlast_pos z hz.1
      unfold l1Distance c basisVec
      rw [← Finset.add_sum_erase Finset.univ (fun i => (z i - if i = last then 1 else 0).natAbs) (Finset.mem_univ last)]
      rw [if_pos rfl]
      have hrest : ∑ i ∈ Finset.univ.erase last, (z i - if i = last then 1 else 0).natAbs =
          ∑ i ∈ Finset.univ.erase last, (z i).natAbs := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_neg (Finset.mem_erase.mp hi).1, sub_zero]
      rw [hrest]
      by_cases hpos : 0 < z last
      · have hsum := sum_sub_l1Norm_erase z last
        have hnorm := hz.1.1
        omega
      · have hz0 : z last = 0 := by omega
        have hcard4 : (Finset.univ.erase last : Finset (Fin 5)).card = 4 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
        have h4 := hz.2.2.2.2 (Finset.univ.erase last) hcard4
        rw [hz0]; omega
    exact ⟨c, hc_box, ⟨SDR.trans (hG11_sub.trans hG6_sub) (Set.singleton_subset_iff.mpr hc_G11) htoG11 hcone⟩⟩
  · -- `n = 6, 10 ≤ t`: use Lemmas 3.8 + 3.11 + 3.12 -> cone with apex `e_4 + e_5` or `e_5`!
    obtain ⟨h38⟩ := dismantle_triple_le_sub_two (n := 6) (t := t) lo hi (by omega)
    obtain ⟨h311⟩ := dismantle_quad_le_sub_one (n := 6) (t := t) lo hi (by omega)
    obtain ⟨h312⟩ := dismantle_quad_le_sub_two (n := 6) (t := t) lo hi ht10
    let G8 : Set (Lattice 6) :=
      {x ∈ GammaBox 6 t lo hi | (∀ i, (x i).natAbs < t / 2) ∧
        (∀ i j : Fin 6, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2) ∧
        ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
          (x i).natAbs + (x j).natAbs + (x k).natAbs ≤ t - 2}
    let G11 : Set (Lattice 6) :=
      {x ∈ GammaBox 6 t lo hi | (∀ i, (x i).natAbs < t / 2) ∧
        (∀ i j : Fin 6, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2) ∧
        (∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
          (x i).natAbs + (x j).natAbs + (x k).natAbs ≤ t - 2) ∧
        ∀ S : Finset (Fin 6), S.card = 4 → ∑ r ∈ S, (x r).natAbs ≤ t - 1}
    let G12 : Set (Lattice 6) :=
      {x ∈ GammaBox 6 t lo hi | (∀ i, (x i).natAbs < t / 2) ∧
        (∀ i j : Fin 6, i ≠ j → (x i).natAbs + (x j).natAbs ≤ (t + 1) / 2) ∧
        (∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
          (x i).natAbs + (x j).natAbs + (x k).natAbs ≤ t - 2) ∧
        (∀ S : Finset (Fin 6), S.card = 4 → ∑ r ∈ S, (x r).natAbs ≤ t - 1) ∧
        ¬ (l1Norm x = t - 1 ∧ (Finset.univ.filter fun r : Fin 6 => x r ≠ 0).card = 4)}
    have hG8_G6 : G8 ⊆ G6 := fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩
    have hG11_G8 : G11 ⊆ G8 := fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
    have hG12_G11 : G12 ⊆ G11 := fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1⟩
    have hG12_sub : G12 ⊆ G6 := (hG12_G11.trans hG11_G8).trans hG8_G6
    have htoG12 : SDR 6 t (GammaBox 6 t lo hi) G12 :=
      SDR.trans hG6_sub hG12_sub htoG6
        (SDR.trans hG8_G6 (hG12_G11.trans hG11_G8) h38 (SDR.trans hG11_G8 hG12_G11 h311 h312))
    let idx4 : Fin 6 := ⟨4, by omega⟩
    let idx5 : Fin 6 := ⟨5, by omega⟩
    have h45_ne : idx4 ≠ idx5 := Fin.ne_of_val_ne (by change (4 : ℕ) ≠ 5; omega)
    have hhi_idx5 : 1 ≤ hi idx5 := hhi_last
    -- Key helper for `n = 6`: if `z ∈ G12` and `z idx4 = 0` and `z idx5 = 0`, then `l1Norm z ≤ t - 2`!
    have hzero45_le : ∀ z ∈ G12, z idx4 = 0 → z idx5 = 0 → l1Norm z ≤ t - 2 := by
      intro z hz hz4 hz5
      let S4 : Finset (Fin 6) := Finset.univ \ {idx4, idx5}
      have hS4_card : S4.card = 4 := by
        dsimp only [S4]
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_pair h45_ne]
      have hS4_sum : ∑ r ∈ S4, (z r).natAbs = l1Norm z := by
        unfold l1Norm
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
        have hrm : r ∈ ({idx4, idx5} : Finset (Fin 6)) := by
          by_contra hn; exact hr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hn⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hrm
        rcases hrm with rfl | rfl <;> simp [hz4, hz5]
      have hle1 : l1Norm z ≤ t - 1 := by rw [← hS4_sum]; exact hz.2.2.2.2.1 S4 hS4_card
      by_contra hgt
      have hnorm_eq : l1Norm z = t - 1 := by omega
      let suppz : Finset (Fin 6) := Finset.univ.filter fun r => z r ≠ 0
      have hsupp_sub : suppz ⊆ S4 := fun r hr => by
        have hne : z r ≠ 0 := (Finset.mem_filter.mp hr).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hne (e ▸ hz4), fun e => hne (e ▸ hz5)⟩
      have hcard_le : suppz.card ≤ 4 := (Finset.card_le_card hsupp_sub).trans hS4_card.le
      rcases lt_or_eq_of_le hcard_le with hlt4 | heq4
      · -- `suppz.card ≤ 3`: then `l1Norm z ≤ t - 2` by triple bound!
        have hsupp_sum : ∑ r ∈ suppz, (z r).natAbs = l1Norm z := by
          unfold l1Norm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
          simp only [suppz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr
          rw [hr]; rfl
        have hlt3_le : ∑ r ∈ suppz, (z r).natAbs ≤ t - 2 := by
          have hc3 : suppz.card = 0 ∨ suppz.card = 1 ∨ suppz.card = 2 ∨ suppz.card = 3 := by omega
          rcases hc3 with hc | hc | hc | hc
          · rw [Finset.card_eq_zero.mp hc]; simp
          · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc
            rw [hu, Finset.sum_singleton]; have := hz.2.1 u; omega
          · obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hc
            rw [huv_eq, Finset.sum_pair huv]; have := hz.2.2.1 u v huv; omega
          · obtain ⟨u, v, w, huv, huw, hvw, h3_eq⟩ := Finset.card_eq_three.mp hc
            rw [h3_eq, Finset.sum_insert (by simp [huv, huw]), Finset.sum_pair hvw]
            have := hz.2.2.2.1 u v w huv huw hvw; omega
        omega
      · exact hz.2.2.2.2.2 ⟨hnorm_eq, heq4⟩
    by_cases hhi4 : 1 ≤ hi idx4
    · -- Cone with apex `w = e_4 + e_5`
      let w : Lattice 6 := fun j => if j = idx4 ∨ j = idx5 then 1 else 0
      have hw_norm : l1Norm w = 2 := by
        unfold l1Norm w
        calc ∑ i : Fin 6, (if i = idx4 ∨ i = idx5 then (1 : ℤ) else 0).natAbs
            = ∑ i ∈ ({idx4, idx5} : Finset (Fin 6)), (if i = idx4 ∨ i = idx5 then (1 : ℤ) else 0).natAbs := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              rw [if_neg (by tauto)]; rfl
          _ = 2 := by
              rw [Finset.sum_pair h45_ne]
              simp
      have hw_box : w ∈ GammaBox 6 t lo hi := by
        refine ⟨by rw [hw_norm]; omega, ⟨idx5, by simp [w], fun j hj => ?_⟩, fun j => ?_⟩
        · have hjlt : j.1 < 6 := j.2
          have h5 : idx5.1 = 5 := rfl
          have hgt : idx5.1 < j.1 := hj
          omega
        · unfold w
          split_ifs with h
          · rcases h with rfl | rfl <;> omega
          · omega
      have hw_G12 : w ∈ G12 := by
        refine ⟨hw_box, fun i => ?_, fun i j hij => ?_, fun i j k hij hik hjk => ?_,
          fun S _ => (Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans
            (by change l1Norm w ≤ t - 1; rw [hw_norm]; omega),
          fun hA => by rw [hw_norm] at hA; omega⟩
        · unfold w; split_ifs <;> omega
        · unfold w; split_ifs <;> omega
        · unfold w; split_ifs <;> omega
      have hcone : SDR 6 t G12 {w} := SDR.cone w hw_G12 fun z hz => by
        have hsplit : ∀ f : Fin 6 → ℕ,
            ∑ r : Fin 6, f r = f idx4 + f idx5 + ∑ r ∈ Finset.univ \ {idx4, idx5}, f r := fun f => by
          rw [sum_split_compl ({idx4, idx5} : Finset (Fin 6)) f, Finset.sum_pair h45_ne]
        have hrest_eq : ∑ r ∈ Finset.univ \ {idx4, idx5}, (z r - w r).natAbs =
            ∑ r ∈ Finset.univ \ {idx4, idx5}, (z r).natAbs := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hnot := (Finset.mem_sdiff.mp hr).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          unfold w; rw [if_neg (by tauto), sub_zero]
        have hw4 : w idx4 = 1 := if_pos (Or.inl rfl)
        have hw5 : w idx5 = 1 := if_pos (Or.inr rfl)
        have hnorm_split := hsplit (fun r => (z r).natAbs)
        have hdist_split := hsplit (fun r => (z r - w r).natAbs)
        unfold l1Distance; rw [hdist_split, hrest_eq, hw4, hw5]
        have hz5_ge : 0 ≤ z idx5 := hlast_pos z hz.1
        have hzn : l1Norm z ≤ t := hz.1.1
        unfold l1Norm at hzn
        by_cases hz5 : 0 < z idx5
        · omega
        · have hz5_0 : z idx5 = 0 := by omega
          have hz4_ge : 0 ≤ z idx4 := antiLexPos_of_hi_zero hz.1.2.1 fun j hj => by
            have hjlt : j.1 < 6 := j.2
            have h4 : idx4.1 = 4 := rfl
            have h5 : idx5.1 = 5 := rfl
            have hgt : idx4.1 < j.1 := hj
            have hj5 : j = idx5 := Fin.ext (by omega)
            rw [hj5]; exact hz5_0
          by_cases hz4 : 0 < z idx4
          · omega
          · have hz4_0 : z idx4 = 0 := by omega
            have hle2 := hzero45_le z hz hz4_0 hz5_0
            unfold l1Norm at hle2
            omega
      exact ⟨w, hw_box, ⟨SDR.trans (hG12_sub.trans hG6_sub) (Set.singleton_subset_iff.mpr hw_G12) htoG12 hcone⟩⟩
    · -- `hi idx4 = 0`: cone with apex `p = e_5`!
      have hhi4_0 : hi idx4 = 0 := by omega
      let p : Lattice 6 := basisVec idx5
      have hp_box : p ∈ GammaBox 6 t lo hi := basisVec_mem_gammaBox (by omega) idx5 hhi_idx5
      have hp_G12 : p ∈ G12 := by
        refine ⟨hp_box, fun i => ?_, fun i j hij => ?_, fun i j k hij hik hjk => ?_,
          fun S _ => (Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans
            (by change l1Norm p ≤ t - 1; rw [basisVec_l1Norm]; omega),
          fun hA => by rw [basisVec_l1Norm] at hA; omega⟩
        · unfold p basisVec; split_ifs <;> omega
        · unfold p basisVec; split_ifs <;> omega
        · unfold p basisVec; split_ifs <;> omega
      have hcone : SDR 6 t G12 {p} := SDR.cone p hp_G12 fun z hz => by
        have hz5_ge : 0 ≤ z idx5 := hlast_pos z hz.1
        unfold l1Distance p basisVec
        rw [← Finset.add_sum_erase Finset.univ (fun i => (z i - if i = idx5 then 1 else 0).natAbs) (Finset.mem_univ idx5)]
        rw [if_pos rfl]
        have hrest : ∑ i ∈ Finset.univ.erase idx5, (z i - if i = idx5 then 1 else 0).natAbs =
            ∑ i ∈ Finset.univ.erase idx5, (z i).natAbs := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [if_neg (Finset.mem_erase.mp hi).1, sub_zero]
        rw [hrest]
        have hsum := sum_sub_l1Norm_erase z idx5
        have hzn := hz.1.1
        by_cases hz5 : 0 < z idx5
        · omega
        · have hz5_0 : z idx5 = 0 := by omega
          have hz4_ge : 0 ≤ z idx4 := antiLexPos_of_hi_zero hz.1.2.1 fun j hj => by
            have hjlt : j.1 < 6 := j.2
            have h4 : idx4.1 = 4 := rfl
            have h5 : idx5.1 = 5 := rfl
            have hgt : idx4.1 < j.1 := hj
            have hj5 : j = idx5 := Fin.ext (by omega)
            rw [hj5]; exact hz5_0
          have hz4_le : z idx4 ≤ 0 := by have := (hz.1.2.2 idx4).2; omega
          have hz4_0 : z idx4 = 0 := by omega
          have hle2 := hzero45_le z hz hz4_0 hz5_0
          omega
      exact ⟨p, hp_box, ⟨SDR.trans (hG12_sub.trans hG6_sub) (Set.singleton_subset_iff.mpr hp_G12) htoG12 hcone⟩⟩

end Dismantling

/-! ## Part 3: Box Face Peeling, Symmetries, and Final Assembly -/

section BoxPeeling

/-- Axis-aligned rectangular box `∏_i [lo i, hi i]`. -/
def RectBox {n : ℕ} (lo hi : Fin n → ℤ) : Set (Lattice n) :=
  {x | ∀ i, lo i ≤ x i ∧ x i ≤ hi i}

/-- Peeling the bottom face on the last coordinate of any `RectBox lo hi` with `lo last < hi last`. -/
lemma peel_last_face {n t : ℕ} (lo hi : Fin n → ℤ)
    (hn4 : 4 ≤ n) (hn6 : n ≤ 5 ∨ n = 6 ∧ 10 ≤ t) (hnt : n ≤ t) (hup : 2 * t < n * (n - 1))
    (_hle : ∀ i, lo i ≤ hi i)
    (hstrict : lo ⟨n - 1, by omega⟩ < hi ⟨n - 1, by omega⟩) :
    Nonempty (SDR n t (RectBox lo hi)
      (RectBox (Function.update lo ⟨n - 1, by omega⟩ (lo ⟨n - 1, by omega⟩ + 1)) hi)) := by
  classical
  let last : Fin n := ⟨n - 1, by omega⟩
  let lo' : Fin n → ℤ := Function.update lo last (lo last + 1)
  let Fset : Finset (Lattice n) :=
    (Finset.Icc lo hi).filter fun x => x last = lo last
  let r : Lattice n → Lattice n → Prop := fun x y => antiLex x y ∨ x = y
  have hr_trans : IsTrans (Lattice n) r := ⟨fun a b c hab hbc => by
    rcases hab with hab | rfl
    · rcases hbc with hbc | rfl
      · exact Or.inl (antiLex_trans hab hbc)
      · exact Or.inl hab
    · exact hbc⟩
  have hr_anti : Std.Antisymm r := ⟨fun a b hab hba => by
    rcases hab with hab | rfl
    · rcases hba with hba | rfl
      · exact absurd hba (antiLex_asymm hab)
      · rfl
    · rfl⟩
  have hr_total : Std.Total r := ⟨fun a b => by
    rcases antiLex_trichotomous a b with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl h)⟩
  let xs : List (Lattice n) := Fset.sort r
  have hxs_nodup : xs.Nodup := Fset.sort_nodup r
  have hxs_mem : ∀ y, y ∈ xs ↔ y ∈ Fset := fun y => Fset.mem_sort r
  have hxs_pair : xs.Pairwise r := Fset.pairwise_sort r
  have hxs_disj : ∀ x ∈ xs, x ∉ RectBox lo' hi := by
    intro x hx hmem
    have hxF := (hxs_mem x).mp hx
    have hxeq : x last = lo last := (Finset.mem_filter.mp hxF).2
    have hxge : lo' last ≤ x last := (hmem last).1
    simp only [lo', Function.update_self] at hxge
    omega
  have hunion : RectBox lo' hi ∪ {y | y ∈ xs} = RectBox lo hi := by
    ext y
    simp only [Set.mem_union, Set.mem_ofPred_eq, hxs_mem, Fset, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro (h | ⟨⟨h1, h2⟩, _⟩)
      · intro i
        by_cases hil : i = last
        · subst hil
          have := h last; simp only [lo', Function.update_self] at this; omega
        · have := h i; simp only [lo', Function.update_of_ne hil] at this; exact this
      · intro i; exact ⟨h1 i, h2 i⟩
    · intro hy
      by_cases hyl : y last = lo last
      · exact Or.inr ⟨⟨fun i => (hy i).1, fun i => (hy i).2⟩, hyl⟩
      · left
        intro i
        by_cases hil : i = last
        · subst hil; simp only [lo', Function.update_self]; have := hy last; omega
        · simp only [lo', Function.update_of_ne hil]; exact hy i
  rw [← hunion]
  refine nonempty_sdr_peel_list xs (RectBox lo' hi) hxs_disj hxs_nodup ?_
  intro k hk
  let x : Lattice n := xs[k]
  let V_k : Set (Lattice n) := RectBox lo' hi ∪ {y | y ∈ xs.drop (k + 1)}
  have hx_mem : x ∈ Fset := (hxs_mem x).mp (List.getElem_mem hk)
  have hx_box : x ∈ RectBox lo hi := fun i =>
    ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hx_mem).1).1 i,
     (Finset.mem_Icc.mp (Finset.mem_filter.mp hx_mem).1).2 i⟩
  have hx_last : x last = lo last := (Finset.mem_filter.mp hx_mem).2
  -- Key characterization: `y ∈ V_k ↔ y ∈ RectBox lo hi ∧ antiLex x y`
  have hVk_iff : ∀ y, y ∈ V_k ↔ y ∈ RectBox lo hi ∧ antiLex x y := by
    intro y
    constructor
    · rintro (hy | hy)
      · have hy_box : y ∈ RectBox lo hi := by
          rw [← hunion]; exact Or.inl hy
        have hyl : lo last + 1 ≤ y last := by
          have := (hy last).1; simpa [lo'] using this
        refine ⟨hy_box, ⟨last, by dsimp only; omega, fun j hj => ?_⟩⟩
        have hjlt : j.1 < n := j.2
        have hlast_val : last.1 = n - 1 := rfl
        have hgt : last.1 < j.1 := hj
        omega
      · change y ∈ xs.drop (k + 1) at hy
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hy
        have hlt : k < k + 1 + m := by omega
        have hlen : k + 1 + m < xs.length := by simp at hm; omega
        have hget : (xs.drop (k + 1))[m] = xs[k + 1 + m] := List.getElem_drop
        rw [hget]
        have hbox : xs[k + 1 + m] ∈ RectBox lo hi := by
          rw [← hunion]; exact Or.inr (List.getElem_mem hlen)
        have hrel : r x xs[k + 1 + m] := List.pairwise_iff_getElem.mp hxs_pair k (k + 1 + m) hk hlen hlt
        have hne : x ≠ xs[k + 1 + m] := fun heq => by
          have := (List.nodup_iff_injective_getElem.mp hxs_nodup) (a₁ := ⟨k, hk⟩) (a₂ := ⟨k + 1 + m, hlen⟩) heq
          simp at this; omega
        exact ⟨hbox, hrel.resolve_right hne⟩
    · rintro ⟨hy_box, hxy⟩
      by_cases hyl : y last = lo last
      · right
        have hyF : y ∈ Fset := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨fun i => (hy_box i).1, fun i => (hy_box i).2⟩, hyl⟩
        obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp ((hxs_mem y).mpr hyF)
        have hkl : k < l := by
          by_contra hle_lk; push Not at hle_lk
          rcases lt_or_eq_of_le hle_lk with hlt | rfl
          · have hrel := List.pairwise_iff_getElem.mp hxs_pair l k hl hk hlt
            rcases hrel with h1 | h2
            · exact antiLex_asymm hxy h1
            · rw [h2] at hxy; exact antiLex_irrefl x hxy
          · exact antiLex_irrefl x hxy
        change xs[l] ∈ xs.drop (k + 1)
        refine List.mem_iff_getElem.mpr ⟨l - (k + 1), by simp; omega, ?_⟩
        rw [List.getElem_drop]
        congr 1; omega
      · left
        intro i
        by_cases hil : i = last
        · subst hil; simp only [lo', Function.update_self]; have := hy_box last; omega
        · simp only [lo', Function.update_of_ne hil]; exact hy_box i
  -- Translate by `e y = y + x`
  let l_x : Fin n → ℕ := fun i => (x i - lo i).toNat
  let u_x : Fin n → ℕ := fun i => (hi i - x i).toNat
  have hu_last : 1 ≤ u_x last := by
    have hstrict' : lo last < hi last := hstrict
    dsimp [u_x]; omega
  obtain ⟨c₀, hc₀_mem, ⟨hG⟩⟩ := gammaBox_contractible n t l_x u_x hn4 hn6 hnt hup hu_last
  let e : Lattice n ≃ Lattice n :=
    { toFun := fun y i => y i + x i
      invFun := fun y i => y i - x i
      left_inv := fun y => funext fun i => by change (y i + x i) - x i = y i; omega
      right_inv := fun y => funext fun i => by change (y i - x i) + x i = y i; omega }
  have he_dist : ∀ u v, l1Distance (e u) (e v) = l1Distance u v := fun u v => by
    unfold l1Distance; refine Finset.sum_congr rfl fun i _ => ?_
    change ((u i + x i) - (v i + x i)).natAbs = (u i - v i).natAbs
    omega
  have himg : e '' GammaBox n t l_x u_x = {y ∈ V_k | l1Distance x y ≤ t} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, hVk_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hbox : e z ∈ RectBox lo hi := fun i => by
        have h1 := hz.2.2 i
        have h2 := hx_box i
        change lo i ≤ z i + x i ∧ z i + x i ≤ hi i
        dsimp [l_x, u_x] at h1
        omega
      have hpos : antiLex x (e z) := by
        obtain ⟨i, hi, hhi⟩ := hz.2.1
        exact ⟨i, by change 0 < (z i + x i) - x i; omega,
          fun j hj => by change (z j + x j) - x j = 0; have := hhi j hj; omega⟩
      have hdist : l1Distance x (e z) ≤ t := by
        have h1 : l1Distance x (e z) = l1Norm z := by
          unfold l1Distance l1Norm
          refine Finset.sum_congr rfl fun i _ => ?_
          change (x i - (z i + x i)).natAbs = (z i).natAbs
          omega
        rw [h1]; exact hz.1
      exact ⟨⟨hbox, hpos⟩, hdist⟩
    · rintro ⟨⟨hy_box, hxy⟩, hdist⟩
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      refine ⟨?_, hxy, fun i => ?_⟩
      · have h1 : l1Norm (e.symm y) = l1Distance x y := by
          unfold l1Norm l1Distance
          refine Finset.sum_congr rfl fun i _ => ?_
          change (y i - x i).natAbs = (x i - y i).natAbs
          omega
        rw [h1]; exact hdist
      · have h1 := hy_box i
        have h2 := hx_box i
        change -(l_x i : ℤ) ≤ y i - x i ∧ y i - x i ≤ (u_x i : ℤ)
        dsimp [l_x, u_x]
        omega
  have he_sing : e '' {c₀} = {e c₀} := Set.image_singleton
  have hc_in : e c₀ ∈ {y ∈ V_k | l1Distance x y ≤ t} := by
    rw [← himg]; exact ⟨c₀, hc₀_mem, rfl⟩
  refine ⟨e c₀, hc_in.1, hc_in.2, ?_⟩
  have htr := SDR.equiv e he_dist hG
  rw [himg, he_sing] at htr
  exact ⟨htr⟩

/-- Coordinate-swap isometry of `Lattice n`. -/
def swapEquiv {n : ℕ} (i j : Fin n) : Lattice n ≃ Lattice n where
  toFun := fun x k => x (Equiv.swap i j k)
  invFun := fun x k => x (Equiv.swap i j k)
  left_inv := fun x => funext fun k => by simp
  right_inv := fun x => funext fun k => by simp

lemma swapEquiv_dist {n : ℕ} (i j : Fin n) (x y : Lattice n) :
    l1Distance (swapEquiv i j x) (swapEquiv i j y) = l1Distance x y := by
  unfold l1Distance swapEquiv
  exact Equiv.sum_comp (Equiv.swap i j) fun k => (x k - y k).natAbs

/-- Single-axis sign-flip isometry of `Lattice n`. -/
def flipEquiv {n : ℕ} (i : Fin n) : Lattice n ≃ Lattice n where
  toFun := fun x k => if k = i then -x k else x k
  invFun := fun x k => if k = i then -x k else x k
  left_inv := fun x => funext fun k => by dsimp only; split_ifs <;> simp
  right_inv := fun x => funext fun k => by dsimp only; split_ifs <;> simp

lemma flipEquiv_dist {n : ℕ} (i : Fin n) (x y : Lattice n) :
    l1Distance (flipEquiv i x) (flipEquiv i y) = l1Distance x y := by
  unfold l1Distance
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [flipEquiv, Equiv.coe_fn_mk]
  split_ifs <;> omega

/-- Peeling the bottom face on ANY coordinate `i : Fin n` with `lo i < hi i`. -/
lemma peel_axis_lo {n t : ℕ} (lo hi : Fin n → ℤ) (i : Fin n)
    (hn4 : 4 ≤ n) (hn6 : n ≤ 5 ∨ n = 6 ∧ 10 ≤ t) (hnt : n ≤ t) (hup : 2 * t < n * (n - 1))
    (hle : ∀ k, lo k ≤ hi k) (hstrict : lo i < hi i) :
    Nonempty (SDR n t (RectBox lo hi) (RectBox (Function.update lo i (lo i + 1)) hi)) := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let sw := Equiv.swap i last
  let lo_s : Fin n → ℤ := fun k => lo (sw k)
  let hi_s : Fin n → ℤ := fun k => hi (sw k)
  have hle_s : ∀ k, lo_s k ≤ hi_s k := fun k => hle (sw k)
  have hstrict_s : lo_s last < hi_s last := by
    dsimp [lo_s, hi_s, sw]; rw [Equiv.swap_apply_right]; exact hstrict
  obtain ⟨h⟩ := peel_last_face (t := t) lo_s hi_s hn4 hn6 hnt hup hle_s hstrict_s
  have htr := SDR.equiv (swapEquiv i last) (swapEquiv_dist i last) h
  have himg1 : swapEquiv i last '' RectBox lo_s hi_s = RectBox lo hi := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ k
      have := hy (sw k)
      change lo (sw (sw k)) ≤ y (sw k) ∧ y (sw k) ≤ hi (sw (sw k)) at this
      simpa [sw, swapEquiv] using this
    · intro hx
      refine ⟨swapEquiv i last x, fun k => hx (sw k), ?_⟩
      exact (swapEquiv i last).right_inv x
  have himg2 : swapEquiv i last '' RectBox (Function.update lo_s last (lo_s last + 1)) hi_s =
      RectBox (Function.update lo i (lo i + 1)) hi := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ k
      have := hy (sw k)
      by_cases hki : k = i
      · subst hki
        have hswk : sw k = last := Equiv.swap_apply_left k last
        rw [hswk, Function.update_self] at this
        have hlo : lo_s last = lo k := by dsimp [lo_s, sw]; exact congrArg lo (Equiv.swap_apply_right k last)
        have hhi : hi_s last = hi k := by dsimp [hi_s, sw]; exact congrArg hi (Equiv.swap_apply_right k last)
        rw [hlo, hhi] at this
        simpa [swapEquiv, sw, hswk] using this
      · have hswk : sw k ≠ last := fun e => hki (by
          have := congrArg sw e; simp [sw] at this; exact this)
        rw [Function.update_of_ne hswk] at this
        have hlo : lo_s (sw k) = lo k := by simp [lo_s, sw]
        have hhi : hi_s (sw k) = hi k := by simp [hi_s, sw]
        rw [hlo, hhi] at this
        simpa [swapEquiv, Function.update_of_ne hki] using this
    · intro hx
      refine ⟨swapEquiv i last x, fun k => ?_, (swapEquiv i last).right_inv x⟩
      by_cases hkl : k = last
      · subst hkl
        have hsw : sw last = i := Equiv.swap_apply_right i last
        have hxi := hx i
        rw [Function.update_self] at hxi
        have hlo : lo_s last = lo i := by simp [lo_s, sw]
        have hhi : hi_s last = hi i := by simp [hi_s, sw]
        simpa [swapEquiv, sw, hsw, hlo, hhi] using hxi
      · have hsw : sw k ≠ i := fun e => hkl (by
          have := congrArg sw e; simp [sw] at this; exact this)
        have hxk := hx (sw k)
        rw [Function.update_of_ne hsw] at hxk
        simpa [swapEquiv, sw, lo_s, hi_s, Function.update_of_ne hkl] using hxk
  rw [himg1, himg2] at htr
  exact ⟨htr⟩

/-- Peeling the top face on ANY coordinate `i : Fin n` with `lo i < hi i`. -/
lemma peel_axis_hi {n t : ℕ} (lo hi : Fin n → ℤ) (i : Fin n)
    (hn4 : 4 ≤ n) (hn6 : n ≤ 5 ∨ n = 6 ∧ 10 ≤ t) (hnt : n ≤ t) (hup : 2 * t < n * (n - 1))
    (hle : ∀ k, lo k ≤ hi k) (hstrict : lo i < hi i) :
    Nonempty (SDR n t (RectBox lo hi) (RectBox lo (Function.update hi i (hi i - 1)))) := by
  let lo_f : Fin n → ℤ := Function.update lo i (-hi i)
  let hi_f : Fin n → ℤ := Function.update hi i (-lo i)
  have hle_f : ∀ k, lo_f k ≤ hi_f k := fun k => by
    by_cases hki : k = i
    · subst hki; simp [lo_f, hi_f]; linarith [hle k]
    · simp [lo_f, hi_f, Function.update_of_ne hki]; exact hle k
  have hstrict_f : lo_f i < hi_f i := by simp [lo_f, hi_f]; linarith
  obtain ⟨h⟩ := peel_axis_lo (t := t) lo_f hi_f i hn4 hn6 hnt hup hle_f hstrict_f
  have htr := SDR.equiv (flipEquiv i) (flipEquiv_dist i) h
  have himg1 : flipEquiv i '' RectBox lo_f hi_f = RectBox lo hi := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ k
      have := hy k
      by_cases hki : k = i
      · subst hki; simp [flipEquiv, lo_f, hi_f] at this ⊢; omega
      · simp [flipEquiv, lo_f, hi_f, hki] at this ⊢; exact this
    · intro hx
      refine ⟨flipEquiv i x, fun k => ?_, (flipEquiv i).right_inv x⟩
      have := hx k
      by_cases hki : k = i
      · subst hki; simp [flipEquiv, lo_f, hi_f]; omega
      · simp [flipEquiv, lo_f, hi_f, hki]; exact this
  have himg2 : flipEquiv i '' RectBox (Function.update lo_f i (lo_f i + 1)) hi_f =
      RectBox lo (Function.update hi i (hi i - 1)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ k
      have := hy k
      by_cases hki : k = i
      · subst hki; simp [flipEquiv, lo_f, hi_f] at this ⊢; omega
      · simp [flipEquiv, lo_f, hi_f, hki] at this ⊢; exact this
    · intro hx
      refine ⟨flipEquiv i x, fun k => ?_, (flipEquiv i).right_inv x⟩
      have := hx k
      by_cases hki : k = i
      · subst hki; simp [flipEquiv, lo_f, hi_f] at this ⊢; omega
      · simp [flipEquiv, lo_f, hi_f, hki] at this ⊢; exact this
  rw [himg1, himg2] at htr
  exact ⟨htr⟩

/-- Shrinking `Box n (m + 1)` to `Box n m` by peeling all `n` lower faces then all `n` upper faces. -/
lemma shrink_box_sdr {n t : ℕ} (m : ℕ)
    (hn4 : 4 ≤ n) (hn6 : n ≤ 5 ∨ n = 6 ∧ 10 ≤ t) (hnt : n ≤ t) (hup : 2 * t < n * (n - 1)) :
    Nonempty (SDR n t (Box n (m + 1)) (Box n m)) := by
  let loVec (k : ℕ) : Fin n → ℤ := fun i => if i.1 < k then -(m : ℤ) else -((m + 1 : ℕ) : ℤ)
  let hiVec (k : ℕ) : Fin n → ℤ := fun i => if i.1 < k then (m : ℤ) else ((m + 1 : ℕ) : ℤ)
  have hlo_sub : ∀ k₁ k₂, k₁ ≤ k₂ → RectBox (loVec k₂) (hiVec 0) ⊆ RectBox (loVec k₁) (hiVec 0) := by
    intro k₁ k₂ hk x hx i
    have := hx i
    refine ⟨?_, this.2⟩
    dsimp [loVec] at this ⊢
    split_ifs at this ⊢ <;> omega
  have hhi_sub : ∀ k₁ k₂, k₁ ≤ k₂ → RectBox (loVec n) (hiVec k₂) ⊆ RectBox (loVec n) (hiVec k₁) := by
    intro k₁ k₂ hk x hx i
    have := hx i
    refine ⟨this.1, ?_⟩
    dsimp [hiVec] at this ⊢
    split_ifs at this ⊢ <;> omega
  have hlo_chain : ∀ k : ℕ, k ≤ n →
      Nonempty (SDR n t (RectBox (loVec 0) (hiVec 0)) (RectBox (loVec k) (hiVec 0))) := by
    intro k hk
    induction k with
    | zero => exact ⟨SDR.refl _⟩
    | succ k ih =>
      obtain ⟨hprev⟩ := ih (Nat.le_of_succ_le hk)
      let i : Fin n := ⟨k, hk⟩
      have hupd : Function.update (loVec k) i (loVec k i + 1) = loVec (k + 1) := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [loVec, i]
        · rw [Function.update_of_ne hji]
          have hne : j.1 ≠ k := fun e => hji (Fin.ext e)
          dsimp [loVec]
          split_ifs <;> omega
      have hle : ∀ j, loVec k j ≤ hiVec 0 j := fun j => by dsimp [loVec, hiVec]; split_ifs <;> omega
      have hstrict : loVec k i < hiVec 0 i := by dsimp [loVec, hiVec, i]; omega
      obtain ⟨hstep⟩ := peel_axis_lo (t := t) (loVec k) (hiVec 0) i hn4 hn6 hnt hup hle hstrict
      rw [hupd] at hstep
      exact ⟨SDR.trans (hlo_sub 0 k (Nat.zero_le k)) (hlo_sub k (k + 1) (Nat.le_succ k)) hprev hstep⟩
  have hhi_chain : ∀ k : ℕ, k ≤ n →
      Nonempty (SDR n t (RectBox (loVec n) (hiVec 0)) (RectBox (loVec n) (hiVec k))) := by
    intro k hk
    induction k with
    | zero => exact ⟨SDR.refl _⟩
    | succ k ih =>
      obtain ⟨hprev⟩ := ih (Nat.le_of_succ_le hk)
      let i : Fin n := ⟨k, hk⟩
      have hupd : Function.update (hiVec k) i (hiVec k i - 1) = hiVec (k + 1) := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [hiVec, i]
        · rw [Function.update_of_ne hji]
          have hne : j.1 ≠ k := fun e => hji (Fin.ext e)
          dsimp [hiVec]
          split_ifs <;> omega
      have hle : ∀ j, loVec n j ≤ hiVec k j := fun j => by
        dsimp [loVec, hiVec]; rw [if_pos j.2]; split_ifs <;> omega
      have hstrict : loVec n i < hiVec k i := by
        dsimp [loVec, hiVec, i]; rw [if_pos i.2, if_neg (lt_irrefl k)]; omega
      obtain ⟨hstep⟩ := peel_axis_hi (t := t) (loVec n) (hiVec k) i hn4 hn6 hnt hup hle hstrict
      rw [hupd] at hstep
      exact ⟨SDR.trans (hhi_sub 0 k (Nat.zero_le k)) (hhi_sub k (k + 1) (Nat.le_succ k)) hprev hstep⟩
  obtain ⟨h1⟩ := hlo_chain n (le_refl n)
  obtain ⟨h2⟩ := hhi_chain n (le_refl n)
  have hcomb : SDR n t (RectBox (loVec 0) (hiVec 0)) (RectBox (loVec n) (hiVec n)) :=
    SDR.trans (hlo_sub 0 n (Nat.zero_le n)) (hhi_sub 0 n (Nat.zero_le n)) h1 h2
  have htop : RectBox (loVec 0) (hiVec 0) = Box n (m + 1) := by
    ext x; simp only [RectBox, Box, loVec, hiVec, Set.mem_ofPred_eq, Nat.not_lt_zero, ite_false, abs_le]
  have hbot : RectBox (loVec n) (hiVec n) = Box n m := by
    ext x
    simp only [RectBox, Box, loVec, hiVec, Set.mem_ofPred_eq, abs_le]
    constructor <;> intro h i <;> have hi := h i <;> simpa [i.2] using hi
  rw [htop, hbot] at hcomb
  exact ⟨hcomb⟩

end BoxPeeling

end Arxiv2405_09134_H1

theorem OMA.solution : OMA.R_arxiv_2405_09134_R2.H1 := by
  intro n t hn4 hn6 hnt hup
  exact Arxiv2405_09134_H1.contractible_of_box_shrink fun m =>
    Arxiv2405_09134_H1.shrink_box_sdr m hn4 hn6 hnt hup
