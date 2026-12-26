import OMAReductions.R_Erdos838_erdos_838_parts_ii_R2_H2_R1

/-! Doubling perturbation: a minimizer P is replaced by P together with a slightly shifted copy. -/

open Finset Filter EuclideanGeometry Erdos838
open scoped EuclideanGeometry Topology Classical

namespace E838

noncomputable def cnt (P : Finset ℝ²) (k : ℕ) : ℕ :=
  (P.powerset.filter fun (S : Finset ℝ²) ↦ ConvexIndep (S : Set ℝ²) ∧ S.card ≤ k).card

noncomputable def mn (n k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧ cnt P k = m}

def det3 (a b c : ℝ²) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

noncomputable def sh (t s : ℝ) (p : ℝ²) : ℝ² := !₂[p 0 + s, p 1 + s * t]

@[simp] theorem sh_zero (t s : ℝ) (p : ℝ²) : (sh t s p) 0 = p 0 + s := by simp [sh]
@[simp] theorem sh_one (t s : ℝ) (p : ℝ²) : (sh t s p) 1 = p 1 + s * t := by simp [sh]

theorem ext2 {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i; fin_cases i
  · exact h0
  · exact h1

theorem col_iff (a b c : ℝ²) (hab : a ≠ b) : Collinear ℝ ({a, b, c} : Set ℝ²) ↔ det3 a b c = 0 := by
  constructor
  · intro hcol
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show a ∈ ({a, b, c} : Set ℝ²) by simp)).1 hcol
    obtain ⟨s, hs⟩ := hv b (by simp)
    obtain ⟨t, ht⟩ := hv c (by simp)
    rw [hs, ht]
    simp [det3]
    ring
  · intro h
    rw [collinear_iff_of_mem (show a ∈ ({a, b, c} : Set ℝ²) by simp)]
    refine ⟨b - a, ?_⟩
    have key : ∃ r : ℝ, c 0 - a 0 = r * (b 0 - a 0) ∧ c 1 - a 1 = r * (b 1 - a 1) := by
      unfold det3 at h
      by_cases h0 : b 0 - a 0 = 0
      · have h1 : b 1 - a 1 ≠ 0 := fun h1 => hab (ext2 (by linarith) (by linarith))
        refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_, by field_simp⟩
        rw [h0] at h ⊢
        have : (b 1 - a 1) * (c 0 - a 0) = 0 := by linarith
        rcases mul_eq_zero.1 this with h2 | h2
        · exact absurd h2 h1
        · simp [h2]
      · refine ⟨(c 0 - a 0) / (b 0 - a 0), by field_simp, ?_⟩
        field_simp
        linarith
    obtain ⟨r, hr0, hr1⟩ := key
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨r, ext2 ?_ ?_⟩ <;> simp <;> linarith

theorem hs_convex (b c : ℝ²) (D : ℝ) : Convex ℝ {x : ℝ² | 0 ≤ det3 x b c * D} := by
  intro x hx y hy u v hu hv huv
  have : det3 (u • x + v • y) b c = u * det3 x b c + v * det3 y b c := by
    obtain rfl : v = 1 - u := by linarith
    simp [det3]; ring
  change 0 ≤ _ * D at hx hy ⊢
  rw [this]; nlinarith [mul_nonneg hu hx, mul_nonneg hv hy]

theorem hull_sign {x b c : ℝ²} {s : Set ℝ²} (D : ℝ) (hs : ∀ y ∈ s, 0 ≤ det3 y b c * D)
    (hx : x ∈ convexHull ℝ s) : 0 ≤ det3 x b c * D :=
  convexHull_min (fun y hy => hs y hy) (hs_convex b c D) hx

theorem mem_tri {x q1 q2 q3 : ℝ²} (h1 : 0 < det3 x q2 q3 * det3 q1 q2 q3)
    (h2 : 0 < det3 q1 x q3 * det3 q1 q2 q3) (h3 : 0 < det3 q1 q2 x * det3 q1 q2 q3) :
    x ∈ convexHull ℝ ({q1, q2, q3} : Set ℝ²) := by
  have hD0 : det3 q1 q2 q3 ≠ 0 := by
    intro h; rw [h] at h1; simp at h1
  have hw : ∀ d : ℝ, 0 < d * det3 q1 q2 q3 → 0 ≤ d / det3 q1 q2 q3 := by
    intro d hd
    have : d / det3 q1 q2 q3 = d * det3 q1 q2 q3 / (det3 q1 q2 q3) ^ 2 := by field_simp
    rw [this]; exact div_nonneg hd.le (sq_nonneg _)
  have hx : x = (det3 x q2 q3 / det3 q1 q2 q3) • q1 + (det3 q1 x q3 / det3 q1 q2 q3) • q2
      + (det3 q1 q2 x / det3 q1 q2 q3) • q3 := by
    apply ext2
    · simp; field_simp; simp [det3]; ring
    · simp; field_simp; simp [det3]; ring
  have := (convex_convexHull ℝ ({q1, q2, q3} : Set ℝ²)).sum_mem (t := Finset.univ)
    (w := ![det3 x q2 q3 / det3 q1 q2 q3, det3 q1 x q3 / det3 q1 q2 q3,
      det3 q1 q2 x / det3 q1 q2 q3]) (z := ![q1, q2, q3]) ?_ ?_ ?_
  · rw [hx]; simpa [Fin.sum_univ_three] using this
  · intro i _; fin_cases i
    · exact hw _ h1
    · exact hw _ h2
    · exact hw _ h3
  · simp [Fin.sum_univ_three]; field_simp; simp [det3]; ring
  · intro i _; fin_cases i <;> simp <;> apply subset_convexHull <;> simp


theorem det3_cyc (a b c : ℝ²) : det3 a b c = det3 b c a := by simp [det3]; ring

theorem sh0 (t : ℝ) (p : ℝ²) : sh t 0 p = p := ext2 (by simp) (by simp)

theorem sh_neg (t s : ℝ) (p : ℝ²) : sh t (-s) (sh t s p) = p := ext2 (by simp) (by simp)

theorem sh_inj (t s : ℝ) : Function.Injective (sh t s) :=
  Function.LeftInverse.injective (sh_neg t s)

theorem det3_sh (t s1 s2 s3 : ℝ) (a b c : ℝ²) :
    det3 (sh t s1 a) (sh t s2 b) (sh t s3 c) =
      ((b 0 + s2) - (a 0 + s1)) * ((c 1 + s3 * t) - (a 1 + s1 * t)) -
      ((b 1 + s2 * t) - (a 1 + s1 * t)) * ((c 0 + s3) - (a 0 + s1)) := by
  simp [det3]

theorem det3_cont (t c1 c2 c3 : ℝ) (a b c : ℝ²) :
    Continuous fun e : ℝ => det3 (sh t (c1 * e) a) (sh t (c2 * e) b) (sh t (c3 * e) c) := by
  simp only [det3_sh]; fun_prop

theorem ev_ne {f : ℝ → ℝ} (hf : Continuous f) (h : f 0 ≠ 0) : ∀ᶠ e in 𝓝 (0 : ℝ), f e ≠ 0 :=
  hf.continuousAt.eventually_ne h

theorem ev_pos {f : ℝ → ℝ} (hf : Continuous f) (h : 0 < f 0) : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < f e :=
  hf.continuousAt.eventually (lt_mem_nhds h)

theorem cnt_pos (P : Finset ℝ²) (k : ℕ) : 0 < cnt P k := by
  unfold cnt
  exact card_pos.mpr ⟨∅, by simp [ConvexIndep]⟩

theorem nt_det {P : Finset ℝ²} (hP : NonTrilinear (P : Set ℝ²)) {a b c : ℝ²} (ha : a ∈ P)
    (hb : b ∈ P) (hc : c ∈ P) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : det3 a b c ≠ 0 := by
  intro h
  exact hP (mem_coe.2 ha) (mem_coe.2 hb) (mem_coe.2 hc) hab hbc hac ((col_iff a b c hab).2 h)

theorem exists_nt (n : ℕ) : ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) := by
  let u : ℕ → ℝ² := fun t ↦ !₂[(t : ℝ), (t : ℝ) ^ 2]
  have hinj : Function.Injective u := by
    intro a b hab
    exact_mod_cast (show (a : ℝ) = b from congrArg (fun v : ℝ² ↦ v 0) hab)
  refine ⟨(range n).image u, by simp [card_image_of_injective _ hinj], ?_⟩
  intro a ha b hb c hc hab hbc hac hcol
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := mem_image.mp hb
  obtain ⟨k, _, rfl⟩ := mem_image.mp hc
  have hij : (i : ℝ) ≠ j := by exact_mod_cast (show i ≠ j from fun h ↦ hab (congrArg u h))
  have hjk : (j : ℝ) ≠ k := by exact_mod_cast (show j ≠ k from fun h ↦ hbc (congrArg u h))
  have hik : (i : ℝ) ≠ k := by exact_mod_cast (show i ≠ k from fun h ↦ hac (congrArg u h))
  have hdet := (col_iff _ _ _ hab).1 hcol
  simp only [det3, u] at hdet
  simp at hdet
  apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hij.symm) (sub_ne_zero.mpr hik.symm))
    (sub_ne_zero.mpr hjk.symm)
  linear_combination hdet

theorem mn_wit (n k : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧ cnt P k = mn n k := by
  obtain ⟨P, hP, hg⟩ := exists_nt n
  exact Nat.sInf_mem
    (s := {m : ℕ | ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧ cnt P k = m})
    ⟨cnt P k, P, hP, hg, rfl⟩

theorem mn_le {n k : ℕ} {P : Finset ℝ²} (hP : P.card = n) (hg : NonTrilinear (P : Set ℝ²)) :
    mn n k ≤ cnt P k :=
  Nat.sInf_le ⟨P, hP, hg, rfl⟩

theorem mn_pos (n k : ℕ) : 0 < mn n k := by
  obtain ⟨P, _, _, h⟩ := mn_wit n k
  rw [← h]; exact cnt_pos P k

theorem ci_subset {S T : Finset ℝ²} (hST : S ⊆ T) (hT : ConvexIndep (T : Set ℝ²)) :
    ConvexIndep (S : Set ℝ²) := by
  intro p hp hHull
  apply hT p (hST hp)
  apply convexHull_mono _ hHull
  intro x hx
  exact ⟨hST hx.1, hx.2⟩

/-- the direction condition -/
def Dir (P : Finset ℝ²) (t : ℝ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (q 1 - p 1) - t * (q 0 - p 0) ≠ 0

theorem exists_dir (P : Finset ℝ²) : ∃ t : ℝ, Dir P t := by
  have : ∀ᶠ t in (cofinite : Filter ℝ), Dir P t := by
    unfold Dir
    simp only [eventually_all_finset, eventually_imp_distrib_left]
    intro p _ q _ hpq
    rw [eventually_cofinite]
    apply Set.Subsingleton.finite
    intro t ht t' ht'
    change ¬ ((q 1 - p 1) - t * (q 0 - p 0) ≠ 0) at ht
    change ¬ ((q 1 - p 1) - t' * (q 0 - p 0) ≠ 0) at ht'
    have ht := not_not.1 ht
    have ht' := not_not.1 ht'
    have h0 : q 0 - p 0 ≠ 0 := by
      intro h0
      rw [h0] at ht
      exact hpq (ext2 (by linarith) (by linarith))
    apply mul_right_cancel₀ h0
    linarith
  exact this.exists

/-- stability of nondegenerate triples -/
def PB (P : Finset ℝ²) (t e : ℝ) : Prop :=
  ∀ p1 ∈ P, ∀ p2 ∈ P, ∀ p3 ∈ P, p1 ≠ p2 → p2 ≠ p3 → p1 ≠ p3 →
    ∀ c1 ∈ ({0, 1} : Finset ℝ), ∀ c2 ∈ ({0, 1} : Finset ℝ), ∀ c3 ∈ ({0, 1} : Finset ℝ),
      det3 (sh t (c1 * e) p1) (sh t (c2 * e) p2) (sh t (c3 * e) p3) ≠ 0

/-- stability of strict triangle membership -/
def PC (P : Finset ℝ²) (t e : ℝ) : Prop :=
  ∀ p ∈ P, ∀ q1 ∈ P, ∀ q2 ∈ P, ∀ q3 ∈ P,
    0 < det3 p q2 q3 * det3 q1 q2 q3 → 0 < det3 q1 p q3 * det3 q1 q2 q3 →
    0 < det3 q1 q2 p * det3 q1 q2 q3 →
    ∀ c0 ∈ ({0, 1} : Finset ℝ), ∀ c1 ∈ ({0, 1} : Finset ℝ), ∀ c2 ∈ ({0, 1} : Finset ℝ),
    ∀ c3 ∈ ({0, 1} : Finset ℝ),
      0 < det3 (sh t (c0 * e) p) (sh t (c2 * e) q2) (sh t (c3 * e) q3) *
        det3 (sh t (c1 * e) q1) (sh t (c2 * e) q2) (sh t (c3 * e) q3) ∧
      0 < det3 (sh t (c1 * e) q1) (sh t (c0 * e) p) (sh t (c3 * e) q3) *
        det3 (sh t (c1 * e) q1) (sh t (c2 * e) q2) (sh t (c3 * e) q3) ∧
      0 < det3 (sh t (c1 * e) q1) (sh t (c2 * e) q2) (sh t (c0 * e) p) *
        det3 (sh t (c1 * e) q1) (sh t (c2 * e) q2) (sh t (c3 * e) q3)

theorem exists_eps {P : Finset ℝ²} (hP : NonTrilinear (P : Set ℝ²)) (t : ℝ) :
    ∃ e : ℝ, e ≠ 0 ∧ PB P t e ∧ PC P t e := by
  have hB : ∀ᶠ e in 𝓝 (0 : ℝ), PB P t e := by
    unfold PB
    simp only [eventually_all_finset, eventually_imp_distrib_left]
    intro p1 h1 p2 h2 p3 h3 h12 h23 h13 c1 _ c2 _ c3 _
    exact ev_ne (det3_cont t c1 c2 c3 p1 p2 p3)
      (by simpa [sh0] using nt_det hP h1 h2 h3 h12 h23 h13)
  have hC : ∀ᶠ e in 𝓝 (0 : ℝ), PC P t e := by
    unfold PC
    simp only [eventually_all_finset, eventually_imp_distrib_left, eventually_and]
    intro p _ q1 _ q2 _ q3 _ h1 h2 h3 c0 _ c1 _ c2 _ c3 _
    refine ⟨?_, ?_, ?_⟩
    · exact ev_pos ((det3_cont t c0 c2 c3 p q2 q3).mul (det3_cont t c1 c2 c3 q1 q2 q3))
        (by simpa [sh0] using h1)
    · exact ev_pos ((det3_cont t c1 c0 c3 q1 p q3).mul (det3_cont t c1 c2 c3 q1 q2 q3))
        (by simpa [sh0] using h2)
    · exact ev_pos ((det3_cont t c1 c2 c0 q1 q2 p).mul (det3_cont t c1 c2 c3 q1 q2 q3))
        (by simpa [sh0] using h3)
  have hne : ∀ᶠ e in 𝓝[≠] (0 : ℝ), e ≠ 0 := self_mem_nhdsWithin
  obtain ⟨e, he, hb, hc⟩ :=
    (hne.and ((hB.filter_mono nhdsWithin_le_nhds).and (hC.filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨e, he, hb, hc⟩

noncomputable def Q (P : Finset ℝ²) (t e : ℝ) : Finset ℝ² := P ∪ P.image (sh t e)

noncomputable def proj (P : Finset ℝ²) (t e : ℝ) (x : ℝ²) : ℝ² :=
  if x ∈ P then x else sh t (-e) x

theorem proj_spec {P : Finset ℝ²} {t e : ℝ} {x : ℝ²} (hx : x ∈ Q P t e) :
    proj P t e x ∈ P ∧ ∃ c ∈ ({0, 1} : Finset ℝ), x = sh t (c * e) (proj P t e x) := by
  by_cases h : x ∈ P
  · have : proj P t e x = x := by simp [proj, h]
    rw [this]
    exact ⟨h, 0, by simp, by simp [sh0]⟩
  · have hx' : x ∈ P.image (sh t e) := by
      rcases mem_union.1 hx with h' | h'
      · exact absurd h' h
      · exact h'
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx'
    have : proj P t e (sh t e p) = p := by simp [proj, h, sh_neg]
    rw [this]
    exact ⟨hp, 1, by simp, by simp⟩

theorem card_Q {P : Finset ℝ²} {t e : ℝ} (ht : Dir P t) (he : e ≠ 0) :
    (Q P t e).card = 2 * P.card := by
  have hd : Disjoint P (P.image (sh t e)) := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨q, hq, rfl⟩ := mem_image.1 ha'
    by_cases hqa : q = sh t e q
    · have := congrArg (fun v : ℝ² => v 0) hqa
      simp at this
      exact he this
    · apply ht q hq _ ha hqa
      simp; ring
  rw [Q, card_union_of_disjoint hd, card_image_of_injective _ (sh_inj t e)]; ring

theorem det3_same (t s1 s2 s3 : ℝ) (p r : ℝ²) :
    det3 (sh t s1 p) (sh t s2 p) (sh t s3 r) = (s2 - s1) * ((r 1 - p 1) - t * (r 0 - p 0)) := by
  rw [det3_sh]; ring

theorem same_ne {P : Finset ℝ²} {t e : ℝ} (ht : Dir P t) (he : e ≠ 0) {p r : ℝ²} (hp : p ∈ P)
    (hr : r ∈ P) {c1 c2 c3 : ℝ} (h1 : c1 ∈ ({0, 1} : Finset ℝ)) (h2 : c2 ∈ ({0, 1} : Finset ℝ))
    (h3 : c3 ∈ ({0, 1} : Finset ℝ)) (hab : sh t (c1 * e) p ≠ sh t (c2 * e) p)
    (hac : sh t (c1 * e) p ≠ sh t (c3 * e) r) (hbc : sh t (c2 * e) p ≠ sh t (c3 * e) r) :
    det3 (sh t (c1 * e) p) (sh t (c2 * e) p) (sh t (c3 * e) r) ≠ 0 := by
  have hc12 : c1 ≠ c2 := by rintro rfl; exact hab rfl
  have hpr : p ≠ r := by
    rintro rfl
    simp only [mem_insert, mem_singleton] at h1 h2 h3
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> simp_all
  rw [det3_same]
  refine mul_ne_zero ?_ (ht p hp r hr hpr)
  intro h
  have : (c2 - c1) * e = 0 := by linarith
  rcases mul_eq_zero.1 this with h' | h'
  · exact hc12 (by linarith)
  · exact he h'

theorem nt_Q {P : Finset ℝ²} {t e : ℝ} (ht : Dir P t)
    (he : e ≠ 0) (hB : PB P t e) : NonTrilinear ((Q P t e : Finset ℝ²) : Set ℝ²) := by
  intro x hx y hy z hz hxy hyz hxz
  obtain ⟨h1, c1, hc1, ex⟩ := proj_spec (mem_coe.1 hx)
  obtain ⟨h2, c2, hc2, ey⟩ := proj_spec (mem_coe.1 hy)
  obtain ⟨h3, c3, hc3, ez⟩ := proj_spec (mem_coe.1 hz)
  generalize proj P t e x = p1 at *
  generalize proj P t e y = p2 at *
  generalize proj P t e z = p3 at *
  rw [col_iff _ _ _ hxy]
  subst ex ey ez
  by_cases h12 : p1 = p2
  · subst h12
    exact same_ne ht he h1 h3 hc1 hc2 hc3 hxy hxz hyz
  by_cases h23 : p2 = p3
  · subst h23
    rw [det3_cyc]
    exact same_ne ht he h2 h1 hc2 hc3 hc1 hyz (Ne.symm hxy) (Ne.symm hxz)
  by_cases h13 : p1 = p3
  · subst h13
    rw [det3_cyc, det3_cyc]
    exact same_ne ht he h1 h2 hc3 hc1 hc2 (Ne.symm hxz) (Ne.symm hyz) hxy
  exact hB _ h1 _ h2 _ h3 h12 h23 h13 _ hc1 _ hc2 _ hc3

theorem tri_signs {p q1 q2 q3 : ℝ²} (h : p ∈ convexHull ℝ ({q1, q2, q3} : Set ℝ²)) :
    0 ≤ det3 p q2 q3 * det3 q1 q2 q3 ∧ 0 ≤ det3 q1 p q3 * det3 q1 q2 q3 ∧
    0 ≤ det3 q1 q2 p * det3 q1 q2 q3 := by
  refine ⟨hull_sign _ ?_ h, ?_, ?_⟩
  · intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact mul_self_nonneg _
    · simp [det3]
    · simp [det3]
  · rw [det3_cyc q1 p q3]
    refine hull_sign _ ?_ h
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · simp [det3]
    · rw [det3_cyc q1 y q3]; exact mul_self_nonneg _
    · simp [det3]
  · rw [det3_cyc q1 q2 p, det3_cyc q2 p q1]
    refine hull_sign _ ?_ h
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · simp [det3]
    · simp [det3]
    · rw [det3_cyc q1 q2 y, det3_cyc q2 y q1]; exact mul_self_nonneg _

theorem proj_ci {P : Finset ℝ²} {t e : ℝ} (hP : NonTrilinear (P : Set ℝ²)) (hC : PC P t e)
    {S : Finset ℝ²} (hS : S ⊆ Q P t e) (hci : ConvexIndep (S : Set ℝ²)) :
    ConvexIndep ((S.image (proj P t e) : Finset ℝ²) : Set ℝ²) := by
  intro p hp hhull
  rw [convexHull_eq_union] at hhull
  simp only [Set.mem_iUnion] at hhull
  obtain ⟨U, hU, hAI, hpU⟩ := hhull
  have hcard : U.card ≤ 3 := by
    have h1 := hAI.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : U → ℝ²)))
    have h3 : Module.finrank ℝ ℝ² = 2 := by simp
    rw [Fintype.card_coe] at h1
    omega
  obtain ⟨x0, hx0S, rfl⟩ := mem_image.1 (mem_coe.1 hp)
  obtain ⟨hp0, c0, hc0, ex0⟩ := proj_spec (hS hx0S)
  have hq : ∀ q ∈ U, q ∈ P ∧ q ≠ proj P t e x0 ∧
      ∃ x ∈ S, x ≠ x0 ∧ ∃ c ∈ ({0, 1} : Finset ℝ), x = sh t (c * e) q := by
    intro q hqU
    have hq' := hU (mem_coe.2 hqU)
    obtain ⟨x, hxS, rfl⟩ := mem_image.1 (mem_coe.1 hq'.1)
    have hne : proj P t e x ≠ proj P t e x0 := hq'.2
    obtain ⟨hxP, c, hc, ex⟩ := proj_spec (hS hxS)
    exact ⟨hxP, hne, x, hxS, fun h => hne (by rw [h]), c, hc, ex⟩
  generalize proj P t e x0 = p at *
  have h4 : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 ∨ U.card = 3 := by omega
  rcases h4 with h | h | h | h
  · rw [card_eq_zero] at h
    subst h
    simp at hpU
  · obtain ⟨q, rfl⟩ := card_eq_one.1 h
    simp at hpU
    exact (hq q (by simp)).2.1 hpU.symm
  · obtain ⟨q1, q2, h12, rfl⟩ := card_eq_two.1 h
    obtain ⟨hq1, hq1p, -⟩ := hq q1 (by simp)
    obtain ⟨hq2, hq2p, -⟩ := hq q2 (by simp)
    rw [coe_insert, coe_singleton] at hpU
    have ha : 0 ≤ det3 p q1 q2 * 1 := by
      refine hull_sign _ ?_ hpU
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl <;> simp [det3]
    have hb : 0 ≤ det3 p q1 q2 * (-1) := by
      refine hull_sign _ ?_ hpU
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl <;> simp [det3]
    exact nt_det hP hp0 hq1 hq2 (Ne.symm hq1p) h12 (Ne.symm hq2p) (by linarith)
  · obtain ⟨q1, q2, q3, h12, h13, h23, rfl⟩ := card_eq_three.1 h
    obtain ⟨hq1, hq1p, x1, hx1S, hx1, c1, hc1, ex1⟩ := hq q1 (by simp)
    obtain ⟨hq2, hq2p, x2, hx2S, hx2, c2, hc2, ex2⟩ := hq q2 (by simp)
    obtain ⟨hq3, hq3p, x3, hx3S, hx3, c3, hc3, ex3⟩ := hq q3 (by simp)
    rw [coe_insert, coe_insert, coe_singleton] at hpU
    obtain ⟨s1, s2, s3⟩ := tri_signs hpU
    have hD := nt_det hP hq1 hq2 hq3 h12 h23 h13
    have t1 := lt_of_le_of_ne s1 (Ne.symm (mul_ne_zero
      (nt_det hP hp0 hq2 hq3 (Ne.symm hq2p) h23 (Ne.symm hq3p)) hD))
    have t2 := lt_of_le_of_ne s2 (Ne.symm (mul_ne_zero
      (nt_det hP hq1 hp0 hq3 hq1p (Ne.symm hq3p) h13) hD))
    have t3 := lt_of_le_of_ne s3 (Ne.symm (mul_ne_zero
      (nt_det hP hq1 hq2 hp0 h12 hq2p hq1p) hD))
    obtain ⟨u1, u2, u3⟩ := hC p hp0 q1 hq1 q2 hq2 q3 hq3 t1 t2 t3 c0 hc0 c1 hc1 c2 hc2 c3 hc3
    rw [← ex0, ← ex1, ← ex2, ← ex3] at u1 u2 u3
    have hmem := mem_tri u1 u2 u3
    refine hci x0 (mem_coe.2 hx0S) (convexHull_mono ?_ hmem)
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨mem_coe.2 hx1S, hx1⟩
    · exact ⟨mem_coe.2 hx2S, hx2⟩
    · exact ⟨mem_coe.2 hx3S, hx3⟩

theorem cnt_Q_le {P : Finset ℝ²} {t e : ℝ} (hP : NonTrilinear (P : Set ℝ²)) (hC : PC P t e)
    (k : ℕ) : cnt (Q P t e) k ≤ 4 ^ k * cnt P k := by
  unfold cnt
  refine (card_le_mul_card_image (f := fun S : Finset ℝ² => S.image (proj P t e)) _ (4 ^ k)
    ?_).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  · intro T hT
    obtain ⟨S0, hS0, rfl⟩ := mem_image.1 hT
    simp only [mem_filter, mem_powerset] at hS0
    have hTc : (S0.image (proj P t e)).card ≤ k := card_image_le.trans hS0.2.2
    set T := S0.image (proj P t e) with hTdef
    have hsub : (filter (fun S : Finset ℝ² => S.image (proj P t e) = T)
        (filter (fun S : Finset ℝ² => ConvexIndep (S : Set ℝ²) ∧ S.card ≤ k)
          (Q P t e).powerset)) ⊆ (T ∪ T.image (sh t e)).powerset := by
      intro S hS
      simp only [mem_filter, mem_powerset] at hS
      rw [mem_powerset]
      intro x hx
      obtain ⟨-, c, hc, ex⟩ := proj_spec (hS.1.1 hx)
      have hpx : proj P t e x ∈ T := by rw [← hS.2]; exact mem_image_of_mem _ hx
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl
      · rw [ex]; simp only [zero_mul, sh0]; exact mem_union_left _ hpx
      · rw [ex]; simp only [one_mul]; exact mem_union_right _ (mem_image_of_mem _ hpx)
    refine (card_le_card hsub).trans ?_
    rw [card_powerset]
    have : (T ∪ T.image (sh t e)).card ≤ 2 * k :=
      (card_union_le _ _).trans (by have := card_image_le (s := T) (f := sh t e); omega)
    calc 2 ^ (T ∪ T.image (sh t e)).card ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) this
      _ = 4 ^ k := by rw [pow_mul]; norm_num
  · intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hT
    simp only [mem_filter, mem_powerset] at hS ⊢
    refine ⟨?_, proj_ci hP hC hS.1 hS.2.1, card_image_le.trans hS.2.2⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact (proj_spec (hS.1 hx)).1

theorem cnt_step (P : Finset ℝ²) (k K : ℕ) :
    cnt P (k + K) ≤ cnt P k * (P.powerset.filter (fun E : Finset ℝ² => E.card ≤ K)).card := by
  unfold cnt
  rw [← card_product]
  refine (card_le_card ?_).trans
    (card_image_le (f := fun x : Finset ℝ² × Finset ℝ² => x.1 ∪ x.2))
  intro T hT
  simp only [mem_filter, mem_powerset] at hT
  obtain ⟨T0, hT0, hc⟩ := exists_subset_card_eq (min_le_right k T.card)
  refine mem_image.2 ⟨(T0, T \ T0), mem_product.2 ⟨mem_filter.2 ⟨mem_powerset.2 (hT0.trans hT.1),
    ci_subset hT0 hT.2.1, by rw [hc]; exact min_le_left _ _⟩, mem_filter.2
    ⟨mem_powerset.2 (sdiff_subset.trans hT.1), ?_⟩⟩, union_sdiff_of_subset hT0⟩
  rw [card_sdiff_of_subset hT0, hc]
  have := hT.2.2
  omega

theorem small_count (P : Finset ℝ²) (K : ℕ) (hP : 1 ≤ P.card) :
    (P.powerset.filter (fun E : Finset ℝ² => E.card ≤ K)).card ≤ (K + 1) * P.card ^ K := by
  have hsub : P.powerset.filter (fun E : Finset ℝ² => E.card ≤ K) ⊆
      (range (K + 1)).biUnion (fun i => powersetCard i P) := by
    intro E hE
    simp only [mem_filter, mem_powerset] at hE
    exact mem_biUnion.2 ⟨E.card, mem_range.2 (by omega), mem_powersetCard.2 ⟨hE.1, rfl⟩⟩
  refine (card_le_card hsub).trans ?_
  have := card_biUnion_le_card_mul (range (K + 1)) (fun i => powersetCard i P) (P.card ^ K) ?_
  · simpa using this
  · intro i hi
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hP (by have := mem_range.1 hi; omega))

theorem main_count (K j : ℕ) : mn (2 ^ (j + 1)) (K * (j + 1)) ≤ 8 ^ (K * (j + 1)) * mn (2 ^ j) (K * j) := by
  obtain ⟨P, hPc, hPnt, hPm⟩ := mn_wit (2 ^ j) (K * j)
  obtain ⟨t, ht⟩ := exists_dir P
  obtain ⟨e, he, hB, hC⟩ := exists_eps hPnt t
  have hQc : (Q P t e).card = 2 ^ (j + 1) := by rw [card_Q ht he, hPc, pow_succ]; ring
  have h1 := mn_le (k := K * (j + 1)) hQc (nt_Q ht he hB)
  have h2 := cnt_Q_le hPnt hC (K * (j + 1))
  have h3 := cnt_step P (K * j) K
  have h4 := small_count P K (by rw [hPc]; exact Nat.one_le_two_pow)
  have h5 : (K + 1) * P.card ^ K ≤ 2 ^ (K * (j + 1)) := by
    rw [hPc, ← pow_mul, mul_add, mul_one, pow_add, mul_comm, mul_comm j K]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt K.lt_two_pow_self)
  rw [← hPm]
  have e8 : (8 : ℕ) ^ (K * (j + 1)) = 4 ^ (K * (j + 1)) * 2 ^ (K * (j + 1)) := by
    rw [← mul_pow]; norm_num
  calc mn (2 ^ (j + 1)) (K * (j + 1)) ≤ cnt (Q P t e) (K * (j + 1)) := h1
    _ ≤ 4 ^ (K * (j + 1)) * cnt P (K * j + K) := h2
    _ ≤ 4 ^ (K * (j + 1)) * (cnt P (K * j) * 2 ^ (K * (j + 1))) :=
        Nat.mul_le_mul_left _ (h3.trans (Nat.mul_le_mul_left _ (h4.trans h5)))
    _ = 8 ^ (K * (j + 1)) * cnt P (K * j) := by rw [e8]; ring

end E838

theorem OMA.solution : OMA.R_Erdos838_erdos_838_parts_ii_R2_H2_R1.H2 := by
  show ∀ K : ℕ, 0 < K → ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℕ, 0 < j →
    Real.log ((E838.mn (2 ^ (j + 1)) (K * (j + 1)) : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) ≤
      Real.log ((E838.mn (2 ^ j) (K * j) : ℕ) : ℝ) / (j : ℝ) + D
  intro K _
  refine ⟨K * Real.log 8, mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)), ?_⟩
  intro j hj
  have hc := E838.main_count K j
  have hM' : (0 : ℝ) < (E838.mn (2 ^ (j + 1)) (K * (j + 1)) : ℕ) := by
    exact_mod_cast E838.mn_pos _ _
  have hM : (1 : ℝ) ≤ (E838.mn (2 ^ j) (K * j) : ℕ) := by
    exact_mod_cast E838.mn_pos _ _
  have hL : 0 ≤ Real.log ((E838.mn (2 ^ j) (K * j) : ℕ) : ℝ) := Real.log_nonneg hM
  have hlog : Real.log ((E838.mn (2 ^ (j + 1)) (K * (j + 1)) : ℕ) : ℝ) ≤
      (K * (j + 1) : ℝ) * Real.log 8 + Real.log ((E838.mn (2 ^ j) (K * j) : ℕ) : ℝ) := by
    have hc' : ((E838.mn (2 ^ (j + 1)) (K * (j + 1)) : ℕ) : ℝ) ≤
        (8 : ℝ) ^ (K * (j + 1)) * ((E838.mn (2 ^ j) (K * j) : ℕ) : ℝ) := by
      exact_mod_cast hc
    have := Real.log_le_log hM' hc'
    rw [Real.log_mul (by positivity) (by linarith), Real.log_pow] at this
    push_cast at this
    exact this
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  rw [div_le_iff₀ (by positivity)]
  have e1 : Real.log ((E838.mn (2 ^ j) (K * j) : ℕ) : ℝ) / (j : ℝ) * ((j + 1 : ℕ) : ℝ) =
      Real.log ((E838.mn (2 ^ j) (K * j) : ℕ) : ℝ) +
        Real.log ((E838.mn (2 ^ j) (K * j) : ℕ) : ℝ) / (j : ℝ) := by
    push_cast; field_simp
  have e2 : 0 ≤ Real.log ((E838.mn (2 ^ j) (K * j) : ℕ) : ℝ) / (j : ℝ) := by positivity
  rw [add_mul, e1]
  push_cast
  linarith
