import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-! Local cardinality from circle centers. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

open Erdos100
open OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
open scoped EuclideanGeometry

noncomputable def along (u v z : ℝ²) : ℝ :=
  ((z 0 - u 0) * (v 0 - u 0) + (z 1 - u 1) * (v 1 - u 1)) / dist u v

noncomputable def height (u v z : ℝ²) : ℝ :=
  ((z 0 - u 0) * (-(v 1 - u 1)) + (z 1 - u 1) * (v 0 - u 0)) / dist u v


private lemma dist_sq_eq_coords (u v : ℝ²) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma frame_sq {u v : ℝ²} (huv : u ≠ v) (p q : ℝ²) :
    dist p q ^ 2 =
      (along u v p - along u v q) ^ 2 + (height u v p - height u v q) ^ 2 := by
  have hD : dist u v ^ 2 = (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
    rw [dist_sq_eq_coords u v]
    ring
  rw [dist_sq_eq_coords p q]
  simp only [along, height, ← sub_div, div_pow, ← add_div]
  apply (eq_div_iff (pow_ne_zero 2 (dist_ne_zero.mpr huv))).2
  rw [hD]
  ring

private lemma frame_at_right {u v : ℝ²} (huv : u ≠ v) :
    along u v v = dist u v := by
  have hs := dist_sq_eq_coords u v
  unfold along
  apply (div_eq_iff (dist_ne_zero.mpr huv)).2
  calc
    _ = dist u v ^ 2 := by rw [hs]; ring
    _ = _ := by ring

private lemma frame_at_left (u v : ℝ²) : along u v u = 0 := by simp [along]
private lemma height_at_left (u v : ℝ²) : height u v u = 0 := by simp [height]

private lemma height_at_right (u v : ℝ²) : height u v v = 0 := by
  unfold height
  rw [show (v 0 - u 0) * -(v 1 - u 1) + (v 1 - u 1) * (v 0 - u 0) = 0 by ring,
    zero_div]

private lemma close_eq {A : Finset ℝ²} (hsep : DistancesSeparated A)
    {a b c d : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (h : |dist a b - dist c d| < 1) :
    dist a b = dist c d := by
  by_contra hne
  exact (not_le_of_gt h) (hsep a b c d ha hb hc hd hne)

private lemma floor_eq_close {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : Nat.floor a = Nat.floor b) : |a - b| < 1 := by
  have ha₁ := Nat.floor_le ha
  have ha₂ := Nat.lt_floor_add_one a
  have hb₁ := Nat.floor_le hb
  have hb₂ := Nat.lt_floor_add_one b
  rw [he] at ha₁ ha₂
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma center_unique {a b p q r : ℝ²}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (haq : dist a p = dist a q) (har : dist a p = dist a r)
    (hbq : dist b p = dist b q) (hbr : dist b p = dist b r) : a = b := by
  by_contra hab
  let x := along a b
  let y := height a b
  let D := dist a b
  have hD : D ≠ 0 := dist_ne_zero.mpr hab
  have ha (z : ℝ²) : dist a z ^ 2 = x z ^ 2 + y z ^ 2 := by
    simpa [x, y, frame_at_left, height_at_left] using frame_sq hab a z
  have hb (z : ℝ²) : dist b z ^ 2 = (D - x z) ^ 2 + y z ^ 2 := by
    simpa [x, y, D, frame_at_right hab, height_at_right] using frame_sq hab b z
  have same (z : ℝ²) (haz : dist a p = dist a z)
      (hbz : dist b p = dist b z) : x p = x z ∧ y p ^ 2 = y z ^ 2 := by
    have h₁ := ha p
    have h₂ := hb p
    rw [haz] at h₁
    rw [hbz] at h₂
    have hd : D * (x p - x z) = 0 := by nlinarith only [h₁, h₂, ha z, hb z]
    have hx := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hD)
    refine ⟨hx, ?_⟩
    rw [hx] at h₁
    linarith only [h₁, ha z]
  obtain ⟨hxq, hyq⟩ := same q haq hbq
  obtain ⟨hxr, hyr⟩ := same r har hbr
  have eq_of_xy (c d : ℝ²) (hx : x c = x d) (hy : y c = y d) : c = d := by
    have hs := frame_sq hab c d
    change dist c d ^ 2 = (x c - x d) ^ 2 + (y c - y d) ^ 2 at hs
    simpa [hx, hy] using hs
  have hnq : y p ≠ y q := fun h => hpq (eq_of_xy p q hxq h)
  have hnr : y p ≠ y r := fun h => hpr (eq_of_xy p r hxr h)
  have hyq' := (sq_eq_sq_iff_eq_or_eq_neg.mp hyq).resolve_left hnq
  have hyr' := (sq_eq_sq_iff_eq_or_eq_neg.mp hyr).resolve_left hnr
  exact hqr (eq_of_xy q r (hxq.symm.trans hxr) (by linarith only [hyq', hyr']))

theorem small_diameter_card (A : Finset ℝ²)
    (hsep : DistancesSeparated A) (B : Finset ℝ²) (hBA : B ⊆ A)
    (R : ℝ) (hBdiam : ∀ p ∈ B, ∀ q ∈ B, dist p q ≤ R)
    (hlarge : 27 * (Nat.floor R + 1) ^ 2 < A.card) :
    B.card < 3 * (Nat.floor R + 1) := by
  classical
  set K := Nat.floor R + 1
  have hK : 0 < K := Nat.succ_pos _
  by_contra! hcard
  obtain ⟨C, hCB, hCcard⟩ := Finset.exists_subset_card_eq hcard
  have hCA : C ⊆ A := hCB.trans hBA
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  let m (z : ℝ²) := (C.image (dist z)).min' (hCne.image _)
  have hmin (z : ℝ²) :
      ∃ q ∈ C, m z = dist z q := by
    have hm : m z ∈ C.image (dist z) := Finset.min'_mem _ _
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hm
    exact ⟨q, hq, he.symm⟩
  let d (z p : ℝ²) := dist z p - m z
  let key (z p : ℝ²) := Nat.floor (d z p)
  have hbnd (z : ℝ²) {p : ℝ²} (hp : p ∈ C) :
      0 ≤ d z p ∧ d z p ≤ R := by
    obtain ⟨q, hq, hmq⟩ := hmin z
    constructor
    · exact sub_nonneg.mpr (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp))
    · dsimp [d]
      rw [hmq]
      linarith [dist_triangle z q p, dist_comm q p, hBdiam p (hCB hp) q (hCB hq)]
  have hcode (z : ℝ²) {p : ℝ²} (hp : p ∈ C) :
      key z p ∈ Finset.range K :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hbnd z hp).2))
  have hsame {z p q : ℝ²} (hz : z ∈ A) (hp : p ∈ C) (hq : q ∈ C)
      (he : key z p = key z q) : dist z p = dist z q := by
    apply close_eq hsep hz (hCA hp) hz (hCA hq)
    have h := floor_eq_close (hbnd z hp).1 (hbnd z hq).1 he
    rwa [show d z p - d z q = dist z p - dist z q by dsimp [d]; ring] at h
  let F (z : ℝ²) (k : ℕ) := C.filter (fun p => key z p = k)
  let small (z : ℝ²) := C.filter (fun p => ¬ 2 < (F z (key z p)).card)
  let good (z : ℝ²) := C.filter (fun p => 2 < (F z (key z p)).card)
  -- Each small distance class contributes at most two points.
  have hgood (z : ℝ²) : K ≤ (good z).card := by
    have hsmall : (small z).card ≤ 2 * K := by
      rw [← Finset.card_range K]
      apply Finset.card_le_mul_card_image_of_maps_to (s := small z)
        (fun p hp => hcode z (Finset.mem_filter.mp hp).1) 2
      intro k _
      by_cases hk : (F z k).card ≤ 2
      · apply le_trans (Finset.card_le_card ?_) hk
        intro p hp
        obtain ⟨hp', hpk⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp').1, hpk⟩
      · have hnone : ((small z).filter (fun p => key z p = k)) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hp
          obtain ⟨hp', hpk⟩ := Finset.mem_filter.mp hp
          have hh := (Finset.mem_filter.mp hp').2
          rw [hpk] at hh
          exact hh (lt_of_not_ge hk)
        simp [hnone]
    have hp := Finset.card_filter_add_card_filter_not (s := C)
      (fun p => 2 < (F z (key z p)).card)
    change (good z).card + (small z).card = C.card at hp
    omega
  let P := (A ×ˢ C).filter (fun zp => zp.2 ∈ good zp.1)
  have hP (zp : ℝ² × ℝ²) (h : zp ∈ P) :
      zp.1 ∈ A ∧ zp.2 ∈ good zp.1 := by
    have ⟨hp, hg⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_product.mp hp).1, hg⟩
  have hlo : K * A.card ≤ P.card := by
    apply Finset.mul_card_image_le_card_of_maps_to (f := Prod.fst)
      (fun zp hz => (hP zp hz).1) K
    intro z hz
    refine (hgood z).trans (Finset.card_le_card_of_injOn (fun p => (z, p)) ?_ ?_)
    · intro p hp
      have hpC : p ∈ C := (Finset.mem_filter.mp hp).1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, hpC⟩, hp⟩, rfl⟩
    · intro p _ q _ he
      exact congrArg Prod.snd he
  have hcert (zp : P) : ∃ q ∈ C, ∃ r ∈ C,
      zp.1.2 ≠ q ∧ zp.1.2 ≠ r ∧ q ≠ r ∧
        dist zp.1.1 zp.1.2 = dist zp.1.1 q ∧ dist zp.1.1 zp.1.2 = dist zp.1.1 r := by
    obtain ⟨hz, hg⟩ := hP zp.1 zp.2
    obtain ⟨hp, hf⟩ := Finset.mem_filter.mp hg
    have hpF : zp.1.2 ∈ F zp.1.1 (key zp.1.1 zp.1.2) := Finset.mem_filter.mpr ⟨hp, rfl⟩
    have he : 1 < ((F zp.1.1 (key zp.1.1 zp.1.2)).erase zp.1.2).card := by
      rw [Finset.card_erase_of_mem hpF]
      exact Nat.lt_sub_of_add_lt hf
    obtain ⟨q, hq, r, hr, hqr⟩ := Finset.one_lt_card.mp he
    obtain ⟨hqne, hqF⟩ := Finset.mem_erase.mp hq
    obtain ⟨hrne, hrF⟩ := Finset.mem_erase.mp hr
    obtain ⟨hqC, hqk⟩ := Finset.mem_filter.mp hqF
    obtain ⟨hrC, hrk⟩ := Finset.mem_filter.mp hrF
    exact ⟨q, hqC, r, hrC, hqne.symm, hrne.symm, hqr,
      hsame hz hp hqC hqk.symm, hsame hz hp hrC hrk.symm⟩
  choose q hq r hr hne₁ hne₂ hne₃ heq₁ heq₂ using hcert
  -- The triple records the marked point and determines its circle center.
  let Fmap (zp : P) : ↥(C ×ˢ (C ×ˢ C)) :=
    ⟨(zp.1.2, q zp, r zp), Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp (hP zp.1 zp.2).2).1, Finset.mem_product.mpr ⟨hq zp, hr zp⟩⟩⟩
  have hinj : Function.Injective Fmap := by
    intro u v huv
    have hh := congrArg Subtype.val huv
    change (u.1.2, q u, r u) = (v.1.2, q v, r v) at hh
    have hp : u.1.2 = v.1.2 := congrArg Prod.fst hh
    have hq' : q u = q v := congrArg (fun p => p.2.1) hh
    have hr' : r u = r v := congrArg (fun p => p.2.2) hh
    have hv₁ := heq₁ v
    have hv₂ := heq₂ v
    rw [← hp, ← hq'] at hv₁
    rw [← hp, ← hr'] at hv₂
    have hcent := center_unique (hne₁ u) (hne₂ u) (hne₃ u) (heq₁ u) (heq₂ u) hv₁ hv₂
    exact Subtype.ext (Prod.ext hcent hp)
  have hhi : P.card ≤ (3 * K) * ((3 * K) * (3 * K)) := by
    simpa [Fintype.card_coe, Finset.card_product, hCcard] using Fintype.card_le_of_injective Fmap hinj
  have hs : K * A.card ≤ K * (27 * K ^ 2) := by
    calc
      _ ≤ (3 * K) * ((3 * K) * (3 * K)) := hlo.trans hhi
      _ = _ := by ring
  exact (not_le_of_gt hlarge) ((mul_le_mul_iff_right₀ hK).mp hs)

end OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 :=
  OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.small_diameter_card
