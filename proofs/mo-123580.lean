import OMAStatements.S_mo_123580
import Mathlib

open OMA.S_mo_123580 Filter
namespace OMA_Helpers

theorem classify {k : ℕ} (B : DataSet k) (h : projectionData B) : classification B := by
  obtain ⟨hd, he, ha, hi, h⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have eq (t : ℕ) (ht : N ≤ t) := (hN t ht).1
  unfold hypersurface resolved at eq
  have deg : (B.e : ℤ) = movingSquare B := by
    have hq := (hN N le_rfl).2
    zify at hq
    have h1 := eq (N+1) (by omega)
    have h2 := eq (N+2) (by omega)
    push_cast at h1 h2
    linarith only [eq N le_rfl, h1, h2, hq]
  let L := (B.e : ℤ)*(B.e-4 : ℤ) - canonicalDegree B
  let C := 2*(pg B.d - pg B.e + B.l)
  have aff (t : ℕ) (ht : N ≤ t) : 2*(B.q t : ℤ) = C + L*t := by
    have ht' := eq t ht
    rw [← deg] at ht'
    unfold C L
    linarith only [ht']
  have diff (t : ℕ) (ht : N ≤ t) : 2*((B.q (t+1) : ℤ)-B.q t) = L := by
    have hh := aff (t+1) (by omega)
    push_cast at hh
    linarith only [hh, aff t ht]
  have pos : 0 ≤ L := by
    by_contra! hneg
    let t := N + C.toNat + 1
    have ht : C < (t : ℤ) := by unfold t; omega
    have hb : L * (t : ℤ) ≤ -1 * t :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have hh := aff t (by unfold t; omega)
    linarith [Int.natCast_nonneg (B.q t)]
  have orig (ho : original B) : B.e = B.d := by
    obtain ⟨_, hs, hm⟩ := ho
    simpa [movingSquare, hs, hm] using deg
  have small (hle : B.e ≤ B.d) : original B := by
    have hs : (B.e : ℤ) ≤ B.s := by
      rw [deg, movingSquare]
      exact sub_le_self _ (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hea : B.e ≤ B.a := by
      have hh : (B.e : ℤ)*B.e ≤ (B.d : ℤ)*B.s :=
        mul_le_mul (by exact_mod_cast hle) hs (by positivity) (by positivity)
      nlinarith
    unfold L canonicalDegree at pos
    have hm : 0 ≤ ∑ i, (B.m i : ℤ) := Finset.sum_nonneg fun i _ => by positivity
    have ha' : B.a = B.e := by
      by_contra hne
      have hh : ((B.d : ℤ)-4)*B.e < ((B.d : ℤ)-4)*B.a :=
        mul_lt_mul_of_pos_left (by omega) (by omega)
      nlinarith
    have hd' : B.e = B.d := by rw [ha'] at pos; nlinarith
    have hz : ∑ i, (B.m i : ℤ) = 0 := by rw [ha', hd'] at pos; nlinarith
    have hm' : ∀ i, B.m i = 0 := by
      intro i
      exact_mod_cast (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        Int.natCast_nonneg (B.m j))).mp hz i (Finset.mem_univ _)
    refine ⟨by omega, ?_, hm'⟩
    simpa [movingSquare, hm', hd'] using deg.symm
  have le : B.d ≤ B.e := by
    by_contra! hh
    exact hh.ne (orig (small hh.le))
  have pglt (hh : B.d < B.e) : pg B.d < pg B.e := by
    unfold pg
    have hp := Nat.choose_pos (show 2 ≤ B.d - 1 by omega)
    have hh' := Nat.choose_le_choose 3 (show (B.d-1).succ ≤ B.e-1 by omega)
    rw [Nat.choose_succ_succ] at hh'
    change (B.d-1).choose 2 + (B.d-1).choose 3 ≤ _ at hh'
    omega
  have strict (hh : B.d < B.e) (hl : B.l = 0) : 0 < L := by
    by_contra! hn
    have hh' := aff N le_rfl
    rw [show L = 0 by omega, zero_mul] at hh'
    unfold C at hh'
    have := pglt hh
    omega
  refine ⟨deg, le, ⟨fun h => small h.le, orig⟩, ⟨?_, fun h => by rw [orig h]⟩,
    ?_, eventually_atTop.2 ⟨N, diff⟩, ?_⟩
  · intro h
    exact small (le_of_not_gt fun hh => (pglt hh).ne h)
  · rintro ⟨hl, hq⟩
    obtain ⟨M, hM⟩ := eventually_atTop.1 hq
    apply small
    by_contra! hh
    have hdif := diff (N+M) (by omega)
    rw [hM _ (by omega), hM _ (by omega)] at hdif
    have := strict hh hl
    omega
  · rintro ⟨i, hi⟩ hl
    have hh : B.d < B.e := lt_of_not_ge fun h => hi.ne' ((small h).2.2 i)
    refine ⟨hh, eventually_atTop.2 ⟨N, fun t ht => ?_⟩⟩
    have := strict hh hl
    have := diff t ht
    omega

theorem graph (d n : ℕ) (hd : 5 < d) (hn : 2 ≤ n) :
    ∃ B : DataSet 1, projectionData B ∧ graphSystem d n B ∧ B.e + 1 = d*n^2 := by
  let e := d*n^2 - 1
  have hn' : n + 1 ≤ n^2 := by nlinarith
  have he : e + 1 = d*n^2 := Nat.sub_add_cancel (show 0 < d*n^2 by positivity)
  have he' : (e : ℤ) + 1 = (d : ℤ)*n^2 := by exact_mod_cast he
  have hb : d*n < e := by nlinarith [Nat.mul_le_mul_left d hn']
  have hd' : d < e := by nlinarith
  obtain ⟨x, hx⟩ := Int.even_mul_pred_self (e : ℤ)
  obtain ⟨y, hy⟩ := Int.even_mul_pred_self (d : ℤ)
  obtain ⟨z, hz⟩ := Int.even_mul_pred_self (n : ℤ)
  let r := x - y*n - 3*d*z + 1
  have hr : 2*r = (e : ℤ)*(e-4 : ℤ) - (((d : ℤ)-4)*(d*n : ℤ) + 1) := by
    unfold r
    linear_combination -hx + (n : ℤ) * hy + 3 * (d : ℤ) * hz + 3 * he'
  have hrp : 0 < r := by
    have hh := mul_le_mul_of_nonneg_left
      (show (d : ℤ)*n ≤ e by exact_mod_cast hb.le) (show 0 ≤ (d : ℤ)-4 by omega)
    have hh' := mul_le_mul_of_nonneg_right
      (show (d : ℤ)+1 ≤ e by omega) (Int.natCast_nonneg e)
    linarith
  let q := fun t : ℕ => (pg d - pg e + r*t).toNat
  have hq (t : ℕ) (ht : (pg e).toNat ≤ t) : (q t : ℤ) = pg d - pg e + r*t := by
    apply Int.toNat_of_nonneg
    have hp : 0 ≤ pg d := Int.natCast_nonneg _
    have ht' : pg e ≤ (t : ℤ) := by omega
    nlinarith
  refine ⟨⟨d, e, d*n, (d : ℤ)*n^2, fun _ => 1, 0, q⟩, ?_, ⟨rfl,rfl,rfl,rfl,rfl⟩, he⟩
  refine ⟨hd, show 0 < e by omega, show 0 < d*n by positivity, ?_,
    eventually_atTop.2 ⟨(pg e).toNat, fun t ht => ?_⟩⟩
  · simp only [Nat.cast_mul]
    exact le_of_eq (by ring)
  · constructor
    · simp [hypersurface, resolved, movingSquare, canonicalDegree, hq t ht]
      linear_combination (t : ℤ) * hr + (t : ℤ)^2 * he'
    · change q (t+2) + q t = 2*q (t+1)
      zify
      rw [hq _ (by omega), hq _ ht, hq _ (by omega)]
      push_cast
      ring

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_123580.main := by
  refine ⟨fun _ => classify, ?_⟩
  intro d hd
  refine ⟨?_, fun n hn => graph d n hd hn, ?_⟩
  · refine ⟨⟨d,d,d,d,fun _ => 0,0,fun _ => 0⟩, rfl, ?_, ⟨rfl,rfl,fun _ => rfl⟩,
      rfl, Eventually.of_forall fun _ => rfl⟩
    refine ⟨hd, show 0 < d by omega, show 0 < d by omega, le_of_eq (pow_two _).symm,
      Eventually.of_forall fun t => ?_⟩
    simp [hypersurface, resolved, movingSquare, canonicalDegree]
  · intro N
    obtain ⟨B,h,g,e⟩ := graph d (N+2) hd (by omega)
    refine ⟨N+2, by omega, B,h,g, ?_⟩
    nlinarith [Nat.mul_le_mul_right ((N+2)^2) (show 1 ≤ d by omega)]
