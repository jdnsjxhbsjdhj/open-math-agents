import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R1.H3.R1 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R1.H3
-- Credit: @NotoriousPyro; reduction assembly by Mistral Vibe.
-- H1 is padded-inversion hardness from the independent R1 branch.
-- H2 and H3 isolate the relation and bit-query machine constructions.
-- A query encodes an image and a bit position. Exact-length witnesses are
-- zero-padded preimages, so a correct test reveals every preimage bit.

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R1_H3_R1

open ComplexityTheory BitstringEncoding

/-- Inputs beginning with false have a trivial witness. Other inputs parse
an image and position, then check a zero-padded preimage and the requested bit. -/
private def relFun (f : List Bool → List Bool) (xw : List Bool × List Bool) : Bool :=
  if xw.1.headD false then
    match undelimit xw.1 with
    | none => false
    | some (y, pos) =>
      decide (f (xw.2.take y.length) = y) &&
        ((xw.2.drop y.length).all (fun b => !b) &&
          xw.2[pos.length]?.getD false)
  else true

/-- Ask the test for each bit of the encoded image's preimage. -/
private def invFun (test : ((List Bool × List Bool) × List Bool) → Bool)
    (arg : (List Bool × List Bool) × List Bool) : List Bool :=
  (List.range arg.2.length).map fun i =>
    test (arg.1, delimit arg.2 ++ List.replicate i false)

private lemma headD_delimit_append (y pos : List Bool) (hy : y ≠ []) :
    (delimit y ++ pos).headD false = true := by
  cases y with
  | nil => exact (hy rfl).elim
  | cons b y => rfl

private lemma relFun_replicate (f : List Bool → List Bool) (n : ℕ) :
    relFun f (List.replicate n false, List.replicate n false) = true := by
  cases n <;> rfl

private lemma map_range_getElem?_eq (x : List Bool) :
    (List.range x.length).map (fun i => x[i]?.getD false) = x := by
  apply List.ext_getElem
  · simp
  · intro i _hiMap hiX
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getElem?_eq_getElem hiX]
    rfl


/-- Padded inversion hardness from the independent R2 branch. -/
def H1 : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧ Function.Injective f ∧
    (∀ x, (f x).length = x.length) ∧
    ¬ ∃ inv : ((List Bool × List Bool) × List Bool) → List Bool, IsPolyTime inv ∧
      ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 12 * x.length ≤ t ^ 4 →
        inv ((List.replicate t false, List.replicate (2 ^ t) false), f x) = x

/-- The exact-length relation is polynomial-time when f is. -/
def H2 : Prop :=
  ∀ f : List Bool → List Bool, IsPolyTime f → IsPolyTime (relFun f)

/-- The bit-query inverter is polynomial-time when the test is. -/
def H3 : Prop :=
  ∀ test : ((List Bool × List Bool) × List Bool) → Bool,
    IsPolyTime test → IsPolyTime (invFun test)

theorem main : H1 → H2 → H3 →
    OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R1.H3 := by
  rintro ⟨f, hf, hinj, hlen, hard⟩ hrel hinv
  refine ⟨relFun f, hrel f hf, relFun_replicate f, ?_⟩
  rintro ⟨test, htest, hcorr⟩
  apply hard
  refine ⟨invFun test, hinv test htest, ?_⟩
  intro t ht x hx
  simp only [invFun, hlen x]
  have hmap : (List.range x.length).map (fun i =>
      test ((List.replicate t false, List.replicate (2 ^ t) false),
        delimit (f x) ++ List.replicate i false)) =
      (List.range x.length).map (fun i => x[i]?.getD false) := by
    apply List.map_congr_left
    intro i hi
    have hil : i < x.length := List.mem_range.mp hi
    let u := delimit (f x) ++ List.replicate i false
    have hu_len : u.length = 2 * x.length + 1 + i := by
      simp [u, length_delimit, hlen]
    have h3u : 3 * u.length ≤ t ^ 4 := by omega
    have hiff := hcorr t ht u h3u
    have hund : undelimit u = some (f x, List.replicate i false) := by
      simp [u]
    have hfx : f x ≠ [] := by
      apply List.length_pos_iff.mp
      rw [hlen]
      omega
    have hu_head : u.headD false = true :=
      headD_delimit_append (f x) (List.replicate i false) hfx
    cases hbit : x[i]?.getD false with
    | true =>
      apply hiff.mpr
      let w := x ++ List.replicate (u.length - x.length) false
      have hxu : x.length ≤ u.length := by omega
      have hwlen : w.length = u.length := by
        dsimp only [w]
        rw [List.length_append, List.length_replicate]
        omega
      have htakew : w.take (f x).length = x := by
        dsimp only [w]
        rw [hlen]
        exact List.take_left
      have hdropw : w.drop (f x).length =
          List.replicate (u.length - x.length) false := by
        dsimp only [w]
        rw [hlen]
        exact List.drop_left
      have hbitw : w[i]?.getD false = x[i]?.getD false := by
        dsimp only [w]
        rw [List.getElem?_append_left hil]
      refine ⟨w, hwlen, ?_⟩
      unfold relFun
      rw [hu_head, hund]
      simp [htakew, hdropw, hbitw, hbit]
    | false =>
      cases htv : test ((List.replicate t false, List.replicate (2 ^ t) false), u) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨w, hwlen, hrelw⟩ := hiff.mp htv
        have hrelw' := hrelw
        unfold relFun at hrelw'
        rw [hu_head, hund] at hrelw'
        simp only [if_true, Bool.and_eq_true, decide_eq_true_eq, List.length_replicate] at hrelw'
        have htake : w.take (f x).length = x := hinj hrelw'.1
        have hbitw : w[i]?.getD false = true := hrelw'.2.2
        have htakebit : (w.take (f x).length)[i]? = w[i]? :=
          List.getElem?_take_of_lt (by rwa [hlen])
        have htrue : x[i]?.getD false = true := by
          rw [← htake, htakebit]
          exact hbitw
        rw [htrue] at hbit
        simp at hbit
  rw [hmap]
  exact map_range_getElem?_eq x

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R1_H3_R1
