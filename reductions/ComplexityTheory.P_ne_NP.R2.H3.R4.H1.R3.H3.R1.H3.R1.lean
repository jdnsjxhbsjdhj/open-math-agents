import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3_H3_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3.H3.R1.H3.R1 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3.H3.R1.H3
-- Credit: @NotoriousPyro; reduction assembly by Mistral Vibe.
-- H1 is padded-inversion hardness from the independent R2 branch.
-- H2 and H3 isolate the suffix-predicate and recovery-machine constructions.
-- A preimage z is encoded as the nonzero witness z ++ [true]. The prefix
-- contains f z and a constant true marker, so every encoded input is nonzero.

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3_H3_R1_H3_R1

open ComplexityTheory

private def acceptFun (f : List Bool → List Bool) (u w : List Bool) : Bool :=
  decide (w.getLast? = some true) &&
    decide (u = f w.dropLast ++ (true :: List.replicate w.length false))

private def encode (y : List Bool) : List Bool :=
  let b := y.length + 1
  (y ++ (true :: List.replicate b false)) ++ List.replicate b false

private def invFun (h : ((List Bool × List Bool) × List Bool) → List Bool)
    (arg : (List Bool × List Bool) × List Bool) : List Bool :=
  (h (arg.1, encode arg.2)).dropLast

private lemma acceptFun_eq_true_iff (f : List Bool → List Bool) (u w : List Bool) :
    acceptFun f u w = true ↔
      w.getLast? = some true ∧
        u = f w.dropLast ++ (true :: List.replicate w.length false) := by
  unfold acceptFun
  simp only [Bool.and_eq_true, decide_eq_true_eq]

private lemma acceptFun_append (f : List Bool → List Bool) (z : List Bool) :
    acceptFun f (f z ++ (true :: List.replicate (z.length + 1) false)) (z ++ [true]) = true := by
  rw [acceptFun_eq_true_iff]
  constructor <;> simp

private lemma ne_replicate_of_true_mem {x : List Bool} (hx : true ∈ x) :
    x ≠ List.replicate x.length false := by
  intro h
  rw [h] at hx
  simp at hx

private lemma preimage_eq_of_encoded_eq {f : List Bool → List Bool}
    (hinj : Function.Injective f) (hlen : ∀ x, (f x).length = x.length)
    {z z' : List Bool}
    (h : f z ++ (true :: List.replicate (z.length + 1) false) =
      f z' ++ (true :: List.replicate (z'.length + 1) false)) :
    z = z' := by
  have hlenzz' : z.length = z'.length := by
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_replicate, hlen] at hl
    omega
  apply hinj
  apply List.append_cancel_right (bs := true :: List.replicate (z.length + 1) false)
  simpa only [hlenzz'] using h

/-- Padded inversion hardness from the independent R2 branch. -/
def H1 : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧ Function.Injective f ∧
    (∀ x, (f x).length = x.length) ∧
    ¬ ∃ inv : ((List Bool × List Bool) × List Bool) → List Bool, IsPolyTime inv ∧
      ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 12 * x.length ≤ t ^ 4 →
        inv ((List.replicate t false, List.replicate (2 ^ t) false), f x) = x

/-- The marked suffix predicate is polynomial-time when f is. -/
def H2 : Prop :=
  ∀ f : List Bool → List Bool, IsPolyTime f →
    IsPolyTime (fun p : List Bool × List Bool => acceptFun f p.1 p.2)

/-- Dropping the marker from a finder output is polynomial-time when the finder is. -/
def H3 : Prop :=
  ∀ h : ((List Bool × List Bool) × List Bool) → List Bool,
    IsPolyTime h → IsPolyTime (invFun h)

theorem main : H1 → H2 → H3 →
    OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3_H3_R1.H3 := by
  rintro ⟨f, hf, hinj, hlen, hard⟩ haccept hinv
  refine ⟨acceptFun f, haccept f hf, ?_⟩
  rintro ⟨h, hh, hcorr⟩
  apply hard
  refine ⟨invFun h, hinv h hh, ?_⟩
  intro t ht z hz
  let b := z.length + 1
  let u := f z ++ (true :: List.replicate b false)
  let x := u ++ List.replicate b false
  let w := z ++ [true]
  have hulen : u.length = 2 * b := by
    dsimp [u, b]
    simp only [List.length_append, List.length_cons, List.length_replicate, hlen]
    omega
  have hxlen : x.length = 3 * b := by
    dsimp [x]
    rw [List.length_append, List.length_replicate, hulen]
    omega
  have hxtake : x.take (2 * b) = u := by
    dsimp [x]
    rw [show 2 * b = u.length from hulen.symm]
    exact List.take_left
  have hxeq : x = x.take (2 * b) ++ List.replicate b false := by
    rw [hxtake]
  have hwlen : w.length = b := by
    simp [w, b]
  have hwnz : w ≠ List.replicate b false := by
    rw [← hwlen]
    apply ne_replicate_of_true_mem
    simp [w]
  have hxnz : x ≠ List.replicate x.length false := by
    apply ne_replicate_of_true_mem
    simp [x, u]
  have ha : acceptFun f (x.take (2 * b)) w = true := by
    rw [hxtake]
    simpa [u, w, b] using acceptFun_append f z
  have hbound : 3 * x.length ≤ t ^ 4 := by
    rw [hxlen]
    dsimp [b]
    by_cases hsmall : z.length ≤ 2
    · have htpow : 16 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left ht 4
      norm_num at htpow
      omega
    · have hlarge : 3 ≤ z.length := by omega
      omega
  have hex : ∃ (b0 : ℕ) (w0 : List Bool),
      0 < b0 ∧ x.length = 3 * b0 ∧
      x = x.take (2 * b0) ++ List.replicate b0 false ∧
      x ≠ List.replicate x.length false ∧
      w0.length = b0 ∧ w0 ≠ List.replicate b0 false ∧
      acceptFun f (x.take (2 * b0)) w0 := by
    refine ⟨b, w, by omega, hxlen, hxeq, hxnz, hwlen, hwnz, ha⟩
  have hcons := hcorr t x ⟨ht, hbound⟩ hex
  have hdiv : x.length / 3 = b := by
    rw [hxlen]
    omega
  dsimp only at hcons
  rw [hdiv] at hcons
  rcases hcons with ⟨hw'len, hw'nz, ha'⟩
  rw [hxtake] at ha'
  have ha'' := (acceptFun_eq_true_iff f u
    (h ((List.replicate t false, List.replicate (2 ^ t) false), x))).mp ha'
  obtain ⟨z', hw'⟩ := List.getLast?_eq_some_iff.mp ha''.1
  rw [hw'] at ha''
  have hu' : u = f z' ++ (true :: List.replicate (z'.length + 1) false) := by
    simpa using ha''.2
  have hencoded : f z ++ (true :: List.replicate (z.length + 1) false) =
      f z' ++ (true :: List.replicate (z'.length + 1) false) := by
    calc
      f z ++ (true :: List.replicate (z.length + 1) false) = u := by rfl
      _ = f z' ++ (true :: List.replicate (z'.length + 1) false) := hu'
  have hzz' : z = z' := preimage_eq_of_encoded_eq hinj hlen hencoded
  have hxencode : x = encode (f z) := by
    simp [x, u, encode, b, hlen z]
  unfold invFun
  rw [← hxencode, hw', hzz']
  simp

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3_H3_R1_H3_R1
