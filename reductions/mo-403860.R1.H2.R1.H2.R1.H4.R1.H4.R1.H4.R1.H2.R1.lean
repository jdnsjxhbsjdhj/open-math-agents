import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Pfaffian signing, tight-cut decomposition, and determinant-encoding reduction for
mo-403860.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.

Using `OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp`, we decompose
`OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2` into three independent components:
- H1 (determinant and binary-gadget encoder): given an encoded {-1, 0, 1} matrix `S`
  of size `m >= 8` with `0 < Matrix.det S`, computes `false :: encode (bM (m * m) ((det S).toNat + 1))`
  in polynomial time (e.g., via division-free Samuelson-Berkowitz).
- H2 (component and tight-cut lifting): lifts any polynomial-time Pfaffian-signing
  oracle for braces (`n >= 4`) via strongly-connected-component decomposition and
  bipartite tight-cut decomposition to a polynomial-time Pfaffian-signing algorithm
  for all matching-covered diagonal-true matrices of size `m >= 8`.
- H3 (brace Pfaffian signing, Robertson-Seymour-Thomas): polynomial-time algorithm
  deciding Pfaffianity and producing a Pfaffian signing for braces of size `n >= 4`.
-/

open OMA.S_mo_403860

namespace OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1

private def condComp (f g : List Bool → List Bool) : List Bool → List Bool :=
  fun s =>
    match f s with
    | false :: rest => rest
    | true :: rest => g rest
    | [] => []

def H1 : Prop :=
  ∃ detEnc : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id detEnc) ∧
    ∀ (m : ℕ) (S : Fin m → Fin m → ℤ),
      let encS : List Bool := encode (fun (i : Fin m) (j : Fin (2 * m)) =>
        if h : j.1 < m then decide (S i ⟨j.1, h⟩ = 1) else decide (S i ⟨j.1 - m, by omega⟩ = -1))
      let bM (L N : ℕ) (i j : Fin (L + 1)) : Bool :=
        if i.1 = 0 then if j.1 < L then Nat.testBit N (L - 1 - j.1) else false
        else decide (i.1 ≤ j.1 + 1)
      8 ≤ m → (∀ i j, S i j = 0 ∨ S i j = 1 ∨ S i j = -1) → 0 < Matrix.det S →
      detEnc encS = false :: encode (bM (m * m) ((Matrix.det S).toNat + 1))

def H2 : Prop :=
  let ok {n : ℕ} (A : Fin n → Fin n → Bool) (S : Fin n → Fin n → ℤ) : Prop :=
    (∀ i j, (A i j = false → S i j = 0) ∧ (A i j = true → S i j = 1 ∨ S i j = -1)) ∧
    Matrix.det S = (matchings A : ℤ)
  let encS {n : ℕ} (S : Fin n → Fin n → ℤ) : List Bool :=
    encode (fun (i : Fin n) (j : Fin (2 * n)) =>
      if h : j.1 < n then decide (S i ⟨j.1, h⟩ = 1) else decide (S i ⟨j.1 - n, by omega⟩ = -1))
  ∀ braceSign : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id braceSign) →
    (∀ (n : ℕ) (B : Fin n → Fin n → Bool),
      4 ≤ n → (∀ i, B i i = true) →
      (∀ i j, B i j = true → ∃ e : Fin n ≃ Fin n, (∀ t, B t (e t) = true) ∧ e i = j) →
      (∀ X : Finset (Fin n), 1 ≤ X.card → X.card + 2 ≤ n →
        X.card + 2 ≤ (Finset.univ.filter fun j => ∃ i ∈ X, B i j = true).card) →
      (∃ S, ok B S ∧ braceSign (encode B) = true :: encS S) ∨
      ((¬ ∃ S, ok B S) ∧ braceSign (encode B) = false :: [])) →
    ∃ findSign : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id id findSign) ∧
      ∀ (m : ℕ) (A : Fin m → Fin m → Bool),
        8 ≤ m → (∀ i, A i i = true) → 2 ≤ matchings A →
        (∀ i j, A i j = true → ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i = j) →
        (∃ S, ok A S ∧ findSign (encode A) = true :: encS S) ∨
        ((¬ ∃ S, ok A S) ∧ findSign (encode A) = false :: true :: encode A)

def H3 : Prop :=
  let ok {n : ℕ} (B : Fin n → Fin n → Bool) (S : Fin n → Fin n → ℤ) : Prop :=
    (∀ i j, (B i j = false → S i j = 0) ∧ (B i j = true → S i j = 1 ∨ S i j = -1)) ∧
    Matrix.det S = (matchings B : ℤ)
  let encS {n : ℕ} (S : Fin n → Fin n → ℤ) : List Bool :=
    encode (fun (i : Fin n) (j : Fin (2 * n)) =>
      if h : j.1 < n then decide (S i ⟨j.1, h⟩ = 1) else decide (S i ⟨j.1 - n, by omega⟩ = -1))
  ∃ braceSign : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id braceSign) ∧
    ∀ (n : ℕ) (B : Fin n → Fin n → Bool),
      4 ≤ n → (∀ i, B i i = true) →
      (∀ i j, B i j = true → ∃ e : Fin n ≃ Fin n, (∀ t, B t (e t) = true) ∧ e i = j) →
      (∀ X : Finset (Fin n), 1 ≤ X.card → X.card + 2 ≤ n →
        X.card + 2 ≤ (Finset.univ.filter fun j => ∃ i ∈ X, B i j = true).card) →
      (∃ S, ok B S ∧ braceSign (encode B) = true :: encS S) ∨
      ((¬ ∃ S, ok B S) ∧ braceSign (encode B) = false :: [])

theorem main : H1 → H2 → H3 → OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
  rintro ⟨detEnc, ⟨hdet_tm⟩, hdet_spec⟩ hlift ⟨braceSign, hbrace_tm, hbrace_spec⟩
  obtain ⟨findSign, ⟨hfind_tm⟩, hfind_spec⟩ := hlift braceSign hbrace_tm hbrace_spec
  have hfp_tm := OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hfind_tm hdet_tm
  refine ⟨condComp findSign detEnc, hfp_tm, ?_⟩
  intro m A _pf _bM hm8 hdiag hm2 hcov
  rcases hfind_spec m A hm8 hdiag hm2 hcov with
    ⟨S, ⟨hS_sign, hS_det⟩, hfind_eq⟩ | ⟨hnotpf, hfind_eq⟩
  · left
    refine ⟨⟨S, hS_sign, hS_det⟩, ?_⟩
    have hS_vals : ∀ i j, S i j = 0 ∨ S i j = 1 ∨ S i j = -1 := by
      intro i j
      cases hA : A i j
      · exact Or.inl ((hS_sign i j).1 hA)
      · exact Or.inr ((hS_sign i j).2 hA)
    have hdet_pos : 0 < Matrix.det S := by
      rw [hS_det]
      omega
    have hdet_eq := hdet_spec m S hm8 hS_vals hdet_pos
    rw [hS_det, Int.toNat_natCast] at hdet_eq
    simp only [condComp, hfind_eq, hdet_eq]
    rfl
  · right
    refine ⟨hnotpf, ?_⟩
    simp only [condComp, hfind_eq]

end OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
