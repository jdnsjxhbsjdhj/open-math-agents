import OMAStatements.S_mo_396317
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.Finiteness.Basic

-- Problem: Finite simple groups of automorphisms of finite simple Lie algebras
-- Upstream: formal-conjectures statements/mo-396317.lean:0 (declaration OMA.S_mo_396317.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/396317 (user203598)
-- Background: group-algebra derivations as in D. S. Passman, Simple Lie
-- algebras of Witt-type, Corollary 1.6. Compare arXiv:1404.1149, Theorem 2.1, for
-- the classical description of the automorphism group over an algebraically
-- closed field. We construct the action over the prime field directly.

namespace OMA.P_mo_396317

open OMA.S_mo_396317
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

section General

variable {R : Type*} [CommRing R] [Algebra K R]
abbrev Der (R : Type*) [CommRing R] [Algebra K R] := Derivation K R R

lemma half (I : LieIdeal K (Der R)) (D : Der R) (h : D + D ∈ I) : D ∈ I := by
  have hn : (2 : K) ≠ 0 := by decide
  rw [← two_smul K D] at h
  have u := I.smul_mem (2 : K)⁻¹ h
  rw [smul_smul, inv_mul_cancel₀ hn, one_smul] at u
  exact u

lemma bracket (D : Der R) (r : R) : ⁅D, r • D⁆ = D r • D := by
  apply Derivation.ext
  intro z
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz]
  ring

-- If D and fD belong to the ideal, every multiple of D(f)D does.
lemma twice (I : LieIdeal K (Der R)) {D : Der R} (h : D ∈ I) (f : R) (hf : f • D ∈ I) (y : R) :
    (y * D f) • D ∈ I := by
  apply half
  have h₁ := lie_mem_left K (Der R) I D ((y*f) • D) h
  have h₂ := lie_mem_left K (Der R) I (f • D) (y • D) hf
  have e : (y * D f) • D + (y * D f) • D = ⁅D, (y*f) • D⁆ - ⁅f • D, y • D⁆ := by
    apply Derivation.ext
    intro z
    simp only [Derivation.commutator_apply, Derivation.sub_apply, Derivation.add_apply,
      Derivation.smul_apply, smul_eq_mul, Derivation.leibniz]
    ring
  rw [e]
  exact I.sub_mem h₁ h₂

-- Crux: an ideal containing a derivation taking a unit value is the whole
-- Lie algebra. The second derivative trick avoids any division by nonunits.
theorem all_of_unit (I : LieIdeal K (Der R)) {D : Der R} (h : D ∈ I)
    (x t : R) (ht : t * D x = 1) : I = ⊤ := by
  have hf : D x • D ∈ I := by rw [← bracket]; exact lie_mem_left K (Der R) I _ _ h
  have hx : (x * D x) • D ∈ I := by
    apply half
    rw [← add_smul, ← smul_eq_mul, ← Derivation.leibniz, ← bracket]
    exact lie_mem_left K (Der R) I _ _ h
  have multiples (r : R) : r • D ∈ I := by
    have e : r*t*t * D (x * D x) - r*t*t*x * D (D x) = r := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      calc
        _ = r * (t * D x) * (t * D x) := by ring
        _ = r := by rw [ht, mul_one, mul_one]
    have H := I.sub_mem (twice I h _ hx (r*t*t)) (twice I h _ hf (r*t*t*x))
    rwa [← sub_smul, e] at H
  apply top_unique
  intro E _
  have e : ⁅t • D, x • E⁆ - ⁅(t*x) • D, E⁆ - (t * E x) • D = E := by
    apply Derivation.ext
    intro z
    simp only [Derivation.commutator_apply, Derivation.sub_apply,
      Derivation.smul_apply, smul_eq_mul, Derivation.leibniz]
    calc
      _ = (t * D x) * E z := by ring
      _ = E z := by rw [ht, one_mul]
  rw [← e]
  exact I.sub_mem (I.sub_mem (lie_mem_left K (Der R) I _ _ (multiples t))
    (lie_mem_left K (Der R) I _ _ (multiples (t*x)))) (multiples _)

def transport (f : R ≃ₐ[K] R) (D : Der R) : Der R :=
  Derivation.mk' (f.toLinearMap.comp ((D : R →ₗ[K] R).comp f.symm.toLinearMap)) (by
    intro a b
    simp [Derivation.leibniz, smul_eq_mul])

theorem transport_apply (f : R ≃ₐ[K] R) (D : Der R) (x : R) :
    transport f D x = f (D (f.symm x)) := rfl

def adj (f : R ≃ₐ[K] R) : Der R ≃ₗ⁅K⁆ Der R where
  toFun := transport f
  map_add' D E := by
    apply Derivation.ext
    intro x
    simp [transport_apply]
  map_smul' c D := by
    apply Derivation.ext
    intro x
    simp [transport_apply]
  map_lie' := by
    intro D E
    apply Derivation.ext
    intro x
    simp [transport_apply, Derivation.commutator_apply]
  invFun := transport f.symm
  left_inv D := by
    apply Derivation.ext
    intro x
    simp [transport_apply]
  right_inv D := by
    apply Derivation.ext
    intro x
    simp [transport_apply]

lemma adj_eval (f : R ≃ₐ[K] R) (D : Der R) (x : R) : adj f D (f x) = f (D x) := by
  change transport f D (f x) = _
  rw [transport_apply, f.symm_apply_apply]

end General

variable {G : Type*} [Finite G]

open AddMonoidAlgebra

def diag (i : G) : A G →ₗ[K] A G where
  toFun a := ofCoeff (Finsupp.equivFunOnFinite.symm (fun y => y i * a.coeff y))
  map_add' a b := by
    apply coeff_injective
    ext y
    change y i * (a.coeff y + b.coeff y) = y i * a.coeff y + y i * b.coeff y
    exact mul_add _ _ _
  map_smul' c a := by
    apply coeff_injective
    ext y
    change y i * (c * a.coeff y) = c * (y i * a.coeff y)
    ring

lemma diag_single (i : G) (v : G → K) (c : K) :
    diag i (single v c) = single v (v i * c) := by
  classical
  apply coeff_injective
  ext y
  change y i * (Finsupp.single v c) y = (Finsupp.single v (v i * c)) y
  simp [Finsupp.single_apply]; split <;> simp_all

def torus (i : G) : W G :=
  Derivation.mk' (diag i) (by
    intro a b
    simp only [smul_eq_mul]
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add, add_mul, mul_add]; abel
    | single v c =>
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add b b' hb hb' => rw [mul_add, map_add, hb, hb', map_add, add_mul, mul_add]; abel
      | single w d =>
        simp only [single_mul_single, diag_single, Pi.add_apply]
        rw [add_comm w v, ← AddMonoidAlgebra.single_add]
        congr 1
        ring)

lemma torus_coeff (i : G) (x : A G) (v : G → K) :
    (torus i x).coeff v = v i * x.coeff v := rfl

def mon (v : G → K) : A G := single v 1

lemma torus_mon (i : G) (v : G → K) : torus i (mon v) = v i • mon v := by
  change diag i (single v 1) = _
  simp [diag_single, mon, smul_eq_mul]

omit [Finite G] in
lemma mon_detects (D : W G) (h : D ≠ 0) : ∃ v, D (mon v) ≠ 0 := by
  by_contra! hd
  apply h
  apply Derivation.ext
  intro a
  rw [Derivation.zero_apply]
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | single v c =>
    have e : single v c = c • mon v := by simp [mon, smul_eq_mul]
    rw [e, Derivation.map_smul, hd, smul_zero]

lemma cut (i : G) (v w y : G → K) (D : W G) :
    ((⁅torus i, D⁆ - (w i - v i) • D) (mon v)).coeff y =
      (y i - w i) * (D (mon v)).coeff y := by
  simp only [Derivation.sub_apply, Derivation.commutator_apply, torus_mon, Derivation.map_smul,
    Derivation.smul_apply, coeff_sub, Finsupp.sub_apply, coeff_smul, Finsupp.smul_apply,
    smul_eq_mul, torus_coeff]
  ring

-- Apply diagonal adjoint actions to eliminate the unwanted output
-- coefficients, one at a time, retaining a specified nonzero coefficient.
lemma isolate (I : LieIdeal K (W G)) {v y : G → K}
    (h : ∃ D ∈ I, (D (mon v)).coeff y ≠ 0) (s : Finset (G → K)) :
    ∃ D ∈ I, (D (mon v)).coeff y ≠ 0 ∧
      ∀ w ∈ s, y ≠ w → (D (mon v)).coeff w = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨D, hm, hn⟩ := h
    exact ⟨D, hm, hn, by simp⟩
  | @insert w s _ ih =>
    obtain ⟨D, hm, hn, hs⟩ := ih
    by_cases hw : y = w
    · exact ⟨D, hm, hn, by simpa [← hw] using hs⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    refine ⟨⁅torus i, D⁆ - (w i - v i) • D, I.sub_mem (I.lie_mem hm) (I.smul_mem _ hm),
      ?_, ?_⟩
    · rw [cut]
      exact mul_ne_zero (sub_ne_zero.mpr hi) hn
    · intro z hz hyz
      rw [cut]
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simp
      · rw [hs z hz hyz, mul_zero]

lemma ideals (I : LieIdeal K (W G)) : I = ⊥ ∨ I = ⊤ := by
  classical
  by_cases hb : ∀ D ∈ I, D = 0
  · exact Or.inl (bot_unique fun D hD => (LieSubmodule.mem_bot D).mpr (hb D hD))
  right
  push Not at hb
  obtain ⟨D, hm, hd⟩ := hb
  obtain ⟨v, hv⟩ := mon_detects D hd
  have hn : ∃ y, (D (mon v)).coeff y ≠ 0 := by
    by_contra! h
    apply hv
    apply coeff_injective
    ext y
    exact h y
  obtain ⟨y, hy⟩ := hn
  let _ := Fintype.ofFinite (G → K)
  obtain ⟨E, hE, hne, hz⟩ := isolate I (v := v) (y := y) ⟨D, hm, hy⟩ Finset.univ
  let c := (E (mon v)).coeff y
  have he : E (mon v) = single y c := by
    apply coeff_injective
    ext w
    change (E (mon v)).coeff w = (Finsupp.single y c) w
    by_cases e : y = w
    · subst w; simp [c]
    · rw [hz w (Finset.mem_univ _) e, Finsupp.single_apply, if_neg e]
  apply all_of_unit I hE (mon v) (single (-y) c⁻¹)
  have hc : c ≠ 0 := hne
  rw [he, single_mul_single, neg_add_cancel, inv_mul_cancel₀ hc]
  rfl

variable [Group G]

lemma nonabelian : ¬IsLieAbelian (W G) := by
  intro h
  let D := torus (1 : G)
  let x := mon (fun _ : G => (1 : K))
  have hx : D x = x := by simp [D, x, torus_mon]
  have h0 : ⁅D, x • D⁆ = 0 := h.trivial _ _
  rw [bracket, hx] at h0
  have e := DFunLike.congr_fun h0 x
  rw [Derivation.smul_apply, smul_eq_mul, hx, Derivation.zero_apply] at e
  have hc := congrArg (fun z : A G => z.coeff ((fun _ : G => (1 : K)) + (fun _ => 1))) e
  simp [x, mon, single_mul_single] at hc

omit [Finite G] in
lemma unity (a : A G) : perm (1 : G) a = a := by
  apply coeff_injective
  ext y
  rw [perm, coeff_domCongr]
  have h : (shift (1 : G)).symm y = y := by ext i; simp [shift]
  rw [h]

omit [Finite G] in
lemma product (g h : G) (a : A G) : perm (g * h) a = perm g (perm h a) := by
  apply coeff_injective
  ext y
  simp only [perm, coeff_domCongr]
  congr 1
  funext i
  change y (g * h * i) = y (g * (h * i))
  rw [mul_assoc]

lemma faithful : Function.Injective (fun g : G => adj (perm g)) := by
  classical
  intro g h e
  let v : G → K := Pi.single g 1
  have formula (k : G) :
      adj (perm k) (torus (1 : G)) (mon v) = v k • mon v := by
    let w := (shift k).symm v
    have ep : perm k (mon w) = mon v := by simp [perm, mon, w, domCongr_single]
    have a := adj_eval (perm k) (torus (1 : G)) (mon w)
    rw [torus_mon, map_smul, ep] at a
    have hw : w 1 = v k := by change v (k * 1) = v k; rw [mul_one]
    rwa [hw] at a
  have hh := formula g
  change adj (perm g) = adj (perm h) at e
  rw [e, formula] at hh
  have c := congrArg (fun z : A G => z.coeff v) hh
  by_contra ne
  simp [v, mon, Ne.symm ne] at c

omit [Group G] in
lemma fin : Module.Finite K (W G) := by
  have : Finite (A G) := Finite.of_injective
    (fun z : A G => fun y => z.coeff y)
    (fun _ _ h => coeff_injective (Finsupp.ext (congrFun h)))
  have : Finite (W G) := Finite.of_injective
    (fun D : W G => fun x => D x) (fun _ _ h => Derivation.ext (congrFun h))
  infer_instance

theorem allGroups : ∀ (G : Type*) [Group G] [Finite G],
    Module.Finite K (W G) ∧ LieAlgebra.IsSimple K (W G) ∧
    ∃ ρ : G → (W G ≃ₗ⁅K⁆ W G), Function.Injective ρ ∧
      (∀ D, ρ 1 D = D) ∧ (∀ g h D, ρ (g * h) D = ρ g (ρ h D)) ∧
      ∀ g D x, ρ g D (perm g x) = perm g (D x) := by
  intro G _ _
  refine ⟨fin (G := G), ⟨ideals, nonabelian⟩, fun g => adj (perm g), faithful, ?_, ?_, fun g => adj_eval (perm g)⟩
  · intro D
    apply Derivation.ext
    intro x
    simpa only [unity] using adj_eval (perm (1 : G)) D x
  · intro g h D
    apply Derivation.ext
    intro y
    obtain ⟨x, rfl⟩ := (perm (g*h)).surjective y
    rw [adj_eval, product, product, adj_eval, adj_eval]

end
end OMA.P_mo_396317

theorem OMA.solution : type_of% @OMA.S_mo_396317.main := by
  intro G _ _ _
  exact OMA.P_mo_396317.allGroups G
