import OMAStatements.S_mo_138838
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_138838

theorem comm_left {d : ℕ} {c : Lattice d → Lattice d → UnitAddCircle} (h : IsCocycle c)
    (x y z : Lattice d) :
    c (x + y) z - c z (x + y) = (c x z - c z x) + (c y z - c z y) := by
  have h1 := h x y z
  have h2 := h z x y
  have h3 := h x z y
  rw [add_comm z x] at h2
  rw [add_comm z y] at h3
  linear_combination (norm := module) h1 + h2 - h3

structure Ext {d : ℕ} (c : Lattice d → Lattice d → UnitAddCircle) where
  a : UnitAddCircle
  v : Lattice d

theorem Ext.ext' {d : ℕ} {c : Lattice d → Lattice d → UnitAddCircle} {p q : Ext c}
    (h1 : p.a = q.a) (h2 : p.v = q.v) : p = q := by
  cases p; cases q; cases h1; cases h2; rfl

theorem c_zero_left {d : ℕ} {c : Lattice d → Lattice d → UnitAddCircle} (h : IsCocycle c)
    (x : Lattice d) : c 0 x = c 0 0 := by
  have h1 := h 0 0 x
  simp only [zero_add] at h1
  exact (add_right_cancel h1).symm

noncomputable abbrev extGroup {d : ℕ} (c : Lattice d → Lattice d → UnitAddCircle)
    (h : IsCocycle c) (hs : ∀ x y, c x y = c y x) : AddCommGroup (Ext c) :=
  letI : Add (Ext c) := ⟨fun p q => ⟨p.a + q.a + c p.v q.v, p.v + q.v⟩⟩
  letI : Zero (Ext c) := ⟨⟨-c 0 0, 0⟩⟩
  letI : Neg (Ext c) := ⟨fun p => ⟨-p.a - c (-p.v) p.v - c 0 0, -p.v⟩⟩
  have hc : ∀ p q : Ext c, p + q = q + p := fun p q => by
    apply Ext.ext'
    · change p.a + q.a + c p.v q.v = q.a + p.a + c q.v p.v
      rw [hs p.v q.v, add_comm p.a]
    · exact add_comm p.v q.v
  have hz : ∀ p : Ext c, 0 + p = p := fun p => by
    apply Ext.ext'
    · change -c 0 0 + p.a + c 0 p.v = p.a
      rw [c_zero_left h p.v]; abel
    · exact zero_add p.v
  { AddGroup.ofLeftAxioms
      (fun p q r => by
        apply Ext.ext'
        · change p.a + q.a + c p.v q.v + r.a + c (p.v + q.v) r.v
            = p.a + (q.a + r.a + c q.v r.v) + c p.v (q.v + r.v)
          linear_combination (norm := module) h p.v q.v r.v
        · exact add_assoc p.v q.v r.v)
      hz
      (fun p => by
        apply Ext.ext'
        · change -p.a - c (-p.v) p.v - c 0 0 + p.a + c (-p.v) p.v = -c 0 0
          abel
        · exact neg_add_cancel p.v) with
    add_comm := hc }

theorem cob_of_symm {d : ℕ} {c : Lattice d → Lattice d → UnitAddCircle} (h : IsCocycle c)
    (hs : ∀ x y, c x y = c y x) : IsCoboundary c := by
  letI := extGroup c h hs
  let π : Ext c →+ Lattice d := AddMonoidHom.mk' (fun p => p.v) (fun _ _ => rfl)
  have hπ : Function.Surjective π.toIntLinearMap := fun v => ⟨⟨0, v⟩, rfl⟩
  obtain ⟨s, hs'⟩ := Module.projective_lifting_property π.toIntLinearMap LinearMap.id hπ
  have hv : ∀ x, (s x).v = x := fun x => LinearMap.congr_fun hs' x
  refine ⟨fun x => -(s x).a, fun x y => ?_⟩
  have h1 : (s (x + y)).a = (s x).a + (s y).a + c (s x).v (s y).v :=
    congrArg Ext.a (map_add s x y)
  rw [hv, hv] at h1
  dsimp only
  rw [h1]; abel

theorem cob_iff {d : ℕ} {c : Lattice d → Lattice d → UnitAddCircle} (h : IsCocycle c) :
    IsCoboundary c ↔ ∀ x y, c x y - c y x = 0 := by
  constructor
  · rintro ⟨f, hf⟩ x y
    rw [hf, hf, add_comm y x]; abel
  · exact fun H => cob_of_symm h fun x y => sub_eq_zero.mp (H x y)

theorem exists_cocycle {d : ℕ} (β : Lattice d →+ Lattice d →+ UnitAddCircle)
    (hβ : ∀ x, β x x = 0) :
    ∃ c : Lattice d → Lattice d → UnitAddCircle, IsCocycle c ∧
        ∀ x y, c x y - c y x = β x y := by
  let b : Fin d → Fin d → UnitAddCircle := fun i j => β (Pi.single i 1) (Pi.single j 1)
  have hanti : ∀ x y, β y x = - β x y := fun x y => by
    have := hβ (x + y)
    simp only [map_add, AddMonoidHom.add_apply, hβ, zero_add, add_zero] at this
    first
      | exact eq_neg_of_add_eq_zero_left this
      | exact eq_neg_of_add_eq_zero_right this
  have hdec : ∀ x : Lattice d, x = ∑ i, x i • (Pi.single i 1 : Lattice d) := fun x => by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hexp : ∀ x y, β x y = ∑ i, ∑ j, (x i * y j) • b i j := fun x y => by
    conv_lhs => rw [hdec x, hdec y]
    simp only [map_sum, map_zsmul, AddMonoidHom.finset_sum_apply, AddMonoidHom.zsmul_apply,
      Finset.smul_sum, smul_smul, b]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  refine ⟨fun x y => ∑ i, ∑ j, if i < j then (x i * y j) • b i j else 0, ?_, ?_⟩
  · intro x y z
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [Pi.add_apply]; module
    · rfl
  · intro x y
    rw [hexp]
    dsimp only
    rw [Finset.sum_comm (f := fun i j => if i < j then (y i * x j) • b i j else 0)]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 : b j i = - b i j := hanti _ _
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, hij.not_gt]
    · subst hij
      have : b i i = 0 := hβ _
      simp [this]
    · simp [hij, hij.not_gt, h1, mul_comm]

theorem U_comp {d : ℕ} {c : Lattice d → Lattice d → UnitAddCircle} (h : IsCocycle c)
    (a b : Lattice d) (ψ : Lattice d → ℂ) (x : Lattice d) :
    U c a (U c b ψ) x = (AddCircle.toCircle (c a b) : ℂ) * U c (a + b) ψ x := by
  simp only [U]
  rw [← mul_assoc, ← mul_assoc, ← Circle.coe_mul, ← Circle.coe_mul, ← AddCircle.toCircle_add,
    ← AddCircle.toCircle_add, h x a b, add_assoc]

theorem U_comm {d : ℕ} {c : Lattice d → Lattice d → UnitAddCircle} (h : IsCocycle c)
    (a b : Lattice d) (ψ : Lattice d → ℂ) (x : Lattice d) :
    U c a (U c b ψ) x = (AddCircle.toCircle (c a b - c b a) : ℂ) * U c b (U c a ψ) x := by
  rw [U_comp h, U_comp h, ← mul_assoc, ← Circle.coe_mul, ← AddCircle.toCircle_add,
    sub_add_cancel, add_comm b a]

end OMA_Helpers

open OMA.S_mo_138838 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_138838.main := by
  intro d
  refine ⟨fun c h => ⟨fun x => sub_self _, comm_left h, fun x y z => ?_⟩,
    fun c h => cob_iff h, exists_cocycle, fun c h => ⟨U_comp h, U_comm h, ?_⟩⟩
  · linear_combination (norm := module) -comm_left h y z x
  · rw [cob_iff h]
    constructor
    · intro H a b ψ
      funext x
      rw [U_comm h, H]
      simp
    · intro H a b
      have h1 := congrFun (H a b (fun _ => 1)) 0
      rw [U_comp h, U_comp h, add_comm b a] at h1
      have h2 : U c (a + b) (fun _ => 1) 0 ≠ 0 := by simp [U]
      have h3 := Circle.ext (mul_right_cancel₀ h2 h1)
      exact sub_eq_zero.mpr (AddCircle.injective_toCircle one_ne_zero h3)
