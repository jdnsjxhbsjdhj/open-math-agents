import OMAStatements.S_mo_391981
import Mathlib

namespace Aux391981
open OMA.S_mo_391981
namespace Surf
open OMA.S_mo_391981.Surf
lemma add_c (a b : Surf) : (a.add b).c = a.c + b.c := rfl
lemma add_x (a b : Surf) : (a.add b).x = a.x + b.x := rfl
lemma add_y (a b : Surf) : (a.add b).y = a.y + b.y := rfl
lemma add_p (a b : Surf) : (a.add b).p = a.p + b.p := rfl
lemma sub_c (a b : Surf) : (a.sub b).c = a.c - b.c := rfl
lemma sub_x (a b : Surf) : (a.sub b).x = a.x - b.x := rfl
lemma sub_y (a b : Surf) : (a.sub b).y = a.y - b.y := rfl
lemma sub_p (a b : Surf) : (a.sub b).p = a.p - b.p := rfl
lemma mul_c (a b : Surf) : (a.mul b).c = a.c * b.c := rfl
lemma mul_x (a b : Surf) : (a.mul b).x = a.c * b.x + a.x * b.c := rfl
lemma mul_y (a b : Surf) : (a.mul b).y = a.c * b.y + a.y * b.c := rfl
lemma mul_p (a b : Surf) : (a.mul b).p = a.c * b.p + a.p * b.c + a.x * b.y + a.y * b.x := rfl

end Surf
namespace Coh
open OMA.S_mo_391981.Coh
lemma extS {a b : Surf} (h1 : a.c = b.c) (h2 : a.x = b.x) (h3 : a.y = b.y) (h4 : a.p = b.p) :
    a = b := by
  obtain ⟨_, _, _, _⟩ := a; obtain ⟨_, _, _, _⟩ := b
  simp only at h1 h2 h3 h4
  rw [h1, h2, h3, h4]

lemma extC {a b : Coh} (h0 : a.p₀ = b.p₀) (h1 : a.p₁ = b.p₁) (h2 : a.p₂ = b.p₂) (h3 : a.p₃ = b.p₃)
    (h4 : a.p₄ = b.p₄) (h5 : a.p₅ = b.p₅) (hu : a.u = b.u) (hv : a.v = b.v) : a = b := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := a; obtain ⟨_, _, _, _, _, _, _, _⟩ := b
  simp only at h0 h1 h2 h3 h4 h5 hu hv
  rw [h0, h1, h2, h3, h4, h5, hu, hv]

lemma ext' {a b : Coh} (h : a.p₀ = b.p₀ ∧ a.p₁ = b.p₁ ∧ a.p₂ = b.p₂ ∧ a.p₃ = b.p₃ ∧ a.p₄ = b.p₄ ∧
    a.p₅ = b.p₅ ∧ a.u.c = b.u.c ∧ a.u.x = b.u.x ∧ a.u.y = b.u.y ∧ a.u.p = b.u.p ∧
    a.v.c = b.v.c ∧ a.v.x = b.v.x ∧ a.v.y = b.v.y ∧ a.v.p = b.v.p) : a = b := by
  obtain ⟨h0, h1, h2, h3, h4, h5, a1, a2, a3, a4, b1, b2, b3, b4⟩ := h
  exact extC h0 h1 h2 h3 h4 h5 (extS a1 a2 a3 a4) (extS b1 b2 b3 b4)

lemma zero_p₀ : (0 : Coh).p₀ = 0 := rfl
lemma zero_p₁ : (0 : Coh).p₁ = 0 := rfl
lemma zero_p₂ : (0 : Coh).p₂ = 0 := rfl
lemma zero_p₃ : (0 : Coh).p₃ = 0 := rfl
lemma zero_p₄ : (0 : Coh).p₄ = 0 := rfl
lemma zero_p₅ : (0 : Coh).p₅ = 0 := rfl
lemma zero_uc : (0 : Coh).u.c = 0 := rfl
lemma zero_ux : (0 : Coh).u.x = 0 := rfl
lemma zero_uy : (0 : Coh).u.y = 0 := rfl
lemma zero_up : (0 : Coh).u.p = 0 := rfl
lemma zero_vc : (0 : Coh).v.c = 0 := rfl
lemma zero_vx : (0 : Coh).v.x = 0 := rfl
lemma zero_vy : (0 : Coh).v.y = 0 := rfl
lemma zero_vp : (0 : Coh).v.p = 0 := rfl
lemma one_p₀ : (1 : Coh).p₀ = 1 := rfl
lemma one_p₁ : (1 : Coh).p₁ = 0 := rfl
lemma one_p₂ : (1 : Coh).p₂ = 0 := rfl
lemma one_p₃ : (1 : Coh).p₃ = 0 := rfl
lemma one_p₄ : (1 : Coh).p₄ = 0 := rfl
lemma one_p₅ : (1 : Coh).p₅ = 0 := rfl
lemma one_uc : (1 : Coh).u.c = 0 := rfl
lemma one_ux : (1 : Coh).u.x = 0 := rfl
lemma one_uy : (1 : Coh).u.y = 0 := rfl
lemma one_up : (1 : Coh).u.p = 0 := rfl
lemma one_vc : (1 : Coh).v.c = 0 := rfl
lemma one_vx : (1 : Coh).v.x = 0 := rfl
lemma one_vy : (1 : Coh).v.y = 0 := rfl
lemma one_vp : (1 : Coh).v.p = 0 := rfl
lemma add_p₀ (a b : Coh) : (a + b).p₀ = a.p₀ + b.p₀ := rfl
lemma add_p₁ (a b : Coh) : (a + b).p₁ = a.p₁ + b.p₁ := rfl
lemma add_p₂ (a b : Coh) : (a + b).p₂ = a.p₂ + b.p₂ := rfl
lemma add_p₃ (a b : Coh) : (a + b).p₃ = a.p₃ + b.p₃ := rfl
lemma add_p₄ (a b : Coh) : (a + b).p₄ = a.p₄ + b.p₄ := rfl
lemma add_p₅ (a b : Coh) : (a + b).p₅ = a.p₅ + b.p₅ := rfl
lemma add_uc (a b : Coh) : (a + b).u.c = a.u.c + b.u.c := rfl
lemma add_ux (a b : Coh) : (a + b).u.x = a.u.x + b.u.x := rfl
lemma add_uy (a b : Coh) : (a + b).u.y = a.u.y + b.u.y := rfl
lemma add_up (a b : Coh) : (a + b).u.p = a.u.p + b.u.p := rfl
lemma add_vc (a b : Coh) : (a + b).v.c = a.v.c + b.v.c := rfl
lemma add_vx (a b : Coh) : (a + b).v.x = a.v.x + b.v.x := rfl
lemma add_vy (a b : Coh) : (a + b).v.y = a.v.y + b.v.y := rfl
lemma add_vp (a b : Coh) : (a + b).v.p = a.v.p + b.v.p := rfl
lemma neg_p₀ (a : Coh) : (-a).p₀ = -1 * a.p₀ := rfl
lemma neg_p₁ (a : Coh) : (-a).p₁ = -1 * a.p₁ := rfl
lemma neg_p₂ (a : Coh) : (-a).p₂ = -1 * a.p₂ := rfl
lemma neg_p₃ (a : Coh) : (-a).p₃ = -1 * a.p₃ := rfl
lemma neg_p₄ (a : Coh) : (-a).p₄ = -1 * a.p₄ := rfl
lemma neg_p₅ (a : Coh) : (-a).p₅ = -1 * a.p₅ := rfl
lemma neg_uc (a : Coh) : (-a).u.c = -1 * a.u.c := rfl
lemma neg_ux (a : Coh) : (-a).u.x = -1 * a.u.x := rfl
lemma neg_uy (a : Coh) : (-a).u.y = -1 * a.u.y := rfl
lemma neg_up (a : Coh) : (-a).u.p = -1 * a.u.p := rfl
lemma neg_vc (a : Coh) : (-a).v.c = -1 * a.v.c := rfl
lemma neg_vx (a : Coh) : (-a).v.x = -1 * a.v.x := rfl
lemma neg_vy (a : Coh) : (-a).v.y = -1 * a.v.y := rfl
lemma neg_vp (a : Coh) : (-a).v.p = -1 * a.v.p := rfl
lemma smul_p₀ (t : ℝ) (a : Coh) : (t • a).p₀ = t * a.p₀ := rfl
lemma smul_p₁ (t : ℝ) (a : Coh) : (t • a).p₁ = t * a.p₁ := rfl
lemma smul_p₂ (t : ℝ) (a : Coh) : (t • a).p₂ = t * a.p₂ := rfl
lemma smul_p₃ (t : ℝ) (a : Coh) : (t • a).p₃ = t * a.p₃ := rfl
lemma smul_p₄ (t : ℝ) (a : Coh) : (t • a).p₄ = t * a.p₄ := rfl
lemma smul_p₅ (t : ℝ) (a : Coh) : (t • a).p₅ = t * a.p₅ := rfl
lemma smul_uc (t : ℝ) (a : Coh) : (t • a).u.c = t * a.u.c := rfl
lemma smul_ux (t : ℝ) (a : Coh) : (t • a).u.x = t * a.u.x := rfl
lemma smul_uy (t : ℝ) (a : Coh) : (t • a).u.y = t * a.u.y := rfl
lemma smul_up (t : ℝ) (a : Coh) : (t • a).u.p = t * a.u.p := rfl
lemma smul_vc (t : ℝ) (a : Coh) : (t • a).v.c = t * a.v.c := rfl
lemma smul_vx (t : ℝ) (a : Coh) : (t • a).v.x = t * a.v.x := rfl
lemma smul_vy (t : ℝ) (a : Coh) : (t • a).v.y = t * a.v.y := rfl
lemma smul_vp (t : ℝ) (a : Coh) : (t • a).v.p = t * a.v.p := rfl
lemma mul_p₀ (a b : Coh) : (a * b).p₀ = a.p₀ * b.p₀ := rfl
lemma mul_p₁ (a b : Coh) : (a * b).p₁ = a.p₀ * b.p₁ + a.p₁ * b.p₀ := rfl
lemma mul_p₂ (a b : Coh) : (a * b).p₂ = a.p₀ * b.p₂ + a.p₁ * b.p₁ + a.p₂ * b.p₀ := rfl
lemma mul_p₃ (a b : Coh) : (a * b).p₃ = a.p₀ * b.p₃ + a.p₁ * b.p₂ + a.p₂ * b.p₁ + a.p₃ * b.p₀
    + 4 * (cube a b).c := rfl
lemma mul_p₄ (a b : Coh) : (a * b).p₄ = a.p₀ * b.p₄ + a.p₁ * b.p₃ + a.p₂ * b.p₂ + a.p₃ * b.p₁
    + a.p₄ * b.p₀ + (2 * (cube a b).x + (cube a b).y) := rfl
lemma mul_p₅ (a b : Coh) : (a * b).p₅ = a.p₀ * b.p₅ + a.p₁ * b.p₄ + a.p₂ * b.p₃ + a.p₃ * b.p₂
    + a.p₄ * b.p₁ + a.p₅ * b.p₀ + (cube a b).p := rfl
lemma mul_u (a b : Coh) : (a * b).u =
    (((res a).mul b.u).add ((res b).mul a.u)).sub (Surf.chern₂.mul (cube a b)) := rfl
lemma mul_v (a b : Coh) : (a * b).v = (((((res a).mul b.v).add ((res b).mul a.v)).add
    (a.u.mul b.u)).add (Surf.chern₁.mul (cube a b))).sub (Surf.chern₂.mul (a.v.mul b.v)) := rfl

end Coh
end Aux391981

namespace Aux391981
open OMA.S_mo_391981

section criterion
variable {H : Type} [CommRing H] [Algebra ℝ H] {gr : ℕ → Submodule ℝ H} [SetLike.GradedMonoid gr]
  {A : Subalgebra ℝ H} {d : ℕ} {ℓ : H} {I : H →ₗ[ℝ] ℝ}

lemma pw_mem (h : ℓ ∈ piece gr A 1) (k : ℕ) {n m : ℕ} (hm : k + n = m) {a : H}
    (ha : a ∈ piece gr A n) : ℓ ^ k * a ∈ piece gr A m := by
  subst hm
  refine ⟨A.mul_mem (A.pow_mem h.1 k) ha.1, ?_⟩
  have h1 : ℓ ^ k ∈ gr (k • 1) := SetLike.pow_mem_graded k h.2
  rw [smul_eq_mul, mul_one] at h1
  exact SetLike.mul_mem_graded h1 ha.2

/-- multiplication by a power of `ℓ` -/
noncomputable def lef (h : ℓ ∈ piece gr A 1) (k n m : ℕ) (hm : k + n = m) :
    piece gr A n →ₗ[ℝ] piece gr A m where
  toFun a := ⟨ℓ ^ k * a.1, pw_mem h k hm a.2⟩
  map_add' a b := Subtype.ext (mul_add _ _ _)
  map_smul' t a := Subtype.ext (mul_smul_comm _ _ _)

lemma inj (h : HodgeRiemann gr A d ℓ I) {n : ℕ} (hn : 2 * n ≤ d) {a : H} (ha : a ∈ piece gr A n)
    (h0 : ℓ ^ (d - 2 * n) * a = 0) : a = 0 := by
  by_contra hne
  have := h.pos n hn a ha hne (by rw [pow_succ', mul_assoc, h0, mul_zero])
  rw [h0, zero_mul, map_zero, mul_zero] at this
  exact lt_irrefl _ this

lemma lef_inj (h : HodgeRiemann gr A d ℓ I) {n : ℕ} (hn : 2 * n ≤ d) :
    Function.Injective (lef h.mem (d - 2 * n) n (d - n) (by omega)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  exact Subtype.ext (inj h hn a.2 (congrArg Subtype.val ha))

lemma dim_le (hf : ∀ n, FiniteDimensional ℝ (piece gr A n)) (h : HodgeRiemann gr A d ℓ I) {n : ℕ}
    (hn : 2 * n ≤ d) :
    Module.finrank ℝ (piece gr A n) ≤ Module.finrank ℝ (piece gr A (d - n)) :=
  haveI := hf (d - n)
  LinearMap.finrank_le_finrank_of_injective (lef_inj h hn)

lemma hl_of_dim (hf : ∀ n, FiniteDimensional ℝ (piece gr A n)) (h : HodgeRiemann gr A d ℓ I)
    (hs : DimensionSymmetry gr A d) : HardLefschetz gr A d ℓ := by
  intro n hn b hb
  haveI := hf n
  haveI := hf (d - n)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hs n (by omega))).1 (lef_inj h hn)
  obtain ⟨a, ha⟩ := hsurj ⟨b, hb⟩
  have ha' : ℓ ^ (d - 2 * n) * a.1 = b := congrArg Subtype.val ha
  refine ⟨a.1, ⟨a.2, ha'⟩, ?_⟩
  rintro c ⟨hc, hcb⟩
  have : c - a.1 = 0 := inj h hn (Submodule.sub_mem _ hc a.2) (by rw [mul_sub, hcb, ha', sub_self])
  exact sub_eq_zero.1 this

lemma pd_low (h : HodgeRiemann gr A d ℓ I) (hl : HardLefschetz gr A d ℓ) (n : ℕ) (hn : 2 * n ≤ d) :
    ∀ a ∈ piece gr A n, (∀ b ∈ piece gr A (d - n), I (a * b) = 0) → a = 0 := by
  induction n with
  | zero =>
    intro a ha hb
    by_contra hne
    have h1 : ℓ ^ (d - 2 * 0 + 1) * a = 0 := by
      have := pw_mem h.mem (d - 2 * 0 + 1) (m := d + 1) (by omega) ha
      rw [h.top _ (by omega)] at this
      exact this
    have h2 := h.pos 0 hn a ha hne h1
    have h3 := hb _ (pw_mem h.mem (d - 2 * 0) (m := d - 0) (by omega) ha)
    rw [mul_comm (ℓ ^ (d - 2 * 0) * a) a, h3, mul_zero] at h2
    exact lt_irrefl _ h2
  | succ n ih =>
    intro a ha hb
    obtain ⟨c, ⟨hc, hca⟩, -⟩ := hl n (by omega) (ℓ ^ (d - 2 * (n + 1) + 1) * a)
      (pw_mem h.mem _ (by omega) ha)
    have hc0 : c = 0 := by
      refine ih (by omega) c hc fun b hb' => ?_
      obtain ⟨c', ⟨hc', hcb⟩, -⟩ := hl n (by omega) b hb'
      have e : c * b = a * (ℓ ^ (d - 2 * (n + 1) + 1) * c') := by
        rw [← hcb]
        calc c * (ℓ ^ (d - 2 * n) * c') = (ℓ ^ (d - 2 * n) * c) * c' := by ring
          _ = a * (ℓ ^ (d - 2 * (n + 1) + 1) * c') := by rw [hca]; ring
      rw [e]
      exact hb _ (pw_mem h.mem _ (by omega) hc')
    by_contra hne
    have h2 := h.pos (n + 1) hn a ha hne (by rw [← hca, hc0, mul_zero])
    have h3 := hb _ (pw_mem h.mem (d - 2 * (n + 1)) (m := d - (n + 1)) (by omega) ha)
    rw [mul_comm (ℓ ^ (d - 2 * (n + 1)) * a) a, h3, mul_zero] at h2
    exact lt_irrefl _ h2

lemma pd_of_hl (h : HodgeRiemann gr A d ℓ I) (hl : HardLefschetz gr A d ℓ) :
    PoincareDuality gr A d I := by
  intro n hn a ha hb
  by_cases h2 : 2 * n ≤ d
  · exact pd_low h hl n h2 a ha hb
  · have e : d - (d - n) = n := by omega
    obtain ⟨c, ⟨hc, hca⟩, -⟩ := hl (d - n) (by omega) a (by rwa [e])
    have hc0 : c = 0 := by
      refine pd_low h hl (d - n) (by omega) c hc fun b hb' => ?_
      obtain ⟨c', ⟨hc', hcb⟩, -⟩ := hl (d - n) (by omega) b hb'
      have e2 : c * b = a * c' := by rw [← hcb, ← hca]; ring
      rw [e2]
      exact hb _ hc'
    rw [← hca, hc0, mul_zero]

lemma dim_of_pd (hf : ∀ n, FiniteDimensional ℝ (piece gr A n)) (hp : PoincareDuality gr A d I) :
    DimensionSymmetry gr A d := by
  have key : ∀ n ≤ d, Module.finrank ℝ (piece gr A n) ≤ Module.finrank ℝ (piece gr A (d - n)) := by
    intro n hn
    haveI := hf n
    haveI := hf (d - n)
    let B : piece gr A n →ₗ[ℝ] Module.Dual ℝ (piece gr A (d - n)) :=
      ((LinearMap.mul ℝ H).compr₂ I).compl₁₂ (piece gr A n).subtype (piece gr A (d - n)).subtype
    have hB : Function.Injective B := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro a ha
      exact Subtype.ext (hp n hn a.1 a.2 fun b hb => LinearMap.congr_fun ha ⟨b, hb⟩)
    calc _ ≤ Module.finrank ℝ (Module.Dual ℝ (piece gr A (d - n))) :=
          LinearMap.finrank_le_finrank_of_injective hB
      _ = _ := Subspace.dual_finrank_eq
  intro n hn
  refine le_antisymm (key n hn) ?_
  have := key (d - n) (by omega)
  rwa [show d - (d - n) = n by omega] at this

lemma criterion (hf : ∀ n, FiniteDimensional ℝ (piece gr A n)) (h : HodgeRiemann gr A d ℓ I) :
    (∀ n, 2 * n ≤ d →
        Module.finrank ℝ (piece gr A n) ≤ Module.finrank ℝ (piece gr A (d - n))) ∧
      (DimensionSymmetry gr A d ↔ HardLefschetz gr A d ℓ) ∧
      (DimensionSymmetry gr A d ↔ PoincareDuality gr A d I) := by
  have a1 := hl_of_dim hf h
  have a2 := pd_of_hl h
  have a3 := dim_of_pd (I := I) (d := d) hf
  exact ⟨fun n hn => dim_le hf h hn, ⟨a1, fun h => a3 (a2 h)⟩, ⟨fun h => a2 (a1 h), a3⟩⟩

end criterion
end Aux391981
namespace Aux391981
open OMA.S_mo_391981

section example_

def sc (t : ℝ) (a : Coh) : Coh :=
  ⟨t ^ 0 * a.p₀, t ^ 1 * a.p₁, t ^ 2 * a.p₂, t ^ 3 * a.p₃, t ^ 4 * a.p₄, t ^ 5 * a.p₅,
    ⟨t ^ 1 * a.u.c, t ^ 2 * a.u.x, t ^ 2 * a.u.y, t ^ 3 * a.u.p⟩,
    ⟨t ^ 2 * a.v.c, t ^ 3 * a.v.x, t ^ 3 * a.v.y, t ^ 4 * a.v.p⟩⟩

lemma sc_mul (t : ℝ) (a b : Coh) : sc t (a * b) = sc t a * sc t b := by
  refine Coh.ext' ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sc, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p] <;>
    ring

lemma up {n k : ℕ} {t x : ℝ} (h : n ≠ k → x = 0) : t ^ k * x = t ^ n * x := by
  by_cases e : n = k
  · rw [e]
  · rw [h e, mul_zero, mul_zero]

lemma down {n k : ℕ} {x : ℝ} (h : (2 : ℝ) ^ k * x = 2 ^ n * x) (hne : n ≠ k) : x = 0 := by
  by_contra hx
  have h1 := mul_right_cancel₀ hx h
  exact hne (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h1).symm

lemma gr_iff {n : ℕ} {a : Coh} : a ∈ Coh.gr n ↔ ∀ t : ℝ, sc t a = t ^ n • a := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ t
    exact Coh.ext' ⟨up h0, up h1, up h2, up h3, up h4, up h5, up h6, up h7, up h8, up h9, up h10, up h11, up h12, up h13⟩
  · intro h
    have h2 := h 2
    exact ⟨down (congrArg (fun c : Coh => c.p₀) h2), down (congrArg (fun c : Coh => c.p₁) h2), down (congrArg (fun c : Coh => c.p₂) h2), down (congrArg (fun c : Coh => c.p₃) h2), down (congrArg (fun c : Coh => c.p₄) h2), down (congrArg (fun c : Coh => c.p₅) h2), down (congrArg (fun c : Coh => c.u.c) h2), down (congrArg (fun c : Coh => c.u.x) h2), down (congrArg (fun c : Coh => c.u.y) h2), down (congrArg (fun c : Coh => c.u.p) h2), down (congrArg (fun c : Coh => c.v.c) h2), down (congrArg (fun c : Coh => c.v.x) h2), down (congrArg (fun c : Coh => c.v.y) h2), down (congrArg (fun c : Coh => c.v.p) h2)⟩

instance grMonoid : SetLike.GradedMonoid Coh.gr where
  one_mem := ⟨fun h => absurd rfl h, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  mul_mem := by
    intro i j a b ha hb
    rw [gr_iff] at ha hb ⊢
    intro t
    rw [sc_mul, ha, hb, smul_mul_smul_comm, pow_add]

lemma piece_top (n : ℕ) : piece Coh.gr ⊤ n = Coh.gr n := by
  unfold piece
  rw [Algebra.top_toSubmodule, top_inf_eq]

lemma am2 : Coh.ample ^ 2 = ⟨0, 0, 9, 0, 0, 0, ⟨0, -6, -12, 0⟩, ⟨1, 0, 0, 0⟩⟩ := by
  rw [pow_two]
  refine Coh.ext' ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Coh.ample, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p] <;>
    norm_num

lemma am3 : Coh.ample ^ 3 = ⟨0, 0, 0, 23, 0, 0, ⟨0, 0, 0, -80⟩, ⟨0, 5, 8, 0⟩⟩ := by
  rw [pow_succ, am2]
  refine Coh.ext' ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Coh.ample, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p] <;>
    norm_num

lemma am4 : Coh.ample ^ 4 = ⟨0, 0, 0, 0, 51, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 52⟩⟩ := by
  rw [pow_succ, am3]
  refine Coh.ext' ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Coh.ample, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p] <;>
    norm_num

lemma am5 : Coh.ample ^ 5 = ⟨0, 0, 0, 0, 0, 101, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ := by
  rw [pow_succ, am4]
  refine Coh.ext' ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Coh.ample, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p] <;>
    norm_num

def el0 (p : ℝ) : Coh := ⟨p, 0, 0, 0, 0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

lemma el0_mem (p : ℝ) : el0 p ∈ Coh.gr 0 :=
  ⟨fun h => absurd rfl h, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

lemma el0_eq {a : Coh} (h : a ∈ Coh.gr 0) : a = el0 a.p₀ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact Coh.ext' ⟨rfl, h1 (by decide), h2 (by decide), h3 (by decide), h4 (by decide), h5 (by decide), h6 (by decide), h7 (by decide), h8 (by decide), h9 (by decide), h10 (by decide), h11 (by decide), h12 (by decide), h13 (by decide)⟩

lemma dim0 : Module.finrank ℝ (Coh.gr 0) = 1 := by
  let e : Coh.gr 0 ≃ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun a => ![a.1.p₀]
      map_add' := by intro a b; funext i; fin_cases i <;> rfl
      map_smul' := by intro t a; funext i; fin_cases i <;> rfl
      invFun := fun f => ⟨el0 (f 0), el0_mem _⟩
      left_inv := fun a => Subtype.ext (el0_eq a.2).symm
      right_inv := by intro f; funext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

def el1 (p c : ℝ) : Coh := ⟨0, p, 0, 0, 0, 0, ⟨c, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

lemma el1_mem (p c : ℝ) : el1 p c ∈ Coh.gr 1 :=
  ⟨fun _ => rfl, fun h => absurd rfl h, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun h => absurd rfl h, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

lemma el1_eq {a : Coh} (h : a ∈ Coh.gr 1) : a = el1 a.p₁ a.u.c := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact Coh.ext' ⟨h0 (by decide), rfl, h2 (by decide), h3 (by decide), h4 (by decide), h5 (by decide), rfl, h7 (by decide), h8 (by decide), h9 (by decide), h10 (by decide), h11 (by decide), h12 (by decide), h13 (by decide)⟩

lemma dim1 : Module.finrank ℝ (Coh.gr 1) = 2 := by
  let e : Coh.gr 1 ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun a => ![a.1.p₁, a.1.u.c]
      map_add' := by intro a b; funext i; fin_cases i <;> rfl
      map_smul' := by intro t a; funext i; fin_cases i <;> rfl
      invFun := fun f => ⟨el1 (f 0) (f 1), el1_mem _ _⟩
      left_inv := fun a => Subtype.ext (el1_eq a.2).symm
      right_inv := by intro f; funext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

def el2 (p x y v : ℝ) : Coh := ⟨0, 0, p, 0, 0, 0, ⟨0, x, y, 0⟩, ⟨v, 0, 0, 0⟩⟩

lemma el2_mem (p x y v : ℝ) : el2 p x y v ∈ Coh.gr 2 :=
  ⟨fun _ => rfl, fun _ => rfl, fun h => absurd rfl h, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun h => absurd rfl h, fun h => absurd rfl h, fun _ => rfl, fun h => absurd rfl h, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

lemma el2_eq {a : Coh} (h : a ∈ Coh.gr 2) : a = el2 a.p₂ a.u.x a.u.y a.v.c := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact Coh.ext' ⟨h0 (by decide), h1 (by decide), rfl, h3 (by decide), h4 (by decide), h5 (by decide), h6 (by decide), rfl, rfl, h9 (by decide), rfl, h11 (by decide), h12 (by decide), h13 (by decide)⟩

lemma dim2 : Module.finrank ℝ (Coh.gr 2) = 4 := by
  let e : Coh.gr 2 ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun a => ![a.1.p₂, a.1.u.x, a.1.u.y, a.1.v.c]
      map_add' := by intro a b; funext i; fin_cases i <;> rfl
      map_smul' := by intro t a; funext i; fin_cases i <;> rfl
      invFun := fun f => ⟨el2 (f 0) (f 1) (f 2) (f 3), el2_mem _ _ _ _⟩
      left_inv := fun a => Subtype.ext (el2_eq a.2).symm
      right_inv := by intro f; funext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

def el3 (p s z w : ℝ) : Coh := ⟨0, 0, 0, p, 0, 0, ⟨0, 0, 0, s⟩, ⟨0, z, w, 0⟩⟩

lemma el3_mem (p s z w : ℝ) : el3 p s z w ∈ Coh.gr 3 :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun h => absurd rfl h, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun h => absurd rfl h, fun _ => rfl, fun h => absurd rfl h, fun h => absurd rfl h, fun _ => rfl⟩

lemma el3_eq {a : Coh} (h : a ∈ Coh.gr 3) : a = el3 a.p₃ a.u.p a.v.x a.v.y := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact Coh.ext' ⟨h0 (by decide), h1 (by decide), h2 (by decide), rfl, h4 (by decide), h5 (by decide), h6 (by decide), h7 (by decide), h8 (by decide), rfl, h10 (by decide), rfl, rfl, h13 (by decide)⟩

lemma dim3 : Module.finrank ℝ (Coh.gr 3) = 4 := by
  let e : Coh.gr 3 ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun a => ![a.1.p₃, a.1.u.p, a.1.v.x, a.1.v.y]
      map_add' := by intro a b; funext i; fin_cases i <;> rfl
      map_smul' := by intro t a; funext i; fin_cases i <;> rfl
      invFun := fun f => ⟨el3 (f 0) (f 1) (f 2) (f 3), el3_mem _ _ _ _⟩
      left_inv := fun a => Subtype.ext (el3_eq a.2).symm
      right_inv := by intro f; funext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

def el4 (p r : ℝ) : Coh := ⟨0, 0, 0, 0, p, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, r⟩⟩

lemma el4_mem (p r : ℝ) : el4 p r ∈ Coh.gr 4 :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun h => absurd rfl h, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun h => absurd rfl h⟩

lemma el4_eq {a : Coh} (h : a ∈ Coh.gr 4) : a = el4 a.p₄ a.v.p := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact Coh.ext' ⟨h0 (by decide), h1 (by decide), h2 (by decide), h3 (by decide), rfl, h5 (by decide), h6 (by decide), h7 (by decide), h8 (by decide), h9 (by decide), h10 (by decide), h11 (by decide), h12 (by decide), rfl⟩

lemma dim4 : Module.finrank ℝ (Coh.gr 4) = 2 := by
  let e : Coh.gr 4 ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun a => ![a.1.p₄, a.1.v.p]
      map_add' := by intro a b; funext i; fin_cases i <;> rfl
      map_smul' := by intro t a; funext i; fin_cases i <;> rfl
      invFun := fun f => ⟨el4 (f 0) (f 1), el4_mem _ _⟩
      left_inv := fun a => Subtype.ext (el4_eq a.2).symm
      right_inv := by intro f; funext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

def el5 (p : ℝ) : Coh := ⟨0, 0, 0, 0, 0, p, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

lemma el5_mem (p : ℝ) : el5 p ∈ Coh.gr 5 :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun h => absurd rfl h, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

lemma el5_eq {a : Coh} (h : a ∈ Coh.gr 5) : a = el5 a.p₅ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact Coh.ext' ⟨h0 (by decide), h1 (by decide), h2 (by decide), h3 (by decide), h4 (by decide), rfl, h6 (by decide), h7 (by decide), h8 (by decide), h9 (by decide), h10 (by decide), h11 (by decide), h12 (by decide), h13 (by decide)⟩

lemma dim5 : Module.finrank ℝ (Coh.gr 5) = 1 := by
  let e : Coh.gr 5 ≃ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun a => ![a.1.p₅]
      map_add' := by intro a b; funext i; fin_cases i <;> rfl
      map_smul' := by intro t a; funext i; fin_cases i <;> rfl
      invFun := fun f => ⟨el5 (f 0), el5_mem _⟩
      left_inv := fun a => Subtype.ext (el5_eq a.2).symm
      right_inv := by intro f; funext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

lemma top_zero {n : ℕ} (hn : 5 < n) : Coh.gr n = ⊥ := by
  rw [eq_bot_iff]
  rintro a ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  exact Coh.ext' ⟨h0 (by omega), h1 (by omega), h2 (by omega), h3 (by omega), h4 (by omega), h5 (by omega), h6 (by omega), h7 (by omega), h8 (by omega), h9 (by omega), h10 (by omega), h11 (by omega), h12 (by omega), h13 (by omega)⟩

lemma form0 (p : ℝ) : Coh.integral (Coh.ample ^ 5 * el0 p * el0 p) = 101 * p ^ 2 := by
  rw [am5]
  change Coh.p₅ _ = _
  simp only [el0, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p]
  ring

lemma form1 (p c : ℝ) : Coh.integral (Coh.ample ^ 3 * el1 p c * el1 p c) =
    23 * p ^ 2 + 36 * p * c + 2 * c ^ 2 := by
  rw [am3]
  change Coh.p₅ _ = _
  simp only [el1, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p]
  ring

lemma prim1 (p c : ℝ) : (Coh.ample ^ 4 * el1 p c).p₅ = 51 * p + 52 * c := by
  rw [am4]
  simp only [el1, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p]
  ring

lemma form2 (p x y v : ℝ) : Coh.integral (Coh.ample ^ 1 * el2 p x y v * el2 p x y v) =
    3 * p ^ 2 - 8 * p * v + 2 * v ^ 2 - 8 * v * x - 2 * v * y - 2 * x * y := by
  rw [pow_one]
  change Coh.p₅ _ = _
  simp only [el2, Coh.ample, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p]
  ring

lemma prim2 (p x y v : ℝ) : (Coh.ample ^ 2 * el2 p x y v).p₄ = 9 * p - 6 * v + 2 * x + y := by
  rw [am2]
  simp only [el2, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p]
  ring

lemma prim2' (p x y v : ℝ) :
    (Coh.ample ^ 2 * el2 p x y v).v.p = 4 * p - 20 * v - 2 * x - 2 * y := by
  rw [am2]
  simp only [el2, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p]
  ring

lemma ample_mem : Coh.ample ∈ Coh.gr 1 := el1_mem 3 (-1)

lemma hr_top : HodgeRiemann Coh.gr ⊤ 5 Coh.ample Coh.integral := by
  refine ⟨by rw [piece_top]; exact ample_mem, fun n hn => by rw [piece_top, top_zero hn], ?_⟩
  intro n hn a ha hne hp
  rw [piece_top] at ha
  have hn' : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hn' with rfl | rfl | rfl
  · rw [el0_eq ha] at hne ⊢
    have hp0 : a.p₀ ≠ 0 := by
      intro h0; rw [h0] at hne; exact hne rfl
    have h1 : Coh.integral (Coh.ample ^ (5 - 2 * 0) * el0 a.p₀ * el0 a.p₀) = _ := form0 a.p₀
    rw [h1]
    positivity
  · rw [el1_eq ha] at hne hp ⊢
    generalize a.p₁ = p at *
    generalize a.u.c = c at *
    have h1 : Coh.integral (Coh.ample ^ (5 - 2 * 1) * el1 p c * el1 p c) = _ := form1 p c
    have h2 : 51 * p + 52 * c = 0 := by
      rw [← prim1]; exact congrArg Coh.p₅ hp
    have hc : c = -51 / 52 * p := by linarith
    have hp0 : p ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hc
      rw [hc] at hne; exact hne rfl
    rw [h1, hc]
    have : 0 < p ^ 2 := by positivity
    nlinarith
  · rw [el2_eq ha] at hne hp ⊢
    generalize a.p₂ = p at *
    generalize a.u.x = x at *
    generalize a.u.y = y at *
    generalize a.v.c = v at *
    have h1 : Coh.integral (Coh.ample ^ (5 - 2 * 2) * el2 p x y v * el2 p x y v) = _ :=
      form2 p x y v
    have h2 : 9 * p - 6 * v + 2 * x + y = 0 := by
      rw [← prim2]; exact congrArg Coh.p₄ hp
    have h3 : 4 * p - 20 * v - 2 * x - 2 * y = 0 := by
      rw [← prim2']; exact congrArg (fun b : Coh => b.v.p) hp
    have hx : x = -11 * p + 16 * v := by linarith
    have hy : y = 13 * p - 26 * v := by linarith
    have e : 3 * p ^ 2 - 8 * p * v + 2 * v ^ 2 - 8 * v * x - 2 * v * y - 2 * x * y =
        (289 * p - 467 * v) ^ 2 / 289 + 973 / 289 * v ^ 2 := by
      rw [hx, hy]; ring
    rw [h1, e]
    by_cases hv : v = 0
    · have hp0 : p ≠ 0 := by
        rintro rfl
        rw [hv, mul_zero, mul_zero, add_zero] at hx
        rw [hv, mul_zero, mul_zero, sub_zero] at hy
        rw [hx, hy, hv] at hne; exact hne rfl
      rw [hv]
      have : 0 < p ^ 2 := by positivity
      nlinarith
    · have : 0 < v ^ 2 := by positivity
      have := sq_nonneg (289 * p - 467 * v)
      nlinarith

lemma hr_mono {H : Type} [CommRing H] [Algebra ℝ H] {gr : ℕ → Submodule ℝ H} {A B : Subalgebra ℝ H}
    {d : ℕ} {ℓ : H} {I : H →ₗ[ℝ] ℝ} (h : HodgeRiemann gr B d ℓ I) (hAB : A ≤ B) (hl : ℓ ∈ A) :
    HodgeRiemann gr A d ℓ I := by
  have hm : ∀ n, piece gr A n ≤ piece gr B n := fun n a ha => ⟨hAB ha.1, ha.2⟩
  exact ⟨⟨hl, h.mem.2⟩, fun n hn => eq_bot_iff.2 ((hm n).trans (h.top n hn).le),
    fun n hn a ha => h.pos n hn a (hm n ha)⟩

/-- the subalgebra where the `E`-part of degree two is a multiple of `E H` -/
def D : Subalgebra ℝ Coh where
  carrier := {a | a.u.y = 2 * a.u.x}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    simp only [Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p]
    rw [ha, hb]
    ring
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    simp only [Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p]
    rw [ha, hb]
    ring
  algebraMap_mem' := by
    intro t
    exact (mul_zero (2 : ℝ)).symm


lemma mon_HH : Coh.hyperplane * Coh.hyperplane = ⟨0, 0, 1, 0, 0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ := by
  refine Coh.ext' ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Coh.hyperplane, Coh.exceptional, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p] <;>
    norm_num

lemma mon_HHH : Coh.hyperplane * Coh.hyperplane * Coh.hyperplane = ⟨0, 0, 0, 1, 0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ := by
  rw [mon_HH]
  refine Coh.ext' ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Coh.hyperplane, Coh.exceptional, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p] <;>
    norm_num

lemma mon_HHHH : Coh.hyperplane * Coh.hyperplane * Coh.hyperplane * Coh.hyperplane = ⟨0, 0, 0, 0, 1, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ := by
  rw [mon_HHH]
  refine Coh.ext' ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Coh.hyperplane, Coh.exceptional, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p] <;>
    norm_num

lemma mon_HHHHH : Coh.hyperplane * Coh.hyperplane * Coh.hyperplane * Coh.hyperplane * Coh.hyperplane = ⟨0, 0, 0, 0, 0, 1, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ := by
  rw [mon_HHHH]
  refine Coh.ext' ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Coh.hyperplane, Coh.exceptional, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p] <;>
    norm_num

lemma mon_HE : Coh.hyperplane * Coh.exceptional = ⟨0, 0, 0, 0, 0, 0, ⟨0, 1, 2, 0⟩, ⟨0, 0, 0, 0⟩⟩ := by
  refine Coh.ext' ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Coh.hyperplane, Coh.exceptional, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p] <;>
    norm_num

lemma mon_HHE : Coh.hyperplane * Coh.hyperplane * Coh.exceptional = ⟨0, 0, 0, 0, 0, 0, ⟨0, 0, 0, 4⟩, ⟨0, 0, 0, 0⟩⟩ := by
  rw [mon_HH]
  refine Coh.ext' ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Coh.hyperplane, Coh.exceptional, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p] <;>
    norm_num

lemma mon_EE : Coh.exceptional * Coh.exceptional = ⟨0, 0, 0, 0, 0, 0, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩ := by
  refine Coh.ext' ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Coh.hyperplane, Coh.exceptional, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p] <;>
    norm_num

lemma mon_HEE : Coh.hyperplane * (Coh.exceptional * Coh.exceptional) = ⟨0, 0, 0, 0, 0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 1, 2, 0⟩⟩ := by
  rw [mon_EE]
  refine Coh.ext' ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Coh.hyperplane, Coh.exceptional, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p] <;>
    norm_num

lemma mon_EEE : Coh.exceptional * Coh.exceptional * Coh.exceptional = ⟨0, 0, 0, 4, 0, 0, ⟨0, 0, 0, -28⟩, ⟨0, 4, 10, 0⟩⟩ := by
  rw [mon_EE]
  refine Coh.ext' ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Coh.hyperplane, Coh.exceptional, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p] <;>
    norm_num

lemma mon_HHEE : Coh.hyperplane * Coh.hyperplane * (Coh.exceptional * Coh.exceptional) = ⟨0, 0, 0, 0, 0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 4⟩⟩ := by
  rw [mon_HH, mon_EE]
  refine Coh.ext' ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Coh.hyperplane, Coh.exceptional, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p] <;>
    norm_num

lemma expand (a : Coh) (ha : a.u.y = 2 * a.u.x) :
    a = a.p₀ • 1 + a.p₁ • Coh.hyperplane + a.p₂ • (Coh.hyperplane * Coh.hyperplane)
      + (a.p₃ - 2 * (a.v.y - 2 * a.v.x)) • (Coh.hyperplane * Coh.hyperplane * Coh.hyperplane)
      + a.p₄ • (Coh.hyperplane * Coh.hyperplane * Coh.hyperplane * Coh.hyperplane)
      + a.p₅ • (Coh.hyperplane * Coh.hyperplane * Coh.hyperplane * Coh.hyperplane * Coh.hyperplane)
      + a.u.c • Coh.exceptional + a.u.x • (Coh.hyperplane * Coh.exceptional)
      + ((a.u.p + 14 * (a.v.y - 2 * a.v.x)) / 4) •
        (Coh.hyperplane * Coh.hyperplane * Coh.exceptional)
      + a.v.c • (Coh.exceptional * Coh.exceptional)
      + (5 * a.v.x - 2 * a.v.y) • (Coh.hyperplane * (Coh.exceptional * Coh.exceptional))
      + ((a.v.y - 2 * a.v.x) / 2) • (Coh.exceptional * Coh.exceptional * Coh.exceptional)
      + (a.v.p / 4) •
        (Coh.hyperplane * Coh.hyperplane * (Coh.exceptional * Coh.exceptional)) := by
  rw [mon_HHHHH, mon_HHHH, mon_HHH, mon_HHEE, mon_HHE, mon_HEE, mon_EEE, mon_HH, mon_HE, mon_EE]
  refine Coh.ext' ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Coh.hyperplane, Coh.exceptional, ha, Coh.zero_p₀, Coh.zero_p₁, Coh.zero_p₂, Coh.zero_p₃, Coh.zero_p₄, Coh.zero_p₅, Coh.zero_uc,
      Coh.zero_ux, Coh.zero_uy, Coh.zero_up, Coh.zero_vc, Coh.zero_vx, Coh.zero_vy,
      Coh.zero_vp, Coh.one_p₀, Coh.one_p₁, Coh.one_p₂, Coh.one_p₃, Coh.one_p₄, Coh.one_p₅,
      Coh.one_uc, Coh.one_ux, Coh.one_uy, Coh.one_up, Coh.one_vc, Coh.one_vx, Coh.one_vy,
      Coh.one_vp, Coh.add_p₀, Coh.add_p₁, Coh.add_p₂, Coh.add_p₃, Coh.add_p₄, Coh.add_p₅,
      Coh.add_uc, Coh.add_ux, Coh.add_uy, Coh.add_up, Coh.add_vc, Coh.add_vx, Coh.add_vy,
      Coh.add_vp, Coh.neg_p₀, Coh.neg_p₁, Coh.neg_p₂, Coh.neg_p₃, Coh.neg_p₄, Coh.neg_p₅,
      Coh.neg_uc, Coh.neg_ux, Coh.neg_uy, Coh.neg_up, Coh.neg_vc, Coh.neg_vx, Coh.neg_vy,
      Coh.neg_vp, Coh.smul_p₀, Coh.smul_p₁, Coh.smul_p₂, Coh.smul_p₃, Coh.smul_p₄,
      Coh.smul_p₅, Coh.smul_uc, Coh.smul_ux, Coh.smul_uy, Coh.smul_up, Coh.smul_vc,
      Coh.smul_vx, Coh.smul_vy, Coh.smul_vp, Coh.mul_p₀, Coh.mul_p₁, Coh.mul_p₂, Coh.mul_p₃,
      Coh.mul_p₄, Coh.mul_p₅, Coh.mul_u, Coh.mul_v, Coh.cube, Coh.res, Surf.chern₁,
      Surf.chern₂, Surf.add_c, Surf.add_x, Surf.add_y, Surf.add_p, Surf.sub_c, Surf.sub_x,
      Surf.sub_y, Surf.sub_p, Surf.mul_c, Surf.mul_x, Surf.mul_y, Surf.mul_p] <;>
    ring

lemma poly_mem {R : Type} [CommRing R] [Algebra ℝ R] {A : Subalgebra ℝ R} {H E : R} (hH : H ∈ A)
    (hE : E ∈ A) (c0 c1 c2 c3 c4 c5 d0 d1 d2 e0 e1 f0 e2 : ℝ) :
    c0 • (1 : R) + c1 • H + c2 • (H * H) + c3 • (H * H * H) + c4 • (H * H * H * H)
      + c5 • (H * H * H * H * H) + d0 • E + d1 • (H * E) + d2 • (H * H * E) + e0 • (E * E)
      + e1 • (H * (E * E)) + f0 • (E * E * E) + e2 • (H * H * (E * E)) ∈ A := by
  have h2 := A.mul_mem hH hH
  have h3 := A.mul_mem h2 hH
  have h4 := A.mul_mem h3 hH
  have h5 := A.mul_mem h4 hH
  have g2 := A.mul_mem hE hE
  have s := fun (t : ℝ) {x : R} (hx : x ∈ A) => A.smul_mem hx t
  exact A.add_mem (A.add_mem (A.add_mem (A.add_mem (A.add_mem (A.add_mem (A.add_mem (A.add_mem
    (A.add_mem (A.add_mem (A.add_mem (A.add_mem (s _ A.one_mem) (s _ hH)) (s _ h2)) (s _ h3))
    (s _ h4)) (s _ h5)) (s _ hE)) (s _ (A.mul_mem hH hE))) (s _ (A.mul_mem h2 hE))) (s _ g2))
    (s _ (A.mul_mem hH g2))) (s _ (A.mul_mem g2 hE))) (s _ (A.mul_mem h2 g2))

lemma adjoin_eq : Coh.divisorAlgebra = D := by
  refine le_antisymm (Algebra.adjoin_le ?_) ?_
  · rintro a (rfl | rfl)
    · exact (mul_zero (2 : ℝ)).symm
    · exact (mul_zero (2 : ℝ)).symm
  · intro a ha
    have hH : Coh.hyperplane ∈ Coh.divisorAlgebra := Algebra.subset_adjoin (Or.inl rfl)
    have hE : Coh.exceptional ∈ Coh.divisorAlgebra := Algebra.subset_adjoin (Or.inr rfl)
    rw [expand a ha]
    exact poly_mem hH hE _ _ _ _ _ _ _ _ _ _ _ _ _

lemma pieceD {n : ℕ} (hn : n ≠ 2) : piece Coh.gr D n = Coh.gr n := by
  refine le_antisymm inf_le_right fun a ha => ⟨?_, ha⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := ha
  change a.u.y = 2 * a.u.x
  rw [h7 hn, h8 hn, mul_zero]

lemma dimD2 : Module.finrank ℝ (piece Coh.gr D 2) = 3 := by
  let e : piece Coh.gr D 2 ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun a => ![a.1.p₂, a.1.u.x, a.1.v.c]
      map_add' := by intro a b; funext i; fin_cases i <;> rfl
      map_smul' := by intro t a; funext i; fin_cases i <;> rfl
      invFun := fun f => ⟨el2 (f 0) (f 1) (2 * f 1) (f 2), rfl, el2_mem _ _ _ _⟩
      left_inv := by
        intro a
        refine Subtype.ext ?_
        have h1 : a.1.u.y = 2 * a.1.u.x := a.2.1
        have h2 := el2_eq a.2.2
        rw [h1] at h2
        exact h2.symm
      right_inv := by intro f; funext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

instance finCoh : FiniteDimensional ℝ Coh := by
  let e : Coh →ₗ[ℝ] (Fin 14 → ℝ) :=
    { toFun := fun a => ![a.p₀, a.p₁, a.p₂, a.p₃, a.p₄, a.p₅, a.u.c, a.u.x, a.u.y, a.u.p, a.v.c, a.v.x, a.v.y, a.v.p]
      map_add' := by intro a b; funext i; fin_cases i <;> rfl
      map_smul' := by intro t a; funext i; fin_cases i <;> rfl }
  refine FiniteDimensional.of_injective e fun a b h => ?_
  exact Coh.ext' ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3, congrFun h 4, congrFun h 5, congrFun h 6, congrFun h 7, congrFun h 8, congrFun h 9, congrFun h 10, congrFun h 11, congrFun h 12, congrFun h 13⟩

lemma dims_top : (List.range 6).map (fun n => Module.finrank ℝ (piece Coh.gr ⊤ n)) =
    [1, 2, 4, 4, 2, 1] := by
  have t0 : Module.finrank ℝ (piece Coh.gr ⊤ 0) = 1 := by
    rw [piece_top]; exact dim0
  have t1 : Module.finrank ℝ (piece Coh.gr ⊤ 1) = 2 := by
    rw [piece_top]; exact dim1
  have t2 : Module.finrank ℝ (piece Coh.gr ⊤ 2) = 4 := by
    rw [piece_top]; exact dim2
  have t3 : Module.finrank ℝ (piece Coh.gr ⊤ 3) = 4 := by
    rw [piece_top]; exact dim3
  have t4 : Module.finrank ℝ (piece Coh.gr ⊤ 4) = 2 := by
    rw [piece_top]; exact dim4
  have t5 : Module.finrank ℝ (piece Coh.gr ⊤ 5) = 1 := by
    rw [piece_top]; exact dim5
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.cons_append]
  rw [t0, t1, t2, t3, t4, t5]

lemma dims_D : (List.range 6).map (fun n => Module.finrank ℝ (piece Coh.gr D n)) =
    [1, 2, 3, 4, 2, 1] := by
  have t0 : Module.finrank ℝ (piece Coh.gr D 0) = 1 := by
    rw [pieceD (by decide)]; exact dim0
  have t1 : Module.finrank ℝ (piece Coh.gr D 1) = 2 := by
    rw [pieceD (by decide)]; exact dim1
  have t2 : Module.finrank ℝ (piece Coh.gr D 2) = 3 := dimD2
  have t3 : Module.finrank ℝ (piece Coh.gr D 3) = 4 := by
    rw [pieceD (by decide)]; exact dim3
  have t4 : Module.finrank ℝ (piece Coh.gr D 4) = 2 := by
    rw [pieceD (by decide)]; exact dim4
  have t5 : Module.finrank ℝ (piece Coh.gr D 5) = 1 := by
    rw [pieceD (by decide)]; exact dim5
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.cons_append]
  rw [t0, t1, t2, t3, t4, t5]

lemma sym_top : DimensionSymmetry Coh.gr ⊤ 5 := by
  intro n hn
  rw [piece_top, piece_top]
  interval_cases n
  · exact dim0.trans dim5.symm
  · exact dim1.trans dim4.symm
  · exact dim2.trans dim3.symm
  · exact dim3.trans dim2.symm
  · exact dim4.trans dim1.symm
  · exact dim5.trans dim0.symm

lemma nsym_D : ¬ DimensionSymmetry Coh.gr D 5 := by
  intro h
  have := h 2 (by norm_num)
  rw [dimD2, pieceD (n := 5 - 2) (by decide)] at this
  have h3 : (3 : ℕ) = 4 := this.trans dim3
  omega

end example_
end Aux391981

open OMA.S_mo_391981 Aux391981 in
theorem OMA.solution : type_of% @OMA.S_mo_391981.main := by
  refine ⟨fun H _ _ gr _ A d ℓ I hf h => criterion hf h, grMonoid, hr_top, ?_, ?_, dims_top, ?_, ?_, ?_⟩
  · exact (criterion (fun _ => inferInstance) hr_top).2.1.1 sym_top
  · exact (criterion (fun _ => inferInstance) hr_top).2.2.1 sym_top
  · rw [adjoin_eq]
    exact hr_mono hr_top le_top (by change (0 : ℝ) = 2 * 0; norm_num)
  · rw [adjoin_eq]; exact dims_D
  · rw [adjoin_eq]; exact nsym_D
