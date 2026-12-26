-- Credit: @longvvy
import OMAReductions.R_mo_426724_R1

namespace MO426724Engine
noncomputable section
open scoped BigOperators Classical Topology
open AlgebraicTopology CategoryTheory CategoryTheory.Limits
structure QChain where
  obj : ℕ → Type
  [addCommGroup : ∀ n, AddCommGroup (obj n)]
  [moduleQ : ∀ n, Module ℝ (obj n)]
  d : ∀ n, obj (n + 1) →ₗ[ℝ] obj n
  d_comp_d : ∀ n, (d n).comp (d (n + 1)) = 0
instance (C : QChain) (n : ℕ) : AddCommGroup (C.obj n) := C.addCommGroup n
instance (C : QChain) (n : ℕ) : Module ℝ (C.obj n) := C.moduleQ n
namespace QChain
variable (C D E : QChain)
def cycles (C : QChain) (n : ℕ) : Submodule ℝ (C.obj n) :=
  match n with
  | 0 => ⊤
  | n + 1 => LinearMap.ker (C.d n)
def boundaries (n : ℕ) : Submodule ℝ (C.obj n) :=
  LinearMap.range (C.d n)
lemma boundaries_le_cycles (n : ℕ) : C.boundaries n ≤ C.cycles n := by
  cases n with
  | zero => exact le_top
  | succ n =>
    rintro _ ⟨x, rfl⟩
    change C.d n (C.d (n + 1) x) = 0
    exact LinearMap.congr_fun (C.d_comp_d n) x
def boundariesSub (n : ℕ) : Submodule ℝ (C.cycles n) :=
  (C.boundaries n).comap (C.cycles n).subtype
abbrev H (n : ℕ) : Type :=
  (C.cycles n) ⧸ (C.boundariesSub n)
def mkH (n : ℕ) : C.cycles n →ₗ[ℝ] C.H n :=
  Submodule.mkQ (C.boundariesSub n)
lemma mkH_surjective (n : ℕ) : Function.Surjective (C.mkH n) :=
  Submodule.mkQ_surjective _
lemma mkH_eq_zero_iff (n : ℕ) (z : C.cycles n) :
    C.mkH n z = 0 ↔ z.val ∈ C.boundaries n := by
  rw [mkH, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl
lemma mkH_eq_iff (n : ℕ) (z₁ z₂ : C.cycles n) :
    C.mkH n z₁ = C.mkH n z₂ ↔ z₁.val - z₂.val ∈ C.boundaries n := by
  rw [← sub_eq_zero, ← map_sub, mkH_eq_zero_iff]
  rfl
end QChain
structure QChainMap (C D : QChain) where
  f : ∀ n, C.obj n →ₗ[ℝ] D.obj n
  comm : ∀ n, (D.d n).comp (f (n + 1)) = (f n).comp (C.d n)
namespace QChainMap
lemma ext {C D : QChain} {a b : QChainMap C D} (h : a.f = b.f) : a = b := by cases a; cases b; cases h; rfl
def id (C : QChain) : QChainMap C C where
  f _ := LinearMap.id
  comm _ := rfl
def comp {C D E : QChain} (g : QChainMap D E) (f : QChainMap C D) : QChainMap C E where
  f n := (g.f n).comp (f.f n)
  comm n := by
    rw [← LinearMap.comp_assoc, g.comm n, LinearMap.comp_assoc, f.comm n, ← LinearMap.comp_assoc]
lemma map_mem_cycles {C D : QChain} (φ : QChainMap C D) {n : ℕ} {x : C.obj n}
    (hx : x ∈ C.cycles n) : φ.f n x ∈ D.cycles n := by
  cases n with
  | zero => trivial
  | succ n =>
    change D.d n (φ.f (n + 1) x) = 0
    have h := LinearMap.congr_fun (φ.comm n) x
    simp only [LinearMap.comp_apply] at h
    rw [h, hx, map_zero]
lemma map_mem_boundaries {C D : QChain} (φ : QChainMap C D) {n : ℕ} {x : C.obj n}
    (hx : x ∈ C.boundaries n) : φ.f n x ∈ D.boundaries n := by
  rcases hx with ⟨y, rfl⟩
  refine ⟨φ.f (n + 1) y, ?_⟩
  have h := LinearMap.congr_fun (φ.comm n) y
  simpa only [LinearMap.comp_apply] using h
def HMap {C D : QChain} (φ : QChainMap C D) (n : ℕ) : C.H n →ₗ[ℝ] D.H n :=
  Submodule.mapQ (C.boundariesSub n) (D.boundariesSub n)
    ((φ.f n).restrict fun _ hx => φ.map_mem_cycles hx)
    (fun _ hx => φ.map_mem_boundaries hx)
@[simp]
lemma HMap_mkH {C D : QChain} (φ : QChainMap C D) (n : ℕ) (z : C.cycles n) :
    φ.HMap n (C.mkH n z) = D.mkH n ⟨φ.f n z.val, φ.map_mem_cycles z.property⟩ :=
  rfl
@[simp]
lemma HMap_id (C : QChain) (n : ℕ) : (QChainMap.id C).HMap n = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := C.mkH_surjective n x
  rfl
@[simp]
lemma HMap_comp {C D E : QChain} (ψ : QChainMap D E) (φ : QChainMap C D) (n : ℕ) :
    (ψ.comp φ).HMap n = (ψ.HMap n).comp (φ.HMap n) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := C.mkH_surjective n x
  rfl
end QChainMap
structure QHomotopy {C D : QChain} (φ ψ : QChainMap C D) where
  h : ∀ n, C.obj n →ₗ[ℝ] D.obj (n + 1)
  comm_zero : ∀ x : C.obj 0, D.d 0 (h 0 x) = φ.f 0 x - ψ.f 0 x
  comm_succ : ∀ n (x : C.obj (n + 1)),
    D.d (n + 1) (h (n + 1) x) + h n (C.d n x) = φ.f (n + 1) x - ψ.f (n + 1) x
lemma QHomotopy.HMap_eq {C D : QChain} {φ ψ : QChainMap C D}
    (H : QHomotopy φ ψ) (n : ℕ) : φ.HMap n = ψ.HMap n := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := C.mkH_surjective n x
  simp only [QChainMap.HMap_mkH, D.mkH_eq_iff]
  cases n with
  | zero =>
    exact ⟨H.h 0 z.val, H.comm_zero z.val⟩
  | succ n =>
    refine ⟨H.h (n + 1) z.val, ?_⟩
    have hz : C.d n z.val = 0 := z.property
    have h1 := H.comm_succ n z.val
    rw [hz, map_zero, add_zero] at h1
    exact h1
def QChainMap.HEquivOfHomotopy {C D : QChain} (φ : QChainMap C D) (ψ : QChainMap D C)
    (h₁ : QHomotopy (ψ.comp φ) (QChainMap.id C))
    (h₂ : QHomotopy (φ.comp ψ) (QChainMap.id D)) (n : ℕ) : C.H n ≃ₗ[ℝ] D.H n :=
  LinearEquiv.ofLinear (φ.HMap n) (ψ.HMap n)
    (by rw [← QChainMap.HMap_comp, h₂.HMap_eq n, QChainMap.HMap_id])
    (by rw [← QChainMap.HMap_comp, h₁.HMap_eq n, QChainMap.HMap_id])
structure QShortExact {A B C : QChain} (i : QChainMap A B) (p : QChainMap B C) : Prop where
  inj : ∀ n, Function.Injective (i.f n)
  surj : ∀ n, Function.Surjective (p.f n)
  exact : ∀ n, LinearMap.range (i.f n) = LinearMap.ker (p.f n)
namespace QShortExact
variable {A B C : QChain} {i : QChainMap A B} {p : QChainMap B C}
lemma p_comp_i (h : QShortExact i p) (n : ℕ) (a : A.obj n) : p.f n (i.f n a) = 0 := by
  have : i.f n a ∈ LinearMap.ker (p.f n) := by
    rw [← h.exact n]
    exact ⟨a, rfl⟩
  exact this
def deltaAux (h : QShortExact i p) (n : ℕ) (z : C.cycles (n + 1)) : A.cycles n := by
  let b : B.obj (n + 1) := Classical.choose (h.surj (n + 1) z.val)
  have hb : p.f (n + 1) b = z.val := Classical.choose_spec (h.surj (n + 1) z.val)
  have hdb_ker : B.d n b ∈ LinearMap.ker (p.f n) := by
    change p.f n (B.d n b) = 0
    have hc := LinearMap.congr_fun (p.comm n) b
    simp only [LinearMap.comp_apply] at hc
    rw [← hc, hb]
    exact z.property
  rw [← h.exact n] at hdb_ker
  let a : A.obj n := Classical.choose hdb_ker
  have ha : i.f n a = B.d n b := Classical.choose_spec hdb_ker
  refine ⟨a, ?_⟩
  cases n with
  | zero => trivial
  | succ m =>
    change A.d m a = 0
    apply h.inj m
    rw [map_zero]
    have hc := LinearMap.congr_fun (i.comm m) a
    simp only [LinearMap.comp_apply] at hc
    rw [← hc, ha]
    exact LinearMap.congr_fun (B.d_comp_d m) b
lemma delta_mem_cycles (h : QShortExact i p) (n : ℕ)
    (b : B.obj (n + 1)) (a : A.obj n) (ha : i.f n a = B.d n b) :
    a ∈ A.cycles n := by
  cases n with
  | zero => trivial
  | succ m =>
    change A.d m a = 0
    apply h.inj m
    rw [map_zero]
    have hc := LinearMap.congr_fun (i.comm m) a
    simp only [LinearMap.comp_apply] at hc
    rw [← hc, ha]
    exact LinearMap.congr_fun (B.d_comp_d m) b
lemma deltaAux_spec (h : QShortExact i p) (n : ℕ) (z : C.cycles (n + 1))
    (b : B.obj (n + 1)) (hb : p.f (n + 1) b = z.val)
    (a : A.obj n) (ha : i.f n a = B.d n b) (ha_cyc : a ∈ A.cycles n) :
    A.mkH n (h.deltaAux n z) = A.mkH n ⟨a, ha_cyc⟩ := by
  rw [A.mkH_eq_iff]
  dsimp only [deltaAux]
  set b₀ := Classical.choose (h.surj (n + 1) z.val)
  have hb₀ : p.f (n + 1) b₀ = z.val := Classical.choose_spec (h.surj (n + 1) z.val)
  have hdb₀ : B.d n b₀ ∈ LinearMap.range (i.f n) := by
    rw [h.exact n]
    change p.f n (B.d n b₀) = 0
    have hc := LinearMap.congr_fun (p.comm n) b₀
    simp only [LinearMap.comp_apply] at hc
    rw [← hc, hb₀]
    exact z.property
  set a₀ := Classical.choose hdb₀
  have ha₀ : i.f n a₀ = B.d n b₀ := Classical.choose_spec hdb₀
  have hdiff_ker : b₀ - b ∈ LinearMap.ker (p.f (n + 1)) := by
    change p.f (n + 1) (b₀ - b) = 0
    rw [map_sub, hb₀, hb, sub_self]
  rw [← h.exact (n + 1)] at hdiff_ker
  rcases hdiff_ker with ⟨a₁, ha₁⟩
  refine ⟨a₁, ?_⟩
  apply h.inj n
  have hc := LinearMap.congr_fun (i.comm n) a₁
  simp only [LinearMap.comp_apply] at hc
  rw [← hc, ha₁, map_sub, map_sub, ha₀, ha]
def delta (h : QShortExact i p) (n : ℕ) : C.H (n + 1) →ₗ[ℝ] A.H n :=
  Submodule.liftQ (C.boundariesSub (n + 1))
    { toFun := fun z => A.mkH n (h.deltaAux n z)
      map_add' := fun z₁ z₂ => by
        obtain ⟨b₁, hb₁⟩ := h.surj (n + 1) z₁.val
        obtain ⟨b₂, hb₂⟩ := h.surj (n + 1) z₂.val
        have h1 : B.d n b₁ ∈ LinearMap.range (i.f n) := by
          rw [h.exact n]; change p.f n (B.d n b₁) = 0
          have hc := LinearMap.congr_fun (p.comm n) b₁; simp only [LinearMap.comp_apply] at hc
          rw [← hc, hb₁]; exact z₁.property
        have h2 : B.d n b₂ ∈ LinearMap.range (i.f n) := by
          rw [h.exact n]; change p.f n (B.d n b₂) = 0
          have hc := LinearMap.congr_fun (p.comm n) b₂; simp only [LinearMap.comp_apply] at hc
          rw [← hc, hb₂]; exact z₂.property
        rcases h1 with ⟨a₁, ha₁⟩
        rcases h2 with ⟨a₂, ha₂⟩
        have hc1 := h.delta_mem_cycles n b₁ a₁ ha₁
        have hc2 := h.delta_mem_cycles n b₂ a₂ ha₂
        have hc12 : a₁ + a₂ ∈ A.cycles n := Submodule.add_mem _ hc1 hc2
        rw [h.deltaAux_spec n (z₁ + z₂) (b₁ + b₂) (by rw [map_add, hb₁, hb₂]; rfl) (a₁ + a₂)
              (by rw [map_add, ha₁, ha₂, map_add]) hc12,
            h.deltaAux_spec n z₁ b₁ hb₁ a₁ ha₁ hc1,
            h.deltaAux_spec n z₂ b₂ hb₂ a₂ ha₂ hc2,
            ← map_add]
        rfl
      map_smul' := fun r z => by
        obtain ⟨b, hb⟩ := h.surj (n + 1) z.val
        have h1 : B.d n b ∈ LinearMap.range (i.f n) := by
          rw [h.exact n]; change p.f n (B.d n b) = 0
          have hc := LinearMap.congr_fun (p.comm n) b; simp only [LinearMap.comp_apply] at hc
          rw [← hc, hb]; exact z.property
        rcases h1 with ⟨a, ha⟩
        have hc1 := h.delta_mem_cycles n b a ha
        have hcr : r • a ∈ A.cycles n := Submodule.smul_mem _ r hc1
        rw [RingHom.id_apply,
            h.deltaAux_spec n (r • z) (r • b) (by rw [map_smul, hb]; rfl) (r • a)
              (by rw [map_smul, ha, map_smul]) hcr,
            h.deltaAux_spec n z b hb a ha hc1,
            ← map_smul]
        rfl }
    (by
      intro z hz
      change A.mkH n (h.deltaAux n z) = 0
      rcases hz with ⟨c', hc'⟩
      obtain ⟨b', hb'⟩ := h.surj (n + 2) c'
      have hpb : p.f (n + 1) (B.d (n + 1) b') = z.val := by
        have hc := LinearMap.congr_fun (p.comm (n + 1)) b'
        simp only [LinearMap.comp_apply] at hc
        rw [← hc, hb', hc']
        rfl
      have ha : i.f n 0 = B.d n (B.d (n + 1) b') := by
        rw [map_zero]
        exact (LinearMap.congr_fun (B.d_comp_d n) b').symm
      rw [h.deltaAux_spec n z (B.d (n + 1) b') hpb 0 ha (Submodule.zero_mem _), A.mkH_eq_zero_iff]
      exact Submodule.zero_mem _)
lemma delta_mkH (h : QShortExact i p) (n : ℕ) (z : C.cycles (n + 1))
    (b : B.obj (n + 1)) (hb : p.f (n + 1) b = z.val)
    (a : A.obj n) (ha : i.f n a = B.d n b) (ha_cyc : a ∈ A.cycles n) :
    h.delta n (C.mkH (n + 1) z) = A.mkH n ⟨a, ha_cyc⟩ := by
  exact h.deltaAux_spec n z b hb a ha ha_cyc
lemma exact_at_B (h : QShortExact i p) (n : ℕ) :
    LinearMap.range (i.HMap n) = LinearMap.ker (p.HMap n) := by
  ext x
  obtain ⟨z, rfl⟩ := B.mkH_surjective n x
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := A.mkH_surjective n y
    rw [← hy, QChainMap.HMap_mkH, LinearMap.mem_ker, QChainMap.HMap_mkH, C.mkH_eq_zero_iff]
    change p.f n (i.f n a.val) ∈ C.boundaries n
    rw [h.p_comp_i n a.val]
    exact Submodule.zero_mem _
  · intro hx
    rw [LinearMap.mem_ker, QChainMap.HMap_mkH, C.mkH_eq_zero_iff] at hx
    rcases hx with ⟨c', hc'⟩
    obtain ⟨b', hb'⟩ := h.surj (n + 1) c'
    have hker : z.val - B.d n b' ∈ LinearMap.ker (p.f n) := by
      change p.f n (z.val - B.d n b') = 0
      rw [map_sub]
      have hc := LinearMap.congr_fun (p.comm n) b'
      simp only [LinearMap.comp_apply] at hc
      rw [← hc, hb', hc', sub_self]
    rw [← h.exact n] at hker
    rcases hker with ⟨a, ha⟩
    have ha_cyc : a ∈ A.cycles n := by
      cases n with
      | zero => trivial
      | succ m =>
        change A.d m a = 0
        apply h.inj m
        rw [map_zero]
        have hc := LinearMap.congr_fun (i.comm m) a
        simp only [LinearMap.comp_apply] at hc
        rw [← hc, ha, map_sub]
        have hz : B.d m z.val = 0 := z.property
        have hdd : B.d m (B.d (m + 1) b') = 0 := LinearMap.congr_fun (B.d_comp_d m) b'
        rw [hz, hdd, sub_self]
    refine ⟨A.mkH n ⟨a, ha_cyc⟩, ?_⟩
    rw [QChainMap.HMap_mkH, B.mkH_eq_iff]
    refine ⟨-b', ?_⟩
    change B.d n (-b') = i.f n a - z.val
    rw [map_neg, ha]
    abel
lemma exact_at_C (h : QShortExact i p) (n : ℕ) :
    LinearMap.range (p.HMap (n + 1)) = LinearMap.ker (h.delta n) := by
  ext x
  obtain ⟨z, rfl⟩ := C.mkH_surjective (n + 1) x
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨b, rfl⟩ := B.mkH_surjective (n + 1) y
    rw [← hy, LinearMap.mem_ker, QChainMap.HMap_mkH]
    rw [h.delta_mkH n ⟨p.f (n + 1) b.val, p.map_mem_cycles b.property⟩ b.val rfl 0
          (by rw [map_zero]; exact b.property.symm) (Submodule.zero_mem _)]
    exact map_zero _
  · intro hx
    rw [LinearMap.mem_ker] at hx
    obtain ⟨b, hb⟩ := h.surj (n + 1) z.val
    have hdb : B.d n b ∈ LinearMap.range (i.f n) := by
      rw [h.exact n]; change p.f n (B.d n b) = 0
      have hc := LinearMap.congr_fun (p.comm n) b; simp only [LinearMap.comp_apply] at hc
      rw [← hc, hb]; exact z.property
    rcases hdb with ⟨a, ha⟩
    have ha_cyc : a ∈ A.cycles n := by
      cases n with
      | zero => trivial
      | succ m =>
        change A.d m a = 0
        apply h.inj m; rw [map_zero]
        have hc := LinearMap.congr_fun (i.comm m) a; simp only [LinearMap.comp_apply] at hc
        rw [← hc, ha]; exact LinearMap.congr_fun (B.d_comp_d m) b
    rw [h.delta_mkH n z b hb a ha ha_cyc, A.mkH_eq_zero_iff] at hx
    rcases hx with ⟨a', ha'⟩
    have hcyc : b - i.f (n + 1) a' ∈ B.cycles (n + 1) := by
      change B.d n (b - i.f (n + 1) a') = 0
      rw [map_sub]
      have hc := LinearMap.congr_fun (i.comm n) a'; simp only [LinearMap.comp_apply] at hc
      rw [hc, ha', ha, sub_self]
    refine ⟨B.mkH (n + 1) ⟨b - i.f (n + 1) a', hcyc⟩, ?_⟩
    rw [QChainMap.HMap_mkH, C.mkH_eq_iff]
    change p.f (n + 1) (b - i.f (n + 1) a') - z.val ∈ C.boundaries (n + 1)
    rw [map_sub, hb, h.p_comp_i (n + 1) a', sub_zero, sub_self]
    exact Submodule.zero_mem _
lemma exact_at_A (h : QShortExact i p) (n : ℕ) :
    LinearMap.range (h.delta n) = LinearMap.ker (i.HMap n) := by
  ext x
  obtain ⟨a, rfl⟩ := A.mkH_surjective n x
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := C.mkH_surjective (n + 1) y
    obtain ⟨b, hb⟩ := h.surj (n + 1) z.val
    have hdb : B.d n b ∈ LinearMap.range (i.f n) := by
      rw [h.exact n]; change p.f n (B.d n b) = 0
      have hc := LinearMap.congr_fun (p.comm n) b; simp only [LinearMap.comp_apply] at hc
      rw [← hc, hb]; exact z.property
    rcases hdb with ⟨a₀, ha₀⟩
    have ha₀_cyc : a₀ ∈ A.cycles n := by
      cases n with
      | zero => trivial
      | succ m =>
        change A.d m a₀ = 0; apply h.inj m; rw [map_zero]
        have hc := LinearMap.congr_fun (i.comm m) a₀; simp only [LinearMap.comp_apply] at hc
        rw [← hc, ha₀]; exact LinearMap.congr_fun (B.d_comp_d m) b
    rw [h.delta_mkH n z b hb a₀ ha₀ ha₀_cyc] at hy
    rw [← hy, LinearMap.mem_ker, QChainMap.HMap_mkH, B.mkH_eq_zero_iff]
    exact ⟨b, ha₀.symm⟩
  · intro hx
    rw [LinearMap.mem_ker, QChainMap.HMap_mkH, B.mkH_eq_zero_iff] at hx
    rcases hx with ⟨b, hb⟩
    have hz_cyc : p.f (n + 1) b ∈ C.cycles (n + 1) := by
      change C.d n (p.f (n + 1) b) = 0
      have hc := LinearMap.congr_fun (p.comm n) b; simp only [LinearMap.comp_apply] at hc
      rw [hc, hb, h.p_comp_i n a.val]
    refine ⟨C.mkH (n + 1) ⟨p.f (n + 1) b, hz_cyc⟩, ?_⟩
    exact h.delta_mkH n ⟨p.f (n + 1) b, hz_cyc⟩ b rfl a.val hb.symm a.property
lemma surj_at_C_zero (h : QShortExact i p) : Function.Surjective (p.HMap 0) := by
  intro x
  obtain ⟨z, rfl⟩ := C.mkH_surjective 0 x
  obtain ⟨b, hb⟩ := h.surj 0 z.val
  refine ⟨B.mkH 0 ⟨b, trivial⟩, ?_⟩
  rw [QChainMap.HMap_mkH]
  congr 1
  exact Subtype.ext hb
lemma delta_natural {A' B' C' : QChain} {i' : QChainMap A' B'} {p' : QChainMap B' C'}
    (h : QShortExact i p) (h' : QShortExact i' p')
    (α : QChainMap A A') (β : QChainMap B B') (γ : QChainMap C C')
    (h1 : β.comp i = i'.comp α) (h2 : γ.comp p = p'.comp β) (n : ℕ) :
    (α.HMap n).comp (h.delta n) = (h'.delta n).comp (γ.HMap (n + 1)) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := C.mkH_surjective (n + 1) x
  obtain ⟨b, hb⟩ := h.surj (n + 1) z.val
  have hdb : B.d n b ∈ LinearMap.range (i.f n) := by
    rw [h.exact n]; change p.f n (B.d n b) = 0
    have hc := LinearMap.congr_fun (p.comm n) b; simp only [LinearMap.comp_apply] at hc
    rw [← hc, hb]; exact z.property
  rcases hdb with ⟨a, ha⟩
  have ha_cyc : a ∈ A.cycles n := by
    cases n with
    | zero => trivial
    | succ m =>
      change A.d m a = 0; apply h.inj m; rw [map_zero]
      have hc := LinearMap.congr_fun (i.comm m) a; simp only [LinearMap.comp_apply] at hc
      rw [← hc, ha]; exact LinearMap.congr_fun (B.d_comp_d m) b
  simp only [LinearMap.comp_apply, QChainMap.HMap_mkH]
  rw [h.delta_mkH n z b hb a ha ha_cyc, QChainMap.HMap_mkH]
  have hpb' : p'.f (n + 1) (β.f (n + 1) b) = γ.f (n + 1) z.val := by
    have h2' := congr_arg (fun φ : QChainMap B C' => φ.f (n + 1) b) h2
    simp only [QChainMap.comp, LinearMap.comp_apply] at h2'
    rw [← h2', hb]
  have ha' : i'.f n (α.f n a) = B'.d n (β.f (n + 1) b) := by
    have h1' := congr_arg (fun φ : QChainMap A B' => φ.f n a) h1
    simp only [QChainMap.comp, LinearMap.comp_apply] at h1'
    have hβ := LinearMap.congr_fun (β.comm n) b
    simp only [LinearMap.comp_apply] at hβ
    rw [← h1', ha, ← hβ]
  symm
  exact h'.delta_mkH n ⟨γ.f (n + 1) z.val, γ.map_mem_cycles z.property⟩
    (β.f (n + 1) b) hpb' (α.f n a) ha' (α.map_mem_cycles ha_cyc)
end QShortExact
section LinearAlgHelpers
variable {V₁ V₂ V₃ V₄ V₅ W₁ W₂ W₃ W₄ W₅ : Type*}
  [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
  [AddCommGroup V₃] [Module ℝ V₃] [AddCommGroup V₄] [Module ℝ V₄]
  [AddCommGroup V₅] [Module ℝ V₅]
  [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
  [AddCommGroup W₃] [Module ℝ W₃] [AddCommGroup W₄] [Module ℝ W₄]
  [AddCommGroup W₅] [Module ℝ W₅]
lemma five_lemma
    (a₁ : V₁ →ₗ[ℝ] V₂) (a₂ : V₂ →ₗ[ℝ] V₃) (a₃ : V₃ →ₗ[ℝ] V₄) (a₄ : V₄ →ₗ[ℝ] V₅)
    (b₁ : W₁ →ₗ[ℝ] W₂) (b₂ : W₂ →ₗ[ℝ] W₃) (b₃ : W₃ →ₗ[ℝ] W₄) (b₄ : W₄ →ₗ[ℝ] W₅)
    (f₁ : V₁ →ₗ[ℝ] W₁) (f₂ : V₂ →ₗ[ℝ] W₂) (f₃ : V₃ →ₗ[ℝ] W₃)
    (f₄ : V₄ →ₗ[ℝ] W₄) (f₅ : V₅ →ₗ[ℝ] W₅)
    (ha₂ : LinearMap.range a₁ = LinearMap.ker a₂)
    (ha₃ : LinearMap.range a₂ = LinearMap.ker a₃)
    (ha₄ : LinearMap.range a₃ = LinearMap.ker a₄)
    (hb₂ : LinearMap.range b₁ = LinearMap.ker b₂)
    (hb₃ : LinearMap.range b₂ = LinearMap.ker b₃)
    (hb₄ : LinearMap.range b₃ = LinearMap.ker b₄)
    (c₁ : f₂.comp a₁ = b₁.comp f₁)
    (c₂ : f₃.comp a₂ = b₂.comp f₂)
    (c₃ : f₄.comp a₃ = b₃.comp f₃)
    (c₄ : f₅.comp a₄ = b₄.comp f₄)
    (hf₁ : Function.Surjective f₁)
    (hf₂ : Function.Bijective f₂)
    (hf₄ : Function.Bijective f₄)
    (hf₅ : Function.Injective f₅) :
    Function.Bijective f₃ := by
  have hc₁ : ∀ x, f₂ (a₁ x) = b₁ (f₁ x) := fun x => LinearMap.congr_fun c₁ x
  have hc₂ : ∀ x, f₃ (a₂ x) = b₂ (f₂ x) := fun x => LinearMap.congr_fun c₂ x
  have hc₃ : ∀ x, f₄ (a₃ x) = b₃ (f₃ x) := fun x => LinearMap.congr_fun c₃ x
  have hc₄ : ∀ x, f₅ (a₄ x) = b₄ (f₄ x) := fun x => LinearMap.congr_fun c₄ x
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h4 : f₄ (a₃ x) = 0 := by rw [hc₃, hx, map_zero]
    have ha3x : a₃ x = 0 := hf₄.1 (by rw [h4, map_zero])
    have hx_ker : x ∈ LinearMap.ker a₃ := ha3x
    rw [← ha₃] at hx_ker
    rcases hx_ker with ⟨v₂, rfl⟩
    have hb2 : b₂ (f₂ v₂) = 0 := by rw [← hc₂, hx]
    have hf2_ker : f₂ v₂ ∈ LinearMap.ker b₂ := hb2
    rw [← hb₂] at hf2_ker
    rcases hf2_ker with ⟨w₁, hw₁⟩
    obtain ⟨v₁, rfl⟩ := hf₁ w₁
    have hfv : f₂ (a₁ v₁) = f₂ v₂ := by rw [hc₁, hw₁]
    have hv2 : a₁ v₁ = v₂ := hf₂.1 hfv
    rw [← hv2]
    have : a₁ v₁ ∈ LinearMap.ker a₂ := by rw [← ha₂]; exact ⟨v₁, rfl⟩
    exact this
  · intro w₃
    obtain ⟨v₄, hv₄⟩ := hf₄.2 (b₃ w₃)
    have h5 : f₅ (a₄ v₄) = 0 := by
      rw [hc₄, hv₄]
      have : b₃ w₃ ∈ LinearMap.ker b₄ := by rw [← hb₄]; exact ⟨w₃, rfl⟩
      exact this
    have ha4 : a₄ v₄ = 0 := hf₅ (by rw [h5, map_zero])
    have hv4_ker : v₄ ∈ LinearMap.ker a₄ := ha4
    rw [← ha₄] at hv4_ker
    rcases hv4_ker with ⟨v₃, hv₃⟩
    have hb3_diff : b₃ (w₃ - f₃ v₃) = 0 := by
      rw [map_sub, ← hc₃, hv₃, hv₄, sub_self]
    have hdiff_ker : w₃ - f₃ v₃ ∈ LinearMap.ker b₃ := hb3_diff
    rw [← hb₃] at hdiff_ker
    rcases hdiff_ker with ⟨w₂, hw₂⟩
    obtain ⟨v₂, hv₂⟩ := hf₂.2 w₂
    refine ⟨v₃ + a₂ v₂, ?_⟩
    rw [map_add, hc₂, hv₂, hw₂]
    abel
lemma finrank_exact_three {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ V]
    (f : U →ₗ[ℝ] V) (g : V →ₗ[ℝ] W) (h : LinearMap.range f = LinearMap.ker g) :
    Module.finrank ℝ V = Module.finrank ℝ (LinearMap.range f) + Module.finrank ℝ (LinearMap.range g) := by
  have hr := LinearMap.finrank_range_add_finrank_ker g
  rw [← h] at hr
  omega
lemma finiteDimensional_of_exact {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    (f : U →ₗ[ℝ] V) (g : V →ₗ[ℝ] W) (h : LinearMap.range f = LinearMap.ker g) :
    FiniteDimensional ℝ V := by
  have h1 : FiniteDimensional ℝ (LinearMap.ker g) := by
    rw [← h]
    exact inferInstance
  have h2 : FiniteDimensional ℝ (V ⧸ LinearMap.ker g) :=
    LinearEquiv.finiteDimensional (LinearMap.quotKerEquivRange g).symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)
lemma QShortExact.euler_add {A B C : QChain} {i : QChainMap A B} {p : QChainMap B C}
    (h : QShortExact i p) (N : ℕ)
    (hA : ∀ k ≤ N, FiniteDimensional ℝ (A.H k))
    (hB : ∀ k ≤ N, FiniteDimensional ℝ (B.H k))
    (hC : ∀ k ≤ N, FiniteDimensional ℝ (C.H k))
    (hC_top : Subsingleton (C.H (N + 1))) :
    (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank ℝ (B.H k) : ℤ)) =
      (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank ℝ (A.H k) : ℤ)) +
      (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank ℝ (C.H k) : ℤ)) := by
  let r : ℕ → ℤ := fun k => (Module.finrank ℝ (LinearMap.range (h.delta k)) : ℤ)
  have hstep : ∀ k ≤ N,
      (Module.finrank ℝ (B.H k) : ℤ) =
        (Module.finrank ℝ (A.H k) : ℤ) + (Module.finrank ℝ (C.H k) : ℤ)
        - r k - (if k = 0 then 0 else r (k - 1)) := by
    intro k hk
    have := hA k hk
    have := hB k hk
    have := hC k hk
    have hB_eq := finrank_exact_three (i.HMap k) (p.HMap k) (h.exact_at_B k)
    have hA_eq : Module.finrank ℝ (A.H k) =
        Module.finrank ℝ (LinearMap.range (i.HMap k)) +
        Module.finrank ℝ (LinearMap.range (h.delta k)) := by
      have hr := LinearMap.finrank_range_add_finrank_ker (i.HMap k)
      rw [← h.exact_at_A k] at hr
      omega
    cases k with
    | zero =>
      simp only [↓reduceIte, sub_zero]
      have hC_eq : Module.finrank ℝ (LinearMap.range (p.HMap 0)) = Module.finrank ℝ (C.H 0) := by
        rw [LinearMap.range_eq_top.mpr h.surj_at_C_zero, finrank_top]
      dsimp only [r]
      omega
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hC_eq : Module.finrank ℝ (C.H (m + 1)) =
          Module.finrank ℝ (LinearMap.range (p.HMap (m + 1))) +
          Module.finrank ℝ (LinearMap.range (h.delta m)) := by
        have hr := LinearMap.finrank_range_add_finrank_ker (h.delta m)
        rw [← h.exact_at_C m] at hr
        omega
      dsimp only [r]
      omega
  have hrN : r N = 0 := by
    dsimp only [r]
    have : LinearMap.range (h.delta N) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨x, rfl⟩
      rw [Subsingleton.elim x 0, map_zero]
    rw [this, finrank_bot]
    rfl
  have hsum : ∀ M ≤ N,
      (∑ k ∈ Finset.range (M + 1), (-1 : ℤ) ^ k * (Module.finrank ℝ (B.H k) : ℤ)) =
        (∑ k ∈ Finset.range (M + 1), (-1 : ℤ) ^ k * (Module.finrank ℝ (A.H k) : ℤ)) +
        (∑ k ∈ Finset.range (M + 1), (-1 : ℤ) ^ k * (Module.finrank ℝ (C.H k) : ℤ)) -
        (-1 : ℤ) ^ M * r M := by
    intro M hM
    induction M with
    | zero =>
      have h0 := hstep 0 (Nat.zero_le N)
      simp only [↓reduceIte, sub_zero] at h0
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul]
      omega
    | succ m ih =>
      have hm1 := hstep (m + 1) hM
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hm1
      rw [Finset.sum_range_succ (n := m + 1), Finset.sum_range_succ (n := m + 1),
          Finset.sum_range_succ (n := m + 1)]
      rw [ih (Nat.le_of_succ_le hM), hm1]
      ring
  have hfinal := hsum N le_rfl
  rw [hrN, mul_zero, sub_zero] at hfinal
  exact hfinal
end LinearAlgHelpers
abbrev StdSimp (p : ℕ) : Type := stdSimplex ℝ (Fin (p + 1))
def faceMap {p : ℕ} (i : Fin (p + 2)) : C(StdSimp p, StdSimp (p + 1)) :=
  ⟨stdSimplex.map (SimplexCategory.δ i).toOrderHom,
    stdSimplex.continuous_map (SimplexCategory.δ i).toOrderHom⟩
lemma faceMap_apply_val {p : ℕ} (i : Fin (p + 2)) (t : StdSimp p) (j : Fin (p + 2)) :
    (faceMap i t).val j =
      ∑ k : Fin (p + 1) with i.succAbove k = j, t.val k := by
  change (FunOnFinite.linearMap ℝ ℝ (SimplexCategory.δ i).toOrderHom t.val) j = _
  rw [FunOnFinite.linearMap_apply_apply]
  rfl
lemma faceMap_apply_succAbove {p : ℕ} (i : Fin (p + 2)) (t : StdSimp p) (k : Fin (p + 1)) :
    (faceMap i t).val (i.succAbove k) = t.val k := by
  rw [faceMap_apply_val, Finset.sum_eq_single k]
  · intro b _ hb
    exfalso; exact hb (i.succAbove_right_injective (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *; assumption))
  · intro hk; exfalso; exact hk (by simp)
lemma faceMap_apply_self {p : ℕ} (i : Fin (p + 2)) (t : StdSimp p) :
    (faceMap i t).val i = 0 := by
  rw [faceMap_apply_val, Finset.sum_eq_zero]
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  exact absurd hk (Fin.succAbove_ne i k)
lemma faceMap_comp {p : ℕ} (i : Fin (p + 2)) (j : Fin (p + 2)) (hij : i ≤ j) :
    (faceMap j.succ).comp (faceMap i) = (faceMap i.castSucc).comp (faceMap j) := by
  ext t k
  have hδ := SimplexCategory.δ_comp_δ (n := p) hij
  have hmap : stdSimplex.map (S := ℝ) (SimplexCategory.δ i ≫ SimplexCategory.δ j.succ).toOrderHom =
      stdSimplex.map (S := ℝ) (SimplexCategory.δ j ≫ SimplexCategory.δ i.castSucc).toOrderHom := by
    rw [hδ]
  have h1 := congr_fun hmap t
  simp only [ContinuousMap.comp_apply, faceMap, ContinuousMap.coe_mk]
  change (stdSimplex.map (S := ℝ) (SimplexCategory.δ j.succ).toOrderHom
      (stdSimplex.map (S := ℝ) (SimplexCategory.δ i).toOrderHom t)).val k =
    (stdSimplex.map (S := ℝ) (SimplexCategory.δ i.castSucc).toOrderHom
      (stdSimplex.map (S := ℝ) (SimplexCategory.δ j).toOrderHom t)).val k
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  exact congr_arg (fun y : StdSimp (p + 2) => y.val k) h1
abbrev SingObj (X : Type) [TopologicalSpace X] (p : ℕ) : Type :=
  C(StdSimp p, X) →₀ ℝ
def singD (X : Type) [TopologicalSpace X] (p : ℕ) :
    SingObj X (p + 1) →ₗ[ℝ] SingObj X p :=
  Finsupp.lsum ℝ fun σ =>
    LinearMap.smulRight LinearMap.id
      (∑ i : Fin (p + 2), (-1 : ℝ) ^ i.val • Finsupp.single (σ.comp (faceMap i)) (1 : ℝ))
@[simp]
lemma singD_single (X : Type) [TopologicalSpace X] (p : ℕ) (σ : C(StdSimp (p + 1), X)) :
    singD X p (Finsupp.single σ 1) =
      ∑ i : Fin (p + 2), (-1 : ℝ) ^ i.val • Finsupp.single (σ.comp (faceMap i)) (1 : ℝ) := by
  simp [singD]
lemma singD_comp_singD (X : Type) [TopologicalSpace X] (p : ℕ) :
    (singD X p).comp (singD X (p + 1)) = 0 := by
  apply Finsupp.lhom_ext'
  intro σ
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply, singD_single,
    map_sum, map_smul, Finset.smul_sum, smul_smul]
  have hsplit : ∀ (f : Fin (p + 3) → Fin (p + 2) → SingObj X p),
      (∑ i : Fin (p + 3), ∑ j : Fin (p + 2), f i j) =
      (∑ k ∈ (Finset.univ : Finset (Fin (p + 3) × Fin (p + 2))).filter (fun k => k.1.val ≤ k.2.val),
        f k.1 k.2) +
      (∑ k ∈ (Finset.univ : Finset (Fin (p + 3) × Fin (p + 2))).filter (fun k => k.2.val < k.1.val),
        f k.1 k.2) := by
    intro f
    rw [← Finset.sum_product', Finset.univ_product_univ]
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin (p + 3) × Fin (p + 2))))
      (p := fun k => k.1.val ≤ k.2.val)]
    congr 1
    apply Finset.sum_congr
    · ext k; simp [not_le]
    · intros; rfl
  rw [hsplit]
  let g : (k : Fin (p + 3) × Fin (p + 2)) →
      k ∈ (Finset.univ : Finset _).filter (fun k => k.1.val ≤ k.2.val) →
      Fin (p + 3) × Fin (p + 2) := fun k hk =>
    (k.2.succ, k.1.castPred (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      intro hlast
      have hv : k.1.val = p + 2 := congr_arg Fin.val hlast
      omega))
  have hneg :
      (∑ k ∈ (Finset.univ : Finset (Fin (p + 3) × Fin (p + 2))).filter (fun k => k.1.val ≤ k.2.val),
        ((-1 : ℝ) ^ k.1.val * (-1 : ℝ) ^ k.2.val) •
          Finsupp.single ((σ.comp (faceMap k.1)).comp (faceMap k.2)) (1 : ℝ)) =
      -(∑ k ∈ (Finset.univ : Finset (Fin (p + 3) × Fin (p + 2))).filter (fun k => k.2.val < k.1.val),
        ((-1 : ℝ) ^ k.1.val * (-1 : ℝ) ^ k.2.val) •
          Finsupp.single ((σ.comp (faceMap k.1)).comp (faceMap k.2)) (1 : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij g ?_ ?_ ?_ ?_
    · intro k hk
      simp only [g, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.coe_castPred] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [g, Prod.mk.injEq] at heq
      have h2 : k₁.2 = k₂.2 := Fin.succ_injective _ heq.1
      have h1 : k₁.1 = k₂.1 := by
        ext
        have := congr_arg Fin.val heq.2
        simp only [Fin.coe_castPred] at this
        exact this
      exact Prod.ext h1 h2
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hk1 : k.1 ≠ 0 := by intro h0; rw [h0] at hk; exact Nat.not_lt_zero _ hk
      refine ⟨(k.2.castSucc, k.1.pred hk1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_pred]
        omega
      · ext
        · simp [g]
        · simp [g]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hk1_ne : k.1 ≠ Fin.last (p + 2) := by
        intro hlast; have hv := congr_arg Fin.val hlast; simp at hv; omega
      let i : Fin (p + 2) := k.1.castPred hk1_ne
      have hi_cast : i.castSucc = k.1 := Fin.castSucc_castPred k.1 hk1_ne
      have hij : i ≤ k.2 := by
        rw [Fin.le_iff_val_le_val]
        simpa [i] using hk
      have hcomp := faceMap_comp i k.2 hij
      rw [hi_cast] at hcomp
      change ((-1 : ℝ) ^ k.1.val * (-1 : ℝ) ^ k.2.val) •
          Finsupp.single (σ.comp ((faceMap k.1).comp (faceMap k.2))) (1 : ℝ) =
        - (((-1 : ℝ) ^ k.2.succ.val * (-1 : ℝ) ^ i.val) •
          Finsupp.single (σ.comp ((faceMap k.2.succ).comp (faceMap i))) (1 : ℝ))
      rw [hcomp, ← neg_smul]
      congr 1
      have hval : i.val = k.1.val := Fin.coe_castPred _ _
      rw [hval, Fin.val_succ, pow_succ]
      ring
  rw [hneg, neg_add_cancel]
abbrev SingC (X : Type) [TopologicalSpace X] : QChain where
  obj := SingObj X
  d := singD X
  d_comp_d := singD_comp_singD X
def SingC.map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : QChainMap (SingC X) (SingC Y) where
  f p := Finsupp.lmapDomain ℝ ℝ (fun σ : C(StdSimp p, X) => f.comp σ)
  comm p := by
    apply Finsupp.lhom_ext'
    intro σ
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, singD_single, map_sum, map_smul]
    rfl
@[simp]
lemma SingC.map_single {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (p : ℕ) (σ : C(StdSimp p, X)) (q : ℝ) :
    (SingC.map f).f p (Finsupp.single σ q) = Finsupp.single (f.comp σ) q := by
  simp [SingC.map]
@[simp]
lemma SingC.map_id (X : Type) [TopologicalSpace X] :
    SingC.map (ContinuousMap.id X) = QChainMap.id (SingC X) := by
  apply QChainMap.ext
  funext p
  apply Finsupp.lhom_ext'
  intro σ
  apply LinearMap.ext_ring
  change (SingC.map (ContinuousMap.id X)).f p (Finsupp.single σ 1) = Finsupp.single σ 1
  rw [SingC.map_single]
  rfl
lemma SingC.map_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) :
    SingC.map (g.comp f) = (SingC.map g).comp (SingC.map f) := by
  apply QChainMap.ext
  funext p
  apply Finsupp.lhom_ext'
  intro σ
  apply LinearMap.ext_ring
  change (SingC.map (g.comp f)).f p (Finsupp.single σ 1) =
    (SingC.map g).f p ((SingC.map f).f p (Finsupp.single σ 1))
  rw [SingC.map_single, SingC.map_single, SingC.map_single]
  rfl
section BridgeToMathlib
open scoped Simplicial
def simplexEquiv (X : Type) [TopologicalSpace X] (p : ℕ) :
    C(StdSimp p, X) ≃ (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ where
  toFun σ := ULift.up (TopCat.ofHom (σ.comp ⟨ULift.down, continuous_uliftDown⟩))
  invFun τ := τ.down.hom.comp ⟨ULift.up, continuous_uliftUp⟩
  left_inv σ := by ext t; rfl
  right_inv τ := by
    cases τ with
    | up f => rfl
def singObjCofan (X : Type) [TopologicalSpace X] (p : ℕ) :
    Cofan (fun (_ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌) => ModuleCat.of ℝ ℝ) :=
  Cofan.mk (ModuleCat.of ℝ (SingObj X p)) fun τ =>
    ModuleCat.ofHom (Finsupp.lsingle ((simplexEquiv X p).symm τ))
def isColimitSingObjCofan (X : Type) [TopologicalSpace X] (p : ℕ) :
    IsColimit (singObjCofan X p) :=
  Cofan.IsColimit.mk _
    (fun s => ModuleCat.ofHom (Finsupp.lsum ℝ fun σ => (s.inj (simplexEquiv X p σ)).hom))
    (fun s τ => by
      ext1
      apply LinearMap.ext_ring
      simp [singObjCofan])
    (fun s m hm => by
      ext1
      apply Finsupp.lhom_ext'
      intro σ
      apply LinearMap.ext_ring
      have h := hm (simplexEquiv X p σ)
      have h' := congr_arg (fun f : ModuleCat.of ℝ ℝ ⟶ s.pt => f.hom (1 : ℝ)) h
      change m.hom (Finsupp.single σ 1) = (s.inj (simplexEquiv X p σ)).hom 1 at h'
      change m.hom (Finsupp.single σ 1) =
        (Finsupp.lsum ℝ fun σ => (s.inj (simplexEquiv X p σ)).hom) (Finsupp.single σ 1)
      rw [h', Finsupp.lsum_single])
def singChainIsoObj (X : Type) [TopologicalSpace X] (p : ℕ) :
    ModuleCat.of ℝ (SingObj X p) ≅
      (((singularChainComplexFunctor (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ)).obj (TopCat.of X)).X p :=
  (isColimitSingObjCofan X p).coconePointUniqueUpToIso
    ((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan (ModuleCat.of ℝ ℝ) p)
lemma singChainIsoObj_hom_single (X : Type) [TopologicalSpace X] (p : ℕ)
    (σ : C(StdSimp p, X)) :
    (singChainIsoObj X p).hom.hom (Finsupp.single σ (1 : ℝ)) =
      ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℝ ℝ)
        (simplexEquiv X p σ)).hom 1 := by
  have h := (isColimitSingObjCofan X p).comp_coconePointUniqueUpToIso_hom
    ((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan (ModuleCat.of ℝ ℝ) p)
    ⟨simplexEquiv X p σ⟩
  exact congr_arg (fun f : ModuleCat.of ℝ ℝ ⟶ _ => f.hom (1 : ℝ)) h
lemma singChainIsoObj_comm_d (X : Type) [TopologicalSpace X] (p : ℕ) :
    ModuleCat.ofHom (singD X p) ≫ (singChainIsoObj X p).hom =
      (singChainIsoObj X (p + 1)).hom ≫
        (((singularChainComplexFunctor (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ)).obj
          (TopCat.of X)).d (p + 1) p := by
  ext1
  apply Finsupp.lhom_ext'
  intro σ
  apply LinearMap.ext_ring
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, Finsupp.lsingle_apply,
    singD_single, map_sum, map_smul]
  rw [singChainIsoObj_hom_single]
  have hd := (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex_d (R := ModuleCat.of ℝ ℝ)
    (simplexEquiv X (p + 1) σ)
  have hd' := congr_arg (fun f : ModuleCat.of ℝ ℝ ⟶ _ => f.hom (1 : ℝ)) hd
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, ModuleCat.hom_smul,
    LinearMap.sum_apply, LinearMap.smul_apply] at hd'
  have hrhs : ((((singularChainComplexFunctor (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ)).obj
      (TopCat.of X)).d (p + 1) p).hom
      (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℝ ℝ)
        (simplexEquiv X (p + 1) σ)).hom 1) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val •
        ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℝ ℝ)
          ((TopCat.toSSet.obj (TopCat.of X)).δ i (simplexEquiv X (p + 1) σ))).hom 1 := hd'
  rw [hrhs]
  apply Finset.sum_congr rfl
  intro i _
  rw [singChainIsoObj_hom_single]
  have hface : (TopCat.toSSet.obj (TopCat.of X)).δ i (simplexEquiv X (p + 1) σ) =
      simplexEquiv X p (σ.comp (faceMap i)) := rfl
  rw [hface]
  rw [← Int.cast_smul_eq_zsmul ℝ ((-1 : ℤ) ^ i.val)]
  congr 1
  simp
lemma singChainIsoObj_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (p : ℕ) :
    ModuleCat.ofHom ((SingC.map f).f p) ≫ (singChainIsoObj Y p).hom =
      (singChainIsoObj X p).hom ≫
        ((((singularChainComplexFunctor (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ)).map
          (TopCat.ofHom f)).f p) := by
  ext1
  apply Finsupp.lhom_ext'
  intro σ
  apply LinearMap.ext_ring
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, Finsupp.lsingle_apply]
  rw [SingC.map_single, singChainIsoObj_hom_single, singChainIsoObj_hom_single]
  have hf := SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℝ ℝ)
    (simplexEquiv X p σ)
  have hf' := congr_arg (fun g : ModuleCat.of ℝ ℝ ⟶ _ => g.hom (1 : ℝ)) hf
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hf'
  have hrhs : (((((singularChainComplexFunctor (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ)).map
      (TopCat.ofHom f)).f p)).hom
      (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℝ ℝ)
        (simplexEquiv X p σ)).hom 1) =
      ((TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex (R := ModuleCat.of ℝ ℝ)
        ((TopCat.toSSet.map (TopCat.ofHom f)).app _ (simplexEquiv X p σ))).hom 1 := hf'
  rw [hrhs]
  rfl
abbrev QChain.toCat (C : QChain) : ChainComplex (ModuleCat ℝ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℝ (C.obj n))
    (fun n => ModuleCat.ofHom (C.d n))
    (fun n => by ext x; exact LinearMap.congr_fun (C.d_comp_d n) x)
@[simp]
lemma QChain.toCat_d (C : QChain) (n : ℕ) : C.toCat.d (n + 1) n = ModuleCat.ofHom (C.d n) := by
  dsimp only [QChain.toCat, ChainComplex.of]
  exact ChainComplex.of_d _ _ n
def isoToLinearEquiv {M N : ModuleCat ℝ} (e : M ≅ N) : (M : Type) ≃ₗ[ℝ] (N : Type) :=
  LinearEquiv.ofLinear e.hom.hom e.inv.hom
    (by
      ext x
      have h := congr_arg (fun f : N ⟶ N => f.hom x) e.inv_hom_id
      simpa using h)
    (by
      ext x
      have h := congr_arg (fun f : M ⟶ M => f.hom x) e.hom_inv_id
      simpa using h)
def singChainComplexIso (X : Type) [TopologicalSpace X] :
    (SingC X).toCat ≅
      ((singularChainComplexFunctor (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ)).obj (TopCat.of X) :=
  HomologicalComplex.Hom.isoOfComponents (singChainIsoObj X) (by
    intro i j hij
    dsimp [ComplexShape.down] at hij
    subst hij
    rw [QChain.toCat_d]
    exact (singChainIsoObj_comm_d X j).symm)
def QChain.H_equiv_toCat_homology (C : QChain) (n : ℕ) :
    C.H n ≃ₗ[ℝ] (C.toCat.homology n : Type) := by
  let S := C.toCat.sc n
  have hiso : S.homology ≅ S.moduleCatLeftHomologyData.H := S.moduleCatHomologyIso
  have hker : LinearMap.ker S.g.hom = C.cycles n := by
    cases n with
    | zero =>
      have hnone : ¬ ∃ j : ℕ, (ComplexShape.down ℕ).Rel 0 j := by
        rintro ⟨j, hj⟩; change j + 1 = 0 at hj; omega
      have hnext : (ComplexShape.down ℕ).next 0 = 0 :=
        ComplexShape.next_eq_self (ComplexShape.down ℕ) 0 (fun h => hnone ⟨_, h⟩)
      have hg0 : S.g.hom = 0 := by
        change (C.toCat.d 0 ((ComplexShape.down ℕ).next 0)).hom = 0
        rw [hnext, C.toCat.shape 0 0 (by change ¬ (0 + 1 = 0); omega)]
        rfl
      rw [hg0, LinearMap.ker_zero]; rfl
    | succ m =>
      have hnext : (ComplexShape.down ℕ).next (m + 1) = m := ComplexShape.next_eq' _ (by rfl)
      ext x
      simp only [LinearMap.mem_ker]
      change (C.toCat.d (m + 1) ((ComplexShape.down ℕ).next (m + 1))).hom x = 0 ↔ C.d m x = 0
      rw [hnext, C.toCat_d m]
      rfl
  have hf_range : LinearMap.range S.f.hom = C.boundaries n := by
    have hprev : (ComplexShape.down ℕ).prev n = n + 1 := ComplexShape.prev_eq' _ (by rfl)
    ext y
    simp only [LinearMap.mem_range, QChain.boundaries]
    change (∃ x, (C.toCat.d ((ComplexShape.down ℕ).prev n) n).hom x = y) ↔ ∃ x, C.d n x = y
    rw [hprev, C.toCat_d n]
    rfl
  let Q : Submodule ℝ (LinearMap.ker S.g.hom) := LinearMap.range S.moduleCatToCycles
  let eqK : C.cycles n ≃ₗ[ℝ] LinearMap.ker S.g.hom :=
    LinearEquiv.ofEq (C.cycles n) (LinearMap.ker S.g.hom) hker.symm
  have hQ_iff : ∀ z : LinearMap.ker S.g.hom, z ∈ Q ↔ z.val ∈ C.boundaries n := by
    intro z
    rw [← hf_range]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, congr_arg Subtype.val hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, Subtype.ext hx⟩
  let toF : C.H n →ₗ[ℝ] (LinearMap.ker S.g.hom ⧸ Q) :=
    Submodule.liftQ (C.boundariesSub n)
      ((Submodule.mkQ Q).comp eqK.toLinearMap)
      (by
        intro z hz
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero, hQ_iff]
        exact hz)
  let invF : (LinearMap.ker S.g.hom ⧸ Q) →ₗ[ℝ] C.H n :=
    Submodule.liftQ Q
      ((Submodule.mkQ (C.boundariesSub n)).comp eqK.symm.toLinearMap)
      (by
        intro z hz
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
        exact (hQ_iff z).mp hz)
  let e : C.H n ≃ₗ[ℝ] (S.moduleCatLeftHomologyData.H : Type) :=
    LinearEquiv.ofLinear toF invF
      (by
        apply LinearMap.ext; intro q
        obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective Q q
        rfl)
      (by
        apply LinearMap.ext; intro q
        obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective (C.boundariesSub n) q
        rfl)
  exact e.trans (isoToLinearEquiv hiso.symm)
def QChainMap.toCat {C D : QChain} (φ : QChainMap C D) :
    C.toCat ⟶ D.toCat where
  f n := ModuleCat.ofHom (φ.f n)
  comm' i j hij := by
    dsimp [ComplexShape.down] at hij
    subst hij
    rw [QChain.toCat_d, QChain.toCat_d]
    ext x
    exact LinearMap.congr_fun (φ.comm j) x
lemma QChain.H_equiv_toCat_homology_natural {C D : QChain} (φ : QChainMap C D) (n : ℕ)
    (x : C.H n) :
    D.H_equiv_toCat_homology n (φ.HMap n x) =
      (HomologicalComplex.homologyMap φ.toCat n).hom (C.H_equiv_toCat_homology n x) := by
  obtain ⟨z, rfl⟩ := C.mkH_surjective n x
  let fsc : C.toCat.sc n ⟶ D.toCat.sc n :=
    (HomologicalComplex.shortComplexFunctor (ModuleCat ℝ) (ComplexShape.down ℕ) n).map φ.toCat
  have hkerC : z.val ∈ LinearMap.ker (C.toCat.sc n).g.hom := by
    cases n with
    | zero =>
      have hnone : ¬ ∃ j : ℕ, (ComplexShape.down ℕ).Rel 0 j := by
        rintro ⟨j, hj⟩; change j + 1 = 0 at hj; omega
      have hnext : (ComplexShape.down ℕ).next 0 = 0 :=
        ComplexShape.next_eq_self (ComplexShape.down ℕ) 0 (fun h => hnone ⟨_, h⟩)
      change ((C.toCat.d 0 ((ComplexShape.down ℕ).next 0)).hom) z.val = 0
      rw [hnext, C.toCat.shape 0 0 (by change ¬ (0 + 1 = 0); omega)]; rfl
    | succ m =>
      have hnext : (ComplexShape.down ℕ).next (m + 1) = m := ComplexShape.next_eq' _ rfl
      change ((C.toCat.d (m + 1) ((ComplexShape.down ℕ).next (m + 1))).hom) z.val = 0
      rw [hnext, C.toCat_d m]; exact z.property
  have hkerD : φ.f n z.val ∈ LinearMap.ker (D.toCat.sc n).g.hom := by
    cases n with
    | zero =>
      have hnone : ¬ ∃ j : ℕ, (ComplexShape.down ℕ).Rel 0 j := by
        rintro ⟨j, hj⟩; change j + 1 = 0 at hj; omega
      have hnext : (ComplexShape.down ℕ).next 0 = 0 :=
        ComplexShape.next_eq_self (ComplexShape.down ℕ) 0 (fun h => hnone ⟨_, h⟩)
      change ((D.toCat.d 0 ((ComplexShape.down ℕ).next 0)).hom) (φ.f 0 z.val) = 0
      rw [hnext, D.toCat.shape 0 0 (by change ¬ (0 + 1 = 0); omega)]; rfl
    | succ m =>
      have hnext : (ComplexShape.down ℕ).next (m + 1) = m := ComplexShape.next_eq' _ rfl
      change ((D.toCat.d (m + 1) ((ComplexShape.down ℕ).next (m + 1))).hom) (φ.f (m + 1) z.val) = 0
      rw [hnext, D.toCat_d m]; exact φ.map_mem_cycles z.property
  let zK : (C.toCat.sc n).moduleCatLeftHomologyData.K := ⟨z.val, hkerC⟩
  let wK : (D.toCat.sc n).moduleCatLeftHomologyData.K := ⟨φ.f n z.val, hkerD⟩
  have hpiC := congr_arg (fun g : (C.toCat.sc n).moduleCatLeftHomologyData.K ⟶ _ => g.hom zK)
    (C.toCat.sc n).moduleCatCyclesIso_inv_π
  have hpiD := congr_arg (fun g : (D.toCat.sc n).moduleCatLeftHomologyData.K ⟶ _ => g.hom wK)
    (D.toCat.sc n).moduleCatCyclesIso_inv_π
  have hnat_pi : (C.toCat.sc n).homologyπ ≫ ShortComplex.homologyMap fsc =
      ShortComplex.cyclesMap fsc ≫ (D.toCat.sc n).homologyπ := by
    simp
  have hcyc_eq : ((C.toCat.sc n).moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap fsc).hom zK =
      ((D.toCat.sc n).moduleCatCyclesIso.inv).hom wK := by
    apply (ModuleCat.mono_iff_injective (D.toCat.sc n).iCycles).mp inferInstance
    have h1 := congr_arg (fun g => g.hom zK)
      (by simp :
        (C.toCat.sc n).moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap fsc ≫ (D.toCat.sc n).iCycles =
        (C.toCat.sc n).moduleCatCyclesIso.inv ≫ (C.toCat.sc n).iCycles ≫ fsc.τ₂)
    have h2 := congr_arg (fun g => g.hom zK) (C.toCat.sc n).moduleCatCyclesIso_inv_iCycles
    have h3 := congr_arg (fun g => g.hom wK) (D.toCat.sc n).moduleCatCyclesIso_inv_iCycles
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2 h3
    change ((D.toCat.sc n).iCycles.hom)
        (((ShortComplex.cyclesMap fsc).hom) (((C.toCat.sc n).moduleCatCyclesIso.inv.hom) zK)) =
      ((D.toCat.sc n).iCycles.hom) (((D.toCat.sc n).moduleCatCyclesIso.inv.hom) wK)
    rw [h1, h2, h3]
    rfl
  have hLHS : D.H_equiv_toCat_homology n (φ.HMap n (C.mkH n z)) =
      ((D.toCat.sc n).moduleCatHomologyIso.inv.hom)
        ((D.toCat.sc n).moduleCatLeftHomologyData.π.hom wK) := by
    dsimp only [QChain.H_equiv_toCat_homology, isoToLinearEquiv]
    rfl
  have hRHS : C.H_equiv_toCat_homology n (C.mkH n z) =
      ((C.toCat.sc n).moduleCatHomologyIso.inv.hom)
        ((C.toCat.sc n).moduleCatLeftHomologyData.π.hom zK) := by
    dsimp only [QChain.H_equiv_toCat_homology, isoToLinearEquiv]
    rfl
  rw [hLHS, hRHS]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hpiC hpiD
  rw [← hpiD, ← hpiC]
  have hnat_ap := congr_arg (fun g => g.hom (((C.toCat.sc n).moduleCatCyclesIso.inv).hom zK))
    hnat_pi
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat_ap
  change _ = (ShortComplex.homologyMap fsc).hom _
  rw [hnat_ap]
  exact congr_arg ((D.toCat.sc n).homologyπ.hom) hcyc_eq.symm
def SingC.H_equiv_singularHomology (X : Type) [TopologicalSpace X] (i : ℕ) :
    (SingC X).H i ≃ₗ[ℝ]
      (((singularHomologyFunctor (ModuleCat ℝ) i).obj (ModuleCat.of ℝ ℝ)).obj (TopCat.of X) : Type) :=
  ((SingC X).H_equiv_toCat_homology i).trans
    (isoToLinearEquiv ((HomologicalComplex.homologyFunctor _ _ i).mapIso
      (singChainComplexIso X)))
lemma SingC.HMap_eq_of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) (i : ℕ) :
    (SingC.map f).HMap i = (SingC.map g).HMap i := by
  have htop : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H
  have hmathlib := htop.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℝ ℝ) i
  have hnat : ∀ (h : C(X, Y)),
      (SingC.map h).toCat ≫ (singChainComplexIso Y).hom =
        (singChainComplexIso X).hom ≫
          ((singularChainComplexFunctor (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ)).map (TopCat.ofHom h) := by
    intro h
    apply HomologicalComplex.hom_ext
    intro p
    exact singChainIsoObj_natural h p
  have hcat : HomologicalComplex.homologyMap (SingC.map f).toCat i =
      HomologicalComplex.homologyMap (SingC.map g).toCat i := by
    have h1 := congr_arg (fun φ => HomologicalComplex.homologyMap φ i) (hnat f)
    have h2 := congr_arg (fun φ => HomologicalComplex.homologyMap φ i) (hnat g)
    simp only [HomologicalComplex.homologyMap_comp] at h1 h2
    rw [← cancel_mono (HomologicalComplex.homologyMap (singChainComplexIso Y).hom i)]
    rw [h1, h2, hmathlib]
  apply LinearMap.ext
  intro x
  apply ((SingC Y).H_equiv_toCat_homology i).injective
  rw [QChain.H_equiv_toCat_homology_natural, QChain.H_equiv_toCat_homology_natural, hcat]
def SingC.HEquivOfHomotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (i : ℕ) : (SingC X).H i ≃ₗ[ℝ] (SingC Y).H i :=
  LinearEquiv.ofLinear ((SingC.map e.toFun).HMap i) ((SingC.map e.invFun).HMap i)
    (by
      rw [← QChainMap.HMap_comp, ← SingC.map_comp]
      rw [SingC.HMap_eq_of_homotopy e.right_inv.some i, SingC.map_id, QChainMap.HMap_id])
    (by
      rw [← QChainMap.HMap_comp, ← SingC.map_comp]
      rw [SingC.HMap_eq_of_homotopy e.left_inv.some i, SingC.map_id, QChainMap.HMap_id])
def SingC.H_zero_punit : (SingC PUnit.{1}).H 0 ≃ₗ[ℝ] ℝ := by
  let σ₀ : C(StdSimp 0, PUnit.{1}) := ContinuousMap.const _ PUnit.unit
  have huniq : ∀ p (σ : C(StdSimp p, PUnit.{1})), σ = ContinuousMap.const _ PUnit.unit := by
    intro p σ; ext t
  have hd0 : singD PUnit.{1} 0 = 0 := by
    apply Finsupp.lhom_ext'
    intro σ
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply, singD_single]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    rw [huniq 0 (σ.comp (faceMap 0)), huniq 0 (σ.comp (faceMap 1)), add_neg_cancel]
  have hb0 : (SingC PUnit.{1}).boundaries 0 = ⊥ := by
    change LinearMap.range (singD PUnit.{1} 0) = ⊥
    rw [hd0, LinearMap.range_zero]
  refine LinearEquiv.ofLinear
    (Submodule.liftQ ((SingC PUnit.{1}).boundariesSub 0)
      { toFun := fun z => (z.val : SingObj PUnit.{1} 0) σ₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (by
        intro z hz
        change z.val ∈ (SingC PUnit.{1}).boundaries 0 at hz
        rw [hb0, Submodule.mem_bot] at hz
        change (z.val : SingObj PUnit.{1} 0) σ₀ = 0
        rw [hz]; rfl))
    { toFun := fun q => (SingC PUnit.{1}).mkH 0 ⟨Finsupp.single σ₀ q, trivial⟩
      map_add' := fun q₁ q₂ => by
        rw [← map_add]; congr 1; apply Subtype.ext; exact Finsupp.single_add σ₀ q₁ q₂
      map_smul' := fun r q => by
        rw [← map_smul]; congr 1; apply Subtype.ext; exact (Finsupp.smul_single r σ₀ q).symm }
    (by
      apply LinearMap.ext
      intro q
      change (Finsupp.single σ₀ q) σ₀ = q
      simp)
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨z, rfl⟩ := (SingC PUnit.{1}).mkH_surjective 0 x
      change (SingC PUnit.{1}).mkH 0 ⟨Finsupp.single σ₀ (z.val σ₀), trivial⟩ =
        (SingC PUnit.{1}).mkH 0 z
      apply congr_arg ((SingC PUnit.{1}).mkH 0)
      apply Subtype.ext
      ext τ
      rw [huniq 0 τ]
      simp [σ₀])
lemma SingC.H_succ_punit_subsingleton (n : ℕ) : Subsingleton ((SingC PUnit.{1}).H (n + 1)) := by
  have huniq : ∀ p (σ : C(StdSimp p, PUnit.{1})), σ = ContinuousMap.const _ PUnit.unit := by
    intro p σ; ext t
  let c : ∀ p, C(StdSimp p, PUnit.{1}) := fun p => ContinuousMap.const _ PUnit.unit
  have hd_val : ∀ p, singD PUnit.{1} p (Finsupp.single (c (p + 1)) 1) =
      (∑ i : Fin (p + 2), (-1 : ℝ) ^ i.val) • Finsupp.single (c p) 1 := by
    intro p
    rw [singD_single, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [huniq p ((c (p + 1)).comp (faceMap i))]
  have hsum_even : ∀ k : ℕ, (∑ i : Fin (2 * k + 1), (-1 : ℝ) ^ i.val) = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : (∑ i : Fin (2 * (k + 1) + 1), (-1 : ℝ) ^ i.val) =
          (∑ i : Fin (2 * k + 1), (-1 : ℝ) ^ i.val) +
          (-1 : ℝ) ^ (2 * k + 1) + (-1 : ℝ) ^ (2 * k + 2) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega]
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp [Fin.val_castSucc]
      rw [h1, ih]
      simp [pow_add, pow_mul]
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := (SingC PUnit.{1}).mkH_surjective (n + 1) x
  obtain ⟨y, rfl⟩ := (SingC PUnit.{1}).mkH_surjective (n + 1) y
  rw [(SingC PUnit.{1}).mkH_eq_iff]
  have hsingle : ∀ p (z : SingObj PUnit.{1} p), z = Finsupp.single (c p) (z (c p)) := by
    intro p z; ext τ; rw [huniq p τ]; simp [c]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨Finsupp.single (c (k + k + 2)) (((x.val - y.val : SingObj PUnit.{1} (k + k + 1))) (c (k + k + 1))), ?_⟩
    change singD PUnit.{1} (k + k + 1) _ = _
    rw [← Finsupp.smul_single_one, map_smul, hd_val (k + k + 1)]
    have hs : (∑ i : Fin (k + k + 1 + 2), (-1 : ℝ) ^ i.val) = 1 := by
      have hlen : k + k + 1 + 2 = 2 * (k + 1) + 1 := by omega
      rw [hlen]
      exact hsum_even (k + 1)
    rw [hs, one_smul, Finsupp.smul_single_one]
    exact (hsingle (k + k + 1) (x.val - y.val)).symm
  · have hzero : ∀ z : (SingC PUnit.{1}).cycles (2 * k + 1 + 1), z.val = 0 := by
      intro z
      have hdz : singD PUnit.{1} (2 * k + 1) z.val = 0 := z.property
      have hz_eq := hsingle (2 * k + 2) z.val
      rw [hz_eq, ← Finsupp.smul_single_one, map_smul, hd_val (2 * k + 1)] at hdz
      have hs : (∑ i : Fin (2 * k + 1 + 2), (-1 : ℝ) ^ i.val) = 1 := by
        have hlen : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
        rw [hlen]
        exact hsum_even (k + 1)
      rw [hs, one_smul, Finsupp.smul_single_one] at hdz
      have hv : (z.val : SingObj PUnit.{1} (2 * k + 2)) (c (2 * k + 2)) = 0 := by
        have := congr_arg (fun f : SingObj PUnit.{1} (2 * k + 1) => f (c (2 * k + 1))) hdz
        simpa using this
      rw [hz_eq, hv, Finsupp.single_zero]
    rw [hzero x, hzero y, sub_self]
    exact Submodule.zero_mem _
lemma SingC.H_empty_subsingleton {X : Type} [TopologicalSpace X] [IsEmpty X] (n : ℕ) :
    Subsingleton ((SingC X).H n) := by
  have hempty : IsEmpty (C(StdSimp n, X)) :=
    ⟨fun σ => IsEmpty.false (σ (Classical.arbitrary (StdSimp n)))⟩
  have : Subsingleton (SingObj X n) := Finsupp.uniqueOfLeft.instSubsingleton
  exact ⟨fun a b => by
    obtain ⟨a, rfl⟩ := (SingC X).mkH_surjective n a
    obtain ⟨b, rfl⟩ := (SingC X).mkH_surjective n b
    congr 1; apply Subtype.ext; exact Subsingleton.elim _ _⟩
def SingC.H_equiv_pi_of_clopen_partition {X : Type} [TopologicalSpace X]
    {ι : Type} [Fintype ι] (U : ι → Set X)
    (hopen : ∀ i, IsOpen (U i))
    (hdisj : Pairwise fun i j => Disjoint (U i) (U j))
    (hcov : ∀ x : X, ∃ i, x ∈ U i) (n : ℕ) :
    (SingC X).H n ≃ₗ[ℝ] ((i : ι) → (SingC (U i)).H n) := by
  have hland : ∀ p (σ : C(StdSimp p, X)), ∃! i : ι, Set.range σ ⊆ U i := by
    intro p σ
    have hconn : IsConnected (Set.range σ) := isConnected_range σ.continuous
    obtain ⟨t₀⟩ := (inferInstance : Nonempty (StdSimp p))
    obtain ⟨i, hi⟩ := hcov (σ t₀)
    refine ⟨i, ?_, ?_⟩
    · have hcl : IsClosed (U i) := by
        rw [← isOpen_compl_iff]
        have heq : (U i)ᶜ = ⋃ j ≠ i, U j := by
          ext x
          simp only [Set.mem_compl_iff, Set.mem_iUnion]
          constructor
          · intro hx
            obtain ⟨j, hj⟩ := hcov x
            exact ⟨j, fun hji => hx (hji ▸ hj), hj⟩
          · rintro ⟨j, hji, hj⟩ hxi
            exact Set.disjoint_left.mp (hdisj hji) hj hxi
        rw [heq]
        exact isOpen_biUnion fun j _ => hopen j
      exact hconn.isPreconnected.subset_left_of_subset_union (hopen i) hcl.isOpen_compl
        disjoint_compl_right (by simp) ⟨σ t₀, ⟨t₀, rfl⟩, hi⟩
    · intro j hj
      by_contra hji
      exact Set.disjoint_left.mp (hdisj hji) (hj ⟨t₀, rfl⟩) hi
  let inc : ∀ i, QChainMap (SingC (U i)) (SingC X) := fun i =>
    SingC.map ⟨Subtype.val, continuous_subtype_val⟩
  let resF : ∀ (i : ι) (p : ℕ), SingObj X p →ₗ[ℝ] SingObj (U i) p := fun i p =>
    Finsupp.lsum ℝ fun σ =>
      if h : Set.range σ ⊆ U i then
        LinearMap.smulRight LinearMap.id
          (Finsupp.single ⟨fun t => ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩ (1 : ℝ))
      else 0
  have hres_single : ∀ i p (σ : C(StdSimp p, X)) (q : ℝ),
      resF i p (Finsupp.single σ q) =
        if h : Set.range σ ⊆ U i then
          Finsupp.single ⟨fun t => ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩ q
        else 0 := by
    intro i p σ q
    dsimp only [resF]
    rw [Finsupp.lsum_single]
    split_ifs with h
    · simp [Finsupp.smul_single]
    · rfl
  let res : ∀ i, QChainMap (SingC X) (SingC (U i)) := fun i =>
    { f := resF i
      comm := fun p => by
        apply Finsupp.lhom_ext'
        intro σ
        apply LinearMap.ext_ring
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, singD_single,
          map_sum, map_smul, hres_single]
        by_cases h : Set.range σ ⊆ U i
        · simp only [dif_pos h, singD_single]
          apply Finset.sum_congr rfl
          intro j _
          have hj : Set.range (σ.comp (faceMap j)) ⊆ U i := by
            rintro _ ⟨t, rfl⟩; exact h ⟨faceMap j t, rfl⟩
          simp only [dif_pos hj]
          rfl
        · simp only [dif_neg h, map_zero]
          symm
          apply Finset.sum_eq_zero
          intro j _
          have hj : ¬ Set.range (σ.comp (faceMap j)) ⊆ U i := by
            intro hsub
            obtain ⟨i', hi', _⟩ := hland (p + 1) σ
            have hne : i' ≠ i := fun heq => h (heq ▸ hi')
            obtain ⟨t₀⟩ := (inferInstance : Nonempty (StdSimp p))
            exact Set.disjoint_left.mp (hdisj hne)
              (hi' ⟨faceMap j t₀, rfl⟩) (hsub ⟨t₀, rfl⟩)
          simp only [dif_neg hj, smul_zero] }
  have hri : ∀ i j p (x : SingObj (U j) p),
      (res i).f p ((inc j).f p x) = if h : i = j then h ▸ x else 0 := by
    intro i j p x
    induction x using Finsupp.induction_linear with
    | zero =>
      change (res i).f p ((inc j).f p 0) = _
      rw [map_zero, map_zero]
      split_ifs with hij
      · subst hij; rfl
      · rfl
    | add a b ha hb =>
      change (res i).f p ((inc j).f p (a + b)) = _
      rw [map_add, map_add, ha, hb]
      split_ifs with hij
      · subst hij; rfl
      · simp
    | single σ q =>
      change resF i p ((SingC.map ⟨Subtype.val, continuous_subtype_val⟩).f p (Finsupp.single σ q)) = _
      rw [SingC.map_single, hres_single]
      by_cases hij : i = j
      · subst hij
        have hsub : Set.range ((⟨Subtype.val, continuous_subtype_val⟩ : C(U i, X)).comp σ) ⊆ U i := by
          rintro _ ⟨t, rfl⟩; exact (σ t).property
        simp only [dif_pos hsub, ↓reduceDIte]
        rfl
      · have hsub : ¬ Set.range ((⟨Subtype.val, continuous_subtype_val⟩ : C(U j, X)).comp σ) ⊆ U i := by
          intro hs
          obtain ⟨t₀⟩ := (inferInstance : Nonempty (StdSimp p))
          exact Set.disjoint_left.mp (hdisj hij) (hs ⟨t₀, rfl⟩) (σ t₀).property
        rw [dif_neg hsub, dif_neg hij]
  have hsum_id : ∀ p (x : SingObj X p),
      ∑ i : ι, (inc i).f p ((res i).f p x) = x := by
    intro p x
    induction x using Finsupp.induction_linear with
    | zero =>
      change ∑ i : ι, (inc i).f p ((res i).f p 0) = 0
      simp only [map_zero, Finset.sum_const_zero]
    | add a b ha hb =>
      change ∑ i : ι, (inc i).f p ((res i).f p (a + b)) = a + b
      simp_rw [map_add, Finset.sum_add_distrib]
      rw [ha, hb]
    | single σ q =>
      obtain ⟨i₀, hi₀, huniq⟩ := hland p σ
      rw [Finset.sum_eq_single i₀]
      · change (SingC.map ⟨Subtype.val, continuous_subtype_val⟩).f p (resF i₀ p (Finsupp.single σ q)) = _
        rw [hres_single, dif_pos hi₀, SingC.map_single]
        rfl
      · intro j _ hji
        have hnot : ¬ Set.range σ ⊆ U j := fun hj => hji (huniq j hj)
        change (inc j).f p (resF j p (Finsupp.single σ q)) = 0
        rw [hres_single, dif_neg hnot, map_zero]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
  refine LinearEquiv.ofLinear
    (LinearMap.pi fun i => (res i).HMap n)
    (∑ i : ι, ((inc i).HMap n).comp (LinearMap.proj i))
    ?_ ?_
  · apply LinearMap.ext
    intro f
    funext i
    simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply,
      LinearMap.id_apply, map_sum]
    rw [Finset.sum_eq_single i]
    · obtain ⟨z, hz⟩ := (SingC (U i)).mkH_surjective n (f i)
      rw [← hz, QChainMap.HMap_mkH, QChainMap.HMap_mkH]
      congr 1; apply Subtype.ext
      simpa using hri i i n z.val
    · intro j _ hji
      obtain ⟨z, hz⟩ := (SingC (U j)).mkH_surjective n (f j)
      rw [← hz, QChainMap.HMap_mkH, QChainMap.HMap_mkH, (SingC (U i)).mkH_eq_zero_iff]
      change (res i).f n ((inc j).f n z.val) ∈ (SingC (U i)).boundaries n
      have h0 := hri i j n z.val
      rw [dif_neg hji.symm] at h0
      rw [h0]
      exact Submodule.zero_mem _
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (SingC X).mkH_surjective n x
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply,
      LinearMap.pi_apply, LinearMap.id_apply]
    have hterm : ∀ i : ι, ((inc i).HMap n) (((res i).HMap n) ((SingC X).mkH n z)) =
        (SingC X).mkH n ⟨(inc i).f n ((res i).f n z.val),
          (inc i).map_mem_cycles ((res i).map_mem_cycles z.property)⟩ := fun _ => rfl
    simp_rw [hterm]
    rw [← map_sum]
    apply congr_arg ((SingC X).mkH n)
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finset_sum]
    exact hsum_id n z.val
end BridgeToMathlib
section AffineChains
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev AffObj (E : Type) (p : ℕ) : Type := (Fin (p + 1) → E) →₀ ℝ
def affMap {p : ℕ} (v : Fin (p + 1) → E) : C(StdSimp p, E) where
  toFun t := ∑ j : Fin (p + 1), t.val j • v j
  continuous_toFun := continuous_finset_sum Finset.univ fun j _ =>
    ((continuous_apply j).comp continuous_subtype_val).smul continuous_const
lemma affMap_comp_faceMap {p : ℕ} (v : Fin (p + 2) → E) (i : Fin (p + 2)) :
    (affMap v).comp (faceMap i) = affMap (v ∘ i.succAbove) := by
  ext t
  simp only [ContinuousMap.comp_apply, affMap, ContinuousMap.coe_mk]
  rw [Fin.sum_univ_succAbove _ i, faceMap_apply_self, zero_smul, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  rw [faceMap_apply_succAbove]
  rfl
def affD (E : Type) (p : ℕ) : AffObj E (p + 1) →ₗ[ℝ] AffObj E p :=
  Finsupp.lsum ℝ fun v =>
    LinearMap.smulRight LinearMap.id
      (∑ i : Fin (p + 2), (-1 : ℝ) ^ i.val • Finsupp.single (v ∘ i.succAbove) (1 : ℝ))
@[simp]
lemma affD_single (E : Type) (p : ℕ) (v : Fin (p + 2) → E) :
    affD E p (Finsupp.single v 1) =
      ∑ i : Fin (p + 2), (-1 : ℝ) ^ i.val • Finsupp.single (v ∘ i.succAbove) (1 : ℝ) := by
  simp [affD]
def affAug (E : Type) : AffObj E 0 →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ fun _ => LinearMap.id
@[simp]
lemma affAug_single (E : Type) (v : Fin 1 → E) (q : ℝ) :
    affAug E (Finsupp.single v q) = q := by
  simp [affAug]
lemma affAug_comp_affD_zero (E : Type) : (affAug E).comp (affD E 0) = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply, affD_single,
    map_sum, map_smul, affAug_single]
  rw [Fin.sum_univ_two]
  simp
lemma affD_comp_affD (E : Type) (p : ℕ) : (affD E p).comp (affD E (p + 1)) = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply, affD_single,
    map_sum, map_smul, Finset.smul_sum, smul_smul]
  have hsplit : ∀ (f : Fin (p + 3) → Fin (p + 2) → AffObj E p),
      (∑ i : Fin (p + 3), ∑ j : Fin (p + 2), f i j) =
      (∑ k ∈ (Finset.univ : Finset (Fin (p + 3) × Fin (p + 2))).filter (fun k => k.1.val ≤ k.2.val),
        f k.1 k.2) +
      (∑ k ∈ (Finset.univ : Finset (Fin (p + 3) × Fin (p + 2))).filter (fun k => k.2.val < k.1.val),
        f k.1 k.2) := by
    intro f
    rw [← Finset.sum_product', Finset.univ_product_univ]
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin (p + 3) × Fin (p + 2))))
      (p := fun k => k.1.val ≤ k.2.val)]
    congr 1
    apply Finset.sum_congr
    · ext k; simp [not_le]
    · intros; rfl
  rw [hsplit]
  let g : (k : Fin (p + 3) × Fin (p + 2)) →
      k ∈ (Finset.univ : Finset _).filter (fun k => k.1.val ≤ k.2.val) →
      Fin (p + 3) × Fin (p + 2) := fun k hk =>
    (k.2.succ, k.1.castPred (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      intro hlast; have hv := congr_arg Fin.val hlast; simp at hv; omega))
  have hneg :
      (∑ k ∈ (Finset.univ : Finset (Fin (p + 3) × Fin (p + 2))).filter (fun k => k.1.val ≤ k.2.val),
        ((-1 : ℝ) ^ k.1.val * (-1 : ℝ) ^ k.2.val) •
          Finsupp.single ((v ∘ k.1.succAbove) ∘ k.2.succAbove) (1 : ℝ)) =
      -(∑ k ∈ (Finset.univ : Finset (Fin (p + 3) × Fin (p + 2))).filter (fun k => k.2.val < k.1.val),
        ((-1 : ℝ) ^ k.1.val * (-1 : ℝ) ^ k.2.val) •
          Finsupp.single ((v ∘ k.1.succAbove) ∘ k.2.succAbove) (1 : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij g ?_ ?_ ?_ ?_
    · intro k hk
      simp only [g, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.coe_castPred] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [g, Prod.mk.injEq] at heq
      have h2 : k₁.2 = k₂.2 := Fin.succ_injective _ heq.1
      have h1 : k₁.1 = k₂.1 := by
        ext; have := congr_arg Fin.val heq.2; simp only [Fin.coe_castPred] at this; exact this
      exact Prod.ext h1 h2
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hk1 : k.1 ≠ 0 := by intro h0; rw [h0] at hk; exact Nat.not_lt_zero _ hk
      refine ⟨(k.2.castSucc, k.1.pred hk1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_pred]
        omega
      · ext <;> simp [g]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hk1_ne : k.1 ≠ Fin.last (p + 2) := by
        intro hlast; have hv := congr_arg Fin.val hlast; simp at hv; omega
      let i : Fin (p + 2) := k.1.castPred hk1_ne
      have hi_cast : i.castSucc = k.1 := Fin.castSucc_castPred k.1 hk1_ne
      have hij : i ≤ k.2 := by rw [Fin.le_iff_val_le_val]; simpa [i] using hk
      have hcomp : k.1.succAbove ∘ k.2.succAbove = k.2.succ.succAbove ∘ i.succAbove := by
        funext r
        rw [← hi_cast]
        have hδ := SimplexCategory.δ_comp_δ (n := p) hij
        exact (congr_arg (fun f : SimplexCategory.Hom _ _ => f.toOrderHom r) hδ).symm
      have hcompv : (v ∘ k.1.succAbove) ∘ k.2.succAbove = (v ∘ k.2.succ.succAbove) ∘ i.succAbove := by
        funext r; exact congr_arg v (congr_fun hcomp r)
      dsimp only [g]
      rw [hcompv, ← neg_smul]
      congr 1
      have hval : i.val = k.1.val := Fin.coe_castPred _ _
      rw [hval, Fin.val_succ, pow_succ]
      ring
  rw [hneg, neg_add_cancel]
def affCone {E : Type} (b : E) (p : ℕ) : AffObj E p →ₗ[ℝ] AffObj E (p + 1) :=
  Finsupp.lmapDomain ℝ ℝ (fun v : Fin (p + 1) → E => Fin.cons b v)
@[simp]
lemma affCone_single {E : Type} (b : E) (p : ℕ) (v : Fin (p + 1) → E) (q : ℝ) :
    affCone b p (Finsupp.single v q) = Finsupp.single (Fin.cons b v) q := by
  simp [affCone]
lemma affD_affCone_zero {E : Type} (b : E) (x : AffObj E 0) :
    affD E 0 (affCone b 0 x) = x - (affAug E x) • Finsupp.single (fun _ : Fin 1 => b) 1 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a c ha hc => rw [map_add, map_add, map_add, ha, hc, add_smul]; abel
  | single v q =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, affCone_single, affD_single,
        map_smul, affAug_single, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, smul_add,
      smul_neg, smul_eq_mul, mul_one, Finsupp.smul_single]
    have h0 : Fin.cons b v ∘ (0 : Fin 2).succAbove = v := by
      funext r; fin_cases r; rfl
    have h1 : Fin.cons b v ∘ (1 : Fin 2).succAbove = fun _ : Fin 1 => b := by
      funext r; fin_cases r; rfl
    rw [h0, h1, sub_eq_add_neg]
lemma affD_affCone_succ {E : Type} (b : E) (p : ℕ) (x : AffObj E (p + 1)) :
    affD E (p + 1) (affCone b (p + 1) x) = x - affCone b p (affD E p x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a c ha hc => rw [map_add, map_add, map_add, map_add, ha, hc]; abel
  | single v q =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, affCone_single, affD_single,
        map_smul, map_smul, affD_single, map_sum]
    simp only [map_smul, affCone_single]
    rw [Fin.sum_univ_succ]
    have h0 : Fin.cons b v ∘ (0 : Fin (p + 3)).succAbove = v := by
      funext r; simp [Fin.succAbove_zero]
    rw [h0, Fin.val_zero, pow_zero, one_smul]
    have hrest : (∑ i : Fin (p + 2), (-1 : ℝ) ^ i.succ.val •
        Finsupp.single (Fin.cons b v ∘ i.succ.succAbove) (1 : ℝ)) =
        -(∑ i : Fin (p + 2), (-1 : ℝ) ^ i.val •
          Finsupp.single (Fin.cons b (v ∘ i.succAbove)) (1 : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hi : Fin.cons b v ∘ i.succ.succAbove = Fin.cons b (v ∘ i.succAbove) := by
        funext r
        cases r using Fin.cases with
        | zero => simp [Fin.succ_succAbove_zero]
        | succ k => simp [Fin.succ_succAbove_succ]
      rw [hi, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul]
    rw [hrest, ← sub_eq_add_neg, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]
def bary {E : Type} [AddCommGroup E] [Module ℝ E] {p : ℕ}
    (v : Fin (p + 1) → E) : E :=
  ((p + 1 : ℝ)⁻¹) • ∑ i : Fin (p + 1), v i
lemma bary_mem_convexHull {E : Type} [AddCommGroup E] [Module ℝ E] {p : ℕ}
    (v : Fin (p + 1) → E) : bary v ∈ convexHull ℝ (Set.range v) := by
  have hcm : bary v = Finset.univ.centerMass (fun _ : Fin (p + 1) => (1 : ℝ)) v := by
    simp [bary, Finset.centerMass, Finset.sum_const, Finset.card_univ]
  rw [hcm]
  exact Finset.univ.centerMass_mem_convexHull (fun _ _ => zero_le_one)
    (by simp [Finset.sum_const, Finset.card_univ]; positivity)
    (fun i _ => Set.mem_range_self i)
lemma bary_comp_affine {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (A : E →ᵃ[ℝ] F) {p : ℕ} (v : Fin (p + 1) → E) :
    A (bary v) = bary (A ∘ v) := by
  have hpos : (p + 1 : ℝ) ≠ 0 := by positivity
  have hsubE : bary v = ((p + 1 : ℝ)⁻¹ • ∑ i : Fin (p + 1), (v i - v 0)) +ᵥ v 0 := by
    simp only [vadd_eq_add, bary, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one, smul_sub, smul_smul,
      inv_mul_cancel₀ hpos, one_smul, sub_add_cancel]
  have hsubF : bary (A ∘ v) = ((p + 1 : ℝ)⁻¹ • ∑ i : Fin (p + 1), (A (v i) - A (v 0))) +ᵥ A (v 0) := by
    simp only [vadd_eq_add, bary, Function.comp_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one,
      smul_sub, smul_smul, inv_mul_cancel₀ hpos, one_smul, sub_add_cancel]
  rw [hsubE, hsubF, A.map_vadd, map_smul, map_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  simpa [vsub_eq_sub] using A.linearMap_vsub (v i) (v 0)
def sdAff (E : Type) [AddCommGroup E] [Module ℝ E] :
    ∀ p : ℕ, AffObj E p →ₗ[ℝ] AffObj E p
  | 0 => LinearMap.id
  | p + 1 =>
    Finsupp.lsum ℝ fun v =>
      LinearMap.smulRight LinearMap.id
        (affCone (bary v) p (sdAff E p (affD E p (Finsupp.single v 1))))
@[simp]
lemma sdAff_zero (E : Type) [AddCommGroup E] [Module ℝ E] (x : AffObj E 0) :
    sdAff E 0 x = x := rfl
lemma sdAff_succ_single (E : Type) [AddCommGroup E] [Module ℝ E] (p : ℕ)
    (v : Fin (p + 2) → E) :
    sdAff E (p + 1) (Finsupp.single v 1) =
      affCone (bary v) p (sdAff E p (affD E p (Finsupp.single v 1))) := by
  simp [sdAff]
lemma affD_sdAff (E : Type) [AddCommGroup E] [Module ℝ E] :
    ∀ p : ℕ, (affD E p).comp (sdAff E (p + 1)) = (sdAff E p).comp (affD E p)
  | 0 => by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdAff_succ_single, sdAff_zero]
    rw [affD_affCone_zero]
    have haug : affAug E (affD E 0 (Finsupp.single v 1)) = 0 :=
      LinearMap.congr_fun (affAug_comp_affD_zero E) (Finsupp.single v 1)
    rw [haug, zero_smul, sub_zero]
  | p + 1 => by
    have ih := affD_sdAff E p
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdAff_succ_single]
    rw [affD_affCone_succ]
    have hdd : affD E p (sdAff E (p + 1) (affD E (p + 1) (Finsupp.single v 1))) = 0 := by
      have h1 := LinearMap.congr_fun ih (affD E (p + 1) (Finsupp.single v 1))
      simp only [LinearMap.comp_apply] at h1
      rw [h1]
      have h2 := LinearMap.congr_fun (affD_comp_affD E p) (Finsupp.single v 1)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h2
      rw [h2, map_zero]
    rw [hdd, map_zero, sub_zero]
def TAff (E : Type) [AddCommGroup E] [Module ℝ E] :
    ∀ p : ℕ, AffObj E p →ₗ[ℝ] AffObj E (p + 1)
  | 0 => 0
  | p + 1 =>
    Finsupp.lsum ℝ fun v =>
      LinearMap.smulRight LinearMap.id
        (affCone (bary v) (p + 1)
          (sdAff E (p + 1) (Finsupp.single v 1) - Finsupp.single v 1 -
            TAff E p (affD E p (Finsupp.single v 1))))
@[simp]
lemma TAff_zero (E : Type) [AddCommGroup E] [Module ℝ E] : TAff E 0 = 0 := rfl
lemma TAff_succ_single (E : Type) [AddCommGroup E] [Module ℝ E] (p : ℕ)
    (v : Fin (p + 2) → E) :
    TAff E (p + 1) (Finsupp.single v 1) =
      affCone (bary v) (p + 1)
        (sdAff E (p + 1) (Finsupp.single v 1) - Finsupp.single v 1 -
          TAff E p (affD E p (Finsupp.single v 1))) := by
  simp [TAff]
lemma affD_TAff_zero (E : Type) [AddCommGroup E] [Module ℝ E] (x : AffObj E 0) :
    affD E 0 (TAff E 0 x) = sdAff E 0 x - x := by
  simp
lemma affD_TAff_succ (E : Type) [AddCommGroup E] [Module ℝ E] :
    ∀ p : ℕ, ∀ x : AffObj E (p + 1),
      affD E (p + 1) (TAff E (p + 1) x) + TAff E p (affD E p x) = sdAff E (p + 1) x - x := by
  intro p
  induction p with
  | zero =>
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add] at ha hb ⊢
      have hl : (affD E 1 (TAff E 1 a) + affD E 1 (TAff E 1 b)) +
          (TAff E 0 (affD E 0 a) + TAff E 0 (affD E 0 b)) =
          (affD E 1 (TAff E 1 a) + TAff E 0 (affD E 0 a)) +
          (affD E 1 (TAff E 1 b) + TAff E 0 (affD E 0 b)) := by abel
      rw [hl, ha, hb]; abel
    | single v q =>
      rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul, map_smul,
          TAff_succ_single, TAff_zero, LinearMap.zero_apply, sub_zero, affD_affCone_succ]
      have hcomm := LinearMap.congr_fun (affD_sdAff E 0) (Finsupp.single v 1)
      simp only [LinearMap.comp_apply, sdAff_zero] at hcomm
      rw [map_sub, hcomm, sub_self, map_zero, sub_zero, smul_zero, add_zero, smul_sub]
  | succ p ih =>
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add] at ha hb ⊢
      have hl : (affD E (p + 2) (TAff E (p + 2) a) + affD E (p + 2) (TAff E (p + 2) b)) +
          (TAff E (p + 1) (affD E (p + 1) a) + TAff E (p + 1) (affD E (p + 1) b)) =
          (affD E (p + 2) (TAff E (p + 2) a) + TAff E (p + 1) (affD E (p + 1) a)) +
          (affD E (p + 2) (TAff E (p + 2) b) + TAff E (p + 1) (affD E (p + 1) b)) := by abel
      rw [hl, ha, hb]; abel
    | single v q =>
      rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul, map_smul,
          TAff_succ_single, affD_affCone_succ]
      have hcomm := LinearMap.congr_fun (affD_sdAff E (p + 1)) (Finsupp.single v 1)
      simp only [LinearMap.comp_apply] at hcomm
      have hdd := LinearMap.congr_fun (affD_comp_affD E p) (Finsupp.single v 1)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdd
      have hih := ih (affD E (p + 1) (Finsupp.single v 1))
      rw [hdd, map_zero, add_zero] at hih
      have hinner : affD E (p + 1)
          (sdAff E (p + 2) (Finsupp.single v 1) - Finsupp.single v 1 -
            TAff E (p + 1) (affD E (p + 1) (Finsupp.single v 1))) = 0 := by
        rw [map_sub, map_sub, hcomm, hih, sub_self]
      rw [hinner, map_zero, sub_zero, smul_sub, smul_sub, sub_add_cancel]
def affMapChain {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (A : E →ᵃ[ℝ] F) (p : ℕ) :
    AffObj E p →ₗ[ℝ] AffObj F p :=
  Finsupp.lmapDomain ℝ ℝ (fun v : Fin (p + 1) → E => A ∘ v)
@[simp]
lemma affMapChain_single {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (A : E →ᵃ[ℝ] F) (p : ℕ) (v : Fin (p + 1) → E) (q : ℝ) :
    affMapChain A p (Finsupp.single v q) = Finsupp.single (A ∘ v) q := by
  simp [affMapChain]
lemma affMapChain_affD {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (A : E →ᵃ[ℝ] F) (p : ℕ) :
    (affD F p).comp (affMapChain A (p + 1)) = (affMapChain A p).comp (affD E p) := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, affMapChain_single, affD_single,
    map_sum, map_smul]
  rfl
lemma affMapChain_affCone {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (A : E →ᵃ[ℝ] F) (b : E) (p : ℕ) (x : AffObj E p) :
    affMapChain A (p + 1) (affCone b p x) = affCone (A b) p (affMapChain A p x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a c ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single v q =>
    simp only [affCone_single, affMapChain_single]
    congr 1
    funext r
    cases r using Fin.cases with
    | zero => simp
    | succ k => simp
lemma affMapChain_sdAff {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (A : E →ᵃ[ℝ] F) :
    ∀ p : ℕ, (sdAff F p).comp (affMapChain A p) = (affMapChain A p).comp (sdAff E p)
  | 0 => rfl
  | p + 1 => by
    have ih := affMapChain_sdAff A p
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, affMapChain_single, sdAff_succ_single]
    rw [affMapChain_affCone, bary_comp_affine]
    congr 1
    have h1 := LinearMap.congr_fun ih (affD E p (Finsupp.single v 1))
    simp only [LinearMap.comp_apply] at h1
    rw [← h1]
    have h2 := LinearMap.congr_fun (affMapChain_affD A p) (Finsupp.single v 1)
    simp only [LinearMap.comp_apply, affMapChain_single] at h2
    rw [← h2]
lemma affMapChain_TAff {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (A : E →ᵃ[ℝ] F) :
    ∀ p : ℕ, (TAff F p).comp (affMapChain A p) = (affMapChain A (p + 1)).comp (TAff E p)
  | 0 => by ext; simp
  | p + 1 => by
    have ih := affMapChain_TAff A p
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, affMapChain_single, TAff_succ_single]
    rw [affMapChain_affCone, bary_comp_affine]
    congr 1
    rw [map_sub, map_sub, affMapChain_single]
    have hsd := LinearMap.congr_fun (affMapChain_sdAff A (p + 1)) (Finsupp.single v 1)
    simp only [LinearMap.comp_apply, affMapChain_single] at hsd
    have h1 := LinearMap.congr_fun ih (affD E p (Finsupp.single v 1))
    simp only [LinearMap.comp_apply] at h1
    have h2 := LinearMap.congr_fun (affMapChain_affD A p) (Finsupp.single v 1)
    simp only [LinearMap.comp_apply, affMapChain_single] at h2
    rw [← hsd, ← h1, ← h2]
lemma mem_support_affCone {E : Type} {b : E} {p : ℕ} {x : AffObj E p} {u : Fin (p + 2) → E}
    (hu : u ∈ (affCone b p x).support) :
    ∃ w ∈ x.support, u = Fin.cons b w := by
  have h1 : u ∈ x.support.image (fun w : Fin (p + 1) → E => Fin.cons b w) :=
    Finsupp.mapDomain_support hu
  rcases Finset.mem_image.mp h1 with ⟨w, hw, rfl⟩
  exact ⟨w, hw, rfl⟩
lemma mem_support_affD {E : Type} {p : ℕ} {v : Fin (p + 2) → E} {w : Fin (p + 1) → E}
    (hw : w ∈ (affD E p (Finsupp.single v 1)).support) :
    ∃ i : Fin (p + 2), w = v ∘ i.succAbove := by
  rw [affD_single] at hw
  have h1 := Finsupp.support_finset_sum (s := (Finset.univ : Finset (Fin (p + 2))))
    (f := fun i : Fin (p + 2) => (-1 : ℝ) ^ i.val • Finsupp.single (v ∘ i.succAbove) (1 : ℝ)) hw
  rcases Finset.mem_biUnion.mp h1 with ⟨i, _, hi⟩
  have h2 := Finsupp.support_smul hi
  rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at h2
  exact ⟨i, h2⟩
lemma sdAff_support_subset_convexHull {E : Type} [AddCommGroup E] [Module ℝ E] :
    ∀ (p : ℕ) (v : Fin (p + 1) → E) (w : Fin (p + 1) → E),
      w ∈ (sdAff E p (Finsupp.single v 1)).support →
      ∀ j : Fin (p + 1), w j ∈ convexHull ℝ (Set.range v)
  | 0, v, w, hw, j => by
    rw [sdAff_zero, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at hw
    rw [hw]
    exact subset_convexHull ℝ (Set.range v) (Set.mem_range_self j)
  | p + 1, v, w, hw, j => by
    rw [sdAff_succ_single] at hw
    obtain ⟨w', hw', rfl⟩ := mem_support_affCone hw
    rw [affD_single, map_sum] at hw'
    have hbi := Finsupp.support_finset_sum hw'
    rcases Finset.mem_biUnion.mp hbi with ⟨i, _, hi⟩
    rw [map_smul] at hi
    have hi' := Finsupp.support_smul hi
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact bary_mem_convexHull v
    | succ k =>
      simp only [Fin.cons_succ]
      have hmem := sdAff_support_subset_convexHull p (v ∘ i.succAbove) w' hi' k
      exact convexHull_mono (by rintro _ ⟨r, rfl⟩; exact ⟨i.succAbove r, rfl⟩) hmem
lemma TAff_support_subset_convexHull {E : Type} [AddCommGroup E] [Module ℝ E] :
    ∀ (p : ℕ) (v : Fin (p + 1) → E) (w : Fin (p + 2) → E),
      w ∈ (TAff E p (Finsupp.single v 1)).support →
      ∀ j : Fin (p + 2), w j ∈ convexHull ℝ (Set.range v)
  | 0, v, w, hw, _ => by
    simp at hw
  | p + 1, v, w, hw, j => by
    rw [TAff_succ_single] at hw
    obtain ⟨w', hw', rfl⟩ := mem_support_affCone hw
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact bary_mem_convexHull v
    | succ k =>
      simp only [Fin.cons_succ]
      have hsub := Finsupp.support_sub hw'
      rcases Finset.mem_union.mp hsub with h1 | h2
      · rcases Finset.mem_union.mp (Finsupp.support_sub h1) with hsd | hsing
        · exact sdAff_support_subset_convexHull (p + 1) v w' hsd k
        · rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at hsing
          rw [hsing]
          exact subset_convexHull ℝ (Set.range v) (Set.mem_range_self k)
      · rw [affD_single, map_sum] at h2
        rcases Finset.mem_biUnion.mp (Finsupp.support_finset_sum h2) with ⟨i, _, hi⟩
        rw [map_smul] at hi
        have hi' := Finsupp.support_smul hi
        have hmem := TAff_support_subset_convexHull p (v ∘ i.succAbove) w' hi' k
        exact convexHull_mono (by rintro _ ⟨r, rfl⟩; exact ⟨i.succAbove r, rfl⟩) hmem
def tupleDiam {E : Type} [NormedAddCommGroup E] {p : ℕ}
    (v : Fin (p + 1) → E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun ij : Fin (p + 1) × Fin (p + 1) => ‖v ij.1 - v ij.2‖)
lemma norm_sub_le_tupleDiam {E : Type} [NormedAddCommGroup E] {p : ℕ}
    (v : Fin (p + 1) → E) (i j : Fin (p + 1)) :
    ‖v i - v j‖ ≤ tupleDiam v :=
  Finset.le_sup' (fun ij : Fin (p + 1) × Fin (p + 1) => ‖v ij.1 - v ij.2‖) (Finset.mem_univ (i, j))
lemma tupleDiam_nonneg {E : Type} [NormedAddCommGroup E] {p : ℕ}
    (v : Fin (p + 1) → E) : 0 ≤ tupleDiam v :=
  le_trans (norm_nonneg _) (norm_sub_le_tupleDiam v 0 0)
lemma norm_bary_sub_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ}
    (v : Fin (p + 1) → E) (x : E) (hx : x ∈ convexHull ℝ (Set.range v)) :
    ‖bary v - x‖ ≤ ((p : ℝ) / (p + 1 : ℝ)) * tupleDiam v := by
  have hver : ∀ a : Fin (p + 1), ‖bary v - v a‖ ≤ ((p : ℝ) / (p + 1 : ℝ)) * tupleDiam v := by
    intro a
    have hpos : (0 : ℝ) < (p + 1 : ℝ) := by positivity
    have hdiff : bary v - v a = ((p + 1 : ℝ)⁻¹) • ∑ c : Fin (p + 1), (v c - v a) := by
      simp only [bary, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one, smul_sub, smul_smul,
        inv_mul_cancel₀ hpos.ne', one_smul]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have hsum : ‖∑ c : Fin (p + 1), (v c - v a)‖ ≤ (p : ℝ) * tupleDiam v := by
      calc ‖∑ c : Fin (p + 1), (v c - v a)‖
          = ‖∑ c ∈ Finset.univ.erase a, (v c - v a)‖ := by
              congr 1; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), sub_self, zero_add]
        _ ≤ ∑ c ∈ Finset.univ.erase a, ‖v c - v a‖ := norm_sum_le _ _
        _ ≤ ∑ _c ∈ Finset.univ.erase a, tupleDiam v :=
              Finset.sum_le_sum fun c _ => norm_sub_le_tupleDiam v c a
        _ = (p : ℝ) * tupleDiam v := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
                  Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    calc (p + 1 : ℝ)⁻¹ * ‖∑ c : Fin (p + 1), (v c - v a)‖
        ≤ (p + 1 : ℝ)⁻¹ * ((p : ℝ) * tupleDiam v) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
      _ = ((p : ℝ) / (p + 1 : ℝ)) * tupleDiam v := by ring
  have hsub : convexHull ℝ (Set.range v) ⊆
      Metric.closedBall (bary v) (((p : ℝ) / (p + 1 : ℝ)) * tupleDiam v) := by
    refine convexHull_min ?_ (convex_closedBall _ _)
    rintro _ ⟨a, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hver a
  have hx' := hsub hx
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hx'
  exact hx'
lemma sdAff_tupleDiam_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (p : ℕ) (v : Fin (p + 1) → E) (w : Fin (p + 1) → E),
      w ∈ (sdAff E p (Finsupp.single v 1)).support →
      tupleDiam w ≤ ((p : ℝ) / (p + 1 : ℝ)) * tupleDiam v
  | 0, v, w, hw => by
    rw [sdAff_zero, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at hw
    rw [hw]
    have h0 : tupleDiam v = 0 := by
      apply le_antisymm _ (tupleDiam_nonneg v)
      rw [tupleDiam, Finset.sup'_le_iff]
      rintro ⟨i, j⟩ _
      rw [Fin.eq_zero i, Fin.eq_zero j, sub_self, norm_zero]
    rw [h0, mul_zero]
  | p + 1, v, w, hw => by
    rw [sdAff_succ_single] at hw
    obtain ⟨w', hw', rfl⟩ := mem_support_affCone hw
    rw [affD_single, map_sum] at hw'
    rcases Finset.mem_biUnion.mp (Finsupp.support_finset_sum hw') with ⟨i, _, hi⟩
    rw [map_smul] at hi
    have hi' := Finsupp.support_smul hi
    have hih := sdAff_tupleDiam_le p (v ∘ i.succAbove) w' hi'
    have hface_diam : tupleDiam (v ∘ i.succAbove) ≤ tupleDiam v := by
      rw [tupleDiam, Finset.sup'_le_iff]
      rintro ⟨a, b⟩ _
      exact norm_sub_le_tupleDiam v (i.succAbove a) (i.succAbove b)
    have hfrac : (p : ℝ) / (p + 1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) + 1 : ℝ) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [tupleDiam, Finset.sup'_le_iff]
    rintro ⟨a, b⟩ _
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => simp; exact mul_nonneg (by positivity) (tupleDiam_nonneg v)
      | succ k =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hmem : w' k ∈ convexHull ℝ (Set.range v) :=
          convexHull_mono (by rintro _ ⟨r, rfl⟩; exact ⟨i.succAbove r, rfl⟩)
            (sdAff_support_subset_convexHull p (v ∘ i.succAbove) w' hi' k)
        exact norm_bary_sub_le v (w' k) hmem
    | succ k =>
      cases b using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [norm_sub_rev]
        have hmem : w' k ∈ convexHull ℝ (Set.range v) :=
          convexHull_mono (by rintro _ ⟨r, rfl⟩; exact ⟨i.succAbove r, rfl⟩)
            (sdAff_support_subset_convexHull p (v ∘ i.succAbove) w' hi' k)
        exact norm_bary_sub_le v (w' k) hmem
      | succ l =>
        simp only [Fin.cons_succ]
        calc ‖w' k - w' l‖ ≤ tupleDiam w' := norm_sub_le_tupleDiam w' k l
          _ ≤ ((p : ℝ) / (p + 1 : ℝ)) * tupleDiam (v ∘ i.succAbove) := hih
          _ ≤ (((p + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) + 1 : ℝ)) * tupleDiam v :=
            mul_le_mul hfrac hface_diam (tupleDiam_nonneg _) (by positivity)
lemma sdAff_iter_support {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (k : ℕ) (v : Fin (p + 1) → E) (w : Fin (p + 1) → E)
    (hw : w ∈ ((sdAff E p)^[k] (Finsupp.single v 1)).support) :
    (∀ j : Fin (p + 1), w j ∈ convexHull ℝ (Set.range v)) ∧
    tupleDiam w ≤ ((p : ℝ) / (p + 1 : ℝ)) ^ k * tupleDiam v := by
  induction k generalizing w with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Finsupp.support_single_ne_zero _ one_ne_zero,
      Finset.mem_singleton] at hw
    subst hw
    exact ⟨fun j => subset_convexHull ℝ _ (Set.mem_range_self j), by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hw
    set x := (sdAff E p)^[k] (Finsupp.single v 1)
    have hx_eq : x = ∑ u ∈ x.support, x u • Finsupp.single u 1 := by
      ext u
      simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
    rw [hx_eq, map_sum] at hw
    rcases Finset.mem_biUnion.mp (Finsupp.support_finset_sum hw) with ⟨u, hu, hwu⟩
    rw [map_smul] at hwu
    have hwu' := Finsupp.support_smul hwu
    obtain ⟨hu_hull, hu_diam⟩ := ih u hu
    constructor
    · intro j
      have h1 := sdAff_support_subset_convexHull p u w hwu' j
      have h2 : convexHull ℝ (Set.range u) ⊆ convexHull ℝ (Set.range v) :=
        convexHull_min (by rintro _ ⟨r, rfl⟩; exact hu_hull r) (convex_convexHull ℝ _)
      exact h2 h1
    · calc tupleDiam w
          ≤ ((p : ℝ) / (p + 1 : ℝ)) * tupleDiam u := sdAff_tupleDiam_le p u w hwu'
        _ ≤ ((p : ℝ) / (p + 1 : ℝ)) * (((p : ℝ) / (p + 1 : ℝ)) ^ k * tupleDiam v) :=
            mul_le_mul_of_nonneg_left hu_diam (by positivity)
        _ = ((p : ℝ) / (p + 1 : ℝ)) ^ (k + 1) * tupleDiam v := by rw [pow_succ']; ring
end AffineChains
section SingularSubdivision
abbrev Amb (m : ℕ) : Type := Fin (m + 1) → ℝ
def stdVert (m : ℕ) : Fin (m + 1) → Amb m :=
  fun i => Pi.single i (1 : ℝ)
lemma convexHull_stdVert (m : ℕ) :
    convexHull ℝ (Set.range (stdVert m)) = stdSimplex ℝ (Fin (m + 1)) :=
  convexHull_rangle_single_eq_stdSimplex ℝ (Fin (m + 1))
def affToSingStd (m p : ℕ) : AffObj (Amb m) p →ₗ[ℝ] SingObj (StdSimp m) p :=
  Finsupp.lsum ℝ fun v =>
    if h : ∀ j : Fin (p + 1), v j ∈ stdSimplex ℝ (Fin (m + 1)) then
      LinearMap.smulRight LinearMap.id
        (Finsupp.single
          ⟨fun t => ⟨affMap v t, (convex_stdSimplex ℝ (Fin (m + 1))).sum_mem
              (fun j _ => t.property.1 j) t.property.2 (fun j _ => h j)⟩,
            (affMap v).continuous.subtype_mk _⟩ (1 : ℝ))
    else 0
lemma affToSingStd_single (m p : ℕ) (v : Fin (p + 1) → Amb m)
    (hv : ∀ j, v j ∈ stdSimplex ℝ (Fin (m + 1))) :
    affToSingStd m p (Finsupp.single v 1) =
      Finsupp.single
        ⟨fun t => ⟨affMap v t, (convex_stdSimplex ℝ (Fin (m + 1))).sum_mem
            (fun j _ => t.property.1 j) t.property.2 (fun j _ => hv j)⟩,
          (affMap v).continuous.subtype_mk _⟩ (1 : ℝ) := by
  simp [affToSingStd, dif_pos hv]
lemma affToSingStd_stdVert (m : ℕ) :
    affToSingStd m m (Finsupp.single (stdVert m) 1) =
      Finsupp.single (ContinuousMap.id (StdSimp m)) (1 : ℝ) := by
  have hv : ∀ j : Fin (m + 1), stdVert m j ∈ stdSimplex ℝ (Fin (m + 1)) :=
    fun j => single_mem_stdSimplex ℝ j
  rw [affToSingStd_single m m (stdVert m) hv]
  congr 1
  ext t i
  change (∑ j : Fin (m + 1), t.val j • Pi.single j (1 : ℝ)) i = t.val i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
  · intro hi; exact absurd (Finset.mem_univ i) hi
lemma singD_affToSingStd (m p : ℕ) (x : AffObj (Amb m) (p + 1))
    (hx : ∀ v ∈ x.support, ∀ j, v j ∈ stdSimplex ℝ (Fin (m + 1))) :
    singD (StdSimp m) p (affToSingStd m (p + 1) x) = affToSingStd m p (affD (Amb m) p x) := by
  have hx_eq : x = ∑ v ∈ x.support, x v • Finsupp.single v 1 := by
    ext v; simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  rw [hx_eq, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [map_smul, map_smul, map_smul, map_smul]
  congr 1
  have hv' := hx v hv
  rw [affToSingStd_single m (p + 1) v hv', singD_single, affD_single, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, affToSingStd_single m p (v ∘ i.succAbove) (fun k => hv' (i.succAbove k))]
  congr 2
  ext t j
  exact congr_fun (congr_arg (fun f : C(StdSimp p, Amb m) => f t) (affMap_comp_faceMap v i)) j
def faceAffine {p : ℕ} (i : Fin (p + 2)) : Amb p →ᵃ[ℝ] Amb (p + 1) :=
  (FunOnFinite.linearMap ℝ ℝ (SimplexCategory.δ i).toOrderHom).toAffineMap
lemma faceAffine_comp_stdVert {p : ℕ} (i : Fin (p + 2)) :
    faceAffine i ∘ stdVert p = stdVert (p + 1) ∘ i.succAbove := by
  funext k j
  change (FunOnFinite.linearMap ℝ ℝ (SimplexCategory.δ i).toOrderHom (Pi.single k (1 : ℝ))) j =
    (Pi.single (M := fun _ => ℝ) (i.succAbove k) (1 : ℝ)) j
  rw [FunOnFinite.linearMap_apply_apply]
  have h1 : ∀ r : Fin (p + 1), (SimplexCategory.δ i).toOrderHom r = i.succAbove r := fun _ => rfl
  simp_rw [h1]
  by_cases hkj : i.succAbove k = j
  · subst hkj
    rw [Pi.single_eq_same, Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Pi.single_eq_of_ne hbk]
    · intro hk; exact absurd (by simp) hk
  · rw [Pi.single_eq_of_ne (Ne.symm hkj), Finset.sum_eq_zero]
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have hbk : b ≠ k := fun h => hkj (h ▸ hb)
    simp [Pi.single_eq_of_ne hbk]
lemma SingC_map_faceMap_affToSingStd {p q : ℕ} (i : Fin (p + 2))
    (x : AffObj (Amb p) q)
    (hx : ∀ v ∈ x.support, ∀ j, v j ∈ stdSimplex ℝ (Fin (p + 1))) :
    (SingC.map (faceMap i)).f q (affToSingStd p q x) =
      affToSingStd (p + 1) q (affMapChain (faceAffine i) q x) := by
  have hx_eq : x = ∑ v ∈ x.support, x v • Finsupp.single v 1 := by
    ext v; simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  rw [hx_eq, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [map_smul, map_smul, map_smul, map_smul]
  congr 1
  have hv' := hx v hv
  have hv_img : ∀ j, (faceAffine i ∘ v) j ∈ stdSimplex ℝ (Fin (p + 2)) := fun j =>
    (faceMap i ⟨v j, hv' j⟩).property
  rw [affToSingStd_single p q v hv', SingC.map_single, affMapChain_single,
      affToSingStd_single (p + 1) q (faceAffine i ∘ v) hv_img]
  congr 1
  ext t r
  change (FunOnFinite.linearMap ℝ ℝ (SimplexCategory.δ i).toOrderHom (∑ j, t.val j • v j)) r =
    (∑ j, t.val j • FunOnFinite.linearMap ℝ ℝ (SimplexCategory.δ i).toOrderHom (v j)) r
  rw [map_sum]
  simp_rw [map_smul]
def sdStd (p : ℕ) : SingObj (StdSimp p) p :=
  affToSingStd p p (sdAff (Amb p) p (Finsupp.single (stdVert p) 1))
def TStd (p : ℕ) : SingObj (StdSimp p) (p + 1) :=
  affToSingStd p (p + 1) (TAff (Amb p) p (Finsupp.single (stdVert p) 1))
lemma sdStd_zero : sdStd 0 = Finsupp.single (ContinuousMap.id (StdSimp 0)) (1 : ℝ) := by
  rw [sdStd, sdAff_zero, affToSingStd_stdVert]
lemma TStd_zero : TStd 0 = 0 := by
  simp [TStd]
lemma singD_sdStd (p : ℕ) :
    singD (StdSimp (p + 1)) p (sdStd (p + 1)) =
      ∑ i : Fin (p + 2), (-1 : ℝ) ^ i.val • (SingC.map (faceMap i)).f p (sdStd p) := by
  have hsupp : ∀ v ∈ (sdAff (Amb (p + 1)) (p + 1) (Finsupp.single (stdVert (p + 1)) 1)).support,
      ∀ j, v j ∈ stdSimplex ℝ (Fin (p + 2)) := by
    intro v hv j
    rw [← convexHull_stdVert (p + 1)]
    exact sdAff_support_subset_convexHull (p + 1) (stdVert (p + 1)) v hv j
  rw [sdStd, singD_affToSingStd (p + 1) p _ hsupp]
  have hcomm := LinearMap.congr_fun (affD_sdAff (Amb (p + 1)) p) (Finsupp.single (stdVert (p + 1)) 1)
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcomm, affD_single, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul]
  congr 1
  have hsupp_p : ∀ v ∈ (sdAff (Amb p) p (Finsupp.single (stdVert p) 1)).support,
      ∀ j, v j ∈ stdSimplex ℝ (Fin (p + 1)) := by
    intro v hv j
    rw [← convexHull_stdVert p]
    exact sdAff_support_subset_convexHull p (stdVert p) v hv j
  rw [sdStd, SingC_map_faceMap_affToSingStd i _ hsupp_p]
  have hnat := LinearMap.congr_fun (affMapChain_sdAff (faceAffine i) p) (Finsupp.single (stdVert p) 1)
  simp only [LinearMap.comp_apply, affMapChain_single] at hnat
  rw [← hnat, faceAffine_comp_stdVert]
lemma singD_TStd (p : ℕ) :
    singD (StdSimp (p + 1)) (p + 1) (TStd (p + 1)) +
      ∑ i : Fin (p + 2), (-1 : ℝ) ^ i.val • (SingC.map (faceMap i)).f (p + 1) (TStd p) =
      sdStd (p + 1) - Finsupp.single (ContinuousMap.id (StdSimp (p + 1))) (1 : ℝ) := by
  have hsuppT : ∀ v ∈ (TAff (Amb (p + 1)) (p + 1) (Finsupp.single (stdVert (p + 1)) 1)).support,
      ∀ j, v j ∈ stdSimplex ℝ (Fin (p + 2)) := by
    intro v hv j
    rw [← convexHull_stdVert (p + 1)]
    exact TAff_support_subset_convexHull (p + 1) (stdVert (p + 1)) v hv j
  have hsuppT_p : ∀ v ∈ (TAff (Amb p) p (Finsupp.single (stdVert p) 1)).support,
      ∀ j, v j ∈ stdSimplex ℝ (Fin (p + 1)) := by
    intro v hv j
    rw [← convexHull_stdVert p]
    exact TAff_support_subset_convexHull p (stdVert p) v hv j
  have hsum : (∑ i : Fin (p + 2), (-1 : ℝ) ^ i.val • (SingC.map (faceMap i)).f (p + 1) (TStd p)) =
      affToSingStd (p + 1) (p + 1) (TAff (Amb (p + 1)) p (affD (Amb (p + 1)) p (Finsupp.single (stdVert (p + 1)) 1))) := by
    rw [affD_single, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_smul]
    congr 1
    rw [TStd, SingC_map_faceMap_affToSingStd i _ hsuppT_p]
    have hnat := LinearMap.congr_fun (affMapChain_TAff (faceAffine i) p) (Finsupp.single (stdVert p) 1)
    simp only [LinearMap.comp_apply, affMapChain_single] at hnat
    rw [← hnat, faceAffine_comp_stdVert]
  rw [TStd, singD_affToSingStd (p + 1) (p + 1) _ hsuppT, hsum, ← map_add]
  rw [affD_TAff_succ (Amb (p + 1)) p (Finsupp.single (stdVert (p + 1)) 1), map_sub]
  rw [← sdStd, affToSingStd_stdVert]
def singSd (X : Type) [TopologicalSpace X] : QChainMap (SingC X) (SingC X) where
  f p := Finsupp.lsum ℝ fun σ => LinearMap.smulRight LinearMap.id ((SingC.map σ).f p (sdStd p))
  comm p := by
    apply Finsupp.lhom_ext'
    intro σ
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lsum_single,
      LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
    have hcomm := LinearMap.congr_fun ((SingC.map σ).comm p) (sdStd (p + 1))
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm, singD_sdStd, map_sum, singD_single, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_smul, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
    congr 1
    have hmc := congr_arg (fun φ : QChainMap (SingC (StdSimp p)) (SingC X) => φ.f p (sdStd p))
      (SingC.map_comp σ (faceMap i))
    exact hmc.symm
@[simp]
lemma singSd_single {X : Type} [TopologicalSpace X] (p : ℕ) (σ : C(StdSimp p, X)) :
    (singSd X).f p (Finsupp.single σ 1) = (SingC.map σ).f p (sdStd p) := by
  simp [singSd]
@[simp]
lemma singSd_zero {X : Type} [TopologicalSpace X] (x : SingObj X 0) :
    (singSd X).f 0 x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]
  | single σ q =>
    rw [← Finsupp.smul_single_one, map_smul, singSd_single, sdStd_zero, SingC.map_single]
    change q • Finsupp.single σ (1 : ℝ) = q • Finsupp.single σ (1 : ℝ)
    rfl
lemma singSd_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    (singSd Y).comp (SingC.map f) = (SingC.map f).comp (singSd X) := by
  apply QChainMap.ext
  funext p
  apply Finsupp.lhom_ext'
  intro σ
  apply LinearMap.ext_ring
  simp only [QChainMap.comp, LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [SingC.map_single, singSd_single, singSd_single]
  have hmc := congr_arg (fun φ : QChainMap (SingC (StdSimp p)) (SingC Y) => φ.f p (sdStd p))
    (SingC.map_comp f σ)
  simpa only [QChainMap.comp, LinearMap.comp_apply] using hmc
def singT_h (X : Type) [TopologicalSpace X] (p : ℕ) :
    SingObj X p →ₗ[ℝ] SingObj X (p + 1) :=
  Finsupp.lsum ℝ fun σ => LinearMap.smulRight LinearMap.id ((SingC.map σ).f (p + 1) (TStd p))
lemma singT_h_zero (X : Type) [TopologicalSpace X] : singT_h X 0 = 0 := by
  apply Finsupp.lhom_ext'
  intro σ
  apply LinearMap.ext_ring
  simp [singT_h, TStd_zero]
def singT (X : Type) [TopologicalSpace X] :
    QHomotopy (singSd X) (QChainMap.id (SingC X)) where
  h := singT_h X
  comm_zero x := by
    change singD X 0 (singT_h X 0 x) = (singSd X).f 0 x - x
    rw [singT_h_zero, LinearMap.zero_apply, map_zero, singSd_zero, sub_self]
  comm_succ p x := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add] at ha hb ⊢
      have hl : (singD X (p + 1) (singT_h X (p + 1) a) + singD X (p + 1) (singT_h X (p + 1) b)) +
          (singT_h X p (singD X p a) + singT_h X p (singD X p b)) =
          (singD X (p + 1) (singT_h X (p + 1) a) + singT_h X p (singD X p a)) +
          (singD X (p + 1) (singT_h X (p + 1) b) + singT_h X p (singD X p b)) := by abel
      rw [hl, ha, hb]; abel
    | single σ q =>
      rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul]
      rw [← smul_add, ← smul_sub]
      congr 1
      simp only [singT_h, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
        one_smul, QChainMap.id, singSd_single]
      have hcomm := LinearMap.congr_fun ((SingC.map σ).comm (p + 1)) (TStd (p + 1))
      simp only [LinearMap.comp_apply] at hcomm
      rw [hcomm]
      have hsum : singT_h X p (singD X p (Finsupp.single σ 1)) =
          (SingC.map σ).f (p + 1)
            (∑ i : Fin (p + 2), (-1 : ℝ) ^ i.val • (SingC.map (faceMap i)).f (p + 1) (TStd p)) := by
        rw [singD_single, map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [singT_h, map_smul, Finsupp.lsum_single, LinearMap.smulRight_apply,
          LinearMap.id_apply, one_smul]
        congr 1
        have hmc := congr_arg (fun φ : QChainMap (SingC (StdSimp p)) (SingC X) => φ.f (p + 1) (TStd p))
          (SingC.map_comp σ (faceMap i))
        exact hmc
      change (SingC.map σ).f (p + 1) (singD (StdSimp (p + 1)) (p + 1) (TStd (p + 1))) +
          singT_h X p (singD X p (Finsupp.single σ 1)) =
        (singSd X).f (p + 1) (Finsupp.single σ 1) - Finsupp.single σ 1
      rw [hsum, ← map_add, singD_TStd p, map_sub, SingC.map_single, singSd_single]
      rfl
lemma singT_single {X : Type} [TopologicalSpace X] (p : ℕ) (σ : C(StdSimp p, X)) :
    (singT X).h p (Finsupp.single σ 1) = (SingC.map σ).f (p + 1) (TStd p) := by
  simp [singT, singT_h]
lemma singT_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (p : ℕ) (x : SingObj X p) :
    (singT Y).h p ((SingC.map f).f p x) = (SingC.map f).f (p + 1) ((singT X).h p x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single σ q =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul,
        SingC.map_single, singT_single, singT_single]
    congr 1
    have hmc := congr_arg (fun φ : QChainMap (SingC (StdSimp p)) (SingC Y) => φ.f (p + 1) (TStd p))
      (SingC.map_comp f σ)
    exact hmc
lemma singSd_iter_single {X : Type} [TopologicalSpace X] (p k : ℕ) (σ : C(StdSimp p, X)) :
    ((singSd X).f p)^[k] (Finsupp.single σ 1) =
      (SingC.map σ).f p (affToSingStd p p ((sdAff (Amb p) p)^[k] (Finsupp.single (stdVert p) 1))) := by
  induction k generalizing σ with
  | zero =>
    simp only [Function.iterate_zero, id_eq, affToSingStd_stdVert]
    rw [SingC.map_single, ContinuousMap.comp_id]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    set x := (sdAff (Amb p) p)^[k] (Finsupp.single (stdVert p) 1)
    have hsupp : ∀ w ∈ x.support, ∀ j, w j ∈ stdSimplex ℝ (Fin (p + 1)) := by
      intro w hw j
      rw [← convexHull_stdVert p]
      exact (sdAff_iter_support p k (stdVert p) w hw).1 j
    have hnat := congr_arg (fun φ : QChainMap (SingC (StdSimp p)) (SingC X) =>
        φ.f p (affToSingStd p p x)) (singSd_natural σ)
    simp only [QChainMap.comp, LinearMap.comp_apply] at hnat
    rw [hnat]
    congr 1
    have hx_eq : x = ∑ w ∈ x.support, x w • Finsupp.single w 1 := by
      ext w; simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
    rw [hx_eq, map_sum, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro w hw
    rw [map_smul, map_smul, map_smul, map_smul]
    congr 1
    have hw' := hsupp w hw
    rw [affToSingStd_single p p w hw', singSd_single, sdStd]
    let A : Amb p →ᵃ[ℝ] Amb p :=
      (∑ j : Fin (p + 1), (LinearMap.proj (R := ℝ) j).smulRight (w j)).toAffineMap
    have hA_apply : ∀ y : Amb p, A y = ∑ j : Fin (p + 1), y j • w j := by
      intro y; simp [A, LinearMap.sum_apply]
    have hA_vert : A ∘ stdVert p = w := by
      funext k
      simp only [Function.comp_apply, hA_apply, stdVert]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hA_on : ∀ u ∈ (sdAff (Amb p) p (Finsupp.single (stdVert p) 1)).support,
        ∀ j, u j ∈ stdSimplex ℝ (Fin (p + 1)) := by
      intro u hu j
      rw [← convexHull_stdVert p]
      exact sdAff_support_subset_convexHull p (stdVert p) u hu j
    have hA_map : ∀ y : AffObj (Amb p) p,
        (∀ u ∈ y.support, ∀ j, u j ∈ stdSimplex ℝ (Fin (p + 1))) →
        (SingC.map ⟨fun t => ⟨affMap w t, (convex_stdSimplex ℝ (Fin (p + 1))).sum_mem
            (fun j _ => t.property.1 j) t.property.2 (fun j _ => hw' j)⟩,
          (affMap w).continuous.subtype_mk _⟩).f p (affToSingStd p p y) =
          affToSingStd p p (affMapChain A p y) := by
      intro y hy
      have hy_eq : y = ∑ u ∈ y.support, y u • Finsupp.single u 1 := by
        ext u; simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
      rw [hy_eq, map_sum, map_sum, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro u hu
      rw [map_smul, map_smul, map_smul, map_smul]
      congr 1
      have hu' := hy u hu
      have hAu : ∀ j, (A ∘ u) j ∈ stdSimplex ℝ (Fin (p + 1)) := by
        intro j
        rw [Function.comp_apply, hA_apply]
        exact (convex_stdSimplex ℝ (Fin (p + 1))).sum_mem (fun r _ => (hu' j).1 r) (hu' j).2 (fun r _ => hw' r)
      rw [affToSingStd_single p p u hu', SingC.map_single, affMapChain_single,
          affToSingStd_single p p (A ∘ u) hAu]
      congr 1
      ext t r
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, affMap, Function.comp_apply, hA_apply]
      change (∑ x, (∑ j, t.val j • u j) x • w x) r = (∑ j, t.val j • ∑ x, u j x • w x) r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hA_map _ hA_on]
    have hnatA := LinearMap.congr_fun (affMapChain_sdAff A p) (Finsupp.single (stdVert p) 1)
    simp only [LinearMap.comp_apply, affMapChain_single] at hnatA
    rw [← hnatA, hA_vert]
def singSubMod {X : Type} [TopologicalSpace X] (U V : Set X) (p : ℕ) :
    Submodule ℝ (SingObj X p) :=
  Submodule.span ℝ {c | ∃ σ : C(StdSimp p, X), (Set.range σ ⊆ U ∨ Set.range σ ⊆ V) ∧
    c = Finsupp.single σ 1}
lemma mem_singSubMod_iff {X : Type} [TopologicalSpace X] (U V : Set X) (p : ℕ)
    (c : SingObj X p) :
    c ∈ singSubMod U V p ↔ ∀ σ ∈ c.support, Set.range σ ⊆ U ∨ Set.range σ ⊆ V := by
  constructor
  · intro hc
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨σ, hσ, rfl⟩ τ hτ
      rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at hτ
      exact hτ ▸ hσ
    · intro τ hτ; simp at hτ
    · intro x y _ _ hx hy τ hτ
      rcases Finset.mem_union.mp (Finsupp.support_add hτ) with h | h
      · exact hx τ h
      · exact hy τ h
    · intro a x _ hx τ hτ
      exact hx τ (Finsupp.support_smul hτ)
  · intro hc
    have hsum : c = ∑ σ ∈ c.support, c σ • Finsupp.single σ 1 := by
      ext σ; simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun σ hσ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, hc σ hσ, rfl⟩)
lemma singD_mem_singSubMod {X : Type} [TopologicalSpace X] (U V : Set X) (p : ℕ)
    {c : SingObj X (p + 1)} (hc : c ∈ singSubMod U V (p + 1)) :
    singD X p c ∈ singSubMod U V p := by
  rw [mem_singSubMod_iff] at hc ⊢
  intro τ hτ
  have hsum : c = ∑ σ ∈ c.support, c σ • Finsupp.single σ 1 := by
    ext σ; simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  rw [hsum, map_sum] at hτ
  rcases Finset.mem_biUnion.mp (Finsupp.support_finset_sum hτ) with ⟨σ, hσ, hστ⟩
  rw [map_smul] at hστ
  have hστ' := Finsupp.support_smul hστ
  rw [singD_single] at hστ'
  rcases Finset.mem_biUnion.mp (Finsupp.support_finset_sum hστ') with ⟨i, _, hi⟩
  have hi' := Finsupp.support_smul hi
  rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at hi'
  subst hi'
  rcases hc σ hσ with hU | hV
  · left; rintro _ ⟨t, rfl⟩; exact hU ⟨faceMap i t, rfl⟩
  · right; rintro _ ⟨t, rfl⟩; exact hV ⟨faceMap i t, rfl⟩
abbrev SingSub (X : Type) [TopologicalSpace X] (U V : Set X) : QChain where
  obj p := singSubMod U V p
  d p := (singD X p).restrict (fun _ hc => singD_mem_singSubMod U V p hc)
  d_comp_d p := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    change singD X p (singD X (p + 1) x.val) = 0
    exact LinearMap.congr_fun (singD_comp_singD X p) x.val
def SingSub.incl (X : Type) [TopologicalSpace X] (U V : Set X) :
    QChainMap (SingSub X U V) (SingC X) where
  f p := (singSubMod U V p).subtype
  comm _ := rfl
lemma singSd_preserves_small {X : Type} [TopologicalSpace X] {U : Set X} {p : ℕ}
    {σ : C(StdSimp p, X)} (hσ : Set.range σ ⊆ U)
    {τ : C(StdSimp p, X)} (hτ : τ ∈ ((singSd X).f p (Finsupp.single σ 1)).support) :
    Set.range τ ⊆ U := by
  rw [singSd_single] at hτ
  have h1 : τ ∈ (sdStd p).support.image (fun α => σ.comp α) := Finsupp.mapDomain_support hτ
  rcases Finset.mem_image.mp h1 with ⟨α, _, rfl⟩
  rintro _ ⟨t, rfl⟩; exact hσ ⟨α t, rfl⟩
lemma singT_preserves_small {X : Type} [TopologicalSpace X] {U : Set X} {p : ℕ}
    {σ : C(StdSimp p, X)} (hσ : Set.range σ ⊆ U)
    {τ : C(StdSimp (p + 1), X)} (hτ : τ ∈ ((singT X).h p (Finsupp.single σ 1)).support) :
    Set.range τ ⊆ U := by
  rw [singT_single] at hτ
  have h1 : τ ∈ (TStd p).support.image (fun α => σ.comp α) := Finsupp.mapDomain_support hτ
  rcases Finset.mem_image.mp h1 with ⟨α, _, rfl⟩
  rintro _ ⟨t, rfl⟩; exact hσ ⟨α t, rfl⟩
lemma singSd_mem_singSubMod {X : Type} [TopologicalSpace X] (U V : Set X) (p : ℕ)
    {c : SingObj X p} (hc : c ∈ singSubMod U V p) :
    (singSd X).f p c ∈ singSubMod U V p := by
  rw [mem_singSubMod_iff] at hc ⊢
  intro τ hτ
  have hsum : c = ∑ σ ∈ c.support, c σ • Finsupp.single σ 1 := by
    ext σ; simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  rw [hsum, map_sum] at hτ
  rcases Finset.mem_biUnion.mp (Finsupp.support_finset_sum hτ) with ⟨σ, hσ, hστ⟩
  rw [map_smul] at hστ
  have hστ' := Finsupp.support_smul hστ
  rcases hc σ hσ with hU | hV
  · left; exact singSd_preserves_small hU hστ'
  · right; exact singSd_preserves_small hV hστ'
lemma singT_mem_singSubMod {X : Type} [TopologicalSpace X] (U V : Set X) (p : ℕ)
    {c : SingObj X p} (hc : c ∈ singSubMod U V p) :
    (singT X).h p c ∈ singSubMod U V (p + 1) := by
  rw [mem_singSubMod_iff] at hc ⊢
  intro τ hτ
  have hsum : c = ∑ σ ∈ c.support, c σ • Finsupp.single σ 1 := by
    ext σ; simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  rw [hsum, map_sum] at hτ
  rcases Finset.mem_biUnion.mp (Finsupp.support_finset_sum hτ) with ⟨σ, hσ, hστ⟩
  rw [map_smul] at hστ
  have hστ' := Finsupp.support_smul hστ
  rcases hc σ hσ with hU | hV
  · left; exact singT_preserves_small hU hστ'
  · right; exact singT_preserves_small hV hστ'
def isSmallAfter {X : Type} [TopologicalSpace X] (U V : Set X) {p : ℕ}
    (σ : C(StdSimp p, X)) (k : ℕ) : Prop :=
  ∀ τ ∈ (((singSd X).f p)^[k] (Finsupp.single σ 1)).support,
    Set.range τ ⊆ U ∨ Set.range τ ⊆ V
lemma isSmallAfter_mono {X : Type} [TopologicalSpace X] {U V : Set X} {p : ℕ}
    {σ : C(StdSimp p, X)} {k l : ℕ} (hkl : k ≤ l) (hk : isSmallAfter U V σ k) :
    isSmallAfter U V σ l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkl
  induction m with
  | zero => simpa using hk
  | succ m ih =>
    rw [isSmallAfter, ← Nat.add_assoc, Function.iterate_succ_apply']
    rw [← mem_singSubMod_iff]
    exact singSd_mem_singSubMod U V p ((mem_singSubMod_iff U V p _).mpr (ih (Nat.le_add_right k m)))
lemma exists_isSmallAfter {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ)
    {p : ℕ} (σ : C(StdSimp p, X)) :
    ∃ k : ℕ, isSmallAfter U V σ k := by
  have hcomp : IsCompact (Set.univ : Set (StdSimp p)) := isCompact_univ
  have hcov_σ : (Set.univ : Set (StdSimp p)) ⊆ ⋃ b : Bool, if b then σ ⁻¹' U else σ ⁻¹' V := by
    intro t _
    have ht : σ t ∈ U ∪ V := by rw [hcov]; trivial
    rcases ht with h1 | h2
    · exact Set.mem_iUnion.mpr ⟨true, h1⟩
    · exact Set.mem_iUnion.mpr ⟨false, h2⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric hcomp
    (c := fun b : Bool => if b then σ ⁻¹' U else σ ⁻¹' V)
    (fun b => by cases b <;> [exact hV.preimage σ.continuous; exact hU.preimage σ.continuous])
    hcov_σ
  have hratio_lt : ((p : ℝ) / (p + 1 : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hratio_nn : 0 ≤ ((p : ℝ) / (p + 1 : ℝ)) := by positivity
  have hlim : Filter.Tendsto (fun k : ℕ => ((p : ℝ) / (p + 1 : ℝ)) ^ k * tupleDiam (stdVert p))
      Filter.atTop (nhds (0 * tupleDiam (stdVert p))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).mul_const _
  rw [zero_mul] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hδ_pos)).exists
  refine ⟨k, fun τ hτ => ?_⟩
  rw [singSd_iter_single] at hτ
  have h1 : τ ∈ (affToSingStd p p ((sdAff (Amb p) p)^[k] (Finsupp.single (stdVert p) 1))).support.image
      (fun α => σ.comp α) := Finsupp.mapDomain_support hτ
  rcases Finset.mem_image.mp h1 with ⟨α, hα, rfl⟩
  set x := (sdAff (Amb p) p)^[k] (Finsupp.single (stdVert p) 1)
  have hx_eq : x = ∑ w ∈ x.support, x w • Finsupp.single w 1 := by
    ext w; simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  rw [hx_eq, map_sum] at hα
  rcases Finset.mem_biUnion.mp (Finsupp.support_finset_sum hα) with ⟨w, hw, hwa⟩
  rw [map_smul] at hwa
  have hwa' := Finsupp.support_smul hwa
  have hw_hull : ∀ j, w j ∈ stdSimplex ℝ (Fin (p + 1)) := by
    intro j; rw [← convexHull_stdVert p]; exact (sdAff_iter_support p k (stdVert p) w hw).1 j
  rw [affToSingStd_single p p w hw_hull, Finsupp.support_single_ne_zero _ one_ne_zero,
      Finset.mem_singleton] at hwa'
  subst hwa'
  have hdiam : tupleDiam w < δ := lt_of_le_of_lt (sdAff_iter_support p k (stdVert p) w hw).2 hk
  let c₀ : StdSimp p := ⟨w 0, hw_hull 0⟩
  have hball_sub : Set.range (⟨fun t => ⟨affMap w t, (convex_stdSimplex ℝ (Fin (p + 1))).sum_mem
      (fun j _ => t.property.1 j) t.property.2 (fun j _ => hw_hull j)⟩,
      (affMap w).continuous.subtype_mk _⟩ : C(StdSimp p, StdSimp p)) ⊆ Metric.ball c₀ δ := by
    rintro _ ⟨t, rfl⟩
    rw [Metric.mem_ball]
    change ‖affMap w t - w 0‖ < δ
    have hdiff : affMap w t - w 0 = ∑ j : Fin (p + 1), t.val j • (w j - w 0) := by
      simp only [affMap, ContinuousMap.coe_mk, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        t.property.2, one_smul]
    rw [hdiff]
    calc ‖∑ j : Fin (p + 1), t.val j • (w j - w 0)‖
        ≤ ∑ j : Fin (p + 1), ‖t.val j • (w j - w 0)‖ := norm_sum_le _ _
      _ = ∑ j : Fin (p + 1), t.val j * ‖w j - w 0‖ := by
          apply Finset.sum_congr rfl; intro j _
          rw [norm_smul, Real.norm_of_nonneg (t.property.1 j)]
      _ ≤ ∑ j : Fin (p + 1), t.val j * tupleDiam w :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (norm_sub_le_tupleDiam w j 0) (t.property.1 j)
      _ = tupleDiam w := by rw [← Finset.sum_mul, t.property.2, one_mul]
      _ < δ := hdiam
  obtain ⟨b, hb⟩ := hleb c₀ (Set.mem_univ _)
  cases b with
  | true =>
    left
    rintro _ ⟨t, rfl⟩
    exact hb (hball_sub ⟨t, rfl⟩)
  | false =>
    right
    rintro _ ⟨t, rfl⟩
    exact hb (hball_sub ⟨t, rfl⟩)
def isSmallRec {X : Type} [TopologicalSpace X] (U V : Set X) :
    ∀ {p : ℕ}, C(StdSimp p, X) → ℕ → Prop
  | 0, σ, k => isSmallAfter U V σ k
  | _ + 1, σ, k => isSmallAfter U V σ k ∧ ∀ i, isSmallRec U V (σ.comp (faceMap i)) k
lemma isSmallRec_mono {X : Type} [TopologicalSpace X] {U V : Set X} :
    ∀ {p : ℕ} {σ : C(StdSimp p, X)} {k l : ℕ}, k ≤ l →
      isSmallRec U V σ k → isSmallRec U V σ l
  | 0, _, _, _, hkl, hk => isSmallAfter_mono hkl hk
  | _ + 1, _, _, _, hkl, ⟨hk, hfaces⟩ =>
      ⟨isSmallAfter_mono hkl hk, fun i => isSmallRec_mono hkl (hfaces i)⟩
lemma isSmallRec_zero_of_small {X : Type} [TopologicalSpace X] {U V : Set X} :
    ∀ {p : ℕ} {σ : C(StdSimp p, X)}, (Set.range σ ⊆ U ∨ Set.range σ ⊆ V) →
      isSmallRec U V σ 0
  | 0, σ, hσ => by
    intro τ hτ
    simp only [Function.iterate_zero, id_eq, Finsupp.support_single_ne_zero _ one_ne_zero,
      Finset.mem_singleton] at hτ
    exact hτ ▸ hσ
  | _ + 1, σ, hσ => by
    refine ⟨?_, fun i => isSmallRec_zero_of_small ?_⟩
    · intro τ hτ
      simp only [Function.iterate_zero, id_eq, Finsupp.support_single_ne_zero _ one_ne_zero,
        Finset.mem_singleton] at hτ
      exact hτ ▸ hσ
    · rcases hσ with hU | hV
      · left; rintro _ ⟨t, rfl⟩; exact hU ⟨faceMap i t, rfl⟩
      · right; rintro _ ⟨t, rfl⟩; exact hV ⟨faceMap i t, rfl⟩
lemma exists_isSmallRec {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ) :
    ∀ {p : ℕ} (σ : C(StdSimp p, X)), ∃ k : ℕ, isSmallRec U V σ k
  | 0, σ => exists_isSmallAfter hU hV hcov σ
  | p + 1, σ => by
    obtain ⟨k₀, hk₀⟩ := exists_isSmallAfter hU hV hcov σ
    have hfaces : ∀ i : Fin (p + 2), ∃ k : ℕ, isSmallRec U V (σ.comp (faceMap i)) k :=
      fun i => exists_isSmallRec hU hV hcov (σ.comp (faceMap i))
    choose kf hkf using hfaces
    let k := max k₀ (Finset.univ.sup kf)
    refine ⟨k, isSmallAfter_mono (le_max_left _ _) hk₀, fun i =>
      isSmallRec_mono (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _)) (hkf i)⟩
def smallIdx {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ)
    {p : ℕ} (σ : C(StdSimp p, X)) : ℕ :=
  Nat.find (exists_isSmallRec hU hV hcov σ)
lemma smallIdx_spec {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ)
    {p : ℕ} (σ : C(StdSimp p, X)) :
    isSmallRec U V σ (smallIdx hU hV hcov σ) :=
  Nat.find_spec (exists_isSmallRec hU hV hcov σ)
lemma smallIdx_face_le {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ)
    {p : ℕ} (σ : C(StdSimp (p + 1), X)) (i : Fin (p + 2)) :
    smallIdx hU hV hcov (σ.comp (faceMap i)) ≤ smallIdx hU hV hcov σ :=
  Nat.find_min' (exists_isSmallRec hU hV hcov (σ.comp (faceMap i)))
    ((smallIdx_spec hU hV hcov σ).2 i)
lemma smallIdx_eq_zero_of_small {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ)
    {p : ℕ} {σ : C(StdSimp p, X)} (hσ : Set.range σ ⊆ U ∨ Set.range σ ⊆ V) :
    smallIdx hU hV hcov σ = 0 :=
  Nat.eq_zero_of_le_zero (Nat.find_min' _ (isSmallRec_zero_of_small hσ))
lemma smallIdx_zero_eq_zero {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ)
    (σ : C(StdSimp 0, X)) :
    smallIdx hU hV hcov σ = 0 := by
  apply smallIdx_eq_zero_of_small
  let t₀ : StdSimp 0 := Classical.arbitrary (StdSimp 0)
  have ht : σ t₀ ∈ U ∪ V := by rw [hcov]; trivial
  rcases ht with h1 | h2
  · left; rintro _ ⟨t, rfl⟩; rw [Subsingleton.elim t t₀]; exact h1
  · right; rintro _ ⟨t, rfl⟩; rw [Subsingleton.elim t t₀]; exact h2
lemma isSmallAfter_of_smallRec {X : Type} [TopologicalSpace X] {U V : Set X}
    {p : ℕ} {σ : C(StdSimp p, X)} {k : ℕ} (h : isSmallRec U V σ k) :
    isSmallAfter U V σ k := by
  cases p with
  | zero => exact h
  | succ _ => exact h.1
lemma singSd_iter_sub_id {X : Type} [TopologicalSpace X] (p k : ℕ) (x : SingObj X (p + 1)) :
    singD X (p + 1) (∑ j ∈ Finset.range k, (singT X).h (p + 1) (((singSd X).f (p + 1))^[j] x)) +
      (∑ j ∈ Finset.range k, (singT X).h p (((singSd X).f p)^[j] (singD X p x))) =
      ((singSd X).f (p + 1))^[k] x - x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, map_add]
    have hstep := (singT X).comm_succ p (((singSd X).f (p + 1))^[k] x)
    have hcomm_iter : ∀ j (y : SingObj X (p + 1)),
        singD X p (((singSd X).f (p + 1))^[j] y) = ((singSd X).f p)^[j] (singD X p y) := by
      intro j
      induction j with
      | zero => intro y; rfl
      | succ j ihj =>
        intro y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hc := LinearMap.congr_fun ((singSd X).comm p) (((singSd X).f (p + 1))^[j] y)
        simp only [LinearMap.comp_apply] at hc
        rw [hc, ihj]
    rw [hcomm_iter k x] at hstep
    have hsucc : ((singSd X).f (p + 1))^[k + 1] x =
        (singSd X).f (p + 1) (((singSd X).f (p + 1))^[k] x) := Function.iterate_succ_apply' _ _ _
    rw [hsucc]
    change (singD X (p + 1) _ + singD X (p + 1) _) + (_ + _) = _
    have hlhs : (singD X (p + 1) (∑ j ∈ Finset.range k, (singT X).h (p + 1) (((singSd X).f (p + 1))^[j] x)) +
        singD X (p + 1) ((singT X).h (p + 1) (((singSd X).f (p + 1))^[k] x))) +
        ((∑ j ∈ Finset.range k, (singT X).h p (((singSd X).f p)^[j] (singD X p x))) +
        (singT X).h p (((singSd X).f p)^[k] (singD X p x))) =
        (singD X (p + 1) (∑ j ∈ Finset.range k, (singT X).h (p + 1) (((singSd X).f (p + 1))^[j] x)) +
        (∑ j ∈ Finset.range k, (singT X).h p (((singSd X).f p)^[j] (singD X p x)))) +
        (singD X (p + 1) ((singT X).h (p + 1) (((singSd X).f (p + 1))^[k] x)) +
        (singT X).h p (((singSd X).f p)^[k] (singD X p x))) := by abel
    rw [hlhs, ih, hstep]
    simp only [QChainMap.id, LinearMap.id_apply]
    abel
theorem singSub_chainHomotopyEquiv {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ) :
    ∃ (ρ : QChainMap (SingC X) (SingSub X U V)),
      ρ.comp (SingSub.incl X U V) = QChainMap.id (SingSub X U V) ∧
      Nonempty (QHomotopy ((SingSub.incl X U V).comp ρ) (QChainMap.id (SingC X))) := by
  let D : ∀ p : ℕ, SingObj X p →ₗ[ℝ] SingObj X (p + 1) := fun p =>
    Finsupp.lsum ℝ fun σ =>
      LinearMap.smulRight LinearMap.id
        (∑ j ∈ Finset.range (smallIdx hU hV hcov σ),
          (singT X).h p (((singSd X).f p)^[j] (Finsupp.single σ 1)))
  have hD_single : ∀ p (σ : C(StdSimp p, X)),
      D p (Finsupp.single σ 1) =
        ∑ j ∈ Finset.range (smallIdx hU hV hcov σ),
          (singT X).h p (((singSd X).f p)^[j] (Finsupp.single σ 1)) := by
    intro p σ; simp [D]
  have hD_zero : D 0 = 0 := by
    apply Finsupp.lhom_ext'
    intro σ
    apply LinearMap.ext_ring
    simp [hD_single, smallIdx_zero_eq_zero]
  let ρRaw : ∀ p : ℕ, SingObj X p →ₗ[ℝ] SingObj X p := fun p =>
    match p with
    | 0 => LinearMap.id
    | p + 1 => LinearMap.id + (singD X (p + 1)).comp (D (p + 1)) + (D p).comp (singD X p)
  have hρRaw_mem : ∀ p (x : SingObj X p), ρRaw p x ∈ singSubMod U V p := by
    intro p x
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | single σ q =>
      rw [← Finsupp.smul_single_one, map_smul]
      apply Submodule.smul_mem
      cases p with
      | zero =>
        rw [mem_singSubMod_iff]
        intro τ hτ
        simp only [ρRaw, LinearMap.id_apply, Finsupp.support_single_ne_zero _ one_ne_zero,
          Finset.mem_singleton] at hτ
        rw [hτ]
        have h0 := isSmallAfter_of_smallRec (smallIdx_spec hU hV hcov σ)
        rw [smallIdx_zero_eq_zero] at h0
        exact h0 σ (by simp)
      | succ p =>
        change Finsupp.single σ 1 + singD X (p + 1) (D (p + 1) (Finsupp.single σ 1)) +
            D p (singD X p (Finsupp.single σ 1)) ∈ singSubMod U V (p + 1)
        rw [hD_single]
        have htel := singSd_iter_sub_id p (smallIdx hU hV hcov σ) (Finsupp.single σ 1)
        have hdiff : Finsupp.single σ 1 +
            singD X (p + 1) (∑ j ∈ Finset.range (smallIdx hU hV hcov σ),
              (singT X).h (p + 1) (((singSd X).f (p + 1))^[j] (Finsupp.single σ 1))) +
            D p (singD X p (Finsupp.single σ 1)) =
            ((singSd X).f (p + 1))^[smallIdx hU hV hcov σ] (Finsupp.single σ 1) +
            (D p (singD X p (Finsupp.single σ 1)) -
              ∑ j ∈ Finset.range (smallIdx hU hV hcov σ),
                (singT X).h p (((singSd X).f p)^[j] (singD X p (Finsupp.single σ 1)))) := by
          have h1 : singD X (p + 1) (∑ j ∈ Finset.range (smallIdx hU hV hcov σ),
              (singT X).h (p + 1) (((singSd X).f (p + 1))^[j] (Finsupp.single σ 1))) =
              ((singSd X).f (p + 1))^[smallIdx hU hV hcov σ] (Finsupp.single σ 1) -
              Finsupp.single σ 1 -
              ∑ j ∈ Finset.range (smallIdx hU hV hcov σ),
                (singT X).h p (((singSd X).f p)^[j] (singD X p (Finsupp.single σ 1))) := by
            rw [← htel]; abel
          rw [h1]; abel
        rw [hdiff]
        apply Submodule.add_mem
        · rw [mem_singSubMod_iff]
          exact isSmallAfter_of_smallRec (smallIdx_spec hU hV hcov σ)
        ·
          have hface_diff : D p (singD X p (Finsupp.single σ 1)) -
              ∑ j ∈ Finset.range (smallIdx hU hV hcov σ),
                (singT X).h p (((singSd X).f p)^[j] (singD X p (Finsupp.single σ 1))) =
              ∑ i : Fin (p + 2), (-1 : ℝ) ^ i.val •
                (∑ j ∈ Finset.range (smallIdx hU hV hcov (σ.comp (faceMap i))),
                  (singT X).h p (((singSd X).f p)^[j] (Finsupp.single (σ.comp (faceMap i)) 1)) -
                 ∑ j ∈ Finset.range (smallIdx hU hV hcov σ),
                  (singT X).h p (((singSd X).f p)^[j] (Finsupp.single (σ.comp (faceMap i)) 1))) := by
            rw [singD_single, map_sum]
            have hlin : ∀ j, (singT X).h p (((singSd X).f p)^[j]
                (∑ i : Fin (p + 2), (-1 : ℝ) ^ i.val • Finsupp.single (σ.comp (faceMap i)) 1)) =
                ∑ i : Fin (p + 2), (-1 : ℝ) ^ i.val •
                  (singT X).h p (((singSd X).f p)^[j] (Finsupp.single (σ.comp (faceMap i)) 1)) := by
              intro j
              have hiter_sum : ∀ (s : Finset (Fin (p + 2))) (g : Fin (p + 2) → SingObj X p),
                  ((singSd X).f p)^[j] (∑ i ∈ s, g i) = ∑ i ∈ s, ((singSd X).f p)^[j] (g i) := by
                intro s g
                induction j with
                | zero => rfl
                | succ j ihj =>
                  calc ((singSd X).f p)^[j + 1] (∑ i ∈ s, g i)
                      = (singSd X).f p (((singSd X).f p)^[j] (∑ i ∈ s, g i)) :=
                        Function.iterate_succ_apply' _ _ _
                    _ = (singSd X).f p (∑ i ∈ s, ((singSd X).f p)^[j] (g i)) := by rw [ihj]
                    _ = ∑ i ∈ s, (singSd X).f p (((singSd X).f p)^[j] (g i)) := map_sum _ _ _
                    _ = ∑ i ∈ s, ((singSd X).f p)^[j + 1] (g i) := by
                        apply Finset.sum_congr rfl
                        intro i _
                        exact (Function.iterate_succ_apply' _ _ _).symm
              have hiter_smul : ∀ (k : ℕ) (c : ℝ) (y : SingObj X p),
                  ((singSd X).f p)^[k] (c • y) = c • ((singSd X).f p)^[k] y := by
                intro k c y
                induction k with
                | zero => rfl
                | succ k ihk =>
                  calc ((singSd X).f p)^[k + 1] (c • y)
                      = (singSd X).f p (((singSd X).f p)^[k] (c • y)) :=
                        Function.iterate_succ_apply' _ _ _
                    _ = (singSd X).f p (c • ((singSd X).f p)^[k] y) := by rw [ihk]
                    _ = c • (singSd X).f p (((singSd X).f p)^[k] y) := map_smul _ _ _
                    _ = c • ((singSd X).f p)^[k + 1] y := by
                        congr 1; exact (Function.iterate_succ_apply' _ _ _).symm
              rw [hiter_sum, map_sum]
              apply Finset.sum_congr rfl
              intro i _
              rw [hiter_smul j, map_smul]
            simp_rw [hlin, map_smul, hD_single]
            rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i _
            rw [← Finset.smul_sum, ← smul_sub]
          rw [hface_diff]
          apply Submodule.sum_mem
          intro i _
          apply Submodule.smul_mem
          have hle := smallIdx_face_le hU hV hcov σ i
          have hsub_range : ∀ (f : ℕ → SingObj X (p + 1)) (a b : ℕ), a ≤ b →
              (∑ j ∈ Finset.range a, f j) - (∑ j ∈ Finset.range b, f j) =
              -(∑ j ∈ Finset.Ico a b, f j) := by
            intro f a b hab
            have hsplit := Finset.sum_range_add_sum_Ico f hab
            rw [← hsplit]; abel
          rw [hsub_range _ _ _ hle]
          apply Submodule.neg_mem
          apply Submodule.sum_mem
          intro j hj
          rw [Finset.mem_Ico] at hj
          apply singT_mem_singSubMod
          rw [mem_singSubMod_iff]
          exact isSmallAfter_mono hj.1 (isSmallAfter_of_smallRec (smallIdx_spec hU hV hcov (σ.comp (faceMap i))))
  let ρ : QChainMap (SingC X) (SingSub X U V) :=
    { f := fun p => (ρRaw p).codRestrict (singSubMod U V p) (hρRaw_mem p)
      comm := fun p => by
        apply LinearMap.ext; intro x
        apply Subtype.ext
        change singD X p (ρRaw (p + 1) x) = ρRaw p (singD X p x)
        cases p with
        | zero =>
          simp only [ρRaw, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
            hD_zero, LinearMap.zero_apply, add_zero, map_add]
          have hdd := LinearMap.congr_fun (singD_comp_singD X 0) (D 1 x)
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdd
          rw [hdd, add_zero]
        | succ p =>
          simp only [ρRaw, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, map_add]
          have hdd1 := LinearMap.congr_fun (singD_comp_singD X (p + 1)) (D (p + 2) x)
          have hdd2 := LinearMap.congr_fun (singD_comp_singD X p) x
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdd1 hdd2
          rw [hdd1, hdd2, map_zero, add_zero, add_zero] }
  refine ⟨ρ, ?_, ⟨⟨D, ?_, ?_⟩⟩⟩
  ·
    apply QChainMap.ext
    funext p
    apply LinearMap.ext; intro x
    apply Subtype.ext
    change ρRaw p x.val = x.val
    have hD_vanish : ∀ {q : ℕ} (c : SingObj X q), c ∈ singSubMod U V q → D q c = 0 := by
      intro q c hc
      rw [mem_singSubMod_iff] at hc
      have hc_eq : c = ∑ σ ∈ c.support, c σ • Finsupp.single σ 1 := by
        ext σ; simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
      rw [hc_eq, map_sum]
      apply Finset.sum_eq_zero
      intro σ hσ
      rw [map_smul, hD_single, smallIdx_eq_zero_of_small hU hV hcov (hc σ hσ)]
      simp
    cases p with
    | zero => rfl
    | succ p =>
      simp only [ρRaw, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply]
      rw [hD_vanish x.val x.property, map_zero, add_zero,
          hD_vanish (singD X p x.val) (singD_mem_singSubMod U V p x.property), add_zero]
  ·
    intro x
    simp [hD_zero, ρ, ρRaw, SingSub.incl, QChainMap.comp, QChainMap.id]
  ·
    intro p x
    change singD X (p + 1) (D (p + 1) x) + D p (singD X p x) =
      (x + singD X (p + 1) (D (p + 1) x) + D p (singD X p x)) - x
    abel
def SingSub.HEquiv {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ) (n : ℕ) :
    (SingSub X U V).H n ≃ₗ[ℝ] (SingC X).H n := by
  let h := singSub_chainHomotopyEquiv hU hV hcov
  let ρ := Classical.choose h
  have hspec := Classical.choose_spec h
  refine QChainMap.HEquivOfHomotopy (SingSub.incl X U V) ρ ?_ hspec.2.some n
  rw [hspec.1]
  exact ⟨fun _ => 0, fun _ => by simp [QChainMap.id], fun _ _ => by simp [QChainMap.id]⟩
abbrev QChain.prod (C D : QChain) : QChain where
  obj n := C.obj n × D.obj n
  d n := (C.d n).prodMap (D.d n)
  d_comp_d n := by
    apply LinearMap.ext; rintro ⟨x, y⟩
    change (C.d n (C.d (n + 1) x), D.d n (D.d (n + 1) y)) = (0, 0)
    have hC := LinearMap.congr_fun (C.d_comp_d n) x
    have hD := LinearMap.congr_fun (D.d_comp_d n) y
    exact Prod.ext hC hD
def QChain.H_prod (C D : QChain) (n : ℕ) :
    (C.prod D).H n ≃ₗ[ℝ] C.H n × D.H n := by
  let p1 : QChainMap (C.prod D) C := ⟨fun _ => LinearMap.fst ℝ _ _, fun _ => rfl⟩
  let p2 : QChainMap (C.prod D) D := ⟨fun _ => LinearMap.snd ℝ _ _, fun _ => rfl⟩
  let i1 : QChainMap C (C.prod D) := ⟨fun _ => LinearMap.inl ℝ _ _, fun _ => by apply LinearMap.ext; intro x; ext <;> simp⟩
  let i2 : QChainMap D (C.prod D) := ⟨fun _ => LinearMap.inr ℝ _ _, fun _ => by apply LinearMap.ext; intro x; ext <;> simp⟩
  refine LinearEquiv.ofLinear
    ((p1.HMap n).prod (p2.HMap n))
    (((i1.HMap n).comp (LinearMap.fst ℝ _ _)) + ((i2.HMap n).comp (LinearMap.snd ℝ _ _)))
    ?_ ?_
  · apply LinearMap.ext
    rintro ⟨x, y⟩
    obtain ⟨z, rfl⟩ := C.mkH_surjective n x
    obtain ⟨w, rfl⟩ := D.mkH_surjective n y
    apply Prod.ext
    · change (p1.HMap n) ((i1.HMap n) (C.mkH n z) + (i2.HMap n) (D.mkH n w)) = C.mkH n z
      rw [map_add, QChainMap.HMap_mkH, QChainMap.HMap_mkH, QChainMap.HMap_mkH, QChainMap.HMap_mkH]
      have h0 : (C.mkH n ⟨0, Submodule.zero_mem _⟩) = 0 := map_zero _
      change C.mkH n z + C.mkH n ⟨0, Submodule.zero_mem _⟩ = C.mkH n z
      rw [h0, add_zero]
    · change (p2.HMap n) ((i1.HMap n) (C.mkH n z) + (i2.HMap n) (D.mkH n w)) = D.mkH n w
      rw [map_add, QChainMap.HMap_mkH, QChainMap.HMap_mkH, QChainMap.HMap_mkH, QChainMap.HMap_mkH]
      have h0 : (D.mkH n ⟨0, Submodule.zero_mem _⟩) = 0 := map_zero _
      change D.mkH n ⟨0, Submodule.zero_mem _⟩ + D.mkH n w = D.mkH n w
      rw [h0, zero_add]
  · apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (C.prod D).mkH_surjective n x
    change (i1.HMap n) ((p1.HMap n) ((C.prod D).mkH n z)) +
      (i2.HMap n) ((p2.HMap n) ((C.prod D).mkH n z)) = (C.prod D).mkH n z
    rw [QChainMap.HMap_mkH, QChainMap.HMap_mkH, QChainMap.HMap_mkH, QChainMap.HMap_mkH, ← map_add]
    apply congr_arg ((C.prod D).mkH n)
    apply Subtype.ext
    change (z.val.1, (0 : D.obj n)) + ((0 : C.obj n), z.val.2) = z.val
    ext <;> simp
def mvMapI {X : Type} [TopologicalSpace X] (U V : Set X) :
    QChainMap (SingC (U ∩ V : Set X)) ((SingC U).prod (SingC V)) where
  f p :=
    ((SingC.map (⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), U))).f p).prod
      (-((SingC.map (⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), V))).f p))
  comm p := by
    apply LinearMap.ext; intro x
    let f1 : C(↥(U ∩ V), U) := ⟨fun y => ⟨y.1, y.2.1⟩, continuous_subtype_val.subtype_mk _⟩
    let f2 : C(↥(U ∩ V), V) := ⟨fun y => ⟨y.1, y.2.2⟩, continuous_subtype_val.subtype_mk _⟩
    have h1 : singD U p ((SingC.map f1).f (p + 1) x) = (SingC.map f1).f p (singD (U ∩ V : Set X) p x) :=
      LinearMap.congr_fun ((SingC.map f1).comm p) x
    have h2 : singD V p ((SingC.map f2).f (p + 1) x) = (SingC.map f2).f p (singD (U ∩ V : Set X) p x) :=
      LinearMap.congr_fun ((SingC.map f2).comm p) x
    apply Prod.ext
    · exact h1
    · change singD V p (-((SingC.map f2).f (p + 1) x)) = -((SingC.map f2).f p (singD (U ∩ V : Set X) p x))
      rw [map_neg, h2]
def mvMapP_raw {X : Type} [TopologicalSpace X] (U V : Set X) (p : ℕ) :
    SingObj U p × SingObj V p →ₗ[ℝ] SingObj X p :=
  ((SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))).f p).comp (LinearMap.fst ℝ _ _) +
  ((SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p).comp (LinearMap.snd ℝ _ _)
lemma mvMapP_raw_mem {X : Type} [TopologicalSpace X] (U V : Set X) (p : ℕ)
    (ab : SingObj U p × SingObj V p) :
    mvMapP_raw U V p ab ∈ singSubMod U V p := by
  apply Submodule.add_mem
  · rw [mem_singSubMod_iff]
    intro τ hτ
    have h1 := Finsupp.mapDomain_support hτ
    rcases Finset.mem_image.mp h1 with ⟨σ, _, rfl⟩
    left; rintro _ ⟨t, rfl⟩; exact (σ t).property
  · rw [mem_singSubMod_iff]
    intro τ hτ
    have h1 := Finsupp.mapDomain_support hτ
    rcases Finset.mem_image.mp h1 with ⟨σ, _, rfl⟩
    right; rintro _ ⟨t, rfl⟩; exact (σ t).property
def mvMapP {X : Type} [TopologicalSpace X] (U V : Set X) :
    QChainMap ((SingC U).prod (SingC V)) (SingSub X U V) where
  f p := (mvMapP_raw U V p).codRestrict (singSubMod U V p) (mvMapP_raw_mem U V p)
  comm p := by
    apply LinearMap.ext; rintro ⟨a, b⟩
    apply Subtype.ext
    let iU : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
    let iV : C(V, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have h1 : singD X p ((SingC.map iU).f (p + 1) a) = (SingC.map iU).f p (singD U p a) :=
      LinearMap.congr_fun ((SingC.map iU).comm p) a
    have h2 : singD X p ((SingC.map iV).f (p + 1) b) = (SingC.map iV).f p (singD V p b) :=
      LinearMap.congr_fun ((SingC.map iV).comm p) b
    change singD X p ((SingC.map iU).f (p + 1) a + (SingC.map iV).f (p + 1) b) =
      (SingC.map iU).f p (singD U p a) + (SingC.map iV).f p (singD V p b)
    rw [map_add, h1, h2]
lemma mvShortExact {X : Type} [TopologicalSpace X] (U V : Set X) :
    QShortExact (mvMapI U V) (mvMapP U V) := by
  have hinj_sub : ∀ {A : Set X} (p : ℕ),
      Function.Injective ((SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X))).f p) := by
    intro A p
    exact Finsupp.mapDomain_injective (fun σ₁ σ₂ h => by
      ext t; exact congr_arg (fun f : C(StdSimp p, X) => f t) h)
  constructor
  · intro p x y hxy
    have h1 := congr_arg Prod.fst hxy
    exact Finsupp.mapDomain_injective (fun σ₁ σ₂ h => by
      ext t; exact congr_arg (fun f : C(StdSimp p, U) => (f t).val) h) h1
  · intro p ⟨c, hc⟩
    rw [mem_singSubMod_iff] at hc
    let a : SingObj U p :=
      Finsupp.lsum ℝ (fun σ : C(StdSimp p, X) =>
        if h : Set.range σ ⊆ U then
          LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
            (Finsupp.single ⟨fun t => ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩ (1 : ℝ))
        else 0) c
    let b : SingObj V p :=
      Finsupp.lsum ℝ (fun σ : C(StdSimp p, X) =>
        if h : ¬ Set.range σ ⊆ U then
          if hV : Set.range σ ⊆ V then
            LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
              (Finsupp.single ⟨fun t => ⟨σ t, hV ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩ (1 : ℝ))
          else 0
        else 0) c
    refine ⟨(a, b), Subtype.ext ?_⟩
    change (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))).f p a +
        (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p b = c
    have hsum : c = ∑ σ ∈ c.support, c σ • Finsupp.single σ 1 := by
      ext σ; simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
    dsimp only [a, b]
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    rw [map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ hσ
    simp only [map_smul, Finsupp.lsum_single]
    by_cases hUσ : Set.range σ ⊆ U
    · simp only [dif_pos hUσ, dif_neg (not_not.mpr hUσ), LinearMap.smulRight_apply,
        LinearMap.id_apply, one_smul, LinearMap.zero_apply, map_zero, smul_zero, add_zero]
      rw [SingC.map_single]; rfl
    · have hVσ : Set.range σ ⊆ V := (hc σ hσ).resolve_left hUσ
      simp only [dif_neg hUσ, dif_pos hUσ, dif_pos hVσ, LinearMap.zero_apply, map_zero, smul_zero,
        zero_add, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
      rw [SingC.map_single]; rfl
  · intro p
    ext ⟨a, b⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨z, hz⟩
      rw [← hz]
      apply Subtype.ext
      change (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))).f p
          ((SingC.map (⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), U))).f p z) +
        (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p
          (-((SingC.map (⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), V))).f p z)) = 0
      rw [map_neg]
      have hc1 := congr_arg (fun φ : QChainMap (SingC (U ∩ V : Set X)) (SingC X) => φ.f p z)
        (SingC.map_comp (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))
          (⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), U)))
      have hc2 := congr_arg (fun φ : QChainMap (SingC (U ∩ V : Set X)) (SingC X) => φ.f p z)
        (SingC.map_comp (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))
          (⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), V)))
      dsimp only [QChainMap.comp, LinearMap.comp_apply] at hc1 hc2
      rw [← hc1, ← hc2]
      exact add_neg_cancel _
    · intro hab
      have heq : (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))).f p a =
          (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p (-b) := by
        have h0 : (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))).f p a +
            (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p b = 0 :=
          congr_arg Subtype.val hab
        rw [map_neg]
        exact eq_neg_of_add_eq_zero_left h0
      have haV : ∀ σ ∈ a.support, ∀ t : StdSimp p, (σ t).val ∈ V := by
        intro σ hσ t
        let σX : C(StdSimp p, X) := (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp σ
        have hmem : σX ∈ ((SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))).f p a).support := by
          rw [Finsupp.mem_support_iff]
          change Finsupp.mapDomain (fun τ => (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp τ) a σX ≠ 0
          rw [Finsupp.mapDomain_apply (fun τ₁ τ₂ h => by
            ext r; exact congr_arg (fun f : C(StdSimp p, X) => f r) h)]
          exact Finsupp.mem_support_iff.mp hσ
        rw [heq] at hmem
        rcases Finset.mem_image.mp (Finsupp.mapDomain_support hmem) with ⟨τ, _, hτ⟩
        have ht : (τ t).val = (σ t).val := congr_arg (fun f : C(StdSimp p, X) => f t) hτ
        rw [← ht]
        exact (τ t).property
      let z : SingObj (U ∩ V : Set X) p :=
        Finsupp.lsum ℝ (fun σ : C(StdSimp p, U) =>
          if h : ∀ t : StdSimp p, (σ t).val ∈ V then
            LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
              (Finsupp.single ⟨fun t => ⟨(σ t).val, (σ t).property, h t⟩,
                (continuous_subtype_val.comp σ.continuous).subtype_mk _⟩ (1 : ℝ))
          else 0) a
      have hz1 : (SingC.map (⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), U))).f p z = a := by
        have ha_eq : a = ∑ σ ∈ a.support, a σ • Finsupp.single σ 1 := by
          ext σ; simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
        dsimp only [z]
        conv_lhs => rw [ha_eq]
        conv_rhs => rw [ha_eq]
        rw [map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro σ hσ
        simp only [map_smul, Finsupp.lsum_single, dif_pos (haV σ hσ), LinearMap.smulRight_apply,
          LinearMap.id_apply, one_smul]
        rw [SingC.map_single]; rfl
      have hz2 : -((SingC.map (⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), V))).f p z) = b := by
        apply neg_injective
        rw [neg_neg]
        apply hinj_sub (A := V) p
        rw [← heq, ← hz1]
        have hc1 := congr_arg (fun φ : QChainMap (SingC (U ∩ V : Set X)) (SingC X) => φ.f p z)
          (SingC.map_comp (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))
            (⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), U)))
        have hc2 := congr_arg (fun φ : QChainMap (SingC (U ∩ V : Set X)) (SingC X) => φ.f p z)
          (SingC.map_comp (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))
            (⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(U ∩ V), V)))
        dsimp only [QChainMap.comp, LinearMap.comp_apply] at hc1 hc2
        rw [← hc1, ← hc2]
        rfl
      exact ⟨z, Prod.ext hz1 hz2⟩
lemma mayerVietoris_euler {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ) (N : ℕ)
    (hFU : ∀ k ≤ N, FiniteDimensional ℝ ((SingC U).H k))
    (hFV : ∀ k ≤ N, FiniteDimensional ℝ ((SingC V).H k))
    (hFI : ∀ k ≤ N, FiniteDimensional ℝ ((SingC (U ∩ V : Set X)).H k))
    (hX_top : Subsingleton ((SingC X).H (N + 1))) :
    (∀ k ≤ N, FiniteDimensional ℝ ((SingC X).H k)) ∧
    (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank ℝ ((SingC X).H k) : ℤ)) +
    (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank ℝ ((SingC (U ∩ V : Set X)).H k) : ℤ)) =
    (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank ℝ ((SingC U).H k) : ℤ)) +
    (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank ℝ ((SingC V).H k) : ℤ)) := by
  have hse := mvShortExact U V
  have hFProd : ∀ k ≤ N, FiniteDimensional ℝ (((SingC U).prod (SingC V)).H k) := fun k hk => by
    have := hFU k hk
    have := hFV k hk
    exact (QChain.H_prod (SingC U) (SingC V) k).symm.finiteDimensional
  have hFSub : ∀ k ≤ N, FiniteDimensional ℝ ((SingSub X U V).H k) := fun k hk => by
    cases k with
    | zero =>
      have := hFProd 0 hk
      exact Module.Finite.of_surjective ((mvMapP U V).HMap 0) hse.surj_at_C_zero
    | succ m =>
      have := hFProd (m + 1) hk
      have := hFI m (Nat.le_of_succ_le hk)
      exact finiteDimensional_of_exact ((mvMapP U V).HMap (m + 1)) (hse.delta m) (hse.exact_at_C m)
  have hFX : ∀ k ≤ N, FiniteDimensional ℝ ((SingC X).H k) := fun k hk => by
    have := hFSub k hk
    exact (SingSub.HEquiv hU hV hcov k).finiteDimensional
  have hSub_top : Subsingleton ((SingSub X U V).H (N + 1)) :=
    (SingSub.HEquiv hU hV hcov (N + 1)).toEquiv.subsingleton
  have heuler := hse.euler_add N hFI hFProd hFSub hSub_top
  refine ⟨hFX, ?_⟩
  have hEqSub : ∀ k, Module.finrank ℝ ((SingSub X U V).H k) = Module.finrank ℝ ((SingC X).H k) :=
    fun k => (SingSub.HEquiv hU hV hcov k).finrank_eq
  have hEqProd : ∀ k ≤ N, Module.finrank ℝ (((SingC U).prod (SingC V)).H k) =
      Module.finrank ℝ ((SingC U).H k) + Module.finrank ℝ ((SingC V).H k) := by
    intro k hk
    have := hFU k hk
    have := hFV k hk
    rw [(QChain.H_prod (SingC U) (SingC V) k).finrank_eq, Module.finrank_prod]
  have hsum_prod :
      (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank ℝ (((SingC U).prod (SingC V)).H k) : ℤ)) =
      (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank ℝ ((SingC U).H k) : ℤ)) +
      (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank ℝ ((SingC V).H k) : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [hEqProd k (Nat.lt_succ_iff.mp hk)]
    push_cast; ring
  have hsum_sub :
      (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank ℝ ((SingSub X U V).H k) : ℤ)) =
      (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank ℝ ((SingC X).H k) : ℤ)) := by
    apply Finset.sum_congr rfl
    intro k _; rw [hEqSub k]
  rw [hsum_prod, hsum_sub] at heuler
  linarith
lemma mayerVietoris_subsingleton {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ) {n : ℕ}
    (hHU : Subsingleton ((SingC U).H (n + 1)))
    (hHV : Subsingleton ((SingC V).H (n + 1)))
    (hHI : Subsingleton ((SingC (U ∩ V : Set X)).H n)) :
    Subsingleton ((SingC X).H (n + 1)) := by
  have hse := mvShortExact U V
  have hsub : Subsingleton ((SingSub X U V).H (n + 1)) := by
    refine ⟨fun x y => ?_⟩
    have hdx : hse.delta n (x - y) = 0 := Subsingleton.elim _ _
    have hmem : x - y ∈ LinearMap.ker (hse.delta n) := hdx
    rw [← hse.exact_at_C n] at hmem
    rcases hmem with ⟨w, hw⟩
    have hw0 : w = 0 := by
      haveI : Subsingleton (((SingC U).prod (SingC V)).H (n + 1)) :=
        (QChain.H_prod (SingC U) (SingC V) (n + 1)).toEquiv.subsingleton
      exact Subsingleton.elim w 0
    rw [hw0, map_zero] at hw
    exact sub_eq_zero.mp hw.symm
  exact (SingSub.HEquiv hU hV hcov (n + 1)).symm.toEquiv.subsingleton
def singModOn {X : Type} [TopologicalSpace X] (A : Set X) (p : ℕ) : Submodule ℝ (SingObj X p) :=
  LinearMap.range ((SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X))).f p)
lemma singD_mem_singModOn {X : Type} [TopologicalSpace X] (A : Set X) (p : ℕ)
    {c : SingObj X (p + 1)} (hc : c ∈ singModOn A (p + 1)) :
    singD X p c ∈ singModOn A p := by
  rcases hc with ⟨a, rfl⟩
  refine ⟨singD A p a, ?_⟩
  exact (LinearMap.congr_fun ((SingC.map ⟨Subtype.val, continuous_subtype_val⟩).comm p) a).symm
abbrev RelC (X : Type) [TopologicalSpace X] (A : Set X) : QChain where
  obj p := SingObj X p ⧸ singModOn A p
  d p := Submodule.mapQ (singModOn A (p + 1)) (singModOn A p) (singD X p)
    (fun _ hc => singD_mem_singModOn A p hc)
  d_comp_d p := by
    apply LinearMap.ext; intro q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    change Submodule.mkQ (singModOn A p) (singD X p (singD X (p + 1) x)) = 0
    have hdd := LinearMap.congr_fun (singD_comp_singD X p) x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdd
    rw [hdd, map_zero]
def RelC.mk (X : Type) [TopologicalSpace X] (A : Set X) :
    QChainMap (SingC X) (RelC X A) where
  f p := Submodule.mkQ (singModOn A p)
  comm _ := rfl
lemma RelC.shortExact (X : Type) [TopologicalSpace X] (A : Set X) :
    QShortExact (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X))) (RelC.mk X A) := by
  constructor
  · intro p
    exact Finsupp.mapDomain_injective (fun σ₁ σ₂ h => by
      ext t; exact congr_arg (fun f : C(StdSimp p, X) => f t) h)
  · intro p; exact Submodule.mkQ_surjective _
  · intro p; exact (Submodule.ker_mkQ _).symm
def RelC.map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) :
    QChainMap (RelC X A) (RelC Y B) where
  f p := Submodule.mapQ (singModOn A p) (singModOn B p) ((SingC.map f).f p) (by
    rintro _ ⟨a, rfl⟩
    let fA : C(A, B) := ⟨fun x => ⟨f x.1, hf x.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
    refine ⟨(SingC.map fA).f p a, ?_⟩
    have hc1 := congr_arg (fun φ : QChainMap (SingC A) (SingC Y) => φ.f p a)
      (SingC.map_comp f (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)))
    have hc2 := congr_arg (fun φ : QChainMap (SingC A) (SingC Y) => φ.f p a)
      (SingC.map_comp (⟨Subtype.val, continuous_subtype_val⟩ : C(B, Y)) fA)
    dsimp only [QChainMap.comp, LinearMap.comp_apply] at hc1 hc2
    rw [← hc1, ← hc2]
    rfl)
  comm p := by
    apply LinearMap.ext; intro q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    change Submodule.mkQ _ (singD Y p ((SingC.map f).f (p + 1) x)) =
      Submodule.mkQ _ ((SingC.map f).f p (singD X p x))
    have hc := LinearMap.congr_fun ((SingC.map f).comm p) x
    simp only [LinearMap.comp_apply] at hc
    rw [hc]
lemma excision_bijective {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ) (n : ℕ) :
    Function.Bijective
      ((RelC.map (A := {v : V | v.val ∈ U}) (B := U)
        ⟨Subtype.val, continuous_subtype_val⟩ (fun _ hv => hv)).HMap n) := by
  let A_V : Set V := {v : V | v.val ∈ U}
  let ιU : QChainMap (SingC U) (SingSub X U V) :=
    { f := fun p => ((SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))).f p).codRestrict
        (singSubMod U V p) (by
          intro a; rw [mem_singSubMod_iff]; intro τ hτ
          rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ) with ⟨σ, _, rfl⟩
          left; rintro _ ⟨t, rfl⟩; exact (σ t).property)
      comm := fun p => by
        apply LinearMap.ext; intro a; apply Subtype.ext
        exact LinearMap.congr_fun ((SingC.map ⟨Subtype.val, continuous_subtype_val⟩).comm p) a }
  let ιV : QChainMap (SingC V) (SingSub X U V) :=
    { f := fun p => ((SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p).codRestrict
        (singSubMod U V p) (by
          intro b; rw [mem_singSubMod_iff]; intro τ hτ
          rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ) with ⟨σ, _, rfl⟩
          right; rintro _ ⟨t, rfl⟩; exact (σ t).property)
      comm := fun p => by
        apply LinearMap.ext; intro b; apply Subtype.ext
        exact LinearMap.congr_fun ((SingC.map ⟨Subtype.val, continuous_subtype_val⟩).comm p) b }
  have hliftV : ∀ p (c : (SingSub X U V).obj p),
      ∃ b : SingObj V p, c.val - (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p b ∈
        singModOn U p := by
    intro p c
    obtain ⟨⟨a, b⟩, hab⟩ := (mvShortExact U V).surj p c
    refine ⟨b, a, ?_⟩
    have hval : (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))).f p a +
        (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p b = c.val :=
      congr_arg Subtype.val hab
    rw [← hval]; abel
  have huniqV : ∀ p (b₁ b₂ : SingObj V p),
      (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p (b₁ - b₂) ∈ singModOn U p →
      b₁ - b₂ ∈ singModOn A_V p := by
    intro p b₁ b₂ ⟨a, ha⟩
    have hbU : ∀ σ ∈ (b₁ - b₂).support, ∀ t : StdSimp p, (σ t).val ∈ U := by
      intro σ hσ t
      let σX : C(StdSimp p, X) := (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)).comp σ
      have hmem : σX ∈ ((SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p (b₁ - b₂)).support := by
        rw [Finsupp.mem_support_iff]
        change Finsupp.mapDomain (fun τ => (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)).comp τ) (b₁ - b₂) σX ≠ 0
        rw [Finsupp.mapDomain_apply (fun τ₁ τ₂ h => by
          ext r; exact congr_arg (fun f : C(StdSimp p, X) => f r) h)]
        exact Finsupp.mem_support_iff.mp hσ
      rw [← ha] at hmem
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hmem) with ⟨τ, _, hτ⟩
      have ht : (τ t).val = (σ t).val := congr_arg (fun f : C(StdSimp p, X) => f t) hτ
      rw [← ht]
      exact (τ t).property
    let z : SingObj A_V p :=
      Finsupp.lsum ℝ (fun σ : C(StdSimp p, V) =>
        if h : ∀ t : StdSimp p, (σ t).val ∈ U then
          LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
            (Finsupp.single ⟨fun t => ⟨σ t, h t⟩, σ.continuous.subtype_mk _⟩ (1 : ℝ))
        else 0) (b₁ - b₂)
    refine ⟨z, ?_⟩
    have hsum : b₁ - b₂ = ∑ σ ∈ (b₁ - b₂).support, (b₁ - b₂) σ • Finsupp.single σ 1 := by
      ext σ
      by_cases h : b₁ σ - b₂ σ = 0 <;> simp [h, Finsupp.single_apply]
    dsimp only [z]
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    simp only [map_smul, Finsupp.lsum_single, dif_pos (hbU σ hσ), LinearMap.smulRight_apply,
      LinearMap.id_apply, one_smul]
    rw [SingC.map_single]; rfl
  let pSubFun : ∀ p, (SingSub X U V).obj p →ₗ[ℝ] (RelC V A_V).obj p := fun p =>
    { toFun := fun c => (RelC.mk V A_V).f p (Classical.choose (hliftV p c))
      map_add' := fun c₁ c₂ => by
        let b₁ := Classical.choose (hliftV p c₁)
        let b₂ := Classical.choose (hliftV p c₂)
        let b₁₂ := Classical.choose (hliftV p (c₁ + c₂))
        have h1 : c₁.val - (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p b₁ ∈ singModOn U p :=
          Classical.choose_spec (hliftV p c₁)
        have h2 : c₂.val - (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p b₂ ∈ singModOn U p :=
          Classical.choose_spec (hliftV p c₂)
        have h12 : (c₁ + c₂).val - (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p b₁₂ ∈ singModOn U p :=
          Classical.choose_spec (hliftV p (c₁ + c₂))
        change Submodule.mkQ (singModOn A_V p) b₁₂ =
          Submodule.mkQ (singModOn A_V p) b₁ + Submodule.mkQ (singModOn A_V p) b₂
        rw [← map_add, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        apply huniqV p b₁₂ (b₁ + b₂)
        have hdiff : (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p (b₁₂ - (b₁ + b₂)) =
            (c₁.val - (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p b₁) +
            (c₂.val - (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p b₂) -
            ((c₁ + c₂).val - (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p b₁₂) := by
          have hc12 : (c₁ + c₂).val = c₁.val + c₂.val := rfl
          rw [map_sub, map_add, hc12]; abel
        rw [hdiff]
        exact Submodule.sub_mem _ (Submodule.add_mem _ h1 h2) h12
      map_smul' := fun r c => by
        let b := Classical.choose (hliftV p c)
        let br := Classical.choose (hliftV p (r • c))
        have h1 : c.val - (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p b ∈ singModOn U p :=
          Classical.choose_spec (hliftV p c)
        have hr : (r • c).val - (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p br ∈ singModOn U p :=
          Classical.choose_spec (hliftV p (r • c))
        change Submodule.mkQ (singModOn A_V p) br = r • Submodule.mkQ (singModOn A_V p) b
        rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        apply huniqV p br (r • b)
        have hdiff : (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p (br - r • b) =
            r • (c.val - (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p b) -
            ((r • c).val - (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p br) := by
          have hrc : (r • c).val = r • c.val := rfl
          rw [map_sub, map_smul, hrc, smul_sub]; abel
        rw [hdiff]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ r h1) hr }
  have hpSub_spec : ∀ p (c : (SingSub X U V).obj p) (b : SingObj V p),
      c.val - (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p b ∈ singModOn U p →
      pSubFun p c = (RelC.mk V A_V).f p b := by
    intro p c b hb
    let b₀ := Classical.choose (hliftV p c)
    have hb₀ : c.val - (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p b₀ ∈ singModOn U p :=
      Classical.choose_spec (hliftV p c)
    change Submodule.mkQ (singModOn A_V p) b₀ = Submodule.mkQ (singModOn A_V p) b
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    apply huniqV p b₀ b
    have hdiff : (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p (b₀ - b) =
        (c.val - (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p b) -
        (c.val - (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p b₀) := by
      rw [map_sub]; abel
    rw [hdiff]
    exact Submodule.sub_mem _ hb hb₀
  let pSub : QChainMap (SingSub X U V) (RelC V A_V) :=
    { f := pSubFun
      comm := fun p => by
        apply LinearMap.ext; intro c
        obtain ⟨b, hb⟩ := hliftV (p + 1) c
        simp only [LinearMap.comp_apply]
        rw [hpSub_spec (p + 1) c b hb]
        have hdb : ((SingSub X U V).d p c).val -
            (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p (singD V p b) ∈ singModOn U p := by
          have hcomm := LinearMap.congr_fun ((SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).comm p) b
          simp only [LinearMap.comp_apply] at hcomm
          change singD X p c.val - (SingC.map _).f p (singD V p b) ∈ singModOn U p
          rw [← hcomm, ← map_sub]
          exact singD_mem_singModOn U p hb
        rw [hpSub_spec p ((SingSub X U V).d p c) (singD V p b) hdb]
        rfl }
  have hseSub : QShortExact ιU pSub := by
    constructor
    · intro p a₁ a₂ ha
      have h1 : (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))).f p a₁ =
          (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))).f p a₂ := congr_arg Subtype.val ha
      exact Finsupp.mapDomain_injective (fun σ₁ σ₂ h => by
        ext t; exact congr_arg (fun f : C(StdSimp p, X) => f t) h) h1
    · intro p q
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective (singModOn A_V p) q
      refine ⟨ιV.f p b, ?_⟩
      exact hpSub_spec p (ιV.f p b) b (by
        change (SingC.map _).f p b - (SingC.map _).f p b ∈ singModOn U p
        rw [sub_self]; exact Submodule.zero_mem _)
    · intro p
      ext c
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨a, rfl⟩
        rw [hpSub_spec p (ιU.f p a) 0 (by simp [ιU]; exact ⟨a, rfl⟩), map_zero]
      · intro hc
        obtain ⟨b, hb⟩ := hliftV p c
        rw [hpSub_spec p c b hb] at hc
        change Submodule.mkQ (singModOn A_V p) b = 0 at hc
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc
        rcases hc with ⟨z, rfl⟩
        have hbU : (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))).f p
            ((SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A_V, V))).f p z) ∈ singModOn U p := by
          let fU : C(A_V, U) := ⟨fun x => ⟨x.1.1, x.2⟩,
            (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
          refine ⟨(SingC.map fU).f p z, ?_⟩
          have hc1 := congr_arg (fun φ : QChainMap (SingC A_V) (SingC X) => φ.f p z)
            (SingC.map_comp (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) fU)
          have hc2 := congr_arg (fun φ : QChainMap (SingC A_V) (SingC X) => φ.f p z)
            (SingC.map_comp (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))
              (⟨Subtype.val, continuous_subtype_val⟩ : C(A_V, V)))
          dsimp only [QChainMap.comp, LinearMap.comp_apply] at hc1 hc2
          rw [← hc1, ← hc2]; rfl
        have hcU : c.val ∈ singModOn U p := by
          have := Submodule.add_mem _ hb hbU
          simpa using this
        rcases hcU with ⟨a, ha⟩
        exact ⟨a, Subtype.ext ha⟩
  let γ : QChainMap (RelC V A_V) (RelC X U) :=
    RelC.map (A := A_V) (B := U) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ hv => hv)
  have hseX := RelC.shortExact X U
  have h1 : (SingSub.incl X U V).comp ιU =
      (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))).comp (QChainMap.id (SingC U)) := by
    apply QChainMap.ext; funext p; ext a; rfl
  have h2 : γ.comp pSub = (RelC.mk X U).comp (SingSub.incl X U V) := by
    apply QChainMap.ext; funext p; apply LinearMap.ext; intro c
    obtain ⟨b, hb⟩ := hliftV p c
    simp only [QChainMap.comp, LinearMap.comp_apply]
    rw [hpSub_spec p c b hb]
    change Submodule.mkQ (singModOn U p) ((SingC.map _).f p b) = Submodule.mkQ (singModOn U p) c.val
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [← neg_sub]
    exact Submodule.neg_mem _ hb
  have hinc_bij : ∀ k, Function.Bijective ((SingSub.incl X U V).HMap k) := by
    intro k
    have h := singSub_chainHomotopyEquiv hU hV hcov
    let ρ := Classical.choose h
    have hspec := Classical.choose_spec h
    have hl : (ρ.HMap k).comp ((SingSub.incl X U V).HMap k) = LinearMap.id := by
      rw [← QChainMap.HMap_comp, hspec.1, QChainMap.HMap_id]
    have hr : ((SingSub.incl X U V).HMap k).comp (ρ.HMap k) = LinearMap.id := by
      rw [← QChainMap.HMap_comp, hspec.2.some.HMap_eq k, QChainMap.HMap_id]
    exact ⟨Function.LeftInverse.injective (fun x => LinearMap.congr_fun hl x),
           Function.RightInverse.surjective (fun y => LinearMap.congr_fun hr y)⟩
  have hid_bij : ∀ k, Function.Bijective ((QChainMap.id (SingC U)).HMap k) := by
    intro k; rw [QChainMap.HMap_id]; exact Function.bijective_id
  cases n with
  | zero =>
    exact five_lemma
      (ιU.HMap 0) (pSub.HMap 0) (0 : (RelC V A_V).H 0 →ₗ[ℝ] PUnit) (0 : PUnit →ₗ[ℝ] PUnit)
      ((SingC.map _).HMap 0) ((RelC.mk X U).HMap 0) (0 : (RelC X U).H 0 →ₗ[ℝ] PUnit) (0 : PUnit →ₗ[ℝ] PUnit)
      ((QChainMap.id (SingC U)).HMap 0) ((SingSub.incl X U V).HMap 0) (γ.HMap 0)
      (LinearMap.id : PUnit →ₗ[ℝ] PUnit) (LinearMap.id : PUnit →ₗ[ℝ] PUnit)
      (hseSub.exact_at_B 0)
      (by rw [LinearMap.range_eq_top.mpr hseSub.surj_at_C_zero, LinearMap.ker_zero])
      (by rw [LinearMap.range_zero, LinearMap.ker_zero]; ext x; simp)
      (hseX.exact_at_B 0)
      (by rw [LinearMap.range_eq_top.mpr hseX.surj_at_C_zero, LinearMap.ker_zero])
      (by rw [LinearMap.range_zero, LinearMap.ker_zero]; ext x; simp)
      (by rw [← QChainMap.HMap_comp, h1, QChainMap.HMap_comp])
      (by rw [← QChainMap.HMap_comp, h2, QChainMap.HMap_comp])
      (by ext x) (by ext x)
      (hid_bij 0).2 (hinc_bij 0) Function.bijective_id Function.injective_id
  | succ m =>
    exact five_lemma
      (ιU.HMap (m + 1)) (pSub.HMap (m + 1)) (hseSub.delta m) (ιU.HMap m)
      ((SingC.map _).HMap (m + 1)) ((RelC.mk X U).HMap (m + 1)) (hseX.delta m) ((SingC.map _).HMap m)
      ((QChainMap.id (SingC U)).HMap (m + 1)) ((SingSub.incl X U V).HMap (m + 1)) (γ.HMap (m + 1))
      ((QChainMap.id (SingC U)).HMap m) ((SingSub.incl X U V).HMap m)
      (hseSub.exact_at_B (m + 1)) (hseSub.exact_at_C m) (hseSub.exact_at_A m)
      (hseX.exact_at_B (m + 1)) (hseX.exact_at_C m) (hseX.exact_at_A m)
      (by rw [← QChainMap.HMap_comp, h1, QChainMap.HMap_comp])
      (by rw [← QChainMap.HMap_comp, h2, QChainMap.HMap_comp])
      (hseSub.delta_natural hseX (QChainMap.id (SingC U)) (SingSub.incl X U V) γ h1 h2 m)
      (by rw [← QChainMap.HMap_comp, h1, QChainMap.HMap_comp])
      (hid_bij (m + 1)).2 (hinc_bij (m + 1)) (hid_bij m) (hinc_bij m).1
end SingularSubdivision
def bdryStd (p : ℕ) : Set (StdSimp p) :=
  {t | ∃ i : Fin (p + 1), t.val i = 0}
lemma bdryStd_zero_eq_empty : bdryStd 0 = ∅ := by
  ext t
  simp only [bdryStd, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
  intro i
  have hsum := t.property.2
  rw [Fin.sum_univ_one] at hsum
  rw [Fin.eq_zero i, hsum]
  exact one_ne_zero
def homotopyEquivPUnitOfContractible {X : Type} [TopologicalSpace X]
    (x₀ : X) (H : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀)) :
    ContinuousMap.HomotopyEquiv X PUnit.{1} where
  toFun := ContinuousMap.const X PUnit.unit
  invFun := ContinuousMap.const PUnit.{1} x₀
  left_inv := ⟨H.symm⟩
  right_inv := ⟨ContinuousMap.Homotopy.refl _⟩
lemma SingC.H_succ_subsingleton_of_contractible {X : Type} [TopologicalSpace X]
    (x₀ : X) (H : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀))
    (n : ℕ) : Subsingleton ((SingC X).H (n + 1)) := by
  have := SingC.H_succ_punit_subsingleton n
  exact (SingC.HEquivOfHomotopyEquiv (homotopyEquivPUnitOfContractible x₀ H) (n + 1)).toEquiv.subsingleton
def convexContractible {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hconv : Convex ℝ S) (x₀ : S) :
    ContinuousMap.Homotopy (ContinuousMap.id S) (ContinuousMap.const S x₀) where
  toFun := fun p => ⟨(1 - (p.1 : ℝ)) • p.2.val + (p.1 : ℝ) • x₀.val,
    hconv p.2.property x₀.property (sub_nonneg.mpr p.1.property.2) p.1.property.1 (by ring)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun p : unitInterval × S => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous (fun p : unitInterval × S => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub h1).smul h2).add (h1.smul continuous_const)
  map_zero_left x := by apply Subtype.ext; simp
  map_one_left x := by apply Subtype.ext; simp
lemma RelC.map_bijective_of_homotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B)
    (hX : ∀ k, Function.Bijective ((SingC.map f).HMap k))
    (hA : ∀ k, Function.Bijective ((SingC.map (⟨fun x => ⟨f x.1, hf x.2⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(A, B))).HMap k))
    (n : ℕ) :
    Function.Bijective ((RelC.map f hf).HMap n) := by
  let fA : C(A, B) := ⟨fun x => ⟨f x.1, hf x.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hseX := RelC.shortExact X A
  have hseY := RelC.shortExact Y B
  have h1 : (SingC.map f).comp (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X))) =
      (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, Y))).comp (SingC.map fA) := by
    rw [← SingC.map_comp, ← SingC.map_comp]; rfl
  have h2 : (RelC.map f hf).comp (RelC.mk X A) = (RelC.mk Y B).comp (SingC.map f) := by
    apply QChainMap.ext; funext p; apply LinearMap.ext; intro x; rfl
  cases n with
  | zero =>
    exact five_lemma
      ((SingC.map _).HMap 0) ((RelC.mk X A).HMap 0) (0 : (RelC X A).H 0 →ₗ[ℝ] PUnit) (0 : PUnit →ₗ[ℝ] PUnit)
      ((SingC.map _).HMap 0) ((RelC.mk Y B).HMap 0) (0 : (RelC Y B).H 0 →ₗ[ℝ] PUnit) (0 : PUnit →ₗ[ℝ] PUnit)
      ((SingC.map fA).HMap 0) ((SingC.map f).HMap 0) ((RelC.map f hf).HMap 0)
      (LinearMap.id : PUnit →ₗ[ℝ] PUnit) (LinearMap.id : PUnit →ₗ[ℝ] PUnit)
      (hseX.exact_at_B 0)
      (by rw [LinearMap.range_eq_top.mpr hseX.surj_at_C_zero, LinearMap.ker_zero])
      (by rw [LinearMap.range_zero, LinearMap.ker_zero]; ext x; simp)
      (hseY.exact_at_B 0)
      (by rw [LinearMap.range_eq_top.mpr hseY.surj_at_C_zero, LinearMap.ker_zero])
      (by rw [LinearMap.range_zero, LinearMap.ker_zero]; ext x; simp)
      (by rw [← QChainMap.HMap_comp, h1, QChainMap.HMap_comp])
      (by rw [← QChainMap.HMap_comp, h2, QChainMap.HMap_comp])
      (by ext x) (by ext x)
      (hA 0).2 (hX 0) Function.bijective_id Function.injective_id
  | succ m =>
    exact five_lemma
      ((SingC.map _).HMap (m + 1)) ((RelC.mk X A).HMap (m + 1)) (hseX.delta m) ((SingC.map _).HMap m)
      ((SingC.map _).HMap (m + 1)) ((RelC.mk Y B).HMap (m + 1)) (hseY.delta m) ((SingC.map _).HMap m)
      ((SingC.map fA).HMap (m + 1)) ((SingC.map f).HMap (m + 1)) ((RelC.map f hf).HMap (m + 1))
      ((SingC.map fA).HMap m) ((SingC.map f).HMap m)
      (hseX.exact_at_B (m + 1)) (hseX.exact_at_C m) (hseX.exact_at_A m)
      (hseY.exact_at_B (m + 1)) (hseY.exact_at_C m) (hseY.exact_at_A m)
      (by rw [← QChainMap.HMap_comp, h1, QChainMap.HMap_comp])
      (by rw [← QChainMap.HMap_comp, h2, QChainMap.HMap_comp])
      (hseX.delta_natural hseY (SingC.map fA) (SingC.map f) (RelC.map f hf) h1 h2 m)
      (by rw [← QChainMap.HMap_comp, h1, QChainMap.HMap_comp])
      (hA (m + 1)).2 (hX (m + 1)) (hA m) (hX m).1
lemma radialRetract_stdSimp (p : ℕ) :
    let b₀ : StdSimp p := stdSimplex.barycenter
    let U : Set (StdSimp p) := {t | t ≠ b₀}
    let A : Set U := {u | u.val ∈ bdryStd p}
    ∃ (r : C(U, A))
      (H : ContinuousMap.Homotopy (ContinuousMap.id U)
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(A, U)).comp r)),
      (∀ a : A, r a.val = a) ∧
      (∀ (s : unitInterval) (a : A), H (s, a.val) = a.val) := by
  intro b₀ U A
  by_cases hp : p = 0
  · subst hp
    have hUempty : IsEmpty U := ⟨fun ⟨t, ht⟩ => ht (Subsingleton.elim t b₀)⟩
    refine ⟨⟨fun u => (IsEmpty.false u).elim, continuous_of_discreteTopology⟩,
      ⟨⟨fun x => (IsEmpty.false x.2).elim, continuous_of_discreteTopology⟩,
        fun u => (IsEmpty.false u).elim, fun u => (IsEmpty.false u).elim⟩,
      fun a => (IsEmpty.false a.val).elim,
      fun _ a => (IsEmpty.false a.val).elim⟩
  ·
    let m : StdSimp p → ℝ := fun t =>
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (p + 1) => t.val j)
    have hm_cont : Continuous m := by
      have h : ∀ (s : Finset (Fin (p + 1))) (hs : s.Nonempty),
          Continuous (fun t : StdSimp p => s.inf' hs (fun j => t.val j)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
        | insert a s ha ih =>
          intro _
          by_cases hs : s.Nonempty
          · have heq : (fun t : StdSimp p => (insert a s).inf' (Finset.insert_nonempty a s) (fun j => t.val j)) =
                fun t : StdSimp p => min (t.val a) (s.inf' hs (fun j => t.val j)) := by
              funext t; exact Finset.inf'_insert hs _
            rw [heq]
            exact ((continuous_apply a).comp continuous_subtype_val).min (ih hs)
          · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
            have heq : (fun t : StdSimp p => (insert a s).inf' (Finset.insert_nonempty a s) (fun j => t.val j)) =
                fun t : StdSimp p => t.val a := by
              funext t; subst hs_empty; simp
            rw [heq]
            exact (continuous_apply a).comp continuous_subtype_val
      exact h Finset.univ Finset.univ_nonempty
    have hm_le : ∀ t j, m t ≤ t.val j := fun t j =>
      Finset.inf'_le (fun k => t.val k) (Finset.mem_univ j)
    have hm_nonneg : ∀ t, 0 ≤ m t := fun t => by
      rw [Finset.le_inf'_iff]; intro j _; exact t.property.1 j
    have hm_exists : ∀ t, ∃ j : Fin (p + 1), t.val j = m t := fun t => by
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k : Fin (p + 1) => t.val k)
      exact ⟨j, hj.symm⟩
    have hm_zero_iff : ∀ t, m t = 0 ↔ t ∈ bdryStd p := fun t => by
      constructor
      · intro h0
        obtain ⟨j, hj⟩ := hm_exists t
        exact ⟨j, hj.trans h0⟩
      · rintro ⟨j, hj⟩
        exact le_antisymm (hj ▸ hm_le t j) (hm_nonneg t)
    have hm_lt : ∀ t : StdSimp p, t ≠ b₀ → (p + 1 : ℝ) * m t < 1 := by
      intro t ht
      have hle : (p + 1 : ℝ) * m t ≤ 1 := by
        calc (p + 1 : ℝ) * m t = ∑ _j : Fin (p + 1), m t := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
          _ ≤ ∑ j : Fin (p + 1), t.val j := Finset.sum_le_sum fun j _ => hm_le t j
          _ = 1 := t.property.2
      refine lt_of_le_of_ne hle fun heq => ht ?_
      have hm_eq : m t = ((p + 1 : ℝ))⁻¹ := by
        have hpos : (p + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hpos] at heq ⊢; linarith
      have hall : ∀ j : Fin (p + 1), t.val j = m t := by
        by_contra hne
        push Not at hne
        obtain ⟨j₀, hj₀⟩ := hne
        have hstrict : m t < t.val j₀ := lt_of_le_of_ne (hm_le t j₀) hj₀.symm
        have hsum_gt : ∑ _j : Fin (p + 1), m t < ∑ j : Fin (p + 1), t.val j :=
          Finset.sum_lt_sum (fun j _ => hm_le t j) ⟨j₀, Finset.mem_univ j₀, hstrict⟩
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, t.property.2] at hsum_gt
        push_cast at hsum_gt; linarith
      apply Subtype.ext; funext j
      rw [hall j, hm_eq]
      simp [b₀, stdSimplex.barycenter]
    let Rfun : U → StdSimp p := fun u =>
      ⟨fun j => (u.val.val j - m u.val) / (1 - (p + 1 : ℝ) * m u.val),
        ⟨fun j => div_nonneg (sub_nonneg.mpr (hm_le u.val j)) (sub_nonneg.mpr (hm_lt u.val u.property).le),
         by
          have hden : 1 - (p + 1 : ℝ) * m u.val ≠ 0 := sub_ne_zero.mpr (hm_lt u.val u.property).ne'
          rw [← Finset.sum_div, Finset.sum_sub_distrib, u.val.property.2, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          exact div_self hden⟩⟩
    have hR_cont : Continuous Rfun := by
      refine Continuous.subtype_mk (continuous_pi fun j => Continuous.div ?_ ?_ ?_) _
      · exact ((continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)).sub
          (hm_cont.comp continuous_subtype_val)
      · exact continuous_const.sub (continuous_const.mul (hm_cont.comp continuous_subtype_val))
      · intro u; exact sub_ne_zero.mpr (hm_lt u.val u.property).ne'
    have hR_bdry : ∀ u : U, Rfun u ∈ bdryStd p := by
      intro u
      obtain ⟨j, hj⟩ := hm_exists u.val
      refine ⟨j, ?_⟩
      simp [Rfun, hj]
    have hR_ne_b0 : ∀ u : U, Rfun u ≠ b₀ := by
      intro u heq
      obtain ⟨j, hj⟩ := hR_bdry u
      rw [heq] at hj
      have hpos : (0 : ℝ) < ((p + 1 : ℝ))⁻¹ := by positivity
      simp [b₀, stdSimplex.barycenter] at hj
      linarith
    have hR_id : ∀ u : U, u.val ∈ bdryStd p → Rfun u = u.val := by
      intro u hu
      have hm0 := (hm_zero_iff u.val).mpr hu
      apply Subtype.ext; funext j
      simp [Rfun, hm0]
    let r : C(U, A) :=
      ⟨fun u => ⟨⟨Rfun u, hR_ne_b0 u⟩, hR_bdry u⟩,
        (hR_cont.subtype_mk _).subtype_mk _⟩
    have hH_ne : ∀ (s : unitInterval) (u : U),
        (⟨fun j => (1 - (s : ℝ)) * u.val.val j + (s : ℝ) * (Rfun u).val j,
          ⟨fun j => add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) (u.val.property.1 j))
              (mul_nonneg s.property.1 ((Rfun u).property.1 j)),
           by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                u.val.property.2, (Rfun u).property.2]; ring⟩⟩ : StdSimp p) ≠ b₀ := by
      intro s u heq
      obtain ⟨j, hj⟩ := hm_exists u.val
      have hden_pos : 0 < 1 - (p + 1 : ℝ) * m u.val := sub_pos.mpr (hm_lt u.val u.property)
      have hRj : (Rfun u).val j = 0 := by simp [Rfun, hj]
      have hval := congr_arg (fun t : StdSimp p => t.val j) heq
      simp only [hRj, mul_zero, add_zero, b₀, stdSimplex.barycenter, Fintype.card_fin] at hval
      have h1 : (1 - (s : ℝ)) * m u.val ≤ m u.val :=
        mul_le_of_le_one_left (hm_nonneg u.val) (by linarith [s.property.1])
      have h2 : (p + 1 : ℝ) * ((1 - (s : ℝ)) * m u.val) = 1 := by
        rw [← hj, hval]
        push_cast
        have hp' : (p + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hp']
      have h3 : (p + 1 : ℝ) * ((1 - (s : ℝ)) * m u.val) ≤ (p + 1 : ℝ) * m u.val :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith [hm_lt u.val u.property]
    refine ⟨r,
      { toFun := fun su =>
          ⟨⟨fun j => (1 - (su.1 : ℝ)) * su.2.val.val j + (su.1 : ℝ) * (Rfun su.2).val j,
            ⟨fun j => add_nonneg (mul_nonneg (sub_nonneg.mpr su.1.property.2) (su.2.val.property.1 j))
                (mul_nonneg su.1.property.1 ((Rfun su.2).property.1 j)),
             by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                  su.2.val.property.2, (Rfun su.2).property.2]; ring⟩⟩,
            hH_ne su.1 su.2⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
          have hs : Continuous (fun su : unitInterval × U => (su.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have hu : Continuous (fun su : unitInterval × U => su.2.val.val j) :=
            (continuous_apply j).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
          have hR : Continuous (fun su : unitInterval × U => (Rfun su.2).val j) :=
            (continuous_apply j).comp (continuous_subtype_val.comp (hR_cont.comp continuous_snd))
          exact ((continuous_const.sub hs).mul hu).add (hs.mul hR)
        map_zero_left := fun u => by apply Subtype.ext; apply Subtype.ext; funext j; simp
        map_one_left := fun u => by apply Subtype.ext; apply Subtype.ext; funext j; simp [r] },
      fun a => by apply Subtype.ext; apply Subtype.ext; exact hR_id a.val a.property,
      fun s a => by
        apply Subtype.ext; apply Subtype.ext; funext j
        change (1 - (s : ℝ)) * a.val.val.val j + (s : ℝ) * (Rfun a.val).val j = a.val.val.val j
        rw [hR_id a.val a.property]; ring⟩
lemma RelC.map_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z}
    (g : C(Y, Z)) (hg : Set.MapsTo g B C) (f : C(X, Y)) (hf : Set.MapsTo f A B) :
    RelC.map (g.comp f) (hg.comp hf) = (RelC.map g hg).comp (RelC.map f hf) := by
  apply QChainMap.ext; funext p; apply LinearMap.ext; intro q
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (singModOn A p) q
  change Submodule.mkQ (singModOn C p) ((SingC.map (g.comp f)).f p x) =
    Submodule.mkQ (singModOn C p) ((SingC.map g).f p ((SingC.map f).f p x))
  rw [SingC.map_comp]; rfl
lemma relH_map_bijective_of_attachSimp {X : Type} [TopologicalSpace X] [T2Space X]
    (p : ℕ) (L : Set X) (hL_closed : IsClosed L)
    (f : C(StdSimp p, X)) (hf_inj : Function.Injective f)
    (hinter : f '' bdryStd p = Set.range f ∩ L)
    (hcov : Set.range f ∪ L = Set.univ) (k : ℕ) :
    Function.Bijective
      ((RelC.map f (fun t ht => ((hinter ▸ Set.mem_image_of_mem f ht) : f t ∈ Set.range f ∩ L).2)).HMap k) := by
  have hf_maps : Set.MapsTo f (bdryStd p) L := fun t ht =>
    ((hinter ▸ Set.mem_image_of_mem f ht) : f t ∈ Set.range f ∩ L).2
  have hStd_comp : CompactSpace (StdSimp p) := by
    change CompactSpace (stdSimplex ℝ (Fin (p + 1)))
    exact isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (p + 1)))
  have hf_emb : Topology.IsClosedEmbedding f := f.continuous.isClosedEmbedding hf_inj
  have hrange_closed : IsClosed (Set.range f) := hf_emb.isClosed_range
  let eF_eqv : StdSimp p ≃ Set.range f := Equiv.ofInjective f hf_inj
  let eF : StdSimp p ≃ₜ Set.range f :=
    { toEquiv := eF_eqv
      continuous_toFun := f.continuous.subtype_mk _
      continuous_invFun := hf_emb.isEmbedding.continuous_iff.mpr (by
        have heq : f ∘ eF_eqv.invFun = Subtype.val := by
          funext x; exact congr_arg Subtype.val (eF_eqv.apply_symm_apply x)
        rw [heq]; exact continuous_subtype_val) }
  have heF_apply : ∀ t, (eF t).val = f t := fun _ => rfl
  have heF_symm_apply : ∀ x : Set.range f, f (eF.symm x) = x.val := fun x =>
    congr_arg Subtype.val (eF.apply_symm_apply x)
  let b₀ : StdSimp p := stdSimplex.barycenter
  let bX : X := f b₀
  let Up : Set (StdSimp p) := {t | t ≠ b₀}
  let Vp : Set (StdSimp p) := (bdryStd p)ᶜ
  let UX : Set X := {x | x ≠ bX}
  let VX : Set X := Lᶜ
  have hbdry_closed : IsClosed (bdryStd p) := by
    have : bdryStd p = ⋃ j : Fin (p + 1), {t : StdSimp p | t.val j = 0} := by ext t; simp [bdryStd]
    rw [this]
    exact isClosed_iUnion_of_finite fun j =>
      isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const
  have hUp_open : IsOpen Up := isOpen_ne
  have hVp_open : IsOpen Vp := hbdry_closed.isOpen_compl
  have hb0_not_bdry : b₀ ∉ bdryStd p := by
    rintro ⟨j, hj⟩
    simp [b₀, stdSimplex.barycenter] at hj
    have : (0 : ℝ) < (p + 1 : ℝ)⁻¹ := by positivity
    linarith
  have hcov_p : Up ∪ Vp = Set.univ := by
    ext t; simp only [Set.mem_union, Set.mem_univ, iff_true, Up, Vp, Set.mem_setOf_eq, Set.mem_compl_iff]
    by_cases h : t = b₀
    · right; rw [h]; exact hb0_not_bdry
    · left; exact h
  have hUX_open : IsOpen UX := isOpen_ne
  have hVX_open : IsOpen VX := hL_closed.isOpen_compl
  have hbX_not_L : bX ∉ L := by
    intro hbL
    have hmem : bX ∈ f '' bdryStd p := by rw [hinter]; exact ⟨Set.mem_range_self b₀, hbL⟩
    rcases hmem with ⟨t, ht, hft⟩
    exact hb0_not_bdry (hf_inj hft ▸ ht)
  have hcov_X : UX ∪ VX = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, UX, VX, Set.mem_setOf_eq, Set.mem_compl_iff]
    by_cases h : x = bX
    · right; rw [h]; exact hbX_not_L
    · left; exact h
  have hbdry_Up : Set.MapsTo (ContinuousMap.id (StdSimp p)) (bdryStd p) Up :=
    fun t ht heq => hb0_not_bdry (heq ▸ ht)
  have hL_UX : Set.MapsTo (ContinuousMap.id X) L UX :=
    fun x hx heq => hbX_not_L (heq ▸ hx)
  have hf_U : Set.MapsTo f Up UX := fun t ht heq => ht (hf_inj heq)
  obtain ⟨rp, Hp, hrp_id, hHp_fix⟩ := radialRetract_stdSimp p
  have h1_bij : Function.Bijective ((RelC.map (ContinuousMap.id (StdSimp p)) hbdry_Up).HMap k) := by
    apply RelC.map_bijective_of_homotopyEquiv
    · intro m; rw [SingC.map_id, QChainMap.HMap_id]; exact Function.bijective_id
    · intro m
      let eA : Homeomorph (bdryStd p) {u : Up | u.val ∈ bdryStd p} :=
        { toFun := fun t => ⟨⟨t.val, hbdry_Up t.property⟩, t.property⟩
          invFun := fun u => ⟨u.val.val, u.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
          continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
      let heq : ContinuousMap.HomotopyEquiv (bdryStd p) Up :=
        { toFun := ⟨fun t => ⟨t.val, hbdry_Up t.property⟩, continuous_subtype_val.subtype_mk _⟩
          invFun := (⟨eA.symm, eA.symm.continuous⟩ : C({u : Up | u.val ∈ bdryStd p}, bdryStd p)).comp rp
          left_inv := ⟨ContinuousMap.Homotopy.refl _ |> fun h => by
            convert h; apply ContinuousMap.ext; intro t; apply Subtype.ext
            exact (congr_arg (fun a => a.val.val) (hrp_id (eA t))).symm⟩
          right_inv := ⟨Hp.symm⟩ }
      exact (SingC.HEquivOfHomotopyEquiv heq m).bijective
  have h2_bij : Function.Bijective ((RelC.map (ContinuousMap.id X) hL_UX).HMap k) := by
    apply RelC.map_bijective_of_homotopyEquiv
    · intro m; rw [SingC.map_id, QChainMap.HMap_id]; exact Function.bijective_id
    · intro m
      let FU : Set UX := {u | u.val ∈ Set.range f}
      let LU : Set UX := {u | u.val ∈ L}
      have hFU_closed : IsClosed FU := hrange_closed.preimage continuous_subtype_val
      have hLU_closed : IsClosed LU := hL_closed.preimage continuous_subtype_val
      have hFU_LU_cov : FU ∪ LU = Set.univ := by
        ext u; simp only [Set.mem_union, Set.mem_univ, iff_true, FU, LU, Set.mem_setOf_eq]
        have := hcov ▸ Set.mem_univ u.val
        exact this
      have hsymm_ne : ∀ (u : UX) (hu : u ∈ FU), eF.symm ⟨u.val, hu⟩ ≠ b₀ := by
        intro u hu heq
        apply u.property
        have := congr_arg f heq
        rw [heF_symm_apply] at this
        exact this
      let HX_fun : unitInterval × UX → UX := fun su =>
        if hu : su.2 ∈ FU then
          let t' := Hp (su.1, ⟨eF.symm ⟨su.2.val, hu⟩, hsymm_ne su.2 hu⟩)
          ⟨f t'.val, hf_U t'.property⟩
        else su.2
      have hHX_on_LU : ∀ (s : unitInterval) (u : UX), u ∈ LU → HX_fun (s, u) = u := by
        intro s u huL
        dsimp only [HX_fun]
        split_ifs with huF
        · have hmem : u.val ∈ f '' bdryStd p := by rw [hinter]; exact ⟨huF, huL⟩
          rcases hmem with ⟨t, ht, hft⟩
          have hts : eF.symm ⟨u.val, huF⟩ = t := hf_inj (by rw [heF_symm_apply, hft])
          have hbd : (⟨eF.symm ⟨u.val, huF⟩, hsymm_ne u huF⟩ : Up).val ∈ bdryStd p := hts ▸ ht
          have hfix := hHp_fix s ⟨⟨eF.symm ⟨u.val, huF⟩, hsymm_ne u huF⟩, hbd⟩
          apply Subtype.ext
          change f (Hp (s, ⟨eF.symm ⟨u.val, huF⟩, hsymm_ne u huF⟩)).val = u.val
          rw [hfix]
          exact heF_symm_apply ⟨u.val, huF⟩
        · rfl
      have hHX_cont : Continuous HX_fun := by
        rw [← continuousOn_univ]
        have huniv : (Set.univ : Set (unitInterval × UX)) =
            ((Set.univ : Set unitInterval) ×ˢ FU) ∪ ((Set.univ : Set unitInterval) ×ˢ LU) := by
          ext ⟨s, u⟩; simp only [Set.mem_univ, Set.mem_union, Set.mem_prod, true_and, true_iff]
          have := hFU_LU_cov ▸ Set.mem_univ u
          exact this
        rw [huniv]
        apply ContinuousOn.union_of_isClosed
        ·
          have h1 : Continuous (fun p : (Set.univ : Set unitInterval) ×ˢ FU =>
              (⟨f (Hp (p.val.1, ⟨eF.symm ⟨p.val.2.val, p.property.2⟩,
                hsymm_ne p.val.2 p.property.2⟩)).val,
                hf_U (Hp (p.val.1, ⟨eF.symm ⟨p.val.2.val, p.property.2⟩,
                  hsymm_ne p.val.2 p.property.2⟩)).property⟩ : UX)) := by
            refine Continuous.subtype_mk (f.continuous.comp (continuous_subtype_val.comp (Hp.continuous.comp ?_))) _
            refine Continuous.prodMk (continuous_fst.comp continuous_subtype_val) ?_
            refine Continuous.subtype_mk (eF.symm.continuous.comp ?_) _
            exact (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _
          rw [continuousOn_iff_continuous_domRestrict]
          refine h1.congr fun p => ?_
          change _ = HX_fun p.val
          simp only [HX_fun, dif_pos p.property.2]
        ·
          rw [continuousOn_iff_continuous_restrict]
          refine (continuous_snd.comp continuous_subtype_val).congr fun p => ?_
          exact (hHX_on_LU p.val.1 p.val.2 p.property.2).symm
        · exact isClosed_univ.prod hFU_closed
        · exact isClosed_univ.prod hLU_closed
      have hHX_one_mem : ∀ u : UX, (HX_fun (1, u)).val ∈ L := by
        intro u
        dsimp only [HX_fun]
        split_ifs with huF
        · change f (Hp (1, ⟨eF.symm ⟨u.val, huF⟩, hsymm_ne u huF⟩)).val ∈ L
          rw [Hp.apply_one]
          exact hf_maps (rp ⟨eF.symm ⟨u.val, huF⟩, hsymm_ne u huF⟩).property
        · have := hFU_LU_cov ▸ Set.mem_univ u
          exact this.resolve_left huF
      let rX : C(UX, L) :=
        ⟨fun u => ⟨(HX_fun (1, u)).val, hHX_one_mem u⟩,
         (continuous_subtype_val.comp (hHX_cont.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
      let iL : C(L, UX) := ⟨fun x => ⟨x.val, hL_UX x.property⟩, continuous_subtype_val.subtype_mk _⟩
      let HX : ContinuousMap.Homotopy (ContinuousMap.id UX) (iL.comp rX) :=
        { toFun := HX_fun
          continuous_toFun := hHX_cont
          map_zero_left := fun u => by
            dsimp only [HX_fun]
            split_ifs with huF
            · apply Subtype.ext
              change f (Hp (0, ⟨eF.symm ⟨u.val, huF⟩, hsymm_ne u huF⟩)).val = u.val
              rw [Hp.apply_zero]
              exact heF_symm_apply ⟨u.val, huF⟩
            · rfl
          map_one_left := fun u => by apply Subtype.ext; rfl }
      let heq : ContinuousMap.HomotopyEquiv L UX :=
        { toFun := iL
          invFun := rX
          left_inv := ⟨ContinuousMap.Homotopy.refl _ |> fun h => by
            convert h; apply ContinuousMap.ext; intro x; apply Subtype.ext
            exact (congr_arg Subtype.val (hHX_on_LU 1 (iL x) x.property)).symm⟩
          right_inv := ⟨HX.symm⟩ }
      exact (SingC.HEquivOfHomotopyEquiv heq m).bijective
  have hf_Vp_VX : ∀ t : Vp, f t.val ∈ VX := fun t htL =>
    t.property (by
      have hmem : f t.val ∈ f '' bdryStd p := by rw [hinter]; exact ⟨Set.mem_range_self t.val, htL⟩
      rcases hmem with ⟨s, hs, hfs⟩
      exact hf_inj hfs ▸ hs)
  have hVX_sub_range : ∀ x : VX, x.val ∈ Set.range f := fun x =>
    (hcov ▸ Set.mem_univ x.val).resolve_right x.property
  let fV : C(Vp, VX) := ⟨fun t => ⟨f t.val, hf_Vp_VX t⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let gV : C(VX, Vp) :=
    ⟨fun x => ⟨eF.symm ⟨x.val, hVX_sub_range x⟩, fun hbd =>
      x.property (by
        have := hf_maps hbd
        rwa [heF_symm_apply] at this)⟩,
     (eF.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  have hfV_maps : Set.MapsTo fV {v : Vp | v.val ∈ Up} {v : VX | v.val ∈ UX} :=
    fun v hv => hf_U hv
  have hgV_maps : Set.MapsTo gV {v : VX | v.val ∈ UX} {v : Vp | v.val ∈ Up} := by
    intro x hx heq
    apply hx
    have h1 := congr_arg f heq
    dsimp only [gV, ContinuousMap.coe_mk] at h1
    rw [heF_symm_apply] at h1
    exact h1
  have h3_bij : Function.Bijective ((RelC.map fV hfV_maps).HMap k) := by
    have hgf : gV.comp fV = ContinuousMap.id Vp := by
      apply ContinuousMap.ext; intro t; apply Subtype.ext
      exact hf_inj (heF_symm_apply ⟨f t.val, Set.mem_range_self t.val⟩)
    have hfg : fV.comp gV = ContinuousMap.id VX := by
      apply ContinuousMap.ext; intro x; apply Subtype.ext
      exact heF_symm_apply ⟨x.val, hVX_sub_range x⟩
    have hl : ((RelC.map gV hgV_maps).HMap k).comp ((RelC.map fV hfV_maps).HMap k) = LinearMap.id := by
      rw [← QChainMap.HMap_comp, ← RelC.map_comp]
      have hid : RelC.map (gV.comp fV) (hgV_maps.comp hfV_maps) = QChainMap.id _ := by
        apply QChainMap.ext; funext q; apply LinearMap.ext; intro c
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ c
        change Submodule.mkQ _ ((SingC.map (gV.comp fV)).f q y) = Submodule.mkQ _ y
        rw [hgf, SingC.map_id]; rfl
      rw [hid, QChainMap.HMap_id]
    have hr : ((RelC.map fV hfV_maps).HMap k).comp ((RelC.map gV hgV_maps).HMap k) = LinearMap.id := by
      rw [← QChainMap.HMap_comp, ← RelC.map_comp]
      have hid : RelC.map (fV.comp gV) (hfV_maps.comp hgV_maps) = QChainMap.id _ := by
        apply QChainMap.ext; funext q; apply LinearMap.ext; intro c
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ c
        change Submodule.mkQ _ ((SingC.map (fV.comp gV)).f q y) = Submodule.mkQ _ y
        rw [hfg, SingC.map_id]; rfl
      rw [hid, QChainMap.HMap_id]
    exact ⟨Function.LeftInverse.injective (fun x => LinearMap.congr_fun hl x),
           Function.RightInverse.surjective (fun y => LinearMap.congr_fun hr y)⟩
  have hexc_p := excision_bijective hUp_open hVp_open hcov_p k
  have hexc_X := excision_bijective hUX_open hVX_open hcov_X k
  have hsq1 : ((RelC.map f hf_U).HMap k).comp
      ((RelC.map (A := {v : Vp | v.val ∈ Up}) (B := Up) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ hv => hv)).HMap k) =
      ((RelC.map (A := {v : VX | v.val ∈ UX}) (B := UX) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ hv => hv)).HMap k).comp
      ((RelC.map fV hfV_maps).HMap k) := by
    rw [← QChainMap.HMap_comp, ← QChainMap.HMap_comp]
    congr 1
    apply QChainMap.ext; funext q; apply LinearMap.ext; intro c
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ c
    change Submodule.mkQ (singModOn UX q) ((SingC.map f).f q ((SingC.map ⟨Subtype.val, continuous_subtype_val⟩).f q y)) =
      Submodule.mkQ (singModOn UX q) ((SingC.map ⟨Subtype.val, continuous_subtype_val⟩).f q ((SingC.map fV).f q y))
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply]
    have h1 : ((SingC.map f).comp (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(Vp, StdSimp p)))) =
        ((SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(VX, X))).comp (SingC.map fV)) := by
      rw [← SingC.map_comp, ← SingC.map_comp]; rfl
    exact congr_arg (Submodule.mkQ (singModOn UX q)) (congr_arg (fun φ : QChainMap (SingC Vp) (SingC X) => φ.f q y) h1)
  have hfU_bij : Function.Bijective ((RelC.map f hf_U).HMap k) := by
    have hcomp : Function.Bijective (((RelC.map f hf_U).HMap k).comp
        ((RelC.map (A := {v : Vp | v.val ∈ Up}) (B := Up) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ hv => hv)).HMap k)) := by
      rw [hsq1]; exact hexc_X.comp h3_bij
    refine ⟨fun x₁ x₂ hx => ?_, fun y => ?_⟩
    · obtain ⟨u₁, rfl⟩ := hexc_p.2 x₁
      obtain ⟨u₂, rfl⟩ := hexc_p.2 x₂
      exact congr_arg _ (hcomp.1 hx)
    · obtain ⟨u, hu⟩ := hcomp.2 y
      exact ⟨_, hu⟩
  have hsq2 : ((RelC.map (ContinuousMap.id X) hL_UX).HMap k).comp ((RelC.map f hf_maps).HMap k) =
      ((RelC.map f hf_U).HMap k).comp ((RelC.map (ContinuousMap.id (StdSimp p)) hbdry_Up).HMap k) := by
    rw [← QChainMap.HMap_comp, ← QChainMap.HMap_comp, ← RelC.map_comp, ← RelC.map_comp]
    congr 1
  have hcomp2 : Function.Bijective (((RelC.map (ContinuousMap.id X) hL_UX).HMap k).comp ((RelC.map f hf_maps).HMap k)) := by
    rw [hsq2]; exact hfU_bij.comp h1_bij
  exact ⟨fun x₁ x₂ hx => hcomp2.1 (by simp only [LinearMap.comp_apply, hx]),
         fun y => by
           obtain ⟨x, hx⟩ := hcomp2.2 (((RelC.map (ContinuousMap.id X) hL_UX).HMap k) y)
           exact ⟨x, h2_bij.1 hx⟩⟩
private lemma relH_stdSimp_stepB {Δ : Type} [TopologicalSpace Δ] (B : Set Δ) (Λ : Set B)
    (v₀ : B) (hv₀Λ : v₀ ∈ Λ)
    (hΔ_contr : ContinuousMap.Homotopy (ContinuousMap.id Δ) (ContinuousMap.const Δ v₀.1))
    (hΛ_contr : ContinuousMap.Homotopy (ContinuousMap.id Λ) (ContinuousMap.const Λ ⟨v₀, hv₀Λ⟩))
    (hΔ_Hsucc : ∀ k, Subsingleton ((SingC Δ).H (k + 1)))
    (hΛ_Hsucc : ∀ k, Subsingleton ((SingC Λ).H (k + 1))) :
    ∀ k : ℕ, Function.Bijective (((RelC.mk B Λ).HMap k).comp ((RelC.shortExact Δ B).delta k)) := by
  have hseΔB := RelC.shortExact Δ B
  have hseBΛ := RelC.shortExact B Λ
  intro k
  let iBΔ : C(B, Δ) := ⟨Subtype.val, continuous_subtype_val⟩
  let iΛB : C(Λ, B) := ⟨Subtype.val, continuous_subtype_val⟩
  let eΛΔ : ContinuousMap.HomotopyEquiv Λ Δ :=
    { toFun := iBΔ.comp iΛB
      invFun := ContinuousMap.const Δ ⟨v₀, hv₀Λ⟩
      left_inv := ⟨hΛ_contr.symm⟩
      right_inv := ⟨hΔ_contr.symm⟩ }
  have heΛΔ_bij : ∀ m, Function.Bijective (((SingC.map iBΔ).HMap m).comp ((SingC.map iΛB).HMap m)) := by
    intro m
    rw [← QChainMap.HMap_comp, ← SingC.map_comp]
    exact (SingC.HEquivOfHomotopyEquiv eΛΔ m).bijective
  cases k with
  | zero =>
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      simp only [LinearMap.comp_apply] at hx
      have hmem : hseΔB.delta 0 x ∈ LinearMap.range ((SingC.map iΛB).HMap 0) := by
        rw [hseBΛ.exact_at_B 0]; exact hx
      rcases hmem with ⟨u, hu⟩
      have h0 : ((SingC.map iBΔ).HMap 0) (((SingC.map iΛB).HMap 0) u) = 0 := by
        rw [hu]
        have : hseΔB.delta 0 x ∈ LinearMap.ker ((SingC.map iBΔ).HMap 0) := by
          rw [← hseΔB.exact_at_A 0]; exact ⟨x, rfl⟩
        exact this
      have hu0 : u = 0 := (heΛΔ_bij 0).1 (by rw [LinearMap.comp_apply, h0, map_zero])
      rw [hu0, map_zero] at hu
      have hxker : x ∈ LinearMap.ker (hseΔB.delta 0) := hu.symm
      rw [← hseΔB.exact_at_C 0] at hxker
      rcases hxker with ⟨w, rfl⟩
      haveI := hΔ_Hsucc 0
      rw [Subsingleton.elim w 0, map_zero]
    · intro y
      obtain ⟨b, rfl⟩ := hseBΛ.surj_at_C_zero y
      obtain ⟨u, hu⟩ := (heΛΔ_bij 0).2 ((SingC.map iBΔ).HMap 0 b)
      have hker : b - ((SingC.map iΛB).HMap 0) u ∈ LinearMap.ker ((SingC.map iBΔ).HMap 0) := by
        rw [LinearMap.mem_ker, map_sub]
        simp only [LinearMap.comp_apply] at hu
        rw [hu, sub_self]
      rw [← hseΔB.exact_at_A 0] at hker
      rcases hker with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      simp only [LinearMap.comp_apply, hx, map_sub]
      have h0 : ((RelC.mk B Λ).HMap 0) (((SingC.map iΛB).HMap 0) u) = 0 := by
        have : ((SingC.map iΛB).HMap 0) u ∈ LinearMap.ker ((RelC.mk B Λ).HMap 0) := by
          rw [← hseBΛ.exact_at_B 0]; exact ⟨u, rfl⟩
        exact this
      rw [h0, sub_zero]
  | succ m =>
    have hδ_bij : Function.Bijective (hseΔB.delta (m + 1)) := by
      haveI := hΔ_Hsucc m
      haveI := hΔ_Hsucc (m + 1)
      constructor
      · rw [injective_iff_map_eq_zero]
        intro x hx
        have hmem : x ∈ LinearMap.ker (hseΔB.delta (m + 1)) := hx
        rw [← hseΔB.exact_at_C (m + 1)] at hmem
        rcases hmem with ⟨w, rfl⟩
        rw [Subsingleton.elim w 0, map_zero]
      · intro b
        have hmem : b ∈ LinearMap.ker ((SingC.map iBΔ).HMap (m + 1)) := Subsingleton.elim _ _
        rw [← hseΔB.exact_at_A (m + 1)] at hmem
        exact hmem
    have hmk_bij : Function.Bijective ((RelC.mk B Λ).HMap (m + 1)) := by
      haveI := hΛ_Hsucc m
      constructor
      · rw [injective_iff_map_eq_zero]
        intro b hb
        have hmem : b ∈ LinearMap.ker ((RelC.mk B Λ).HMap (m + 1)) := hb
        rw [← hseBΛ.exact_at_B (m + 1)] at hmem
        rcases hmem with ⟨u, rfl⟩
        rw [Subsingleton.elim u 0, map_zero]
      · intro y
        have hdy0 : hseBΛ.delta m y = 0 := by
          cases m with
          | zero =>
            have hker : hseBΛ.delta 0 y ∈ LinearMap.ker ((SingC.map iΛB).HMap 0) := by
              rw [← hseBΛ.exact_at_A 0]; exact ⟨y, rfl⟩
            rw [LinearMap.mem_ker] at hker
            exact (heΛΔ_bij 0).1 (by simp only [LinearMap.comp_apply, hker, map_zero])
          | succ m' =>
            haveI := hΛ_Hsucc m'
            exact Subsingleton.elim _ _
        have hmem : y ∈ LinearMap.ker (hseBΛ.delta m) := hdy0
        rw [← hseBΛ.exact_at_C m] at hmem
        exact hmem
    exact hmk_bij.comp hδ_bij
theorem relH_stdSimp (p : ℕ) :
    (∀ i ≠ p, Subsingleton ((RelC (StdSimp p) (bdryStd p)).H i)) ∧
    ∃ e : (RelC (StdSimp p) (bdryStd p)).H p ≃ₗ[ℝ] ℝ,
      e ((RelC (StdSimp p) (bdryStd p)).mkH p
        ⟨(RelC.mk (StdSimp p) (bdryStd p)).f p (Finsupp.single (ContinuousMap.id (StdSimp p)) 1),
         by
           cases p with
           | zero => trivial
           | succ m =>
             change Submodule.mkQ (singModOn (bdryStd (m + 1)) m)
               (singD (StdSimp (m + 1)) m (Finsupp.single (ContinuousMap.id (StdSimp (m + 1))) 1)) = 0
             rw [singD_single, map_sum]
             apply Finset.sum_eq_zero
             intro i _
             rw [map_smul, Submodule.mkQ_apply]
             have h0 : Submodule.Quotient.mk (p := singModOn (bdryStd (m + 1)) m)
                 (Finsupp.single ((ContinuousMap.id (StdSimp (m + 1))).comp (faceMap i)) 1) = 0 := by
               rw [Submodule.Quotient.mk_eq_zero]
               let fBi : C(StdSimp m, bdryStd (m + 1)) :=
                 ⟨fun t => ⟨faceMap i t, ⟨i, faceMap_apply_self i t⟩⟩, (faceMap i).continuous.subtype_mk _⟩
               exact ⟨Finsupp.single fBi 1, by rw [SingC.map_single]; rfl⟩
             rw [h0, smul_zero]⟩) = 1 := by
  induction p with
  | zero =>
    have hmod_bot : ∀ q, singModOn (bdryStd 0) q = ⊥ := by
      intro q
      rw [bdryStd_zero_eq_empty, Submodule.eq_bot_iff]
      rintro _ ⟨a, rfl⟩
      have hempty : IsEmpty (C(StdSimp q, (∅ : Set (StdSimp 0)))) :=
        ⟨fun σ => (σ (Classical.arbitrary _)).property⟩
      have : Subsingleton (SingObj (∅ : Set (StdSimp 0)) q) := Finsupp.uniqueOfLeft.instSubsingleton
      rw [Subsingleton.elim a 0, map_zero]
    have hmk_bij : ∀ q, Function.Bijective ((RelC.mk (StdSimp 0) (bdryStd 0)).HMap q) := by
      intro q
      have hse := RelC.shortExact (StdSimp 0) (bdryStd 0)
      have h0 : ∀ k, Subsingleton ((SingC (bdryStd 0)).H k) := fun k => by
        have : IsEmpty (bdryStd 0) := ⟨fun x => by rw [bdryStd_zero_eq_empty] at x; exact x.2⟩
        exact SingC.H_empty_subsingleton k
      constructor
      · rw [injective_iff_map_eq_zero]
        intro x hx
        have hmem : x ∈ LinearMap.range ((SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(bdryStd 0, StdSimp 0))).HMap q) := by
          rw [hse.exact_at_B q]; exact hx
        rcases hmem with ⟨y, rfl⟩
        have := h0 q
        rw [Subsingleton.elim y 0, map_zero]
      · cases q with
        | zero => exact hse.surj_at_C_zero
        | succ m =>
          intro y
          have := h0 m
          have hmem : y ∈ LinearMap.ker (hse.delta m) := Subsingleton.elim _ _
          rw [← hse.exact_at_C m] at hmem
          exact hmem
    have hstd0_sub : Subsingleton (StdSimp 0) := ⟨fun a b => by
      apply Subtype.ext; funext i
      have ha := a.property.2; have hb := b.property.2
      rw [Fin.sum_univ_one] at ha hb
      rw [Fin.eq_zero i, ha, hb]⟩
    let e0 : ContinuousMap.HomotopyEquiv (StdSimp 0) PUnit.{1} :=
      { toFun := ContinuousMap.const _ PUnit.unit
        invFun := ContinuousMap.const _ (Classical.arbitrary (StdSimp 0))
        left_inv := ⟨ContinuousMap.Homotopy.refl _ |> fun h => by
          convert h; apply ContinuousMap.ext; intro t; exact Subsingleton.elim _ _⟩
        right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }
    let hstd0_iso : ∀ q, (SingC (StdSimp 0)).H q ≃ₗ[ℝ] (SingC PUnit.{1}).H q :=
      SingC.HEquivOfHomotopyEquiv e0
    constructor
    · intro i hi
      cases i with
      | zero => exact (hi rfl).elim
      | succ m =>
        have := SingC.H_succ_punit_subsingleton m
        have : Subsingleton ((SingC (StdSimp 0)).H (m + 1)) :=
          (hstd0_iso (m + 1)).toEquiv.subsingleton
        exact (LinearEquiv.ofBijective _ (hmk_bij (m + 1))).symm.toEquiv.subsingleton
    · let eRel : (RelC (StdSimp 0) (bdryStd 0)).H 0 ≃ₗ[ℝ] ℝ :=
        (LinearEquiv.ofBijective _ (hmk_bij 0)).symm.trans
          ((hstd0_iso 0).trans SingC.H_zero_punit)
      refine ⟨eRel, ?_⟩
      let cyc0 : (SingC (StdSimp 0)).cycles 0 :=
        ⟨Finsupp.single (ContinuousMap.id (StdSimp 0)) 1, Submodule.mem_top⟩
      have harg : (RelC (StdSimp 0) (bdryStd 0)).mkH 0
          ⟨(RelC.mk (StdSimp 0) (bdryStd 0)).f 0 (Finsupp.single (ContinuousMap.id (StdSimp 0)) 1), _⟩ =
          (LinearEquiv.ofBijective _ (hmk_bij 0)) ((SingC (StdSimp 0)).mkH 0 cyc0) := rfl
      change SingC.H_zero_punit ((hstd0_iso 0) ((LinearEquiv.ofBijective _ (hmk_bij 0)).symm _)) = 1
      rw [harg, LinearEquiv.symm_apply_apply]
      have hmap0 : (hstd0_iso 0) ((SingC (StdSimp 0)).mkH 0 cyc0) =
          (SingC PUnit.{1}).mkH 0 ⟨Finsupp.single (ContinuousMap.const (StdSimp 0) PUnit.unit) 1, Submodule.mem_top⟩ := by
        dsimp only [hstd0_iso, SingC.HEquivOfHomotopyEquiv]
        change (SingC PUnit.{1}).mkH 0 _ = _
        congr 1; apply Subtype.ext
        change (SingC.map e0.toFun).f 0 (Finsupp.single (ContinuousMap.id (StdSimp 0)) 1) = _
        rw [SingC.map_single]; congr 1
      rw [hmap0]
      change (Finsupp.single (ContinuousMap.const (StdSimp 0) PUnit.unit) (1 : ℝ))
        (ContinuousMap.const (StdSimp 0) PUnit.unit) = 1
      simp
  | succ p ih =>
    let Δ := StdSimp (p + 1)
    let B := bdryStd (p + 1)
    let Λ : Set B := {x | ∃ j : Fin (p + 1), x.val.val j.succ = 0}
    let F₀ : Set B := {x | x.val.val 0 = 0}
    let bF : B := ⟨faceMap 0 stdSimplex.barycenter, ⟨0, faceMap_apply_self 0 _⟩⟩
    have hΔ_contr : ContinuousMap.Homotopy (ContinuousMap.id Δ)
        (ContinuousMap.const Δ (stdSimplex.vertex 0)) :=
      convexContractible (convex_stdSimplex ℝ (Fin (p + 2))) (stdSimplex.vertex 0)
    let v₀ : B := ⟨stdSimplex.vertex 0, ⟨Fin.last (p + 1), by simp⟩⟩
    have hv₀Λ : v₀ ∈ Λ := ⟨0, by simp [v₀]⟩
    have hΛ_contr : ContinuousMap.Homotopy (ContinuousMap.id Λ)
        (ContinuousMap.const Λ ⟨v₀, hv₀Λ⟩) := by
      refine
        { toFun := fun sx =>
            ⟨⟨⟨(1 - (sx.1 : ℝ)) • sx.2.val.val.val + (sx.1 : ℝ) • v₀.val.val,
              convex_stdSimplex ℝ (Fin (p + 2)) sx.2.val.val.property v₀.val.property
                (sub_nonneg.mpr sx.1.property.2) sx.1.property.1 (by ring)⟩,
              by
                obtain ⟨j, hj⟩ := sx.2.property
                refine ⟨j.succ, ?_⟩
                simp [hj, v₀]⟩,
             by
               obtain ⟨j, hj⟩ := sx.2.property
               refine ⟨j, ?_⟩
               simp [hj, v₀]⟩
          continuous_toFun := by
            refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
            have hs : Continuous (fun sx : unitInterval × Λ => (sx.1 : ℝ)) :=
              continuous_subtype_val.comp continuous_fst
            have hx : Continuous (fun sx : unitInterval × Λ => sx.2.val.val.val) :=
              continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
            exact ((continuous_const.sub hs).smul hx).add (hs.smul continuous_const)
          map_zero_left := fun x => by apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; simp
          map_one_left := fun x => by apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; simp }
    have hΔ_Hsucc : ∀ k, Subsingleton ((SingC Δ).H (k + 1)) :=
      SingC.H_succ_subsingleton_of_contractible (stdSimplex.vertex 0) hΔ_contr
    have hΛ_Hsucc : ∀ k, Subsingleton ((SingC Λ).H (k + 1)) :=
      SingC.H_succ_subsingleton_of_contractible ⟨v₀, hv₀Λ⟩ hΛ_contr
    have hseΔB := RelC.shortExact Δ B
    have hseBΛ := RelC.shortExact B Λ
    have hH0_ΔB : Subsingleton ((RelC Δ B).H 0) := by
      have hsurj : Function.Surjective ((SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, Δ))).HMap 0) := by
        let fΛΔ : C(Λ, Δ) := ⟨fun x => x.1.1, continuous_subtype_val.comp continuous_subtype_val⟩
        let fΔΛ : C(Δ, Λ) := ContinuousMap.const Δ ⟨v₀, hv₀Λ⟩
        have hcomp_htpy : ContinuousMap.Homotopy (fΛΔ.comp fΔΛ) (ContinuousMap.id Δ) := hΔ_contr.symm
        intro y
        refine ⟨(SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(Λ, B))).HMap 0 ((SingC.map fΔΛ).HMap 0 y), ?_⟩
        have hcomp : ((SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, Δ))).HMap 0)
            (((SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(Λ, B))).HMap 0) ((SingC.map fΔΛ).HMap 0 y)) =
            ((SingC.map (fΛΔ.comp fΔΛ)).HMap 0) y := by
          rw [SingC.map_comp, QChainMap.HMap_comp, LinearMap.comp_apply]
          have h1 : fΛΔ = (⟨Subtype.val, continuous_subtype_val⟩ : C(B, Δ)).comp
              (⟨Subtype.val, continuous_subtype_val⟩ : C(Λ, B)) := rfl
          rw [h1, SingC.map_comp, QChainMap.HMap_comp, LinearMap.comp_apply]
        rw [hcomp, SingC.HMap_eq_of_homotopy hcomp_htpy 0, SingC.map_id, QChainMap.HMap_id, LinearMap.id_apply]
      refine ⟨fun x y => ?_⟩
      obtain ⟨u, rfl⟩ := hseΔB.surj_at_C_zero x
      obtain ⟨v, rfl⟩ := hseΔB.surj_at_C_zero y
      obtain ⟨a, ha⟩ := hsurj (u - v)
      have hker : u - v ∈ LinearMap.ker ((RelC.mk Δ B).HMap 0) := by
        rw [← hseΔB.exact_at_B 0]; exact ⟨a, ha⟩
      rw [LinearMap.mem_ker, map_sub] at hker
      exact sub_eq_zero.mp hker
    have hcomp_bij : ∀ k : ℕ, Function.Bijective (((RelC.mk B Λ).HMap k).comp (hseΔB.delta k)) :=
      relH_stdSimp_stepB B Λ v₀ hv₀Λ hΔ_contr hΛ_contr hΔ_Hsucc hΛ_Hsucc
    let f0B : C(StdSimp p, B) :=
      ⟨fun t => ⟨faceMap 0 t, ⟨0, faceMap_apply_self 0 t⟩⟩, (faceMap 0).continuous.subtype_mk _⟩
    have hf0B_maps : Set.MapsTo f0B (bdryStd p) Λ := by
      rintro t ⟨j, hj⟩
      refine ⟨j, ?_⟩
      change (faceMap 0 t).val j.succ = 0
      simpa [Fin.succAbove_zero] using (faceMap_apply_succAbove 0 t j).trans hj
    have hf0B_inj : Function.Injective f0B := by
      intro t₁ t₂ h
      apply Subtype.ext; funext j
      have h1 := congr_arg (fun x : B => x.val.val j.succ) h
      simp only [f0B, ContinuousMap.coe_mk] at h1
      have hs : j.succ = (0 : Fin (p + 2)).succAbove j := by simp [Fin.succAbove_zero]
      rw [hs, faceMap_apply_succAbove, faceMap_apply_succAbove] at h1
      exact h1
    have hf0B_range : Set.range f0B = F₀ := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩; exact faceMap_apply_self 0 t
      · intro hx
        refine ⟨⟨fun j => x.val.val j.succ,
          ⟨fun j => x.val.property.1 j.succ, by
            have hsum := x.val.property.2
            rw [Fin.sum_univ_succ, hx, zero_add] at hsum; exact hsum⟩⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext; funext i
        cases i using Fin.cases with
        | zero => exact (faceMap_apply_self 0 _).trans hx.symm
        | succ j =>
          change (faceMap 0 _).val ((0 : Fin (p + 2)).succAbove j) = _
          rw [faceMap_apply_succAbove]
    have hΛ_closed : IsClosed Λ := by
      have : Λ = ⋃ j : Fin (p + 1), {x : B | x.val.val j.succ = 0} := by ext x; simp [Λ]
      rw [this]
      exact isClosed_iUnion_of_finite fun j =>
        isClosed_eq ((continuous_apply j.succ).comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
    have hf0B_inter : f0B '' bdryStd p = Set.range f0B ∩ Λ := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨Set.mem_range_self t, hf0B_maps ht⟩
      · rintro ⟨⟨t, rfl⟩, ⟨j, hj⟩⟩
        refine ⟨t, ⟨j, ?_⟩, rfl⟩
        have hs : j.succ = (0 : Fin (p + 2)).succAbove j := by simp [Fin.succAbove_zero]
        change (faceMap 0 t).val j.succ = 0 at hj
        rwa [hs, faceMap_apply_succAbove] at hj
    have hf0B_cov : Set.range f0B ∪ Λ = Set.univ := by
      rw [hf0B_range]
      ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, F₀, Λ, Set.mem_setOf_eq]
      obtain ⟨i, hi⟩ := x.property
      cases i using Fin.cases with
      | zero => left; exact hi
      | succ j => right; exact ⟨j, hi⟩
    have hf0B_bij : ∀ k, Function.Bijective ((RelC.map f0B hf0B_maps).HMap k) :=
      relH_map_bijective_of_attachSimp p Λ hΛ_closed f0B hf0B_inj hf0B_inter hf0B_cov
    rcases ih with ⟨ih_vanish, e_p, he_p⟩
    constructor
    · intro i hi
      cases i with
      | zero => exact hH0_ΔB
      | succ k =>
        have hkp : k ≠ p := fun h => hi (congr_arg Nat.succ h)
        have h1 : Subsingleton ((RelC (StdSimp p) (bdryStd p)).H k) := ih_vanish k hkp
        have h2 : Subsingleton ((RelC B Λ).H k) :=
          (LinearEquiv.ofBijective _ (hf0B_bij k)).symm.toEquiv.subsingleton
        exact (LinearEquiv.ofBijective _ (hcomp_bij k)).toEquiv.subsingleton
    · let e_succ : (RelC Δ B).H (p + 1) ≃ₗ[ℝ] ℝ :=
        (LinearEquiv.ofBijective _ (hcomp_bij p)).trans
          ((LinearEquiv.ofBijective _ (hf0B_bij p)).symm.trans e_p)
      refine ⟨e_succ, ?_⟩
      let fBi : Fin (p + 2) → C(StdSimp p, B) := fun i =>
        ⟨fun t => ⟨faceMap i t, ⟨i, faceMap_apply_self i t⟩⟩, (faceMap i).continuous.subtype_mk _⟩
      let a_bdry : SingObj B p := ∑ i : Fin (p + 2), (-1 : ℝ) ^ i.val • Finsupp.single (fBi i) 1
      have ha_eq : (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, Δ))).f p a_bdry =
          singD Δ p (Finsupp.single (ContinuousMap.id Δ) 1) := by
        dsimp only [a_bdry]
        rw [map_sum, singD_single]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, SingC.map_single]
        rfl
      have ha_cyc : a_bdry ∈ (SingC B).cycles p := hseΔB.delta_mem_cycles p _ a_bdry ha_eq
      let zΔ : (RelC Δ B).cycles (p + 1) :=
        ⟨(RelC.mk Δ B).f (p + 1) (Finsupp.single (ContinuousMap.id Δ) 1), by
          change Submodule.mkQ (singModOn B p) (singD Δ p (Finsupp.single (ContinuousMap.id Δ) 1)) = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨a_bdry, ha_eq⟩⟩
      have hdelta_eq : hseΔB.delta p ((RelC Δ B).mkH (p + 1) zΔ) =
          (SingC B).mkH p ⟨a_bdry, ha_cyc⟩ :=
        hseΔB.delta_mkH p zΔ (Finsupp.single (ContinuousMap.id Δ) 1) rfl a_bdry ha_eq ha_cyc
      have hz_p : (RelC.mk (StdSimp p) (bdryStd p)).f p (Finsupp.single (ContinuousMap.id (StdSimp p)) 1) ∈
          (RelC (StdSimp p) (bdryStd p)).cycles p := by
        cases p with
        | zero => exact Submodule.mem_top
        | succ m =>
          change Submodule.mkQ (singModOn (bdryStd (m + 1)) m)
            (singD (StdSimp (m + 1)) m (Finsupp.single (ContinuousMap.id (StdSimp (m + 1))) 1)) = 0
          rw [singD_single, map_sum]
          apply Finset.sum_eq_zero; intro i _
          rw [map_smul, Submodule.mkQ_apply]
          have h0 : Submodule.Quotient.mk (p := singModOn (bdryStd (m + 1)) m)
              (Finsupp.single ((ContinuousMap.id (StdSimp (m + 1))).comp (faceMap i)) 1) = 0 := by
            rw [Submodule.Quotient.mk_eq_zero]
            let fBi' : C(StdSimp m, bdryStd (m + 1)) :=
              ⟨fun t => ⟨faceMap i t, ⟨i, faceMap_apply_self i t⟩⟩, (faceMap i).continuous.subtype_mk _⟩
            exact ⟨Finsupp.single fBi' 1, by rw [SingC.map_single]; rfl⟩
          rw [h0, smul_zero]
      have hmk_eq : ((RelC.mk B Λ).HMap p) ((SingC B).mkH p ⟨a_bdry, ha_cyc⟩) =
          (RelC.map f0B hf0B_maps).HMap p ((RelC (StdSimp p) (bdryStd p)).mkH p
            ⟨(RelC.mk (StdSimp p) (bdryStd p)).f p (Finsupp.single (ContinuousMap.id (StdSimp p)) 1), hz_p⟩) := by
        have hchain_eq : (RelC.mk B Λ).f p a_bdry =
            (RelC.map f0B hf0B_maps).f p ((RelC.mk (StdSimp p) (bdryStd p)).f p
              (Finsupp.single (ContinuousMap.id (StdSimp p)) 1)) := by
          dsimp only [a_bdry]
          rw [map_sum, Fin.sum_univ_succ]
          have htail : ∑ j : Fin (p + 1),
              (RelC.mk B Λ).f p ((-1 : ℝ) ^ j.succ.val • Finsupp.single (fBi j.succ) 1) = 0 := by
            apply Finset.sum_eq_zero
            intro j _
            rw [map_smul]
            have h0 : (RelC.mk B Λ).f p (Finsupp.single (fBi j.succ) 1) = 0 := by
              change Submodule.mkQ (singModOn Λ p) (Finsupp.single (fBi j.succ) 1) = 0
              rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
              let fΛj : C(StdSimp p, Λ) :=
                ⟨fun t => ⟨fBi j.succ t, ⟨j, faceMap_apply_self j.succ t⟩⟩, (fBi j.succ).continuous.subtype_mk _⟩
              exact ⟨Finsupp.single fΛj 1, by rw [SingC.map_single]; rfl⟩
            rw [h0, smul_zero]
          rw [htail, add_zero]
          simp only [Fin.val_zero, pow_zero, one_smul]
          change Submodule.mkQ (singModOn Λ p) (Finsupp.single (fBi 0) 1) =
            Submodule.mkQ (singModOn Λ p) ((SingC.map f0B).f p (Finsupp.single (ContinuousMap.id (StdSimp p)) 1))
          rw [SingC.map_single]
          rfl
        change (RelC B Λ).mkH p ⟨(RelC.mk B Λ).f p a_bdry, _⟩ =
          (RelC B Λ).mkH p ⟨(RelC.map f0B hf0B_maps).f p ((RelC.mk (StdSimp p) (bdryStd p)).f p
            (Finsupp.single (ContinuousMap.id (StdSimp p)) 1)), _⟩
        congr 1; exact Subtype.ext hchain_eq
      change e_p ((LinearEquiv.ofBijective _ (hf0B_bij p)).symm
        (((RelC.mk B Λ).HMap p) (hseΔB.delta p ((RelC Δ B).mkH (p + 1) zΔ)))) = 1
      rw [hdelta_eq, hmk_eq]
      change e_p ((LinearEquiv.ofBijective _ (hf0B_bij p)).symm
        ((LinearEquiv.ofBijective _ (hf0B_bij p)) _)) = 1
      rw [LinearEquiv.symm_apply_apply]
      exact he_p
structure GeomSimp (N : ℕ) where
  numVerts : ℕ
  pos : Fin numVerts → (Fin N → ℝ)
  simplices : Finset (Finset (Fin numVerts))
  nonempty_mem : ∀ σ ∈ simplices, σ.Nonempty
  down_closed : ∀ σ ∈ simplices, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ simplices
  affineIndep : ∀ σ ∈ simplices, AffineIndependent ℝ (fun v : σ => pos v.1)
  inter_face : ∀ σ ∈ simplices, ∀ τ ∈ simplices,
    convexHull ℝ (pos '' (σ : Set (Fin numVerts))) ∩
      convexHull ℝ (pos '' (τ : Set (Fin numVerts))) =
    convexHull ℝ (pos '' ((σ ∩ τ : Finset (Fin numVerts)) : Set (Fin numVerts)))
namespace GeomSimp
variable {N : ℕ} (K : GeomSimp N)
def geom (σ : Finset (Fin K.numVerts)) : Set (Fin N → ℝ) :=
  convexHull ℝ (K.pos '' (σ : Set (Fin K.numVerts)))
def carrier : Set (Fin N → ℝ) :=
  ⋃ σ ∈ K.simplices, K.geom σ
abbrev Simp (p : ℕ) : Type :=
  {σ : Finset (Fin K.numVerts) // σ ∈ K.simplices ∧ σ.card = p + 1}
def vert {p : ℕ} (σ : K.Simp p) (j : Fin (p + 1)) : Fin K.numVerts :=
  σ.1.orderEmbOfFin σ.2.2 j
lemma vert_mem {p : ℕ} (σ : K.Simp p) (j : Fin (p + 1)) : K.vert σ j ∈ σ.1 :=
  Finset.orderEmbOfFin_mem σ.1 σ.2.2 j
lemma vert_strictMono {p : ℕ} (σ : K.Simp p) : StrictMono (K.vert σ) :=
  (σ.1.orderEmbOfFin σ.2.2).strictMono
def face {p : ℕ} (σ : K.Simp (p + 1)) (i : Fin (p + 2)) : K.Simp p :=
  ⟨σ.1.erase (K.vert σ i),
   K.down_closed σ.1 σ.2.1 _ (Finset.erase_subset _ _)
     (Finset.card_pos.mp (by
       rw [Finset.card_erase_of_mem (K.vert_mem σ i), σ.2.2]; omega)),
   by rw [Finset.card_erase_of_mem (K.vert_mem σ i), σ.2.2]; omega⟩
private lemma eq_orderEmbOfFin_of_strictMono {α : Type*} [LinearOrder α] {k : ℕ}
    (s : Finset α) (hs : s.card = k) (f : Fin k → α) (hf_mono : StrictMono f)
    (hf_mem : ∀ j, f j ∈ s) :
    ∀ j, f j = s.orderEmbOfFin hs j := by
  let hf_emb : Fin k ↪o α := OrderEmbedding.ofStrictMono f hf_mono
  have heq : hf_emb = s.orderEmbOfFin hs := Finset.orderEmbOfFin_unique' hs (fun j => hf_mem j)
  intro j
  exact congr_fun (congr_arg DFunLike.coe heq) j
lemma vert_face {p : ℕ} (σ : K.Simp (p + 1)) (i : Fin (p + 2)) (j : Fin (p + 1)) :
    K.vert (K.face σ i) j = K.vert σ (i.succAbove j) := by
  symm
  apply eq_orderEmbOfFin_of_strictMono (K.face σ i).1 (K.face σ i).2.2
    (fun k => K.vert σ (i.succAbove k))
    ((K.vert_strictMono σ).comp (Fin.strictMono_succAbove i))
  intro k
  exact Finset.mem_erase.mpr ⟨(K.vert_strictMono σ).injective.ne (Fin.succAbove_ne i k), K.vert_mem σ _⟩
lemma face_face {p : ℕ} (σ : K.Simp (p + 2)) (i : Fin (p + 2)) (j : Fin (p + 3))
    (h : i.castSucc < j) :
    K.face (K.face σ j) i = K.face (K.face σ i.castSucc) (j.pred (Fin.ne_zero_of_lt h)) := by
  apply Subtype.ext
  change (σ.1.erase (K.vert σ j)).erase (K.vert (K.face σ j) i) =
    (σ.1.erase (K.vert σ i.castSucc)).erase (K.vert (K.face σ i.castSucc) (j.pred _))
  rw [K.vert_face, K.vert_face]
  have h1 : j.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt j i h
  have h2 : i.castSucc.succAbove (j.pred (Fin.ne_zero_of_lt h)) = j := by
    have hle : i.castSucc ≤ (j.pred (Fin.ne_zero_of_lt h)).castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_castSucc, Fin.val_pred]
      have := Fin.lt_iff_val_lt_val.mp h
      simp only [Fin.val_castSucc] at this; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succ_pred]
  rw [h1, h2, Finset.erase_right_comm]
def chainD (p : ℕ) : (K.Simp (p + 1) →₀ ℝ) →ₗ[ℝ] (K.Simp p →₀ ℝ) :=
  Finsupp.lsum ℝ fun σ =>
    LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      (∑ i : Fin (p + 2), (-1 : ℝ) ^ i.val • Finsupp.single (K.face σ i) 1)
lemma chainD_single (p : ℕ) (σ : K.Simp (p + 1)) :
    K.chainD p (Finsupp.single σ 1) =
      ∑ i : Fin (p + 2), (-1 : ℝ) ^ i.val • Finsupp.single (K.face σ i) 1 := by
  simp [chainD]
lemma chainD_comp_chainD (p : ℕ) : (K.chainD p).comp (K.chainD (p + 1)) = 0 := by
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply, chainD_single,
    map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hsplit : ∀ (f : Fin (p + 2) → Fin (p + 3) → (K.Simp p →₀ ℝ)),
      ∑ i : Fin (p + 2), ∑ j : Fin (p + 3), f i j =
      (∑ i : Fin (p + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (p + 3) => i.castSucc < j), f i j) +
      (∑ i : Fin (p + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (p + 3) => ¬ i.castSucc < j), f i j) := by
    intro f; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hcancel :
      (∑ i : Fin (p + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (p + 3) => ¬ i.castSucc < j),
        ((-1 : ℝ) ^ j.val * (-1 : ℝ) ^ i.val) • Finsupp.single (K.face (K.face σ j) i) (1 : ℝ)) =
      -(∑ i : Fin (p + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (p + 3) => i.castSucc < j),
        ((-1 : ℝ) ^ j.val * (-1 : ℝ) ^ i.val) • Finsupp.single (K.face (K.face σ j) i) (1 : ℝ)) := by
    have hsig : ∀ (P : Fin (p + 2) → Fin (p + 3) → Prop) [∀ i j, Decidable (P i j)],
        (∑ i : Fin (p + 2), ∑ j ∈ Finset.univ.filter (P i),
          ((-1 : ℝ) ^ j.val * (-1 : ℝ) ^ i.val) • Finsupp.single (K.face (K.face σ j) i) (1 : ℝ)) =
        ∑ x ∈ Finset.univ.sigma (fun i : Fin (p + 2) => Finset.univ.filter (P i)),
          ((-1 : ℝ) ^ x.2.val * (-1 : ℝ) ^ x.1.val) • Finsupp.single (K.face (K.face σ x.2) x.1) (1 : ℝ) :=
      fun P _ => (Finset.sum_sigma Finset.univ (fun i => Finset.univ.filter (P i))
        (fun x => ((-1 : ℝ) ^ x.2.val * (-1 : ℝ) ^ x.1.val) • Finsupp.single (K.face (K.face σ x.2) x.1) (1 : ℝ))).symm
    rw [hsig, hsig, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun (x : Σ _ : Fin (p + 2), Fin (p + 3)) hx =>
        let hle : x.2 ≤ x.1.castSucc := le_of_not_gt (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
        have hlt : x.2.val < p + 2 := lt_of_le_of_lt hle x.1.isLt
        ⟨⟨x.2.val, hlt⟩, x.1.succ⟩)
      (fun x hx => by
        have hle : x.2 ≤ x.1.castSucc := le_of_not_gt (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        have := Fin.le_iff_val_le_val.mp hle
        simp only [Fin.val_castSucc] at this
        change x.2.val < x.1.val + 1; omega)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        simp only [Sigma.mk.inj_iff, Fin.mk.injEq, heq_eq_eq] at heq
        rcases heq with ⟨h2, h1⟩
        have h1' : x₁.1 = x₂.1 := Fin.succ_injective _ h1
        have h2' : x₁.2 = x₂.2 := Fin.ext h2
        cases x₁; cases x₂; simp only [Sigma.mk.inj_iff, heq_eq_eq]; exact ⟨h1', h2'⟩)
      (fun y hy => by
        have hlt : y.1.castSucc < y.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).2
        refine ⟨⟨y.2.pred (Fin.ne_zero_of_lt hlt), y.1.castSucc⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
          rw [not_lt, Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_castSucc, Fin.val_pred]
          have := Fin.lt_def.mp hlt
          simp only [Fin.val_castSucc] at this; omega
        · exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.succ_pred y.2 (Fin.ne_zero_of_lt hlt))))
      (fun x hx => by
        have hle : x.2 ≤ x.1.castSucc := le_of_not_gt (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
        have hlt_val : x.2.val < p + 2 := lt_of_le_of_lt hle x.1.isLt
        let a : Fin (p + 2) := ⟨x.2.val, hlt_val⟩
        have ha_cast : a.castSucc = x.2 := Fin.ext rfl
        have ha_lt : a.castSucc < x.1.succ := by
          rw [ha_cast, Fin.lt_def, Fin.val_succ]
          have := Fin.le_iff_val_le_val.mp hle
          simp only [Fin.val_castSucc] at this; omega
        have hface := K.face_face σ a x.1.succ ha_lt
        rw [Fin.pred_succ] at hface
        rw [ha_cast] at hface
        change ((-1 : ℝ) ^ x.2.val * (-1 : ℝ) ^ x.1.val) • Finsupp.single (K.face (K.face σ x.2) x.1) 1 =
          -(((-1 : ℝ) ^ x.1.succ.val * (-1 : ℝ) ^ a.val) • Finsupp.single (K.face (K.face σ x.1.succ) a) 1)
        rw [hface, ← neg_smul]
        congr 1
        simp only [Fin.val_succ, a, pow_succ]
        ring)
  rw [hcancel, add_neg_cancel]
abbrev chain : QChain where
  obj p := K.Simp p →₀ ℝ
  d p := K.chainD p
  d_comp_d p := K.chainD_comp_chainD p
lemma chain_obj_subsingleton_of_gt {p : ℕ} (hp : N < p) : Subsingleton (K.chain.obj p) := by
  have hempty : IsEmpty (K.Simp p) := by
    refine ⟨fun σ => ?_⟩
    let e : Fin (p + 1) ≃ σ.1 :=
      Equiv.ofBijective (fun j => ⟨K.vert σ j, K.vert_mem σ j⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun j₁ j₂ hj => (K.vert_strictMono σ).injective (congr_arg Subtype.val hj),
           by rw [Fintype.card_fin, Fintype.card_coe, σ.2.2]⟩)
    have hind : AffineIndependent ℝ (fun j : Fin (p + 1) => K.pos (K.vert σ j)) :=
      (K.affineIndep σ.1 σ.2.1).comp_embedding e.toEmbedding
    have hli : LinearIndependent ℝ (fun j : Fin p => K.pos (K.vert σ j.succ) - K.pos (K.vert σ 0)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      let w : Fin (p + 1) → ℝ := Fin.cases (-∑ j : Fin p, g j) g
      have hsum0 : ∑ i : Fin (p + 1), w i = 0 := by
        rw [Fin.sum_univ_succ]; simp [w]
      have hw0 : ∑ i : Fin (p + 1), w i • K.pos (K.vert σ i) = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [w, Fin.cases_zero, Fin.cases_succ, neg_smul, Finset.sum_smul]
        rw [← sub_eq_neg_add, ← Finset.sum_sub_distrib]
        simpa [smul_sub] using hg
      have hall := affineIndependent_iff.mp hind Finset.univ w hsum0 hw0
      intro j
      exact hall j.succ (Finset.mem_univ _)
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_pi ℝ, Fintype.card_fin] at hle
    omega
  exact Finsupp.uniqueOfLeft.instSubsingleton
lemma chain_H_subsingleton_of_gt {p : ℕ} (hp : N < p) : Subsingleton (K.chain.H p) := by
  have hsub := K.chain_obj_subsingleton_of_gt hp
  have hcyc : Subsingleton (K.chain.cycles p) := inferInstance
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
  rw [Subsingleton.elim a b]
lemma chain_H_finite (p : ℕ) : Module.Finite ℝ (K.chain.H p) := by
  have : Module.Finite ℝ (K.chain.obj p) := Module.Finite.of_basis (Finsupp.basisSingleOne)
  have : Module.Finite ℝ (K.chain.cycles p) := inferInstance
  exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
def affSimp {p : ℕ} (σ : K.Simp p) : C(StdSimp p, K.carrier) where
  toFun t :=
    ⟨∑ j : Fin (p + 1), t.val j • K.pos (K.vert σ j),
     Set.mem_iUnion₂.mpr ⟨σ.1, σ.2.1,
       (convex_convexHull ℝ _).sum_mem (fun j _ => t.property.1 j) t.property.2
         (fun j _ => subset_convexHull ℝ _ ⟨K.vert σ j, K.vert_mem σ j, rfl⟩)⟩⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_subtype_val).smul continuous_const) _
lemma affSimp_comp_faceMap {p : ℕ} (σ : K.Simp (p + 1)) (i : Fin (p + 2)) :
    (K.affSimp σ).comp (faceMap i) = K.affSimp (K.face σ i) := by
  ext t r
  change (∑ j : Fin (p + 2), (faceMap i t).val j • K.pos (K.vert σ j)) r =
    (∑ k : Fin (p + 1), t.val k • K.pos (K.vert (K.face σ i) k)) r
  refine congr_fun ?_ r
  rw [Fin.sum_univ_succAbove _ i, faceMap_apply_self, zero_smul, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  rw [faceMap_apply_succAbove, K.vert_face]
lemma affSimp_injective {p : ℕ} (σ : K.Simp p) : Function.Injective (K.affSimp σ) := by
  intro t₁ t₂ h
  have hval : ∑ j : Fin (p + 1), t₁.val j • K.pos (K.vert σ j) =
      ∑ j : Fin (p + 1), t₂.val j • K.pos (K.vert σ j) := congr_arg Subtype.val h
  let e : Fin (p + 1) ≃ σ.1 :=
    Equiv.ofBijective (fun j => ⟨K.vert σ j, K.vert_mem σ j⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun j₁ j₂ hj => (K.vert_strictMono σ).injective (congr_arg Subtype.val hj),
         by rw [Fintype.card_fin, Fintype.card_coe, σ.2.2]⟩)
  have hind : AffineIndependent ℝ (fun j : Fin (p + 1) => K.pos (K.vert σ j)) :=
    (K.affineIndep σ.1 σ.2.1).comp_embedding e.toEmbedding
  have hsum0 : ∑ j : Fin (p + 1), (t₁.val j - t₂.val j) = 0 := by
    rw [Finset.sum_sub_distrib, t₁.property.2, t₂.property.2, sub_self]
  have hwvs : ∑ j : Fin (p + 1), (t₁.val j - t₂.val j) • K.pos (K.vert σ j) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hval, sub_self]
  have hzero := affineIndependent_iff.mp hind Finset.univ (fun j => t₁.val j - t₂.val j) hsum0 hwvs
  apply Subtype.ext; funext j
  exact sub_eq_zero.mp (hzero j (Finset.mem_univ j))
lemma affSimp_range {p : ℕ} (σ : K.Simp p) :
    Set.range (fun t => (K.affSimp σ t).val) = K.geom σ.1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun j _ => t.property.1 j) t.property.2
      (fun j _ => subset_convexHull ℝ _ ⟨K.vert σ j, K.vert_mem σ j, rfl⟩)
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      have hsurj : Function.Surjective (fun j : Fin (p + 1) => (⟨K.vert σ j, K.vert_mem σ j⟩ : σ.1)) :=
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun j₁ j₂ hj => (K.vert_strictMono σ).injective (congr_arg Subtype.val hj),
           by rw [Fintype.card_fin, Fintype.card_coe, σ.2.2]⟩).2
      obtain ⟨j, hj⟩ := hsurj ⟨v, hv⟩
      have hjv : K.vert σ j = v := congr_arg Subtype.val hj
      refine ⟨stdSimplex.vertex j, ?_⟩
      change ∑ k : Fin (p + 1), (stdSimplex.vertex j : StdSimp p).val k • K.pos (K.vert σ k) = K.pos v
      rw [Finset.sum_eq_single j]
      · simp [hjv]
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    ·
      rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ a b ha hb hab
      refine ⟨⟨fun j => a * t₁.val j + b * t₂.val j,
        ⟨fun j => add_nonneg (mul_nonneg ha (t₁.property.1 j)) (mul_nonneg hb (t₂.property.1 j)),
         by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                t₁.property.2, t₂.property.2]; linarith⟩⟩, ?_⟩
      change ∑ j : Fin (p + 1), (a * t₁.val j + b * t₂.val j) • K.pos (K.vert σ j) =
        a • (∑ j : Fin (p + 1), t₁.val j • K.pos (K.vert σ j)) +
        b • (∑ j : Fin (p + 1), t₂.val j • K.pos (K.vert σ j))
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; rw [add_smul, mul_smul, mul_smul]
def toSing : QChainMap K.chain (SingC K.carrier) where
  f p := Finsupp.lmapDomain ℝ ℝ (K.affSimp (p := p))
  comm p := by
    apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, singD_single, chainD_single, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact congr_arg (fun f => Finsupp.single f (1 : ℝ)) (K.affSimp_comp_faceMap σ i)
lemma toSing_single (p : ℕ) (σ : K.Simp p) :
    K.toSing.f p (Finsupp.single σ 1) = Finsupp.single (K.affSimp σ) 1 := by
  simp [toSing]
lemma isClosed_geom (σ : Finset (Fin K.numVerts)) : IsClosed (K.geom σ) := by
  have hfin : (K.pos '' (σ : Set (Fin K.numVerts))).Finite := σ.finite_toSet.image K.pos
  exact (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed
lemma isClosed_carrier : IsClosed K.carrier := by
  have : K.carrier = ⋃ σ : K.simplices, K.geom σ.1 := by
    ext x; simp [carrier]
  rw [this]
  exact isClosed_iUnion_of_finite fun σ => K.isClosed_geom σ.1
private lemma QShortExact_five_lemma_mid {A₁ B₁ C₁ A₂ B₂ C₂ : QChain}
    {i₁ : QChainMap A₁ B₁} {p₁ : QChainMap B₁ C₁}
    {i₂ : QChainMap A₂ B₂} {p₂ : QChainMap B₂ C₂}
    (hse₁ : QShortExact i₁ p₁) (hse₂ : QShortExact i₂ p₂)
    (fA : QChainMap A₁ A₂) (fB : QChainMap B₁ B₂) (fC : QChainMap C₁ C₂)
    (h1 : fB.comp i₁ = i₂.comp fA) (h2 : fC.comp p₁ = p₂.comp fB)
    (hfA : ∀ k, Function.Bijective (fA.HMap k))
    (hfC : ∀ k, Function.Bijective (fC.HMap k)) (k : ℕ) :
    Function.Bijective (fB.HMap k) := by
  cases k with
  | zero =>
    exact five_lemma
      (hse₁.delta 0) (i₁.HMap 0) (p₁.HMap 0) (0 : C₁.H 0 →ₗ[ℝ] PUnit.{1})
      (hse₂.delta 0) (i₂.HMap 0) (p₂.HMap 0) (0 : C₂.H 0 →ₗ[ℝ] PUnit.{1})
      (fC.HMap 1) (fA.HMap 0) (fB.HMap 0) (fC.HMap 0) (LinearMap.id : PUnit.{1} →ₗ[ℝ] PUnit.{1})
      (hse₁.exact_at_A 0) (hse₁.exact_at_B 0)
      (by rw [LinearMap.range_eq_top.mpr hse₁.surj_at_C_zero, LinearMap.ker_zero])
      (hse₂.exact_at_A 0) (hse₂.exact_at_B 0)
      (by rw [LinearMap.range_eq_top.mpr hse₂.surj_at_C_zero, LinearMap.ker_zero])
      (hse₁.delta_natural hse₂ fA fB fC h1 h2 0)
      (by rw [← QChainMap.HMap_comp, h1, QChainMap.HMap_comp])
      (by rw [← QChainMap.HMap_comp, h2, QChainMap.HMap_comp])
      (by ext x)
      (hfC 1).2 (hfA 0) (hfC 0) Function.injective_id
  | succ m =>
    exact five_lemma
      (hse₁.delta (m + 1)) (i₁.HMap (m + 1)) (p₁.HMap (m + 1)) (hse₁.delta m)
      (hse₂.delta (m + 1)) (i₂.HMap (m + 1)) (p₂.HMap (m + 1)) (hse₂.delta m)
      (fC.HMap (m + 2)) (fA.HMap (m + 1)) (fB.HMap (m + 1)) (fC.HMap (m + 1)) (fA.HMap m)
      (hse₁.exact_at_A (m + 1)) (hse₁.exact_at_B (m + 1)) (hse₁.exact_at_C m)
      (hse₂.exact_at_A (m + 1)) (hse₂.exact_at_B (m + 1)) (hse₂.exact_at_C m)
      (hse₁.delta_natural hse₂ fA fB fC h1 h2 (m + 1))
      (by rw [← QChainMap.HMap_comp, h1, QChainMap.HMap_comp])
      (by rw [← QChainMap.HMap_comp, h2, QChainMap.HMap_comp])
      (hse₁.delta_natural hse₂ fA fB fC h1 h2 m)
      (hfC (m + 2)).2 (hfA (m + 1)) (hfC (m + 1)) (hfA m).1
private abbrev singleQChain (p : ℕ) : QChain :=
  { obj := fun q => {u : PUnit.{1} // q = p} →₀ ℝ
    d := fun _ => 0
    d_comp_d := fun _ => LinearMap.comp_zero _ }
private lemma singleQChain_rel_bij (p : ℕ) {C : QChain}
    (g : QChainMap (RelC (StdSimp p) (bdryStd p)) C) (hg : ∀ i, Function.Bijective (g.HMap i))
    (qMap : QChainMap (singleQChain p) C)
    (hgen : qMap.f p (Finsupp.single ⟨PUnit.unit, rfl⟩ 1) =
      g.f p ((RelC.mk (StdSimp p) (bdryStd p)).f p (Finsupp.single (ContinuousMap.id (StdSimp p)) 1))) :
    ∀ i, Function.Bijective (qMap.HMap i) := by
  let Q := singleQChain p
  obtain ⟨hstd_vanish, e_p, he_p⟩ := relH_stdSimp p
  intro i
  by_cases hi : i = p
  · subst i
    let u₀ : {u : PUnit.{1} // p = p} := ⟨PUnit.unit, rfl⟩
    let eQ_to : Q.H p →ₗ[ℝ] ℝ :=
      Submodule.liftQ (Q.boundariesSub p)
        { toFun := fun z => z.val u₀
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        (by
          intro z hz; rcases hz with ⟨w, hw⟩
          have hw0 : z.val = 0 := hw.symm
          change z.val u₀ = 0
          rw [hw0]; rfl)
    let eQ : Q.H p ≃ₗ[ℝ] ℝ :=
      { toFun := eQ_to
        invFun := fun r => Q.mkH p ⟨Finsupp.single u₀ r, by
          cases p with
          | zero => exact Submodule.mem_top
          | succ m => rfl⟩
        left_inv := fun x => by
          obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
          change Q.mkH p _ = Q.mkH p z
          congr 1; apply Subtype.ext; ext u
          have hu : u = u₀ := Subtype.ext rfl
          rw [hu]
          change (Finsupp.single u₀ (z.val u₀)) u₀ = z.val u₀
          simp
        right_inv := fun r => by
          change (Finsupp.single u₀ r) u₀ = r
          simp
        map_add' := eQ_to.map_add
        map_smul' := eQ_to.map_smul }
    let eRel : C.H p ≃ₗ[ℝ] ℝ :=
      (LinearEquiv.ofBijective _ (hg p)).symm.trans e_p
    have hcomp_id : (eRel.toLinearMap.comp (qMap.HMap p)).comp eQ.symm.toLinearMap = LinearMap.id := by
      apply LinearMap.ext_ring
      change e_p ((LinearEquiv.ofBijective _ (hg p)).symm (qMap.HMap p (eQ.symm 1))) = 1
      have hz_p : (RelC.mk (StdSimp p) (bdryStd p)).f p (Finsupp.single (ContinuousMap.id (StdSimp p)) 1) ∈
          (RelC (StdSimp p) (bdryStd p)).cycles p := by
        cases p with
        | zero => exact Submodule.mem_top
        | succ m =>
          change Submodule.mkQ (singModOn (bdryStd (m + 1)) m)
            (singD (StdSimp (m + 1)) m (Finsupp.single (ContinuousMap.id (StdSimp (m + 1))) 1)) = 0
          rw [singD_single, map_sum]
          apply Finset.sum_eq_zero; intro j _
          rw [map_smul, Submodule.mkQ_apply]
          have h0 : Submodule.Quotient.mk (p := singModOn (bdryStd (m + 1)) m)
              (Finsupp.single ((ContinuousMap.id (StdSimp (m + 1))).comp (faceMap j)) 1) = 0 := by
            rw [Submodule.Quotient.mk_eq_zero]
            let fBi' : C(StdSimp m, bdryStd (m + 1)) :=
              ⟨fun t => ⟨faceMap j t, ⟨j, faceMap_apply_self j t⟩⟩, (faceMap j).continuous.subtype_mk _⟩
            exact ⟨Finsupp.single fBi' 1, by rw [SingC.map_single]; rfl⟩
          rw [h0, smul_zero]
      have hval : qMap.HMap p (eQ.symm 1) =
          (LinearEquiv.ofBijective _ (hg p))
            ((RelC (StdSimp p) (bdryStd p)).mkH p
              ⟨(RelC.mk (StdSimp p) (bdryStd p)).f p (Finsupp.single (ContinuousMap.id (StdSimp p)) 1), hz_p⟩) := by
        change C.mkH p _ = C.mkH p _
        congr 1; apply Subtype.ext; exact hgen
      rw [hval, LinearEquiv.symm_apply_apply]
      exact he_p
    have hbij_comp : Function.Bijective ((eRel.toLinearMap.comp (qMap.HMap p)).comp eQ.symm.toLinearMap) := by
      rw [hcomp_id]; exact Function.bijective_id
    have hbij1 : Function.Bijective (eRel.toLinearMap.comp (qMap.HMap p)) := by
      have : eRel.toLinearMap.comp (qMap.HMap p) =
          ((eRel.toLinearMap.comp (qMap.HMap p)).comp eQ.symm.toLinearMap).comp eQ.toLinearMap := by
        ext x; simp
      rw [this]; exact hbij_comp.comp eQ.bijective
    have : qMap.HMap p = eRel.symm.toLinearMap.comp (eRel.toLinearMap.comp (qMap.HMap p)) := by
      ext x; simp
    rw [this]
    exact eRel.symm.bijective.comp hbij1
  · have hsubQ : Subsingleton (Q.H i) := by
      have hempty : IsEmpty {u : PUnit.{1} // i = p} := ⟨fun x => hi x.2⟩
      have hsub0 : Subsingleton (Q.obj i) := Finsupp.uniqueOfLeft.instSubsingleton
      have hcyc : Subsingleton (Q.cycles i) := inferInstance
      refine ⟨fun x y => ?_⟩
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [Subsingleton.elim a b]
    have h1 : Subsingleton ((RelC (StdSimp p) (bdryStd p)).H i) := hstd_vanish i hi
    have hsubR : Subsingleton (C.H i) :=
      (LinearEquiv.ofBijective _ (hg i)).symm.toEquiv.subsingleton
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
theorem toSing_bijective (K : GeomSimp N) :
    ∀ i : ℕ, Function.Bijective (K.toSing.HMap i) := by
  suffices h : ∀ (m : ℕ) (K : GeomSimp N), K.simplices.card = m →
      ∀ i : ℕ, Function.Bijective (K.toSing.HMap i) from h K.simplices.card K rfl
  intro m
  induction m with
  | zero =>
    intro K hcard i
    have hempty : K.simplices = ∅ := Finset.card_eq_zero.mp hcard
    have hK_emp : IsEmpty (K.Simp i) := ⟨fun σ => Finset.notMem_empty σ.1 (hempty ▸ σ.2.1)⟩
    have hc_emp : IsEmpty K.carrier := ⟨fun x => by
      rcases Set.mem_iUnion₂.mp x.2 with ⟨σ, hσ, _⟩
      rw [hempty] at hσ; exact Finset.notMem_empty _ hσ⟩
    have hsub1 : Subsingleton (K.chain.H i) := by
      have : Subsingleton (K.chain.obj i) := Finsupp.uniqueOfLeft.instSubsingleton
      have : Subsingleton (K.chain.cycles i) := inferInstance
      refine ⟨fun x y => ?_⟩
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [Subsingleton.elim a b]
    have hsub2 : Subsingleton ((SingC K.carrier).H i) := SingC.H_empty_subsingleton i
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  | succ m ih =>
    intro K hcard
    have hne : K.simplices.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨σ₀, hσ₀_mem, hσ₀_max⟩ := Finset.exists_max_image K.simplices Finset.card hne
    have hσ₀_pos : 0 < σ₀.card := Finset.card_pos.mpr (K.nonempty_mem σ₀ hσ₀_mem)
    obtain ⟨p, hp_card⟩ : ∃ p, σ₀.card = p + 1 := Nat.exists_eq_succ_of_ne_zero hσ₀_pos.ne'
    let σ : K.Simp p := ⟨σ₀, hσ₀_mem, hp_card⟩
    let K' : GeomSimp N :=
      { numVerts := K.numVerts
        pos := K.pos
        simplices := K.simplices.erase σ₀
        nonempty_mem := fun τ hτ => K.nonempty_mem τ (Finset.mem_of_mem_erase hτ)
        down_closed := fun τ hτ η hη hηne => by
          refine Finset.mem_erase.mpr ⟨?_, K.down_closed τ (Finset.mem_of_mem_erase hτ) η hη hηne⟩
          intro hηeq
          have hle1 : σ₀.card ≤ τ.card := hηeq ▸ Finset.card_le_card hη
          have hle2 : τ.card ≤ σ₀.card := hσ₀_max τ (Finset.mem_of_mem_erase hτ)
          have hτeq : τ = σ₀ := (Finset.eq_of_subset_of_card_le (hηeq ▸ hη) hle2).symm
          exact (Finset.mem_erase.mp hτ).1 hτeq
        affineIndep := fun τ hτ => K.affineIndep τ (Finset.mem_of_mem_erase hτ)
        inter_face := fun τ₁ hτ₁ τ₂ hτ₂ =>
          K.inter_face τ₁ (Finset.mem_of_mem_erase hτ₁) τ₂ (Finset.mem_of_mem_erase hτ₂) }
    have hK'_card : K'.simplices.card = m := by
      change (K.simplices.erase σ₀).card = m
      rw [Finset.card_erase_of_mem hσ₀_mem, hcard]; omega
    have hK'_bij : ∀ i, Function.Bijective (K'.toSing.HMap i) := ih K' hK'_card
    let ιSimp : ∀ q, K'.Simp q → K.Simp q := fun q τ => ⟨τ.1, Finset.mem_of_mem_erase τ.2.1, τ.2.2⟩
    have hιSimp_inj : ∀ q, Function.Injective (ιSimp q) := fun q _ _ h =>
      Subtype.ext (congr_arg (fun x : K.Simp q => x.1) h)
    have hιSimp_face : ∀ q (τ : K'.Simp (q + 1)) (j : Fin (q + 2)),
        ιSimp q (K'.face τ j) = K.face (ιSimp (q + 1) τ) j := fun _ _ _ => Subtype.ext rfl
    let ιK : QChainMap K'.chain K.chain :=
      { f := fun q => Finsupp.lmapDomain ℝ ℝ (ιSimp q)
        comm := fun q => by
          apply Finsupp.lhom_ext'; intro τ; apply LinearMap.ext_ring
          simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
            Finsupp.mapDomain_single, chainD_single, map_sum, map_smul]
          apply Finset.sum_congr rfl; intro j _
          congr 1 }
    let Q : QChain := singleQChain p
    let πK : QChainMap K.chain Q :=
      { f := fun q =>
          Finsupp.lsum ℝ fun τ : K.Simp q =>
            if h : τ.1 = σ₀ then
              LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
                (Finsupp.single (⟨PUnit.unit, by have := τ.2.2; rw [h, hp_card] at this; omega⟩ : {u : PUnit.{1} // q = p}) (1 : ℝ))
            else 0
        comm := fun q => by
          apply Finsupp.lhom_ext'; intro τ; apply LinearMap.ext_ring
          by_cases hq : q = p
          · subst hq
            exfalso
            have hle := hσ₀_max τ.1 τ.2.1; rw [τ.2.2, hp_card] at hle; omega
          · have hempty : IsEmpty {u : PUnit.{1} // q = p} := ⟨fun x => hq x.2⟩
            have hsub : Subsingleton (Q.obj q) := Finsupp.uniqueOfLeft.instSubsingleton
            exact Subsingleton.elim _ _ }
    have hπK_single_eq : ∀ (q : ℕ) (τ : K.Simp q),
        πK.f q (Finsupp.single τ 1) =
          if h : τ.1 = σ₀ then
            Finsupp.single (⟨PUnit.unit, by have := τ.2.2; rw [h, hp_card] at this; omega⟩ : {u : PUnit.{1} // q = p}) (1 : ℝ)
          else 0 := fun q τ => by
      simp only [πK, Finsupp.lsum_single]
      split_ifs <;> simp
    have hseK : QShortExact ιK πK := by
      constructor
      · intro q; exact Finsupp.mapDomain_injective (hιSimp_inj q)
      · intro q y
        by_cases hq : q = p
        · subst q
          let u₀ : {u : PUnit.{1} // p = p} := ⟨PUnit.unit, rfl⟩
          refine ⟨Finsupp.single σ (y u₀), ?_⟩
          have hy : y = y u₀ • Finsupp.single u₀ 1 := by
            ext u; have hu : u = u₀ := Subtype.ext rfl; rw [hu]
            change y u₀ = (y u₀ • Finsupp.single u₀ (1 : ℝ)) u₀
            rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
          have hsing : Finsupp.single σ (y u₀) = y u₀ • Finsupp.single σ (1 : ℝ) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [hsing, map_smul, hπK_single_eq, dif_pos rfl]
          exact hy.symm
        · have hempty : IsEmpty {u : PUnit.{1} // q = p} := ⟨fun x => hq x.2⟩
          have hsub : Subsingleton (Q.obj q) := Finsupp.uniqueOfLeft.instSubsingleton
          exact ⟨0, Subsingleton.elim _ _⟩
      · intro q
        ext c
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨a, rfl⟩
          have ha_sum : a = ∑ τ ∈ a.support, a τ • Finsupp.single τ 1 := by
            ext τ; by_cases h : a τ = 0 <;> simp [h, Finsupp.single_apply]
          rw [ha_sum, map_sum, map_sum]
          apply Finset.sum_eq_zero
          intro τ _
          rw [map_smul, map_smul]
          simp only [ιK, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
          rw [hπK_single_eq, dif_neg (Finset.mem_erase.mp τ.2.1).1, smul_zero]
        · intro hc
          have hnotσ : ∀ τ ∈ c.support, τ.1 ≠ σ₀ := by
            intro τ hτ hτeq
            have hq : q = p := by have := τ.2.2; rw [hτeq, hp_card] at this; omega
            subst q
            have hτs : τ = σ := Subtype.ext hτeq
            rw [hτs] at hτ
            have heval : πK.f p c ⟨PUnit.unit, rfl⟩ = c σ := by
              have hsum : c = ∑ η ∈ c.support, c η • Finsupp.single η 1 := by
                ext η; by_cases h : c η = 0 <;> simp [h, Finsupp.single_apply]
              have hπsum : πK.f p c = ∑ η ∈ c.support, c η • πK.f p (Finsupp.single η 1) := by
                conv_lhs => rw [hsum]
                rw [map_sum]
                apply Finset.sum_congr rfl; intro η _; exact map_smul _ _ _
              rw [hπsum, Finsupp.finsetSum_apply]
              rw [Finset.sum_eq_single σ]
              · rw [Finsupp.smul_apply, hπK_single_eq, dif_pos rfl]; simp
              · intro η _ hηne
                rw [Finsupp.smul_apply, hπK_single_eq, dif_neg (fun h => hηne (Subtype.ext h))]; simp
              · intro hσ'; exact absurd hτ hσ'
            rw [hc, Finsupp.zero_apply] at heval
            exact Finsupp.mem_support_iff.mp hτ heval.symm
          let a : K'.chain.obj q :=
            Finsupp.lsum ℝ (fun τ : K.Simp q =>
              if h : τ.1 ≠ σ₀ then
                LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
                  (Finsupp.single ⟨τ.1, Finset.mem_erase.mpr ⟨h, τ.2.1⟩, τ.2.2⟩ (1 : ℝ))
              else 0) c
          refine ⟨a, ?_⟩
          have hsum : c = ∑ τ ∈ c.support, c τ • Finsupp.single τ 1 := by
            ext τ; by_cases h : c τ = 0 <;> simp [h, Finsupp.single_apply]
          dsimp only [a, ιK]
          conv_lhs => rw [hsum]
          conv_rhs => rw [hsum]
          rw [map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro τ hτ
          simp only [map_smul, Finsupp.lsum_single, dif_pos (hnotσ τ hτ), LinearMap.smulRight_apply,
            LinearMap.id_apply, one_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
          rfl
    let L : Set K.carrier := {x | x.val ∈ K'.carrier}
    have hL_closed : IsClosed L := K'.isClosed_carrier.preimage continuous_subtype_val
    have hK'_sub_K : ∀ x : K'.carrier, x.val ∈ K.carrier := fun x => by
      rcases Set.mem_iUnion₂.mp x.2 with ⟨τ, hτ, hx⟩
      exact Set.mem_iUnion₂.mpr ⟨τ, Finset.mem_of_mem_erase hτ, hx⟩
    let eL : K'.carrier ≃ₜ L :=
      { toFun := fun x => ⟨⟨x.val, hK'_sub_K x⟩, x.property⟩
        invFun := fun y => ⟨y.val.val, y.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    let eLC : C(K'.carrier, L) := ⟨eL, eL.continuous⟩
    let fK'L : QChainMap K'.chain (SingC L) := (SingC.map eLC).comp K'.toSing
    have hfK'L_bij : ∀ i, Function.Bijective (fK'L.HMap i) := fun i => by
      rw [QChainMap.HMap_comp]
      have he_bij : Function.Bijective ((SingC.map eLC).HMap i) :=
        (SingC.HEquivOfHomotopyEquiv eL.toHomotopyEquiv i).bijective
      exact he_bij.comp (hK'_bij i)
    let qMap : QChainMap Q (RelC K.carrier L) :=
      { f := fun q =>
          Finsupp.lsum ℝ fun u : {u : PUnit.{1} // q = p} =>
            LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
              ((RelC.mk K.carrier L).f q (Finsupp.single (K.affSimp (u.2 ▸ σ)) 1))
        comm := fun q => by
          apply Finsupp.lhom_ext'; intro u; apply LinearMap.ext_ring
          simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply, map_zero,
            Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
          have hq : q + 1 = p := u.2
          subst hq
          change Submodule.mkQ (singModOn L q) (singD K.carrier q (Finsupp.single (K.affSimp σ) 1)) = 0
          rw [singD_single, map_sum]
          apply Finset.sum_eq_zero
          intro j _
          rw [map_smul, Submodule.mkQ_apply]
          have hface_zero : Submodule.Quotient.mk (p := singModOn L q)
              (Finsupp.single ((K.affSimp σ).comp (faceMap j)) 1) = 0 := by
            rw [Submodule.Quotient.mk_eq_zero, K.affSimp_comp_faceMap σ j]
            have hmem' : (K.face σ j).1 ∈ K'.simplices :=
              Finset.mem_erase.mpr ⟨fun heq => by
                have h1 := (K.face σ j).2.2; rw [heq, hp_card] at h1; omega,
                (K.face σ j).2.1⟩
            let τ' : K'.Simp q := ⟨(K.face σ j).1, hmem', (K.face σ j).2.2⟩
            refine ⟨Finsupp.single (eLC.comp (K'.affSimp τ')) 1, ?_⟩
            rw [SingC.map_single]
            congr 1
          rw [hface_zero, smul_zero] }
    have hsq1 : K.toSing.comp ιK =
        (SingC.map (⟨Subtype.val, continuous_subtype_val⟩ : C(L, K.carrier))).comp fK'L := by
      apply QChainMap.ext; funext q; apply Finsupp.lhom_ext'; intro τ; apply LinearMap.ext_ring
      simp only [QChainMap.comp, LinearMap.comp_apply, Finsupp.lsingle_apply, ιK, fK'L,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [toSing_single, K'.toSing_single, SingC.map_single, SingC.map_single]
      congr 1
    have hsq2 : qMap.comp πK = (RelC.mk K.carrier L).comp K.toSing := by
      apply QChainMap.ext; funext q; apply Finsupp.lhom_ext'; intro τ; apply LinearMap.ext_ring
      simp only [QChainMap.comp, LinearMap.comp_apply, Finsupp.lsingle_apply, hπK_single_eq]
      rw [toSing_single]
      by_cases hτ : τ.1 = σ₀
      · have hq : q = p := by have := τ.2.2; rw [hτ, hp_card] at this; omega
        subst q
        have hτs : τ = σ := Subtype.ext hτ
        subst hτs
        rw [dif_pos rfl]
        change (Finsupp.lsum ℝ fun u : {u : PUnit.{1} // p = p} =>
          LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
            ((RelC.mk K.carrier L).f p (Finsupp.single (K.affSimp (u.2 ▸ σ)) 1)))
          (Finsupp.single ⟨PUnit.unit, rfl⟩ 1) = _
        rw [Finsupp.lsum_single]
        simp
      · rw [dif_neg hτ, map_zero]
        symm
        change Submodule.mkQ (singModOn L q) (Finsupp.single (K.affSimp τ) 1) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        let τ' : K'.Simp q := ⟨τ.1, Finset.mem_erase.mpr ⟨hτ, τ.2.1⟩, τ.2.2⟩
        refine ⟨Finsupp.single (eLC.comp (K'.affSimp τ')) 1, ?_⟩
        rw [SingC.map_single]
        congr 1
    have hσ_inter : (K.affSimp σ) '' bdryStd p = Set.range (K.affSimp σ) ∩ L := by
      ext x
      constructor
      · rintro ⟨t, ⟨j, hj⟩, rfl⟩
        refine ⟨Set.mem_range_self t, ?_⟩
        cases p with
        | zero =>
          exfalso
          have hsum := t.property.2; rw [Fin.sum_univ_one] at hsum
          rw [Fin.eq_zero j, hsum] at hj; exact one_ne_zero hj
        | succ m =>
          have hmem' : (K.face σ j).1 ∈ K'.simplices :=
            Finset.mem_erase.mpr ⟨fun heq => by
              have h1 := (K.face σ j).2.2; rw [heq, hp_card] at h1; omega,
              (K.face σ j).2.1⟩
          refine Set.mem_iUnion₂.mpr ⟨(K.face σ j).1, hmem', ?_⟩
          have hsum1 : ∑ k : Fin (m + 1), t.val (j.succAbove k) = 1 := by
            have h := t.property.2
            rw [Fin.sum_univ_succAbove _ j, hj, zero_add] at h; exact h
          have heq : (K.affSimp σ t).val =
              ∑ k : Fin (m + 1), t.val (j.succAbove k) • K.pos (K.vert (K.face σ j) k) := by
            change ∑ l : Fin (m + 2), t.val l • K.pos (K.vert σ l) = _
            rw [Fin.sum_univ_succAbove _ j, hj, zero_smul, zero_add]
            apply Finset.sum_congr rfl; intro k _; rw [K.vert_face]
          rw [heq]
          exact (convex_convexHull ℝ _).sum_mem (fun k _ => t.property.1 _) hsum1
            (fun k _ => subset_convexHull ℝ _ ⟨K.vert (K.face σ j) k, K.vert_mem _ k, rfl⟩)
      · rintro ⟨⟨t, rfl⟩, hxL⟩
        rcases Set.mem_iUnion₂.mp hxL with ⟨τ, hτ_mem', hxτ⟩
        have hτ_mem : τ ∈ K.simplices := Finset.mem_of_mem_erase hτ_mem'
        have hτ_ne : τ ≠ σ₀ := (Finset.mem_erase.mp hτ_mem').1
        have hxσ : (K.affSimp σ t).val ∈ K.geom σ₀ := by
          rw [← K.affSimp_range σ]; exact Set.mem_range_self t
        have hxinter : (K.affSimp σ t).val ∈ K.geom (σ₀ ∩ τ) := by
          have hmem : (K.affSimp σ t).val ∈ K.geom σ₀ ∩ K.geom τ := ⟨hxσ, hxτ⟩
          dsimp only [geom] at hmem ⊢
          rw [K.inter_face σ₀ hσ₀_mem τ hτ_mem] at hmem
          exact hmem
        have hnot_sub : ¬ σ₀ ⊆ τ := by
          intro hsub
          exact hτ_ne (Finset.eq_of_subset_of_card_le hsub (hσ₀_max τ hτ_mem)).symm
        obtain ⟨v, hvσ, hvτ⟩ := Finset.not_subset.mp hnot_sub
        have hsurj : Function.Surjective (fun j : Fin (p + 1) => (⟨K.vert σ j, K.vert_mem σ j⟩ : σ₀)) :=
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun j₁ j₂ hj => (K.vert_strictMono σ).injective (congr_arg Subtype.val hj),
             by rw [Fintype.card_fin, Fintype.card_coe, hp_card]⟩).2
        obtain ⟨j₀, hj₀⟩ := hsurj ⟨v, hvσ⟩
        have hj₀_val : K.vert σ j₀ = v := congr_arg Subtype.val hj₀
        have hsub_range : K.geom (σ₀ ∩ τ) ⊆
            (fun s : StdSimp p => (K.affSimp σ s).val) '' {s : StdSimp p | s.val j₀ = 0} := by
          refine convexHull_min ?_ ?_
          · rintro _ ⟨u, hu, rfl⟩
            have huσ : u ∈ σ₀ := (Finset.mem_inter.mp hu).1
            have huτ : u ∈ τ := (Finset.mem_inter.mp hu).2
            obtain ⟨j, hj⟩ := hsurj ⟨u, huσ⟩
            have hju : K.vert σ j = u := congr_arg Subtype.val hj
            have hj_ne : j ≠ j₀ := by
              intro h; apply hvτ
              have : u = v := hju.symm.trans ((congr_arg (K.vert σ) h).trans hj₀_val)
              exact this ▸ huτ
            refine ⟨stdSimplex.vertex j, ?_, ?_⟩
            · simp [Pi.single_eq_of_ne hj_ne.symm]
            · change ∑ k : Fin (p + 1), (stdSimplex.vertex j : StdSimp p).val k • K.pos (K.vert σ k) = K.pos u
              rw [Finset.sum_eq_single j]
              · simp [hju]
              · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
              · intro hj'; exact absurd (Finset.mem_univ j) hj'
          · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ a b ha hb hab
            have hs₁' : s₁.val j₀ = 0 := hs₁
            have hs₂' : s₂.val j₀ = 0 := hs₂
            refine ⟨⟨fun k => a * s₁.val k + b * s₂.val k,
              ⟨fun k => add_nonneg (mul_nonneg ha (s₁.property.1 k)) (mul_nonneg hb (s₂.property.1 k)),
               by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                      s₁.property.2, s₂.property.2]; linarith⟩⟩,
              by change a * s₁.val j₀ + b * s₂.val j₀ = 0; rw [hs₁', hs₂']; ring, ?_⟩
            change ∑ k : Fin (p + 1), (a * s₁.val k + b * s₂.val k) • K.pos (K.vert σ k) =
              a • (∑ k : Fin (p + 1), s₁.val k • K.pos (K.vert σ k)) +
              b • (∑ k : Fin (p + 1), s₂.val k • K.pos (K.vert σ k))
            rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro k _; rw [add_smul, mul_smul, mul_smul]
        rcases hsub_range hxinter with ⟨s, hs0, hst⟩
        have hts : s = t := K.affSimp_injective σ (Subtype.ext hst)
        exact ⟨t, ⟨j₀, hts ▸ hs0⟩, rfl⟩
    have hσ_cov : Set.range (K.affSimp σ) ∪ L = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      rcases Set.mem_iUnion₂.mp x.2 with ⟨τ, hτ, hxτ⟩
      by_cases h : τ = σ₀
      · left
        subst h
        have hx' : x.val ∈ Set.range (fun t => (K.affSimp σ t).val) := by
          rw [K.affSimp_range σ]; exact hxτ
        rcases hx' with ⟨t, ht⟩
        exact ⟨t, Subtype.ext ht⟩
      · right
        exact Set.mem_iUnion₂.mpr ⟨τ, Finset.mem_erase.mpr ⟨h, hτ⟩, hxτ⟩
    have hattach := relH_map_bijective_of_attachSimp p L hL_closed (K.affSimp σ)
      (K.affSimp_injective σ) hσ_inter hσ_cov
    have hqMap_bij : ∀ i, Function.Bijective (qMap.HMap i) :=
      singleQChain_rel_bij p _ hattach qMap (by
        change (Finsupp.lsum ℝ fun u : {u : PUnit.{1} // p = p} =>
          LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
            ((RelC.mk K.carrier L).f p (Finsupp.single (K.affSimp (u.2 ▸ σ)) 1)))
          (Finsupp.single ⟨PUnit.unit, rfl⟩ 1) =
          Submodule.mkQ (singModOn L p) ((SingC.map (K.affSimp σ)).f p (Finsupp.single (ContinuousMap.id (StdSimp p)) 1))
        rw [Finsupp.lsum_single, SingC.map_single]
        simp only [LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
        rfl)
    exact QShortExact_five_lemma_mid hseK (RelC.shortExact K.carrier L) fK'L K.toSing qMap
      hsq1 hsq2 hfK'L_bij hqMap_bij
end GeomSimp
lemma trace_shortExact {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [Module.Finite ℝ U]
    [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]
    (i : U →ₗ[ℝ] V) (p : V →ₗ[ℝ] W)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p)
    (fU : U →ₗ[ℝ] U) (fV : V →ₗ[ℝ] V) (fW : W →ₗ[ℝ] W)
    (h1 : fV.comp i = i.comp fU) (h2 : p.comp fV = fW.comp p) :
    LinearMap.trace ℝ V fV = LinearMap.trace ℝ U fU + LinearMap.trace ℝ W fW := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hps : ∀ w, p (s w) = w := fun w => LinearMap.congr_fun hs w
  let fwd : U × W →ₗ[ℝ] V := i.comp (LinearMap.fst ℝ U W) + s.comp (LinearMap.snd ℝ U W)
  have hfwd_inj : Function.Injective fwd := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, w⟩ h
    have hpw : p (i u + s w) = 0 := by
      change p (fwd (u, w)) = 0; rw [h, map_zero]
    rw [map_add, hps] at hpw
    have hpi : p (i u) = 0 := by
      have : i u ∈ LinearMap.ker p := by rw [← hex]; exact ⟨u, rfl⟩
      exact this
    rw [hpi, zero_add] at hpw
    subst hpw
    have hiu : i u = 0 := by simpa [fwd] using h
    exact Prod.ext (hi (hiu.trans (map_zero i).symm)) rfl
  have hfwd_surj : Function.Surjective fwd := by
    intro v
    have hker : v - s (p v) ∈ LinearMap.ker p := by
      change p (v - s (p v)) = 0; rw [map_sub, hps, sub_self]
    rw [← hex] at hker
    rcases hker with ⟨u, hu⟩
    refine ⟨(u, p v), ?_⟩
    change i u + s (p v) = v
    rw [hu, sub_add_cancel]
  let e : (U × W) ≃ₗ[ℝ] V := LinearEquiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩
  let g : U × W →ₗ[ℝ] U × W := e.symm.toLinearMap.comp (fV.comp e.toLinearMap)
  have htr_eq : LinearMap.trace ℝ V fV = LinearMap.trace ℝ (U × W) g := by
    have hconj : fV = e.conj g := by
      ext v; simp [g, LinearEquiv.conj_apply]
    rw [hconj, LinearMap.trace_conj']
  have hg_inl : ∀ u : U, g (u, 0) = (fU u, 0) := by
    intro u
    apply e.injective
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    change fV (i u + s 0) = i (fU u) + s 0
    rw [map_zero, add_zero, add_zero]
    exact LinearMap.congr_fun h1 u
  have hg_snd : ∀ w : W, (g (0, w)).2 = fW w := by
    intro w
    have heq : e (g (0, w)) = fV (s w) := by
      simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      change fV (i 0 + s w) = fV (s w)
      rw [map_zero, zero_add]
    have hp_eq := congr_arg p heq
    have hp_l : p (e (g (0, w))) = (g (0, w)).2 := by
      change p (i (g (0, w)).1 + s (g (0, w)).2) = (g (0, w)).2
      rw [map_add, hps]
      have h0 : p (i (g (0, w)).1) = 0 := by
        have : i (g (0, w)).1 ∈ LinearMap.ker p := by rw [← hex]; exact ⟨_, rfl⟩
        exact this
      rw [h0, zero_add]
    rw [hp_l] at hp_eq
    rw [hp_eq]
    exact LinearMap.congr_fun h2 (s w) |> fun h => by
      simp only [LinearMap.comp_apply] at h; rw [h, hps]
  let bU := Module.Basis.ofVectorSpace ℝ U
  let bW := Module.Basis.ofVectorSpace ℝ W
  let bUW := bU.prod bW
  rw [htr_eq, LinearMap.trace_eq_matrix_trace ℝ bUW g,
      LinearMap.trace_eq_matrix_trace ℝ bU fU,
      LinearMap.trace_eq_matrix_trace ℝ bW fW]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl; intro α _
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    simp only [bUW, Module.Basis.prod_apply, LinearMap.coe_inl, Sum.elim_inl, Function.comp_apply, hg_inl]
    simp
  · apply Finset.sum_congr rfl; intro β _
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    simp only [bUW, Module.Basis.prod_apply, LinearMap.coe_inr]
    simp [hg_snd]
theorem hopf_trace (C : QChain) (D : ℕ)
    (hfin : ∀ i, Module.Finite ℝ (C.obj i))
    (hvan : ∀ i, D < i → Subsingleton (C.obj i))
    (T : QChainMap C C) :
    ∑ i ∈ Finset.range (D + 1), (-1 : ℝ) ^ i * LinearMap.trace ℝ (C.obj i) (T.f i) =
    ∑ i ∈ Finset.range (D + 1), (-1 : ℝ) ^ i * LinearMap.trace ℝ (C.H i) (T.HMap i) := by
  let TZ : ∀ i, C.cycles i →ₗ[ℝ] C.cycles i := fun i =>
    (T.f i).restrict fun x hx => by
      cases i with
      | zero => exact Submodule.mem_top
      | succ k =>
        change C.d k (T.f (k + 1) x) = 0
        have hc := LinearMap.congr_fun (T.comm k) x
        simp only [LinearMap.comp_apply] at hc
        rw [hc, hx, map_zero]
  let TB : ∀ i, C.boundaries i →ₗ[ℝ] C.boundaries i := fun i =>
    (T.f i).restrict fun x hx => by
      rcases hx with ⟨y, rfl⟩
      refine ⟨T.f (i + 1) y, ?_⟩
      exact LinearMap.congr_fun (T.comm i) y
  have hfinZ : ∀ i, Module.Finite ℝ (C.cycles i) := fun i => by have := hfin i; infer_instance
  have hfinB : ∀ i, Module.Finite ℝ (C.boundaries i) := fun i => by have := hfin i; infer_instance
  have hfinH : ∀ i, Module.Finite ℝ (C.H i) := fun i => by
    have := hfinZ i; exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have hZ_eq : ∀ i, LinearMap.trace ℝ (C.cycles i) (TZ i) =
      LinearMap.trace ℝ (C.boundaries i) (TB i) + LinearMap.trace ℝ (C.H i) (T.HMap i) := by
    intro i
    have := hfinZ i; have := hfinB i; have := hfinH i
    let inclBZ : C.boundaries i →ₗ[ℝ] C.cycles i :=
      { toFun := fun b => ⟨b.val, C.boundaries_le_cycles i b.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    apply trace_shortExact inclBZ (Submodule.mkQ (C.boundariesSub i))
    · intro a b h; exact Subtype.ext (congr_arg (fun z : C.cycles i => z.val) h)
    · exact Submodule.mkQ_surjective _
    · rw [Submodule.ker_mkQ]
      ext z
      simp only [LinearMap.mem_range, QChain.boundariesSub, Submodule.mem_comap, Submodule.coe_subtype]
      constructor
      · rintro ⟨b, rfl⟩; exact b.property
      · intro hz; exact ⟨⟨z.val, hz⟩, rfl⟩
    · ext b; rfl
    · ext z; rfl
  have hC0 : LinearMap.trace ℝ (C.obj 0) (T.f 0) = LinearMap.trace ℝ (C.cycles 0) (TZ 0) := by
    have := hfin 0; have := hfinZ 0
    have htop : C.cycles 0 = ⊤ := rfl
    let e0 : C.cycles 0 ≃ₗ[ℝ] C.obj 0 := LinearEquiv.ofTop (C.cycles 0) htop
    have hconj : T.f 0 = e0.conj (TZ 0) := by ext x; rfl
    rw [hconj, LinearMap.trace_conj']
  have hCsucc : ∀ k, LinearMap.trace ℝ (C.obj (k + 1)) (T.f (k + 1)) =
      LinearMap.trace ℝ (C.cycles (k + 1)) (TZ (k + 1)) + LinearMap.trace ℝ (C.boundaries k) (TB k) := by
    intro k
    have := hfin (k + 1); have := hfinZ (k + 1); have := hfinB k
    let dProj : C.obj (k + 1) →ₗ[ℝ] C.boundaries k :=
      (C.d k).codRestrict (C.boundaries k) (fun x => ⟨x, rfl⟩)
    apply trace_shortExact (C.cycles (k + 1)).subtype dProj
    · exact Subtype.val_injective
    · rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩
    · ext x
      rw [Submodule.range_subtype, LinearMap.mem_ker]
      constructor
      · intro hx; apply Subtype.ext; exact hx
      · intro hx; exact congr_arg Subtype.val hx
    · ext z; rfl
    · ext x
      exact LinearMap.congr_fun (T.comm k) x
  have hBD : LinearMap.trace ℝ (C.boundaries D) (TB D) = 0 := by
    have hsub1 : Subsingleton (C.obj (D + 1)) := hvan (D + 1) (Nat.lt_succ_self D)
    have hsubB : Subsingleton (C.boundaries D) := ⟨fun a b => by
      apply Subtype.ext
      rcases a.property with ⟨x, hx⟩
      rcases b.property with ⟨y, hy⟩
      rw [← hx, ← hy, Subsingleton.elim x y]⟩
    have hTB0 : TB D = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
    rw [hTB0, map_zero]
  have htele : ∀ m,
      ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * LinearMap.trace ℝ (C.obj i) (T.f i) =
      (∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * LinearMap.trace ℝ (C.H i) (T.HMap i)) +
      (-1 : ℝ) ^ m * LinearMap.trace ℝ (C.boundaries m) (TB m) := by
    intro m
    induction m with
    | zero =>
      change ∑ i ∈ Finset.range 1, (-1 : ℝ) ^ i * LinearMap.trace ℝ (C.obj i) (T.f i) =
        (∑ i ∈ Finset.range 1, (-1 : ℝ) ^ i * LinearMap.trace ℝ (C.H i) (T.HMap i)) +
        (-1 : ℝ) ^ 0 * LinearMap.trace ℝ (C.boundaries 0) (TB 0)
      rw [Finset.sum_range_one, Finset.sum_range_one, pow_zero, one_mul, one_mul, one_mul, hC0, hZ_eq 0]
      ring
    | succ k ih =>
      rw [Finset.sum_range_succ (n := k + 1), Finset.sum_range_succ (n := k + 1), ih,
          hCsucc k, hZ_eq (k + 1), pow_succ]
      ring
  rw [htele D, hBD, mul_zero, add_zero]
lemma trace_finsupp_eq_zero_of_diag_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι →₀ ℝ) →ₗ[ℝ] (ι →₀ ℝ))
    (hdiag : ∀ i : ι, f (Finsupp.single i 1) i = 0) :
    LinearMap.trace ℝ (ι →₀ ℝ) f = 0 := by
  let b : Module.Basis ι ℝ (ι →₀ ℝ) := Finsupp.basisSingleOne
  rw [LinearMap.trace_eq_matrix_trace ℝ b f]
  simp only [Matrix.trace, Matrix.diag]
  apply Finset.sum_eq_zero
  intro i _
  rw [LinearMap.toMatrix_apply]
  exact hdiag i
namespace GeomSimp
variable {N : ℕ}
def Subcomplex (K : GeomSimp N) (S : Finset (Finset (Fin K.numVerts)))
    (hsub : S ⊆ K.simplices)
    (hdown : ∀ σ ∈ S, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ S) : GeomSimp N where
  numVerts := K.numVerts
  pos := K.pos
  simplices := S
  nonempty_mem := fun σ hσ => K.nonempty_mem σ (hsub hσ)
  down_closed := hdown
  affineIndep := fun σ hσ => K.affineIndep σ (hsub hσ)
  inter_face := fun σ hσ τ hτ => K.inter_face σ (hsub hσ) τ (hsub hτ)
def subcomplexIncl {K : GeomSimp N}
    {S : Finset (Finset (Fin K.numVerts))}
    (hsub : S ⊆ K.simplices)
    (hdown : ∀ σ ∈ S, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ S) :
    QChainMap (K.Subcomplex S hsub hdown).chain K.chain where
  f p := Finsupp.lmapDomain ℝ ℝ (fun σ => ⟨σ.1, hsub σ.2.1, σ.2.2⟩)
  comm p := by
    apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, chainD_single, map_sum, map_smul]
    apply Finset.sum_congr rfl; intro i _; congr 1
def aug (K : GeomSimp N) : K.chain.obj 0 →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ fun _ => LinearMap.id
lemma aug_comp_d0 (K : GeomSimp N) : K.aug.comp (K.chain.d 0) = 0 := by
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply, chainD_single,
    map_sum, map_smul, aug, Finsupp.lsum_single, LinearMap.id_apply, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_two]; norm_num
def singAug (X : Type) [TopologicalSpace X] : (SingC X).obj 0 →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ fun _ => LinearMap.id
lemma singAug_comp_d0 (X : Type) [TopologicalSpace X] :
    (singAug X).comp ((SingC X).d 0) = 0 := by
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply, singD_single,
    map_sum, map_smul, singAug, Finsupp.lsum_single, LinearMap.id_apply, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_two]; norm_num
lemma singAug_comp_toSing (K : GeomSimp N) :
    (singAug K.carrier).comp (K.toSing.f 0) = K.aug := by
  apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [K.toSing_single]
  simp only [singAug, aug, Finsupp.lsum_single, LinearMap.id_apply]
lemma singC_acyclic_of_convex {C : Set (Fin N → ℝ)} (hconv : Convex ℝ C) (hne : C.Nonempty) :
    (∀ z : (SingC C).obj 0, singAug C z = 0 → ∃ b : (SingC C).obj 1, (SingC C).d 0 b = z) ∧
    (∀ (p : ℕ) (z : (SingC C).obj (p + 1)), (SingC C).d p z = 0 →
      ∃ b : (SingC C).obj (p + 2), (SingC C).d (p + 1) b = z) := by
  obtain ⟨x₀, hx₀⟩ := hne
  let pt0 : C := ⟨x₀, hx₀⟩
  have hcontr := convexContractible hconv pt0
  let eC := homotopyEquivPUnitOfContractible pt0 hcontr
  constructor
  · intro z hz
    have hmem_z : z ∈ (SingC C).cycles 0 := Submodule.mem_top
    have hmap : SingC.H_zero_punit ((SingC.HEquivOfHomotopyEquiv eC 0)
        ((SingC C).mkH 0 ⟨z, hmem_z⟩)) = singAug C z := by
      have hsum : z = ∑ σ ∈ z.support, z σ • Finsupp.single σ 1 := by
        ext σ; by_cases h : z σ = 0 <;> simp [h, Finsupp.single_apply]
      have hmk : (SingC C).mkH 0 ⟨z, hmem_z⟩ =
          ∑ σ ∈ z.support, z σ • (SingC C).mkH 0 ⟨Finsupp.single σ 1, Submodule.mem_top⟩ := by
        have hcyc_eq : (⟨z, hmem_z⟩ : (SingC C).cycles 0) =
            ∑ σ ∈ z.support, z σ • (⟨Finsupp.single σ 1, Submodule.mem_top⟩ : (SingC C).cycles 0) := by
          apply Subtype.ext; simpa using hsum
        rw [hcyc_eq, map_sum]
        apply Finset.sum_congr rfl; intro σ _; exact map_smul _ _ _
      rw [hmk, map_sum, map_sum]
      conv_rhs => rw [hsum]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro σ _
      rw [map_smul, map_smul, map_smul]
      congr 1
      have hmem_σ : Finsupp.single σ (1 : ℝ) ∈ (SingC C).cycles 0 := Submodule.mem_top
      have h1 : (SingC.map eC.toFun).HMap 0 ((SingC C).mkH 0 ⟨Finsupp.single σ 1, hmem_σ⟩) =
          (SingC PUnit.{1}).mkH 0 ⟨Finsupp.single (ContinuousMap.const (StdSimp 0) PUnit.unit) 1, Submodule.mem_top⟩ := by
        change (SingC PUnit.{1}).mkH 0 _ = _
        congr 1; apply Subtype.ext
        change (SingC.map eC.toFun).f 0 (Finsupp.single σ 1) = _
        rw [SingC.map_single]; congr 1
      change SingC.H_zero_punit ((SingC.map eC.toFun).HMap 0 ((SingC C).mkH 0 ⟨Finsupp.single σ 1, hmem_σ⟩)) = _
      rw [h1]
      change (Finsupp.single (ContinuousMap.const (StdSimp 0) PUnit.unit) (1 : ℝ))
        (ContinuousMap.const (StdSimp 0) PUnit.unit) = singAug C (Finsupp.single σ 1)
      simp [singAug]
    rw [hz] at hmap
    have h0 : (SingC C).mkH 0 ⟨z, hmem_z⟩ = 0 :=
      (SingC.HEquivOfHomotopyEquiv eC 0).injective
        (SingC.H_zero_punit.injective (hmap.trans (map_zero _).symm))
    rw [QChain.mkH_eq_zero_iff] at h0
    rcases h0 with ⟨b, hb⟩
    exact ⟨b, hb⟩
  · intro p z hz
    have hsub := SingC.H_succ_subsingleton_of_contractible pt0 hcontr p
    have h0 : (SingC C).mkH (p + 1) ⟨z, hz⟩ = 0 := Subsingleton.elim _ _
    rw [QChain.mkH_eq_zero_iff] at h0
    rcases h0 with ⟨b, hb⟩
    exact ⟨b, hb⟩
lemma chain_acyclic_of_convex (K : GeomSimp N) (hconv : Convex ℝ K.carrier) (hne : K.carrier.Nonempty) :
    (∀ z : K.chain.obj 0, K.aug z = 0 → ∃ b : K.chain.obj 1, K.chain.d 0 b = z) ∧
    (∀ (p : ℕ) (z : K.chain.obj (p + 1)), K.chain.d p z = 0 →
      ∃ b : K.chain.obj (p + 2), K.chain.d (p + 1) b = z) := by
  have hsing := singC_acyclic_of_convex hconv hne
  constructor
  · intro z hz
    have hsz : singAug K.carrier (K.toSing.f 0 z) = 0 := by
      have := LinearMap.congr_fun K.singAug_comp_toSing z
      simp only [LinearMap.comp_apply] at this
      rw [this, hz]
    obtain ⟨bs, hbs⟩ := hsing.1 (K.toSing.f 0 z) hsz
    have h0 : K.toSing.HMap 0 (K.chain.mkH 0 ⟨z, Submodule.mem_top⟩) = 0 := by
      change (SingC K.carrier).mkH 0 ⟨K.toSing.f 0 z, Submodule.mem_top⟩ = 0
      rw [QChain.mkH_eq_zero_iff]
      exact ⟨bs, hbs⟩
    have hz0 : K.chain.mkH 0 ⟨z, Submodule.mem_top⟩ = 0 :=
      (K.toSing_bijective 0).1 (h0.trans (map_zero _).symm)
    rw [QChain.mkH_eq_zero_iff] at hz0
    rcases hz0 with ⟨b, hb⟩
    exact ⟨b, hb⟩
  · intro p z hz
    have h0 : K.toSing.HMap (p + 1) (K.chain.mkH (p + 1) ⟨z, hz⟩) = 0 := by
      have hds : (SingC K.carrier).d p (K.toSing.f (p + 1) z) = 0 := by
        have hc := LinearMap.congr_fun (K.toSing.comm p) z
        simp only [LinearMap.comp_apply] at hc
        rw [hc, hz, map_zero]
      obtain ⟨bs, hbs⟩ := hsing.2 p (K.toSing.f (p + 1) z) hds
      change (SingC K.carrier).mkH (p + 1) ⟨K.toSing.f (p + 1) z, hds⟩ = 0
      rw [QChain.mkH_eq_zero_iff]
      exact ⟨bs, hbs⟩
    have hz0 : K.chain.mkH (p + 1) ⟨z, hz⟩ = 0 :=
      (K.toSing_bijective (p + 1)).1 (h0.trans (map_zero _).symm)
    rw [QChain.mkH_eq_zero_iff] at hz0
    rcases hz0 with ⟨b, hb⟩
    exact ⟨b, hb⟩
theorem exists_carrier_chainMap (K₁ K₂ : GeomSimp N)
    (S : Finset (Fin K₁.numVerts) → Finset (Finset (Fin K₂.numVerts)))
    (hS_sub : ∀ σ ∈ K₁.simplices, S σ ⊆ K₂.simplices)
    (hS_down : ∀ σ ∈ K₁.simplices, ∀ τ ∈ S σ, ∀ η ⊆ τ, η.Nonempty → η ∈ S σ)
    (hS_mono : ∀ σ ∈ K₁.simplices, ∀ τ ⊆ σ, τ.Nonempty → S τ ⊆ S σ)
    (hS_conv : ∀ σ (hσ : σ ∈ K₁.simplices), Convex ℝ (K₂.Subcomplex (S σ) (hS_sub σ hσ) (hS_down σ hσ)).carrier)
    (hS_ne : ∀ σ (hσ : σ ∈ K₁.simplices), (K₂.Subcomplex (S σ) (hS_sub σ hσ) (hS_down σ hσ)).carrier.Nonempty) :
    ∃ (F : QChainMap K₁.chain K₂.chain),
      (∀ p (σ : K₁.Simp p) (τ : K₂.Simp p),
        τ ∈ (F.f p (Finsupp.single σ 1)).support → τ.1 ∈ S σ.1) ∧
      (∀ (σ : K₁.Simp 0), K₂.aug (F.f 0 (Finsupp.single σ 1)) = 1) := by
  have h0_exists : ∀ σ : K₁.Simp 0, ∃ τ : K₂.Simp 0, τ.1 ∈ S σ.1 := by
    intro σ
    obtain ⟨_, hx⟩ := hS_ne σ.1 σ.2.1
    rcases Set.mem_iUnion₂.mp hx with ⟨τ₀, hτ₀, _⟩
    obtain ⟨v, hv⟩ := K₂.nonempty_mem τ₀ (hS_sub σ.1 σ.2.1 hτ₀)
    have hv_mem : ({v} : Finset (Fin K₂.numVerts)) ∈ S σ.1 :=
      hS_down σ.1 σ.2.1 τ₀ hτ₀ {v} (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    exact ⟨⟨{v}, hS_sub σ.1 σ.2.1 hv_mem, Finset.card_singleton v⟩, hv_mem⟩
  let f0 : K₁.chain.obj 0 →ₗ[ℝ] K₂.chain.obj 0 :=
    Finsupp.lsum ℝ fun σ : K₁.Simp 0 =>
      LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (Finsupp.single (Classical.choose (h0_exists σ)) 1)
  have hf0_supp : ∀ (σ : K₁.Simp 0) (τ : K₂.Simp 0),
      τ ∈ (f0 (Finsupp.single σ 1)).support → τ.1 ∈ S σ.1 := by
    intro σ τ hτ
    simp only [f0, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul] at hτ
    have hteq : τ = Classical.choose (h0_exists σ) := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
    rw [hteq]
    exact Classical.choose_spec (h0_exists σ)
  have hf0_aug : ∀ σ : K₁.Simp 0, K₂.aug (f0 (Finsupp.single σ 1)) = 1 := by
    intro σ; simp [f0, aug]
  have hf0_aug_lin : K₂.aug.comp f0 = K₁.aug := by
    apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring; simp [f0, aug]
  have hlift : ∀ (σ₀ : Finset (Fin K₁.numVerts)) (hσ₀ : σ₀ ∈ K₁.simplices) (p : ℕ)
      (c : K₂.chain.obj p) (hc : ∀ τ ∈ c.support, τ.1 ∈ S σ₀),
      ∃ cL : (K₂.Subcomplex (S σ₀) (hS_sub σ₀ hσ₀) (hS_down σ₀ hσ₀)).chain.obj p,
        (K₂.subcomplexIncl (hS_sub σ₀ hσ₀) (hS_down σ₀ hσ₀)).f p cL = c := by
    intro σ₀ hσ₀ p c hc
    let L := K₂.Subcomplex (S σ₀) (hS_sub σ₀ hσ₀) (hS_down σ₀ hσ₀)
    let cL : L.chain.obj p :=
      Finsupp.lsum ℝ (fun τ : K₂.Simp p =>
        if h : τ.1 ∈ S σ₀ then
          LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
            (Finsupp.single (⟨τ.1, h, τ.2.2⟩ : L.Simp p) (1 : ℝ))
        else 0) c
    refine ⟨cL, ?_⟩
    have hsum : c = ∑ τ ∈ c.support, c τ • Finsupp.single τ 1 := by
      ext τ; by_cases h : c τ = 0 <;> simp [h, Finsupp.single_apply]
    dsimp only [cL, subcomplexIncl]
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro τ hτ
    simp only [map_smul, Finsupp.lsum_single, dif_pos (hc τ hτ), LinearMap.smulRight_apply,
      LinearMap.id_apply, one_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hstep : ∀ (p : ℕ) (fp : K₁.chain.obj p →ₗ[ℝ] K₂.chain.obj p),
      (∀ (σ : K₁.Simp p) (τ : K₂.Simp p), τ ∈ (fp (Finsupp.single σ 1)).support → τ.1 ∈ S σ.1) →
      (match p with
       | 0 => ∀ c, K₂.aug (fp c) = K₁.aug c
       | k + 1 => ∀ σ : K₁.Simp (k + 2), K₂.chain.d k (fp (K₁.chain.d (k + 1) (Finsupp.single σ 1))) = 0) →
      ∃ (fsucc : K₁.chain.obj (p + 1) →ₗ[ℝ] K₂.chain.obj (p + 1)),
        (∀ (σ : K₁.Simp (p + 1)) (τ : K₂.Simp (p + 1)),
          τ ∈ (fsucc (Finsupp.single σ 1)).support → τ.1 ∈ S σ.1) ∧
        (K₂.chain.d p).comp fsucc = fp.comp (K₁.chain.d p) := by
    intro p fp hfp_supp hfp_cyc
    have hex : ∀ σ : K₁.Simp (p + 1), ∃ b : K₂.chain.obj (p + 1),
        (∀ τ ∈ b.support, τ.1 ∈ S σ.1) ∧
        K₂.chain.d p b = fp (K₁.chain.d p (Finsupp.single σ 1)) := by
      intro σ
      let L := K₂.Subcomplex (S σ.1) (hS_sub σ.1 σ.2.1) (hS_down σ.1 σ.2.1)
      have hsupp_d : ∀ τ ∈ (fp (K₁.chain.d p (Finsupp.single σ 1))).support, τ.1 ∈ S σ.1 := by
        intro τ hτ
        rw [chainD_single, map_sum] at hτ
        rcases Finset.mem_biUnion.mp (Finsupp.support_finset_sum hτ) with ⟨i, _, hi⟩
        rw [map_smul] at hi
        have hi' := Finsupp.support_smul hi
        exact hS_mono σ.1 σ.2.1 (K₁.face σ i).1 (Finset.erase_subset _ _)
          (K₁.nonempty_mem _ (K₁.face σ i).2.1) (hfp_supp (K₁.face σ i) τ hi')
      obtain ⟨zL, hzL⟩ := hlift σ.1 σ.2.1 p (fp (K₁.chain.d p (Finsupp.single σ 1))) hsupp_d
      have hacyc := L.chain_acyclic_of_convex (hS_conv σ.1 σ.2.1) (hS_ne σ.1 σ.2.1)
      have hbL : ∃ bL : L.chain.obj (p + 1), L.chain.d p bL = zL := by
        cases p with
        | zero =>
          apply hacyc.1 zL
          have haug_incl : ∀ x : L.chain.obj 0,
              K₂.aug ((K₂.subcomplexIncl (hS_sub σ.1 σ.2.1) (hS_down σ.1 σ.2.1)).f 0 x) = L.aug x := by
            intro x
            have hsum : x = ∑ η ∈ x.support, x η • Finsupp.single η 1 := by
              ext η; by_cases h : x η = 0 <;> simp [h, Finsupp.single_apply]
            rw [hsum, map_sum, map_sum, map_sum]
            apply Finset.sum_congr rfl; intro η _
            simp [subcomplexIncl, aug]
          rw [← haug_incl zL, hzL, hfp_cyc (K₁.chain.d 0 (Finsupp.single σ 1))]
          exact LinearMap.congr_fun K₁.aug_comp_d0 (Finsupp.single σ 1)
        | succ k =>
          apply hacyc.2 k zL
          have hinj : Function.Injective ((K₂.subcomplexIncl (hS_sub σ.1 σ.2.1) (hS_down σ.1 σ.2.1)).f k) :=
            Finsupp.mapDomain_injective (fun _ _ h => Subtype.ext (congr_arg (fun x : K₂.Simp k => x.1) h))
          apply hinj
          rw [map_zero]
          have hc := LinearMap.congr_fun ((K₂.subcomplexIncl (hS_sub σ.1 σ.2.1) (hS_down σ.1 σ.2.1)).comm k) zL
          simp only [LinearMap.comp_apply] at hc
          rw [← hc, hzL]
          exact hfp_cyc σ
      rcases hbL with ⟨bL, hbL⟩
      let incl := K₂.subcomplexIncl (hS_sub σ.1 σ.2.1) (hS_down σ.1 σ.2.1)
      refine ⟨incl.f (p + 1) bL, ?_, ?_⟩
      · intro τ hτ
        rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ) with ⟨τL, _, hτL⟩
        have h1 : τ.1 = τL.1 := (congr_arg Subtype.val hτL).symm
        rw [h1]; exact τL.2.1
      · have hc := LinearMap.congr_fun (incl.comm p) bL
        simp only [LinearMap.comp_apply] at hc
        rw [hc, hbL, hzL]
    let fsucc : K₁.chain.obj (p + 1) →ₗ[ℝ] K₂.chain.obj (p + 1) :=
      Finsupp.lsum ℝ fun σ : K₁.Simp (p + 1) =>
        LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (Classical.choose (hex σ))
    refine ⟨fsucc, ?_, ?_⟩
    · intro σ τ hτ
      simp only [fsucc, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul] at hτ
      exact (Classical.choose_spec (hex σ)).1 τ hτ
    · apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, fsucc, Finsupp.lsum_single,
        LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
      exact (Classical.choose_spec (hex σ)).2
  let Data : ℕ → Type := fun p =>
    { fp : K₁.chain.obj p →ₗ[ℝ] K₂.chain.obj p //
      (∀ (σ : K₁.Simp p) (τ : K₂.Simp p), τ ∈ (fp (Finsupp.single σ 1)).support → τ.1 ∈ S σ.1) ∧
      (match p with
       | 0 => ∀ c, K₂.aug (fp c) = K₁.aug c
       | k + 1 => ∀ σ : K₁.Simp (k + 2), K₂.chain.d k (fp (K₁.chain.d (k + 1) (Finsupp.single σ 1))) = 0) }
  let seq : ∀ p, Data p := Nat.rec
    ⟨f0, hf0_supp, fun c => LinearMap.congr_fun hf0_aug_lin c⟩
    (fun p dp =>
      let h := hstep p dp.1 dp.2.1 dp.2.2
      ⟨Classical.choose h, (Classical.choose_spec h).1, fun σ => by
        have hcomm := (Classical.choose_spec h).2
        have h1 := LinearMap.congr_fun hcomm (K₁.chain.d (p + 1) (Finsupp.single σ 1))
        simp only [LinearMap.comp_apply] at h1
        have hdd := LinearMap.congr_fun (K₁.chain.d_comp_d p) (Finsupp.single σ 1)
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdd
        rw [h1, hdd, map_zero]⟩)
  refine ⟨{ f := fun p => (seq p).1
            comm := fun p => (Classical.choose_spec (hstep p (seq p).1 (seq p).2.1 (seq p).2.2)).2 },
    fun p => (seq p).2.1,
    fun σ => hf0_aug σ⟩
theorem exists_subdiv_chainMap (K K' : GeomSimp N)
    (hsubdiv : ∀ σ ∈ K.simplices,
      (⋃ τ ∈ K'.simplices.filter (fun τ => K'.geom τ ⊆ K.geom σ), K'.geom τ) = K.geom σ) :
    ∃ (subdiv : QChainMap K.chain K'.chain),
      (∀ p (σ : K.Simp p) (τ : K'.Simp p),
        τ ∈ (subdiv.f p (Finsupp.single σ 1)).support → K'.geom τ.1 ⊆ K.geom σ.1) ∧
      (∀ (σ : K.Simp 0), K'.aug (subdiv.f 0 (Finsupp.single σ 1)) = 1) := by
  let S : Finset (Fin K.numVerts) → Finset (Finset (Fin K'.numVerts)) :=
    fun σ => K'.simplices.filter (fun τ => K'.geom τ ⊆ K.geom σ)
  have hsub : ∀ σ ∈ K.simplices, S σ ⊆ K'.simplices := fun _ _ => Finset.filter_subset _ _
  have hdown : ∀ σ ∈ K.simplices, ∀ τ ∈ S σ, ∀ η ⊆ τ, η.Nonempty → η ∈ S σ := by
    intro σ _ τ hτ η hη hηne
    rcases Finset.mem_filter.mp hτ with ⟨hτ_mem, hτ_sub⟩
    exact Finset.mem_filter.mpr ⟨K'.down_closed τ hτ_mem η hη hηne,
      (convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hη))).trans hτ_sub⟩
  have hmono : ∀ σ ∈ K.simplices, ∀ τ ⊆ σ, τ.Nonempty → S τ ⊆ S σ := by
    intro σ _ τ hτ _ η hη
    rcases Finset.mem_filter.mp hη with ⟨hη_mem, hη_sub⟩
    exact Finset.mem_filter.mpr ⟨hη_mem, hη_sub.trans (convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hτ)))⟩
  obtain ⟨F, hF_supp, hF_aug⟩ := exists_carrier_chainMap K K' S hsub hdown hmono
    (fun σ hσ => by
      change Convex ℝ (⋃ τ ∈ S σ, K'.geom τ)
      rw [hsubdiv σ hσ]; exact convex_convexHull ℝ _)
    (fun σ hσ => by
      change (⋃ τ ∈ S σ, K'.geom τ).Nonempty
      rw [hsubdiv σ hσ]
      obtain ⟨v, hv⟩ := K.nonempty_mem σ hσ
      exact ⟨K.pos v, subset_convexHull ℝ _ ⟨v, hv, rfl⟩⟩)
  exact ⟨F, fun p σ τ hτ => (Finset.mem_filter.mp (hF_supp p σ τ hτ)).2, hF_aug⟩
theorem acyclic_carrier_homotopy (K : GeomSimp N) {X : Set (Fin N → ℝ)}
    (Φ Ψ : QChainMap K.chain (SingC X))
    (C : Finset (Fin K.numVerts) → Set (Fin N → ℝ))
    (hC_sub : ∀ σ ∈ K.simplices, C σ ⊆ X)
    (hC_conv : ∀ σ ∈ K.simplices, Convex ℝ (C σ))
    (hC_ne : ∀ σ ∈ K.simplices, (C σ).Nonempty)
    (hC_mono : ∀ σ ∈ K.simplices, ∀ τ ⊆ σ, τ.Nonempty → C τ ⊆ C σ)
    (hΦ_supp : ∀ p (σ : K.Simp p) τ, τ ∈ (Φ.f p (Finsupp.single σ 1)).support →
      ∀ t, (τ t).val ∈ C σ.1)
    (hΨ_supp : ∀ p (σ : K.Simp p) τ, τ ∈ (Ψ.f p (Finsupp.single σ 1)).support →
      ∀ t, (τ t).val ∈ C σ.1)
    (h0_aug : ∀ σ : K.Simp 0,
      singAug X (Φ.f 0 (Finsupp.single σ 1)) = singAug X (Ψ.f 0 (Finsupp.single σ 1))) :
    Nonempty (QHomotopy Φ Ψ) := by
  have hlift : ∀ (σ₀ : Finset (Fin K.numVerts)) (hσ₀ : σ₀ ∈ K.simplices) (p : ℕ)
      (c : (SingC X).obj p) (hc : ∀ τ ∈ c.support, ∀ t, (τ t).val ∈ C σ₀),
      ∃ cC : (SingC (C σ₀)).obj p,
        (SingC.map (⟨fun x => ⟨x.val, hC_sub σ₀ hσ₀ x.property⟩,
          continuous_subtype_val.subtype_mk _⟩ : C(C σ₀, X))).f p cC = c := by
    intro σ₀ hσ₀ p c hc
    let iC : C(C σ₀, X) := ⟨fun x => ⟨x.val, hC_sub σ₀ hσ₀ x.property⟩, continuous_subtype_val.subtype_mk _⟩
    let cC : (SingC (C σ₀)).obj p :=
      Finsupp.lsum ℝ (fun τ : C(StdSimp p, X) =>
        if h : ∀ t, (τ t).val ∈ C σ₀ then
          LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
            (Finsupp.single (⟨fun t => ⟨(τ t).val, h t⟩,
              (continuous_subtype_val.comp τ.continuous).subtype_mk _⟩ : C(StdSimp p, C σ₀)) (1 : ℝ))
        else 0) c
    refine ⟨cC, ?_⟩
    have hsum : c = ∑ τ ∈ c.support, c τ • Finsupp.single τ 1 := by
      ext τ; by_cases h : c τ = 0 <;> simp [h, Finsupp.single_apply]
    dsimp only [cC]
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro τ hτ
    simp only [map_smul, Finsupp.lsum_single, dif_pos (hc τ hτ), LinearMap.smulRight_apply,
      LinearMap.id_apply, one_smul]
    congr 1
    rw [SingC.map_single]
    congr 1
  have hex0 : ∀ σ : K.Simp 0, ∃ b : (SingC X).obj 1,
      (∀ τ ∈ b.support, ∀ t, (τ t).val ∈ C σ.1) ∧
      (SingC X).d 0 b = Φ.f 0 (Finsupp.single σ 1) - Ψ.f 0 (Finsupp.single σ 1) := by
    intro σ
    let iC : C(C σ.1, X) := ⟨fun x => ⟨x.val, hC_sub σ.1 σ.2.1 x.property⟩, continuous_subtype_val.subtype_mk _⟩
    have hsupp : ∀ τ ∈ (Φ.f 0 (Finsupp.single σ 1) - Ψ.f 0 (Finsupp.single σ 1)).support,
        ∀ t, (τ t).val ∈ C σ.1 := by
      intro τ hτ t
      rcases Finset.mem_union.mp (Finsupp.support_sub hτ) with h1 | h2
      · exact hΦ_supp 0 σ τ h1 t
      · exact hΨ_supp 0 σ τ h2 t
    obtain ⟨zC, hzC⟩ := hlift σ.1 σ.2.1 0 _ hsupp
    have haug : singAug (C σ.1) zC = 0 := by
      have hi_aug : ∀ x : (SingC (C σ.1)).obj 0, singAug X ((SingC.map iC).f 0 x) = singAug (C σ.1) x := by
        intro x
        have hsum : x = ∑ η ∈ x.support, x η • Finsupp.single η 1 := by
          ext η; by_cases h : x η = 0 <;> simp [h, Finsupp.single_apply]
        rw [hsum, map_sum, map_sum, map_sum]
        apply Finset.sum_congr rfl; intro η _
        rw [map_smul, map_smul, map_smul, SingC.map_single]
        simp [singAug]
      rw [← hi_aug zC, hzC, map_sub, h0_aug σ, sub_self]
    obtain ⟨bC, hbC⟩ := (singC_acyclic_of_convex (hC_conv σ.1 σ.2.1) (hC_ne σ.1 σ.2.1)).1 zC haug
    refine ⟨(SingC.map iC).f 1 bC, ?_, ?_⟩
    · intro τ hτ t
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ) with ⟨η, _, rfl⟩
      exact (η t).property
    · have hc := LinearMap.congr_fun ((SingC.map iC).comm 0) bC
      simp only [LinearMap.comp_apply] at hc
      rw [hc, hbC, hzC]
  let s0 : K.chain.obj 0 →ₗ[ℝ] (SingC X).obj 1 :=
    Finsupp.lsum ℝ fun σ : K.Simp 0 =>
      LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (Classical.choose (hex0 σ))
  have hs0_supp : ∀ (σ : K.Simp 0) τ, τ ∈ (s0 (Finsupp.single σ 1)).support → ∀ t, (τ t).val ∈ C σ.1 := by
    intro σ τ hτ t
    simp only [s0, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul] at hτ
    exact (Classical.choose_spec (hex0 σ)).1 τ hτ t
  have hs0_eq : ((SingC X).d 0).comp s0 = Φ.f 0 - Ψ.f 0 := by
    apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, Finsupp.lsingle_apply, s0,
      Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
    exact (Classical.choose_spec (hex0 σ)).2
  have hstep : ∀ (p : ℕ) (sp : K.chain.obj p →ₗ[ℝ] (SingC X).obj (p + 1)),
      (∀ (σ : K.Simp p) τ, τ ∈ (sp (Finsupp.single σ 1)).support → ∀ t, (τ t).val ∈ C σ.1) →
      ((SingC X).d p).comp (Φ.f (p + 1) - Ψ.f (p + 1) - sp.comp (K.chain.d p)) = 0 →
      ∃ ssucc : K.chain.obj (p + 1) →ₗ[ℝ] (SingC X).obj (p + 2),
        (∀ (σ : K.Simp (p + 1)) τ, τ ∈ (ssucc (Finsupp.single σ 1)).support → ∀ t, (τ t).val ∈ C σ.1) ∧
        ((SingC X).d (p + 1)).comp ssucc = Φ.f (p + 1) - Ψ.f (p + 1) - sp.comp (K.chain.d p) := by
    intro p sp hsp_supp hcyc
    have hex : ∀ σ : K.Simp (p + 1), ∃ b : (SingC X).obj (p + 2),
        (∀ τ ∈ b.support, ∀ t, (τ t).val ∈ C σ.1) ∧
        (SingC X).d (p + 1) b =
          (Φ.f (p + 1) - Ψ.f (p + 1) - sp.comp (K.chain.d p)) (Finsupp.single σ 1) := by
      intro σ
      let iC : C(C σ.1, X) := ⟨fun x => ⟨x.val, hC_sub σ.1 σ.2.1 x.property⟩, continuous_subtype_val.subtype_mk _⟩
      let rhs := (Φ.f (p + 1) - Ψ.f (p + 1) - sp.comp (K.chain.d p)) (Finsupp.single σ 1)
      have hsupp : ∀ τ ∈ rhs.support, ∀ t, (τ t).val ∈ C σ.1 := by
        intro τ hτ t
        dsimp only [rhs] at hτ
        simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hτ
        rcases Finset.mem_union.mp (Finsupp.support_sub hτ) with h12 | h3
        · rcases Finset.mem_union.mp (Finsupp.support_sub h12) with h1 | h2
          · exact hΦ_supp (p + 1) σ τ h1 t
          · exact hΨ_supp (p + 1) σ τ h2 t
        · rw [chainD_single, map_sum] at h3
          rcases Finset.mem_biUnion.mp (Finsupp.support_finset_sum h3) with ⟨i, _, hi⟩
          rw [map_smul] at hi
          have hmem := hsp_supp (K.face σ i) τ (Finsupp.support_smul hi) t
          exact hC_mono σ.1 σ.2.1 (K.face σ i).1 (Finset.erase_subset _ _)
            (K.nonempty_mem _ (K.face σ i).2.1) hmem
      obtain ⟨zC, hzC⟩ := hlift σ.1 σ.2.1 (p + 1) rhs hsupp
      have hzC_cyc : (SingC (C σ.1)).d p zC = 0 := by
        have hinj : Function.Injective ((SingC.map iC).f p) :=
          Finsupp.mapDomain_injective (fun f₁ f₂ h => by
            apply ContinuousMap.ext; intro t; apply Subtype.ext
            exact congr_arg (fun y : X => y.val) (congr_arg (fun g : C(StdSimp p, X) => g t) h))
        apply hinj
        rw [map_zero]
        have hc := LinearMap.congr_fun ((SingC.map iC).comm p) zC
        simp only [LinearMap.comp_apply] at hc
        rw [← hc, hzC]
        exact LinearMap.congr_fun hcyc (Finsupp.single σ 1)
      obtain ⟨bC, hbC⟩ := (singC_acyclic_of_convex (hC_conv σ.1 σ.2.1) (hC_ne σ.1 σ.2.1)).2 p zC hzC_cyc
      refine ⟨(SingC.map iC).f (p + 2) bC, ?_, ?_⟩
      · intro τ hτ t
        rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ) with ⟨η, _, rfl⟩
        exact (η t).property
      · have hc := LinearMap.congr_fun ((SingC.map iC).comm (p + 1)) bC
        simp only [LinearMap.comp_apply] at hc
        rw [hc, hbC, hzC]
    let ssucc : K.chain.obj (p + 1) →ₗ[ℝ] (SingC X).obj (p + 2) :=
      Finsupp.lsum ℝ fun σ : K.Simp (p + 1) =>
        LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (Classical.choose (hex σ))
    refine ⟨ssucc, ?_, ?_⟩
    · intro σ τ hτ t
      simp only [ssucc, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul] at hτ
      exact (Classical.choose_spec (hex σ)).1 τ hτ t
    · apply Finsupp.lhom_ext'; intro σ; apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, ssucc, Finsupp.lsum_single,
        LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
      exact (Classical.choose_spec (hex σ)).2
  let Data : ℕ → Type := fun p =>
    { sp : K.chain.obj p →ₗ[ℝ] (SingC X).obj (p + 1) //
      (∀ (σ : K.Simp p) τ, τ ∈ (sp (Finsupp.single σ 1)).support → ∀ t, (τ t).val ∈ C σ.1) ∧
      ((SingC X).d p).comp (Φ.f (p + 1) - Ψ.f (p + 1) - sp.comp (K.chain.d p)) = 0 }
  have hcyc0 : ((SingC X).d 0).comp (Φ.f 1 - Ψ.f 1 - s0.comp (K.chain.d 0)) = 0 := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply, map_sub]
    have h1 := LinearMap.congr_fun (Φ.comm 0) x
    have h2 := LinearMap.congr_fun (Ψ.comm 0) x
    have h3 := LinearMap.congr_fun hs0_eq (K.chain.d 0 x)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h1 h2 h3
    rw [h1, h2, h3]; abel
  let seq : ∀ p, Data p := Nat.rec
    ⟨s0, hs0_supp, hcyc0⟩
    (fun p dp =>
      let h := hstep p dp.1 dp.2.1 dp.2.2
      ⟨Classical.choose h, (Classical.choose_spec h).1, by
        apply LinearMap.ext; intro x
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply, map_sub]
        have h1 := LinearMap.congr_fun (Φ.comm (p + 1)) x
        have h2 := LinearMap.congr_fun (Ψ.comm (p + 1)) x
        have h3 := LinearMap.congr_fun (Classical.choose_spec h).2 (K.chain.d (p + 1) x)
        have hdd := LinearMap.congr_fun (K.chain.d_comp_d p) x
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply] at h1 h2 h3 hdd
        rw [h1, h2, h3, hdd, map_zero, sub_zero]; abel⟩)
  refine ⟨{ h := fun p => (seq p).1
            comm_zero := fun x => LinearMap.congr_fun hs0_eq x
            comm_succ := fun p x => by
              have h := (Classical.choose_spec (hstep p (seq p).1 (seq p).2.1 (seq p).2.2)).2
              have hx := LinearMap.congr_fun h x
              simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply] at hx ⊢
              change (SingC X).d (p + 1) ((seq (p + 1)).1 x) + (seq p).1 (K.chain.d p x) =
                Φ.f (p + 1) x - Ψ.f (p + 1) x
              rw [hx]; abel }⟩
structure SimpMap {N : ℕ} (K' K : GeomSimp N) where
  toVert : Fin K'.numVerts → Fin K.numVerts
  maps_simp : ∀ σ ∈ K'.simplices, σ.image toVert ∈ K.simplices
namespace SimpMap
variable {N : ℕ} {K' K : GeomSimp N} (φ : SimpMap K' K)
theorem exists_chainMap (φ : SimpMap K' K) :
    ∃ (F : QChainMap K'.chain K.chain),
      (∀ p (τ : K'.Simp p) (η : K.Simp p),
        η ∈ (F.f p (Finsupp.single τ 1)).support → η.1 ⊆ τ.1.image φ.toVert) ∧
      (∀ (τ : K'.Simp 0), K.aug (F.f 0 (Finsupp.single τ 1)) = 1) := by
  let S : Finset (Fin K'.numVerts) → Finset (Finset (Fin K.numVerts)) :=
    fun τ => (τ.image φ.toVert).powerset.erase ∅
  have hsub : ∀ τ ∈ K'.simplices, S τ ⊆ K.simplices := by
    intro τ hτ η hη
    rcases Finset.mem_erase.mp hη with ⟨hη_ne, hη_pow⟩
    exact K.down_closed (τ.image φ.toVert) (φ.maps_simp τ hτ) η
      (Finset.mem_powerset.mp hη_pow) (Finset.nonempty_iff_ne_empty.mpr hη_ne)
  have hdown : ∀ τ ∈ K'.simplices, ∀ η ∈ S τ, ∀ ζ ⊆ η, ζ.Nonempty → ζ ∈ S τ := by
    intro τ _ η hη ζ hζ hζ_ne
    rcases Finset.mem_erase.mp hη with ⟨_, hη_pow⟩
    exact Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hζ_ne,
      Finset.mem_powerset.mpr (hζ.trans (Finset.mem_powerset.mp hη_pow))⟩
  have hmono : ∀ τ ∈ K'.simplices, ∀ η ⊆ τ, η.Nonempty → S η ⊆ S τ := by
    intro τ _ η hη _ ζ hζ
    rcases Finset.mem_erase.mp hζ with ⟨hζ_ne, hζ_pow⟩
    exact Finset.mem_erase.mpr ⟨hζ_ne, Finset.mem_powerset.mpr
      ((Finset.mem_powerset.mp hζ_pow).trans (Finset.image_subset_image hη))⟩
  have hcar : ∀ τ (hτ : τ ∈ K'.simplices),
      (K.Subcomplex (S τ) (hsub τ hτ) (hdown τ hτ)).carrier = K.geom (τ.image φ.toVert) := by
    intro τ hτ
    apply Set.Subset.antisymm
    · rintro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨η, hη, hxη⟩
      have hη_sub : η ⊆ τ.image φ.toVert := Finset.mem_powerset.mp (Finset.mem_erase.mp hη).2
      exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hη_sub)) hxη
    · intro x hx
      have hmem : τ.image φ.toVert ∈ S τ :=
        Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp ((K'.nonempty_mem τ hτ).image _),
          Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
      exact Set.mem_iUnion₂.mpr ⟨τ.image φ.toVert, hmem, hx⟩
  obtain ⟨F, hF_supp, hF_aug⟩ := exists_carrier_chainMap K' K S hsub hdown hmono
    (fun τ hτ => by rw [hcar τ hτ]; exact convex_convexHull ℝ _)
    (fun τ hτ => by
      rw [hcar τ hτ]
      obtain ⟨u, hu⟩ := K'.nonempty_mem τ hτ
      exact ⟨K.pos (φ.toVert u), subset_convexHull ℝ _ ⟨φ.toVert u, Finset.mem_image_of_mem _ hu, rfl⟩⟩)
  exact ⟨F, fun p τ η hη => Finset.mem_powerset.mp (Finset.mem_erase.mp (hF_supp p τ η hη)).2, hF_aug⟩
private lemma existsUnique_baryWeights (K' : GeomSimp N) {τ : Finset (Fin K'.numVerts)} (hτ : τ ∈ K'.simplices)
    {x : Fin N → ℝ} (hx : x ∈ K'.geom τ) :
    ∃! w : Fin K'.numVerts → ℝ,
      (∀ u, u ∉ τ → w u = 0) ∧
      (∀ u ∈ τ, 0 ≤ w u) ∧
      (∑ u ∈ τ, w u = 1) ∧
      (∑ u ∈ τ, w u • K'.pos u = x) := by
  have hpos : 0 < τ.card := Finset.card_pos.mpr (K'.nonempty_mem τ hτ)
  obtain ⟨p, hp⟩ : ∃ p, τ.card = p + 1 := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let τ' : K'.Simp p := ⟨τ, hτ, hp⟩
  have hx' : x ∈ Set.range (fun t : StdSimp p => (K'.affSimp τ' t).val) := by
    rw [K'.affSimp_range τ']; exact hx
  rcases hx' with ⟨t, ht⟩
  let e : Fin (p + 1) ≃ τ :=
    Equiv.ofBijective (fun j => ⟨K'.vert τ' j, K'.vert_mem τ' j⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun j₁ j₂ hj => (K'.vert_strictMono τ').injective (congr_arg Subtype.val hj),
         by rw [Fintype.card_fin, Fintype.card_coe, hp]⟩)
  let w0 : Fin K'.numVerts → ℝ := fun u => if hu : u ∈ τ then t.val (e.symm ⟨u, hu⟩) else 0
  refine ⟨w0, ⟨fun u hu => dif_neg hu, fun u hu => by dsimp only [w0]; rw [dif_pos hu]; exact t.property.1 _, ?_, ?_⟩, ?_⟩
  · calc ∑ u ∈ τ, w0 u
        = ∑ u : τ, t.val (e.symm u) := by
          rw [← Finset.sum_attach]; apply Finset.sum_congr rfl; intro u _; exact dif_pos u.2
      _ = ∑ j : Fin (p + 1), t.val j := Equiv.sum_comp e.symm (fun j => t.val j)
      _ = 1 := t.property.2
  · calc ∑ u ∈ τ, w0 u • K'.pos u
        = ∑ u : τ, t.val (e.symm u) • K'.pos u.1 := by
          rw [← Finset.sum_attach]; apply Finset.sum_congr rfl; intro u _; dsimp only [w0]; rw [dif_pos u.2]
      _ = ∑ j : Fin (p + 1), t.val j • K'.pos (K'.vert τ' j) := by
          refine (Equiv.sum_comp e (fun u : τ => t.val (e.symm u) • K'.pos u.1)).symm.trans ?_
          apply Finset.sum_congr rfl; intro j _; rw [e.symm_apply_apply]; rfl
      _ = x := ht
  · rintro w ⟨hw_out, hw_nn, hw_sum, hw_val⟩
    have hsum0 : ∑ u : τ, (w u.1 - w0 u.1) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_coe_sort τ w, Finset.sum_coe_sort τ w0, hw_sum]
      have h1 : ∑ u ∈ τ, w0 u = 1 := by
        calc ∑ u ∈ τ, w0 u = ∑ u : τ, t.val (e.symm u) := by
              rw [← Finset.sum_attach]; apply Finset.sum_congr rfl; intro u _; exact dif_pos u.2
          _ = ∑ j : Fin (p + 1), t.val j := Equiv.sum_comp e.symm (fun j => t.val j)
          _ = 1 := t.property.2
      rw [h1, sub_self]
    have hval0 : ∑ u : τ, (w u.1 - w0 u.1) • K'.pos u.1 = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [Finset.sum_coe_sort τ (fun u => w u • K'.pos u),
          Finset.sum_coe_sort τ (fun u => w0 u • K'.pos u), hw_val]
      have h2 : ∑ u ∈ τ, w0 u • K'.pos u = x := by
        calc ∑ u ∈ τ, w0 u • K'.pos u
            = ∑ u : τ, t.val (e.symm u) • K'.pos u.1 := by
              rw [← Finset.sum_attach]; apply Finset.sum_congr rfl; intro u _; dsimp only [w0]; rw [dif_pos u.2]
          _ = ∑ j : Fin (p + 1), t.val j • K'.pos (K'.vert τ' j) := by
              refine (Equiv.sum_comp e (fun u : τ => t.val (e.symm u) • K'.pos u.1)).symm.trans ?_
              apply Finset.sum_congr rfl; intro j _; rw [e.symm_apply_apply]; rfl
          _ = x := ht
      rw [h2, sub_self]
    have hzero := affineIndependent_iff.mp (K'.affineIndep τ hτ) Finset.univ
      (fun u : τ => w u.1 - w0 u.1) hsum0 hval0
    funext u
    by_cases hu : u ∈ τ
    · exact sub_eq_zero.mp (hzero ⟨u, hu⟩ (Finset.mem_univ _))
    · dsimp only [w0]; rw [hw_out u hu, dif_neg hu]
def realize (φ : SimpMap K' K) : C(K'.carrier, K.carrier) := by
  have hval_indep : ∀ (x : Fin N → ℝ) (τ₁ τ₂ : Finset (Fin K'.numVerts))
      (hτ₁ : τ₁ ∈ K'.simplices) (hτ₂ : τ₂ ∈ K'.simplices)
      (hx₁ : x ∈ K'.geom τ₁) (hx₂ : x ∈ K'.geom τ₂)
      (w₁ w₂ : Fin K'.numVerts → ℝ),
      (∀ u, u ∉ τ₁ → w₁ u = 0) → (∀ u ∈ τ₁, 0 ≤ w₁ u) → (∑ u ∈ τ₁, w₁ u = 1) → (∑ u ∈ τ₁, w₁ u • K'.pos u = x) →
      (∀ u, u ∉ τ₂ → w₂ u = 0) → (∀ u ∈ τ₂, 0 ≤ w₂ u) → (∑ u ∈ τ₂, w₂ u = 1) → (∑ u ∈ τ₂, w₂ u • K'.pos u = x) →
      ∑ u ∈ τ₁, w₁ u • K.pos (φ.toVert u) = ∑ u ∈ τ₂, w₂ u • K.pos (φ.toVert u) := by
    intro x τ₁ τ₂ hτ₁ hτ₂ hx₁ hx₂ w₁ w₂ h1o h1n h1s h1v h2o h2n h2s h2v
    have hx12 : x ∈ K'.geom (τ₁ ∩ τ₂) := by
      have hmem : x ∈ K'.geom τ₁ ∩ K'.geom τ₂ := ⟨hx₁, hx₂⟩
      dsimp only [geom] at hmem ⊢
      rw [K'.inter_face τ₁ hτ₁ τ₂ hτ₂] at hmem
      exact hmem
    have hne12 : (τ₁ ∩ τ₂).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [geom, h] at hx12
    have hτ12 : τ₁ ∩ τ₂ ∈ K'.simplices := K'.down_closed τ₁ hτ₁ (τ₁ ∩ τ₂) Finset.inter_subset_left hne12
    obtain ⟨w, ⟨hwo, hwn, hws, hwv⟩, _⟩ := existsUnique_baryWeights K' hτ12 hx12
    have hw_eq1 : w = w₁ := by
      apply (existsUnique_baryWeights K' hτ₁ hx₁).unique
      · refine ⟨fun u hu => hwo u (fun h => hu (Finset.mem_inter.mp h).1),
          fun u hu => by by_cases h : u ∈ τ₁ ∩ τ₂; exact hwn u h; rw [hwo u h],
          ?_, ?_⟩
        · rw [← Finset.sum_subset Finset.inter_subset_left (fun u _ hu => hwo u hu)]; exact hws
        · rw [← Finset.sum_subset Finset.inter_subset_left (fun u _ hu => by rw [hwo u hu, zero_smul])]; exact hwv
      · exact ⟨h1o, h1n, h1s, h1v⟩
    have hw_eq2 : w = w₂ := by
      apply (existsUnique_baryWeights K' hτ₂ hx₂).unique
      · refine ⟨fun u hu => hwo u (fun h => hu (Finset.mem_inter.mp h).2),
          fun u hu => by by_cases h : u ∈ τ₁ ∩ τ₂; exact hwn u h; rw [hwo u h],
          ?_, ?_⟩
        · rw [← Finset.sum_subset Finset.inter_subset_right (fun u _ hu => hwo u hu)]; exact hws
        · rw [← Finset.sum_subset Finset.inter_subset_right (fun u _ hu => by rw [hwo u hu, zero_smul])]; exact hwv
      · exact ⟨h2o, h2n, h2s, h2v⟩
    subst hw_eq1
    rw [← hw_eq2]
    calc ∑ u ∈ τ₁, w u • K.pos (φ.toVert u)
        = ∑ u ∈ τ₁ ∩ τ₂, w u • K.pos (φ.toVert u) :=
          (Finset.sum_subset Finset.inter_subset_left (fun u _ hu => by rw [hwo u hu, zero_smul])).symm
      _ = ∑ u ∈ τ₂, w u • K.pos (φ.toVert u) :=
          Finset.sum_subset Finset.inter_subset_right (fun u _ hu => by rw [hwo u hu, zero_smul])
  let evalOn : (x : K'.carrier) → K.carrier := fun x =>
    let hτ_ex := Set.mem_iUnion₂.mp x.property
    let τ := Classical.choose hτ_ex
    let hτ_spec := Classical.choose_spec hτ_ex
    let hτ : τ ∈ K'.simplices := Classical.choose hτ_spec
    let hxτ : x.val ∈ K'.geom τ := Classical.choose_spec hτ_spec
    let hw := existsUnique_baryWeights K' hτ hxτ
    let w := Classical.choose hw
    have hw_spec := (Classical.choose_spec hw).1
    ⟨∑ u ∈ τ, w u • K.pos (φ.toVert u),
     Set.mem_iUnion₂.mpr ⟨τ.image φ.toVert, φ.maps_simp τ hτ,
       (convex_convexHull ℝ _).sum_mem (fun u hu => hw_spec.2.1 u hu) hw_spec.2.2.1
         (fun u hu => subset_convexHull ℝ _ ⟨φ.toVert u, Finset.mem_image_of_mem _ hu, rfl⟩)⟩⟩
  have heval_on_simp : ∀ {p : ℕ} (τ : K'.Simp p) (t : StdSimp p),
      (evalOn (K'.affSimp τ t)).val = ∑ j : Fin (p + 1), t.val j • K.pos (φ.toVert (K'.vert τ j)) := by
    intro p τ t
    dsimp only [evalOn]
    set hτ_ex := Set.mem_iUnion₂.mp (K'.affSimp τ t).property
    set τ₁ := Classical.choose hτ_ex
    set hτ₁_spec := Classical.choose_spec hτ_ex
    set hτ₁ : τ₁ ∈ K'.simplices := Classical.choose hτ₁_spec
    set hx₁ : (K'.affSimp τ t).val ∈ K'.geom τ₁ := Classical.choose_spec hτ₁_spec
    set w₁ := Classical.choose (existsUnique_baryWeights K' hτ₁ hx₁)
    have hw₁ := (Classical.choose_spec (existsUnique_baryWeights K' hτ₁ hx₁)).1
    have hx₂ : (K'.affSimp τ t).val ∈ K'.geom τ.1 := by
      rw [← K'.affSimp_range τ]; exact Set.mem_range_self t
    let e : Fin (p + 1) ≃ τ.1 :=
      Equiv.ofBijective (fun j => ⟨K'.vert τ j, K'.vert_mem τ j⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun j₁ j₂ hj => (K'.vert_strictMono τ).injective (congr_arg Subtype.val hj),
           by rw [Fintype.card_fin, Fintype.card_coe, τ.2.2]⟩)
    let w₂ : Fin K'.numVerts → ℝ := fun u => if hu : u ∈ τ.1 then t.val (e.symm ⟨u, hu⟩) else 0
    have h2s : ∑ u ∈ τ.1, w₂ u = 1 := by
      calc ∑ u ∈ τ.1, w₂ u = ∑ u : τ.1, t.val (e.symm u) := by
            rw [← Finset.sum_attach]; apply Finset.sum_congr rfl; intro u _; exact dif_pos u.2
        _ = ∑ j : Fin (p + 1), t.val j := Equiv.sum_comp e.symm (fun j => t.val j)
        _ = 1 := t.property.2
    have h2v : ∑ u ∈ τ.1, w₂ u • K'.pos u = (K'.affSimp τ t).val := by
      calc ∑ u ∈ τ.1, w₂ u • K'.pos u = ∑ u : τ.1, t.val (e.symm u) • K'.pos u.1 := by
            rw [← Finset.sum_attach]; apply Finset.sum_congr rfl; intro u _; dsimp only [w₂]; rw [dif_pos u.2]
        _ = ∑ j : Fin (p + 1), t.val j • K'.pos (K'.vert τ j) := by
            refine (Equiv.sum_comp e (fun u : τ.1 => t.val (e.symm u) • K'.pos u.1)).symm.trans ?_
            apply Finset.sum_congr rfl; intro j _; rw [e.symm_apply_apply]; rfl
        _ = (K'.affSimp τ t).val := rfl
    have heq := hval_indep (K'.affSimp τ t).val τ₁ τ.1 hτ₁ τ.2.1 hx₁ hx₂ w₁ w₂
      hw₁.1 hw₁.2.1 hw₁.2.2.1 hw₁.2.2.2
      (fun u hu => dif_neg hu) (fun u hu => by dsimp only [w₂]; rw [dif_pos hu]; exact t.property.1 _) h2s h2v
    rw [heq]
    calc ∑ u ∈ τ.1, w₂ u • K.pos (φ.toVert u)
        = ∑ u : τ.1, t.val (e.symm u) • K.pos (φ.toVert u.1) := by
          rw [← Finset.sum_attach]; apply Finset.sum_congr rfl; intro u _; dsimp only [w₂]; rw [dif_pos u.2]
      _ = ∑ j : Fin (p + 1), t.val j • K.pos (φ.toVert (K'.vert τ j)) := by
          refine (Equiv.sum_comp e (fun u : τ.1 => t.val (e.symm u) • K.pos (φ.toVert u.1))).symm.trans ?_
          apply Finset.sum_congr rfl; intro j _; rw [e.symm_apply_apply]; rfl
  have hcont_on_simp : ∀ τ ∈ K'.simplices,
      ContinuousOn evalOn {x : K'.carrier | x.val ∈ K'.geom τ} := by
    intro τ hτ
    have hpos : 0 < τ.card := Finset.card_pos.mpr (K'.nonempty_mem τ hτ)
    obtain ⟨p, hp⟩ : ∃ p, τ.card = p + 1 := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    let τ' : K'.Simp p := ⟨τ, hτ, hp⟩
    have hStd_comp : CompactSpace (StdSimp p) := by
      change CompactSpace (stdSimplex ℝ (Fin (p + 1)))
      exact isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (p + 1)))
    have hemb : Topology.IsClosedEmbedding (K'.affSimp τ') :=
      (K'.affSimp τ').continuous.isClosedEmbedding (K'.affSimp_injective τ')
    have hrange_eq : Set.range (K'.affSimp τ') = {x : K'.carrier | x.val ∈ K'.geom τ} := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩; rw [← K'.affSimp_range τ']; exact Set.mem_range_self t
      · intro hx
        have hx' : x.val ∈ Set.range (fun t => (K'.affSimp τ' t).val) := by
          rw [K'.affSimp_range τ']; exact hx
        rcases hx' with ⟨t, ht⟩
        exact ⟨t, Subtype.ext ht⟩
    rw [← hrange_eq, continuousOn_iff_continuous_domRestrict]
    let e_eqv : StdSimp p ≃ Set.range (K'.affSimp τ') :=
      Equiv.ofInjective (K'.affSimp τ') (K'.affSimp_injective τ')
    have he_inv_cont : Continuous e_eqv.symm :=
      hemb.isEmbedding.continuous_iff.mpr (by
        have heq : (K'.affSimp τ') ∘ e_eqv.symm = Subtype.val := by
          funext x; exact congr_arg Subtype.val (e_eqv.apply_symm_apply x)
        rw [heq]; exact continuous_subtype_val)
    have hcomp_cont : Continuous (fun t : StdSimp p => evalOn (K'.affSimp τ' t)) := by
      refine Continuous.subtype_mk ?_ _
      have heq : (fun t : StdSimp p => (evalOn (K'.affSimp τ' t)).val) =
          fun t => ∑ j : Fin (p + 1), t.val j • K.pos (φ.toVert (K'.vert τ' j)) :=
        funext fun t => heval_on_simp τ' t
      rw [heq]
      exact continuous_finsetSum _ fun j _ =>
        ((continuous_apply j).comp continuous_subtype_val).smul continuous_const
    refine (hcomp_cont.comp he_inv_cont).congr fun x => ?_
    change evalOn (K'.affSimp τ' (e_eqv.symm x)) = evalOn x.val
    congr 1
    exact congr_arg Subtype.val (e_eqv.apply_symm_apply x)
  have hcont_finset : ∀ (s : Finset (Finset (Fin K'.numVerts))),
      s ⊆ K'.simplices →
      ContinuousOn evalOn (⋃ τ ∈ s, {x : K'.carrier | x.val ∈ K'.geom τ}) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [continuousOn_empty]
    | insert a s ha ih =>
      intro hs
      have ha_mem : a ∈ K'.simplices := hs (Finset.mem_insert_self a s)
      have hs_sub : s ⊆ K'.simplices := fun τ hτ => hs (Finset.mem_insert_of_mem hτ)
      have hunion : (⋃ τ ∈ insert a s, {x : K'.carrier | x.val ∈ K'.geom τ}) =
          {x : K'.carrier | x.val ∈ K'.geom a} ∪ (⋃ τ ∈ s, {x : K'.carrier | x.val ∈ K'.geom τ}) := by
        ext x; simp
      rw [hunion]
      apply ContinuousOn.union_of_isClosed (hcont_on_simp a ha_mem) (ih hs_sub)
      · exact (K'.isClosed_geom a).preimage continuous_subtype_val
      · have : (⋃ τ ∈ s, {x : K'.carrier | x.val ∈ K'.geom τ}) =
            ⋃ τ : s, {x : K'.carrier | x.val ∈ K'.geom τ.1} := by ext x; simp
        rw [this]
        exact isClosed_iUnion_of_finite fun τ => (K'.isClosed_geom τ.1).preimage continuous_subtype_val
  have huniv : (⋃ τ ∈ K'.simplices, {x : K'.carrier | x.val ∈ K'.geom τ}) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Set.mem_iUnion₂.mp x.property
  exact ⟨evalOn, continuousOn_univ.mp (huniv ▸ hcont_finset K'.simplices (Finset.Subset.refl _))⟩
lemma realize_mem_geom (φ : SimpMap K' K) {τ : Finset (Fin K'.numVerts)} (hτ : τ ∈ K'.simplices)
    (x : K'.carrier) (hx : x.val ∈ K'.geom τ) :
    (φ.realize x).val ∈ K.geom (τ.image φ.toVert) := by
  have hpos : 0 < τ.card := Finset.card_pos.mpr (K'.nonempty_mem τ hτ)
  obtain ⟨p, hp⟩ : ∃ p, τ.card = p + 1 := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let τ' : K'.Simp p := ⟨τ, hτ, hp⟩
  have hx' : x.val ∈ Set.range (fun t : StdSimp p => (K'.affSimp τ' t).val) := by
    rw [K'.affSimp_range τ']; exact hx
  rcases hx' with ⟨t, ht⟩
  have hxt : x = K'.affSimp τ' t := Subtype.ext ht.symm
  subst hxt
  dsimp only [realize, ContinuousMap.coe_mk]
  set hτ_ex := Set.mem_iUnion₂.mp (K'.affSimp τ' t).property
  set τ₁ := Classical.choose hτ_ex
  set hτ₁_spec := Classical.choose_spec hτ_ex
  set hτ₁ : τ₁ ∈ K'.simplices := Classical.choose hτ₁_spec
  set hx₁ : (K'.affSimp τ' t).val ∈ K'.geom τ₁ := Classical.choose_spec hτ₁_spec
  set w₁ := Classical.choose (existsUnique_baryWeights K' hτ₁ hx₁)
  have hw₁ := (Classical.choose_spec (existsUnique_baryWeights K' hτ₁ hx₁)).1
  have hx12 : (K'.affSimp τ' t).val ∈ K'.geom (τ₁ ∩ τ) := by
    have hmem : (K'.affSimp τ' t).val ∈ K'.geom τ₁ ∩ K'.geom τ := ⟨hx₁, hx⟩
    dsimp only [geom] at hmem ⊢
    rw [K'.inter_face τ₁ hτ₁ τ hτ] at hmem
    exact hmem
  have hne12 : (τ₁ ∩ τ).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [geom, h] at hx12
  have hτ12 : τ₁ ∩ τ ∈ K'.simplices := K'.down_closed τ₁ hτ₁ (τ₁ ∩ τ) Finset.inter_subset_left hne12
  obtain ⟨w, ⟨hwo, hwn, hws, hwv⟩, _⟩ := existsUnique_baryWeights K' hτ12 hx12
  have hw_eq1 : w = w₁ := by
    apply (existsUnique_baryWeights K' hτ₁ hx₁).unique
    · refine ⟨fun u hu => hwo u (fun h => hu (Finset.mem_inter.mp h).1),
        fun u hu => by by_cases h : u ∈ τ₁ ∩ τ; exact hwn u h; rw [hwo u h],
        by rw [← Finset.sum_subset Finset.inter_subset_left (fun u _ hu => hwo u hu)]; exact hws,
        by rw [← Finset.sum_subset Finset.inter_subset_left (fun u _ hu => by rw [hwo u hu, zero_smul])]; exact hwv⟩
    · exact hw₁
  change ∑ u ∈ τ₁, w₁ u • K.pos (φ.toVert u) ∈ K.geom (τ.image φ.toVert)
  rw [← hw_eq1, ← Finset.sum_subset Finset.inter_subset_left (fun u _ hu => by rw [hwo u hu, zero_smul])]
  exact (convex_convexHull ℝ _).sum_mem (fun u hu => hwn u hu) hws
    (fun u hu => subset_convexHull ℝ _ ⟨φ.toVert u, Finset.mem_image_of_mem _ (Finset.mem_inter.mp hu).2, rfl⟩)
end SimpMap
def openStar (K : GeomSimp N) (v : Fin K.numVerts) : Set K.carrier :=
  (⋃ σ ∈ K.simplices.filter (fun σ => v ∉ σ), {x : K.carrier | x.val ∈ K.geom σ})ᶜ
lemma isOpen_openStar (K : GeomSimp N) (v : Fin K.numVerts) : IsOpen (K.openStar v) := by
  rw [openStar]
  apply isOpen_compl_iff.mpr
  have : (⋃ σ ∈ K.simplices.filter (fun σ => v ∉ σ), {x : K.carrier | x.val ∈ K.geom σ}) =
      ⋃ σ : K.simplices.filter (fun σ => v ∉ σ), {x : K.carrier | x.val ∈ K.geom σ.1} := by
    ext x; simp
  rw [this]
  exact isClosed_iUnion_of_finite fun σ => (K.isClosed_geom σ.1).preimage continuous_subtype_val
lemma exists_minSimp (K : GeomSimp N) (x : K.carrier) :
    ∃ σ : Finset (Fin K.numVerts), σ ∈ K.simplices ∧ x.val ∈ K.geom σ ∧
      ∀ τ ∈ K.simplices, x.val ∈ K.geom τ → σ ⊆ τ := by
  let Sx : Finset (Finset (Fin K.numVerts)) := K.simplices.filter (fun σ => x.val ∈ K.geom σ)
  have hne : Sx.Nonempty := by
    rcases Set.mem_iUnion₂.mp x.property with ⟨σ, hσ, hxσ⟩
    exact ⟨σ, Finset.mem_filter.mpr ⟨hσ, hxσ⟩⟩
  obtain ⟨σ, hσ_flt, hσ_min⟩ := Finset.exists_min_image Sx Finset.card hne
  rcases Finset.mem_filter.mp hσ_flt with ⟨hσ_mem, hxσ⟩
  refine ⟨σ, hσ_mem, hxσ, fun τ hτ hxτ => ?_⟩
  have hx12 : x.val ∈ K.geom (σ ∩ τ) := by
    have hmem : x.val ∈ K.geom σ ∩ K.geom τ := ⟨hxσ, hxτ⟩
    dsimp only [geom] at hmem ⊢
    rw [K.inter_face σ hσ_mem τ hτ] at hmem
    exact hmem
  have hne12 : (σ ∩ τ).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [geom, h] at hx12
  have h12_mem : σ ∩ τ ∈ Sx :=
    Finset.mem_filter.mpr ⟨K.down_closed σ hσ_mem (σ ∩ τ) Finset.inter_subset_left hne12, hx12⟩
  have hcard_le : σ.card ≤ (σ ∩ τ).card := hσ_min (σ ∩ τ) h12_mem
  have heq : σ ∩ τ = σ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard_le
  exact heq ▸ Finset.inter_subset_right
lemma mem_openStar_iff (K : GeomSimp N) (v : Fin K.numVerts) (x : K.carrier) :
    x ∈ K.openStar v ↔ ∀ τ ∈ K.simplices, x.val ∈ K.geom τ → v ∈ τ := by
  simp only [openStar, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_filter, Set.mem_ofPred_eq]
  push Not
  constructor
  · intro h τ hτ hxτ; by_contra hv; exact h τ ⟨hτ, hv⟩ hxτ
  · intro h τ ⟨hτ, hv⟩ hxτ; exact hv (h τ hτ hxτ)
lemma iUnion_openStar (K : GeomSimp N) : ⋃ v : Fin K.numVerts, K.openStar v = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨σ, hσ, hxσ, hmin⟩ := K.exists_minSimp x
  obtain ⟨v, hv⟩ := K.nonempty_mem σ hσ
  refine ⟨v, (K.mem_openStar_iff v x).mpr fun τ hτ hxτ => hmin τ hτ hxτ hv⟩
theorem exists_simpApprox (K K' : GeomSimp N)
    (g : C(K'.carrier, K.carrier))
    (ε : ℝ) (hε : 0 < ε)
    (hleb : ∀ x : K'.carrier, ∃ v : Fin K.numVerts,
      ∀ y : K'.carrier, dist x.val y.val < ε → g y ∈ K.openStar v)
    (hmesh : ∀ τ ∈ K'.simplices, ∀ x ∈ K'.geom τ, ∀ y ∈ K'.geom τ, dist x y < ε / 2)
    (hnonemptyK : Nonempty (Fin K.numVerts)) :
    ∃ (φ : SimpMap K' K),
      Nonempty (ContinuousMap.Homotopy φ.realize g) ∧
      (∀ τ ∈ K'.simplices, ∀ u ∈ τ, ∀ (x : K'.carrier), x.val ∈ K'.geom τ →
        g x ∈ K.openStar (φ.toVert u)) := by
  have hv_pick : ∀ u : Fin K'.numVerts, ∃ v : Fin K.numVerts,
      ∀ τ ∈ K'.simplices, u ∈ τ → ∀ x : K'.carrier, x.val ∈ K'.geom τ → g x ∈ K.openStar v := by
    intro u
    by_cases hu : ∃ τ ∈ K'.simplices, u ∈ τ
    · rcases hu with ⟨τ₀, hτ₀, hu₀⟩
      have hpos_mem : K'.pos u ∈ K'.carrier :=
        Set.mem_iUnion₂.mpr ⟨τ₀, hτ₀, subset_convexHull ℝ _ ⟨u, hu₀, rfl⟩⟩
      obtain ⟨v, hv⟩ := hleb ⟨K'.pos u, hpos_mem⟩
      refine ⟨v, fun τ hτ huτ x hx => hv x ?_⟩
      have hposτ : K'.pos u ∈ K'.geom τ := subset_convexHull ℝ _ ⟨u, huτ, rfl⟩
      exact lt_trans (hmesh τ hτ (K'.pos u) hposτ x.val hx) (half_lt_self hε)
    · obtain ⟨v₀⟩ := hnonemptyK
      exact ⟨v₀, fun τ hτ huτ => (hu ⟨τ, hτ, huτ⟩).elim⟩
  let toVert : Fin K'.numVerts → Fin K.numVerts := fun u => Classical.choose (hv_pick u)
  have hstar : ∀ τ ∈ K'.simplices, ∀ u ∈ τ, ∀ x : K'.carrier, x.val ∈ K'.geom τ →
      g x ∈ K.openStar (toVert u) := fun τ hτ u hu x hx =>
    Classical.choose_spec (hv_pick u) τ hτ hu x hx
  have hmaps : ∀ τ ∈ K'.simplices, τ.image toVert ∈ K.simplices := by
    intro τ hτ
    obtain ⟨u₀, hu₀⟩ := K'.nonempty_mem τ hτ
    let x₀ : K'.carrier := ⟨K'.pos u₀, Set.mem_iUnion₂.mpr ⟨τ, hτ, subset_convexHull ℝ _ ⟨u₀, hu₀, rfl⟩⟩⟩
    obtain ⟨σ, hσ, hgx, hmin⟩ := K.exists_minSimp (g x₀)
    have hsub : τ.image toVert ⊆ σ := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      exact (K.mem_openStar_iff (toVert u) (g x₀)).mp
        (hstar τ hτ u hu x₀ (subset_convexHull ℝ _ ⟨u₀, hu₀, rfl⟩)) σ hσ hgx
    exact K.down_closed σ hσ (τ.image toVert) hsub ((K'.nonempty_mem τ hτ).image _)
  let φ : SimpMap K' K := ⟨toVert, hmaps⟩
  have hseg : ∀ (s : unitInterval) (x : K'.carrier),
      (1 - (s : ℝ)) • (φ.realize x).val + (s : ℝ) • (g x).val ∈ K.carrier := by
    intro s x
    rcases Set.mem_iUnion₂.mp x.property with ⟨τ, hτ, hxτ⟩
    obtain ⟨σ, hσ, hgx, _⟩ := K.exists_minSimp (g x)
    have hsub : τ.image toVert ⊆ σ := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      exact (K.mem_openStar_iff (toVert u) (g x)).mp (hstar τ hτ u hu x hxτ) σ hσ hgx
    have hφx : (φ.realize x).val ∈ K.geom σ :=
      convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hsub)) (φ.realize_mem_geom hτ x hxτ)
    exact Set.mem_iUnion₂.mpr ⟨σ, hσ,
      convex_convexHull ℝ _ hφx hgx (sub_nonneg.mpr s.property.2) s.property.1 (by ring)⟩
  refine ⟨φ, ⟨{
    toFun := fun sx => ⟨(1 - (sx.1 : ℝ)) • (φ.realize sx.2).val + (sx.1 : ℝ) • (g sx.2).val, hseg sx.1 sx.2⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have hs : Continuous (fun sx : unitInterval × K'.carrier => (sx.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have h1 : Continuous (fun sx : unitInterval × K'.carrier => (φ.realize sx.2).val) :=
        continuous_subtype_val.comp (φ.realize.continuous.comp continuous_snd)
      have h2 : Continuous (fun sx : unitInterval × K'.carrier => (g sx.2).val) :=
        continuous_subtype_val.comp (g.continuous.comp continuous_snd)
      exact ((continuous_const.sub hs).smul h1).add (hs.smul h2)
    map_zero_left := fun x => by apply Subtype.ext; simp
    map_one_left := fun x => by apply Subtype.ext; simp }⟩, hstar⟩
end GeomSimp
open GeomSimp
def gridCube {N : ℕ} (h : ℝ) (z : Fin N → ℤ) : Set (Fin N → ℝ) :=
  {x | ∀ k, h * (z k : ℝ) ≤ x k ∧ x k ≤ h * ((z k : ℝ) + 1)}
def freudSlice {N : ℕ} (y : Fin N → ℝ) (t : ℝ) : Fin N → ℤ :=
  fun k => Int.ceil (y k - t)
def IsFreudSimpIn {N : ℕ} (z : Fin N → ℤ) (s : Finset (Fin N → ℤ)) : Prop :=
  s.Nonempty ∧
  (∀ w ∈ s, ∀ k, w k = z k ∨ w k = z k + 1) ∧
  (∀ w₁ ∈ s, ∀ w₂ ∈ s, w₁ ≤ w₂ ∨ w₂ ≤ w₁)
lemma hermite_ceil_identity (α : ℝ) (m : ℕ) (hm : 0 < m) :
    Int.ceil ((m : ℝ) * α) = ∑ r : Fin m, Int.ceil (α - (r.val : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set n : ℤ := Int.ceil ((m : ℝ) * α)
  have hn_lt : (n : ℝ) - 1 < (m : ℝ) * α := by
    have := Int.ceil_lt_add_one ((m : ℝ) * α); linarith
  have hn_le : (m : ℝ) * α ≤ (n : ℝ) := Int.le_ceil _
  set q : ℤ := (n - 1) / (m : ℤ)
  set j : ℤ := (n - 1) % (m : ℤ)
  have hm_int : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have hj_nn : 0 ≤ j := Int.emod_nonneg (n - 1) hm_int.ne'
  have hj_lt : j < (m : ℤ) := Int.emod_lt_of_pos (n - 1) hm_int
  have hdiv : (m : ℤ) * q + j = n - 1 := by dsimp only [q, j]; exact Int.mul_ediv_add_emod (n - 1) (m : ℤ)
  have hdivR : (m : ℝ) * (q : ℝ) + (j : ℝ) = (n : ℝ) - 1 := by exact_mod_cast hdiv
  have hterm : ∀ r : Fin m,
      Int.ceil (α - (r.val : ℝ) / (m : ℝ)) = if (r.val : ℤ) ≤ j then q + 1 else q := by
    intro r
    split_ifs with hr
    · rw [Int.ceil_eq_iff]
      have hrR : (r.val : ℝ) ≤ (j : ℝ) := by exact_mod_cast hr
      have hr_nn : (0 : ℝ) ≤ (r.val : ℝ) := by positivity
      have hj_le : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hj_lt)
      constructor
      · push_cast
        have h1 : (m : ℝ) * (q : ℝ) < (m : ℝ) * α - (r.val : ℝ) := by linarith
        have h2 : (m : ℝ) * (q : ℝ) < (m : ℝ) * (α - (r.val : ℝ) / (m : ℝ)) := by
          rw [mul_sub, mul_div_cancel₀ _ hm_pos.ne']; exact h1
        have h3 := lt_of_mul_lt_mul_left h2 hm_pos.le
        linarith
      · push_cast
        have h1 : (m : ℝ) * α - (r.val : ℝ) ≤ (m : ℝ) * ((q : ℝ) + 1) := by linarith
        have h2 : (m : ℝ) * (α - (r.val : ℝ) / (m : ℝ)) ≤ (m : ℝ) * ((q : ℝ) + 1) := by
          rw [mul_sub, mul_div_cancel₀ _ hm_pos.ne']; exact h1
        exact le_of_mul_le_mul_left h2 hm_pos
    · rw [Int.ceil_eq_iff]
      push Not at hr
      have hr_gt : (j : ℝ) + 1 ≤ (r.val : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hr)
      have hr_lt : (r.val : ℝ) < (m : ℝ) := by exact_mod_cast r.isLt
      constructor
      · have hj_nnR : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_nn
        have h1 : (m : ℝ) * ((q : ℝ) - 1) < (m : ℝ) * α - (r.val : ℝ) := by
          have hexp : (m : ℝ) * ((q : ℝ) - 1) = (m : ℝ) * (q : ℝ) - (m : ℝ) := by ring
          linarith
        have h2 : (m : ℝ) * ((q : ℝ) - 1) < (m : ℝ) * (α - (r.val : ℝ) / (m : ℝ)) := by
          rw [mul_sub (m : ℝ) α, mul_div_cancel₀ _ hm_pos.ne']; exact h1
        exact lt_of_mul_lt_mul_left h2 hm_pos.le
      · have h1 : (m : ℝ) * α - (r.val : ℝ) ≤ (m : ℝ) * (q : ℝ) := by linarith
        have h2 : (m : ℝ) * (α - (r.val : ℝ) / (m : ℝ)) ≤ (m : ℝ) * (q : ℝ) := by
          rw [mul_sub, mul_div_cancel₀ _ hm_pos.ne']; exact h1
        exact le_of_mul_le_mul_left h2 hm_pos
  simp_rw [hterm]
  have hsplit : ∑ r : Fin m, (if (r.val : ℤ) ≤ j then q + 1 else q) =
      (∑ r : Fin m, q) + ∑ r ∈ Finset.univ.filter (fun r : Fin m => (r.val : ℤ) ≤ j), (1 : ℤ) := by
    rw [Finset.sum_ite, Finset.sum_add_distrib]
    have hq_all : ∑ r ∈ Finset.univ.filter (fun r : Fin m => (r.val : ℤ) ≤ j), q +
        ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ (r.val : ℤ) ≤ j), q = ∑ r : Fin m, q :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    linarith
  rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : ((Finset.univ.filter (fun r : Fin m => (r.val : ℤ) ≤ j)).card : ℤ) = j + 1 := by
    have hnat : (Finset.univ.filter (fun r : Fin m => (r.val : ℤ) ≤ j)).card = j.toNat + 1 := by
      have hj_nat_lt : j.toNat < m := by omega
      have hbi : Finset.univ.filter (fun r : Fin m => (r.val : ℤ) ≤ j) =
          (Finset.range (j.toNat + 1)).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
          Finset.mem_range, Subtype.exists]
        constructor
        · intro hr; exact ⟨r.val, by omega, Fin.ext rfl⟩
        · rintro ⟨a, ha, rfl⟩; change (a : ℤ) ≤ j; omega
      rw [hbi, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congr_arg Fin.val h)),
          Finset.card_attach, Finset.card_range]
    omega
  rw [hcard]; linarith
lemma freudSlice_eq_of_chain {N : ℕ} {z : Fin N → ℤ} {s : Finset (Fin N → ℤ)}
    (hs : IsFreudSimpIn z s) {w : (Fin N → ℤ) → ℝ}
    (hw_pos : ∀ v ∈ s, 0 < w v) (hw_sum : ∑ v ∈ s, w v = 1)
    {v : Fin N → ℤ} (hv : v ∈ s) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hta : ∑ u ∈ s.filter (fun u => v < u), w u ≤ t)
    (htb : t < (∑ u ∈ s.filter (fun u => v < u), w u) + w v) :
    freudSlice (∑ u ∈ s, w u • (fun k => (u k : ℝ))) t = v := by
  funext k
  set yk : ℝ := (∑ u ∈ s, w u • (fun k => (u k : ℝ))) k
  have hyk_eq : yk = ∑ u ∈ s, w u * (u k : ℝ) := by
    simp [yk, Finset.sum_apply, smul_eq_mul]
  have hyk_ge : (z k : ℝ) ≤ yk := by
    rw [hyk_eq]
    calc (z k : ℝ) = ∑ u ∈ s, w u * (z k : ℝ) := by rw [← Finset.sum_mul, hw_sum, one_mul]
      _ ≤ ∑ u ∈ s, w u * (u k : ℝ) := Finset.sum_le_sum fun u hu => by
          apply mul_le_mul_of_nonneg_left _ (hw_pos u hu).le
          rcases hs.2.1 u hu k with h | h <;> simp [h]
  have hyk_le : yk ≤ (z k : ℝ) + 1 := by
    rw [hyk_eq]
    calc ∑ u ∈ s, w u * (u k : ℝ)
        ≤ ∑ u ∈ s, w u * ((z k : ℝ) + 1) := Finset.sum_le_sum fun u hu => by
          apply mul_le_mul_of_nonneg_left _ (hw_pos u hu).le
          rcases hs.2.1 u hu k with h | h <;> simp [h]
      _ = (z k : ℝ) + 1 := by rw [← Finset.sum_mul, hw_sum, one_mul]
  change Int.ceil (yk - t) = v k
  rw [Int.ceil_eq_iff]
  rcases hs.2.1 v hv k with hvk | hvk
  ·
    rw [hvk]
    have hle_a : yk ≤ (z k : ℝ) + ∑ u ∈ s.filter (fun u => v < u), w u := by
      rw [hyk_eq, ← Finset.sum_filter_add_sum_filter_not s (fun u => v < u)]
      have h1 : ∑ u ∈ s.filter (fun u => v < u), w u * (u k : ℝ) ≤
          ∑ u ∈ s.filter (fun u => v < u), w u * ((z k : ℝ) + 1) :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
          (by rcases hs.2.1 u (Finset.mem_filter.mp hu).1 k with h | h <;> simp [h])
          (hw_pos u (Finset.mem_filter.mp hu).1).le
      have h2 : ∑ u ∈ s.filter (fun u => ¬ v < u), w u * (u k : ℝ) =
          ∑ u ∈ s.filter (fun u => ¬ v < u), w u * (z k : ℝ) := by
        apply Finset.sum_congr rfl; intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu_mem, hu_nlt⟩
        have hle : u ≤ v := by
          rcases hs.2.2 u hu_mem v hv with h | h
          · exact h
          · by_cases heq : v = u
            · exact heq ▸ le_rfl
            · exact (hu_nlt (lt_of_le_of_ne h heq)).elim
        have huk : u k = z k := by
          have h1' : u k ≤ z k := hvk ▸ hle k
          rcases hs.2.1 u hu_mem k with h | h <;> omega
        rw [huk]
      have hsum_split : ∑ u ∈ s.filter (fun u => v < u), w u +
          ∑ u ∈ s.filter (fun u => ¬ v < u), w u = 1 := by
        rw [Finset.sum_filter_add_sum_filter_not]; exact hw_sum
      have h1' : ∑ u ∈ s.filter (fun u => v < u), w u * ((z k : ℝ) + 1) =
          (∑ u ∈ s.filter (fun u => v < u), w u) * ((z k : ℝ) + 1) := (Finset.sum_mul _ _ _).symm
      have h2' : ∑ u ∈ s.filter (fun u => ¬ v < u), w u * (z k : ℝ) =
          (∑ u ∈ s.filter (fun u => ¬ v < u), w u) * (z k : ℝ) := (Finset.sum_mul _ _ _).symm
      have hlin : (∑ u ∈ s.filter (fun u => v < u), w u) * ((z k : ℝ) + 1) +
          (∑ u ∈ s.filter (fun u => ¬ v < u), w u) * (z k : ℝ) =
          (z k : ℝ) + ∑ u ∈ s.filter (fun u => v < u), w u := by
        linear_combination (z k : ℝ) * hsum_split
      linarith
    exact ⟨by linarith, by linarith⟩
  ·
    rw [hvk]
    have hge_b : (z k : ℝ) + (∑ u ∈ s.filter (fun u => v < u), w u) + w v ≤ yk := by
      rw [hyk_eq, ← Finset.sum_filter_add_sum_filter_not s (fun u => v ≤ u)]
      have h1 : ∑ u ∈ s.filter (fun u => v ≤ u), w u * (u k : ℝ) =
          ∑ u ∈ s.filter (fun u => v ≤ u), w u * ((z k : ℝ) + 1) := by
        apply Finset.sum_congr rfl; intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu_mem, hle⟩
        have huk : u k = z k + 1 := by
          have h1' : z k + 1 ≤ u k := hvk ▸ hle k
          rcases hs.2.1 u hu_mem k with h | h <;> omega
        rw [huk]; push_cast; rfl
      have h2 : ∑ u ∈ s.filter (fun u => ¬ v ≤ u), w u * (z k : ℝ) ≤
          ∑ u ∈ s.filter (fun u => ¬ v ≤ u), w u * (u k : ℝ) :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
          (by rcases hs.2.1 u (Finset.mem_filter.mp hu).1 k with h | h <;> simp [h])
          (hw_pos u (Finset.mem_filter.mp hu).1).le
      have hle_eq : s.filter (fun u => v ≤ u) = insert v (s.filter (fun u => v < u)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hu, hle⟩
          by_cases h : u = v; · left; exact h
          · right; exact ⟨hu, lt_of_le_of_ne hle (Ne.symm h)⟩
        · rintro (rfl | ⟨hu, hlt⟩)
          · exact ⟨hv, le_rfl⟩
          · exact ⟨hu, hlt.le⟩
      have hv_nmem : v ∉ s.filter (fun u => v < u) := by simp
      have hsum_le : ∑ u ∈ s.filter (fun u => v ≤ u), w u =
          w v + ∑ u ∈ s.filter (fun u => v < u), w u := by
        rw [hle_eq, Finset.sum_insert hv_nmem]
      have hsum_split : ∑ u ∈ s.filter (fun u => v ≤ u), w u +
          ∑ u ∈ s.filter (fun u => ¬ v ≤ u), w u = 1 := by
        rw [Finset.sum_filter_add_sum_filter_not]; exact hw_sum
      have h1' : ∑ u ∈ s.filter (fun u => v ≤ u), w u * ((z k : ℝ) + 1) =
          (∑ u ∈ s.filter (fun u => v ≤ u), w u) * ((z k : ℝ) + 1) := (Finset.sum_mul _ _ _).symm
      have h2' : ∑ u ∈ s.filter (fun u => ¬ v ≤ u), w u * (z k : ℝ) =
          (∑ u ∈ s.filter (fun u => ¬ v ≤ u), w u) * (z k : ℝ) := (Finset.sum_mul _ _ _).symm
      have hlin : (∑ u ∈ s.filter (fun u => v ≤ u), w u) * ((z k : ℝ) + 1) +
          (∑ u ∈ s.filter (fun u => ¬ v ≤ u), w u) * (z k : ℝ) =
          (z k : ℝ) + ∑ u ∈ s.filter (fun u => v ≤ u), w u := by
        linear_combination (z k : ℝ) * hsum_split
      linarith
    push_cast
    exact ⟨by linarith, by linarith⟩
lemma freudSlice_mem_of_chain {N : ℕ} {z : Fin N → ℤ} {s : Finset (Fin N → ℤ)}
    (hs : IsFreudSimpIn z s) {w : (Fin N → ℤ) → ℝ}
    (hw_pos : ∀ v ∈ s, 0 < w v) (hw_sum : ∑ v ∈ s, w v = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ v ∈ s, freudSlice (∑ u ∈ s, w u • (fun k => (u k : ℝ))) t = v := by
  let a : (Fin N → ℤ) → ℝ := fun v => ∑ u ∈ s.filter (fun u => v < u), w u
  have hmax_ex : ∃ vmax ∈ s, ∀ u ∈ s, u ≤ vmax := by
    obtain ⟨vmax, hvmax, hmax⟩ := Finset.exists_max_image s (fun u => ∑ k, u k) hs.1
    refine ⟨vmax, hvmax, fun u hu => ?_⟩
    rcases hs.2.2 u hu vmax hvmax with h | h
    · exact h
    · have hle := hmax u hu
      have heq : ∀ k, vmax k = u k := by
        by_contra hne; push Not at hne
        obtain ⟨k₀, hk₀⟩ := hne
        have hlt : vmax k₀ < u k₀ := lt_of_le_of_ne (h k₀) hk₀
        have hsum_lt : ∑ k, vmax k < ∑ k, u k :=
          Finset.sum_lt_sum (fun k _ => h k) ⟨k₀, Finset.mem_univ k₀, hlt⟩
        omega
      exact (funext heq) ▸ le_rfl
  obtain ⟨vmax, hvmax, hvmax_top⟩ := hmax_ex
  have ha_vmax : a vmax = 0 := by
    apply Finset.sum_eq_zero; intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_mem, hlt⟩
    exact absurd (hvmax_top u hu_mem) (not_le_of_gt hlt)
  let S_le := s.filter (fun v => a v ≤ t)
  have hSle_ne : S_le.Nonempty := ⟨vmax, Finset.mem_filter.mpr ⟨hvmax, ha_vmax ▸ ht0.le⟩⟩
  obtain ⟨v₀, hv₀_flt, hv₀_max⟩ := Finset.exists_max_image S_le a hSle_ne
  rcases Finset.mem_filter.mp hv₀_flt with ⟨hv₀_mem, hv₀_le⟩
  refine ⟨v₀, hv₀_mem, freudSlice_eq_of_chain hs hw_pos hw_sum hv₀_mem ht0 ht1 hv₀_le ?_⟩
  let S_lt := s.filter (fun u => u < v₀)
  by_cases hSlt : S_lt.Nonempty
  ·
    obtain ⟨v₁, hv₁_flt, hv₁_max⟩ := Finset.exists_max_image S_lt (fun u => ∑ k, u k) hSlt
    rcases Finset.mem_filter.mp hv₁_flt with ⟨hv₁_mem, hv₁_lt⟩
    have hv₁_top : ∀ u ∈ S_lt, u ≤ v₁ := by
      intro u hu
      rcases hs.2.2 u (Finset.mem_filter.mp hu).1 v₁ hv₁_mem with h | h
      · exact h
      · have hle := hv₁_max u hu
        have heq : ∀ k, v₁ k = u k := by
          by_contra hne; push Not at hne
          obtain ⟨k₀, hk₀⟩ := hne
          have hlt := lt_of_le_of_ne (h k₀) hk₀
          have := Finset.sum_lt_sum (fun k _ => h k) ⟨k₀, Finset.mem_univ k₀, hlt⟩
          omega
        exact (funext heq) ▸ le_rfl
    have hflt_eq : s.filter (fun u => v₁ < u) = insert v₀ (s.filter (fun u => v₀ < u)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hu_mem, hlt⟩
        rcases hs.2.2 u hu_mem v₀ hv₀_mem with hle | hge
        · by_cases heq : u = v₀
          · left; exact heq
          · have : u ≤ v₁ := hv₁_top u (Finset.mem_filter.mpr ⟨hu_mem, lt_of_le_of_ne hle heq⟩)
            exact absurd this (not_le_of_gt hlt)
        · by_cases heq : u = v₀
          · left; exact heq
          · right; exact ⟨hu_mem, lt_of_le_of_ne hge (Ne.symm heq)⟩
      · rintro (rfl | ⟨hu_mem, hlt⟩)
        · exact ⟨hv₀_mem, hv₁_lt⟩
        · exact ⟨hu_mem, lt_trans hv₁_lt hlt⟩
    have ha_v1 : a v₁ = a v₀ + w v₀ := by
      dsimp only [a]; rw [hflt_eq, Finset.sum_insert (by simp)]; ring
    by_contra hge
    push Not at hge
    have hv₁_in : v₁ ∈ S_le := Finset.mem_filter.mpr ⟨hv₁_mem, ha_v1 ▸ hge⟩
    have := hv₀_max v₁ hv₁_in
    linarith [hw_pos v₀ hv₀_mem]
  ·
    have hall : s = insert v₀ (s.filter (fun u => v₀ < u)) := by
      ext u; simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro hu
        by_cases heq : u = v₀
        · left; exact heq
        · right; refine ⟨hu, ?_⟩
          rcases hs.2.2 u hu v₀ hv₀_mem with hle | hge
          · exfalso; exact hSlt ⟨u, Finset.mem_filter.mpr ⟨hu, lt_of_le_of_ne hle heq⟩⟩
          · exact lt_of_le_of_ne hge (Ne.symm heq)
      · rintro (rfl | ⟨hu, _⟩); exact hv₀_mem; exact hu
    have hsum1 : a v₀ + w v₀ = 1 := by
      rw [← hw_sum, hall, Finset.sum_insert (by simp)]; dsimp only [a]; ring
    linarith
lemma freud_posSupport_iff {N : ℕ} {z : Fin N → ℤ} {s : Finset (Fin N → ℤ)}
    (hs : IsFreudSimpIn z s) {w : (Fin N → ℤ) → ℝ}
    (hw_pos : ∀ v ∈ s, 0 < w v) (hw_sum : ∑ v ∈ s, w v = 1) (v : Fin N → ℤ) :
    v ∈ s ↔ ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      ∀ t ∈ Set.Ioo a b, freudSlice (∑ u ∈ s, w u • (fun k => (u k : ℝ))) t = v := by
  constructor
  · intro hv
    let a := ∑ u ∈ s.filter (fun u => v < u), w u
    let b := a + w v
    have ha0 : 0 ≤ a := Finset.sum_nonneg fun u hu => (hw_pos u (Finset.mem_filter.mp hu).1).le
    have hab : a < b := lt_add_of_pos_right a (hw_pos v hv)
    have hb1 : b ≤ 1 := by
      have hsub : insert v (s.filter (fun u => v < u)) ⊆ s := by
        intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hv
        · exact (Finset.mem_filter.mp hu').1
      calc b = ∑ u ∈ insert v (s.filter (fun u => v < u)), w u := by
            rw [Finset.sum_insert (by simp)]; ring
        _ ≤ ∑ u ∈ s, w u := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u hu _ => (hw_pos u hu).le)
        _ = 1 := hw_sum
    refine ⟨a, b, ha0, hab, hb1, fun t ⟨hta, htb⟩ =>
      freudSlice_eq_of_chain hs hw_pos hw_sum hv (lt_of_le_of_lt ha0 hta) (lt_of_lt_of_le htb hb1) hta.le htb⟩
  · rintro ⟨a, b, ha0, hab, hb1, ht⟩
    let t0 := (a + b) / 2
    have ht0_mem : t0 ∈ Set.Ioo a b := ⟨by dsimp only [t0]; linarith, by dsimp only [t0]; linarith⟩
    obtain ⟨u, hu, hfu⟩ := freudSlice_mem_of_chain hs hw_pos hw_sum (t := t0)
      (by dsimp only [t0]; linarith) (by dsimp only [t0]; linarith)
    rw [ht t0 ht0_mem] at hfu
    exact hfu ▸ hu
lemma isFreudSimpIn_affineIndependent {N : ℕ} {z : Fin N → ℤ} {s : Finset (Fin N → ℤ)}
    (hs : IsFreudSimpIn z s) {h : ℝ} (hh : 0 < h) :
    AffineIndependent ℝ (fun v : s => fun k : Fin N => h * (v.1 k : ℝ)) := by
  rw [affineIndependent_iff]
  intro t c hc_sum hc_val
  by_contra hne
  push Not at hne
  let nz := t.filter (fun v => c v ≠ 0)
  have hnz_ne : nz.Nonempty := by
    rcases hne with ⟨v, hv, hcv⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hcv⟩⟩
  obtain ⟨vmax, hvmax_flt, hvmax_max⟩ := Finset.exists_max_image nz (fun v => ∑ k, v.1 k) hnz_ne
  rcases Finset.mem_filter.mp hvmax_flt with ⟨hvmax_t, hvmax_c⟩
  have hother : ∃ v' ∈ nz, v' ≠ vmax := by
    by_contra hall
    push Not at hall
    have hsum_single : ∑ v ∈ t, c v = c vmax := by
      rw [Finset.sum_eq_single vmax]
      · intro v hv hne'; by_contra hcv
        exact hne' (hall v (Finset.mem_filter.mpr ⟨hv, hcv⟩))
      · intro h'; exact absurd hvmax_t h'
    rw [hsum_single] at hc_sum
    exact hvmax_c hc_sum
  obtain ⟨v', hv'_nz, hv'_ne⟩ := hother
  obtain ⟨vprev, hvprev_er, hvprev_max⟩ := Finset.exists_max_image (nz.erase vmax)
    (fun v => ∑ k, v.1 k) ⟨v', Finset.mem_erase.mpr ⟨hv'_ne, hv'_nz⟩⟩
  have hvprev_nz : vprev ∈ nz := Finset.mem_of_mem_erase hvprev_er
  have hvprev_ne : vprev ≠ vmax := (Finset.mem_erase.mp hvprev_er).1
  have hvprev_lt : vprev.1 < vmax.1 := by
    rcases hs.2.2 vprev.1 vprev.2 vmax.1 vmax.2 with hle | hge
    · exact lt_of_le_of_ne hle (fun h => hvprev_ne (Subtype.ext h))
    · have hle := hvmax_max vprev hvprev_nz
      have heq : ∀ k, vmax.1 k = vprev.1 k := by
        by_contra h; push Not at h; obtain ⟨k, hk⟩ := h
        have := Finset.sum_lt_sum (fun j _ => hge j) ⟨k, Finset.mem_univ k, lt_of_le_of_ne (hge k) hk⟩
        omega
      exact absurd (Subtype.ext (funext heq).symm) hvprev_ne
  have hk₀_ex : ∃ k₀ : Fin N, vprev.1 k₀ = z k₀ ∧ vmax.1 k₀ = z k₀ + 1 := by
    have : ∃ k₀, vprev.1 k₀ < vmax.1 k₀ := by
      by_contra hall; push Not at hall
      exact hvprev_lt.ne (funext fun k => le_antisymm (hvprev_lt.le k) (hall k))
    rcases this with ⟨k₀, hk₀⟩
    rcases hs.2.1 vprev.1 vprev.2 k₀ with h1 | h1 <;>
      rcases hs.2.1 vmax.1 vmax.2 k₀ with h2 | h2 <;> try omega
    exact ⟨k₀, h1, h2⟩
  rcases hk₀_ex with ⟨k₀, hkprev, hkmax⟩
  have hall_zk : ∀ v ∈ nz, v ≠ vmax → v.1 k₀ = z k₀ := by
    intro v hv hne'
    have hle : v.1 ≤ vprev.1 := by
      rcases hs.2.2 v.1 v.2 vprev.1 vprev.2 with h | h
      · exact h
      · have hsum_le := hvprev_max v (Finset.mem_erase.mpr ⟨hne', hv⟩)
        have heq : ∀ k, vprev.1 k = v.1 k := by
          by_contra h1; push Not at h1; obtain ⟨k, hk⟩ := h1
          have := Finset.sum_lt_sum (fun j _ => h j) ⟨k, Finset.mem_univ k, lt_of_le_of_ne (h k) hk⟩
          omega
        exact (funext heq) ▸ le_rfl
    have h1 : v.1 k₀ ≤ z k₀ := hkprev ▸ hle k₀
    rcases hs.2.1 v.1 v.2 k₀ with h | h <;> omega
  have hval_k0 : ∑ v ∈ t, c v * (h * (v.1 k₀ : ℝ)) = 0 := by
    have := congr_fun hc_val k₀
    simpa [Finset.sum_apply, smul_eq_mul] using this
  have hval_eq : ∑ v ∈ t, c v * (h * (v.1 k₀ : ℝ)) =
      h * ((z k₀ : ℝ) * (∑ v ∈ t, c v) + c vmax) := by
    have h1 : ∑ v ∈ t, c v * (h * (v.1 k₀ : ℝ)) - ∑ v ∈ t, h * (z k₀ : ℝ) * c v =
        ∑ v ∈ t, c v * (h * ((v.1 k₀ : ℝ) - (z k₀ : ℝ))) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro v _; ring
    have h2 : ∑ v ∈ t, c v * (h * ((v.1 k₀ : ℝ) - (z k₀ : ℝ))) = h * c vmax := by
      rw [Finset.sum_eq_single vmax]
      · rw [hkmax]; push_cast; ring
      · intro v hv hne'
        by_cases hcv : c v = 0
        · rw [hcv, zero_mul]
        · rw [hall_zk v (Finset.mem_filter.mpr ⟨hv, hcv⟩) hne']; ring
      · intro h'; exact absurd hvmax_t h'
    have h3 : ∑ v ∈ t, h * (z k₀ : ℝ) * c v = h * (z k₀ : ℝ) * ∑ v ∈ t, c v :=
      (Finset.mul_sum t c (h * (z k₀ : ℝ))).symm
    linarith
  rw [hval_eq, hc_sum, mul_zero, zero_add] at hval_k0
  exact hvmax_c ((mul_eq_zero.mp hval_k0).resolve_left hh.ne')
def freudVerts {N : ℕ} (Q : Finset (Fin N → ℤ)) : Finset (Fin N → ℤ) :=
  Q.biUnion fun z => Finset.univ.image fun b : Fin N → Bool => fun k => z k + if b k then 1 else 0
private lemma convexHull_pos_rep {α E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : α → E) (η : Finset α) {x : E} (hxη : x ∈ convexHull ℝ (f '' (η : Set α))) :
    ∃ (η_pos : Finset α) (w : α → ℝ),
      η_pos ⊆ η ∧ (∀ i ∈ η_pos, 0 < w i) ∧ (∑ i ∈ η_pos, w i = 1) ∧
      (∑ i ∈ η_pos, w i • f i = x) := by
  rw [convexHull_eq] at hxη
  rcases hxη with ⟨ι, t, c, p, hc_nn, hc_sum, hp_mem, hx_eq⟩
  have ht_ne : t.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0; rw [h0, Finset.sum_empty] at hc_sum; norm_num at hc_sum
  have hp_pick : ∀ a ∈ t, ∃ i ∈ η, f i = p a := by
    intro a ha; rcases hp_mem a ha with ⟨i, hi, hpi⟩; exact ⟨i, hi, hpi⟩
  obtain ⟨a₀, ha₀⟩ := ht_ne
  let i₀ : α := Classical.choose (hp_pick a₀ ha₀)
  let idx : ι → α := fun a => if ha : a ∈ t then Classical.choose (hp_pick a ha) else i₀
  let w : α → ℝ := fun i => ∑ a ∈ t.filter (fun a => idx a = i), c a
  have hw_nn : ∀ i ∈ η, 0 ≤ w i := fun i _ => Finset.sum_nonneg fun a ha => hc_nn a (Finset.mem_filter.mp ha).1
  have hdisj : Set.PairwiseDisjoint (η : Set α) (fun i => t.filter (fun a => idx a = i)) := by
    intro i _ j _ hij; show Disjoint _ _; rw [Finset.disjoint_left]; intro a ha1 ha2
    exact hij ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
  have hbiU : η.biUnion (fun i => t.filter (fun a => idx a = i)) = t := by
    ext a; simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, ha, _⟩; exact ha
    · intro ha; refine ⟨idx a, ?_, ha, rfl⟩
      simp only [idx, dif_pos ha]; exact (Classical.choose_spec (hp_pick a ha)).1
  have hw_sum : ∑ i ∈ η, w i = 1 := by
    rw [← hc_sum]; dsimp only [w]; rw [← Finset.sum_biUnion hdisj, hbiU]
  have hw_val : ∑ i ∈ η, w i • f i = x := by
    rw [← hx_eq, Finset.centerMass_eq_of_sum_1 t p hc_sum]
    dsimp only [w]; simp_rw [Finset.sum_smul]
    have hinner : ∑ i ∈ η, ∑ a ∈ t.filter (fun a => idx a = i), c a • f i =
        ∑ i ∈ η, ∑ a ∈ t.filter (fun a => idx a = i), c a • p a := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro a ha
      rcases Finset.mem_filter.mp ha with ⟨hat, hidx⟩
      rw [← hidx]; dsimp only [idx]; rw [dif_pos hat, (Classical.choose_spec (hp_pick a hat)).2]
    rw [hinner, ← Finset.sum_biUnion hdisj, hbiU]
  let η_pos := η.filter (fun i => 0 < w i)
  refine ⟨η_pos, w, Finset.filter_subset _ _, fun i hi => (Finset.mem_filter.mp hi).2, ?_, ?_⟩
  · rw [← hw_sum]; exact Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni =>
      le_antisymm (le_of_not_gt fun hpos => hni (Finset.mem_filter.mpr ⟨hi, hpos⟩)) (hw_nn i hi)
  · rw [← hw_val]; exact Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni => by
      have h0 : w i = 0 := le_antisymm (le_of_not_gt fun hpos => hni (Finset.mem_filter.mpr ⟨hi, hpos⟩)) (hw_nn i hi)
      rw [h0, zero_smul]
def freudComplex {N : ℕ} (Q : Finset (Fin N → ℤ)) (h : ℝ) (hh : 0 < h) : GeomSimp N :=
  let V := freudVerts Q
  let eV : Fin V.card ≃ V := V.equivFin.symm
  let vertOf : Fin V.card → (Fin N → ℤ) := fun i => (eV i).1
  have hvert_inj : Function.Injective vertOf := fun i j hij => eV.injective (Subtype.ext hij)
  { numVerts := V.card
    pos := fun i k => h * (vertOf i k : ℝ)
    simplices := Finset.univ.filter fun σ => ∃ z ∈ Q, IsFreudSimpIn z (σ.image vertOf)
    nonempty_mem := fun σ hσ => by
      rcases (Finset.mem_filter.mp hσ).2 with ⟨z, _, hs⟩
      exact Finset.image_nonempty.mp hs.1
    down_closed := fun σ hσ τ hτ hτne => by
      rcases (Finset.mem_filter.mp hσ).2 with ⟨z, hzQ, hs⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzQ, hτne.image vertOf, ?_, ?_⟩
      · intro w hw; exact hs.2.1 w (Finset.image_subset_image hτ hw)
      · intro w₁ hw₁ w₂ hw₂
        exact hs.2.2 w₁ (Finset.image_subset_image hτ hw₁) w₂ (Finset.image_subset_image hτ hw₂)
    affineIndep := fun σ hσ => by
      rcases (Finset.mem_filter.mp hσ).2 with ⟨z, _, hs⟩
      let eσ : σ ≃ σ.image vertOf :=
        Equiv.ofBijective (fun i => ⟨vertOf i.1, Finset.mem_image_of_mem vertOf i.2⟩)
          ⟨fun a b hab => Subtype.ext (hvert_inj (congr_arg (fun x : ↑(σ.image vertOf) => x.1) hab)),
           fun ⟨w, hw⟩ => by rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩⟩
      exact (isFreudSimpIn_affineIndependent hs hh).comp_embedding eσ.toEmbedding
    inter_face := fun σ hσ τ hτ => by
      apply Set.Subset.antisymm
      · rintro x ⟨hxσ, hxτ⟩
        rcases (Finset.mem_filter.mp hσ).2 with ⟨z₁, _, hs₁⟩
        rcases (Finset.mem_filter.mp hτ).2 with ⟨z₂, _, hs₂⟩
        obtain ⟨σ_pos, w₁, hσ_pos_sub, hw₁_pos, hw₁_sum, hw₁_val⟩ :=
          convexHull_pos_rep (fun (i : Fin V.card) k => h * (vertOf i k : ℝ)) σ hxσ
        obtain ⟨τ_pos, w₂, hτ_pos_sub, hw₂_pos, hw₂_sum, hw₂_val⟩ :=
          convexHull_pos_rep (fun (i : Fin V.card) k => h * (vertOf i k : ℝ)) τ hxτ
        let y : Fin N → ℝ := fun k => x k / h
        have hy1 : ∑ u ∈ σ_pos.image vertOf, (fun u => if hu : ∃ i ∈ σ_pos, vertOf i = u then w₁ (Classical.choose hu) else 0) u •
            (fun k => (u k : ℝ)) = y := by
          rw [Finset.sum_image (fun a _ b _ hab => hvert_inj hab)]
          funext k
          have h1 := congr_fun hw₁_val k
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y] at h1 ⊢
          rw [← h1, Finset.sum_div]
          apply Finset.sum_congr rfl; intro i hi
          have hex : ∃ j ∈ σ_pos, vertOf j = vertOf i := ⟨i, hi, rfl⟩
          rw [dif_pos hex, hvert_inj (Classical.choose_spec hex).2]
          field_simp [hh.ne']
        have hy2 : ∑ u ∈ τ_pos.image vertOf, (fun u => if hu : ∃ i ∈ τ_pos, vertOf i = u then w₂ (Classical.choose hu) else 0) u •
            (fun k => (u k : ℝ)) = y := by
          rw [Finset.sum_image (fun a _ b _ hab => hvert_inj hab)]
          funext k
          have h2 := congr_fun hw₂_val k
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y] at h2 ⊢
          rw [← h2, Finset.sum_div]
          apply Finset.sum_congr rfl; intro i hi
          have hex : ∃ j ∈ τ_pos, vertOf j = vertOf i := ⟨i, hi, rfl⟩
          rw [dif_pos hex, hvert_inj (Classical.choose_spec hex).2]
          field_simp [hh.ne']
        have hσ_pos_ne : σ_pos.Nonempty := by
          by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h, Finset.sum_empty] at hw₁_sum; norm_num at hw₁_sum
        have hτ_pos_ne : τ_pos.Nonempty := by
          by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h, Finset.sum_empty] at hw₂_sum; norm_num at hw₂_sum
        have hs₁_pos : IsFreudSimpIn z₁ (σ_pos.image vertOf) :=
          ⟨hσ_pos_ne.image _, fun u hu => hs₁.2.1 u (Finset.image_subset_image hσ_pos_sub hu),
           fun u₁ hu₁ u₂ hu₂ => hs₁.2.2 u₁ (Finset.image_subset_image hσ_pos_sub hu₁) u₂ (Finset.image_subset_image hσ_pos_sub hu₂)⟩
        have hs₂_pos : IsFreudSimpIn z₂ (τ_pos.image vertOf) :=
          ⟨hτ_pos_ne.image _, fun u hu => hs₂.2.1 u (Finset.image_subset_image hτ_pos_sub hu),
           fun u₁ hu₁ u₂ hu₂ => hs₂.2.2 u₁ (Finset.image_subset_image hτ_pos_sub hu₁) u₂ (Finset.image_subset_image hτ_pos_sub hu₂)⟩
        have hσ_pos_sub_τ_pos : σ_pos ⊆ τ_pos := by
          intro i hi
          have hmem1 : vertOf i ∈ σ_pos.image vertOf := Finset.mem_image_of_mem vertOf hi
          have hiff1 := freud_posSupport_iff hs₁_pos (w := fun u => if hu : ∃ j ∈ σ_pos, vertOf j = u then w₁ (Classical.choose hu) else 0)
            (fun u hu => by
              rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
              have hex : ∃ l ∈ σ_pos, vertOf l = vertOf j := ⟨j, hj, rfl⟩
              rw [dif_pos hex]; exact hw₁_pos _ (Classical.choose_spec hex).1)
            (by
              rw [Finset.sum_image (fun a _ b _ hab => hvert_inj hab), ← hw₁_sum]
              apply Finset.sum_congr rfl; intro j hj
              have hex : ∃ l ∈ σ_pos, vertOf l = vertOf j := ⟨j, hj, rfl⟩
              rw [dif_pos hex, hvert_inj (Classical.choose_spec hex).2]) (vertOf i)
          have hiff2 := freud_posSupport_iff hs₂_pos (w := fun u => if hu : ∃ j ∈ τ_pos, vertOf j = u then w₂ (Classical.choose hu) else 0)
            (fun u hu => by
              rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
              have hex : ∃ l ∈ τ_pos, vertOf l = vertOf j := ⟨j, hj, rfl⟩
              rw [dif_pos hex]; exact hw₂_pos _ (Classical.choose_spec hex).1)
            (by
              rw [Finset.sum_image (fun a _ b _ hab => hvert_inj hab), ← hw₂_sum]
              apply Finset.sum_congr rfl; intro j hj
              have hex : ∃ l ∈ τ_pos, vertOf l = vertOf j := ⟨j, hj, rfl⟩
              rw [dif_pos hex, hvert_inj (Classical.choose_spec hex).2]) (vertOf i)
          rw [hy1] at hiff1; rw [hy2] at hiff2
          have hmem2 : vertOf i ∈ τ_pos.image vertOf := hiff2.mpr (hiff1.mp hmem1)
          rcases Finset.mem_image.mp hmem2 with ⟨j, hj, hij⟩
          exact hvert_inj hij ▸ hj
        have hsub_inter : σ_pos ⊆ σ ∩ τ := Finset.subset_inter hσ_pos_sub (hσ_pos_sub_τ_pos.trans hτ_pos_sub)
        rw [← hw₁_val]
        exact (convex_convexHull ℝ _).sum_mem (fun i hi => (hw₁_pos i hi).le) hw₁_sum
          (fun i hi => subset_convexHull ℝ _ ⟨i, hsub_inter hi, rfl⟩)
      · exact Set.subset_inter
          (convexHull_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
          (convexHull_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right))) }
lemma mem_freud_convexHull_of_gridCube {N : ℕ} {h : ℝ} (hh : 0 < h) {z : Fin N → ℤ}
    {x : Fin N → ℝ} (hx : x ∈ gridCube h z) :
    ∃ (s : Finset (Fin N → ℤ)),
      IsFreudSimpIn z s ∧
      (∀ w ∈ s, ∃ t ∈ Set.Ioo (0 : ℝ) 1, w = freudSlice (fun k => x k / h) t) ∧
      x ∈ convexHull ℝ ((fun (w : Fin N → ℤ) k => h * (w k : ℝ)) '' (s : Set (Fin N → ℤ))) := by
  let f : Fin N → ℝ := fun k => x k / h - (z k : ℝ)
  have hf_mem : ∀ k, 0 ≤ f k ∧ f k ≤ 1 := fun k => by
    have ⟨hlo, hhi⟩ := hx k
    constructor
    · dsimp only [f]; rw [sub_nonneg, le_div_iff₀ hh]; linarith
    · dsimp only [f]; rw [sub_le_iff_le_add, div_le_iff₀ hh]; linarith
  let T : Finset ℝ := (Finset.univ.image f) ∪ {0, 1}
  have h0T : (0 : ℝ) ∈ T := by simp [T]
  have h1T : (1 : ℝ) ∈ T := by simp [T]
  have hT_ge2 : 2 ≤ T.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ T := fun a ha => Finset.mem_union_right _ ha
    have hcard : ({0, 1} : Finset ℝ).card = 2 := by simp
    exact hcard ▸ Finset.card_le_card hsub
  obtain ⟨m, hm⟩ : ∃ m, T.card = m + 2 := ⟨T.card - 2, by omega⟩
  let c : Fin (m + 2) ↪o ℝ := T.orderEmbOfFin hm
  have hc0 : c 0 = 0 := by
    apply le_antisymm
    · have h0_in : ∃ j, c j = 0 := by
        have h1 : (0 : ℝ) ∈ (T : Set ℝ) := h0T
        rw [← Finset.range_orderEmbOfFin T hm] at h1; exact h1
      rcases h0_in with ⟨j, hj⟩
      exact hj ▸ c.monotone (Fin.zero_le j)
    · have hc0_mem : c 0 ∈ T := Finset.orderEmbOfFin_mem T hm 0
      simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hc0_mem
      rcases hc0_mem with ⟨k, hk⟩ | h0 | h1
      · exact hk ▸ (hf_mem k).1
      · linarith
      · linarith
  have hclast : c (Fin.last (m + 1)) = 1 := by
    apply le_antisymm
    · have hmem : c (Fin.last (m + 1)) ∈ T := Finset.orderEmbOfFin_mem T hm _
      simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with ⟨k, hk⟩ | h0 | h1
      · exact hk ▸ (hf_mem k).2
      · linarith
      · linarith
    · have h1_in : ∃ j, c j = 1 := by
        have h1 : (1 : ℝ) ∈ (T : Set ℝ) := h1T
        rw [← Finset.range_orderEmbOfFin T hm] at h1; exact h1
      rcases h1_in with ⟨j, hj⟩
      exact hj ▸ c.monotone (Fin.le_last j)
  let tmid : Fin (m + 1) → ℝ := fun i => (c i.castSucc + c i.succ) / 2
  have htmid_mem : ∀ i : Fin (m + 1), tmid i ∈ Set.Ioo (0 : ℝ) 1 := fun i => by
    have hlt : c i.castSucc < c i.succ := c.strictMono (Fin.castSucc_lt_succ (i := i))
    have hge0 : 0 ≤ c i.castSucc := hc0 ▸ c.monotone (Fin.zero_le _)
    have hle1 : c i.succ ≤ 1 := hclast ▸ c.monotone (Fin.le_last _)
    exact ⟨by dsimp only [tmid]; linarith, by dsimp only [tmid]; linarith⟩
  let wv : Fin (m + 1) → (Fin N → ℤ) := fun i => freudSlice (fun k => x k / h) (tmid i)
  have hwv_val : ∀ i k, wv i k = if tmid i < f k then z k + 1 else z k := by
    intro i k
    change Int.ceil (x k / h - tmid i) = _
    have hfk : x k / h - tmid i = (z k : ℝ) + (f k - tmid i) := by dsimp only [f]; ring
    rw [hfk]
    have ⟨ht0, ht1⟩ := htmid_mem i
    have ⟨hf0, hf1⟩ := hf_mem k
    split_ifs with hlt
    · rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    · rw [Int.ceil_eq_iff]; constructor <;> linarith
  let s : Finset (Fin N → ℤ) := Finset.univ.image wv
  have hs : IsFreudSimpIn z s := by
    refine ⟨Finset.univ_nonempty.image wv, ?_, ?_⟩
    · intro w hw k; rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      rw [hwv_val i k]; split_ifs; right; rfl; left; rfl
    · intro w₁ hw₁ w₂ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨i₂, _, rfl⟩
      rcases le_total i₁ i₂ with hle | hle
      · right; intro k; rw [hwv_val i₁ k, hwv_val i₂ k]
        have htm : tmid i₁ ≤ tmid i₂ := by
          dsimp only [tmid]
          have h1 := c.monotone (Fin.castSucc_le_castSucc_iff.mpr hle)
          have h2 := c.monotone (Fin.succ_le_succ_iff.mpr hle)
          linarith
        by_cases h1 : tmid i₁ < f k <;> by_cases h2 : tmid i₂ < f k <;> simp [h1, h2]
        linarith
      · left; intro k; rw [hwv_val i₁ k, hwv_val i₂ k]
        have htm : tmid i₂ ≤ tmid i₁ := by
          dsimp only [tmid]
          have h1 := c.monotone (Fin.castSucc_le_castSucc_iff.mpr hle)
          have h2 := c.monotone (Fin.succ_le_succ_iff.mpr hle)
          linarith
        by_cases h1 : tmid i₁ < f k <;> by_cases h2 : tmid i₂ < f k <;> simp [h1, h2]
        linarith
  refine ⟨s, hs, fun w hw => by
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    exact ⟨tmid i, htmid_mem i, rfl⟩, ?_⟩
  let lam : Fin (m + 1) → ℝ := fun i => c i.succ - c i.castSucc
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i => sub_nonneg.mpr (c.monotone (Fin.castSucc_lt_succ (i := i)).le)
  have hlam_sum : ∑ i : Fin (m + 1), lam i = 1 := by
    have htele : ∀ (r : ℕ) (hr : r ≤ m + 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.val < r), lam i =
          c ⟨r, by omega⟩ - c 0 := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r' ihr =>
        intro hr
        have hflt : Finset.univ.filter (fun i : Fin (m + 1) => i.val < r' + 1) =
            insert ⟨r', by omega⟩ (Finset.univ.filter (fun i : Fin (m + 1) => i.val < r')) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        rw [hflt, Finset.sum_insert (by simp), ihr (by omega)]
        have hs1 : (⟨r', by omega⟩ : Fin (m + 1)).succ = ⟨r' + 1, by omega⟩ := Fin.ext rfl
        have hs2 : (⟨r', by omega⟩ : Fin (m + 1)).castSucc = ⟨r', by omega⟩ := Fin.ext rfl
        dsimp only [lam]; rw [hs1, hs2]; ring
    have hall : Finset.univ.filter (fun i : Fin (m + 1) => i.val < m + 1) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.isLt
    rw [← hall, htele (m + 1) le_rfl, hc0, sub_zero]
    exact hclast
  have hx_eq : ∑ i : Fin (m + 1), lam i • (fun k => h * (wv i k : ℝ)) = x := by
    funext k
    simp only [Finset.sum_apply]
    have hfk_in : ∃ j, c j = f k := by
      have h1 : f k ∈ (T : Set ℝ) := Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ k))
      rw [← Finset.range_orderEmbOfFin T hm] at h1; exact h1
    rcases hfk_in with ⟨j, hj⟩
    have hsum_k : ∑ i : Fin (m + 1), lam i * (wv i k : ℝ) = (z k : ℝ) + f k := by
      have hiff : ∀ i : Fin (m + 1), tmid i < f k ↔ i.val < j.val := by
        intro i
        rw [← hj]
        have hlt : c i.castSucc < c i.succ := c.strictMono (Fin.castSucc_lt_succ (i := i))
        constructor
        · intro h
          by_contra hge; push Not at hge
          have hle : c j ≤ c i.castSucc := c.monotone (by rw [Fin.le_iff_val_le_val]; simpa using hge)
          dsimp only [tmid] at h; linarith
        · intro h
          have hle : c i.succ ≤ c j := c.monotone (by rw [Fin.le_iff_val_le_val, Fin.val_succ]; omega)
          dsimp only [tmid]; linarith
      have hterm : ∀ i : Fin (m + 1),
          lam i * (wv i k : ℝ) = lam i * (z k : ℝ) + if i.val < j.val then lam i else 0 := by
        intro i
        rw [hwv_val i k]
        by_cases h1 : tmid i < f k
        · simp only [h1, ite_true, (hiff i).mp h1]; push_cast; ring
        · simp only [h1, ite_false, mt (hiff i).mpr h1]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hlam_sum, one_mul, Finset.sum_ite,
          Finset.sum_const_zero, add_zero]
      have htele : ∀ (r : ℕ) (hr : r ≤ m + 1),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.val < r), lam i =
            c ⟨r, by omega⟩ - c 0 := by
        intro r
        induction r with
        | zero => intro _; simp
        | succ r' ihr =>
          intro hr
          have hflt : Finset.univ.filter (fun i : Fin (m + 1) => i.val < r' + 1) =
              insert ⟨r', by omega⟩ (Finset.univ.filter (fun i : Fin (m + 1) => i.val < r')) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            omega
          rw [hflt, Finset.sum_insert (by simp), ihr (by omega)]
          have hs1 : (⟨r', by omega⟩ : Fin (m + 1)).succ = ⟨r' + 1, by omega⟩ := Fin.ext rfl
          have hs2 : (⟨r', by omega⟩ : Fin (m + 1)).castSucc = ⟨r', by omega⟩ := Fin.ext rfl
          dsimp only [lam]; rw [hs1, hs2]; ring
      rw [htele j.val (by omega), hc0, sub_zero, show (⟨j.val, by omega⟩ : Fin (m + 2)) = j from Fin.ext rfl, hj]
    calc ∑ i : Fin (m + 1), lam i * (h * (wv i k : ℝ))
        = h * ∑ i : Fin (m + 1), lam i * (wv i k : ℝ) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = h * ((z k : ℝ) + f k) := by rw [hsum_k]
      _ = x k := by dsimp only [f]; field_simp [hh.ne']; ring
  rw [← hx_eq]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hlam_nn i) hlam_sum
    (fun i _ => subset_convexHull ℝ _ ⟨wv i, Finset.mem_image_of_mem wv (Finset.mem_univ i), rfl⟩)
private lemma convex_gridCube {N : ℕ} (h : ℝ) (z : Fin N → ℤ) :
    Convex ℝ (gridCube h z) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab k
  have ⟨l₁, u₁⟩ := hx₁ k; have ⟨l₂, u₂⟩ := hx₂ k
  have h1 : a * (h * (z k : ℝ)) + b * (h * (z k : ℝ)) = h * (z k : ℝ) := by
    linear_combination (h * (z k : ℝ)) * hab
  have h2 : a * (h * ((z k : ℝ) + 1)) + b * (h * ((z k : ℝ) + 1)) = h * ((z k : ℝ) + 1) := by
    linear_combination (h * ((z k : ℝ) + 1)) * hab
  constructor <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith
private lemma freudComplex_geom_subset_gridCube {N : ℕ} {Q : Finset (Fin N → ℤ)}
    {h : ℝ} (hh : 0 < h) {z : Fin N → ℤ}
    {σ : Finset (Fin (freudComplex Q h hh).numVerts)}
    (hs : IsFreudSimpIn z (σ.image (fun i => ((freudVerts Q).equivFin.symm i).1))) :
    (freudComplex Q h hh).geom σ ⊆ gridCube h z := by
  refine convexHull_min ?_ (convex_gridCube h z)
  rintro _ ⟨i, hi, rfl⟩ k
  change h * (z k : ℝ) ≤ h * ((((freudVerts Q).equivFin.symm i).1 k : ℤ) : ℝ) ∧
    h * ((((freudVerts Q).equivFin.symm i).1 k : ℤ) : ℝ) ≤ h * ((z k : ℝ) + 1)
  rcases hs.2.1 _ (Finset.mem_image_of_mem _ hi) k with heq | heq
  · rw [heq]; exact ⟨le_rfl, by nlinarith⟩
  · rw [heq]; push_cast; exact ⟨by nlinarith, le_rfl⟩
lemma freudComplex_carrier {N : ℕ} (Q : Finset (Fin N → ℤ)) (h : ℝ) (hh : 0 < h) :
    (freudComplex Q h hh).carrier = ⋃ z ∈ Q, gridCube h z := by
  apply Set.Subset.antisymm
  · rintro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨σ, hσ, hxσ⟩
    rcases (Finset.mem_filter.mp hσ).2 with ⟨z, hzQ, hs⟩
    exact Set.mem_iUnion₂.mpr ⟨z, hzQ, freudComplex_geom_subset_gridCube hh hs hxσ⟩
  · rintro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨z, hzQ, hxz⟩
    obtain ⟨s, hs, _, hxs⟩ := mem_freud_convexHull_of_gridCube hh hxz
    let V := freudVerts Q
    let eV : Fin V.card ≃ V := V.equivFin.symm
    have hs_subV : ∀ w ∈ s, w ∈ V := fun w hw => by
      refine Finset.mem_biUnion.mpr ⟨z, hzQ, Finset.mem_image.mpr
        ⟨fun k => decide (w k = z k + 1), Finset.mem_univ _, funext fun k => ?_⟩⟩
      rcases hs.2.1 w hw k with h1 | h1 <;> simp [h1]
    let σ : Finset (Fin V.card) := s.attach.image fun w => eV.symm ⟨w.1, hs_subV w.1 w.2⟩
    have hσ_img : σ.image (fun i => (eV i).1) = s := by
      ext w
      simp only [σ, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simp [hu]
      · intro hw; exact ⟨eV.symm ⟨w, hs_subV w hw⟩, ⟨w, hw, rfl⟩, by simp⟩
    have hσ_mem : σ ∈ (freudComplex Q h hh).simplices :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzQ, hσ_img ▸ hs⟩
    refine Set.mem_iUnion₂.mpr ⟨σ, hσ_mem, ?_⟩
    have himg : (freudComplex Q h hh).pos '' (σ : Set (Fin V.card)) =
        (fun (w : Fin N → ℤ) k => h * (w k : ℝ)) '' (s : Set (Fin N → ℤ)) := by
      ext y; simp only [Set.mem_image, Finset.mem_coe, ← hσ_img, Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨(eV i).1, ⟨i, hi, rfl⟩, rfl⟩
      · rintro ⟨w, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
    change x ∈ convexHull ℝ ((freudComplex Q h hh).pos '' (σ : Set (Fin V.card)))
    rw [himg]; exact hxs
lemma freudComplex_simp_diam {N : ℕ} (Q : Finset (Fin N → ℤ)) (h : ℝ) (hh : 0 < h)
    {σ : Finset (Fin (freudComplex Q h hh).numVerts)} (hσ : σ ∈ (freudComplex Q h hh).simplices)
    {x y : Fin N → ℝ} (hx : x ∈ (freudComplex Q h hh).geom σ) (hy : y ∈ (freudComplex Q h hh).geom σ) :
    dist x y ≤ h := by
  rcases (Finset.mem_filter.mp hσ).2 with ⟨z, _, hs⟩
  have hsub : (freudComplex Q h hh).geom σ ⊆ gridCube h z :=
    freudComplex_geom_subset_gridCube hh hs
  have hx' := hsub hx
  have hy' := hsub hy
  rw [dist_pi_le_iff hh.le]
  intro k
  rw [Real.dist_eq, abs_le]
  have ⟨lx, ux⟩ := hx' k; have ⟨ly, uy⟩ := hy' k
  constructor <;> linarith
def refineCubes {N : ℕ} (Q : Finset (Fin N → ℤ)) (m : ℕ) : Finset (Fin N → ℤ) :=
  Q.biUnion fun z => Finset.univ.image fun a : Fin N → Fin m => fun k => (m : ℤ) * z k + (a k).val
lemma freud_subdiv_carrier_eq {N : ℕ} (Q : Finset (Fin N → ℤ)) (h : ℝ) (hh : 0 < h)
    (m : ℕ) (hm : 0 < m) :
    let K := freudComplex Q h hh
    let K' := freudComplex (refineCubes Q m) (h / m) (div_pos hh (Nat.cast_pos.mpr hm))
    ∀ σ ∈ K.simplices,
      (⋃ τ ∈ K'.simplices.filter (fun τ => K'.geom τ ⊆ K.geom σ), K'.geom τ) = K.geom σ := by
  intro K K' σ hσ
  apply Set.Subset.antisymm
  · rintro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨τ, hτ_flt, hxτ⟩
    exact (Finset.mem_filter.mp hτ_flt).2 hxτ
  · intro x hxσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨z, hzQ, hs⟩
    let V := freudVerts Q
    let eV : Fin V.card ≃ V := V.equivFin.symm
    let vertOf : Fin K.numVerts → (Fin N → ℤ) := fun i => (eV i).1
    have hvert_inj : Function.Injective vertOf := fun i j hij => eV.injective (Subtype.ext hij)
    have hx_cube : x ∈ gridCube h z := freudComplex_geom_subset_gridCube hh hs hxσ
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hhm_pos : 0 < h / (m : ℝ) := div_pos hh hm_pos
    have ha_ex : ∀ k : Fin N, ∃ a : Fin m,
        (h / (m : ℝ)) * (((m : ℤ) * z k + (a.val : ℤ) : ℤ) : ℝ) ≤ x k ∧
        x k ≤ (h / (m : ℝ)) * ((((m : ℤ) * z k + (a.val : ℤ) : ℤ) : ℝ) + 1) := by
      intro k
      have ⟨hlo, hhi⟩ := hx_cube k
      let u : ℝ := (m : ℝ) * (x k / h - (z k : ℝ))
      have hu0 : 0 ≤ u := mul_nonneg hm_pos.le (sub_nonneg.mpr ((le_div_iff₀ hh).mpr (by linarith)))
      have hum : u ≤ (m : ℝ) := by
        have : x k / h - (z k : ℝ) ≤ 1 := by rw [sub_le_iff_le_add, div_le_iff₀ hh]; linarith
        nlinarith
      by_cases htop : u = (m : ℝ)
      · refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
        · have h1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; simp
          push_cast; rw [h1]
          have hxk : x k = h * ((z k : ℝ) + 1) := by
            dsimp only [u] at htop; field_simp [hh.ne', hm_pos.ne'] at htop ⊢; linarith
          rw [hxk]; field_simp [hm_pos.ne']; nlinarith
        · have h1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; simp
          push_cast; rw [h1]
          have hxk : x k = h * ((z k : ℝ) + 1) := by
            dsimp only [u] at htop; field_simp [hh.ne', hm_pos.ne'] at htop ⊢; linarith
          rw [hxk]; field_simp [hm_pos.ne']; linarith
      · have hu_lt : u < (m : ℝ) := lt_of_le_of_ne hum htop
        let a_nat : ℕ := Nat.floor u
        have ha_lt : a_nat < m := (Nat.floor_lt hu0).mpr hu_lt
        refine ⟨⟨a_nat, ha_lt⟩, ?_, ?_⟩
        · have h1 : (a_nat : ℝ) ≤ u := Nat.floor_le hu0
          push_cast
          dsimp only [u] at h1
          have h2 : (a_nat : ℝ) * h ≤ (m : ℝ) * x k - (m : ℝ) * h * (z k : ℝ) := by
            have := mul_le_mul_of_nonneg_right h1 hh.le
            field_simp [hh.ne'] at this; linarith
          rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]; linarith
        · have h1 : u ≤ (a_nat : ℝ) + 1 := (Nat.lt_floor_add_one u).le
          push_cast
          dsimp only [u] at h1
          have h2 : (m : ℝ) * x k - (m : ℝ) * h * (z k : ℝ) ≤ ((a_nat : ℝ) + 1) * h := by
            have := mul_le_mul_of_nonneg_right h1 hh.le
            field_simp [hh.ne'] at this; linarith
          rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]; linarith
    let a : Fin N → Fin m := fun k => Classical.choose (ha_ex k)
    let z' : Fin N → ℤ := fun k => (m : ℤ) * z k + (a k).val
    have hz'_mem : z' ∈ refineCubes Q m :=
      Finset.mem_biUnion.mpr ⟨z, hzQ, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
    have hx_cube' : x ∈ gridCube (h / (m : ℝ)) z' := fun k => Classical.choose_spec (ha_ex k)
    obtain ⟨s', hs', hs'_slice, hxs'⟩ := mem_freud_convexHull_of_gridCube hhm_pos hx_cube'
    let V' := freudVerts (refineCubes Q m)
    let eV' : Fin V'.card ≃ V' := V'.equivFin.symm
    have hs'_subV' : ∀ u ∈ s', u ∈ V' := fun u hu => by
      refine Finset.mem_biUnion.mpr ⟨z', hz'_mem, Finset.mem_image.mpr
        ⟨fun k => decide (u k = z' k + 1), Finset.mem_univ _, funext fun k => ?_⟩⟩
      rcases hs'.2.1 u hu k with h1 | h1 <;> simp [h1]
    let τ : Finset (Fin V'.card) := s'.attach.image fun u => eV'.symm ⟨u.1, hs'_subV' u.1 u.2⟩
    have hτ_img : τ.image (fun i => (eV' i).1) = s' := by
      ext u
      simp only [τ, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; simp [hv]
      · intro hu; exact ⟨eV'.symm ⟨u, hs'_subV' u hu⟩, ⟨u, hu, rfl⟩, by simp⟩
    have hτ_mem : τ ∈ K'.simplices :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, z', hz'_mem, hτ_img ▸ hs'⟩
    have hpos_rep : ∃ (s_pos : Finset (Fin N → ℤ)) (w : (Fin N → ℤ) → ℝ),
        s_pos ⊆ σ.image vertOf ∧ IsFreudSimpIn z s_pos ∧
        (∀ v ∈ s_pos, 0 < w v) ∧ (∑ v ∈ s_pos, w v = 1) ∧
        (∑ v ∈ s_pos, w v • (fun k => (v k : ℝ)) = fun k => x k / h) := by
      obtain ⟨σ_pos, w0, hσ_pos_sub, hw0_pos, hw0_sum', hw0_val'⟩ :=
        convexHull_pos_rep K.pos σ hxσ
      have hσ_pos_ne : σ_pos.Nonempty := by
        by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0; rw [h0, Finset.sum_empty] at hw0_sum'; norm_num at hw0_sum'
      let w : (Fin N → ℤ) → ℝ := fun v => if hv : ∃ i ∈ σ_pos, vertOf i = v then w0 (Classical.choose hv) else 0
      refine ⟨σ_pos.image vertOf, w, Finset.image_subset_image hσ_pos_sub,
        ⟨hσ_pos_ne.image _, fun v hv => hs.2.1 v (Finset.image_subset_image hσ_pos_sub hv),
         fun v₁ hv₁ v₂ hv₂ => hs.2.2 v₁ (Finset.image_subset_image hσ_pos_sub hv₁) v₂ (Finset.image_subset_image hσ_pos_sub hv₂)⟩,
        fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
          have hex : ∃ j ∈ σ_pos, vertOf j = vertOf i := ⟨i, hi, rfl⟩
          dsimp only [w]; rw [dif_pos hex]
          exact hw0_pos _ (Classical.choose_spec hex).1,
        by
          rw [Finset.sum_image (fun a _ b _ hab => hvert_inj hab), ← hw0_sum']
          apply Finset.sum_congr rfl; intro i hi
          have hex : ∃ j ∈ σ_pos, vertOf j = vertOf i := ⟨i, hi, rfl⟩
          dsimp only [w]; rw [dif_pos hex, hvert_inj (Classical.choose_spec hex).2],
        by
          rw [Finset.sum_image (fun a _ b _ hab => hvert_inj hab)]
          funext k
          have h1 := congr_fun hw0_val' k
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
          rw [← h1, Finset.sum_div]
          apply Finset.sum_congr rfl; intro i hi
          have hex : ∃ j ∈ σ_pos, vertOf j = vertOf i := ⟨i, hi, rfl⟩
          dsimp only [w]; rw [dif_pos hex, hvert_inj (Classical.choose_spec hex).2]
          change w0 i * (vertOf i k : ℝ) = w0 i * (h * (vertOf i k : ℝ)) / h
          field_simp [hh.ne']⟩
    obtain ⟨s_pos, w, hs_pos_sub, hs_pos_freud, hw_pos, hw_sum, hw_val⟩ := hpos_rep
    have hτ_sub : K'.geom τ ⊆ K.geom σ := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro _ ⟨i, hi, rfl⟩
      have hu_mem : (eV' i).1 ∈ s' := hτ_img ▸ Finset.mem_image_of_mem _ hi
      obtain ⟨t, ⟨ht0, ht1⟩, hu_eq⟩ := hs'_slice (eV' i).1 hu_mem
      have hu_avg : (K'.pos i : Fin N → ℝ) =
          ∑ r : Fin m, ((m : ℝ)⁻¹) • (fun k => h * ((freudSlice (fun l => x l / h) ((t + (r.val : ℝ)) / (m : ℝ)) k : ℤ) : ℝ)) := by
        funext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change (h / (m : ℝ)) * (((eV' i).1 k : ℤ) : ℝ) = _
        rw [hu_eq]
        change (h / (m : ℝ)) * ((Int.ceil (x k / (h / (m : ℝ)) - t) : ℤ) : ℝ) = _
        have harg : x k / (h / (m : ℝ)) - t = (m : ℝ) * (x k / h - t / (m : ℝ)) := by
          field_simp [hh.ne', hm_pos.ne']
        rw [harg, hermite_ceil_identity (x k / h - t / (m : ℝ)) m hm]
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        have hsub_arg : x k / h - t / (m : ℝ) - (r.val : ℝ) / (m : ℝ) =
            x k / h - (t + (r.val : ℝ)) / (m : ℝ) := by ring
        dsimp only [freudSlice]
        rw [hsub_arg]
        ring
      rw [hu_avg]
      refine (convex_convexHull ℝ _).sum_mem (fun r _ => by positivity)
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact mul_inv_cancel₀ hm_pos.ne') ?_
      intro r _
      have hsr0 : 0 < (t + (r.val : ℝ)) / (m : ℝ) := by positivity
      have hsr1 : (t + (r.val : ℝ)) / (m : ℝ) < 1 := by
        rw [div_lt_one hm_pos]
        have hr_le : (r.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast r.isLt
        linarith
      obtain ⟨v, hv, hfv⟩ := freudSlice_mem_of_chain hs_pos_freud hw_pos hw_sum hsr0 hsr1
      rw [hw_val] at hfv
      rw [hfv]
      have hv_img : v ∈ σ.image vertOf := hs_pos_sub hv
      rcases Finset.mem_image.mp hv_img with ⟨j, hj, rfl⟩
      exact subset_convexHull ℝ _ ⟨j, hj, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτ_mem, hτ_sub⟩, ?_⟩
    have himg' : K'.pos '' (τ : Set (Fin V'.card)) =
        (fun (u : Fin N → ℤ) k => (h / (m : ℝ)) * (u k : ℝ)) '' (s' : Set (Fin N → ℤ)) := by
      ext y; simp only [Set.mem_image, Finset.mem_coe, ← hτ_img, Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨(eV' i).1, ⟨i, hi, rfl⟩, rfl⟩
      · rintro ⟨u, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
    change x ∈ convexHull ℝ (K'.pos '' (τ : Set (Fin V'.card)))
    rw [himg']; exact hxs'
private lemma freud_topSimp_struct {d' : ℕ} (Q : Finset (Fin (d' + 1) → ℤ))
    (hstep : ℝ) (hh : 0 < hstep)
    (σ : (freudComplex Q hstep hh).Simp (d' + 1)) (z : Fin (d' + 1) → ℤ)
    (hs : IsFreudSimpIn z (σ.1.image (fun i => ((freudVerts Q).equivFin.symm i).1))) :
    let vertOf : Fin (freudVerts Q).card → (Fin (d' + 1) → ℤ) :=
      fun i => ((freudVerts Q).equivFin.symm i).1
    (z ∈ σ.1.image vertOf) ∧
    (∀ u ∈ σ.1.image vertOf, z ≤ u ∧ u ≤ fun k => z k + 1) ∧
    (∀ r : Fin (d' + 2), ∃! u ∈ σ.1.image vertOf, ∑ k : Fin (d' + 1), (u k - z k) = (r.val : ℤ)) := by
  intro vertOf
  have hvert_inj : Function.Injective vertOf := fun i j hij =>
    (freudVerts Q).equivFin.symm.injective (Subtype.ext hij)
  let S := σ.1.image vertOf
  have hScard : S.card = d' + 2 := by
    have hc : S.card = σ.1.card := Finset.card_image_of_injective (s := (σ.1 : Finset (Fin (freudVerts Q).card))) hvert_inj
    rw [hc, σ.2.2]
  let wt : (Fin (d' + 1) → ℤ) → ℕ := fun u => (Finset.univ.filter (fun k => u k = z k + 1)).card
  have hwt_eq : ∀ u ∈ S, ∑ k : Fin (d' + 1), (u k - z k) = (wt u : ℤ) := by
    intro u hu
    have h1 : ∀ k : Fin (d' + 1), u k - z k = if u k = z k + 1 then (1 : ℤ) else 0 := fun k => by
      rcases hs.2.1 u hu k with hk | hk <;> simp [hk]
    simp_rw [h1]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  have hwt_inj : Set.InjOn wt (S : Set (Fin (d' + 1) → ℤ)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rcases hs.2.2 u₁ hu₁ u₂ hu₂ with hle | hle
    · by_contra hne
      have hlt : ∃ k, u₁ k < u₂ k := by
        by_contra hall; push Not at hall
        exact hne (funext fun k => le_antisymm (hle k) (hall k))
      rcases hlt with ⟨k₀, hk₀⟩
      have hsub : Finset.univ.filter (fun k => u₁ k = z k + 1) ⊂
          Finset.univ.filter (fun k => u₂ k = z k + 1) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun k hk => ?_, fun heq' => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          have h1 : u₁ k ≤ u₂ k := hle k
          rcases hs.2.1 u₂ hu₂ k with h2 | h2 <;> omega
        · have hk₂ : k₀ ∈ Finset.univ.filter (fun k => u₂ k = z k + 1) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hs.2.1 u₁ hu₁ k₀ with h1 | h1 <;> rcases hs.2.1 u₂ hu₂ k₀ with h2 | h2 <;> omega
          rw [← heq'] at hk₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₂
          rcases hs.2.1 u₂ hu₂ k₀ with h2 | h2 <;> omega
      exact absurd heq (ne_of_lt (Finset.card_lt_card hsub))
    · by_contra hne
      have hlt : ∃ k, u₂ k < u₁ k := by
        by_contra hall; push Not at hall
        exact hne (funext fun k => le_antisymm (hall k) (hle k))
      rcases hlt with ⟨k₀, hk₀⟩
      have hsub : Finset.univ.filter (fun k => u₂ k = z k + 1) ⊂
          Finset.univ.filter (fun k => u₁ k = z k + 1) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun k hk => ?_, fun heq' => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          have h1 : u₂ k ≤ u₁ k := hle k
          rcases hs.2.1 u₁ hu₁ k with h2 | h2 <;> omega
        · have hk₁ : k₀ ∈ Finset.univ.filter (fun k => u₁ k = z k + 1) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hs.2.1 u₁ hu₁ k₀ with h1 | h1 <;> rcases hs.2.1 u₂ hu₂ k₀ with h2 | h2 <;> omega
          rw [← heq'] at hk₁
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁
          rcases hs.2.1 u₁ hu₁ k₀ with h1 | h1 <;> omega
      exact absurd heq.symm (ne_of_lt (Finset.card_lt_card hsub))
  have hwt_range : S.image wt = Finset.range (d' + 2) := by
    apply Finset.eq_of_subset_of_card_le
    · intro n hn; rcases Finset.mem_image.mp hn with ⟨u, _, rfl⟩
      rw [Finset.mem_range]
      have hle : wt u ≤ d' + 1 := by
        calc wt u ≤ (Finset.univ : Finset (Fin (d' + 1))).card := Finset.card_filter_le _ _
          _ = d' + 1 := Fintype.card_fin _
      omega
    · rw [Finset.card_range, Finset.card_image_of_injOn hwt_inj, hScard]
  have hall_r : ∀ r : Fin (d' + 2), ∃! u ∈ S, ∑ k : Fin (d' + 1), (u k - z k) = (r.val : ℤ) := by
    intro r
    have hr_mem : r.val ∈ S.image wt := by rw [hwt_range, Finset.mem_range]; exact r.isLt
    rcases Finset.mem_image.mp hr_mem with ⟨u, hu, hwu⟩
    refine ⟨u, ⟨hu, (hwt_eq u hu).trans (by exact_mod_cast hwu)⟩, ?_⟩
    rintro u' ⟨hu', hsu'⟩
    apply hwt_inj hu' hu
    have : (wt u' : ℤ) = (wt u : ℤ) := by rw [← hwt_eq u' hu', hsu', ← hwu]
    omega
  refine ⟨?_, fun u hu => ⟨fun k => by rcases hs.2.1 u hu k with hk | hk <;> [exact hk ▸ le_rfl; exact hk ▸ Int.le_add_one le_rfl],
      fun k => by change u k ≤ z k + 1; rcases hs.2.1 u hu k with hk | hk <;> [exact hk ▸ Int.le_add_one le_rfl; exact hk ▸ le_rfl]⟩, hall_r⟩
  obtain ⟨u0, ⟨hu0, hsu0⟩, _⟩ := hall_r 0
  simp only [Fin.val_zero, Nat.cast_zero] at hsu0
  have hu0_eq : u0 = z := by
    funext k
    have hwt0 : wt u0 = 0 := by have := hwt_eq u0 hu0; omega
    have hempty : Finset.univ.filter (fun l => u0 l = z l + 1) = ∅ := Finset.card_eq_zero.mp hwt0
    have hnk : k ∉ Finset.univ.filter (fun l => u0 l = z l + 1) := by rw [hempty]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnk
    rcases hs.2.1 u0 hu0 k with hk | hk
    · exact hk
    · exact (hnk hk).elim
  exact hu0_eq ▸ hu0
private lemma finset_image_insert_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (a : α) (s : Finset α) :
    (insert a s).image f = insert (f a) (s.image f) := by
  ext u; simp only [Finset.mem_image, Finset.mem_insert]
  constructor
  · rintro ⟨v, rfl | hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨v, hv, rfl⟩
  · rintro (rfl | ⟨v, hv, rfl⟩)
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨v, Or.inr hv, rfl⟩
private lemma freud_topCycle_vanish_base {d' : ℕ} (Q : Finset (Fin (d' + 1) → ℤ))
    (hstep : ℝ) (hh : 0 < hstep)
    {z₀ : Fin (d' + 1) → ℤ} (hz₀Q : z₀ ∈ Q) (hz₀_max : ∀ z ∈ Q, z 0 ≤ z₀ 0)
    (c : (freudComplex Q hstep hh).chain.obj (d' + 1))
    (hc : (freudComplex Q hstep hh).chain.d d' c = 0)
    (σ : (freudComplex Q hstep hh).Simp (d' + 1))
    (hs : IsFreudSimpIn z₀ (σ.1.image (fun i => ((freudVerts Q).equivFin.symm i).1)))
    (hrcard : ((σ.1.image (fun i => ((freudVerts Q).equivFin.symm i).1)).filter (fun u => u 0 = z₀ 0)).card = 1) :
    c σ = 0 := by
  let K := freudComplex Q hstep hh
  let V := freudVerts Q
  let eV : Fin V.card ≃ V := V.equivFin.symm
  let vertOf : Fin V.card → (Fin (d' + 1) → ℤ) := fun i => (eV i).1
  have hvert_inj : Function.Injective vertOf := fun i j hij => eV.injective (Subtype.ext hij)
  obtain ⟨hz0_in, _, hall_r⟩ := freud_topSimp_struct Q hstep hh σ z₀ hs
  have hz0_pre : ∃ i0 : Fin (d' + 2), vertOf (K.vert σ i0) = z₀ := by
    rcases Finset.mem_image.mp hz0_in with ⟨v, hv, hvv⟩
    have hsurj : Function.Surjective (fun j : Fin (d' + 2) => (⟨K.vert σ j, K.vert_mem σ j⟩ : σ.1)) :=
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun j₁ j₂ hj => (K.vert_strictMono σ).injective (congr_arg Subtype.val hj),
         by rw [Fintype.card_fin, Fintype.card_coe, σ.2.2]⟩).2
    obtain ⟨j, hj⟩ := hsurj ⟨v, hv⟩
    have hjv : K.vert σ j = v := congr_arg Subtype.val hj
    exact ⟨j, by dsimp only [vertOf]; rw [hjv]; exact hvv⟩
  rcases hz0_pre with ⟨i0, hi0⟩
  let τ : K.Simp d' := K.face σ i0
  have huniq : ∀ (η : K.Simp (d' + 1)) (j : Fin (d' + 2)), K.face η j = τ → η = σ := by
    intro η j hface
    rcases (Finset.mem_filter.mp η.2.1).2 with ⟨z', hz'Q, hs'⟩
    obtain ⟨hz'_in, hbounds', _⟩ := freud_topSimp_struct Q hstep hh η z' hs'
    have hτ_top : ∀ u ∈ τ.1.image vertOf, u 0 = z₀ 0 + 1 := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      rcases Finset.mem_erase.mp hv with ⟨hne, hvσ⟩
      have hne_z0 : vertOf v ≠ z₀ := fun h => hne (hvert_inj (h.trans hi0.symm))
      have hnot_z0 : vertOf v 0 ≠ z₀ 0 := by
        intro h0
        have hmem1 : z₀ ∈ (σ.1.image vertOf).filter (fun u => u 0 = z₀ 0) :=
          Finset.mem_filter.mpr ⟨hz0_in, rfl⟩
        have hmem2 : vertOf v ∈ (σ.1.image vertOf).filter (fun u => u 0 = z₀ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hvσ, h0⟩
        have hsub : ({z₀, vertOf v} : Finset _) ⊆ (σ.1.image vertOf).filter (fun u => u 0 = z₀ 0) := by
          intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact hmem1
          · rw [Finset.mem_singleton.mp ha']; exact hmem2
        have hcard2 : ({z₀, vertOf v} : Finset _).card = 2 := Finset.card_pair hne_z0.symm
        have hle := Finset.card_le_card hsub
        have hrc : ((σ.1.image vertOf).filter (fun u => u 0 = z₀ 0)).card = 1 := by convert hrcard
        omega
      rcases hs.2.1 (vertOf v) (Finset.mem_image_of_mem _ hvσ) 0 with h | h
      · exact (hnot_z0 h).elim
      · exact h
    obtain ⟨u_top, ⟨hu_top, hsu_top⟩, _⟩ := hall_r (Fin.last (d' + 1))
    simp only [Fin.val_last] at hsu_top
    have hu_top_eq : u_top = fun k => z₀ k + 1 := by
      funext k
      by_contra hne
      have hlt : u_top k - z₀ k = 0 := by rcases hs.2.1 u_top hu_top k with hk | hk; omega; exact (hne hk).elim
      have hsum_lt : ∑ l : Fin (d' + 1), (u_top l - z₀ l) < d' + 1 := by
        have h1 : ∀ l : Fin (d' + 1), u_top l - z₀ l ≤ 1 := fun l => by rcases hs.2.1 u_top hu_top l with hl | hl <;> omega
        have h2 := Finset.sum_lt_sum (fun l _ => h1 l) ⟨k, Finset.mem_univ k, by omega⟩
        simpa using h2
      omega
    have hu_top_in_τ : u_top ∈ τ.1.image vertOf := by
      rcases Finset.mem_image.mp hu_top with ⟨v, hv, hvv⟩
      have hne : v ≠ K.vert σ i0 := fun h => by
        have h1 := hvv.symm.trans ((congr_arg vertOf h).trans hi0)
        have h0 := congr_fun h1 0; rw [hu_top_eq] at h0; dsimp only at h0; omega
      exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hne, hv⟩, hvv⟩
    have hτ_sub_η : τ.1 ⊆ η.1 := hface ▸ Finset.erase_subset _ _
    have hu_top_in_η : u_top ∈ η.1.image vertOf := Finset.image_subset_image hτ_sub_η hu_top_in_τ
    have hz'0_le : z' 0 ≤ z₀ 0 := hz₀_max z' hz'Q
    have hz'0_eq : z' 0 = z₀ 0 := by
      have hle2 : u_top 0 ≤ z' 0 + 1 := (hbounds' u_top hu_top_in_η).2 0
      rw [hu_top_eq] at hle2; dsimp only at hle2; omega
    have hz'_nτ : z' ∉ τ.1.image vertOf := fun h => by have := hτ_top z' h; omega
    obtain ⟨u1, ⟨hu1, hsu1⟩, _⟩ := hall_r ⟨1, by omega⟩
    dsimp only at hsu1
    have hu1_in_τ : u1 ∈ τ.1.image vertOf := by
      rcases Finset.mem_image.mp hu1 with ⟨v, hv, hvv⟩
      have hne : v ≠ K.vert σ i0 := fun h => by
        have h1 := hvv.symm.trans ((congr_arg vertOf h).trans hi0)
        rw [h1] at hsu1; simp at hsu1
      exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hne, hv⟩, hvv⟩
    have hu1_eq : ∀ k : Fin (d' + 1), k ≠ 0 → u1 k = z₀ k := by
      intro k hk
      have hu1_0 : u1 0 = z₀ 0 + 1 := hτ_top u1 hu1_in_τ
      by_contra hne
      have huk : u1 k = z₀ k + 1 := (hs.2.1 u1 hu1 k).resolve_left hne
      have hsum_ge : 2 ≤ ∑ l : Fin (d' + 1), (u1 l - z₀ l) := by
        have hsub : ({0, k} : Finset (Fin (d' + 1))) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun l _ _ => by rcases hs.2.1 u1 hu1 l with hl | hl <;> [exact sub_nonneg.mpr hl.ge; exact sub_nonneg.mpr (by rw [hl]; exact Int.le_add_one le_rfl)])
        rw [Finset.sum_pair hk.symm, hu1_0, huk] at hle; omega
      omega
    have hz'_eq : z' = z₀ := by
      funext k
      by_cases hk : k = 0
      · exact hk ▸ hz'0_eq
      · have h1 : z' k ≤ u1 k := (hbounds' u1 (Finset.image_subset_image hτ_sub_η hu1_in_τ)).1 k
        have h2 : u_top k ≤ z' k + 1 := (hbounds' u_top hu_top_in_η).2 k
        rw [hu1_eq k hk] at h1; rw [hu_top_eq] at h2; dsimp only at h2; omega
    have himg_eq : η.1.image vertOf = σ.1.image vertOf := by
      have hη_ins : insert (K.vert η j) τ.1 = η.1 := by
        rw [← hface]; exact Finset.insert_erase (K.vert_mem η j)
      have hη_er : η.1.image vertOf = insert (vertOf (K.vert η j)) (τ.1.image vertOf) := by
        rw [← hη_ins]; exact finset_image_insert_eq vertOf (K.vert η j) τ.1
      have hσ_ins : insert (K.vert σ i0) τ.1 = σ.1 := Finset.insert_erase (K.vert_mem σ i0)
      have hσ_er : σ.1.image vertOf = insert z₀ (τ.1.image vertOf) := by
        rw [← hσ_ins, ← hi0]; exact finset_image_insert_eq vertOf (K.vert σ i0) τ.1
      have hveq : vertOf (K.vert η j) = z₀ := by
        have hmem : z₀ ∈ insert (vertOf (K.vert η j)) (τ.1.image vertOf) := by
          rw [← hη_er, ← hz'_eq]; exact hz'_in
        rcases Finset.mem_insert.mp hmem with h1 | h1
        · exact h1.symm
        · exact (hz'_nτ (hz'_eq ▸ h1)).elim
      rw [hη_er, hveq, hσ_er]
    apply Subtype.ext
    exact Finset.image_injective hvert_inj himg_eq
  have hzero : (K.chain.d d' c) τ = 0 := by rw [hc, Finsupp.zero_apply]
  have hsum : c = ∑ η ∈ c.support, c η • Finsupp.single η 1 := by
    ext η; by_cases h1 : c η = 0 <;> simp [h1, Finsupp.single_apply]
  have heval : (K.chain.d d' c) τ = (-1 : ℝ) ^ i0.val * c σ := by
    conv_lhs => rw [hsum]
    rw [map_sum, Finsupp.finsetSum_apply]
    by_cases hσs : σ ∈ c.support
    · rw [Finset.sum_eq_single σ]
      · rw [map_smul, chainD_single, Finsupp.smul_apply, Finsupp.finsetSum_apply]
        rw [Finset.sum_eq_single i0]
        · rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
        · intro j _ hji0
          have hne : K.face σ j ≠ τ := fun heq => by
            have h1 : (K.face σ j).1 = (K.face σ i0).1 := congr_arg Subtype.val heq
            have hmem : K.vert σ i0 ∈ (K.face σ j).1 :=
              Finset.mem_erase.mpr ⟨(K.vert_strictMono σ).injective.ne hji0.symm, K.vert_mem σ i0⟩
            rw [h1] at hmem; exact (Finset.mem_erase.mp hmem).1 rfl
          rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
        · intro hi0'; exact absurd (Finset.mem_univ i0) hi0'
      · intro η _ hησ
        rw [map_smul, chainD_single, Finsupp.smul_apply, Finsupp.finsetSum_apply]
        rw [Finset.sum_eq_zero, smul_zero]
        intro j _
        have hne : K.face η j ≠ τ := fun heq => hησ (huniq η j heq)
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
      · intro h'; exact absurd hσs h'
    · have hc0 : c σ = 0 := Finsupp.notMem_support_iff.mp hσs
      rw [hc0, mul_zero]
      apply Finset.sum_eq_zero; intro η hη
      have hησ : η ≠ σ := fun h => hσs (h ▸ hη)
      rw [map_smul, chainD_single, Finsupp.smul_apply, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_zero, smul_zero]
      intro j _
      have hne : K.face η j ≠ τ := fun heq => hησ (huniq η j heq)
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
  rw [heval] at hzero
  have hsign : (-1 : ℝ) ^ i0.val ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp hzero).resolve_left hsign
private lemma freud_topCycle_vanish_step {d' : ℕ} (Q : Finset (Fin (d' + 1) → ℤ))
    (hstep : ℝ) (hh : 0 < hstep)
    {z₀ : Fin (d' + 1) → ℤ} (hz₀Q : z₀ ∈ Q)
    (c : (freudComplex Q hstep hh).chain.obj (d' + 1))
    (hc : (freudComplex Q hstep hh).chain.d d' c = 0)
    (r : ℕ)
    (ihr : ∀ σ : (freudComplex Q hstep hh).Simp (d' + 1),
      IsFreudSimpIn z₀ (σ.1.image (fun i => ((freudVerts Q).equivFin.symm i).1)) →
      ((σ.1.image (fun i => ((freudVerts Q).equivFin.symm i).1)).filter (fun u => u 0 = z₀ 0)).card = r + 1 →
      c σ = 0)
    (σ : (freudComplex Q hstep hh).Simp (d' + 1))
    (hs : IsFreudSimpIn z₀ (σ.1.image (fun i => ((freudVerts Q).equivFin.symm i).1)))
    (hrcard : ((σ.1.image (fun i => ((freudVerts Q).equivFin.symm i).1)).filter (fun u => u 0 = z₀ 0)).card = r + 2) :
    c σ = 0 := by
  let K := freudComplex Q hstep hh
  let V := freudVerts Q
  let eV : Fin V.card ≃ V := V.equivFin.symm
  let vertOf : Fin V.card → (Fin (d' + 1) → ℤ) := fun i => (eV i).1
  have hvert_inj : Function.Injective vertOf := fun i j hij => eV.injective (Subtype.ext hij)
  obtain ⟨hz0_in, _, hall_r⟩ := freud_topSimp_struct Q hstep hh σ z₀ hs
  obtain ⟨u_top, ⟨hu_top, hsu_top⟩, _⟩ := hall_r (Fin.last (d' + 1))
  simp only [Fin.val_last] at hsu_top
  have hu_top_eq : u_top = fun k => z₀ k + 1 := by
    funext k; by_contra hne
    have h1 : ∀ l : Fin (d' + 1), u_top l - z₀ l ≤ 1 := fun l => by rcases hs.2.1 u_top hu_top l with hl | hl <;> omega
    have h2 := Finset.sum_lt_sum (fun l _ => h1 l) ⟨k, Finset.mem_univ k, by rcases hs.2.1 u_top hu_top k with hk | hk <;> [omega; exact (hne hk).elim]⟩
    have h2' : ∑ l : Fin (d' + 1), (u_top l - z₀ l) < (d' + 1 : ℤ) := by simpa using h2
    omega
  have hr_lt : r + 2 < d' + 2 := by
    have hne_top : u_top ∉ (σ.1.image vertOf).filter (fun u => u 0 = z₀ 0) := by
      simp only [Finset.mem_filter, hu_top_eq]; omega
    have hu_top' : u_top ∈ σ.1.image vertOf := by convert hu_top
    have hssub : (σ.1.image vertOf).filter (fun u => u 0 = z₀ 0) ⊂ σ.1.image vertOf :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => hne_top (h.symm ▸ hu_top')⟩
    have hlt := Finset.card_lt_card hssub
    have himg_c : (σ.1.image vertOf).card = σ.1.card :=
      Finset.card_image_of_injective (s := (σ.1 : Finset (Fin V.card))) hvert_inj
    have hrc : ((σ.1.image vertOf).filter (fun u => u 0 = z₀ 0)).card = r + 2 := by convert hrcard
    rw [himg_c, σ.2.2, hrc] at hlt
    omega
  obtain ⟨ur, ⟨hur, hsur⟩, _⟩ := hall_r ⟨r, by omega⟩
  obtain ⟨ur1, ⟨hur1, hsur1⟩, _⟩ := hall_r ⟨r + 1, by omega⟩
  obtain ⟨ur2, ⟨hur2, hsur2⟩, _⟩ := hall_r ⟨r + 2, by omega⟩
  dsimp only at hsur hsur1 hsur2
  have hwt_mono : ∀ (a b : Fin (d' + 2)) (ua ub : Fin (d' + 1) → ℤ),
      ua ∈ σ.1.image vertOf → ub ∈ σ.1.image vertOf →
      ∑ k, (ua k - z₀ k) = (a.val : ℤ) → ∑ k, (ub k - z₀ k) = (b.val : ℤ) →
      a ≤ b → ua ≤ ub := by
    intro a b ua ub hua hub ha hb hab
    rcases hs.2.2 ua hua ub hub with hle | hge
    · exact hle
    · have hsum_le : ∑ k, (ub k - z₀ k) ≤ ∑ k, (ua k - z₀ k) :=
        Finset.sum_le_sum fun k _ => sub_le_sub_right (hge k) _
      have heq : ua = ub := by
        funext k; by_contra hne
        have hlt : ∑ l : Fin (d' + 1), (ub l - z₀ l) < ∑ l : Fin (d' + 1), (ua l - z₀ l) :=
          Finset.sum_lt_sum (fun l _ => sub_le_sub_right (hge l) (z₀ l))
            ⟨k, Finset.mem_univ k, sub_lt_sub_right (lt_of_le_of_ne (hge k) (Ne.symm hne)) (z₀ k)⟩
        omega
      exact heq ▸ le_rfl
  have hur1_0 : ur1 0 = z₀ 0 := by
    by_contra hne
    have hur1_top : ur1 0 = z₀ 0 + 1 := (hs.2.1 ur1 hur1 0).resolve_left hne
    have hsub_lt : (σ.1.image vertOf).filter (fun u => u 0 = z₀ 0) ⊆
        (Finset.range (r + 1)).attach.image (fun j => Classical.choose (hall_r ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩)) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu_in, hu0⟩
      have hlt_ur1 : ¬ ur1 ≤ u := fun hle => by have h0 : ur1 0 ≤ u 0 := hle 0; omega
      have hu_lt : u ≤ ur1 := (hs.2.2 u hu_in ur1 hur1).resolve_right hlt_ur1
      have hsu_lt : ∑ k, (u k - z₀ k) < (r + 1 : ℤ) := by
        have hlt : ∑ l : Fin (d' + 1), (u l - z₀ l) < ∑ l : Fin (d' + 1), (ur1 l - z₀ l) :=
          Finset.sum_lt_sum (fun l _ => sub_le_sub_right (hu_lt l) (z₀ l))
            ⟨0, Finset.mem_univ 0, by omega⟩
        rw [hsur1] at hlt; push_cast at hlt; exact hlt
      have hsu_nn : 0 ≤ ∑ k, (u k - z₀ k) :=
        Finset.sum_nonneg fun l _ => by rcases hs.2.1 u hu_in l with hl | hl <;> [exact sub_nonneg.mpr hl.ge; exact sub_nonneg.mpr (by rw [hl]; exact Int.le_add_one le_rfl)]
      let jn : ℕ := (∑ k, (u k - z₀ k)).toNat
      have hjn_lt : jn < r + 1 := by omega
      refine Finset.mem_image.mpr ⟨⟨jn, Finset.mem_range.mpr hjn_lt⟩, Finset.mem_attach _ _, ?_⟩
      symm
      exact (hall_r ⟨jn, by omega⟩).unique ⟨hu_in, by dsimp only; omega⟩ (Classical.choose_spec (hall_r ⟨jn, by omega⟩)).1
    have hle := Finset.card_le_card hsub_lt
    have hle2 := Finset.card_image_le (s := (Finset.range (r + 1)).attach)
      (f := fun j : {x // x ∈ Finset.range (r + 1)} =>
        Classical.choose (hall_r ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩))
    rw [Finset.card_attach, Finset.card_range] at hle2
    have hrc : ((σ.1.image vertOf).filter (fun u => u 0 = z₀ 0)).card = r + 2 := by convert hrcard
    omega
  have hur_0 : ur 0 = z₀ 0 := by
    have hle := hwt_mono ⟨r, by omega⟩ ⟨r + 1, by omega⟩ ur ur1 hur hur1 hsur hsur1 (by simp)
    have h0 : ur 0 ≤ ur1 0 := hle 0
    rcases hs.2.1 ur hur 0 with h1 | h1 <;> omega
  have hur2_0 : ur2 0 = z₀ 0 + 1 := by
    by_contra hne
    have hur2_bot : ur2 0 = z₀ 0 := (hs.2.1 ur2 hur2 0).resolve_right hne
    have hsub_ge : (Finset.range (r + 3)).attach.image
        (fun j => Classical.choose (hall_r ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩)) ⊆
        (σ.1.image vertOf).filter (fun u => u 0 = z₀ 0) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨⟨jn, hjn⟩, _, rfl⟩
      have hspec := (Classical.choose_spec (hall_r ⟨jn, by have := Finset.mem_range.mp hjn; omega⟩)).1
      refine Finset.mem_filter.mpr ⟨by convert hspec.1, ?_⟩
      have hle := hwt_mono ⟨jn, by have := Finset.mem_range.mp hjn; omega⟩ ⟨r + 2, by omega⟩ _ ur2
        (by convert hspec.1) (by convert hur2) hspec.2 hsur2 (by rw [Fin.le_iff_val_le_val]; simp; have := Finset.mem_range.mp hjn; omega)
      have h0 : Classical.choose (hall_r ⟨jn, by have := Finset.mem_range.mp hjn; omega⟩) 0 ≤ ur2 0 := hle 0
      rcases hs.2.1 _ hspec.1 0 with h1 | h1 <;> omega
    have hinj : Function.Injective (fun j : {x // x ∈ Finset.range (r + 3)} =>
        Classical.choose (hall_r ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩)) := by
      intro j₁ j₂ heq
      have h1 := (Classical.choose_spec (hall_r ⟨j₁.1, by have := Finset.mem_range.mp j₁.2; omega⟩)).1.2
      have h2 := (Classical.choose_spec (hall_r ⟨j₂.1, by have := Finset.mem_range.mp j₂.2; omega⟩)).1.2
      dsimp only at h1 h2 heq
      rw [heq] at h1
      exact Subtype.ext (by omega)
    have hle := Finset.card_le_card hsub_ge
    have hrc : ((σ.1.image vertOf).filter (fun u => u 0 = z₀ 0)).card = r + 2 := by convert hrcard
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Finset.card_range, hrc] at hle
    omega
  let ur1' : Fin (d' + 1) → ℤ := fun k => if k = 0 then z₀ 0 + 1 else ur k
  have hur1'_lt_ur2 : ur1' ≤ ur2 := by
    have hle := hwt_mono ⟨r, by omega⟩ ⟨r + 2, by omega⟩ ur ur2 hur hur2 hsur hsur2 (by simp)
    intro k; dsimp only [ur1']; split_ifs with hk
    · rw [hk, hur2_0]
    · exact hle k
  have hur_le_ur1' : ur ≤ ur1' := by
    intro k; dsimp only [ur1']; split_ifs with hk
    · rw [hk, hur_0]; omega
    · exact le_rfl
  have hur1'_ne_ur1 : ur1' ≠ ur1 := fun h => by
    have h0 := congr_fun h 0; simp [ur1', hur1_0] at h0
  have hur1'_in_V : ur1' ∈ V := by
    refine Finset.mem_biUnion.mpr ⟨z₀, hz₀Q, Finset.mem_image.mpr
      ⟨fun k => decide (ur1' k = z₀ k + 1), Finset.mem_univ _, funext fun k => ?_⟩⟩
    by_cases hk : k = 0
    · subst hk; simp [ur1']
    · simp only [ur1', hk, ite_false]
      rcases hs.2.1 ur hur k with h1 | h1 <;> simp [h1]
  have hur1_pre : ∃ i1 : Fin (d' + 2), vertOf (K.vert σ i1) = ur1 := by
    rcases Finset.mem_image.mp hur1 with ⟨v, hv, hvv⟩
    have hsurj : Function.Surjective (fun j : Fin (d' + 2) => (⟨K.vert σ j, K.vert_mem σ j⟩ : σ.1)) :=
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun j₁ j₂ hj => (K.vert_strictMono σ).injective (congr_arg Subtype.val hj),
         by rw [Fintype.card_fin, Fintype.card_coe, σ.2.2]⟩).2
    obtain ⟨j, hj⟩ := hsurj ⟨v, hv⟩
    have hjv : K.vert σ j = v := congr_arg Subtype.val hj
    exact ⟨j, by dsimp only [vertOf]; rw [hjv]; exact hvv⟩
  rcases hur1_pre with ⟨i1, hi1⟩
  let τ : K.Simp d' := K.face σ i1
  let v1' : Fin V.card := eV.symm ⟨ur1', hur1'_in_V⟩
  have hv1'_val : vertOf v1' = ur1' := by simp [vertOf, v1']
  have hv1'_nτ : v1' ∉ τ.1 := by
    intro hmem
    have hu_in_σ : ur1' ∈ σ.1.image vertOf := hv1'_val ▸ Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hmem)
    have hsum_ur1' : ∑ k : Fin (d' + 1), (ur1' k - z₀ k) = (r + 1 : ℤ) := by
      have hdiff : ∑ k : Fin (d' + 1), (ur1' k - z₀ k) - ∑ k : Fin (d' + 1), (ur k - z₀ k) = 1 := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (0 : Fin (d' + 1))]
        · simp [ur1', hur_0]
        · intro k _ hk; simp [ur1', hk]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      omega
    exact hur1'_ne_ur1 ((hall_r ⟨r + 1, by omega⟩).unique ⟨hu_in_σ, by dsimp only; push_cast; exact hsum_ur1'⟩ ⟨hur1, hsur1⟩)
  have hσ'_img : (insert v1' τ.1).image vertOf = insert ur1' (τ.1.image vertOf) := by
    rw [← hv1'_val]; exact finset_image_insert_eq vertOf v1' τ.1
  have hσ'_freud : IsFreudSimpIn z₀ ((insert v1' τ.1).image vertOf) := by
    rw [hσ'_img]
    refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
    · intro u hu k
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · by_cases hk : k = 0
        · subst hk; right; simp [ur1']
        · dsimp only [ur1']; rw [if_neg hk]; exact hs.2.1 ur hur k
      · exact hs.2.1 u (Finset.image_subset_image (Finset.erase_subset _ _) hu') k
    · intro u₁ hu₁ u₂ hu₂
      have hcmp : ∀ u ∈ τ.1.image vertOf, u ≤ ur1' ∨ ur1' ≤ u := by
        intro u hu
        have hu_σ : u ∈ σ.1.image vertOf := Finset.image_subset_image (Finset.erase_subset _ _) hu
        have hu_ne : u ≠ ur1 := by
          rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
          intro h; exact (Finset.mem_erase.mp hv).1 (hvert_inj (h.trans hi1.symm))
        have hsu_nn : 0 ≤ ∑ k, (u k - z₀ k) :=
          Finset.sum_nonneg fun l _ => by rcases hs.2.1 u hu_σ l with hl | hl <;> [exact sub_nonneg.mpr hl.ge; exact sub_nonneg.mpr (by rw [hl]; exact Int.le_add_one le_rfl)]
        have hsu_le : ∑ k, (u k - z₀ k) ≤ (d' + 1 : ℤ) := by
          calc ∑ k, (u k - z₀ k) ≤ ∑ _k : Fin (d' + 1), (1 : ℤ) :=
                Finset.sum_le_sum fun l _ => by rcases hs.2.1 u hu_σ l with hl | hl <;> omega
            _ = (d' + 1 : ℤ) := by simp
        let jn : ℕ := (∑ k, (u k - z₀ k)).toNat
        have hjn_eq : (jn : ℤ) = ∑ k, (u k - z₀ k) := Int.toNat_of_nonneg hsu_nn
        have hjn_ne : jn ≠ r + 1 := fun h =>
          hu_ne ((hall_r ⟨r + 1, by omega⟩).unique ⟨hu_σ, by dsimp only; omega⟩ ⟨hur1, hsur1⟩)
        by_cases hlt : jn ≤ r
        · left
          exact (hwt_mono ⟨jn, by omega⟩ ⟨r, by omega⟩ u ur hu_σ hur (by dsimp only; omega) hsur (by rw [Fin.le_iff_val_le_val]; exact hlt)).trans hur_le_ur1'
        · right
          exact hur1'_lt_ur2.trans (hwt_mono ⟨r + 2, by omega⟩ ⟨jn, by omega⟩ ur2 u hur2 hu_σ hsur2 (by dsimp only; omega) (by rw [Fin.le_iff_val_le_val]; dsimp only; omega))
      rcases Finset.mem_insert.mp hu₁ with rfl | h1 <;> rcases Finset.mem_insert.mp hu₂ with rfl | h2
      · left; exact le_rfl
      · exact (hcmp u₂ h2).symm
      · exact hcmp u₁ h1
      · exact hs.2.2 u₁ (Finset.image_subset_image (Finset.erase_subset _ _) h1)
          u₂ (Finset.image_subset_image (Finset.erase_subset _ _) h2)
  let σ' : K.Simp (d' + 1) :=
    ⟨insert v1' τ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z₀, hz₀Q, hσ'_freud⟩,
     by
       have hc : (insert v1' τ.1).card = τ.1.card + 1 :=
         Finset.card_insert_of_notMem (s := (τ.1 : Finset (Fin V.card))) hv1'_nτ
       rw [hc, τ.2.2]⟩
  have hσ'_card : ((σ'.1.image vertOf).filter (fun u => u 0 = z₀ 0)).card = r + 1 := by
    have h1 : (σ'.1.image vertOf).filter (fun u => u 0 = z₀ 0) =
        ((σ.1.image vertOf).filter (fun u => u 0 = z₀ 0)).erase ur1 := by
      rw [hσ'_img]
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | hu, hu0⟩
        · simp [ur1'] at hu0
        · rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
          rcases Finset.mem_erase.mp hv with ⟨hne, hvσ⟩
          exact ⟨fun h => hne (hvert_inj (h.trans hi1.symm)), Finset.mem_image_of_mem _ hvσ, hu0⟩
      · rintro ⟨hne, huσ, hu0⟩
        rcases Finset.mem_image.mp huσ with ⟨v, hvσ, rfl⟩
        refine ⟨Or.inr (Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨fun h => hne (by rw [h, hi1]), hvσ⟩, rfl⟩), hu0⟩
    have hrc : ((σ.1.image vertOf).filter (fun u => u 0 = z₀ 0)).card = r + 2 := by convert hrcard
    rw [h1, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hur1, hur1_0⟩), hrc]; omega
  have hcσ'0 : c σ' = 0 := ihr σ' hσ'_freud hσ'_card
  have htwo : ∀ (η : K.Simp (d' + 1)) (j : Fin (d' + 2)), K.face η j = τ → η = σ ∨ η = σ' := by
    intro η j hface
    rcases (Finset.mem_filter.mp η.2.1).2 with ⟨z', _, hs'⟩
    obtain ⟨_, hbounds', _⟩ := freud_topSimp_struct Q hstep hh η z' hs'
    have hτ_sub_η : τ.1 ⊆ η.1 := hface ▸ Finset.erase_subset _ _
    have hz0_in_τ : z₀ ∈ τ.1.image vertOf := by
      rcases Finset.mem_image.mp hz0_in with ⟨v, hv, hvv⟩
      have hne : v ≠ K.vert σ i1 := fun h => by
        have h1 := hvv.symm.trans ((congr_arg vertOf h).trans hi1)
        rw [← h1] at hsur1; simp at hsur1; omega
      exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hne, hv⟩, hvv⟩
    have hu_top_in_τ : u_top ∈ τ.1.image vertOf := by
      rcases Finset.mem_image.mp hu_top with ⟨v, hv, hvv⟩
      have hne : v ≠ K.vert σ i1 := fun h => by
        have h1 := hvv.symm.trans ((congr_arg vertOf h).trans hi1)
        rw [← h1] at hsur1; omega
      exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hne, hv⟩, hvv⟩
    have hz'_eq : z' = z₀ := by
      funext k
      have h1 : z' k ≤ z₀ k := (hbounds' z₀ (Finset.image_subset_image hτ_sub_η hz0_in_τ)).1 k
      have h2 : u_top k ≤ z' k + 1 := (hbounds' u_top (Finset.image_subset_image hτ_sub_η hu_top_in_τ)).2 k
      rw [hu_top_eq] at h2; dsimp only at h2; omega
    let w := vertOf (K.vert η j)
    have hw_in_η : w ∈ η.1.image vertOf := Finset.mem_image_of_mem _ (K.vert_mem η j)
    have hur_in_τ : ur ∈ τ.1.image vertOf := by
      rcases Finset.mem_image.mp hur with ⟨v, hv, hvv⟩
      have hne : v ≠ K.vert σ i1 := fun h => by
        have h1 := hvv.symm.trans ((congr_arg vertOf h).trans hi1); rw [← h1] at hsur1; omega
      exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hne, hv⟩, hvv⟩
    have hur2_in_τ : ur2 ∈ τ.1.image vertOf := by
      rcases Finset.mem_image.mp hur2 with ⟨v, hv, hvv⟩
      have hne : v ≠ K.vert σ i1 := fun h => by
        have h1 := hvv.symm.trans ((congr_arg vertOf h).trans hi1); rw [← h1] at hsur1; omega
      exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hne, hv⟩, hvv⟩
    have hs'_z0 : IsFreudSimpIn z₀ (η.1.image vertOf) := hz'_eq ▸ hs'
    obtain ⟨_, _, hall_r_η⟩ := freud_topSimp_struct Q hstep hh η z₀ hs'_z0
    have hη_ins : insert (K.vert η j) τ.1 = η.1 := by
      rw [← hface]; exact Finset.insert_erase (K.vert_mem η j)
    have hη_er : η.1.image vertOf = insert w (τ.1.image vertOf) := by
      rw [← hη_ins]; exact finset_image_insert_eq vertOf (K.vert η j) τ.1
    have hw_wt : ∑ k : Fin (d' + 1), (w k - z₀ k) = (r + 1 : ℤ) := by
      obtain ⟨u_mid, ⟨hu_mid, hsu_mid⟩, _⟩ := hall_r_η ⟨r + 1, by omega⟩
      dsimp only at hsu_mid
      have hu_nτ : u_mid ∉ τ.1.image vertOf := fun h => by
        have hu_σ := Finset.image_subset_image (Finset.erase_subset _ _) h
        have hu_eq : u_mid = ur1 := (hall_r ⟨r + 1, by omega⟩).unique ⟨hu_σ, hsu_mid⟩ ⟨hur1, hsur1⟩
        rcases Finset.mem_image.mp h with ⟨v, hv, hvv⟩
        exact (Finset.mem_erase.mp hv).1 (hvert_inj (hvv.trans (hu_eq.trans hi1.symm)))
      rw [hη_er] at hu_mid
      have hweq : u_mid = w := (Finset.mem_insert.mp hu_mid).resolve_right hu_nτ
      exact hweq ▸ hsu_mid
    have hur_le_w : ur ≤ w := by
      rcases hs'_z0.2.2 ur (Finset.image_subset_image hτ_sub_η hur_in_τ) w hw_in_η with h1 | h1
      · exact h1
      · have := Finset.sum_le_sum (s := Finset.univ) fun k _ => sub_le_sub_right (h1 k) (z₀ k); omega
    have hw_le_ur2 : w ≤ ur2 := by
      rcases hs'_z0.2.2 w hw_in_η ur2 (Finset.image_subset_image hτ_sub_η hur2_in_τ) with h1 | h1
      · exact h1
      · have := Finset.sum_le_sum (s := Finset.univ) fun k _ => sub_le_sub_right (h1 k) (z₀ k); omega
    have hw_cases : w = ur1 ∨ w = ur1' := by
      rcases hs'_z0.2.1 w hw_in_η 0 with hw0 | hw0
      · left
        have hne0_sum : ∑ k ∈ Finset.univ.erase (0 : Fin (d' + 1)), (ur2 k - ur k) = 1 := by
          have htot : ∑ k : Fin (d' + 1), (ur2 k - ur k) = 2 := by
            have : ∑ k : Fin (d' + 1), (ur2 k - ur k) =
                ∑ k, (ur2 k - z₀ k) - ∑ k, (ur k - z₀ k) := by
              rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _; ring
            omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (d' + 1))), hur2_0, hur_0] at htot
          omega
        have hw_ne0_sum : ∑ k ∈ Finset.univ.erase (0 : Fin (d' + 1)), (w k - ur k) = 1 := by
          have htot : ∑ k : Fin (d' + 1), (w k - ur k) = 1 := by
            have : ∑ k : Fin (d' + 1), (w k - ur k) =
                ∑ k, (w k - z₀ k) - ∑ k, (ur k - z₀ k) := by
              rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _; ring
            omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (d' + 1))), hw0, hur_0] at htot
          omega
        have hur1_ne0_sum : ∑ k ∈ Finset.univ.erase (0 : Fin (d' + 1)), (ur1 k - ur k) = 1 := by
          have htot : ∑ k : Fin (d' + 1), (ur1 k - ur k) = 1 := by
            have : ∑ k : Fin (d' + 1), (ur1 k - ur k) =
                ∑ k, (ur1 k - z₀ k) - ∑ k, (ur k - z₀ k) := by
              rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _; ring
            omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (d' + 1))), hur1_0, hur_0] at htot
          omega
        have hur1_le_ur2 := hwt_mono ⟨r + 1, by omega⟩ ⟨r + 2, by omega⟩ ur1 ur2 hur1 hur2 hsur1 hsur2 (by simp)
        funext k
        by_cases hk : k = 0
        · rw [hk, hw0, hur1_0]
        · have hdiff_w : ∑ l ∈ Finset.univ.erase (0 : Fin (d' + 1)), (ur2 l - w l) = 0 := by
            have : ∑ l ∈ Finset.univ.erase (0 : Fin (d' + 1)), (ur2 l - w l) =
                ∑ l ∈ Finset.univ.erase (0 : Fin (d' + 1)), (ur2 l - ur l) -
                ∑ l ∈ Finset.univ.erase (0 : Fin (d' + 1)), (w l - ur l) := by
              rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro l _; ring
            omega
          have hdiff_ur1 : ∑ l ∈ Finset.univ.erase (0 : Fin (d' + 1)), (ur2 l - ur1 l) = 0 := by
            have : ∑ l ∈ Finset.univ.erase (0 : Fin (d' + 1)), (ur2 l - ur1 l) =
                ∑ l ∈ Finset.univ.erase (0 : Fin (d' + 1)), (ur2 l - ur l) -
                ∑ l ∈ Finset.univ.erase (0 : Fin (d' + 1)), (ur1 l - ur l) := by
              rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro l _; ring
            omega
          have hwk_eq := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sub_nonneg.mpr (hw_le_ur2 l))).mp hdiff_w k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
          have hur1k_eq := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sub_nonneg.mpr (hur1_le_ur2 l))).mp hdiff_ur1 k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
          omega
      · right
        have htot : ∑ k : Fin (d' + 1), (w k - ur k) = 1 := by
          have : ∑ k : Fin (d' + 1), (w k - ur k) =
              ∑ k, (w k - z₀ k) - ∑ k, (ur k - z₀ k) := by
            rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _; ring
          omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (d' + 1))), hw0, hur_0] at htot
        have hne0 : ∑ k ∈ Finset.univ.erase (0 : Fin (d' + 1)), (w k - ur k) = 0 := by omega
        funext k
        dsimp only [ur1']
        split_ifs with hk
        · rw [hk, hw0]
        · have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sub_nonneg.mpr (hur_le_w l))).mp hne0 k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
          omega
    rcases hw_cases with hweq | hweq
    · left
      apply Subtype.ext; apply Finset.image_injective hvert_inj
      have hσ_ins : insert (K.vert σ i1) τ.1 = σ.1 := Finset.insert_erase (K.vert_mem σ i1)
      have hσ_er : σ.1.image vertOf = insert ur1 (τ.1.image vertOf) := by
        rw [← hσ_ins, ← hi1]; exact finset_image_insert_eq vertOf (K.vert σ i1) τ.1
      rw [hη_er, hweq, hσ_er]
    · right
      apply Subtype.ext; apply Finset.image_injective hvert_inj
      rw [hη_er, hweq]; exact hσ'_img.symm
  have hzero : (K.chain.d d' c) τ = 0 := by rw [hc, Finsupp.zero_apply]
  have hsum : c = ∑ η ∈ c.support, c η • Finsupp.single η 1 := by
    ext η; by_cases h1 : c η = 0 <;> simp [h1, Finsupp.single_apply]
  have heval : (K.chain.d d' c) τ = (-1 : ℝ) ^ i1.val * c σ := by
    conv_lhs => rw [hsum]
    rw [map_sum, Finsupp.finsetSum_apply]
    by_cases hσs : σ ∈ c.support
    · rw [Finset.sum_eq_single σ]
      · rw [map_smul, chainD_single, Finsupp.smul_apply, Finsupp.finsetSum_apply]
        rw [Finset.sum_eq_single i1]
        · rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
        · intro j _ hji1
          have hne : K.face σ j ≠ τ := fun heq => by
            have h1 : (K.face σ j).1 = (K.face σ i1).1 := congr_arg Subtype.val heq
            have hmem : K.vert σ i1 ∈ (K.face σ j).1 :=
              Finset.mem_erase.mpr ⟨(K.vert_strictMono σ).injective.ne hji1.symm, K.vert_mem σ i1⟩
            rw [h1] at hmem; exact (Finset.mem_erase.mp hmem).1 rfl
          rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
        · intro hi1'; exact absurd (Finset.mem_univ i1) hi1'
      · intro η hη hησ
        rw [map_smul, chainD_single, Finsupp.smul_apply, Finsupp.finsetSum_apply]
        rw [Finset.sum_eq_zero, smul_zero]
        intro j _
        by_cases hfj : K.face η j = τ
        · rcases htwo η j hfj with rfl | rfl
          · exact (hησ rfl).elim
          · exact absurd hcσ'0 (Finsupp.mem_support_iff.mp hη)
        · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hfj), smul_zero]
      · intro h'; exact absurd hσs h'
    · have hc0 : c σ = 0 := Finsupp.notMem_support_iff.mp hσs
      rw [hc0, mul_zero]
      apply Finset.sum_eq_zero; intro η hη
      have hησ : η ≠ σ := fun h => hσs (h ▸ hη)
      rw [map_smul, chainD_single, Finsupp.smul_apply, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_zero, smul_zero]
      intro j _
      by_cases hfj : K.face η j = τ
      · rcases htwo η j hfj with rfl | rfl
        · exact (hησ rfl).elim
        · exact absurd hcσ'0 (Finsupp.mem_support_iff.mp hη)
      · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hfj), smul_zero]
  rw [heval] at hzero
  have hsign : (-1 : ℝ) ^ i1.val ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp hzero).resolve_left hsign
private lemma freud_topCycle_vanish_maxCube {d' : ℕ} (Q : Finset (Fin (d' + 1) → ℤ))
    (hstep : ℝ) (hh : 0 < hstep)
    {z₀ : Fin (d' + 1) → ℤ} (hz₀Q : z₀ ∈ Q) (hz₀_max : ∀ z ∈ Q, z 0 ≤ z₀ 0)
    (c : (freudComplex Q hstep hh).chain.obj (d' + 1))
    (hc : (freudComplex Q hstep hh).chain.d d' c = 0)
    (σ : (freudComplex Q hstep hh).Simp (d' + 1))
    (hs : IsFreudSimpIn z₀ (σ.1.image (fun i => ((freudVerts Q).equivFin.symm i).1))) :
    c σ = 0 := by
  have hc_z0 : ∀ (r : ℕ) (σ : (freudComplex Q hstep hh).Simp (d' + 1)),
      IsFreudSimpIn z₀ (σ.1.image (fun i => ((freudVerts Q).equivFin.symm i).1)) →
      ((σ.1.image (fun i => ((freudVerts Q).equivFin.symm i).1)).filter (fun u => u 0 = z₀ 0)).card = r + 1 →
      c σ = 0 := by
    intro r
    induction r with
    | zero => exact fun σ hs hcard => freud_topCycle_vanish_base Q hstep hh hz₀Q hz₀_max c hc σ hs hcard
    | succ r ihr => exact fun σ hs hcard => freud_topCycle_vanish_step Q hstep hh hz₀Q c hc r ihr σ hs hcard
  obtain ⟨hz0_in, _, _⟩ := freud_topSimp_struct Q hstep hh σ z₀ hs
  have hpos : 0 < ((σ.1.image (fun i => ((freudVerts Q).equivFin.symm i).1)).filter (fun u => u 0 = z₀ 0)).card :=
    Finset.card_pos.mpr ⟨z₀, Finset.mem_filter.mpr ⟨hz0_in, rfl⟩⟩
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  exact hc_z0 r σ hs hr
theorem freudComplex_H_top_subsingleton {d : ℕ} (hd : 1 ≤ d)
    (Q : Finset (Fin d → ℤ)) (h : ℝ) (hh : 0 < h) :
    Subsingleton ((freudComplex Q h hh).chain.H d) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  suffices hcyc0 : ∀ (m : ℕ) (Q : Finset (Fin (d' + 1) → ℤ)), Q.card = m →
      ∀ c : (freudComplex Q h hh).chain.obj (d' + 1),
        (freudComplex Q h hh).chain.d d' c = 0 → c = 0 by
    have h0 : ∀ z : (freudComplex Q h hh).chain.cycles (d' + 1), z = 0 := fun z =>
      Subtype.ext (hcyc0 Q.card Q rfl z.val z.property)
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
    rw [h0 a, h0 b]
  intro m
  induction m with
  | zero =>
    intro Q hcard c _
    have hQ0 : Q = ∅ := Finset.card_eq_zero.mp hcard
    have hempty : IsEmpty ((freudComplex Q h hh).Simp (d' + 1)) := ⟨fun σ => by
      rcases (Finset.mem_filter.mp σ.2.1).2 with ⟨z, hzQ, _⟩
      rw [hQ0] at hzQ; exact Finset.notMem_empty z hzQ⟩
    have : Subsingleton ((freudComplex Q h hh).chain.obj (d' + 1)) := Finsupp.uniqueOfLeft.instSubsingleton
    exact Subsingleton.elim c 0
  | succ m ih =>
    intro Q hcard c hc
    let K := freudComplex Q h hh
    let V := freudVerts Q
    let eV : Fin V.card ≃ V := V.equivFin.symm
    let vertOf : Fin V.card → (Fin (d' + 1) → ℤ) := fun i => (eV i).1
    have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z₀, hz₀Q, hz₀_max⟩ := Finset.exists_max_image Q (fun z => z 0) hQne
    have hc_van_z0 : ∀ σ : K.Simp (d' + 1), IsFreudSimpIn z₀ (σ.1.image vertOf) → c σ = 0 :=
      fun σ hs => freud_topCycle_vanish_maxCube Q h hh hz₀Q hz₀_max c hc σ hs
    let Q' := Q.erase z₀
    have hQ'_card : Q'.card = m := by rw [Finset.card_erase_of_mem hz₀Q, hcard]; omega
    let K' := freudComplex Q' h hh
    let S' : Finset (Finset (Fin V.card)) :=
      Finset.univ.filter fun σ => ∃ z ∈ Q', IsFreudSimpIn z (σ.image vertOf)
    have hS'_sub : S' ⊆ K.simplices := fun σ hσ => by
      rcases (Finset.mem_filter.mp hσ).2 with ⟨z, hzQ', hs⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, Finset.mem_of_mem_erase hzQ', hs⟩
    have hS'_down : ∀ σ ∈ S', ∀ τ ⊆ σ, τ.Nonempty → τ ∈ S' := fun σ hσ τ hτ hτne => by
      rcases (Finset.mem_filter.mp hσ).2 with ⟨z, hzQ', hs⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzQ', hτne.image _,
        fun w hw => hs.2.1 w (Finset.image_subset_image hτ hw),
        fun w₁ hw₁ w₂ hw₂ => hs.2.2 w₁ (Finset.image_subset_image hτ hw₁) w₂ (Finset.image_subset_image hτ hw₂)⟩
    let Ksub := K.Subcomplex S' hS'_sub hS'_down
    have hKsub_car : Ksub.carrier = K'.carrier := by
      rw [freudComplex_carrier Q' h hh]
      apply Set.Subset.antisymm
      · rintro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨σ, hσ, hxσ⟩
        rcases (Finset.mem_filter.mp hσ).2 with ⟨z, hzQ', hs⟩
        exact Set.mem_iUnion₂.mpr ⟨z, hzQ', freudComplex_geom_subset_gridCube hh hs hxσ⟩
      · rintro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨z, hzQ', hxz⟩
        obtain ⟨s, hs, _, hxs⟩ := mem_freud_convexHull_of_gridCube hh hxz
        have hs_subV : ∀ w ∈ s, w ∈ V := fun w hw => by
          refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_of_mem_erase hzQ', Finset.mem_image.mpr
            ⟨fun k => decide (w k = z k + 1), Finset.mem_univ _, funext fun k => ?_⟩⟩
          rcases hs.2.1 w hw k with h1 | h1 <;> simp [h1]
        let σ : Finset (Fin V.card) := s.attach.image fun w => eV.symm ⟨w.1, hs_subV w.1 w.2⟩
        have hσ_img : σ.image vertOf = s := by
          ext w; simp only [σ, vertOf, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simp [hu]
          · intro hw; exact ⟨eV.symm ⟨w, hs_subV w hw⟩, ⟨w, hw, rfl⟩, by simp⟩
        have hσ_mem : σ ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzQ', hσ_img ▸ hs⟩
        refine Set.mem_iUnion₂.mpr ⟨σ, hσ_mem, ?_⟩
        have himg : Ksub.pos '' (σ : Set (Fin V.card)) =
            (fun (w : Fin (d' + 1) → ℤ) k => h * (w k : ℝ)) '' (s : Set (Fin (d' + 1) → ℤ)) := by
          ext y; simp only [Set.mem_image, Finset.mem_coe, ← hσ_img, Finset.mem_image]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨vertOf i, ⟨i, hi, rfl⟩, rfl⟩
          · rintro ⟨w, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
        change x ∈ convexHull ℝ (Ksub.pos '' (σ : Set (Fin V.card)))
        rw [himg]; exact hxs
    have hK'_sub : Subsingleton (K'.chain.H (d' + 1)) := by
      have h0 : ∀ z : K'.chain.cycles (d' + 1), z = 0 := fun z => Subtype.ext (ih Q' hQ'_card z.val z.property)
      refine ⟨fun x y => ?_⟩
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [h0 a, h0 b]
    have hSing'_sub : Subsingleton ((SingC K'.carrier).H (d' + 1)) :=
      (LinearEquiv.ofBijective _ (K'.toSing_bijective (d' + 1))).symm.toEquiv.subsingleton
    have hSingSub_sub : Subsingleton ((SingC Ksub.carrier).H (d' + 1)) := hKsub_car ▸ hSing'_sub
    have hKsub_H_sub : Subsingleton (Ksub.chain.H (d' + 1)) :=
      (LinearEquiv.ofBijective _ (Ksub.toSing_bijective (d' + 1))).toEquiv.subsingleton
    have hc_in_S' : ∀ σ ∈ c.support, σ.1 ∈ S' := by
      intro σ hσ
      rcases (Finset.mem_filter.mp σ.2.1).2 with ⟨z, hzQ, hs⟩
      by_cases hz : z = z₀
      · subst hz; exact absurd (hc_van_z0 σ hs) (Finsupp.mem_support_iff.mp hσ)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, Finset.mem_erase.mpr ⟨hz, hzQ⟩, hs⟩
    let cSub : Ksub.chain.obj (d' + 1) :=
      Finsupp.lsum ℝ (fun σ : K.Simp (d' + 1) =>
        if h : σ.1 ∈ S' then
          LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
            (Finsupp.single (⟨σ.1, h, σ.2.2⟩ : Ksub.Simp (d' + 1)) (1 : ℝ))
        else 0) c
    let incl := K.subcomplexIncl hS'_sub hS'_down
    have hcSub_eq : incl.f (d' + 1) cSub = c := by
      have hsum : c = ∑ σ ∈ c.support, c σ • Finsupp.single σ 1 := by
        ext σ; by_cases h1 : c σ = 0 <;> simp [h1, Finsupp.single_apply]
      dsimp only [cSub, incl, subcomplexIncl]
      conv_lhs => rw [hsum]
      conv_rhs => rw [hsum]
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl; intro σ hσ
      simp only [map_smul, Finsupp.lsum_single, dif_pos (hc_in_S' σ hσ), LinearMap.smulRight_apply,
        LinearMap.id_apply, one_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rfl
    have hcSub_cyc : Ksub.chain.d d' cSub = 0 := by
      have hinj : Function.Injective (incl.f d') :=
        Finsupp.mapDomain_injective (fun _ _ h => Subtype.ext (congr_arg (fun x : K.Simp d' => x.1) h))
      apply hinj; rw [map_zero]
      have hcomm := LinearMap.congr_fun (incl.comm d') cSub
      simp only [LinearMap.comp_apply] at hcomm
      rw [← hcomm, hcSub_eq, hc]
    have h0 : Ksub.chain.mkH (d' + 1) ⟨cSub, hcSub_cyc⟩ = 0 := Subsingleton.elim _ _
    rw [QChain.mkH_eq_zero_iff] at h0
    rcases h0 with ⟨b, hb⟩
    dsimp only at hb
    have hsub_top := Ksub.chain_obj_subsingleton_of_gt (p := d' + 2) (by omega)
    rw [Subsingleton.elim b 0, map_zero] at hb
    rw [← hcSub_eq, ← hb, map_zero]
theorem singC_H_ge_subsingleton_of_open_pi {d : ℕ} (hd : 1 ≤ d)
    (V : Set (Fin d → ℝ)) (hV : IsOpen V) (i : ℕ) (hi : d ≤ i) :
    Subsingleton ((SingC V).H i) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨z₁, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨z₂, rfl⟩ := Submodule.mkQ_surjective _ y
  rw [← sub_eq_zero, ← map_sub]
  change (SingC V).mkH i (z₁ - z₂) = 0
  rw [QChain.mkH_eq_zero_iff]
  let z := (z₁ - z₂).val
  let Kz : Set (Fin d → ℝ) := ⋃ σ ∈ z.support, Set.range (fun t : StdSimp i => (σ t).val)
  have hKz_sub : Kz ⊆ V := by
    rintro p hp; rcases Set.mem_iUnion₂.mp hp with ⟨σ, _, t, rfl⟩; exact (σ t).property
  have hKz_comp : IsCompact Kz := by
    have : Kz = ⋃ σ : z.support, Set.range (fun t : StdSimp i => (σ.1 t).val) := by ext p; simp [Kz]
    rw [this]
    refine isCompact_iUnion fun σ => ?_
    have hStd_comp : CompactSpace (StdSimp i) := by
      exact isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (i + 1)))
    exact isCompact_range (continuous_subtype_val.comp σ.1.continuous)
  have hcov_ex : ∃ (Q : Finset (Fin d → ℤ)) (h : ℝ) (hh : 0 < h),
      Kz ⊆ (freudComplex Q h hh).carrier ∧ (freudComplex Q h hh).carrier ⊆ V := by
    by_cases hne : Kz.Nonempty
    ·
      have hball : ∀ p ∈ Kz, ∃ r > 0, Metric.ball p (2 * r) ⊆ V := fun p hp => by
        obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hV p (hKz_sub hp)
        exact ⟨ε / 2, half_pos hε, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
      obtain ⟨t, ht_cov⟩ := hKz_comp.elim_finite_subcover
        (fun p : Kz => Metric.ball p.1 (Classical.choose (hball p.1 p.2)))
        (fun _ => Metric.isOpen_ball)
        (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (Classical.choose_spec (hball p hp)).1⟩)
      have ht_ne : t.Nonempty := by
        obtain ⟨p, hp⟩ := hne
        rcases Set.mem_iUnion₂.mp (ht_cov hp) with ⟨q, hqt, _⟩
        exact ⟨q, hqt⟩
      let ρ : ℝ := t.inf' ht_ne (fun q => Classical.choose (hball q.1 q.2))
      have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff ht_ne).mpr fun q _ => (Classical.choose_spec (hball q.1 q.2)).1
      have hρ_sub : ∀ p ∈ Kz, Metric.ball p ρ ⊆ V := by
        intro p hp x hx
        rcases Set.mem_iUnion₂.mp (ht_cov hp) with ⟨q, hqt, hpq⟩
        have hρ_le : ρ ≤ Classical.choose (hball q.1 q.2) := Finset.inf'_le _ hqt
        have hxq : dist x q.1 < 2 * Classical.choose (hball q.1 q.2) := by
          calc dist x q.1 ≤ dist x p + dist p q.1 := dist_triangle _ _ _
            _ < ρ + Classical.choose (hball q.1 q.2) := add_lt_add hx hpq
            _ ≤ 2 * Classical.choose (hball q.1 q.2) := by linarith
        exact (Classical.choose_spec (hball q.1 q.2)).2 hxq
      let h : ℝ := ρ / 2
      have hh : 0 < h := half_pos hρ_pos
      obtain ⟨R, hR⟩ := hKz_comp.isBounded.subset_closedBall (0 : Fin d → ℝ)
      let B : ℤ := Nat.ceil ((max R 0) / h) + 2
      let box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-B) B
      let Q : Finset (Fin d → ℤ) := box.filter (fun w => (gridCube h w ∩ Kz).Nonempty)
      refine ⟨Q, h, hh, ?_, ?_⟩
      · rw [freudComplex_carrier]
        intro p hp
        let w : Fin d → ℤ := fun k => Int.floor (p k / h)
        have hpw : p ∈ gridCube h w := fun k => by
          constructor
          · exact (le_div_iff₀' hh).mp (Int.floor_le (p k / h))
          · exact ((div_le_iff₀' hh).mp (Int.lt_floor_add_one (p k / h)).le)
        have hw_box : w ∈ box := by
          rw [Fintype.mem_piFinset]; intro k; rw [Finset.mem_Icc]
          have hpR : dist p 0 ≤ R := hR hp
          have hpk : |p k| ≤ max R 0 := by
            have h1 : |p k| ≤ dist p 0 := by simpa [Real.dist_eq] using dist_le_pi_dist p 0 k
            exact h1.trans (hpR.trans (le_max_left R 0))
          have hdiv : |p k / h| ≤ (max R 0) / h := by rw [abs_div, abs_of_pos hh]; exact div_le_div_of_nonneg_right hpk hh.le
          have hceil : (max R 0) / h ≤ (Nat.ceil ((max R 0) / h) : ℝ) := Nat.le_ceil _
          have hlo : -((Nat.ceil ((max R 0) / h) : ℝ) + 1) ≤ (w k : ℝ) := by
            have := (abs_le.mp hdiv).1
            have := Int.lt_floor_add_one (p k / h)
            linarith
          have hhi : (w k : ℝ) ≤ (Nat.ceil ((max R 0) / h) : ℝ) := by
            have := (abs_le.mp hdiv).2
            have := Int.floor_le (p k / h)
            linarith
          constructor
          · have : (-B : ℝ) ≤ (w k : ℝ) := by dsimp only [B]; push_cast; linarith
            exact_mod_cast this
          · have : (w k : ℝ) ≤ (B : ℝ) := by dsimp only [B]; push_cast; linarith
            exact_mod_cast this
        exact Set.mem_iUnion₂.mpr ⟨w, Finset.mem_filter.mpr ⟨hw_box, p, hpw, hp⟩, hpw⟩
      · rw [freudComplex_carrier]
        rintro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨w, hwQ, hxw⟩
        rcases (Finset.mem_filter.mp hwQ).2 with ⟨p, hpw, hpKz⟩
        apply hρ_sub p hpKz
        have hdist : dist x p ≤ h := by
          rw [dist_pi_le_iff hh.le]; intro k; rw [Real.dist_eq, abs_le]
          have ⟨lx, ux⟩ := hxw k; have ⟨lp, up⟩ := hpw k; constructor <;> linarith
        exact lt_of_le_of_lt hdist (half_lt_self hρ_pos)
    · refine ⟨∅, 1, one_pos, ?_, ?_⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.empty_subset _
      · rw [freudComplex_carrier]; simp
  obtain ⟨Q, h, hh, hKz_P, hP_V⟩ := hcov_ex
  let K := freudComplex Q h hh
  let iPV : C(K.carrier, V) := ⟨fun p => ⟨p.1, hP_V p.2⟩, continuous_subtype_val.subtype_mk _⟩
  let zP : (SingC K.carrier).obj i :=
    Finsupp.lsum ℝ (fun σ : C(StdSimp i, V) =>
      if hs : ∀ t, (σ t).val ∈ K.carrier then
        LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
          (Finsupp.single (⟨fun t => ⟨(σ t).val, hs t⟩,
            (continuous_subtype_val.comp σ.continuous).subtype_mk _⟩ : C(StdSimp i, K.carrier)) (1 : ℝ))
      else 0) z
  have hzP_eq : (SingC.map iPV).f i zP = z := by
    have hsum : z = ∑ σ ∈ z.support, z σ • Finsupp.single σ 1 := by
      ext σ; by_cases h : z σ = 0 <;> simp [h, Finsupp.single_apply]
    dsimp only [zP]
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl; intro σ hσ
    have hs : ∀ t, (σ t).val ∈ K.carrier := fun t =>
      hKz_P (Set.mem_iUnion₂.mpr ⟨σ, hσ, t, rfl⟩)
    simp only [map_smul, Finsupp.lsum_single, dif_pos hs, LinearMap.smulRight_apply,
      LinearMap.id_apply, one_smul]
    congr 1; rw [SingC.map_single]; congr 1
  have hKH_sub : Subsingleton (K.chain.H i) := by
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact freudComplex_H_top_subsingleton hd Q h hh
    · exact K.chain_H_subsingleton_of_gt hlt
  have hSingP_sub : Subsingleton ((SingC K.carrier).H i) :=
    (LinearEquiv.ofBijective _ (K.toSing_bijective i)).symm.toEquiv.subsingleton
  cases i with
  | zero => omega
  | succ i' =>
    have hzP_cyc : (SingC K.carrier).d i' zP = 0 := by
      have hinj : Function.Injective ((SingC.map iPV).f i') :=
        Finsupp.mapDomain_injective (fun f₁ f₂ h => by
          apply ContinuousMap.ext; intro t; apply Subtype.ext
          exact congr_arg (fun y : V => y.val) (congr_arg (fun g : C(StdSimp i', V) => g t) h))
      apply hinj; rw [map_zero]
      have hc := LinearMap.congr_fun ((SingC.map iPV).comm i') zP
      simp only [LinearMap.comp_apply] at hc
      rw [← hc, hzP_eq]
      exact (z₁ - z₂).property
    have h0 : (SingC K.carrier).mkH (i' + 1) ⟨zP, hzP_cyc⟩ = 0 := Subsingleton.elim _ _
    rw [QChain.mkH_eq_zero_iff] at h0
    rcases h0 with ⟨bP, hbP⟩
    refine ⟨(SingC.map iPV).f (i' + 2) bP, ?_⟩
    have hc := LinearMap.congr_fun ((SingC.map iPV).comm (i' + 1)) bP
    simp only [LinearMap.comp_apply] at hc
    rw [hc, hbP, hzP_eq]
theorem singC_H_gt_subsingleton_of_manifold {d : ℕ} (hd : 1 ≤ d)
    (X : Type) [TopologicalSpace X]
    (Us : Finset (Set X))
    (hopen : ∀ U ∈ Us, IsOpen U)
    (hchart : ∀ U ∈ Us, ∃ (V : Set (Fin d → ℝ)), IsOpen V ∧ Nonempty (U ≃ₜ V))
    (hcov : (⋃ U ∈ Us, U) = Set.univ)
    (i : ℕ) (hi : d < i) :
    Subsingleton ((SingC X).H i) := by
  suffices hsub : ∀ (S : Finset (Set X)), S ⊆ Us →
      ∀ j, d < j → Subsingleton ((SingC (⋃ U ∈ S, U : Set X)).H j) by
    have h := hsub Us (Finset.Subset.refl _) i hi
    let e : (⋃ U ∈ Us, U : Set X) ≃ₜ X :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, hcov ▸ Set.mem_univ x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
    exact (SingC.HEquivOfHomotopyEquiv e.toHomotopyEquiv i).symm.toEquiv.subsingleton
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ j _
    have : IsEmpty (⋃ U ∈ (∅ : Finset (Set X)), U : Set X) := ⟨fun x => by have hx := x.property; simp at hx⟩
    exact SingC.H_empty_subsingleton j
  | insert A S hA ih =>
    intro hAS j hj
    have hA_mem : A ∈ Us := hAS (Finset.mem_insert_self A S)
    have hS_sub : S ⊆ Us := fun U hU => hAS (Finset.mem_insert_of_mem hU)
    let W : Set X := ⋃ U ∈ insert A S, U
    let WS : Set X := ⋃ U ∈ S, U
    let U₁ : Set W := {x | x.val ∈ A}
    let U₂ : Set W := {x | x.val ∈ WS}
    have hU₁_open : IsOpen U₁ := (hopen A hA_mem).preimage continuous_subtype_val
    have hU₂_open : IsOpen U₂ := by
      have hWS_open : IsOpen WS := by
        have : WS = ⋃ U : S, U.1 := by ext x; simp [WS]
        rw [this]; exact isOpen_iUnion fun U => hopen U.1 (hS_sub U.2)
      exact hWS_open.preimage continuous_subtype_val
    have hU_cov : U₁ ∪ U₂ = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, U₁, U₂, Set.mem_ofPred_eq]
      have hx := x.property
      simp only [W, Finset.mem_insert, Set.mem_iUnion, exists_prop] at hx
      rcases hx with ⟨U, rfl | hU, hxU⟩
      · left; exact hxU
      · right; exact Set.mem_iUnion₂.mpr ⟨U, hU, hxU⟩
    obtain ⟨VA, hVA_open, ⟨eA⟩⟩ := hchart A hA_mem
    let eU₁ : U₁ ≃ₜ A :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun a => ⟨⟨a.val, Set.mem_iUnion₂.mpr ⟨A, Finset.mem_insert_self A S, a.property⟩⟩, a.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    have h1 : Subsingleton ((SingC U₁).H j) := by
      have := singC_H_ge_subsingleton_of_open_pi hd VA hVA_open j hj.le
      exact (SingC.HEquivOfHomotopyEquiv (eU₁.trans eA).toHomotopyEquiv j).toEquiv.subsingleton
    let eU₂ : U₂ ≃ₜ WS :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun b => ⟨⟨b.val, by
          rcases Set.mem_iUnion₂.mp b.property with ⟨U, hU, hbU⟩
          exact Set.mem_iUnion₂.mpr ⟨U, Finset.mem_insert_of_mem hU, hbU⟩⟩, b.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := Continuous.subtype_mk
          (Continuous.subtype_mk continuous_subtype_val fun b => by
            rcases Set.mem_iUnion₂.mp b.property with ⟨U, hU, hbU⟩
            exact Set.mem_iUnion₂.mpr ⟨U, Finset.mem_insert_of_mem hU, hbU⟩)
          (fun b => b.property) }
    have h2 : Subsingleton ((SingC U₂).H j) := by
      have := ih hS_sub j hj
      exact (SingC.HEquivOfHomotopyEquiv eU₂.toHomotopyEquiv j).toEquiv.subsingleton
    cases j with
    | zero => omega
    | succ k =>
      have hk : d ≤ k := by omega
      have hWS_open : IsOpen WS := by
        have : WS = ⋃ U : S, U.1 := by ext x; simp [WS]
        rw [this]; exact isOpen_iUnion fun U => hopen U.1 (hS_sub U.2)
      let Vint : Set (Fin d → ℝ) := {v | ∃ hv : v ∈ VA, (eA.symm ⟨v, hv⟩).val ∈ WS}
      have hVint_open : IsOpen Vint := by
        have hopen_in_VA : IsOpen {v : VA | (eA.symm v).val ∈ WS} :=
          hWS_open.preimage (continuous_subtype_val.comp eA.symm.continuous)
        have himg : Subtype.val '' {v : VA | (eA.symm v).val ∈ WS} = Vint := by
          ext v; simp [Vint]
        rw [← himg]
        exact hVA_open.isOpenMap_subtype_val _ hopen_in_VA
      let eInt : (U₁ ∩ U₂ : Set W) ≃ₜ Vint :=
        { toFun := fun x =>
            ⟨(eA ⟨x.val.val, x.property.1⟩).val,
             ⟨(eA ⟨x.val.val, x.property.1⟩).property, by
               have h1 := eA.symm_apply_apply ⟨x.val.val, x.property.1⟩
               rw [h1]; exact x.property.2⟩⟩
          invFun := fun v =>
            let a := eA.symm ⟨v.val, v.property.1⟩
            ⟨⟨a.val, Set.mem_iUnion₂.mpr ⟨A, Finset.mem_insert_self A S, a.property⟩⟩,
             ⟨a.property, v.property.2⟩⟩
          left_inv := fun x => by
            apply Subtype.ext; apply Subtype.ext
            exact congr_arg (fun a : A => a.val) (eA.symm_apply_apply ⟨x.val.val, x.property.1⟩)
          right_inv := fun v => by
            apply Subtype.ext
            exact congr_arg (fun u : VA => u.val) (eA.apply_symm_apply ⟨v.val, v.property.1⟩)
          continuous_toFun :=
            (continuous_subtype_val.comp (eA.continuous.comp
              ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _
          continuous_invFun :=
            ((continuous_subtype_val.comp (eA.symm.continuous.comp
              (continuous_subtype_val.subtype_mk _))).subtype_mk _).subtype_mk _ }
      have h3 : Subsingleton ((SingC (U₁ ∩ U₂ : Set W)).H k) := by
        have := singC_H_ge_subsingleton_of_open_pi hd Vint hVint_open k hk
        exact (SingC.HEquivOfHomotopyEquiv eInt.toHomotopyEquiv k).toEquiv.subsingleton
      exact mayerVietoris_subsingleton hU₁_open hU₂_open hU_cov h1 h2 h3
theorem lefschetz_fixed_point_free {N : ℕ}
    {Y U : Set (Fin N → ℝ)} (hY_comp : IsCompact Y) (hU_open : IsOpen U) (hYU : Y ⊆ U)
    (r : C(U, Y)) (hr_ret : ∀ y : Y, r ⟨y.1, hYU y.2⟩ = y)
    (f : C(Y, Y)) (hf_nfp : ∀ y : Y, f y ≠ y)
    (hf_htpy : Nonempty (ContinuousMap.Homotopy f (ContinuousMap.id Y))) :
    (∀ i, Module.Finite ℝ ((SingC Y).H i)) ∧
    (∀ i, N < i → Subsingleton ((SingC Y).H i)) ∧
    ∑ i ∈ Finset.range (N + 1), (-1 : ℝ) ^ i * (Module.finrank ℝ ((SingC Y).H i) : ℝ) = 0 := by
  by_cases hYne : Y.Nonempty
  ·
    have hY_compactSpace : CompactSpace Y := isCompact_iff_compactSpace.mp hY_comp
    have hY_nonempty : Nonempty Y := hYne.to_subtype
    have hdisp_cont : Continuous (fun y : Y => dist (f y).val y.val) :=
      (continuous_subtype_val.comp f.continuous).dist continuous_subtype_val
    obtain ⟨y₀, _, hy₀_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hdisp_cont.continuousOn
    let δ : ℝ := dist (f y₀).val y₀.val
    have hδ_pos : 0 < δ := dist_pos.mpr (fun h => hf_nfp y₀ (Subtype.ext h))
    have hδ_le : ∀ y : Y, δ ≤ dist (f y).val y.val := fun y => hy₀_min (Set.mem_univ y)
    let W₀_sub : Set U := {u : U | dist (r u).val u.val < δ / 4}
    have hW₀_sub_open : IsOpen W₀_sub :=
      isOpen_lt ((continuous_subtype_val.comp r.continuous).dist continuous_subtype_val) continuous_const
    let W₀ : Set (Fin N → ℝ) := Subtype.val '' W₀_sub
    have hW₀_open : IsOpen W₀ := hU_open.isOpenMap_subtype_val _ hW₀_sub_open
    have hW₀_sub_U : W₀ ⊆ U := by rintro _ ⟨u, _, rfl⟩; exact u.2
    have hY_W₀ : Y ⊆ W₀ := fun y hy =>
      ⟨⟨y, hYU hy⟩, by
        change dist (r ⟨y, hYU hy⟩).val y < δ / 4
        rw [hr_ret ⟨y, hy⟩, dist_self]; linarith, rfl⟩
    have hball : ∀ y ∈ Y, ∃ r₀ > 0, Metric.ball y (2 * r₀) ⊆ W₀ := fun y hy => by
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hW₀_open y (hY_W₀ hy)
      exact ⟨ε / 2, half_pos hε, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
    obtain ⟨tcov, htcov⟩ := hY_comp.elim_finite_subcover
      (fun y : Y => Metric.ball y.1 (Classical.choose (hball y.1 y.2)))
      (fun _ => Metric.isOpen_ball)
      (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (Classical.choose_spec (hball y hy)).1⟩)
    have ht_ne : tcov.Nonempty := by
      rcases Set.mem_iUnion₂.mp (htcov y₀.2) with ⟨q, hqt, _⟩; exact ⟨q, hqt⟩
    let ρ : ℝ := tcov.inf' ht_ne (fun q => Classical.choose (hball q.1 q.2))
    have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff ht_ne).mpr fun q _ => (Classical.choose_spec (hball q.1 q.2)).1
    have hρ_sub : ∀ y ∈ Y, Metric.ball y ρ ⊆ W₀ := by
      intro y hy x hx
      rcases Set.mem_iUnion₂.mp (htcov hy) with ⟨q, hqt, hyq⟩
      have hle := Finset.inf'_le (f := fun q : Y => Classical.choose (hball q.1 q.2)) hqt
      exact (Classical.choose_spec (hball q.1 q.2)).2 (by
        calc dist x q.1 ≤ dist x y + dist y q.1 := dist_triangle _ _ _
          _ < ρ + Classical.choose (hball q.1 q.2) := add_lt_add hx hyq
          _ ≤ 2 * Classical.choose (hball q.1 q.2) := by linarith)
    let h : ℝ := min (ρ / 2) (δ / 10)
    have hh : 0 < h := lt_min (half_pos hρ_pos) (by positivity)
    have hh_ρ : h < ρ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ_pos)
    have hh_δ : 4 * h < 3 * δ / 4 := by have := min_le_right (ρ / 2) (δ / 10); linarith
    obtain ⟨R, hR⟩ := hY_comp.isBounded.subset_closedBall (0 : Fin N → ℝ)
    let B : ℤ := Nat.ceil ((max R 0) / h) + 2
    let box : Finset (Fin N → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-B) B
    let Q : Finset (Fin N → ℤ) := box.filter (fun w => (gridCube h w ∩ Y).Nonempty)
    let K := freudComplex Q h hh
    have hYP : Y ⊆ K.carrier := by
      rw [freudComplex_carrier]
      intro y hy
      let w : Fin N → ℤ := fun k => Int.floor (y k / h)
      have hyw : y ∈ gridCube h w := fun k =>
        ⟨(le_div_iff₀' hh).mp (Int.floor_le _), (div_le_iff₀' hh).mp (Int.lt_floor_add_one _).le⟩
      have hw_box : w ∈ box := by
        rw [Fintype.mem_piFinset]; intro k; rw [Finset.mem_Icc]
        have hyR : dist y 0 ≤ R := hR hy
        have hyk : |y k| ≤ max R 0 := by
          have h1 : |y k| ≤ dist y 0 := by simpa [Real.dist_eq] using dist_le_pi_dist y 0 k
          exact h1.trans (hyR.trans (le_max_left R 0))
        have hdiv : |y k / h| ≤ (max R 0) / h := by rw [abs_div, abs_of_pos hh]; exact div_le_div_of_nonneg_right hyk hh.le
        have hceil : (max R 0) / h ≤ (Nat.ceil ((max R 0) / h) : ℝ) := Nat.le_ceil _
        have hlo : -((Nat.ceil ((max R 0) / h) : ℝ) + 1) ≤ (w k : ℝ) := by
          have := (abs_le.mp hdiv).1; have := Int.lt_floor_add_one (y k / h); linarith
        have hhi : (w k : ℝ) ≤ (Nat.ceil ((max R 0) / h) : ℝ) := by
          have := (abs_le.mp hdiv).2; have := Int.floor_le (y k / h); linarith
        exact ⟨by exact_mod_cast (show (-B : ℝ) ≤ (w k : ℝ) by dsimp only [B]; push_cast; linarith),
               by exact_mod_cast (show (w k : ℝ) ≤ (B : ℝ) by dsimp only [B]; push_cast; linarith)⟩
      exact Set.mem_iUnion₂.mpr ⟨w, Finset.mem_filter.mpr ⟨hw_box, y, hyw, hy⟩, hyw⟩
    have hPW₀ : K.carrier ⊆ W₀ := by
      rw [freudComplex_carrier]
      rintro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨w, hwQ, hxw⟩
      rcases (Finset.mem_filter.mp hwQ).2 with ⟨y, hyw, hyY⟩
      apply hρ_sub y hyY
      have hdist : dist x y ≤ h := by
        rw [dist_pi_le_iff hh.le]; intro k; rw [Real.dist_eq, abs_le]
        have ⟨lx, ux⟩ := hxw k; have ⟨ly, uy⟩ := hyw k; constructor <;> linarith
      exact lt_of_le_of_lt hdist hh_ρ
    have hPU : K.carrier ⊆ U := hPW₀.trans hW₀_sub_U
    let rP : C(K.carrier, Y) :=
      ⟨fun x => r ⟨x.1, hPU x.2⟩, r.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
    let iYP : C(Y, K.carrier) :=
      ⟨fun y => ⟨y.1, hYP y.2⟩, continuous_subtype_val.subtype_mk _⟩
    let g : C(K.carrier, K.carrier) := iYP.comp (f.comp rP)
    have hrP_iYP : rP.comp iYP = ContinuousMap.id Y := by
      apply ContinuousMap.ext; intro y; exact hr_ret y
    have hg_disp : ∀ x : K.carrier, 4 * h < dist (g x).val x.val := by
      intro x
      have hxW₀ : x.val ∈ W₀ := hPW₀ x.2
      rcases hxW₀ with ⟨u, huW₀, hux⟩
      have hur : r ⟨x.val, hPU x.2⟩ = r u := congr_arg r (Subtype.ext hux.symm)
      have hrx : dist (rP x).val x.val < δ / 4 := by
        change dist (r ⟨x.val, hPU x.2⟩).val x.val < δ / 4
        rw [hur, ← hux]; exact huW₀
      have hfr : δ ≤ dist (f (rP x)).val (rP x).val := hδ_le (rP x)
      have htri : dist (f (rP x)).val (rP x).val ≤ dist (f (rP x)).val x.val + dist x.val (rP x).val :=
        dist_triangle _ _ _
      rw [dist_comm x.val (rP x).val] at htri
      change 4 * h < dist (f (rP x)).val x.val
      linarith
    have hP_fin : ∀ i, Module.Finite ℝ ((SingC K.carrier).H i) := fun i => by
      have := K.chain_H_finite i
      exact Module.Finite.equiv (LinearEquiv.ofBijective _ (K.toSing_bijective i))
    have hY_fin : ∀ i, Module.Finite ℝ ((SingC Y).H i) := fun i => by
      have := hP_fin i
      refine Module.Finite.of_surjective ((SingC.map rP).HMap i) (fun y => ⟨(SingC.map iYP).HMap i y, ?_⟩)
      rw [← LinearMap.comp_apply, ← QChainMap.HMap_comp, ← SingC.map_comp, hrP_iYP,
          SingC.map_id, QChainMap.HMap_id, LinearMap.id_apply]
    have hY_van : ∀ i, N < i → Subsingleton ((SingC Y).H i) := fun i hi => by
      have := K.chain_H_subsingleton_of_gt hi
      have hP_sub : Subsingleton ((SingC K.carrier).H i) :=
        (LinearEquiv.ofBijective _ (K.toSing_bijective i)).symm.toEquiv.subsingleton
      refine ⟨fun a b => ?_⟩
      have ha : ((SingC.map rP).HMap i) ((SingC.map iYP).HMap i a) = a := by
        rw [← LinearMap.comp_apply, ← QChainMap.HMap_comp, ← SingC.map_comp, hrP_iYP,
            SingC.map_id, QChainMap.HMap_id, LinearMap.id_apply]
      have hb : ((SingC.map rP).HMap i) ((SingC.map iYP).HMap i b) = b := by
        rw [← LinearMap.comp_apply, ← QChainMap.HMap_comp, ← SingC.map_comp, hrP_iYP,
            SingC.map_id, QChainMap.HMap_id, LinearMap.id_apply]
      rw [← ha, ← hb, Subsingleton.elim ((SingC.map iYP).HMap i a) ((SingC.map iYP).HMap i b)]
    have htr_g : ∀ i, LinearMap.trace ℝ ((SingC K.carrier).H i) ((SingC.map g).HMap i) =
        (Module.finrank ℝ ((SingC Y).H i) : ℝ) := by
      intro i
      have := hP_fin i; have := hY_fin i
      obtain ⟨H_f⟩ := hf_htpy
      have hg_eq : (SingC.map g).HMap i = ((SingC.map iYP).HMap i).comp ((SingC.map rP).HMap i) := by
        have hhtpy : ContinuousMap.Homotopy g (iYP.comp rP) :=
          { toFun := fun sx => iYP (H_f (sx.1, rP sx.2))
            continuous_toFun := iYP.continuous.comp (H_f.continuous.comp
              (continuous_fst.prodMk (rP.continuous.comp continuous_snd)))
            map_zero_left := fun x => by change iYP (H_f (0, rP x)) = iYP (f (rP x)); rw [H_f.apply_zero]
            map_one_left := fun x => by change iYP (H_f (1, rP x)) = iYP (rP x); rw [H_f.apply_one]; rfl }
        rw [SingC.HMap_eq_of_homotopy hhtpy i, SingC.map_comp, QChainMap.HMap_comp]
      rw [hg_eq]
      let iMap := (SingC.map iYP).HMap i
      let rMap := (SingC.map rP).HMap i
      have hri : rMap.comp iMap = LinearMap.id := by
        rw [← QChainMap.HMap_comp, ← SingC.map_comp, hrP_iYP, SingC.map_id, QChainMap.HMap_id]
      have hinj : Function.Injective iMap :=
        Function.LeftInverse.injective (fun y => LinearMap.congr_fun hri y)
      let Wq := (SingC K.carrier).H i ⧸ LinearMap.range iMap
      have hWq_fin : Module.Finite ℝ Wq :=
        Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
      have htr := trace_shortExact iMap (Submodule.mkQ (LinearMap.range iMap))
        hinj (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _).symm
        LinearMap.id (iMap.comp rMap) 0
        (by rw [LinearMap.comp_assoc, hri, LinearMap.comp_id])
        (by
          apply LinearMap.ext; intro x
          change Submodule.mkQ (LinearMap.range iMap) (iMap (rMap x)) = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨rMap x, rfl⟩)
      rw [htr, LinearMap.trace_id, map_zero, add_zero]
    have hP_comp : CompactSpace K.carrier := by
      have hcar_comp : IsCompact K.carrier := by
        rw [freudComplex_carrier]
        have : (⋃ z ∈ Q, gridCube h z) = ⋃ z : Q, gridCube h z.1 := by ext x; simp
        rw [this]
        refine isCompact_iUnion fun z => ?_
        have hpi : gridCube h z.1 = Set.univ.pi (fun k => Set.Icc (h * (z.1 k : ℝ)) (h * ((z.1 k : ℝ) + 1))) := by
          ext x; simp only [gridCube, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
        rw [hpi]; exact isCompact_univ_pi fun k => isCompact_Icc
      exact isCompact_iff_compactSpace.mp hcar_comp
    have hcov_star : ∀ x : K.carrier, ∃ v : Fin K.numVerts, x ∈ g ⁻¹' K.openStar v := fun x => by
      have := K.iUnion_openStar ▸ Set.mem_univ (g x)
      rcases Set.mem_iUnion.mp this with ⟨v, hv⟩
      exact ⟨v, hv⟩
    obtain ⟨ε, hε, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
      (fun v : Fin K.numVerts => (K.isOpen_openStar v).preimage g.continuous)
      (fun x _ => Set.mem_iUnion.mpr (hcov_star x))
    obtain ⟨m, hm_gt⟩ := exists_nat_gt (2 * h / ε)
    have hm_pos : 0 < m := by
      by_contra h0; have hm0 : m = 0 := by omega
      rw [hm0] at hm_gt; simp only [Nat.cast_zero] at hm_gt
      have : 0 < 2 * h / ε := by positivity
      linarith
    have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hhm_lt : h / (m : ℝ) < ε / 2 := by
      rw [div_lt_div_iff₀ hmR_pos two_pos]
      have := (div_lt_iff₀ hε).mp hm_gt
      linarith
    let K' := freudComplex (refineCubes Q m) (h / (m : ℝ)) (div_pos hh hmR_pos)
    have hK'_car : K'.carrier = K.carrier := by
      rw [freudComplex_carrier, freudComplex_carrier]
      apply Set.Subset.antisymm
      · rintro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨z', hz', hxz'⟩
        rcases Finset.mem_biUnion.mp hz' with ⟨z, hzQ, hza⟩
        rcases Finset.mem_image.mp hza with ⟨a, _, rfl⟩
        refine Set.mem_iUnion₂.mpr ⟨z, hzQ, fun k => ?_⟩
        have ⟨hlo, hhi⟩ := hxz' k
        have ha0 : (0 : ℝ) ≤ (a k).val := Nat.cast_nonneg _
        have ham : ((a k).val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (a k).isLt
        push_cast at hlo hhi
        constructor
        · have : h * (z k : ℝ) ≤ (h / (m : ℝ)) * ((m : ℝ) * (z k : ℝ) + ((a k).val : ℝ)) := by
            field_simp [hmR_pos.ne']; nlinarith
          linarith
        · have : (h / (m : ℝ)) * ((m : ℝ) * (z k : ℝ) + ((a k).val : ℝ) + 1) ≤ h * ((z k : ℝ) + 1) := by
            field_simp [hmR_pos.ne']; nlinarith
          linarith
      · rintro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨z, hzQ, hxz⟩
        have hxK : x ∈ K.carrier := by rw [freudComplex_carrier]; exact Set.mem_iUnion₂.mpr ⟨z, hzQ, hxz⟩
        rcases Set.mem_iUnion₂.mp hxK with ⟨σ, hσ, hxσ⟩
        have hsub := freud_subdiv_carrier_eq Q h hh m hm_pos σ hσ
        rw [← hsub] at hxσ
        rcases Set.mem_iUnion₂.mp hxσ with ⟨τ, hτ_flt, hxτ⟩
        have hxK' : x ∈ K'.carrier := Set.mem_iUnion₂.mpr ⟨τ, (Finset.mem_filter.mp hτ_flt).1, hxτ⟩
        rwa [freudComplex_carrier] at hxK'
    let ePK : K'.carrier ≃ₜ K.carrier :=
      { toFun := fun x => ⟨x.1, hK'_car ▸ x.2⟩
        invFun := fun x => ⟨x.1, hK'_car.symm ▸ x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
    let ePKC : C(K'.carrier, K.carrier) := ⟨ePK, ePK.continuous⟩
    let g' : C(K'.carrier, K.carrier) := g.comp ePKC
    have hnonemptyK : Nonempty (Fin K.numVerts) := by
      have hQne : Q.Nonempty := by
        have hy := hYP y₀.2; rw [freudComplex_carrier] at hy
        rcases Set.mem_iUnion₂.mp hy with ⟨z, hzQ, _⟩; exact ⟨z, hzQ⟩
      obtain ⟨z, hzQ⟩ := hQne
      have hVne : (freudVerts Q).Nonempty :=
        ⟨z, Finset.mem_biUnion.mpr ⟨z, hzQ, Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, by ext k; simp⟩⟩⟩
      exact Fin.pos_iff_nonempty.mp (Finset.card_pos.mpr hVne)
    obtain ⟨φ, ⟨hφ_htpy⟩, hφ_star⟩ := exists_simpApprox K K' g' ε hε
      (fun x => by
        obtain ⟨v, hv⟩ := hleb (ePK x) (Set.mem_univ _)
        refine ⟨v, fun y hxy => hv (show dist y.val x.val < ε from by rw [dist_comm]; exact hxy)⟩)
      (fun τ hτ x hx y hy => lt_of_le_of_lt (freudComplex_simp_diam _ _ _ hτ hx hy) hhm_lt)
      hnonemptyK
    obtain ⟨subdiv, hsubdiv_supp, hsubdiv_aug⟩ :=
      exists_subdiv_chainMap K K' (freud_subdiv_carrier_eq Q h hh m hm_pos)
    obtain ⟨φChain, hφ_supp, hφ_aug⟩ := φ.exists_chainMap
    let T : QChainMap K.chain K.chain := φChain.comp subdiv
    have hhtpy1 : Nonempty (QHomotopy (((SingC.map ePKC).comp K'.toSing).comp subdiv) K.toSing) := by
      apply acyclic_carrier_homotopy K _ _ (fun σ => K.geom σ)
        (fun σ hσ x hx => Set.mem_iUnion₂.mpr ⟨σ, hσ, hx⟩)
        (fun _ _ => convex_convexHull ℝ _)
        (fun σ hσ => by obtain ⟨v, hv⟩ := K.nonempty_mem σ hσ; exact ⟨K.pos v, subset_convexHull ℝ _ ⟨v, hv, rfl⟩⟩)
        (fun _ _ _ hsub _ => convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hsub)))
      · intro p σ τ hτ t
        let c0 := subdiv.f p (Finsupp.single σ 1)
        have hsum : c0 = ∑ η ∈ c0.support, c0 η • Finsupp.single η 1 := by
          ext η; by_cases h1 : c0 η = 0 <;> simp [h1, Finsupp.single_apply]
        change τ ∈ ((SingC.map ePKC).f p (K'.toSing.f p c0)).support at hτ
        rw [hsum, map_sum, map_sum] at hτ
        rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτ) with ⟨η, hη, hητ⟩
        rw [map_smul, map_smul, K'.toSing_single, SingC.map_single] at hητ
        have hteq : τ = ePKC.comp (K'.affSimp η) :=
          Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hητ))
        rw [hteq]
        have hsub : K'.geom η.1 ⊆ K.geom σ.1 := hsubdiv_supp p σ η hη
        apply hsub
        rw [← K'.affSimp_range η]
        exact Set.mem_range_self t
      · intro p σ τ hτ t
        change τ ∈ (K.toSing.f p (Finsupp.single σ 1)).support at hτ
        rw [K.toSing_single] at hτ
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)]
        change ((K.affSimp σ) t).val ∈ K.geom σ.1
        rw [← K.affSimp_range σ]
        exact Set.mem_range_self t
      · intro σ
        have haug_ePK : ∀ x : (SingC K'.carrier).obj 0,
            singAug K.carrier ((SingC.map ePKC).f 0 x) = singAug K'.carrier x := fun x => by
          have hsum : x = ∑ η ∈ x.support, x η • Finsupp.single η 1 := by
            ext η; by_cases h1 : x η = 0 <;> simp [h1, Finsupp.single_apply]
          rw [hsum, map_sum, map_sum, map_sum]
          apply Finset.sum_congr rfl; intro η _
          rw [map_smul, map_smul, map_smul, SingC.map_single]; simp [singAug]
        change singAug K.carrier ((SingC.map ePKC).f 0 (K'.toSing.f 0 (subdiv.f 0 (Finsupp.single σ 1)))) =
          singAug K.carrier (K.toSing.f 0 (Finsupp.single σ 1))
        rw [haug_ePK, ← LinearMap.comp_apply, K'.singAug_comp_toSing, hsubdiv_aug σ,
            ← LinearMap.comp_apply, K.singAug_comp_toSing]
        simp [aug]
    have hhtpy2 : Nonempty (QHomotopy (K.toSing.comp φChain) ((SingC.map φ.realize).comp K'.toSing)) := by
      apply acyclic_carrier_homotopy K' _ _ (fun τ => K.geom (τ.image φ.toVert))
        (fun τ hτ x hx => Set.mem_iUnion₂.mpr ⟨τ.image φ.toVert, φ.maps_simp τ hτ, hx⟩)
        (fun _ _ => convex_convexHull ℝ _)
        (fun τ hτ => by
          obtain ⟨u, hu⟩ := K'.nonempty_mem τ hτ
          exact ⟨K.pos (φ.toVert u), subset_convexHull ℝ _ ⟨φ.toVert u, Finset.mem_image_of_mem _ hu, rfl⟩⟩)
        (fun _ _ _ hsub _ => convexHull_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.image_subset_image hsub))))
      · intro p τ s hs t
        let c0 := φChain.f p (Finsupp.single τ 1)
        have hsum : c0 = ∑ η ∈ c0.support, c0 η • Finsupp.single η 1 := by
          ext η; by_cases h1 : c0 η = 0 <;> simp [h1, Finsupp.single_apply]
        change s ∈ (K.toSing.f p c0).support at hs
        rw [hsum, map_sum] at hs
        rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hs) with ⟨η, hη, hηs⟩
        rw [map_smul, K.toSing_single] at hηs
        have hseq : s = K.affSimp η :=
          Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hηs))
        rw [hseq]
        have hsub : η.1 ⊆ τ.1.image φ.toVert := hφ_supp p τ η hη
        apply convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hsub))
        change ((K.affSimp η) t).val ∈ K.geom η.1
        rw [← K.affSimp_range η]; exact Set.mem_range_self t
      · intro p τ s hs t
        change s ∈ ((SingC.map φ.realize).f p (K'.toSing.f p (Finsupp.single τ 1))).support at hs
        rw [K'.toSing_single, SingC.map_single] at hs
        have hseq : s = φ.realize.comp (K'.affSimp τ) :=
          Finset.mem_singleton.mp (Finsupp.support_single_subset hs)
        rw [hseq]
        exact φ.realize_mem_geom τ.2.1 (K'.affSimp τ t) (by rw [← K'.affSimp_range τ]; exact Set.mem_range_self t)
      · intro τ
        change singAug K.carrier (K.toSing.f 0 (φChain.f 0 (Finsupp.single τ 1))) =
          singAug K.carrier ((SingC.map φ.realize).f 0 (K'.toSing.f 0 (Finsupp.single τ 1)))
        rw [← LinearMap.comp_apply, K.singAug_comp_toSing, hφ_aug τ, K'.toSing_single, SingC.map_single]
        simp [singAug]
    have hT_conj : ∀ i,
        LinearMap.trace ℝ (K.chain.H i) (T.HMap i) = (Module.finrank ℝ ((SingC Y).H i) : ℝ) := by
      intro i
      have := K.chain_H_finite i; have := hP_fin i
      let eK : K.chain.H i ≃ₗ[ℝ] (SingC K.carrier).H i := LinearEquiv.ofBijective _ (K.toSing_bijective i)
      have hcommH : (K.toSing.HMap i).comp (T.HMap i) = ((SingC.map g).HMap i).comp (K.toSing.HMap i) := by
        obtain ⟨H1⟩ := hhtpy1
        obtain ⟨H2⟩ := hhtpy2
        have h1eq := H1.HMap_eq i
        have h2eq := H2.HMap_eq i
        have h3eq := SingC.HMap_eq_of_homotopy hφ_htpy i
        calc (K.toSing.HMap i).comp (T.HMap i)
            = ((K.toSing.comp φChain).HMap i).comp (subdiv.HMap i) := by
              rw [QChainMap.HMap_comp, QChainMap.HMap_comp, LinearMap.comp_assoc]
          _ = (((SingC.map φ.realize).comp K'.toSing).HMap i).comp (subdiv.HMap i) := by rw [h2eq]
          _ = ((SingC.map φ.realize).HMap i).comp ((K'.toSing.HMap i).comp (subdiv.HMap i)) := by
              rw [QChainMap.HMap_comp, LinearMap.comp_assoc]
          _ = ((SingC.map g').HMap i).comp ((K'.toSing.HMap i).comp (subdiv.HMap i)) := by rw [h3eq]
          _ = ((SingC.map g).HMap i).comp ((((SingC.map ePKC).comp K'.toSing).comp subdiv).HMap i) := by
              dsimp only [g']
              rw [SingC.map_comp, QChainMap.HMap_comp, QChainMap.HMap_comp, QChainMap.HMap_comp,
                  LinearMap.comp_assoc, LinearMap.comp_assoc]
          _ = ((SingC.map g).HMap i).comp (K.toSing.HMap i) := by rw [h1eq]
      have hconj : (SingC.map g).HMap i = eK.conj (T.HMap i) := by
        apply LinearMap.ext; intro x
        obtain ⟨y, rfl⟩ := eK.surjective x
        simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
        exact (LinearMap.congr_fun hcommH y).symm
      rw [← htr_g i, hconj, LinearMap.trace_conj']
    have hdiag0 : ∀ p (σ : K.Simp p), (T.f p (Finsupp.single σ 1)) σ = 0 := by
      intro p σ
      by_contra hne0
      have hmem : σ ∈ (T.f p (Finsupp.single σ 1)).support := Finsupp.mem_support_iff.mpr hne0
      let c0 := subdiv.f p (Finsupp.single σ 1)
      have hsum : c0 = ∑ τ ∈ c0.support, c0 τ • Finsupp.single τ 1 := by
        ext τ; by_cases h : c0 τ = 0 <;> simp [h, Finsupp.single_apply]
      change σ ∈ (φChain.f p c0).support at hmem
      rw [hsum, map_sum] at hmem
      rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hmem) with ⟨τ, hτ, hτσ⟩
      rw [map_smul] at hτσ
      have hσ_sub : σ.1 ⊆ τ.1.image φ.toVert := hφ_supp p τ σ (Finsupp.support_smul hτσ)
      have hτ_sub : K'.geom τ.1 ⊆ K.geom σ.1 := hsubdiv_supp p σ τ hτ
      obtain ⟨v, hvσ⟩ := K.nonempty_mem σ.1 σ.2.1
      rcases Finset.mem_image.mp (hσ_sub hvσ) with ⟨u, huτ, hφu⟩
      let xu : K'.carrier := ⟨K'.pos u, Set.mem_iUnion₂.mpr ⟨τ.1, τ.2.1, subset_convexHull ℝ _ ⟨u, huτ, rfl⟩⟩⟩
      have hxu_in_σ : xu.val ∈ K.geom σ.1 := hτ_sub (subset_convexHull ℝ _ ⟨u, huτ, rfl⟩)
      have hv_in_σ : K.pos v ∈ K.geom σ.1 := subset_convexHull ℝ _ ⟨v, hvσ, rfl⟩
      have hd1 : dist xu.val (K.pos v) ≤ h := freudComplex_simp_diam Q h hh σ.2.1 hxu_in_σ hv_in_σ
      have hgx_star : g' xu ∈ K.openStar v := hφu ▸ hφ_star τ.1 τ.2.1 u huτ xu (subset_convexHull ℝ _ ⟨u, huτ, rfl⟩)
      obtain ⟨η, hη_mem, hgx_η, _⟩ := K.exists_minSimp (g' xu)
      have hvη : v ∈ η := (K.mem_openStar_iff v (g' xu)).mp hgx_star η hη_mem hgx_η
      have hd2 : dist (g' xu).val (K.pos v) ≤ h :=
        freudComplex_simp_diam Q h hh hη_mem hgx_η (subset_convexHull ℝ _ ⟨v, hvη, rfl⟩)
      have htri : dist (g (ePK xu)).val (ePK xu).val ≤ 2 * h := by
        calc dist (g (ePK xu)).val (ePK xu).val
            ≤ dist (g' xu).val (K.pos v) + dist (K.pos v) xu.val := dist_triangle _ _ _
          _ = dist (g' xu).val (K.pos v) + dist xu.val (K.pos v) := by rw [dist_comm (K.pos v) xu.val]
          _ ≤ h + h := add_le_add hd2 hd1
          _ = 2 * h := by ring
      linarith [hg_disp (ePK xu)]
    have hhopf := hopf_trace K.chain N
      (fun i => Module.Finite.of_basis Finsupp.basisSingleOne)
      (fun i hi => K.chain_obj_subsingleton_of_gt hi) T
    have hlhs0 : ∑ i ∈ Finset.range (N + 1), (-1 : ℝ) ^ i * LinearMap.trace ℝ (K.chain.obj i) (T.f i) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      rw [trace_finsupp_eq_zero_of_diag_zero (T.f i) (hdiag0 i), mul_zero]
    rw [hlhs0] at hhopf
    refine ⟨hY_fin, hY_van, ?_⟩
    rw [Finset.sum_congr rfl (fun i _ => by rw [← hT_conj i]), ← hhopf]
  ·
    have hempty : IsEmpty Y := ⟨fun y => hYne ⟨y.1, y.2⟩⟩
    have hsub : ∀ i, Subsingleton ((SingC Y).H i) := fun i => SingC.H_empty_subsingleton i
    refine ⟨fun i => by have := hsub i; infer_instance, fun i _ => hsub i, ?_⟩
    apply Finset.sum_eq_zero; intro i _
    have := hsub i
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
end
end MO426724Engine


section MO426724H1

open scoped BigOperators Classical Topology
open AlgebraicTopology CategoryTheory OMA.S_mo_426724 MO426724Engine

/-! ### Part 1: Euclidean Embedding and Local Chart Retractions on Compact Topological Manifolds -/

/-- For a compact T2 topological `n`-manifold `M`, constructs a finite family of compact chart-ball
sets `K i ⊆ (φ i).source` covering `M`, a closed embedding `ι : M → (Fin N → ℝ)`, and explicit
continuous local neighborhood retractions `(U i, r i)` on `ι '' K i` (without Tietze!). -/
private lemma exists_top_embedding_and_local_retracts {n : ℕ}
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin n → ℝ) M] :
    ∃ (m N : ℕ) (φ : Fin m → OpenPartialHomeomorph M (Fin n → ℝ))
      (K : Fin m → Set M) (ι : M → (Fin N → ℝ))
      (U : Fin m → Set (Fin N → ℝ)) (r : Fin m → (Fin N → ℝ) → M),
      Topology.IsClosedEmbedding ι ∧
      (∀ i, IsCompact (K i) ∧ K i ⊆ (φ i).source) ∧
      (⋃ i : Fin m, K i) = Set.univ ∧
      (∀ i, IsOpen (U i) ∧ ι '' K i ⊆ U i ∧ ContinuousOn (r i) (U i) ∧
        ∀ x ∈ K i, r i (ι x) = x) := by
  have hrad : ∀ p : M, ∃ rad : ℝ, 0 < rad ∧
      Metric.closedBall (chartAt (Fin n → ℝ) p p) (2 * rad) ⊆ (chartAt (Fin n → ℝ) p).target := by
    intro p
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (chartAt (Fin n → ℝ) p).open_target
      (chartAt (Fin n → ℝ) p p) ((chartAt (Fin n → ℝ) p).map_source (mem_chart_source _ p))
    refine ⟨δ / 3, by positivity, fun y hy => hsub ?_⟩
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]; linarith
  let rad : M → ℝ := fun p => Classical.choose (hrad p)
  have hrad_pos : ∀ p : M, 0 < rad p := fun p => (Classical.choose_spec (hrad p)).1
  have hrad_sub : ∀ p : M, Metric.closedBall (chartAt (Fin n → ℝ) p p) (2 * rad p) ⊆
      (chartAt (Fin n → ℝ) p).target := fun p => (Classical.choose_spec (hrad p)).2
  let B : M → Set M := fun p =>
    (chartAt (Fin n → ℝ) p).source ∩ (chartAt (Fin n → ℝ) p) ⁻¹' Metric.ball (chartAt (Fin n → ℝ) p p) (rad p)
  have hB_open : ∀ p : M, IsOpen (B p) := fun p =>
    (chartAt (Fin n → ℝ) p).continuousOn.isOpen_inter_preimage
      (chartAt (Fin n → ℝ) p).open_source Metric.isOpen_ball
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover B hB_open (fun p _ =>
    Set.mem_iUnion.mpr ⟨p, mem_chart_source _ p, Metric.mem_ball_self (hrad_pos p)⟩)
  let eFin : t ≃ Fin t.card := t.equivFin
  let m : ℕ := t.card
  let pts : Fin m → M := fun i => (eFin.symm i).1
  let φ : Fin m → OpenPartialHomeomorph M (Fin n → ℝ) := fun i => chartAt (Fin n → ℝ) (pts i)
  let r0 : Fin m → ℝ := fun i => rad (pts i)
  let K : Fin m → Set M := fun i =>
    (φ i).symm '' Metric.closedBall (φ i (pts i)) (r0 i)
  let K2 : Fin m → Set M := fun i =>
    (φ i).symm '' Metric.closedBall (φ i (pts i)) (2 * r0 i)
  have hK_sub_K2 : ∀ i, K i ⊆ K2 i := fun i =>
    Set.image_mono (Metric.closedBall_subset_closedBall (by linarith [hrad_pos (pts i)]))
  have hK2_sub_src : ∀ i, K2 i ⊆ (φ i).source := by
    intro i x hx
    rcases hx with ⟨y, hy, rfl⟩
    exact (φ i).map_target (hrad_sub (pts i) hy)
  have hK_comp : ∀ i, IsCompact (K i) := fun i =>
    (isCompact_closedBall _ _).image_of_continuousOn
      ((φ i).continuousOn_symm.mono ((Metric.closedBall_subset_closedBall (by linarith [hrad_pos (pts i)])).trans
        (hrad_sub (pts i))))
  have hK2_closed : ∀ i, IsClosed (K2 i) := fun i =>
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((φ i).continuousOn_symm.mono (hrad_sub (pts i)))).isClosed
  have hK_mem_iff : ∀ i x, x ∈ K i ↔ x ∈ (φ i).source ∧ dist (φ i x) (φ i (pts i)) ≤ r0 i := by
    intro i x; constructor
    · rintro ⟨y, hy, rfl⟩
      have hyt : y ∈ (φ i).target := hrad_sub (pts i)
        (Metric.closedBall_subset_closedBall (by linarith [hrad_pos (pts i)]) hy)
      refine ⟨(φ i).map_target hyt, ?_⟩
      rw [(φ i).right_inv hyt]; exact Metric.mem_closedBall.mp hy
    · rintro ⟨hx, hd⟩
      exact ⟨φ i x, Metric.mem_closedBall.mpr hd, (φ i).left_inv hx⟩
  have hK2_mem_iff : ∀ i x, x ∈ K2 i ↔ x ∈ (φ i).source ∧ dist (φ i x) (φ i (pts i)) ≤ 2 * r0 i := by
    intro i x; constructor
    · rintro ⟨y, hy, rfl⟩
      have hyt : y ∈ (φ i).target := hrad_sub (pts i) hy
      refine ⟨(φ i).map_target hyt, ?_⟩
      rw [(φ i).right_inv hyt]; exact Metric.mem_closedBall.mp hy
    · rintro ⟨hx, hd⟩
      exact ⟨φ i x, Metric.mem_closedBall.mpr hd, (φ i).left_inv hx⟩
  have hK_cov : (⋃ i : Fin m, K i) = Set.univ := by
    apply Set.eq_univ_of_forall; intro x
    rcases Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ x)) with ⟨p, hpt, hxp⟩
    refine Set.mem_iUnion.mpr ⟨eFin ⟨p, hpt⟩, (hK_mem_iff _ x).mpr ?_⟩
    have hpts : pts (eFin ⟨p, hpt⟩) = p := by simp [pts]
    simpa [φ, r0, hpts, B, Metric.mem_ball] using ⟨hxp.1, le_of_lt (Metric.mem_ball.mp hxp.2)⟩
  -- Continuous bump functions `ψ i : M → ℝ` and weighted chart maps `η i : M → (Fin n → ℝ)`!
  let ψ : Fin m → M → ℝ := fun i x =>
    if x ∈ (φ i).source then max 0 (2 * r0 i - dist (φ i x) (φ i (pts i))) else 0
  let η : Fin m → M → (Fin n → ℝ) := fun i x =>
    if x ∈ (φ i).source then ψ i x • φ i x else 0
  have hψ_zero_out : ∀ i x, x ∈ (K2 i)ᶜ → ψ i x = 0 := by
    intro i x hx
    dsimp only [ψ]; split_ifs with hsrc
    · have hgt : 2 * r0 i < dist (φ i x) (φ i (pts i)) := by
        by_contra hle; exact hx ((hK2_mem_iff i x).mpr ⟨hsrc, not_lt.mp hle⟩)
      exact max_eq_left (by linarith)
    · rfl
  have hψ_cont : ∀ i, Continuous (ψ i) := fun i => by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hx : x ∈ (φ i).source
    · have hc : ContinuousOn (fun y => max 0 (2 * r0 i - dist (φ i y) (φ i (pts i)))) (φ i).source :=
        fun y hy => continuousWithinAt_const.max
          (continuousWithinAt_const.sub (((φ i).continuousOn y hy).dist continuousWithinAt_const))
      have heq : Set.EqOn (ψ i) (fun y => max 0 (2 * r0 i - dist (φ i y) (φ i (pts i)))) (φ i).source :=
        fun y hy => if_pos hy
      exact (hc.congr heq).continuousAt ((φ i).open_source.mem_nhds hx)
    · have hx2 : x ∈ (K2 i)ᶜ := fun h => hx (hK2_sub_src i h)
      have heq : Set.EqOn (ψ i) (fun _ => (0 : ℝ)) (K2 i)ᶜ := fun y hy => hψ_zero_out i y hy
      exact (continuousOn_const.congr heq).continuousAt ((hK2_closed i).isOpen_compl.mem_nhds hx2)
  have hη_cont : ∀ i, Continuous (η i) := fun i => by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hx : x ∈ (φ i).source
    · have hc : ContinuousOn (fun y => ψ i y • φ i y) (φ i).source :=
        (hψ_cont i).continuousOn.smul (φ i).continuousOn
      have heq : Set.EqOn (η i) (fun y => ψ i y • φ i y) (φ i).source := fun y hy => if_pos hy
      exact (hc.congr heq).continuousAt ((φ i).open_source.mem_nhds hx)
    · have hx2 : x ∈ (K2 i)ᶜ := fun h => hx (hK2_sub_src i h)
      have heq : Set.EqOn (η i) (fun _ => (0 : Fin n → ℝ)) (K2 i)ᶜ := fun y hy => by
        dsimp only [η]; split_ifs with hy'
        · rw [hψ_zero_out i y hy, zero_smul]
        · rfl
      exact (continuousOn_const.congr heq).continuousAt ((hK2_closed i).isOpen_compl.mem_nhds hx2)
  have hψ_pos_K : ∀ i x, x ∈ K i → 0 < ψ i x := by
    intro i x hx
    obtain ⟨hsrc, hd⟩ := (hK_mem_iff i x).mp hx
    dsimp only [ψ]; rw [if_pos hsrc]
    exact lt_max_of_lt_right (by linarith [hrad_pos (pts i)])
  -- Pack `(ψ i, η i)` into `Fin N → ℝ`!
  let N : ℕ := Fintype.card (Fin m × Option (Fin n))
  let eIdx : (Fin m × Option (Fin n)) ≃ Fin N := Fintype.equivFin (Fin m × Option (Fin n))
  let ι : M → (Fin N → ℝ) := fun x k =>
    match eIdx.symm k with
    | (i, none) => ψ i x
    | (i, some j) => η i x j
  have hι_cont : Continuous ι := continuous_pi fun k => by
    dsimp only [ι]
    cases h : eIdx.symm k with
    | mk i o =>
      cases o with
      | none => exact hψ_cont i
      | some j => exact (continuous_apply j).comp (hη_cont i)
  have hι_none : ∀ i x, ι x (eIdx (i, none)) = ψ i x := fun i x => by
    dsimp only [ι]; rw [eIdx.symm_apply_apply]
  have hι_some : ∀ i j x, ι x (eIdx (i, some j)) = η i x j := fun i j x => by
    dsimp only [ι]; rw [eIdx.symm_apply_apply]
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    have hx_cov : x ∈ ⋃ i : Fin m, K i := by rw [hK_cov]; trivial
    rcases Set.mem_iUnion.mp hx_cov with ⟨i, hxi⟩
    have hψx_pos : 0 < ψ i x := hψ_pos_K i x hxi
    have hψ_eq : ψ i x = ψ i y := by
      rw [← hι_none, ← hι_none, hxy]
    have hψy_pos : 0 < ψ i y := hψ_eq ▸ hψx_pos
    have hx_src : x ∈ (φ i).source := hK2_sub_src i (hK_sub_K2 i hxi)
    have hy_src : y ∈ (φ i).source := by
      by_contra hnot
      have : ψ i y = 0 := by dsimp only [ψ]; rw [if_neg hnot]
      linarith
    have hη_eq : η i x = η i y := funext fun j => by
      rw [← hι_some, ← hι_some, hxy]
    have hsmul : ψ i x • φ i x = ψ i x • φ i y := by
      have hx' : η i x = ψ i x • φ i x := if_pos hx_src
      have hy' : η i y = ψ i y • φ i y := if_pos hy_src
      rw [← hx', hη_eq, hy', ← hψ_eq]
    have hφ_eq : φ i x = φ i y := smul_right_injective _ hψx_pos.ne' hsmul
    calc x = (φ i).symm (φ i x) := ((φ i).left_inv hx_src).symm
      _ = (φ i).symm (φ i y) := by rw [hφ_eq]
      _ = y := (φ i).left_inv hy_src
  have hι_emb : Topology.IsClosedEmbedding ι := hι_cont.isClosedEmbedding hι_inj
  -- Explicit rational chart retractions `(U i, r i)` on `ι '' K i`!
  let g : Fin m → (Fin N → ℝ) → (Fin n → ℝ) := fun i z j =>
    (z (eIdx (i, none)))⁻¹ * z (eIdx (i, some j))
  let U : Fin m → Set (Fin N → ℝ) := fun i =>
    {z | 0 < z (eIdx (i, none))} ∩ (g i) ⁻¹' (φ i).target
  let r : Fin m → (Fin N → ℝ) → M := fun i z => (φ i).symm (g i z)
  have hg_cont : ∀ i, ContinuousOn (g i) {z | 0 < z (eIdx (i, none))} := fun i =>
    continuousOn_pi.mpr fun j =>
      (((continuous_apply (eIdx (i, none))).continuousOn.inv₀ fun z hz => ne_of_gt hz)).mul
        (continuous_apply (eIdx (i, some j))).continuousOn
  have hg_ι : ∀ i x, x ∈ K i → g i (ι x) = φ i x := by
    intro i x hx
    have hsrc : x ∈ (φ i).source := hK2_sub_src i (hK_sub_K2 i hx)
    have hpos : 0 < ψ i x := hψ_pos_K i x hx
    funext j
    dsimp only [g]
    rw [hι_none, hι_some]
    have hη' : η i x = ψ i x • φ i x := if_pos hsrc
    rw [hη', Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hpos.ne']
  refine ⟨m, N, φ, K, ι, U, r, hι_emb, fun i => ⟨hK_comp i, (hK_sub_K2 i).trans (hK2_sub_src i)⟩,
    hK_cov, fun i => ?_⟩
  have hU_open : IsOpen (U i) :=
    (hg_cont i).isOpen_inter_preimage (isOpen_lt continuous_const (continuous_apply _)) (φ i).open_target
  have hKU : ι '' K i ⊆ U i := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨show 0 < ι x (eIdx (i, none)) by rw [hι_none]; exact hψ_pos_K i x hx, ?_⟩
    change g i (ι x) ∈ (φ i).target
    rw [hg_ι i x hx]
    exact (φ i).map_source (hK2_sub_src i (hK_sub_K2 i hx))
  have hr_cont : ContinuousOn (r i) (U i) :=
    (φ i).continuousOn_symm.comp ((hg_cont i).mono fun z hz => hz.1) (fun z hz => hz.2)
  have hr_fix : ∀ x ∈ K i, r i (ι x) = x := fun x hx => by
    dsimp only [r]; rw [hg_ι i x hx, (φ i).left_inv (hK2_sub_src i (hK_sub_K2 i hx))]
  exact ⟨hU_open, hKU, hr_cont, hr_fix⟩

/-! ### Part 2: Elementary 1-Step Hanner Chart Gluing (`hanner_glue_chart`) -/

/-- Glues a neighborhood retraction `(U_A, r_A)` on compact `A` with a chart neighborhood retraction
`(U_B, r_B)` on compact `B ⊆ φ.source` to obtain a continuous neighborhood retraction on `A ∪ B`. -/
private lemma hanner_glue_chart {n N : ℕ}
    {M : Type} [TopologicalSpace M] [T2Space M]
    {ι : M → (Fin N → ℝ)} (hι_emb : Topology.IsClosedEmbedding ι)
    {A B : Set M} (hA_comp : IsCompact A) (hB_comp : IsCompact B)
    (φ : OpenPartialHomeomorph M (Fin n → ℝ)) (hB_src : B ⊆ φ.source)
    {U_A U_B : Set (Fin N → ℝ)} {r_A r_B : (Fin N → ℝ) → M}
    (hUA_open : IsOpen U_A) (hAU : ι '' A ⊆ U_A) (hrA_cont : ContinuousOn r_A U_A) (hrA_fix : ∀ a ∈ A, r_A (ι a) = a)
    (hUB_open : IsOpen U_B) (hBU : ι '' B ⊆ U_B) (hrB_cont : ContinuousOn r_B U_B) (hrB_fix : ∀ b ∈ B, r_B (ι b) = b) :
    ∃ (U_AB : Set (Fin N → ℝ)) (r_AB : (Fin N → ℝ) → M),
      IsOpen U_AB ∧ ι '' (A ∪ B) ⊆ U_AB ∧ ContinuousOn r_AB U_AB ∧ ∀ x ∈ A ∪ B, r_AB (ι x) = x := by
  by_cases hAne : A.Nonempty
  · by_cases hBne : B.Nonempty
    · let IA : Set (Fin N → ℝ) := ι '' A
      let IB : Set (Fin N → ℝ) := ι '' B
      have hIA_ne : IA.Nonempty := hAne.image ι
      have hIB_ne : IB.Nonempty := hBne.image ι
      have hIA_closed : IsClosed IA := (hA_comp.image hι_emb.continuous).isClosed
      have hIB_closed : IsClosed IB := (hB_comp.image hι_emb.continuous).isClosed
      -- Open neighborhood `W0 ⊆ U_A ∩ U_B` of `ι '' (A ∩ B)` where convex blends stay in `φ.target`!
      have hball : ∀ x ∈ A ∩ B, ∃ δ : ℝ, 0 < δ ∧ Metric.ball (φ x) δ ⊆ φ.target := fun x hx =>
        Metric.isOpen_iff.mp φ.open_target (φ x) (φ.map_source (hB_src hx.2))
      let Wx : ∀ x ∈ A ∩ B, Set (Fin N → ℝ) := fun x hx =>
        (U_A ∩ r_A ⁻¹' (φ.source ∩ φ ⁻¹' Metric.ball (φ x) (Classical.choose (hball x hx)))) ∩
        (U_B ∩ r_B ⁻¹' (φ.source ∩ φ ⁻¹' Metric.ball (φ x) (Classical.choose (hball x hx))))
      have hWx_open : ∀ x (hx : x ∈ A ∩ B), IsOpen (Wx x hx) := fun x hx => by
        have hopen_ball : IsOpen (φ.source ∩ φ ⁻¹' Metric.ball (φ x) (Classical.choose (hball x hx))) :=
          φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
        exact (hrA_cont.isOpen_inter_preimage hUA_open hopen_ball).inter
          (hrB_cont.isOpen_inter_preimage hUB_open hopen_ball)
      let W0 : Set (Fin N → ℝ) := ⋃ (x : M) (hx : x ∈ A ∩ B), Wx x hx
      have hW0_open : IsOpen W0 := isOpen_iUnion fun x => isOpen_iUnion fun hx => hWx_open x hx
      have hW0_sub_A : W0 ⊆ U_A := fun z hz => by
        rcases Set.mem_iUnion₂.mp hz with ⟨_, _, hzW⟩; exact hzW.1.1
      have hW0_sub_B : W0 ⊆ U_B := fun z hz => by
        rcases Set.mem_iUnion₂.mp hz with ⟨_, _, hzW⟩; exact hzW.2.1
      have hW0_src_A : ∀ z ∈ W0, r_A z ∈ φ.source := fun z hz => by
        rcases Set.mem_iUnion₂.mp hz with ⟨_, _, hzW⟩; exact hzW.1.2.1
      have hW0_src_B : ∀ z ∈ W0, r_B z ∈ φ.source := fun z hz => by
        rcases Set.mem_iUnion₂.mp hz with ⟨_, _, hzW⟩; exact hzW.2.2.1
      have hW0_conv : ∀ z ∈ W0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (1 - t) • φ (r_A z) + t • φ (r_B z) ∈ φ.target := fun z hz t ht => by
        rcases Set.mem_iUnion₂.mp hz with ⟨x, hx, hzW⟩
        exact (Classical.choose_spec (hball x hx)).2
          (convex_ball (φ x) (Classical.choose (hball x hx)) hzW.1.2.2 hzW.2.2.2
            (by linarith [ht.2]) ht.1 (by ring))
      have hAB_W0 : ι '' (A ∩ B) ⊆ W0 := by
        rintro _ ⟨x, hx, rfl⟩
        refine Set.mem_iUnion₂.mpr ⟨x, hx, ?_, ?_⟩
        · refine ⟨hAU ⟨x, hx.1, rfl⟩, ?_, ?_⟩
          · rw [hrA_fix x hx.1]; exact hB_src hx.2
          · simp only [Set.mem_preimage, hrA_fix x hx.1]
            exact Metric.mem_ball_self (Classical.choose_spec (hball x hx)).1
        · refine ⟨hBU ⟨x, hx.2, rfl⟩, ?_, ?_⟩
          · rw [hrB_fix x hx.2]; exact hB_src hx.2
          · simp only [Set.mem_preimage, hrB_fix x hx.2]
            exact Metric.mem_ball_self (Classical.choose_spec (hball x hx)).1
      -- Distance functions `dA`, `dB` and clamped blending weight `wt : (Fin N → ℝ) → [0, 1]`!
      let dA : (Fin N → ℝ) → ℝ := fun z => Metric.infDist z IA
      let dB : (Fin N → ℝ) → ℝ := fun z => Metric.infDist z IB
      have hdA_cont : Continuous dA := Metric.continuous_infDist_pt IA
      have hdB_cont : Continuous dB := Metric.continuous_infDist_pt IB
      have hdA_nn : ∀ z, 0 ≤ dA z := fun _ => Metric.infDist_nonneg
      have hdB_nn : ∀ z, 0 ≤ dB z := fun _ => Metric.infDist_nonneg
      have hdA_zero : ∀ z, dA z = 0 ↔ z ∈ IA := fun z => (hIA_closed.mem_iff_infDist_zero hIA_ne).symm
      have hdB_zero : ∀ z, dB z = 0 ↔ z ∈ IB := fun z => (hIB_closed.mem_iff_infDist_zero hIB_ne).symm
      let wt : (Fin N → ℝ) → ℝ := fun z =>
        if dA z + dB z = 0 then 0 else min 1 (max 0 (2 * dA z / (dA z + dB z) - 1 / 2))
      have hwt_Icc : ∀ z, wt z ∈ Set.Icc (0 : ℝ) 1 := fun z => by
        dsimp only [wt]; split_ifs
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
      have hwt_0 : ∀ z, 3 * dA z < dB z → wt z = 0 := fun z hlt => by
        have hpos : 0 < dA z + dB z := by linarith [hdA_nn z, hdB_nn z]
        dsimp only [wt]; rw [if_neg hpos.ne']
        have hfrac : 2 * dA z / (dA z + dB z) - 1 / 2 ≤ 0 := by
          rw [sub_nonpos, div_le_div_iff₀ hpos two_pos]; linarith
        rw [max_eq_left hfrac, min_eq_right zero_le_one]
      have hwt_1 : ∀ z, 3 * dB z < dA z → wt z = 1 := fun z hlt => by
        have hpos : 0 < dA z + dB z := by linarith [hdA_nn z, hdB_nn z]
        dsimp only [wt]; rw [if_neg hpos.ne']
        have hfrac : 1 ≤ 2 * dA z / (dA z + dB z) - 1 / 2 := by
          have : 3 / 2 ≤ 2 * dA z / (dA z + dB z) := by
            rw [div_le_div_iff₀ two_pos hpos]; linarith
          linarith
        rw [max_eq_right (by linarith), min_eq_left hfrac]
      let V1 : Set (Fin N → ℝ) := U_A ∩ {z | 3 * dA z < dB z}
      let V2 : Set (Fin N → ℝ) := U_B ∩ {z | 3 * dB z < dA z}
      have hV1_open : IsOpen V1 :=
        hUA_open.inter (isOpen_lt (continuous_const.mul hdA_cont) hdB_cont)
      have hV2_open : IsOpen V2 :=
        hUB_open.inter (isOpen_lt (continuous_const.mul hdB_cont) hdA_cont)
      have hV12_disj : ∀ z, z ∈ V1 → z ∉ V2 := fun z h1 h2 => by
        have h1' : 3 * dA z < dB z := h1.2
        have h2' : 3 * dB z < dA z := h2.2
        linarith [hdA_nn z, hdB_nn z]
      let blend : (Fin N → ℝ) → M := fun z =>
        φ.symm ((1 - wt z) • φ (r_A z) + wt z • φ (r_B z))
      let U_AB : Set (Fin N → ℝ) := V1 ∪ W0 ∪ V2
      let r_AB : (Fin N → ℝ) → M := fun z =>
        if z ∈ V1 then r_A z else if z ∈ V2 then r_B z else blend z
      have hEq_V1 : Set.EqOn r_AB r_A V1 := fun z hz => if_pos hz
      have hEq_V2 : Set.EqOn r_AB r_B V2 := fun z hz => by
        dsimp only [r_AB]; rw [if_neg (fun h1 => hV12_disj z h1 hz), if_pos hz]
      have hEq_W0 : Set.EqOn r_AB blend W0 := fun z hz => by
        dsimp only [r_AB]; split_ifs with h1 h2
        · dsimp only [blend]; rw [hwt_0 z h1.2, sub_zero, one_smul, zero_smul, add_zero,
            φ.left_inv (hW0_src_A z hz)]
        · dsimp only [blend]; rw [hwt_1 z h2.2, sub_self, zero_smul, zero_add, one_smul,
            φ.left_inv (hW0_src_B z hz)]
        · rfl
      -- Continuity of `blend` at every `z ∈ W0`!
      have hblend_cont : ContinuousOn blend W0 := by
        intro z hz
        have hφrA_ca : ContinuousAt (fun w => φ (r_A w)) z :=
          (φ.continuousOn.continuousAt (φ.open_source.mem_nhds (hW0_src_A z hz))).comp
            (hrA_cont.continuousAt (hUA_open.mem_nhds (hW0_sub_A hz)))
        have hφrB_ca : ContinuousAt (fun w => φ (r_B w)) z :=
          (φ.continuousOn.continuousAt (φ.open_source.mem_nhds (hW0_src_B z hz))).comp
            (hrB_cont.continuousAt (hUB_open.mem_nhds (hW0_sub_B hz)))
        have hcomb_ca : ContinuousAt (fun w => (1 - wt w) • φ (r_A w) + wt w • φ (r_B w)) z := by
          by_cases hsum0 : dA z + dB z = 0
          · -- `z ∈ IA ∩ IB`, so `r_A z = r_B z`: convex combination squeezes regardless of `wt`!
            have hdAz : dA z = 0 := by linarith [hdA_nn z, hdB_nn z]
            have hdBz : dB z = 0 := by linarith [hdA_nn z, hdB_nn z]
            rcases (hdA_zero z).mp hdAz with ⟨a, haA, rfl⟩
            rcases (hdB_zero (ι a)).mp hdBz with ⟨b, hbB, hba⟩
            have hab : a = b := hι_emb.injective hba.symm
            subst hab
            have hAeq : φ (r_A (ι a)) = φ a := by rw [hrA_fix a haA]
            have hBeq : φ (r_B (ι a)) = φ a := by rw [hrB_fix a hbB]
            rw [Metric.continuousAt_iff]
            intro ε hε
            obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousAt_iff.mp hφrA_ca ε hε
            obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousAt_iff.mp hφrB_ca ε hε
            refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun w hw => ?_⟩
            have hw1 : dist (φ (r_A w)) (φ a) < ε := by
              rw [← hAeq]; exact h1 (lt_of_lt_of_le hw (min_le_left _ _))
            have hw2 : dist (φ (r_B w)) (φ a) < ε := by
              rw [← hBeq]; exact h2 (lt_of_lt_of_le hw (min_le_right _ _))
            have hvalz : (1 - wt (ι a)) • φ (r_A (ι a)) + wt (ι a) • φ (r_B (ι a)) = φ a := by
              rw [hAeq, hBeq, ← add_smul, sub_add_cancel, one_smul]
            rw [hvalz, dist_eq_norm]
            have hsub : ((1 - wt w) • φ (r_A w) + wt w • φ (r_B w)) - φ a =
                (1 - wt w) • (φ (r_A w) - φ a) + wt w • (φ (r_B w) - φ a) := by
              ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            rw [hsub]
            have hwt := hwt_Icc w
            have hnn1 : 0 ≤ 1 - wt w := by linarith [hwt.2]
            have hnn2 : 0 ≤ wt w := hwt.1
            have hnorm1 : ‖φ (r_A w) - φ a‖ < ε := by simpa [dist_eq_norm] using hw1
            have hnorm2 : ‖φ (r_B w) - φ a‖ < ε := by simpa [dist_eq_norm] using hw2
            calc ‖(1 - wt w) • (φ (r_A w) - φ a) + wt w • (φ (r_B w) - φ a)‖
                ≤ ‖(1 - wt w) • (φ (r_A w) - φ a)‖ + ‖wt w • (φ (r_B w) - φ a)‖ := norm_add_le _ _
              _ = (1 - wt w) * ‖φ (r_A w) - φ a‖ + wt w * ‖φ (r_B w) - φ a‖ := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2]
              _ ≤ (1 - wt w) * max ‖φ (r_A w) - φ a‖ ‖φ (r_B w) - φ a‖ +
                  wt w * max ‖φ (r_A w) - φ a‖ ‖φ (r_B w) - φ a‖ :=
                  add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hnn1)
                    (mul_le_mul_of_nonneg_left (le_max_right _ _) hnn2)
              _ = max ‖φ (r_A w) - φ a‖ ‖φ (r_B w) - φ a‖ := by ring
              _ < ε := max_lt hnorm1 hnorm2
          · -- `dA z + dB z > 0`, so `wt` is continuous at `z`!
            have hpos : 0 < dA z + dB z := lt_of_le_of_ne (add_nonneg (hdA_nn z) (hdB_nn z)) (Ne.symm hsum0)
            have hev : wt =ᶠ[𝓝 z] fun w => min 1 (max 0 (2 * dA w / (dA w + dB w) - 1 / 2)) := by
              have hopen : IsOpen {w | 0 < dA w + dB w} := isOpen_lt continuous_const (hdA_cont.add hdB_cont)
              filter_upwards [hopen.mem_nhds hpos] with w hw
              dsimp only [wt]; rw [if_neg hw.ne']
            have hwt_ca : ContinuousAt wt z :=
              ContinuousAt.congr
                (continuousAt_const.min (continuousAt_const.max
                  (((continuousAt_const.mul hdA_cont.continuousAt).div
                    (hdA_cont.continuousAt.add hdB_cont.continuousAt) hpos.ne').sub continuousAt_const)))
                hev.symm
            exact ((continuousAt_const.sub hwt_ca).smul hφrA_ca).add (hwt_ca.smul hφrB_ca)
        exact (ContinuousAt.comp (f := fun w => (1 - wt w) • φ (r_A w) + wt w • φ (r_B w))
          (g := φ.symm)
          (φ.continuousOn_symm.continuousAt
            (φ.open_target.mem_nhds (hW0_conv z hz (wt z) (hwt_Icc z))))
          hcomb_ca).continuousWithinAt
      -- Assemble continuity and retraction property on `U_AB = V1 ∪ W0 ∪ V2`!
      have hUAB_open : IsOpen U_AB := (hV1_open.union hW0_open).union hV2_open
      have hAB_UAB : ι '' (A ∪ B) ⊆ U_AB := by
        rintro _ ⟨x, hx, rfl⟩
        by_cases hxA : x ∈ A
        · by_cases hxB : x ∈ B
          · exact Or.inl (Or.inr (hAB_W0 ⟨x, ⟨hxA, hxB⟩, rfl⟩))
          · refine Or.inl (Or.inl ⟨hAU ⟨x, hxA, rfl⟩, ?_⟩)
            have h0 : dA (ι x) = 0 := (hdA_zero (ι x)).mpr ⟨x, hxA, rfl⟩
            have hpos : 0 < dB (ι x) := lt_of_le_of_ne (hdB_nn _) fun h => by
              rcases (hdB_zero (ι x)).mp h.symm with ⟨b, hbB, hbx⟩
              exact hxB (hι_emb.injective hbx ▸ hbB)
            show 3 * dA (ι x) < dB (ι x); linarith
        · have hxB : x ∈ B := hx.resolve_left hxA
          refine Or.inr ⟨hBU ⟨x, hxB, rfl⟩, ?_⟩
          have h0 : dB (ι x) = 0 := (hdB_zero (ι x)).mpr ⟨x, hxB, rfl⟩
          have hpos : 0 < dA (ι x) := lt_of_le_of_ne (hdA_nn _) fun h => by
            rcases (hdA_zero (ι x)).mp h.symm with ⟨a, haA, hax⟩
            exact hxA (hι_emb.injective hax ▸ haA)
          show 3 * dB (ι x) < dA (ι x); linarith
      have hrAB_cont : ContinuousOn r_AB U_AB := by
        intro z hz
        rcases hz with (h1 | hW) | h2
        · exact ((hrA_cont.mono fun w hw => hw.1).congr hEq_V1).continuousAt (hV1_open.mem_nhds h1) |>.continuousWithinAt
        · exact (hblend_cont.congr hEq_W0).continuousAt (hW0_open.mem_nhds hW) |>.continuousWithinAt
        · exact ((hrB_cont.mono fun w hw => hw.1).congr hEq_V2).continuousAt (hV2_open.mem_nhds h2) |>.continuousWithinAt
      have hrAB_fix : ∀ x ∈ A ∪ B, r_AB (ι x) = x := by
        intro x hx
        by_cases hxA : x ∈ A
        · by_cases hxB : x ∈ B
          · rw [hEq_W0 (hAB_W0 ⟨x, ⟨hxA, hxB⟩, rfl⟩)]
            dsimp only [blend]
            rw [hrA_fix x hxA, hrB_fix x hxB, ← add_smul, sub_add_cancel, one_smul, φ.left_inv (hB_src hxB)]
          · have hv1 : ι x ∈ V1 := by
              refine ⟨hAU ⟨x, hxA, rfl⟩, ?_⟩
              have h0 : dA (ι x) = 0 := (hdA_zero (ι x)).mpr ⟨x, hxA, rfl⟩
              have hpos : 0 < dB (ι x) := lt_of_le_of_ne (hdB_nn _) fun h => by
                rcases (hdB_zero (ι x)).mp h.symm with ⟨b, hbB, hbx⟩
                exact hxB (hι_emb.injective hbx ▸ hbB)
              show 3 * dA (ι x) < dB (ι x); linarith
            rw [hEq_V1 hv1, hrA_fix x hxA]
        · have hxB : x ∈ B := hx.resolve_left hxA
          have hv2 : ι x ∈ V2 := by
            refine ⟨hBU ⟨x, hxB, rfl⟩, ?_⟩
            have h0 : dB (ι x) = 0 := (hdB_zero (ι x)).mpr ⟨x, hxB, rfl⟩
            have hpos : 0 < dA (ι x) := lt_of_le_of_ne (hdA_nn _) fun h => by
              rcases (hdA_zero (ι x)).mp h.symm with ⟨a, haA, hax⟩
              exact hxA (hι_emb.injective hax ▸ haA)
            show 3 * dB (ι x) < dA (ι x); linarith
          rw [hEq_V2 hv2, hrB_fix x hxB]
      exact ⟨U_AB, r_AB, hUAB_open, hAB_UAB, hrAB_cont, hrAB_fix⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hBne; subst hBne
      exact ⟨U_A, r_A, hUA_open, by simpa using hAU, hrA_cont, by simpa using hrA_fix⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hAne; subst hAne
    exact ⟨U_B, r_B, hUB_open, by simpa using hBU, hrB_cont, by simpa using hrB_fix⟩

/-! ### Part 3: Main Theorem (`OMA.R_mo_426724_R1.H1`) -/

private theorem mo_426724_R1_H1 : OMA.R_mo_426724_R1.H1 := by
  intro k hk M _ _ _ _ _ _ _ F hF0 hF1
  have hn1 : 1 ≤ 4 * k := by omega
  obtain ⟨m, N, φ, K, ι, Uloc, rloc, hι_emb, hK_prop, hK_cov, hloc⟩ :=
    exists_top_embedding_and_local_retracts (n := 4 * k) M
  -- Inductively glue the `m` local retractions via `hanner_glue_chart`!
  have hglue : ∀ j ≤ m,
      ∃ (U_j : Set (Fin N → ℝ)) (r_j : (Fin N → ℝ) → M),
        IsOpen U_j ∧ ι '' (⋃ (i : Fin m) (_ : i.1 < j), K i) ⊆ U_j ∧
        ContinuousOn r_j U_j ∧ ∀ x ∈ (⋃ (i : Fin m) (_ : i.1 < j), K i), r_j (ι x) = x := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨∅, fun _ => Classical.choice (inferInstance : Nonempty M), isOpen_empty, ?_, continuousOn_empty _, ?_⟩
      · rintro _ ⟨x, hx, _⟩; rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, _⟩; omega
      · intro x hx; rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, _⟩; omega
    | succ j ih =>
      intro hj
      obtain ⟨Uj, rj, hUj_open, hAj_sub, hrj_cont, hrj_fix⟩ := ih (by omega)
      let i0 : Fin m := ⟨j, by omega⟩
      have hAj_comp : IsCompact (⋃ (i : Fin m) (_ : i.1 < j), K i) :=
        isCompact_iUnion fun i => isCompact_iUnion fun _ => (hK_prop i).1
      obtain ⟨hUi_open, hKi_sub, hri_cont, hri_fix⟩ := hloc i0
      obtain ⟨U', r', hU'_open, hU'_sub, hr'_cont, hr'_fix⟩ :=
        hanner_glue_chart hι_emb hAj_comp (hK_prop i0).1 (φ i0) (hK_prop i0).2
          hUj_open hAj_sub hrj_cont hrj_fix hUi_open hKi_sub hri_cont hri_fix
      have hunion : (⋃ (i : Fin m) (_ : i.1 < j + 1), K i) =
          (⋃ (i : Fin m) (_ : i.1 < j), K i) ∪ K i0 := by
        ext x; simp only [Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨i, hi, hxi⟩
          by_cases hlt : i.1 < j
          · exact Or.inl ⟨i, hlt, hxi⟩
          · have heq : i = i0 := Fin.ext (by dsimp [i0]; omega)
            exact Or.inr (heq ▸ hxi)
        · rintro (⟨i, hi, hxi⟩ | hxi)
          · exact ⟨i, by omega, hxi⟩
          · exact ⟨i0, by simp [i0], hxi⟩
      rw [hunion]
      exact ⟨U', r', hU'_open, hU'_sub, hr'_cont, hr'_fix⟩
  obtain ⟨U, rM, hU_open, hU_cov, hrM_cont, hrM_fix⟩ := hglue m le_rfl
  have hall_eq : (⋃ (i : Fin m) (_ : i.1 < m), K i) = Set.univ := by
    rw [← hK_cov]; ext x; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, _, hx⟩ => ⟨i, hx⟩, fun ⟨i, hx⟩ => ⟨i, i.2, hx⟩⟩
  rw [hall_eq, Set.image_univ] at hU_cov
  have hrM_all : ∀ x : M, rM (ι x) = x := fun x => hrM_fix x (by rw [hall_eq]; trivial)
  let Y : Set (Fin N → ℝ) := Set.range ι
  have hY_comp : IsCompact Y := isCompact_range hι_emb.continuous
  let r : C(U, Y) :=
    ⟨fun u => ⟨ι (rM u.1), ⟨rM u.1, rfl⟩⟩,
     (hι_emb.continuous.comp hrM_cont.domRestrict).subtype_mk _⟩
  have hr_ret : ∀ y : Y, r ⟨y.1, hU_cov y.2⟩ = y := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    apply Subtype.ext; change ι (rM (ι x)) = ι x; rw [hrM_all x]
  -- Transfer fixed-point-free homotopy `F` onto `Y ≃ₜ M`!
  let h_homeo : M ≃ₜ Y := hι_emb.toHomeomorph
  let f : C(Y, Y) :=
    ⟨fun y => h_homeo (F (1, h_homeo.symm y)),
     h_homeo.continuous.comp (F.continuous.comp (continuous_const.prodMk h_homeo.symm.continuous))⟩
  have hf_nfp : ∀ y : Y, f y ≠ y := fun y hy => by
    have h1 : F (1, h_homeo.symm y) = h_homeo.symm y := by
      have := congr_arg h_homeo.symm hy
      simpa [f] using this
    exact hF1 (h_homeo.symm y) h1
  have hf_htpy : Nonempty (ContinuousMap.Homotopy f (ContinuousMap.id Y)) :=
    ⟨{ toFun := fun p => h_homeo (F (1 - p.1.1, h_homeo.symm p.2))
       continuous_toFun := h_homeo.continuous.comp (F.continuous.comp
         ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
           (h_homeo.symm.continuous.comp continuous_snd)))
       map_zero_left := fun y => by change h_homeo (F (1 - (0 : ℝ), h_homeo.symm y)) = f y; simp [f]
       map_one_left := fun y => by change h_homeo (F (1 - (1 : ℝ), h_homeo.symm y)) = y; simp [hF0] }⟩
  -- Apply our real-coefficient `lefschetz_fixed_point_free` on `Y`!
  obtain ⟨_, hVanY, hEulY⟩ := lefschetz_fixed_point_free hY_comp hU_open hU_cov r hr_ret f hf_nfp hf_htpy
  -- Identify `Module.finrank ℝ ((SingC Y).H i) = betti M i`!
  have hbetti_eq : ∀ i : ℕ, Module.finrank ℝ ((SingC Y).H i) = betti M i := fun i => by
    have e1 : (SingC Y).H i ≃ₗ[ℝ] (SingC M).H i :=
      SingC.HEquivOfHomotopyEquiv h_homeo.symm.toHomotopyEquiv i
    have e2 := SingC.H_equiv_singularHomology M i
    rw [e1.finrank_eq, e2.finrank_eq]
    rfl
  -- Vanishing above `4 * k` on compact topological manifold `M`!
  have hVanM : ∀ i, 4 * k < i → Subsingleton ((SingC M).H i) := by
    let Us : Finset (Set M) := Finset.univ.image (fun i : Fin m => (φ i).source)
    have hUs_open : ∀ W ∈ Us, IsOpen W := fun W hW => by
      rcases Finset.mem_image.mp hW with ⟨i, _, rfl⟩; exact (φ i).open_source
    have hUs_chart : ∀ W ∈ Us, ∃ V : Set (Fin (4 * k) → ℝ), IsOpen V ∧ Nonempty (W ≃ₜ V) := by
      intro W hW
      rcases Finset.mem_image.mp hW with ⟨i, _, rfl⟩
      exact ⟨(φ i).target, (φ i).open_target, ⟨(φ i).toHomeomorphSourceTarget⟩⟩
    have hUs_cov : (⋃ W ∈ Us, W) = Set.univ := by
      apply Set.eq_univ_of_forall; intro x
      have hx : x ∈ ⋃ i : Fin m, K i := by rw [hK_cov]; trivial
      rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
      exact Set.mem_iUnion₂.mpr ⟨(φ i).source, Finset.mem_image_of_mem _ (Finset.mem_univ i), (hK_prop i).2 hxi⟩
    exact singC_H_gt_subsingleton_of_manifold hn1 M Us hUs_open hUs_chart hUs_cov
  -- Compare the two Euler sums up to `D = max (4 * k) N`!
  let D : ℕ := max (4 * k) N
  have hsum_eq1 : euler M (4 * k) =
      ∑ i ∈ Finset.range (D + 1), (-1 : ℤ) ^ i * (betti M i : ℤ) := by
    unfold euler
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _))) fun i hi hnot => ?_
    have hgt : 4 * k < i := by rw [Finset.mem_range] at hi hnot; omega
    have : Subsingleton ((SingC M).H i) := hVanM i hgt
    have hb0 : betti M i = 0 := by
      unfold betti
      rw [← (SingC.H_equiv_singularHomology M i).finrank_eq, Module.finrank_zero_of_subsingleton]
    simp [hb0]
  have hsum_eq2 : ∑ i ∈ Finset.range (D + 1), (-1 : ℤ) ^ i * (betti M i : ℤ) =
      ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * (betti M i : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right _ _))) fun i hi hnot => ?_
    have hgt : N < i := by rw [Finset.mem_range] at hi hnot; omega
    have : Subsingleton ((SingC Y).H i) := hVanY i hgt
    have hb0 : betti M i = 0 := by
      rw [← hbetti_eq i, Module.finrank_zero_of_subsingleton]
    simp [hb0]
  rw [hsum_eq1, hsum_eq2]
  have hR : ((∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * (betti M i : ℤ) : ℤ) : ℝ) = 0 := by
    push_cast
    simp_rw [← hbetti_eq]
    exact hEulY
  exact_mod_cast hR

end MO426724H1

theorem OMA.solution : OMA.R_mo_426724_R1.H1 := mo_426724_R1_H1
