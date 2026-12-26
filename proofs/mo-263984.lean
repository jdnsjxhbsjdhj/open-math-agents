import OMAStatements.S_mo_263984
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_263984

variable {R A B : Type} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

lemma split (d : A →ₗ[R] B) [Module.Projective R (LinearMap.range d)] :
    ∃ (s : LinearMap.range d →ₗ[R] A) (p : A →ₗ[R] LinearMap.ker d),
      (∀ b, d (s b) = b) ∧ (∀ z : LinearMap.ker d, p z = z) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d.rangeRestrict LinearMap.id
    d.surjective_rangeRestrict
  have h1 : ∀ b, d (s b) = b := fun b => congrArg Subtype.val (LinearMap.congr_fun hs b)
  refine ⟨s, LinearMap.codRestrict _ (LinearMap.id - s ∘ₗ d.rangeRestrict) ?_, h1, ?_⟩
  · intro x
    simp [h1]
  · intro z
    have : d.rangeRestrict (z : A) = 0 := Subtype.ext z.2
    apply Subtype.ext
    simp [this]

lemma projKer (d : A →ₗ[R] B) [Module.Projective R A] [Module.Projective R (LinearMap.range d)] :
    Module.Projective R (LinearMap.ker d) := by
  obtain ⟨s, p, h1, h2⟩ := split d
  exact Module.Projective.of_split (LinearMap.ker d).subtype p (LinearMap.ext h2)

lemma half (d0 : A →ₗ[R] B) (d1 : B →ₗ[R] A) (h10 : d1 ∘ₗ d0 = 0)
    [Module.Projective R (LinearMap.range d0)]
    (φ0 : LinearMap.ker d0 →ₗ[R] LinearMap.ker d0) (φ1 : LinearMap.ker d1 →ₗ[R] LinearMap.ker d1)
    (h1 : ∀ z : LinearMap.ker d1, (z : B) ∈ LinearMap.range d0 → (φ1 z : B) ∈ LinearMap.range d0) :
    ∃ f0 : A →ₗ[R] A, (∀ z : LinearMap.ker d0, f0 z = φ0 z) ∧
      ∀ x, ∀ y : LinearMap.ker d1, (y : B) = d0 x → d0 (f0 x) = φ1 y := by
  obtain ⟨s, p, hs, hp⟩ := split d0
  have hle : LinearMap.range d0 ≤ LinearMap.ker d1 := by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.congr_fun h10 x
  let ψ : LinearMap.range d0 →ₗ[R] LinearMap.range d0 :=
    LinearMap.codRestrict _ ((LinearMap.ker d1).subtype ∘ₗ φ1 ∘ₗ Submodule.inclusion hle)
      (fun b => h1 _ b.2)
  refine ⟨(LinearMap.ker d0).subtype ∘ₗ φ0 ∘ₗ p + s ∘ₗ ψ ∘ₗ d0.rangeRestrict, ?_, ?_⟩
  · intro z
    have : d0.rangeRestrict (z : A) = 0 := Subtype.ext z.2
    simp [this, hp]
  · intro x y hy
    have e : Submodule.inclusion hle (d0.rangeRestrict x) = y := Subtype.ext hy.symm
    have e2 : d0 (φ0 (p x) : A) = 0 := (φ0 (p x)).2
    have e3 : ((ψ (d0.rangeRestrict x) : LinearMap.range d0) : B) = φ1 y := by
      rw [← e]; rfl
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, hs, e3, Submodule.subtype_apply,
      e2, zero_add]

lemma lift (d0 : A →ₗ[R] B) (d1 : B →ₗ[R] A) (h10 : d1 ∘ₗ d0 = 0) (h01 : d0 ∘ₗ d1 = 0)
    [Module.Projective R (LinearMap.range d0)] [Module.Projective R (LinearMap.range d1)]
    (φ0 : LinearMap.ker d0 →ₗ[R] LinearMap.ker d0) (φ1 : LinearMap.ker d1 →ₗ[R] LinearMap.ker d1)
    (h0 : ∀ z : LinearMap.ker d0, (z : A) ∈ LinearMap.range d1 → (φ0 z : A) ∈ LinearMap.range d1)
    (h1 : ∀ z : LinearMap.ker d1, (z : B) ∈ LinearMap.range d0 → (φ1 z : B) ∈ LinearMap.range d0) :
    ∃ f0 f1, IsChain d0 d1 f0 f1 ∧ (∀ z : LinearMap.ker d0, f0 z = φ0 z) ∧
      (∀ z : LinearMap.ker d1, f1 z = φ1 z) := by
  obtain ⟨f0, a0, b0⟩ := half d0 d1 h10 φ0 φ1 h1
  obtain ⟨f1, a1, b1⟩ := half d1 d0 h01 φ1 φ0 h0
  refine ⟨f0, f1, ⟨?_, ?_⟩, a0, a1⟩
  · ext x
    have := a1 ⟨d0 x, LinearMap.congr_fun h10 x⟩
    exact (b0 x ⟨d0 x, LinearMap.congr_fun h10 x⟩ rfl).trans this.symm
  · ext x
    have := a0 ⟨d1 x, LinearMap.congr_fun h01 x⟩
    exact (b1 x ⟨d1 x, LinearMap.congr_fun h01 x⟩ rfl).trans this.symm

lemma htpy (d0 : A →ₗ[R] B) (d1 : B →ₗ[R] A)
    [Module.Projective R (LinearMap.range d0)] [Module.Projective R (LinearMap.range d1)]
    (f0 : A →ₗ[R] A) (h : ∀ z, d0 z = 0 → f0 z ∈ LinearMap.range d1) :
    ∃ t : A →ₗ[R] B, ∀ z, d0 z = 0 → d1 (t z) = f0 z := by
  obtain ⟨_, p, _, hp⟩ := split d0
  obtain ⟨s, _, hs, _⟩ := split d1
  refine ⟨s ∘ₗ LinearMap.codRestrict (LinearMap.range d1) (f0 ∘ₗ (LinearMap.ker d0).subtype)
    (fun z => h z z.2) ∘ₗ p, fun z hz => ?_⟩
  have := hp ⟨z, hz⟩
  simp only at this
  simp only [LinearMap.comp_apply, hs, this]
  rfl

lemma sq (d0 : A →ₗ[R] B) (d1 : B →ₗ[R] A) (h10 : d1 ∘ₗ d0 = 0) (h01 : d0 ∘ₗ d1 = 0)
    [Module.Projective R (LinearMap.range d0)] [Module.Projective R (LinearMap.range d1)]
    (f0 : A →ₗ[R] A) (f1 : B →ₗ[R] B) (g0 : A →ₗ[R] A) (g1 : B →ₗ[R] B)
    (hf : IsChain d0 d1 f0 f1) (hg : IsChain d0 d1 g0 g1)
    (zf : ZeroH d0 d1 f0 f1) (zg : ZeroH d0 d1 g0 g1) :
    Null d0 d1 (g0 ∘ₗ f0) (g1 ∘ₗ f1) := by
  obtain ⟨t0, ht0⟩ := htpy d0 d1 f0 zf.1
  obtain ⟨t1, ht1⟩ := htpy d1 d0 f1 zf.2
  obtain ⟨s0, hs0⟩ := htpy d0 d1 g0 zg.1
  obtain ⟨s1, hs1⟩ := htpy d1 d0 g1 zg.2
  have k10 : ∀ x, d1 (d0 x) = 0 := LinearMap.congr_fun h10
  have k01 : ∀ x, d0 (d1 x) = 0 := LinearMap.congr_fun h01
  have F0 : ∀ x, d0 (f0 x) = f1 (d0 x) := LinearMap.congr_fun hf.1
  have F1 : ∀ x, d1 (f1 x) = f0 (d1 x) := LinearMap.congr_fun hf.2
  have G0 : ∀ x, d0 (g0 x) = g1 (d0 x) := LinearMap.congr_fun hg.1
  have G1 : ∀ x, d1 (g1 x) = g0 (d1 x) := LinearMap.congr_fun hg.2
  refine ⟨g1 ∘ₗ t0 + s0 ∘ₗ (f0 - d1 ∘ₗ t0 - t1 ∘ₗ d0),
    g0 ∘ₗ t1 + s1 ∘ₗ (f1 - d0 ∘ₗ t1 - t0 ∘ₗ d1), ?_, ?_⟩
  · ext x
    have e1 := hs0 (f0 x - d1 (t0 x) - t1 (d0 x)) (by
      simp [F0, k01, ht1 _ (k10 x)])
    have e2 : f1 (d0 x) - d0 (t1 (d0 x)) - t0 (d1 (d0 x)) = 0 := by
      simp [k10, ht1 _ (k10 x)]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add, e1, e2, G1]
    simp only [map_sub, map_zero]
    abel
  · ext x
    have e1 := hs1 (f1 x - d0 (t1 x) - t0 (d1 x)) (by
      simp [F1, k10, ht0 _ (k01 x)])
    have e2 : f0 (d1 x) - d1 (t0 (d1 x)) - t1 (d0 (d1 x)) = 0 := by
      simp [k01, ht0 _ (k01 x)]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add, e1, e2, G0]
    simp only [map_sub, map_zero]
    abel

lemma inv (d0 : A →ₗ[R] B) (d1 : B →ₗ[R] A) (h01 : d0 ∘ₗ d1 = 0)
    [Module.Projective R (LinearMap.ker d0)] (f0 : A →ₗ[R] A)
    (hk : ∀ z, d0 z = 0 → d0 (f0 z) = 0)
    (hi : ∀ z, d0 z = 0 → f0 z ∈ LinearMap.range d1 → z ∈ LinearMap.range d1)
    (hs : ∀ w, d0 w = 0 → ∃ z, d0 z = 0 ∧ f0 z - w ∈ LinearMap.range d1) :
    ∃ φ : LinearMap.ker d0 →ₗ[R] LinearMap.ker d0,
      (∀ z : LinearMap.ker d0, (z : A) ∈ LinearMap.range d1 → (φ z : A) ∈ LinearMap.range d1) ∧
      (∀ z : LinearMap.ker d0, f0 (φ z) - z ∈ LinearMap.range d1) := by
  have k01 : ∀ x, d0 (d1 x) = 0 := LinearMap.congr_fun h01
  let q : (LinearMap.ker d0 × B) →ₗ[R] LinearMap.ker d0 :=
    LinearMap.codRestrict _ ((f0 ∘ₗ (LinearMap.ker d0).subtype).coprod d1) (by
      rintro ⟨z, b⟩
      simp [k01, hk z z.2])
  have hq : Function.Surjective q := by
    intro w
    obtain ⟨z, hz, b, hb⟩ := hs w w.2
    refine ⟨(⟨z, hz⟩, -b), Subtype.ext ?_⟩
    change f0 z + d1 (-b) = w
    rw [map_neg, hb]; abel
  obtain ⟨l, hl⟩ := Module.projective_lifting_property q LinearMap.id hq
  have e : ∀ z : LinearMap.ker d0, f0 (l z).1 + d1 (l z).2 = z := fun z =>
    congrArg Subtype.val (LinearMap.congr_fun hl z)
  have e' : ∀ z : LinearMap.ker d0, f0 (l z).1 - z ∈ LinearMap.range d1 := fun z =>
    ⟨-(l z).2, by
      rw [map_neg, eq_sub_iff_add_eq, neg_add_eq_iff_eq_add, add_comm]
      exact (e z).symm⟩
  refine ⟨LinearMap.fst R _ _ ∘ₗ l, fun z hz => ?_, e'⟩
  apply hi _ (l z).1.2
  have := Submodule.add_mem _ (e' z) hz
  simpa using this

lemma equiv (d0 : A →ₗ[R] B) (d1 : B →ₗ[R] A) (h10 : d1 ∘ₗ d0 = 0) (h01 : d0 ∘ₗ d1 = 0)
    [Module.Projective R A] [Module.Projective R B]
    [Module.Projective R (LinearMap.range d0)] [Module.Projective R (LinearMap.range d1)]
    (f0 : A →ₗ[R] A) (f1 : B →ₗ[R] B) (hf : IsChain d0 d1 f0 f1)
    (i0 : ∀ z, d0 z = 0 → f0 z ∈ LinearMap.range d1 → z ∈ LinearMap.range d1)
    (s0 : ∀ w, d0 w = 0 → ∃ z, d0 z = 0 ∧ f0 z - w ∈ LinearMap.range d1)
    (i1 : ∀ z, d1 z = 0 → f1 z ∈ LinearMap.range d0 → z ∈ LinearMap.range d0)
    (s1 : ∀ w, d1 w = 0 → ∃ z, d1 z = 0 ∧ f1 z - w ∈ LinearMap.range d0) :
    ∃ g0 g1, IsChain d0 d1 g0 g1 ∧
      Null d0 d1 (f0 ∘ₗ g0 - LinearMap.id) (f1 ∘ₗ g1 - LinearMap.id) ∧
      Null d0 d1 (g0 ∘ₗ f0 - LinearMap.id) (g1 ∘ₗ f1 - LinearMap.id) := by
  have F0 : ∀ x, d0 (f0 x) = f1 (d0 x) := LinearMap.congr_fun hf.1
  have F1 : ∀ x, d1 (f1 x) = f0 (d1 x) := LinearMap.congr_fun hf.2
  have := projKer d0
  have := projKer d1
  have K0 : ∀ z, d0 z = 0 → d0 (f0 z) = 0 := fun z hz => by rw [F0, hz, map_zero]
  have K1 : ∀ z, d1 z = 0 → d1 (f1 z) = 0 := fun z hz => by rw [F1, hz, map_zero]
  obtain ⟨φ0, a0, b0⟩ := inv d0 d1 h01 f0 K0 i0 s0
  obtain ⟨φ1, a1, b1⟩ := inv d1 d0 h10 f1 K1 i1 s1
  obtain ⟨g0, g1, hg, c0, c1⟩ := lift d0 d1 h10 h01 φ0 φ1 a0 a1
  have G0 : ∀ x, d0 (g0 x) = g1 (d0 x) := LinearMap.congr_fun hg.1
  have G1 : ∀ x, d1 (g1 x) = g0 (d1 x) := LinearMap.congr_fun hg.2
  have r0 : ∀ z, d0 z = 0 → f0 (g0 z) - z ∈ LinearMap.range d1 := fun z hz => by
    have := b0 ⟨z, hz⟩
    rwa [← c0] at this
  have r1 : ∀ z, d1 z = 0 → f1 (g1 z) - z ∈ LinearMap.range d0 := fun z hz => by
    have := b1 ⟨z, hz⟩
    rwa [← c1] at this
  have l0 : ∀ z, d0 z = 0 → g0 (f0 z) - z ∈ LinearMap.range d1 := fun z hz => by
    apply i0 _ (by simp [G0, F0, hz])
    rw [map_sub]; exact r0 _ (K0 z hz)
  have l1 : ∀ z, d1 z = 0 → g1 (f1 z) - z ∈ LinearMap.range d0 := fun z hz => by
    apply i1 _ (by simp [G1, F1, hz])
    rw [map_sub]; exact r1 _ (K1 z hz)
  have N1 := sq d0 d1 h10 h01 (f0 ∘ₗ g0 - LinearMap.id) (f1 ∘ₗ g1 - LinearMap.id)
    (LinearMap.id - f0 ∘ₗ g0) (LinearMap.id - f1 ∘ₗ g1)
    ⟨by ext x; simp [F0, G0], by ext x; simp [F1, G1]⟩
    ⟨by ext x; simp [F0, G0], by ext x; simp [F1, G1]⟩ ⟨r0, r1⟩
    ⟨fun z hz => by simpa using Submodule.neg_mem _ (r0 z hz),
     fun z hz => by simpa using Submodule.neg_mem _ (r1 z hz)⟩
  have N2 := sq d0 d1 h10 h01 (g0 ∘ₗ f0 - LinearMap.id) (g1 ∘ₗ f1 - LinearMap.id)
    (LinearMap.id - g0 ∘ₗ f0) (LinearMap.id - g1 ∘ₗ f1)
    ⟨by ext x; simp [F0, G0], by ext x; simp [F1, G1]⟩
    ⟨by ext x; simp [F0, G0], by ext x; simp [F1, G1]⟩ ⟨l0, l1⟩
    ⟨fun z hz => by simpa using Submodule.neg_mem _ (l0 z hz),
     fun z hz => by simpa using Submodule.neg_mem _ (l1 z hz)⟩
  refine ⟨g0 + g0 - g0 ∘ₗ f0 ∘ₗ g0, g1 + g1 - g1 ∘ₗ f1 ∘ₗ g1,
    ⟨by ext x; simp [F0, G0], by ext x; simp [F1, G1]⟩, ?_, ?_⟩
  · convert N1 using 1 <;> (ext x; simp; abel)
  · convert N2 using 1 <;> (ext x; simp; abel)

lemma lin (f : ℤ →ₗ[ℤ] ℤ) (x : ℤ) : f x = x * f 1 := by
  have := f.map_smul x 1
  simpa using this

lemma partOne (d0 : A →ₗ[R] B) (d1 : B →ₗ[R] A) [Module.Projective R (LinearMap.ker d0)]
    (p0 : H d0 d1 →ₗ[R] H d0 d1) : ∃ φ : LinearMap.ker d0 →ₗ[R] LinearMap.ker d0,
      (∀ z : LinearMap.ker d0, (z : A) ∈ LinearMap.range d1 → (φ z : A) ∈ LinearMap.range d1) ∧
      ∀ z, (Submodule.Quotient.mk (φ z) : H d0 d1) = p0 (Submodule.Quotient.mk z) := by
  obtain ⟨φ, h⟩ := Module.projective_lifting_property
    (Submodule.mkQ ((LinearMap.range d1).comap (LinearMap.ker d0).subtype))
    (p0 ∘ₗ Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have h' : ∀ z, (Submodule.Quotient.mk (φ z) : H d0 d1) = p0 (Submodule.Quotient.mk z) :=
    LinearMap.congr_fun h
  refine ⟨φ, fun z hz => ?_, h'⟩
  have e : (Submodule.Quotient.mk z : H d0 d1) = 0 := (Submodule.Quotient.mk_eq_zero _).2 hz
  have := h' z
  rw [e, map_zero] at this
  exact (Submodule.Quotient.mk_eq_zero
    ((LinearMap.range d1).comap (LinearMap.ker d0).subtype)).1 this

lemma cuntz (n : ℕ) (hn : n ≠ 0) (d0 d1 : ℤ →ₗ[ℤ] ℤ) (h0 : d0 = 0)
    (h1 : d1 = (n : ℤ) • LinearMap.id) : Nonempty (H d0 d1 ≃+ ZMod n) := by
  let φ : LinearMap.ker d0 →ₗ[ℤ] ZMod n :=
    (Int.castAddHom (ZMod n)).toIntLinearMap ∘ₗ (LinearMap.ker d0).subtype
  have hs : Function.Surjective φ := fun y => by
    obtain ⟨x, hx⟩ := ZMod.intCast_surjective y
    exact ⟨⟨x, by simp [h0]⟩, hx⟩
  have hk : (LinearMap.range d1).comap (LinearMap.ker d0).subtype = LinearMap.ker φ := by
    ext z
    change (∃ y, d1 y = (z : ℤ)) ↔ (((z : ℤ) : ZMod n) = 0)
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, h1]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, by simpa using hy.symm⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, by simpa using hy.symm⟩
  exact ⟨((Submodule.quotEquivOfEq _ _ hk).trans (φ.quotKerEquivOfSurjective hs)).toAddEquiv⟩

end OMA_Helpers

open OMA_Helpers OMA.S_mo_263984 in
theorem OMA.solution : type_of% @OMA.S_mo_263984.main := by
  refine ⟨?_, ?_⟩
  · intro R C0 C1 _ _ _ _ _ _ _ d0 d1 h10 h01 _ _
    refine ⟨?_, fun f0 f1 g0 g1 => sq d0 d1 h10 h01 f0 f1 g0 g1,
      fun f0 f1 => equiv d0 d1 h10 h01 f0 f1⟩
    intro p0 p1
    have := projKer d0
    have := projKer d1
    obtain ⟨φ0, a0, b0⟩ := partOne d0 d1 p0
    obtain ⟨φ1, a1, b1⟩ := partOne d1 d0 p1
    obtain ⟨f0, f1, hf, c0, c1⟩ := lift d0 d1 h10 h01 φ0 φ1 a0 a1
    refine ⟨f0, f1, hf, fun z => ⟨by rw [c0]; exact (φ0 z).2, ?_⟩,
      fun z => ⟨by rw [c1]; exact (φ1 z).2, ?_⟩⟩
    · rw [← b0]; congr 1; exact Subtype.ext (c0 z)
    · rw [← b1]; congr 1; exact Subtype.ext (c1 z)
  · intro n hn d0 d1 h0 h1
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
    have odd : ∀ g0 g1 : ℤ →ₗ[ℤ] ℤ, OddChain d0 d1 g0 g1 ↔ g0 = 0 := by
      intro g0 g1
      subst h0 h1
      constructor
      · rintro ⟨h, -⟩
        have := LinearMap.congr_fun h 1
        ext
        simpa [hn] using this
      · rintro rfl
        constructor <;> ext <;> simp
    refine ⟨cuntz n hn d0 d1 h0 h1, ?_, ?_, ?_, odd, ?_, ?_⟩
    · have : Subsingleton (LinearMap.ker d1) := by
        refine ⟨fun a b => Subtype.ext ?_⟩
        have ha := a.2
        have hb := b.2
        simp [h1, hn] at ha hb
        rw [ha, hb]
      exact (Submodule.mkQ_surjective _).subsingleton
    · intro f0 f1
      subst h0 h1
      constructor
      · rintro ⟨-, h⟩
        have := LinearMap.congr_fun h 1
        ext
        simp [lin f0 n] at this
        exact (this.resolve_right hn).symm
      · rintro rfl
        constructor
        · ext; simp
        · ext; simp [lin f0 n]
    · intro f
      subst h0 h1
      constructor
      · rintro ⟨s0, s1, h, -⟩
        exact ⟨s0 1, by simpa using LinearMap.congr_fun h 1⟩
      · rintro ⟨k, hk⟩
        refine ⟨k • LinearMap.id, 0, ?_, ?_⟩ <;> ext <;> simp [hk, mul_comm]
    · intro g1
      subst h0 h1
      constructor
      · rintro ⟨s0, s1, -, h⟩
        refine ⟨s1 1 - s0 1, ?_⟩
        have := LinearMap.congr_fun h 1
        simp [lin s0 n] at this
        rw [this]; ring
      · rintro ⟨k, hk⟩
        refine ⟨0, k • LinearMap.id, ?_, ?_⟩ <;> ext <;> simp [hk]
    · intro g0 g1 k0 k1 hg hk
      rw [(odd _ _).1 hg, (odd _ _).1 hk]
      simp
