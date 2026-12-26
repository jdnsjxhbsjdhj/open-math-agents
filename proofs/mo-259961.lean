import OMAStatements.S_mo_259961
import Mathlib

open OMA.S_mo_259961 Matrix

namespace Aux259961

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

lemma det_mem {r : ℕ} {P : Place k Ω} {g : GL (Fin r) Ω} (h : g ∈ integralGL k Ω r P) :
    GeneralLinearGroup.det g ∈ P.ring.unitGroup := by
  obtain ⟨u, rfl⟩ := h
  have : GeneralLinearGroup.det (GeneralLinearGroup.map (n := Fin r) P.ring.subtype u) =
      ((P.ring.unitGroupMulEquiv.symm (GeneralLinearGroup.det u) : P.ring.unitGroup) : Ωˣ) := by
    rw [GeneralLinearGroup.map_det]
    ext
    rw [ValuationSubring.coe_unitGroupMulEquiv_symm_apply]
    rfl
  rw [this]
  exact Subtype.property _

lemma scalar_mem {r : ℕ} {P : Place k Ω} {f : Ωˣ} (h : f ∈ P.ring.unitGroup) :
    GeneralLinearGroup.scalar (Fin r) f ∈ integralGL k Ω r P := by
  refine ⟨GeneralLinearGroup.scalar (Fin r) (P.ring.unitGroupMulEquiv ⟨f, h⟩), ?_⟩
  rw [GeneralLinearGroup.map_scalar]
  congr 1

lemma loc_surj (P : Place k Ω) (x : LocalClass k Ω P) : ∃ f, LocalClass.of k Ω P f = x :=
  QuotientGroup.mk'_surjective _ x

lemma loc_one {P : Place k Ω} {f : Ωˣ} : LocalClass.of k Ω P f = 1 ↔ f ∈ P.ring.unitGroup :=
  QuotientGroup.eq_one_iff f

/-- Determinant of a coset. -/
noncomputable def detQ (r : ℕ) (P : Place k Ω) : GL (Fin r) Ω ⧸ integralGL k Ω r P → LocalClass k Ω P :=
  Quotient.lift (fun g => LocalClass.of k Ω P (GeneralLinearGroup.det g)) (by
    intro a b h
    have h' := QuotientGroup.leftRel_apply.1 h
    have := loc_one.2 (det_mem h')
    rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_one] at this
    exact this)

/-- Scaling of a coset. -/
noncomputable def twQ (r : ℕ) (P : Place k Ω) : LocalClass k Ω P → GL (Fin r) Ω ⧸ integralGL k Ω r P →
    GL (Fin r) Ω ⧸ integralGL k Ω r P :=
  Quotient.map₂ (fun f g => GeneralLinearGroup.scalar (Fin r) f * g) (by
    intro a b h c d h'
    have h1 := QuotientGroup.leftRel_apply.1 h
    have h2 := QuotientGroup.leftRel_apply.1 h'
    apply QuotientGroup.leftRel_apply.2
    have : (GeneralLinearGroup.scalar (Fin r) a * c)⁻¹ * (GeneralLinearGroup.scalar (Fin r) b * d) =
        GeneralLinearGroup.scalar (Fin r) (a⁻¹ * b) * (c⁻¹ * d) := by
      rw [_root_.mul_inv_rev, ← map_inv, map_mul]
      have e := GeneralLinearGroup.scalar_commute (n := Fin r) (a⁻¹ * b) c⁻¹
      rw [map_mul] at e
      calc _ = c⁻¹ * (GeneralLinearGroup.scalar (Fin r) a⁻¹ * GeneralLinearGroup.scalar (Fin r) b) * d := by
            simp only [mul_assoc]
        _ = _ := by rw [← e]; simp only [mul_assoc]
    rw [this]
    exact mul_mem (scalar_mem h1) h2)

lemma detQ_mk {r : ℕ} (P : Place k Ω) (g : GL (Fin r) Ω) :
    detQ r P (g : GL (Fin r) Ω ⧸ integralGL k Ω r P) = LocalClass.of k Ω P (GeneralLinearGroup.det g) := rfl

lemma twQ_mk {r : ℕ} (P : Place k Ω) (f : Ωˣ) (g : GL (Fin r) Ω) :
    twQ r P (LocalClass.of k Ω P f) (g : GL (Fin r) Ω ⧸ integralGL k Ω r P) =
      ((GeneralLinearGroup.scalar (Fin r) f * g : GL (Fin r) Ω) : GL (Fin r) Ω ⧸ integralGL k Ω r P) := rfl

/-- Determinant of a framed bundle. -/
noncomputable def detF {r : ℕ} (E : FramedBundle k Ω r) : Cartier k Ω :=
  ⟨fun P => detQ r P (E.1 P), fun P₀ => by
    obtain ⟨U, hU, h1, g, hg⟩ := E.2 P₀
    exact ⟨U, hU, h1, GeneralLinearGroup.det g, fun P hP => by
      show detQ r P (E.1 P) = _
      rw [hg P hP, detQ_mk]⟩⟩

/-- Twist of a framed bundle. -/
noncomputable def twF {r : ℕ} (D : Cartier k Ω) (E : FramedBundle k Ω r) : FramedBundle k Ω r :=
  ⟨fun P => twQ r P (D.1 P) (E.1 P), fun P₀ => by
    obtain ⟨U, hU, h1, g, hg⟩ := E.2 P₀
    obtain ⟨V, hV, h2, f, hf⟩ := D.2 P₀
    exact ⟨U ∩ V, hU.inter hV, ⟨h1, h2⟩, GeneralLinearGroup.scalar (Fin r) f * g, fun P hP => by
      show twQ r P (D.1 P) (E.1 P) = _
      rw [hg P hP.1, hf P hP.2, twQ_mk]⟩⟩

lemma of_surj (L : Pic k Ω) : ∃ D, Pic.of k Ω D = L := QuotientGroup.mk'_surjective _ L

lemma of_one {D : Cartier k Ω} : Pic.of k Ω D = 1 ↔ ∃ f, principal k Ω f = D :=
  QuotientGroup.eq_one_iff D

lemma pic_eq {D D' : Cartier k Ω} : Pic.of k Ω D = Pic.of k Ω D' ↔
    ∃ f : Ωˣ, D' = D * principal k Ω f := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, of_one]
  constructor
  · rintro ⟨f, hf⟩; exact ⟨f, by rw [hf, mul_inv_cancel_left]⟩
  · rintro ⟨f, rfl⟩; exact ⟨f, by rw [inv_mul_cancel_left]⟩

/-- Determinant on isomorphism classes. -/
noncomputable def detM {r : ℕ} : Moduli k Ω r → Pic k Ω :=
  Quotient.lift (fun E => Pic.of k Ω (detF E)) (by
    rintro E E' ⟨γ, h⟩
    apply pic_eq.2
    refine ⟨GeneralLinearGroup.det γ, ?_⟩
    apply Subtype.ext
    funext P
    show detQ r P (E'.1 P) = detQ r P (E.1 P) * LocalClass.of k Ω P (GeneralLinearGroup.det γ)
    rw [h P]
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (E.1 P)
    rw [← hg, detQ_mk, ← map_mul, mul_comm, ← map_mul]; rfl)

lemma twF_rel {r : ℕ} {D D' : Cartier k Ω} (hD : Pic.of k Ω D = Pic.of k Ω D') {E E' : FramedBundle k Ω r}
    (hE : ∃ γ : GL (Fin r) Ω, ∀ P, E'.1 P = γ • E.1 P) :
    ∃ γ : GL (Fin r) Ω, ∀ P, (twF D' E').1 P = γ • (twF D E).1 P := by
  obtain ⟨f, rfl⟩ := pic_eq.1 hD
  obtain ⟨γ, h⟩ := hE
  refine ⟨GeneralLinearGroup.scalar (Fin r) f * γ, fun P => ?_⟩
  show twQ r P (D.1 P * LocalClass.of k Ω P f) (E'.1 P) =
    (GeneralLinearGroup.scalar (Fin r) f * γ) • twQ r P (D.1 P) (E.1 P)
  rw [h P]
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (E.1 P)
  obtain ⟨d, hd⟩ := loc_surj P (D.1 P)
  rw [← hg, ← hd, ← map_mul, twQ_mk]
  have : GeneralLinearGroup.scalar (Fin r) (d * f) * (γ * g) =
      (GeneralLinearGroup.scalar (Fin r) f * γ) * (GeneralLinearGroup.scalar (Fin r) d * g) := by
    have e := GeneralLinearGroup.scalar_commute (n := Fin r) d γ
    rw [mul_comm d f, map_mul]
    calc _ = GeneralLinearGroup.scalar (Fin r) f * (GeneralLinearGroup.scalar (Fin r) d * γ) * g := by
          simp only [mul_assoc]
      _ = _ := by rw [e]; simp only [mul_assoc]
  exact congrArg (QuotientGroup.mk (s := integralGL k Ω r P)) this

/-- Twist on isomorphism classes. -/
noncomputable def twM {r : ℕ} : Pic k Ω → Moduli k Ω r → Moduli k Ω r :=
  Quotient.map₂ twF (fun _ _ hD _ _ hE => twF_rel (Quotient.sound hD) hE)

lemma detM_mk {r : ℕ} (E : FramedBundle k Ω r) :
    detM (Quotient.mk (bundleSetoid k Ω r) E) = Pic.of k Ω (detF E) := rfl

lemma twM_mk {r : ℕ} (D : Cartier k Ω) (E : FramedBundle k Ω r) :
    twM (Pic.of k Ω D) (Quotient.mk (bundleSetoid k Ω r) E) = Quotient.mk (bundleSetoid k Ω r) (twF D E) :=
  rfl

lemma mod_surj {r : ℕ} (E : Moduli k Ω r) : ∃ E', Quotient.mk (bundleSetoid k Ω r) E' = E :=
  Quotient.exists_rep E

lemma isDet_iff {r : ℕ} (E : Moduli k Ω r) (L : Pic k Ω) : IsDet k Ω E L ↔ detM E = L := by
  constructor
  · rintro ⟨E', D, rfl, rfl, h⟩
    rw [detM_mk]
    congr 1
    apply Subtype.ext
    funext P
    obtain ⟨g, h1, h2⟩ := h P
    show detQ r P (E'.1 P) = _
    rw [h1, h2, detQ_mk]
  · rintro rfl
    obtain ⟨E', rfl⟩ := mod_surj E
    refine ⟨E', detF E', rfl, rfl, fun P => ?_⟩
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (E'.1 P)
    refine ⟨g, hg.symm, ?_⟩
    show detQ r P (E'.1 P) = _
    rw [← hg, detQ_mk]

lemma isTwist_iff {r : ℕ} (E₀ : Moduli k Ω r) (L : Pic k Ω) (E : Moduli k Ω r) :
    IsTwist k Ω E₀ L E ↔ twM L E₀ = E := by
  constructor
  · rintro ⟨E₀', D, E', rfl, rfl, rfl, h⟩
    rw [twM_mk]
    congr 1
    apply Subtype.ext
    funext P
    obtain ⟨g, f, h1, h2, h3⟩ := h P
    show twQ r P (D.1 P) (E₀'.1 P) = _
    rw [h1, h2, h3, twQ_mk]
  · rintro rfl
    obtain ⟨E', rfl⟩ := mod_surj E₀
    obtain ⟨D, rfl⟩ := of_surj L
    refine ⟨E', D, twF D E', rfl, rfl, rfl, fun P => ?_⟩
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (E'.1 P)
    obtain ⟨f, hf⟩ := loc_surj P (D.1 P)
    refine ⟨g, f, hg.symm, hf.symm, ?_⟩
    show twQ r P (D.1 P) (E'.1 P) = _
    rw [← hg, ← hf, twQ_mk]

lemma twM_one {r : ℕ} (E : Moduli k Ω r) : twM 1 E = E := by
  obtain ⟨E', rfl⟩ := mod_surj E
  rw [← map_one (Pic.of k Ω), twM_mk]
  congr 1
  apply Subtype.ext
  funext P
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (E'.1 P)
  show twQ r P 1 (E'.1 P) = _
  rw [← hg, ← map_one (LocalClass.of k Ω P), twQ_mk, map_one, one_mul]

lemma twM_mul {r : ℕ} (L M : Pic k Ω) (E : Moduli k Ω r) : twM (L * M) E = twM L (twM M E) := by
  obtain ⟨E', rfl⟩ := mod_surj E
  obtain ⟨D, rfl⟩ := of_surj L
  obtain ⟨D', rfl⟩ := of_surj M
  rw [← map_mul, twM_mk, twM_mk, twM_mk]
  congr 1
  apply Subtype.ext
  funext P
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (E'.1 P)
  obtain ⟨f, hf⟩ := loc_surj P (D.1 P)
  obtain ⟨f', hf'⟩ := loc_surj P (D'.1 P)
  show twQ r P (D.1 P * D'.1 P) (E'.1 P) = twQ r P (D.1 P) (twQ r P (D'.1 P) (E'.1 P))
  rw [← hg, ← hf, ← hf', ← map_mul, twQ_mk, twQ_mk, twQ_mk, map_mul, mul_assoc]

lemma detM_tw {r : ℕ} (L : Pic k Ω) (E : Moduli k Ω r) : detM (twM L E) = L ^ r * detM E := by
  obtain ⟨E', rfl⟩ := mod_surj E
  obtain ⟨D, rfl⟩ := of_surj L
  rw [twM_mk, detM_mk, detM_mk, ← map_pow, ← map_mul]
  congr 1
  apply Subtype.ext
  funext P
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (E'.1 P)
  obtain ⟨f, hf⟩ := loc_surj P (D.1 P)
  show detQ r P (twQ r P (D.1 P) (E'.1 P)) = D.1 P ^ r * detQ r P (E'.1 P)
  rw [← hg, ← hf, twQ_mk, detQ_mk, detQ_mk, map_mul, GeneralLinearGroup.det_scalar, Fintype.card_fin,
    map_mul, map_pow]

lemma tors {P : Place k Ω} {n : ℕ} (hn : n ≠ 0) {x y : LocalClass k Ω P} (h : x ^ n = y ^ n) :
    x = y := by
  rw [← div_eq_one, ← div_pow] at h
  rw [← div_eq_one]
  generalize x / y = z at *
  obtain ⟨f, rfl⟩ := loc_surj P z
  rw [← map_pow, loc_one, ValuationSubring.mem_unitGroup_iff] at h
  rw [loc_one, ValuationSubring.mem_unitGroup_iff]
  rw [Units.val_pow_eq_pow_val, map_pow] at h
  exact (pow_eq_one_iff_of_nonneg zero_le' hn).1 h

lemma root [IsAlgClosed Ω] {n : ℕ} (hn : n ≠ 0) (f : Ωˣ) : ∃ h : Ωˣ, h ^ n = f := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (f : Ω) (Nat.pos_of_ne_zero hn)
  have : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hz
    exact f.ne_zero hz.symm
  exact ⟨Units.mk0 z this, Units.ext (by simpa using hz)⟩

lemma pic_bij [IsAlgClosed Ω] {n : ℕ} (hn : n ≠ 0) :
    Function.Bijective fun L : Pic k Ω => L ^ n := by
  constructor
  · have : Function.Injective (powMonoidHom n : Pic k Ω →* Pic k Ω) := by
      rw [injective_iff_map_eq_one]
      intro L hL
      obtain ⟨D, rfl⟩ := of_surj L
      have hL' : Pic.of k Ω (D ^ n) = 1 := by rw [map_pow]; exact hL
      rw [of_one] at hL' ⊢
      obtain ⟨f, hf⟩ := hL'
      obtain ⟨h, rfl⟩ := root hn f
      refine ⟨h, ?_⟩
      apply Subtype.ext
      funext P
      apply tors hn
      have := congrFun (congrArg Subtype.val hf) P
      rw [map_pow] at this
      exact this
    exact this
  · intro L
    obtain ⟨D, rfl⟩ := of_surj L
    have ex : ∀ P : Place k Ω, ∃ y : LocalClass k Ω P, y ^ n = D.1 P := by
      intro P
      obtain ⟨f, hf⟩ := loc_surj P (D.1 P)
      obtain ⟨h, rfl⟩ := root hn f
      exact ⟨LocalClass.of k Ω P h, by rw [← hf, map_pow]⟩
    choose y hy using ex
    refine ⟨Pic.of k Ω (⟨y, fun P₀ => ?_⟩ : Cartier k Ω), ?_⟩
    · obtain ⟨U, hU, h1, f, hf⟩ := D.2 P₀
      obtain ⟨h, rfl⟩ := root hn f
      refine ⟨U, hU, h1, h, fun P hP => tors hn ?_⟩
      rw [hy P, hf P hP]; exact map_pow _ _ _
    · show Pic.of k Ω _ ^ n = _
      rw [← map_pow]
      congr 1
      apply Subtype.ext
      funext P
      exact hy P

end Aux259961

open Aux259961 in
theorem OMA.solution : type_of% @OMA.S_mo_259961.main := by
  intro k Ω _ _ _ _ r hr
  have hr' : r ≠ 0 := by omega
  refine ⟨fun n hn => pic_bij hn, fun E => ⟨detM E, (isDet_iff E _).2 rfl, fun L hL =>
    ((isDet_iff E L).1 hL).symm⟩, fun E₀ L => ⟨twM L E₀, (isTwist_iff _ _ _).2 rfl, fun E hE =>
    ((isTwist_iff _ _ _).1 hE).symm⟩, ?_, ?_⟩
  · intro E₀ E L M h1 h2
    rw [isDet_iff] at *
    rw [isTwist_iff] at h2
    rw [← h2, detM_tw, h1]
  · intro E
    obtain ⟨L, hL⟩ := (pic_bij (k := k) (Ω := Ω) hr').2 (detM E)
    have hL' : L ^ r = detM E := hL
    refine ⟨(twM L⁻¹ E, L), ⟨(isDet_iff _ _).2 ?_, (isTwist_iff _ _ _).2 ?_⟩, ?_⟩
    · rw [detM_tw, ← hL', inv_pow, inv_mul_cancel]
    · show twM L (twM L⁻¹ E) = E
      rw [← twM_mul, mul_inv_cancel, twM_one]
    · rintro ⟨E₀, M⟩ ⟨h1, h2⟩
      rw [isDet_iff] at h1
      rw [isTwist_iff] at h2
      simp only at h1 h2
      have hM : M = L := by
        apply (pic_bij (k := k) (Ω := Ω) hr').1
        show M ^ r = L ^ r
        rw [hL', ← h2, detM_tw, h1, mul_one]
      subst hM
      rw [← h2, ← twM_mul, inv_mul_cancel, twM_one]
