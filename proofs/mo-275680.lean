import OMAStatements.S_mo_275680
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_275680

section gen
variable {M : Type} [AddCommGroup M]

theorem quotEquiv {A Q : Type} [AddCommGroup A] [AddCommGroup Q] (N : AddSubgroup A) (f : A →+ Q)
    (hs : Function.Surjective f) (hk : ∀ x, f x = 0 ↔ x ∈ N) : Nonempty (A ⧸ N ≃+ Q) := by
  have h : N = f.ker := by ext x; rw [AddMonoidHom.mem_ker, hk]
  subst h
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective f hs⟩

/-- induced map -/
def qmap (d : M →+ M) (Z B Z' B' : AddSubgroup M) (hZ : ∀ x ∈ Z, d x ∈ Z')
    (hB : ∀ x ∈ B, d x ∈ B') : ↥Z ⧸ B.addSubgroupOf Z →+ ↥Z' ⧸ B'.addSubgroupOf Z' :=
  QuotientAddGroup.map _ _ ((d.comp Z.subtype).codRestrict Z' (fun x => hZ x.1 x.2))
    (fun x hx => hB x.1 hx)

theorem mk_zero (Z B : AddSubgroup M) (x : Z) :
    ((x : ↥Z ⧸ B.addSubgroupOf Z) = 0) ↔ x.1 ∈ B := by
  rw [QuotientAddGroup.eq_zero_iff]; rfl

theorem mk_eq (Z B : AddSubgroup M) (x y : Z) :
    ((x : ↥Z ⧸ B.addSubgroupOf Z) = (y : ↥Z ⧸ B.addSubgroupOf Z)) ↔ x.1 - y.1 ∈ B := by
  rw [← sub_eq_zero]
  exact mk_zero Z B (x - y)

theorem homology (d : M →+ M) (Z0 B0 Z1 B1 Z2 B2 Z' B' : AddSubgroup M)
    (hZ : ∀ x ∈ Z0, d x ∈ Z1) (hB : ∀ x ∈ B0, d x ∈ B1)
    (hZ' : ∀ x ∈ Z1, d x ∈ Z2) (hB' : ∀ x ∈ B1, d x ∈ B2)
    (h0 : ∀ x ∈ Z', x ∈ Z1) (h1 : ∀ x ∈ Z', d x ∈ B2)
    (h2 : ∀ x ∈ Z1, d x ∈ B2 → ∃ x' ∈ Z', x' - x ∈ B1)
    (h3 : ∀ x ∈ Z', x ∈ B' ↔ ∃ y ∈ Z0, d y - x ∈ B1) :
    Nonempty (↥Z' ⧸ B'.addSubgroupOf Z' ≃+ ↥(qmap d Z1 B1 Z2 B2 hZ' hB').ker ⧸
      (qmap d Z0 B0 Z1 B1 hZ hB).range.addSubgroupOf (qmap d Z1 B1 Z2 B2 hZ' hB').ker) := by
  let g : Z' →+ (qmap d Z1 B1 Z2 B2 hZ' hB').ker :=
    ((QuotientAddGroup.mk' (B1.addSubgroupOf Z1)).comp
      (AddSubgroup.inclusion h0)).codRestrict _ (fun x => by
        rw [AddMonoidHom.mem_ker]
        exact (mk_zero Z2 B2 ⟨d x.1, _⟩).2 (h1 x.1 x.2))
  refine quotEquiv _ ((QuotientAddGroup.mk' _).comp g) ?_ ?_
  · intro y
    obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hx2 : d x ∈ B2 := (mk_zero Z2 B2 ⟨d x, hZ' x hx⟩).1 hy
    obtain ⟨x', hx', hs⟩ := h2 x hx hx2
    refine ⟨⟨x', hx'⟩, ?_⟩
    refine congrArg (QuotientAddGroup.mk) (Subtype.ext ?_)
    exact (mk_eq Z1 B1 ⟨x', h0 x' hx'⟩ ⟨x, hx⟩).2 hs
  · intro x
    refine (QuotientAddGroup.eq_zero_iff _).trans ?_
    refine Iff.trans ?_ (h3 x.1 x.2).symm
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨⟨y, hy0⟩, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact ⟨y, hy0, (mk_eq Z1 B1 ⟨d y, hZ y hy0⟩ ⟨x.1, h0 x.1 x.2⟩).1 hy⟩
    · rintro ⟨y, hy0, hy⟩
      exact ⟨((⟨y, hy0⟩ : Z0) : ↥Z0 ⧸ B0.addSubgroupOf Z0),
        (mk_eq Z1 B1 ⟨d y, hZ y hy0⟩ ⟨x.1, h0 x.1 x.2⟩).2 hy⟩

theorem conv (K I P P' Z B : AddSubgroup M)
    (hZ : ∀ x, x ∈ Z ↔ x ∈ K ∧ x ∈ P)
    (hB : ∀ x ∈ Z, x ∈ B ↔ ∃ w, w ∈ K ∧ w ∈ P' ∧ w - x ∈ I) :
    Nonempty (↥Z ⧸ B.addSubgroupOf Z ≃+
      ↥((P.addSubgroupOf K).map (QuotientAddGroup.mk' (I.addSubgroupOf K))) ⧸
        ((P'.addSubgroupOf K).map (QuotientAddGroup.mk' (I.addSubgroupOf K))).addSubgroupOf
          ((P.addSubgroupOf K).map (QuotientAddGroup.mk' (I.addSubgroupOf K)))) := by
  let g : Z →+ ↥((P.addSubgroupOf K).map (QuotientAddGroup.mk' (I.addSubgroupOf K))) :=
    ((QuotientAddGroup.mk' (I.addSubgroupOf K)).comp
      (AddSubgroup.inclusion (fun x hx => ((hZ x).1 hx).1))).codRestrict _ (fun x =>
        ⟨⟨x.1, ((hZ x.1).1 x.2).1⟩, ((hZ x.1).1 x.2).2, rfl⟩)
  refine quotEquiv _ ((QuotientAddGroup.mk' _).comp g) ?_ ?_
  · intro y
    obtain ⟨⟨y, ⟨⟨x, hx⟩, hxP, rfl⟩⟩, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨⟨x, (hZ x).2 ⟨hx, hxP⟩⟩, rfl⟩
  · intro x
    refine (QuotientAddGroup.eq_zero_iff _).trans ?_
    refine Iff.trans ?_ (hB x.1 x.2).symm
    have hxK := ((hZ x.1).1 x.2).1
    constructor
    · rintro ⟨⟨w, hw⟩, hwP, h⟩
      exact ⟨w, hw, hwP, (mk_eq K I ⟨w, hw⟩ ⟨x.1, hxK⟩).1 h⟩
    · rintro ⟨w, hw, hwP, h⟩
      exact ⟨⟨w, hw⟩, hwP, (mk_eq K I ⟨w, hw⟩ ⟨x.1, hxK⟩).2 h⟩

theorem collapse {A B' C' : Type} [AddCommGroup A] [AddCommGroup B'] [AddCommGroup C']
    (f : A →+ B') (g : B' →+ C') [Subsingleton A] [Subsingleton C'] :
    Nonempty (B' ≃+ ↥g.ker ⧸ f.range.addSubgroupOf g.ker) := by
  let i : B' →+ g.ker := (AddMonoidHom.id B').codRestrict _ (fun x => Subsingleton.elim _ _)
  have h := quotEquiv (⊥ : AddSubgroup B')
    ((QuotientAddGroup.mk' (f.range.addSubgroupOf g.ker)).comp i) ?_ ?_
  · exact ⟨(QuotientAddGroup.quotientBot).symm.trans h.some⟩
  · intro y
    obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨y, rfl⟩
  · intro x
    refine (QuotientAddGroup.eq_zero_iff _).trans ?_
    rw [AddSubgroup.mem_bot]
    constructor
    · rintro ⟨a, ha⟩
      rw [Subsingleton.elim a 0, map_zero] at ha
      exact ha.symm
    · rintro rfl
      exact ⟨0, map_zero f⟩
end gen

theorem degc (C : FilteredComplex) {m n : ℤ} {x : C.M}
    (h : letI := C.addCommGroup; x ∈ C.deg m) (e : m = n) :
    letI := C.addCommGroup; x ∈ C.deg n := e ▸ h

theorem Fc (C : FilteredComplex) {m n : ℤ} {x : C.M}
    (h : letI := C.addCommGroup; x ∈ C.F m) (e : n ≤ m) :
    letI := C.addCommGroup; x ∈ C.F n := by
  letI := C.addCommGroup
  exact antitone_int_of_succ_le C.F_anti e h

theorem memZ (C : FilteredComplex) (r : ℕ) (p q : ℤ) (x : C.M) :
    letI := C.addCommGroup
    x ∈ ssZ C r p q ↔ (x ∈ C.deg (p + q) ∧ x ∈ C.F p) ∧ C.d x ∈ C.F (p + r) := Iff.rfl

theorem memB0 (C : FilteredComplex) (p q : ℤ) (x : C.M) :
    letI := C.addCommGroup
    x ∈ ssB C 0 p q ↔ x ∈ C.deg (p + q) ∧ x ∈ C.F (p + 1) := by
  letI := C.addCommGroup
  simp only [ssB, ssBim, ssZprev, if_true, bot_sup_eq]
  exact Iff.rfl

theorem memBs (C : FilteredComplex) (r : ℕ) (p q : ℤ) (x : C.M) :
    letI := C.addCommGroup
    x ∈ ssB C (r + 1) p q ↔ ∃ y z, y ∈ C.deg (p + q - 1) ∧ y ∈ C.F (p - r) ∧ C.d y ∈ C.F p ∧
      z ∈ C.deg (p + q) ∧ z ∈ C.F (p + 1) ∧ C.d z ∈ C.F (p + r + 1) ∧ C.d y + z = x := by
  letI := C.addCommGroup
  simp only [ssB, ssBim, ssZprev, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨_, ⟨⟨y, ⟨h1, h2⟩, rfl⟩, h3⟩, z, ⟨⟨h4, h5⟩, h6⟩, rfl⟩
    exact ⟨y, z, h1, Fc C h2 (by push_cast; omega), h3, degc C h4 (by ring), h5,
      Fc C h6 (by omega), rfl⟩
  · rintro ⟨y, z, h1, h2, h3, h4, h5, h6, rfl⟩
    exact ⟨_, ⟨⟨y, ⟨h1, Fc C h2 (by push_cast; omega)⟩, rfl⟩, h3⟩, z,
      ⟨⟨degc C h4 (by ring), h5⟩, Fc C h6 (by omega)⟩, rfl⟩

theorem B_le_Z (C : FilteredComplex) (r : ℕ) (p q : ℤ) :
    letI := C.addCommGroup
    ssB C r p q ≤ ssZ C r p q := by
  letI := C.addCommGroup
  intro x hx
  rw [memZ]
  rcases r with _ | r
  · rw [memB0] at hx
    exact ⟨⟨hx.1, Fc C hx.2 (by omega)⟩, Fc C (C.d_F _ _ hx.2) (by push_cast; omega)⟩
  · rw [memBs] at hx
    obtain ⟨y, z, h1, h2, h3, h4, h5, h6, rfl⟩ := hx
    refine ⟨⟨add_mem (degc C (C.d_deg _ _ h1) (by ring)) h4,
      add_mem h3 (Fc C h5 (by omega))⟩, ?_⟩
    rw [map_add, C.d_sq, zero_add]
    exact Fc C h6 (by push_cast; omega)

theorem dZ (C : FilteredComplex) (r : ℕ) (p q : ℤ) :
    letI := C.addCommGroup
    ∀ x ∈ ssZ C r p q, C.d x ∈ ssZ C r (p + r) (q - r + 1) := by
  letI := C.addCommGroup
  intro x hx
  rw [memZ] at hx ⊢
  refine ⟨⟨degc C (C.d_deg _ _ hx.1.1) (by ring), hx.2⟩, ?_⟩
  rw [C.d_sq]
  exact zero_mem _

theorem dB (C : FilteredComplex) (r : ℕ) (p q : ℤ) :
    letI := C.addCommGroup
    ∀ x ∈ ssB C r p q, C.d x ∈ ssB C r (p + r) (q - r + 1) := by
  letI := C.addCommGroup
  intro x hx
  rcases r with _ | r
  · rw [memB0] at hx ⊢
    exact ⟨degc C (C.d_deg _ _ hx.1) (by push_cast; ring),
      Fc C (C.d_F _ _ hx.2) (by push_cast; omega)⟩
  · rw [memBs] at hx ⊢
    obtain ⟨y, z, h1, h2, h3, h4, h5, h6, rfl⟩ := hx
    refine ⟨z, 0, degc C h4 (by ring), Fc C h5 (by push_cast; omega),
      Fc C h6 (by push_cast; omega), zero_mem _, zero_mem _, ?_, ?_⟩
    · rw [map_zero]; exact zero_mem _
    · rw [map_add, C.d_sq, zero_add, add_zero]

theorem ZprevB (C : FilteredComplex) (r : ℕ) (p q : ℤ) (z : C.M) :
    letI := C.addCommGroup
    z ∈ C.deg (p + q) → z ∈ C.F (p + 1) → C.d z ∈ C.F (p + r) → z ∈ ssB C r p q := by
  letI := C.addCommGroup
  intro h1 h2 h3
  rcases r with _ | r
  · rw [memB0]; exact ⟨h1, h2⟩
  · rw [memBs]
    refine ⟨0, z, zero_mem _, zero_mem _, ?_, h1, h2, Fc C h3 (by push_cast; omega), ?_⟩
    · rw [map_zero]; exact zero_mem _
    · rw [map_zero, zero_add]

/-- differential -/
def dr (C : FilteredComplex) (r : ℕ) (p q : ℤ) :
    letI := ssEAddCommGroup C r p q
    letI := ssEAddCommGroup C r (p + r) (q - r + 1)
    ssE C r p q →+ ssE C r (p + r) (q - r + 1) :=
  letI := C.addCommGroup
  qmap C.d _ _ _ _ (dZ C r p q) (dB C r p q)

theorem hom (C : FilteredComplex) (r : ℕ) (p q : ℤ) :
    letI : AddCommGroup (ssE C (r + 1) (p + r) (q - r + 1)) :=
      ssEAddCommGroup C (r + 1) (p + r) (q - r + 1)
    letI : AddCommGroup (ssE C r p q) := ssEAddCommGroup C r p q
    letI : AddCommGroup (ssE C r (p + r) (q - r + 1)) :=
      ssEAddCommGroup C r (p + r) (q - r + 1)
    letI : AddCommGroup (ssE C r (p + r + r) (q - r + 1 - r + 1)) :=
      ssEAddCommGroup C r (p + r + r) (q - r + 1 - r + 1)
    Nonempty (ssE C (r + 1) (p + r) (q - r + 1) ≃+
      ↥(dr C r (p + r) (q - r + 1)).ker ⧸
        (dr C r p q).range.addSubgroupOf (dr C r (p + r) (q - r + 1)).ker) := by
  letI := C.addCommGroup
  refine homology C.d _ _ _ _ _ _ (ssZ C (r + 1) (p + r) (q - r + 1))
    (ssB C (r + 1) (p + r) (q - r + 1)) (dZ C r p q) (dB C r p q)
    (dZ C r (p + r) (q - r + 1)) (dB C r (p + r) (q - r + 1)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [memZ] at hx ⊢
    exact ⟨hx.1, Fc C hx.2 (by push_cast; omega)⟩
  · intro x hx
    rw [memZ] at hx
    refine ZprevB C _ _ _ _ (degc C (C.d_deg _ _ hx.1.1) (by ring))
      (Fc C hx.2 (by push_cast; omega)) ?_
    rw [C.d_sq]; exact zero_mem _
  · intro x hx hd
    rw [memZ] at hx
    rcases r with _ | r
    · rw [memB0] at hd
      refine ⟨x, ⟨hx.1, Fc C hd.2 (by push_cast; omega)⟩, ?_⟩
      rw [sub_self]; exact zero_mem _
    · rw [memBs] at hd
      obtain ⟨y, z, h1, h2, h3, h4, h5, h6, h7⟩ := hd
      have hy := degc C h1 (n := p + ((r + 1 : ℕ) : ℤ) + (q - ((r + 1 : ℕ) : ℤ) + 1)) (by ring)
      refine ⟨x - y, ?_, ?_⟩
      · rw [memZ]
        refine ⟨⟨sub_mem hx.1.1 hy, sub_mem hx.1.2 (Fc C h2 (by push_cast; omega))⟩, ?_⟩
        rw [map_sub, ← h7, add_sub_cancel_left]
        exact Fc C h5 (by push_cast; omega)
      · rw [sub_sub_cancel_left]
        exact neg_mem (ZprevB C _ _ _ _ hy (Fc C h2 (by push_cast; omega)) h3)
  · intro x hx
    rw [memZ] at hx
    constructor
    · intro hB
      rw [memBs] at hB
      obtain ⟨y, z, h1, h2, h3, h4, h5, h6, rfl⟩ := hB
      refine ⟨y, ⟨⟨degc C h1 (by ring), Fc C h2 (by omega)⟩, h3⟩, ?_⟩
      rw [sub_add_cancel_left]
      exact neg_mem (ZprevB C _ _ _ _ h4 h5 (Fc C h6 (by omega)))
    · rintro ⟨y, hy, hB⟩
      rw [memZ] at hy
      rw [memBs]
      have key : ∃ y' w, y' ∈ C.deg (p + r + (q - r + 1) - 1) ∧ y' ∈ C.F p ∧
          C.d y' ∈ C.F (p + r) ∧ w ∈ C.deg (p + r + (q - r + 1)) ∧ w ∈ C.F (p + r + 1) ∧
          C.d y' + w = C.d y - x := by
        rcases r with _ | r
        · rw [memB0] at hB
          refine ⟨0, _, zero_mem _, zero_mem _, ?_, hB.1, hB.2, ?_⟩
          · rw [map_zero]; exact zero_mem _
          · rw [map_zero, zero_add]
        · rw [memBs] at hB
          obtain ⟨y', w, h1, h2, h3, h4, h5, h6, h7⟩ := hB
          exact ⟨y', w, h1, Fc C h2 (by push_cast; omega), h3, h4, h5, h7⟩
      obtain ⟨y', w, h1, h2, h3, h4, h5, h7⟩ := key
      have hw : C.d (-w) = C.d x := by
        have := congrArg C.d h7
        rw [map_add, map_sub, C.d_sq, C.d_sq, zero_add, zero_sub] at this
        rw [map_neg, this, neg_neg]
      refine ⟨y - y', -w, sub_mem (degc C hy.1.1 (by ring)) h1,
        sub_mem (Fc C hy.1.2 (by omega)) (Fc C h2 (by omega)), ?_, neg_mem h4, neg_mem h5, ?_, ?_⟩
      · rw [map_sub]; exact sub_mem hy.2 h3
      · rw [hw]; exact Fc C hx.2 (by push_cast; omega)
      · rw [map_sub]
        have : x = C.d y - (C.d y' + w) := by rw [h7]; abel
        rw [this]; abel

theorem convergence (C : FilteredComplex) (a b : ℤ) :
    letI := C.addCommGroup
    (∀ n : ℤ, C.deg n ≤ C.F a) → C.F b = ⊥ →
        ∀ (r : ℕ) (p q : ℤ), 1 ≤ r → b ≤ p + r → p - r + 1 ≤ a →
          letI : AddCommGroup (ssE C r p q) := ssEAddCommGroup C r p q
          letI : AddCommGroup (totalH C (p + q)) := totalHAddCommGroup C (p + q)
          Nonempty (ssE C r p q ≃+
            ↥(filtH C p (p + q)) ⧸ (filtH C (p + 1) (p + q)).addSubgroupOf (filtH C p (p + q))) := by
  letI := C.addCommGroup
  intro ha hb r p q hr h1 h2
  have hz : ∀ x (n : ℤ), b ≤ n → x ∈ C.F n → x = 0 := by
    intro x n hn hx
    have := Fc C hx hn
    rwa [hb, AddSubgroup.mem_bot] at this
  refine conv (C.deg (p + q) ⊓ C.d.ker) ((C.deg (p + q - 1)).map C.d) (C.F p) (C.F (p + 1))
    (ssZ C r p q) (ssB C r p q) ?_ ?_
  · intro x
    rw [memZ]
    constructor
    · rintro ⟨⟨h3, h4⟩, h5⟩
      exact ⟨⟨h3, hz _ _ h1 h5⟩, h4⟩
    · rintro ⟨⟨h3, h4⟩, h5⟩
      refine ⟨⟨h3, h5⟩, ?_⟩
      rw [show C.d x = 0 from h4]; exact zero_mem _
  · intro x hx
    rw [memZ] at hx
    obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    push_cast at h1 h2
    rw [memBs]
    constructor
    · rintro ⟨y, z, h3, h4, h5, h6, h7, h8, rfl⟩
      refine ⟨z, ⟨h6, hz _ _ (by omega) h8⟩, h7, -y, neg_mem h3, ?_⟩
      rw [map_neg]; abel
    · rintro ⟨w, ⟨h3, h4⟩, h5, y, hy, h6⟩
      have h4' : C.d w = 0 := h4
      have e : C.d (-y) + w = x := by rw [map_neg, h6]; abel
      refine ⟨-y, w, neg_mem hy, neg_mem (Fc C (ha _ hy) (by omega)), ?_, h3, h5, ?_, e⟩
      · rw [eq_sub_of_add_eq e]
        exact sub_mem hx.1.2 (Fc C h5 (by omega))
      · rw [h4']; exact zero_mem _

theorem step (C : FilteredComplex) (r : ℕ) (p q : ℤ)
    (h : ∀ p q : ℤ, (p + q) % 2 ≠ 0 → Subsingleton (ssE C r p q)) (hpq : (p + q) % 2 = 0) :
    letI : AddCommGroup (ssE C r p q) := ssEAddCommGroup C r p q
    letI : AddCommGroup (ssE C (r + 1) p q) := ssEAddCommGroup C (r + 1) p q
    Nonempty (ssE C r p q ≃+ ssE C (r + 1) p q) := by
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + (r : ℤ) := ⟨p - r, by ring⟩
  obtain ⟨q, rfl⟩ : ∃ q', q = q' - (r : ℤ) + 1 := ⟨q + r - 1, by ring⟩
  letI i1 := ssEAddCommGroup C (r + 1) (p + r) (q - r + 1)
  letI i2 := ssEAddCommGroup C r p q
  letI i3 := ssEAddCommGroup C r (p + r) (q - r + 1)
  letI i4 := ssEAddCommGroup C r (p + r + r) (q - r + 1 - r + 1)
  haveI := h p q (by omega)
  haveI := h (p + r + r) (q - r + 1 - r + 1) (by omega)
  obtain ⟨e⟩ := collapse (dr C r p q) (dr C r (p + r) (q - r + 1))
  obtain ⟨e'⟩ := hom C r p q
  exact ⟨e.trans e'.symm⟩

theorem oddstep (C : FilteredComplex) (r : ℕ) (p q : ℤ)
    (h : Subsingleton (ssE C r p q)) : Subsingleton (ssE C (r + 1) p q) := by
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + (r : ℤ) := ⟨p - r, by ring⟩
  obtain ⟨q, rfl⟩ : ∃ q', q = q' - (r : ℤ) + 1 := ⟨q + r - 1, by ring⟩
  letI i1 := ssEAddCommGroup C (r + 1) (p + r) (q - r + 1)
  letI i2 := ssEAddCommGroup C r p q
  letI i3 := ssEAddCommGroup C r (p + r) (q - r + 1)
  letI i4 := ssEAddCommGroup C r (p + r + r) (q - r + 1 - r + 1)
  obtain ⟨e'⟩ := hom C r p q
  haveI : Subsingleton (↥(dr C r (p + r) (q - r + 1)).ker ⧸
        (dr C r p q).range.addSubgroupOf (dr C r (p + r) (q - r + 1)).ker) :=
    QuotientAddGroup.mk_surjective.subsingleton
  exact e'.toEquiv.subsingleton

theorem par (C : FilteredComplex)
    (h : ∀ p q : ℤ, (p + q) % 2 ≠ 0 → Subsingleton (ssE C 2 p q)) (r : ℕ) (hr : 2 ≤ r) :
    (∀ p q : ℤ, (p + q) % 2 ≠ 0 → Subsingleton (ssE C r p q)) ∧ ∀ p q : ℤ,
    letI : AddCommGroup (ssE C 2 p q) := ssEAddCommGroup C 2 p q
    letI : AddCommGroup (ssE C r p q) := ssEAddCommGroup C r p q
    Nonempty (ssE C 2 p q ≃+ ssE C r p q) := by
  induction r, hr using Nat.le_induction with
  | base => exact ⟨h, fun p q => ⟨@AddEquiv.refl _ (_)⟩⟩
  | succ r hr ih =>
    have h1 : ∀ p q : ℤ, (p + q) % 2 ≠ 0 → Subsingleton (ssE C (r + 1) p q) :=
      fun p q hpq => oddstep C r p q (ih.1 p q hpq)
    refine ⟨h1, fun p q => ?_⟩
    letI i1 := ssEAddCommGroup C 2 p q
    letI i2 := ssEAddCommGroup C r p q
    letI i3 := ssEAddCommGroup C (r + 1) p q
    by_cases hpq : (p + q) % 2 = 0
    · obtain ⟨e⟩ := ih.2 p q
      obtain ⟨e'⟩ := step C r p q ih.1 hpq
      exact ⟨e.trans e'⟩
    · haveI := h p q hpq
      haveI := h1 p q hpq
      exact ⟨{ toFun := fun _ => 0, invFun := fun _ => 0,
               left_inv := fun _ => Subsingleton.elim _ _,
               right_inv := fun _ => Subsingleton.elim _ _,
               map_add' := fun _ _ => Subsingleton.elim _ _ }⟩

theorem euler (r : ℕ) (V : ℤ → ℤ → Type)
        [∀ p q, AddCommGroup (V p q)]
        [∀ p q, Module ℚ (V p q)]
        [∀ p q, FiniteDimensional ℚ (V p q)]
        (d : ∀ p q, V p q →ₗ[ℚ] V (p + r) (q - r + 1))
        (S : Finset (ℤ × ℤ))
        (hS : ∀ p q, (p, q) ∉ S → Subsingleton (V p q)) :
        ∑ pq ∈ S, paritySign (pq.1 + pq.2) *
          ((Module.finrank ℚ (LinearMap.ker (d pq.1 pq.2)) : ℤ) -
           (Module.finrank ℚ (LinearMap.range (d (pq.1 - r) (pq.2 + r - 1))) : ℤ)) =
        ∑ pq ∈ S, paritySign (pq.1 + pq.2) * (Module.finrank ℚ (V pq.1 pq.2) : ℤ) := by
  let f : ℤ × ℤ → ℤ := fun pq => (Module.finrank ℚ (LinearMap.range (d pq.1 pq.2)) : ℤ)
  have f0 : ∀ pq, pq ∉ S → f pq = 0 := by
    rintro ⟨p, q⟩ h
    haveI := hS p q h
    have h1 := LinearMap.finrank_range_le (d p q)
    have h2 : Module.finrank ℚ (V p q) = 0 := Module.finrank_zero_of_subsingleton
    simp only [f]; omega
  have f1 : ∀ p q : ℤ, (p + r, q - r + 1) ∉ S → f (p, q) = 0 := by
    intro p q h
    haveI := hS _ _ h
    have h1 := Submodule.finrank_le (LinearMap.range (d p q))
    have h2 : Module.finrank ℚ (V (p + r) (q - r + 1)) = 0 := Module.finrank_zero_of_subsingleton
    simp only [f]; omega
  have key : ∑ pq ∈ S, paritySign (pq.1 + pq.2) * f (pq.1 - r, pq.2 + r - 1) =
      ∑ pq ∈ S, - (paritySign (pq.1 + pq.2) * f pq) := by
    refine Finset.sum_bij_ne_zero (fun pq _ _ => (pq.1 - r, pq.2 + r - 1)) ?_ ?_ ?_ ?_
    · intro pq _ h
      by_contra h'
      exact h (by rw [f0 _ h', mul_zero])
    · rintro ⟨a, b⟩ _ _ ⟨a', b'⟩ _ _ h
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · rintro ⟨p, q⟩ _ h
      have h' : (p + (r : ℤ), q - r + 1) ∈ S := by
        by_contra h'
        exact h (by rw [f1 p q h', mul_zero, neg_zero])
      have e : ((p + (r : ℤ) - r, q - r + 1 + r - 1) : ℤ × ℤ) = (p, q) :=
        Prod.ext (by dsimp only; ring) (by dsimp only; ring)
      refine ⟨_, h', ?_, e⟩
      dsimp only
      rw [e]
      intro h0
      apply h
      rcases mul_eq_zero.1 h0 with h0 | h0
      · unfold paritySign at h0; split_ifs at h0 <;> omega
      · rw [h0, mul_zero, neg_zero]
    · rintro ⟨p, q⟩ _ _
      dsimp only
      rw [← neg_mul]
      congr 1
      unfold paritySign
      split_ifs <;> omega
  have e1 : ∀ pq : ℤ × ℤ, (Module.finrank ℚ (V pq.1 pq.2) : ℤ) =
      f pq + Module.finrank ℚ (LinearMap.ker (d pq.1 pq.2)) := by
    intro pq
    have := LinearMap.finrank_range_add_finrank_ker (d pq.1 pq.2)
    simp only [f]; omega
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [show ∑ pq ∈ S, paritySign (pq.1 + pq.2) *
    (Module.finrank ℚ (LinearMap.range (d (pq.1 - r) (pq.2 + r - 1))) : ℤ) = _ from key]
  simp only [e1, mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

theorem conj (X : SmallGroupoid) (x y : X.Obj) (f : X.Hom x y) :
    letI : Group (X.Hom x x) := autGroup X x
    letI : Group (X.Hom y y) := autGroup X y
    Nonempty (X.Hom x x ≃* X.Hom y y) := by
  letI : Group (X.Hom x x) := autGroup X x
  letI : Group (X.Hom y y) := autGroup X y
  refine ⟨{ toFun := fun g => X.comp f (X.comp g (X.inv f))
            invFun := fun g => X.comp (X.inv f) (X.comp g f)
            left_inv := ?_, right_inv := ?_, map_mul' := ?_ }⟩
  · intro g
    simp only [← X.comp_assoc, X.inv_comp, X.comp_id]
    rw [X.comp_assoc, X.inv_comp, X.id_comp]
  · intro g
    simp only [← X.comp_assoc, X.comp_inv, X.comp_id]
    rw [X.comp_assoc, X.comp_inv, X.id_comp]
  · intro g h
    change X.comp f (X.comp (X.comp g h) (X.inv f)) =
      X.comp (X.comp f (X.comp g (X.inv f))) (X.comp f (X.comp h (X.inv f)))
    simp only [← X.comp_assoc]
    rw [X.comp_assoc (X.inv f) f, X.inv_comp, X.id_comp]

end OMA_Helpers

open OMA.S_mo_275680 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_275680.main := by
  refine ⟨⟨conj, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro X α K hK
    refine ⟨Quotient.lift (fun x => @K (X.Hom x x) (autGroup X x)) ?_, fun x => rfl, ?_⟩
    · rintro x y ⟨f⟩
      exact @hK _ _ (autGroup X x) (autGroup X y) (conj X x y f)
    · intro s hs
      funext z
      induction z using Quotient.inductionOn with
      | h x => exact hs x
  · intro G M _ _
    refine ⟨fun x y => ⟨fun ⟨g⟩ => ⟨g.1, g.2⟩, fun ⟨g, h⟩ => ⟨⟨g, h⟩⟩⟩, fun x => ?_⟩
    letI : Group ((actionGroupoid G M).Hom x x) := autGroup (actionGroupoid G M) x
    exact ⟨{ toFun := fun g => ⟨g.1, g.2⟩, invFun := fun g => ⟨g.1, g.2⟩,
             left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }⟩
  · intro C
    letI := C.addCommGroup
    refine ⟨B_le_Z C, ⟨dr C, ?_, hom C⟩, convergence C⟩
    intro r p q x
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine (mk_zero _ _ ⟨C.d (C.d x), _⟩).2 ?_
    change C.d (C.d x) ∈ _
    rw [C.d_sq]
    exact zero_mem _
  · intro C h r hr
    exact (par C h r hr).2
  · intro r V _ _ _ d S hS _
    exact euler r V d S hS
