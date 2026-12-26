import OMAStatements.S_mo_332455
import Mathlib

open OMA.S_mo_332455

private abbrev mkL.{u} {S : Submonoid ℕ} {A : Type u} [AddCommGroup A] (p : A × S) : LocGrp S A :=
  Quotient.mk (locSetoid S A) p

private theorem hsmul_mk.{u} (S : Submonoid ℕ) (A : Type u) [AddCommGroup A] (n : ℕ) (a : A) (s : S) :
    n • mkL (S := S) (a, s) = mkL (S := S) (n • a, s) := by
  induction n with
  | zero =>
    apply Quotient.sound; exact ⟨1, by simp⟩
  | succ k ih =>
    rw [succ_nsmul, ih]
    change mkL (S := S) (s.1 • (k • a) + s.1 • a, ⟨s.1 * s.1, S.mul_mem s.2 s.2⟩) = _
    apply Quotient.sound; refine ⟨1, ?_⟩
    change 1 • _ = 0
    dsimp only
    simp only [one_smul, succ_nsmul, smul_add, ← mul_smul, sub_eq_zero]
    congr 1; congr 1; ring

private theorem hmk_eq.{u} (S : Submonoid ℕ) (A : Type u) [AddCommGroup A] (a : A) (s : S) :
    mkL (S := S) (s.1 • a, s) = locMap S A a := by
  apply Quotient.sound; exact ⟨1, by simp⟩

private theorem hmk_cancel.{u} (S : Submonoid ℕ) (A : Type u) [AddCommGroup A] (a : A) (s t : S) :
    mkL (S := S) (t.1 • a, ⟨t.1 * s.1, S.mul_mem t.2 s.2⟩) = mkL (S := S) (a, s) := by
  apply Quotient.sound; refine ⟨1, ?_⟩
  change 1 • _ = 0
  dsimp only; simp only [one_smul, ← mul_smul, sub_eq_zero]
  congr 1; ring

private theorem hloc_is_local.{u} (S : Submonoid ℕ) (A : Type u) [AddCommGroup A] :
    IsSLocal S (LocGrp S A) := fun s hs => by
  constructor
  · intro x y hxy
    induction x using Quotient.inductionOn with | h p =>
    induction y using Quotient.inductionOn with | h q =>
    change s • mkL (S := S) p = s • mkL (S := S) q at hxy
    rw [hsmul_mk, hsmul_mk] at hxy
    rcases Quotient.exact hxy with ⟨t, ht⟩
    apply Quotient.sound
    refine ⟨⟨t.1 * s, S.mul_mem t.2 hs⟩, ?_⟩
    dsimp only at ht ⊢
    calc (t.1 * s) • (q.2.1 • p.1 - p.2.1 • q.1)
        = t.1 • (q.2.1 • (s • p.1) - p.2.1 • (s • q.1)) := by
          simp only [smul_sub, ← mul_smul]
          congr 1
          · congr 1; ring
          · congr 1; ring
      _ = 0 := ht
  · intro x
    induction x using Quotient.inductionOn with | h p =>
    refine ⟨mkL (S := S) (p.1, ⟨s * p.2.1, S.mul_mem hs p.2.2⟩), ?_⟩
    change s • mkL (S := S) (p.1, ⟨s * p.2.1, _⟩) = mkL (S := S) p
    rw [hsmul_mk]
    exact hmk_cancel S A p.1 p.2 ⟨s, hs⟩

private theorem hlift_uniq.{u, v} (S : Submonoid ℕ) (A : Type u) (Z : Type v)
    [AddCommGroup A] [AddCommGroup Z] (hZ : IsSLocal S Z) (f : A →+ Z) :
    ∃! g : LocGrp S A →+ Z, g.comp (locMap S A) = f := by
  let divZ (s : S) (z : Z) : Z := Classical.choose ((hZ s.1 s.2).2 z)
  have hdivZ : ∀ (s : S) (z : Z), s.1 • divZ s z = z :=
    fun s z => Classical.choose_spec ((hZ s.1 s.2).2 z)
  have hdivZ_inj : ∀ (s : S) (z₁ z₂ : Z), s.1 • z₁ = s.1 • z₂ → z₁ = z₂ :=
    fun s _ _ h => (hZ s.1 s.2).1 h
  let gFun : LocGrp S A → Z := Quotient.lift (fun p => divZ p.2 (f p.1)) (by
    rintro p q ⟨t, ht⟩
    have hft : t.1 • (q.2.1 • f p.1 - p.2.1 • f q.1) = 0 := by
      rw [← map_nsmul, ← map_nsmul, ← map_sub, ← map_nsmul, ht, map_zero]
    have hteq : q.2.1 • f p.1 = p.2.1 • f q.1 :=
      sub_eq_zero.mp (hdivZ_inj t _ _ (by rw [hft, smul_zero]))
    apply hdivZ_inj ⟨p.2.1 * q.2.1, S.mul_mem p.2.2 q.2.2⟩
    dsimp only
    calc (p.2.1 * q.2.1) • divZ p.2 (f p.1)
        = q.2.1 • (p.2.1 • divZ p.2 (f p.1)) := by rw [mul_comm, mul_smul]
      _ = q.2.1 • f p.1 := by rw [hdivZ]
      _ = p.2.1 • f q.1 := hteq
      _ = p.2.1 • (q.2.1 • divZ q.2 (f q.1)) := by rw [hdivZ]
      _ = (p.2.1 * q.2.1) • divZ q.2 (f q.1) := by rw [mul_smul])
  let g : LocGrp S A →+ Z :=
    { toFun := gFun
      map_zero' := by
        apply hdivZ_inj 1
        have h1 := hdivZ (1 : S) (f 0)
        change (1 : S).1 • divZ 1 (f 0) = (1 : S).1 • 0
        rw [h1, map_zero, smul_zero]
      map_add' := fun x y => by
        induction x using Quotient.inductionOn with | h p =>
        induction y using Quotient.inductionOn with | h q =>
        apply hdivZ_inj ⟨p.2.1 * q.2.1, S.mul_mem p.2.2 q.2.2⟩
        let pq : S := ⟨p.2.1 * q.2.1, S.mul_mem p.2.2 q.2.2⟩
        change pq.1 • divZ pq (f (q.2.1 • p.1 + p.2.1 • q.1)) =
          pq.1 • (divZ p.2 (f p.1) + divZ q.2 (f q.1))
        rw [hdivZ pq _, map_add, map_nsmul, map_nsmul, smul_add]
        dsimp only [pq]
        rw [show (p.2.1 * q.2.1) • divZ p.2 (f p.1) = q.2.1 • (p.2.1 • divZ p.2 (f p.1)) by
          rw [mul_comm, mul_smul], hdivZ p.2 _]
        rw [show (p.2.1 * q.2.1) • divZ q.2 (f q.1) = p.2.1 • (q.2.1 • divZ q.2 (f q.1)) by
          rw [mul_smul], hdivZ q.2 _] }
  refine ⟨g, ?_, ?_⟩
  · ext a
    change divZ 1 (f a) = f a
    have := hdivZ 1 (f a); simpa using this
  · intro g' hg'
    ext x
    induction x using Quotient.inductionOn with | h p =>
    apply hdivZ_inj p.2
    change p.2.1 • g' (mkL (S := S) p) = p.2.1 • g (mkL (S := S) p)
    rw [← map_nsmul, ← map_nsmul, hsmul_mk, hmk_eq S A p.1 p.2]
    have h1 : g' (locMap S A p.1) = f p.1 := DFunLike.congr_fun hg' p.1
    have h2 : g (locMap S A p.1) = f p.1 := by
      change divZ 1 (f p.1) = f p.1; have := hdivZ 1 (f p.1); simpa using this
    rw [h1, h2]

theorem OMA.solution : type_of% @OMA.S_mo_332455.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S A _
    have hloc := hloc_is_local S A
    refine ⟨hloc, fun Z _ hZ f => hlift_uniq S A Z hZ f, ?_, ?_⟩
    · constructor
      · intro hA
        constructor
        · intro a b hab
          rcases Quotient.exact hab with ⟨t, ht⟩
          dsimp only at ht
          change t.1 • (1 • a - 1 • b) = 0 at ht
          rw [one_smul, one_smul] at ht
          exact sub_eq_zero.mp ((hA t.1 t.2).1 (by dsimp only; rw [ht, smul_zero]))
        · intro x
          induction x using Quotient.inductionOn with | h p =>
          rcases (hA p.2.1 p.2.2).2 p.1 with ⟨a, ha⟩
          dsimp only at ha
          exact ⟨a, (hmk_eq S A a p.2).symm.trans (by rw [ha])⟩
      · intro hbij s hs
        constructor
        · intro a b hab
          dsimp only at hab
          have h : s • locMap S A a = s • locMap S A b := by rw [← map_nsmul, ← map_nsmul, hab]
          exact hbij.1 ((hloc s hs).1 h)
        · intro b
          rcases (hloc s hs).2 (locMap S A b) with ⟨x, hx⟩
          dsimp only at hx
          rcases hbij.2 x with ⟨a, rfl⟩
          exact ⟨a, hbij.1 (by dsimp only; rw [map_nsmul, hx])⟩
    · have hbij : Function.Bijective (locMap S (LocGrp S A)) := by
        constructor
        · intro x y hxy
          rcases Quotient.exact hxy with ⟨t, ht⟩
          dsimp only at ht
          change t.1 • (1 • x - 1 • y) = 0 at ht
          rw [one_smul, one_smul] at ht
          exact sub_eq_zero.mp ((hloc t.1 t.2).1 (by dsimp only; rw [ht, smul_zero]))
        · intro x
          induction x using Quotient.inductionOn with | h p =>
          rcases (hloc p.2.1 p.2.2).2 p.1 with ⟨a, ha⟩
          dsimp only at ha
          exact ⟨a, (hmk_eq S (LocGrp S A) a p.2).symm.trans (by rw [ha])⟩
      exact ⟨(AddEquiv.ofBijective (locMap S (LocGrp S A)) hbij).symm⟩
  · intro S A B _ _ f
    exact hlift_uniq S A (LocGrp S B) (hloc_is_local S B) ((locMap S B).comp f)
  · intro S A B _ _ htor hloc f
    ext a
    rcases htor a with ⟨s, hs, hsa⟩
    have h0 : s • f a = 0 := by rw [← map_nsmul, hsa, map_zero]
    exact (hloc s hs).1 (by dsimp only; rw [h0, AddMonoidHom.zero_apply, smul_zero])
  · have hQ_loc : IsSLocal posSubmonoid ℚ := fun s hs => by
      have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
      constructor
      · intro a b hab
        dsimp only at hab
        rw [nsmul_eq_mul, nsmul_eq_mul] at hab
        exact mul_left_cancel₀ hs0 hab
      · intro q
        refine ⟨q / s, ?_⟩
        dsimp only
        rw [nsmul_eq_mul, mul_div_cancel₀ _ hs0]
    rcases hlift_uniq posSubmonoid ℤ ℚ hQ_loc (Int.castAddHom ℚ) with ⟨g, hg, _⟩
    have hgbij : Function.Bijective g := by
      constructor
      · intro x y hxy
        induction x using Quotient.inductionOn with | h p =>
        induction y using Quotient.inductionOn with | h q =>
        have hp : p.2.1 • g (mkL (S := posSubmonoid) p) = (p.1 : ℚ) := by
          rw [← map_nsmul, hsmul_mk, hmk_eq]; exact DFunLike.congr_fun hg p.1
        have hq : q.2.1 • g (mkL (S := posSubmonoid) q) = (q.1 : ℚ) := by
          rw [← map_nsmul, hsmul_mk, hmk_eq]; exact DFunLike.congr_fun hg q.1
        have hxy' : g (mkL (S := posSubmonoid) p) = g (mkL (S := posSubmonoid) q) := hxy
        have hcross : ((q.2.1 • p.1 - p.2.1 • q.1 : ℤ) : ℚ) = 0 := by
          push_cast [nsmul_eq_mul]
          rw [← hp, ← hq, hxy', nsmul_eq_mul, nsmul_eq_mul]
          ring
        have hzero : q.2.1 • p.1 - p.2.1 • q.1 = 0 := by exact_mod_cast hcross
        apply Quotient.sound; exact ⟨1, by change (1 : ℕ) • _ = 0; rw [one_smul, hzero]⟩
      · intro q
        have hden : q.den ∈ posSubmonoid := q.pos
        refine ⟨mkL (S := posSubmonoid) (q.num, ⟨q.den, hden⟩), ?_⟩
        have h := DFunLike.congr_fun hg q.num
        have hm : q.den • g (mkL (S := posSubmonoid) (q.num, ⟨q.den, hden⟩)) = (q.num : ℚ) := by
          rw [← map_nsmul, hsmul_mk]
          have heq := hmk_eq posSubmonoid ℤ q.num ⟨q.den, hden⟩
          rw [heq]; exact h
        rw [nsmul_eq_mul] at hm
        have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
        calc g (mkL (S := posSubmonoid) (q.num, ⟨q.den, hden⟩))
            = (q.den : ℚ)⁻¹ * ((q.den : ℚ) * g _) := by field_simp
          _ = (q.den : ℚ)⁻¹ * (q.num : ℚ) := by rw [hm]
          _ = (q.num : ℚ) / (q.den : ℚ) := by ring
          _ = q := Rat.num_div_den q
    exact ⟨AddEquiv.ofBijective g hgbij⟩
