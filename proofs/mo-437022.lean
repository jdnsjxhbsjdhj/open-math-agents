import OMAStatements.S_mo_437022
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_437022
universe u v
variable {H : Type v} [Order.Frame H]

def g {T : ℕ → Type u} (f : ∀ n, T n ≃ T (n + 1)) : ∀ n, T 0 ≃ T n
  | 0 => Equiv.refl _
  | n + 1 => (g f n).trans (f n)

theorem gQ {T : ℕ → Type u} {E : ∀ n, T n → T (n + 1) → H} {Q : ∀ n, T n → T n → H}
    {f : ∀ n, T n ≃ T (n + 1)} (h : Shift E Q f) (n : ℕ) (x y : T 0) :
    Q n (g f n x) (g f n y) = Q 0 x y := by
  induction n with
  | zero => rfl
  | succ n ih => exact (h.1 n _ _).trans ih

theorem gE {T : ℕ → Type u} {E : ∀ n, T n → T (n + 1) → H} {Q : ∀ n, T n → T n → H}
    {f : ∀ n, T n ≃ T (n + 1)} (h : Shift E Q f) (n : ℕ) (x y : T 0) :
    E n (g f n x) (g f (n + 1) y) = E 0 x (f 0 y) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (h.2 n _ _).trans ih

theorem gcast {T : ℕ → Type u} (f : ∀ n, T n ≃ T (n + 1)) {a b : ℕ} (h : a = b) (x : T 0) :
    cast (congrArg T h) (g f a x) = g f b x := by
  subst h; rfl

theorem gcons {T : ℕ → Type u} (f : ∀ n, T n ≃ T (n + 1)) {s : ℕ → ℕ} {n : ℕ} (x : T 0)
    (w : ℕ → T 0) :
    cons (T := T) (s := s) (g f n x) (fun k => g f (s k) (w k)) =
      fun k => g f (scons n s k) (cons0 x w k) := by
  funext k; cases k <;> rfl

theorem gval {T : ℕ → Type u} {E : ∀ n, T n → T (n + 1) → H} {Q : ∀ n, T n → T n → H}
    {f : ∀ n, T n ≃ T (n + 1)} (h : Shift E Q f) {s : ℕ → ℕ} (p : F s) (w : ℕ → T 0) :
    tval E Q p (fun k => g f (s k) (w k)) = val (fun x y => E 0 x (f 0 y)) (Q 0) p w := by
  induction p generalizing w with
  | mem i j hh => simp only [tval, val]; rw [gcast f hh, gE h]
  | eq i j hh => simp only [tval, val]; rw [gcast f hh, gQ h]
  | bot => rfl
  | and p q hp hq => simp only [tval, val, hp, hq]
  | or p q hp hq => simp only [tval, val, hp, hq]
  | imp p q hp hq => simp only [tval, val, hp, hq]
  | all n p ih =>
    simp only [tval, val]
    refine (Equiv.iInf_congr (g f n) fun x => ?_).symm
    rw [gcons, ih]
  | ex n p ih =>
    simp only [tval, val]
    refine (Equiv.iSup_congr (g f n) fun x => ?_).symm
    rw [gcons, ih]

theorem part1 {T : ℕ → Type u} {E : ∀ n, T n → T (n + 1) → H} {Q : ∀ n, T n → T n → H}
    {f : ∀ n, T n ≃ T (n + 1)} (t : Typed E Q) (h : Shift E Q f) :
    NF (fun x y => E 0 x (f 0 y)) (Q 0) where
  inh := t.inh 0
  eq := t.eq 0
  cong x x' y y' := by
    have := t.cong 0 x x' (f 0 y) (f 0 y')
    rwa [h.1] at this
  ext x y := by
    have := t.ext 0 (f 0 x) (f 0 y)
    rwa [h.1] at this
  comp n s p w := by
    rw [← t.comp n s p (fun k => g f (s k) (w k))]
    refine Equiv.iSup_congr (g f (n + 1)) fun y => ?_
    refine (Equiv.iInf_congr (g f n) fun x => ?_).symm
    rw [gcons, gval h, gE h]

theorem cval {M : Type u} (E Q : M → M → H) {s : ℕ → ℕ} (p : F s) (w : ℕ → M) :
    tval (T := fun _ => M) (fun _ => E) (fun _ => Q) p w = val E Q p w := by
  have hc : ∀ (s : ℕ → ℕ) (n : ℕ) (x : M) (w : ℕ → M),
      cons (T := fun _ => M) (s := s) (n := n) x w = cons0 x w := by
    intro s n x w; funext k; cases k <;> rfl
  induction p generalizing w with
  | mem i j hh => rfl
  | eq i j hh => rfl
  | bot => rfl
  | and p q hp hq => simp only [tval, val, hp, hq]
  | or p q hp hq => simp only [tval, val, hp, hq]
  | imp p q hp hq => simp only [tval, val, hp, hq]
  | all n p ih => simp only [tval, val, hc, ih]
  | ex n p ih => simp only [tval, val, hc, ih]

theorem part2 {M : Type u} {E Q : M → M → H} (t : NF E Q) :
    Typed (T := fun _ => M) (fun _ => E) (fun _ => Q) ∧
      Shift (T := fun _ => M) (fun _ => E) (fun _ => Q) (fun _ => Equiv.refl M) := by
  refine ⟨⟨fun _ => t.inh, fun _ => t.eq, fun _ => t.cong, fun _ => t.ext, ?_⟩,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  intro n s p w
  rw [← t.comp n s p w]
  refine iSup_congr fun y => iInf_congr fun x => ?_
  rw [cval]
  congr 2

def iffF {s : ℕ → ℕ} (p q : F s) : F s := .and (.imp p q) (.imp q p)

/-- no z is a pair (x, x) in e; x is variable 0, e is variable 1 -/
def russell : F (scons 0 (fun _ => 3)) :=
  .imp (.ex 2 (.and
    (.all 1 (iffF (.mem 0 1 rfl)
      (.or (.all 0 (iffF (.mem 0 1 rfl) (.or (.eq 0 3 rfl) (.eq 0 3 rfl))))
        (.all 0 (iffF (.mem 0 1 rfl) (.or (.eq 0 3 rfl) (.eq 0 3 rfl)))))))
    (.mem 0 2 rfl))) .bot

theorem russell_val {M : Type u} (E Q : M → M → H) (x e : M) :
    val E Q russell (cons0 x fun _ => e) = ((⨆ z, isPair E Q z x x ⊓ E z e) ⇨ ⊥) := rfl

theorem alg (P R : H) : eqv P R ⊓ eqv R (P ⇨ ⊥) ≤ ⊥ := by
  unfold eqv
  set c := (P ⇨ R) ⊓ (R ⇨ P) ⊓ ((R ⇨ P ⇨ ⊥) ⊓ ((P ⇨ ⊥) ⇨ R)) with hc
  have h1 : c ⊓ P ≤ R := le_himp_iff.1 (inf_le_left.trans inf_le_left)
  have h3 : c ⊓ R ≤ P ⇨ ⊥ := le_himp_iff.1 (inf_le_right.trans inf_le_left)
  have h4 : c ⊓ (P ⇨ ⊥) ≤ R := le_himp_iff.1 (inf_le_right.trans inf_le_right)
  have h2 : c ⊓ R ≤ P := le_himp_iff.1 (inf_le_left.trans inf_le_right)
  have h5 : c ⊓ R ≤ ⊥ := (le_inf h3 h2).trans himp_inf_le
  have h6 : c ≤ P ⇨ ⊥ := le_himp_iff.2 ((le_inf inf_le_left h1).trans h5)
  exact (le_inf le_rfl ((le_inf le_rfl h6).trans h4)).trans h5

theorem part4 {M : Type u} {E Q : M → M → H} (t : NF E Q) (e : M) :
    ⨅ x, ⨅ y, eqv (⨆ z, isPair E Q z x y ⊓ E z e) (E x y) = ⊥ := by
  rw [eq_bot_iff]
  have h := t.comp 0 (fun _ => 3) russell (fun _ => e)
  simp only [russell_val] at h
  refine (le_inf le_rfl (le_top.trans h.ge)).trans ?_
  rw [inf_iSup_eq]
  refine iSup_le fun r => ?_
  exact (inf_le_inf ((iInf_le _ r).trans (iInf_le _ r)) (iInf_le _ r)).trans (alg _ _)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_437022.main := by
  intro H _
  refine ⟨fun T E Q f t h => OMA_Helpers.part1 t h, fun M E Q t => OMA_Helpers.part2 t,
    ⟨?_, ?_⟩, fun M E Q t e => OMA_Helpers.part4 t e⟩
  · rintro ⟨M, E, Q, t⟩
    exact ⟨_, _, _, _, OMA_Helpers.part2 t⟩
  · rintro ⟨T, E, Q, f, t, h⟩
    exact ⟨_, _, _, OMA_Helpers.part1 t h⟩
