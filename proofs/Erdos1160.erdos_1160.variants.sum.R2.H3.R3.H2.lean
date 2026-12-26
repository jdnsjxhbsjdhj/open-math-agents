import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H3_R3

/-! Counting marked central extensions by triangular cocycles. -/

open Filter CategoryTheory
open OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H3_R3

namespace MarkedForms

open Subgroup in
lemma generators (K : Type) [Group K] [Finite K] (n : ℕ) (h : Nat.card K ≤ 2^n) :
    ∃ s : Finset K, s.card ≤ n ∧ closure (s : Set K) = ⊤ := by
  classical
  suffices ∀ m : ℕ, ∀ s : Finset K, s.card + m = n →
      2^s.card ≤ Nat.card (closure (s : Set K)) →
      ∃ t : Finset K, t.card ≤ n ∧ closure (t : Set K) = ⊤ by
    exact this n ∅ (by simp) (by simp)
  intro m
  induction m with
  | zero =>
    intro s hs hc
    simp at hs
    exact ⟨s, hs.le, eq_top_of_card_eq _ (le_antisymm (card_le_card_group _)
      (h.trans (hs ▸ hc)))⟩
  | succ m ih =>
    intro s hs hc
    by_cases ht : closure (s : Set K) = ⊤
    · exact ⟨s, by omega, ht⟩
    obtain ⟨x, hx⟩ : ∃ x : K, x ∉ closure (s : Set K) := by
      by_contra! hn
      exact ht (top_unique fun x _ => hn x)
    have he := Finset.card_insert_of_notMem (show x ∉ s from fun hx' => hx (subset_closure hx'))
    apply ih (insert x s) (by omega)
    have hl : closure (s : Set K) ≤ closure (↑(insert x s : Finset K) : Set K) :=
      closure_mono (by simp)
    have hlt : Nat.card (closure (s : Set K)) <
        Nat.card (closure (↑(insert x s : Finset K) : Set K)) := by
      by_contra! hn
      apply hx
      rw [eq_of_le_of_card_ge hl hn]
      exact subset_closure (by simp)
    rw [he, pow_succ]
    obtain ⟨a, ha⟩ := card_dvd_of_le hl
    rw [ha] at hlt ⊢
    exact Nat.mul_le_mul hc (by by_contra! hn; interval_cases a <;> simp at hlt)

abbrev C := Fin 2 → ZMod 2
abbrev V (d : ℕ) := Multiplicative (Fin d → ZMod 2)
abbrev I (d : ℕ) := Σ i : Fin d, Fin i.val
abbrev Form (d : ℕ) := I d → C

variable {d : ℕ} {G : Type} [Group G] (f : G →* V d)

def B (A : Form d) (x y : G) : C :=
  fun k => ∑ i : Fin d, ∑ j : Fin i.val,
    (f x).toAdd i * (f y).toAdd (Fin.castLT j (lt_trans j.isLt i.isLt)) * A ⟨i,j⟩ k

@[simp] lemma B_one (A : Form d) (x : G) : B f A 1 x = 0 := by
  ext k
  simp [B]

@[simp] lemma B_one' (A : Form d) (x : G) : B f A x 1 = 0 := by
  ext k
  simp [B]

lemma B_mul (A : Form d) (x y z : G) :
    B f A (x*y) z = B f A x z + B f A y z := by
  ext k
  simp [B, add_mul, Finset.sum_add_distrib]

lemma B_mul' (A : Form d) (x y z : G) :
    B f A x (y*z) = B f A x y + B f A x z := by
  ext k
  simp [B, mul_add, add_mul, Finset.sum_add_distrib]

structure E (f : G →* V d) (A : Form d) where
  base : G
  coord : C

lemma E.ext {A : Form d} {x y : E f A} (h : x.base = y.base) (g : x.coord = y.coord) : x = y := by
  cases x
  cases y
  simp_all

instance (A : Form d) : Mul (E f A) :=
  ⟨fun x y => ⟨x.base*y.base, x.coord+y.coord+B f A x.base y.base⟩⟩

instance (A : Form d) : One (E f A) := ⟨⟨1, 0⟩⟩
instance (A : Form d) : Inv (E f A) :=
  ⟨fun x => ⟨x.base⁻¹, -x.coord-B f A x.base⁻¹ x.base⟩⟩

instance (A : Form d) : Group (E f A) := by
  apply Group.ofLeftAxioms
  · rintro ⟨x,a⟩ ⟨y,b⟩ ⟨z,c⟩
    apply E.ext
    · exact mul_assoc x y z
    · change a+b+B f A x y+c+B f A (x*y) z = a+(b+c+B f A y z)+B f A x (y*z)
      rw [B_mul, B_mul']
      abel
  · rintro ⟨x,a⟩
    apply E.ext
    · exact one_mul x
    · change 0+a+B f A 1 x = a
      simp
  · rintro ⟨x,a⟩
    apply E.ext
    · exact inv_mul_cancel x
    · change -a-B f A x⁻¹ x+a+B f A x⁻¹ x = 0
      abel

def prodEquiv (A : Form d) : E f A ≃ G × C where
  toFun x := (x.base,x.coord)
  invFun x := ⟨x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite G] (A : Form d) : Finite (E f A) :=
  Finite.of_equiv _ (prodEquiv f A).symm

def p (A : Form d) : E f A →* G where
  toFun := E.base
  map_one' := rfl
  map_mul' _ _ := rfl

lemma recover (hf : Function.Surjective f) (A T : Form d)
    (h : ∀ x y, B f A x y - B f T x y = B f A y x - B f T y x) : A = T := by
  funext ⟨i,j⟩ k
  let l : Fin d := Fin.castLT j (lt_trans j.isLt i.isLt)
  obtain ⟨x,hx⟩ := hf (Multiplicative.ofAdd (fun a => if a = i then 1 else 0))
  obtain ⟨y,hy⟩ := hf (Multiplicative.ofAdd (fun a => if a = l then 1 else 0))
  have eval (U : Form d) : B f U x y k = U ⟨i,j⟩ k := by
    have he (b : Fin i.val) :
        Fin.castLT b (lt_trans b.isLt i.isLt) = l ↔ b = j := by simp [l, Fin.ext_iff]
    unfold B
    rw [Finset.sum_eq_single i]
    · simp [hx, hy, he, ite_mul]
    · intro a _ ha; simp [hx, ha]
    · simp
  have rev (U : Form d) : B f U y x k = 0 := by
    have he (b : Fin l.val) :
        Fin.castLT b (lt_trans b.isLt l.isLt) ≠ i :=
      ne_of_lt (show b.val < i.val from lt_trans b.isLt j.isLt)
    unfold B
    rw [Finset.sum_eq_single l]
    · simp [hx, hy, he]
    · intro a _ ha; simp [hy, ha]
    · simp
  have hh := congrFun (h x y) k
  simpa [eval, rev, sub_eq_zero] using hh

def rel : Setoid (Form d) where
  r A T := ∃ e : E f A ≃* E f T, ∀ x, (e x).base = x.base
  iseqv := by
    constructor
    · exact fun A => ⟨MulEquiv.refl _, fun _ => rfl⟩
    · rintro A T ⟨e,h⟩
      exact ⟨e.symm, fun x => by simpa using (h (e.symm x)).symm⟩
    · rintro A T U ⟨e,h⟩ ⟨u,g⟩
      exact ⟨e.trans u, fun x => (g (e x)).trans (h x)⟩

lemma rigid (hf : Function.Surjective f) {R A T : Form d}
    (e : E f R ≃* E f A) (u : E f R ≃* E f T)
    (he : ∀ x, (e x).base = x.base) (hu : ∀ x, (u x).base = x.base)
    (s : Finset (f.comp (p f R)).ker)
    (hs : Subgroup.closure (s : Set (f.comp (p f R)).ker) = ⊤)
    (h : ∀ x ∈ s, (e x.val).coord = (u x.val).coord) : A = T := by
  let q := f.comp (p f R)
  let D (x : E f R) := (e x).coord - (u x).coord
  have mul (x y : E f R) : D (x*y) = D x + D y +
      (B f A x.base y.base - B f T x.base y.base) := by
    unfold D
    rw [map_mul, map_mul]
    change (e x).coord + (e y).coord + B f A (e x).base (e y).base -
      ((u x).coord + (u y).coord + B f T (u x).base (u y).base) = _
    rw [he, he, hu, hu]
    abel
  have left (x : q.ker) (y : E f R) : D (x.val*y) = D x.val + D y := by
    have hx : f x.val.base = 1 := x.property
    rw [mul]
    ext k
    simp [B, hx]
  let m : q.ker →* Multiplicative C :=
    { toFun := fun x => Multiplicative.ofAdd (D x.val)
      map_one' := by
        change Multiplicative.ofAdd (D 1) = 1
        unfold D
        rw [map_one, map_one]
        change Multiplicative.ofAdd ((0 : C) - 0) = 1
        simp
      map_mul' := fun x y => congrArg Multiplicative.ofAdd (left x y.val) }
  have hm : m = 1 := by
    apply MonoidHom.eq_of_eqOn_dense hs
    intro x hx
    change Multiplicative.ofAdd (D x.val) = Multiplicative.ofAdd 0
    exact congrArg Multiplicative.ofAdd (sub_eq_zero.mpr (h x hx))
  have swap (x y : E f R) : D (x*y) = D (y*x) := by
    let z : q.ker := ⟨x*y*(y*x)⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, mul_comm (q x)]
      simp⟩
    have hz : D z.val = 0 := congrArg Multiplicative.toAdd (DFunLike.congr_fun hm z)
    have eq := left z (y*x)
    rw [hz, zero_add] at eq
    simpa only [z, inv_mul_cancel_right] using eq
  apply recover f hf
  intro x y
  have hh := swap ⟨x,0⟩ ⟨y,0⟩
  rw [mul, mul, add_comm (D ⟨y,0⟩) (D ⟨x,0⟩)] at hh
  exact add_left_cancel hh

lemma cardC : Nat.card C = 4 := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]
  rfl

lemma size [Finite G] (n : ℕ) (hg : Nat.card G = 2^n) (A : Form d) :
    Nat.card (E f A) = 2^(n+2) := by
  rw [Nat.card_congr (prodEquiv f A), Nat.card_prod, hg, cardC, pow_add]
  rfl

lemma bound [Finite G] (hf : Function.Surjective f) (n : ℕ) (hg : Nat.card G = 2^n) :
    Nat.card (Form d) ≤ Nat.card (Quotient (rel f)) * 4^(n+2) := by
  classical
  apply count_fibers (Quotient.mk (rel f))
  intro R
  let L := {x // Quotient.mk (rel f) x = Quotient.mk (rel f) R}
  have iso (x : L) : ∃ e : E f R ≃* E f x.val, ∀ y, (e y).base = y.base :=
    Quotient.exact x.property.symm
  choose e he using iso
  obtain ⟨s,hc,hs⟩ := generators (f.comp (p f R)).ker (n+2)
    ((Subgroup.card_le_card_group _).trans (size f n hg R).le)
  let code (x : L) (y : ↥s) := (e x y.val.val).coord
  have inj : Function.Injective code := by
    intro x y h
    exact Subtype.ext (rigid f hf (e x) (e y) (he x) (he y) s hs
      (fun z hz => congrFun h ⟨z,hz⟩))
  refine (Nat.card_le_card_of_injective code inj).trans ?_
  rw [Nat.card_fun, cardC, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Nat.pow_le_pow_right (by decide) hc

lemma enough [Finite G] (hf : Function.Surjective f) (n : ℕ) (hn : 200 ≤ n)
    (hd : d = 3*n / 5) (hg : Nat.card G = 2^n) :
    2^(n^2 / 3) ≤ Nat.card (Quotient (rel f)) := by
  apply le_of_mul_le_mul_right _ (show 0 < 4^(n+2) by positivity)
  refine le_trans ?_ (bound f hf n hg)
  have hi : Nat.card (I d) = d*(d-1)/2 := by
    rw [Nat.card_sigma]
    simp only [Nat.card_fin]
    exact (Fin.sum_univ_eq_sum_range (fun i => i) d).trans (Finset.sum_range_id d)
  rw [Nat.card_fun, cardC, hi, show 4 = 2^2 by rfl, ← pow_mul, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have aux : n^2 + 6*(n+2) + 3 ≤ 3*(d*(d-1)) := by
    have h1 : 3*n ≤ 5*d+4 := by omega
    have h2 : 3*n ≤ 5*(d-1)+9 := by omega
    nlinarith [Nat.mul_le_mul h1 h2, show 5*d ≤ 3*n by omega,
      show d-1 ≤ d by omega, Nat.mul_le_mul_left n hn]
  omega

end MarkedForms

open MarkedForms in
theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H3_R3.H2 := by
  classical
  filter_upwards [eventually_ge_atTop 200] with n hn
  intro G hg h
  obtain ⟨f,hf⟩ := h
  let Q := Quotient (rel f)
  let _ := Fintype.ofFinite Q
  have hc : Fintype.card (Fin (2^(n^2 / 3))) ≤ Fintype.card Q := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact enough f hf n hn rfl hg
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le hc
  let A := fun i => Quotient.out (a i)
  refine ⟨fun i => FiniteGrp.of (E f (A i)), fun i => p f (A i),
    fun i => size f n hg (A i), fun i x => ⟨⟨x,0⟩,rfl⟩, ?_⟩
  intro i j e he
  apply a.injective
  have hq : Quotient.mk (rel f) (A i) = Quotient.mk (rel f) (A j) :=
    Quotient.sound (show (rel f).r (A i) (A j) from ⟨e,he⟩)
  simpa [A] using hq
