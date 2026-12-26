import OMAStatements.S_mo_220436
import Mathlib

open CategoryTheory Simplicial OMA.S_mo_220436

universe u

namespace S220436

variable {A : CosimplicialObject CommRingCat.{u}}

def skip (j : ℕ) : ℕ →o ℕ := ⟨fun k => if k < j then k else k + 1, fun a b h => by
  dsimp only; split_ifs <;> omega⟩

def coll (j : ℕ) : ℕ →o ℕ := ⟨fun k => if k ≤ j then k else k - 1, fun a b h => by
  dsimp only; split_ifs <;> omega⟩

def sh (c : ℕ) : ℕ →o ℕ := ⟨fun k => k + c, fun a b h => Nat.add_le_add_right h c⟩

/-- vertices `0, …, i` and then a gap -/
def gap (i q : ℕ) : ℕ →o ℕ := ⟨fun k => if k ≤ i then k else k + q - 1, fun a b h => by
  dsimp only; split_ifs <;> omega⟩

lemma skip_apply (j k : ℕ) : skip j k = if k < j then k else k + 1 := rfl
lemma coll_apply (j k : ℕ) : coll j k = if k ≤ j then k else k - 1 := rfl
lemma sh_apply (c k : ℕ) : sh c k = k + c := rfl
lemma gap_apply (i q k : ℕ) : gap i q k = if k ≤ i then k else k + q - 1 := rfl

/-- pull back along a map of vertices -/
def ev {p : ℕ} (n : ℕ) (u : ℕ →o ℕ) : A.obj ⦋p⦌ →+ A.obj ⦋n⦌ :=
  if h : u p ≤ n then ((A.map (vtx u u.monotone h)).hom : A.obj ⦋p⦌ →+ A.obj ⦋n⦌) else 0

lemma ev_eq {p n : ℕ} (u : ℕ →o ℕ) (h : u p ≤ n) (a : A.obj ⦋p⦌) :
    ev n u a = A.map (vtx u u.monotone h) a := by
  rw [ev, dif_pos h]; rfl

lemma ev_mul {p n : ℕ} (u : ℕ →o ℕ) (a b : A.obj ⦋p⦌) : ev n u (a * b) = ev n u a * ev n u b := by
  unfold ev
  split_ifs with h
  · exact map_mul (A.map (vtx u u.monotone h)).hom a b
  · exact (mul_zero _).symm

lemma vtx_congr {p n : ℕ} {u v : ℕ → ℕ} (hu : Monotone u) (hv : Monotone v) (h : u p ≤ n)
    (h' : v p ≤ n) (e : ∀ k ≤ p, u k = v k) : vtx u hu h = vtx v hv h' := by
  apply SimplexCategory.Hom.ext
  ext k
  exact e k (Nat.lt_succ_iff.1 k.2)

lemma ev_congr {p n : ℕ} {u v : ℕ →o ℕ} (e : ∀ k ≤ p, u k = v k) (a : A.obj ⦋p⦌) :
    ev n u a = ev n v a := by
  by_cases h : u p ≤ n
  · have h' : v p ≤ n := e p le_rfl ▸ h
    rw [ev_eq u h, ev_eq v h', vtx_congr u.monotone v.monotone h h' e]
  · have h' : ¬ v p ≤ n := e p le_rfl ▸ h
    rw [ev, ev, dif_neg h, dif_neg h']

lemma ev_ev {p n m : ℕ} (u v : ℕ →o ℕ) (h : u p ≤ n) (h' : v n ≤ m) (a : A.obj ⦋p⦌) :
    ev m v (ev n u a) = ev m (v.comp u) a := by
  have h2 : (v.comp u) p ≤ m := (v.monotone h).trans h'
  rw [ev_eq u h, ev_eq v h', ev_eq _ h2]
  have e : vtx (v.comp u) (v.comp u).monotone h2 = vtx u u.monotone h ≫ vtx v v.monotone h' := rfl
  rw [e, A.map_comp]
  rfl

lemma ev_id {p : ℕ} (u : ℕ →o ℕ) (hu : ∀ k ≤ p, u k = k) (a : A.obj ⦋p⦌) : ev p u a = a := by
  rw [ev_eq u (hu p le_rfl).le]
  have e : vtx u u.monotone (hu p le_rfl).le = 𝟙 ⦋p⦌ := by
    apply SimplexCategory.Hom.ext
    ext k
    exact hu k (Nat.lt_succ_iff.1 k.2)
  rw [e, A.map_id]
  rfl

lemma δ_ev {n : ℕ} (i : Fin (n + 2)) (a : A.obj ⦋n⦌) : A.δ i a = ev (n + 1) (skip i) a := by
  have h : skip i n ≤ n + 1 := by rw [skip_apply]; split_ifs <;> omega
  rw [ev_eq _ h]
  have e : SimplexCategory.δ i = vtx (skip i) (skip i).monotone h := by
    apply SimplexCategory.Hom.ext
    ext k
    change ((i.succAbove k : Fin (n + 2)) : ℕ) = skip i k
    rw [skip_apply, Fin.succAbove]
    split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]
  change A.map (SimplexCategory.δ i) a = _
  rw [e]

lemma σ_ev {n : ℕ} (i : Fin (n + 1)) (a : A.obj ⦋n + 1⦌) : A.σ i a = ev n (coll i) a := by
  have h : coll i (n + 1) ≤ n := by rw [coll_apply]; split_ifs <;> omega
  rw [ev_eq _ h]
  have e : SimplexCategory.σ i = vtx (coll i) (coll i).monotone h := by
    apply SimplexCategory.Hom.ext
    ext k
    change ((i.predAbove k : Fin (n + 1)) : ℕ) = coll i k
    rw [coll_apply]
    by_cases h1 : i.castSucc < k
    · have h2 : ¬ (k : ℕ) ≤ i := by
        rw [Fin.lt_def, Fin.val_castSucc] at h1; omega
      rw [Fin.predAbove_of_castSucc_lt _ _ h1, if_neg h2]
      rfl
    · have h2 : (k : ℕ) ≤ i := by
        rw [Fin.lt_def, Fin.val_castSucc] at h1; omega
      rw [Fin.predAbove_of_le_castSucc _ _ (not_lt.1 h1), if_pos h2]
      rfl
  change A.map (SimplexCategory.σ i) a = _
  rw [e]

lemma d_ev {n : ℕ} (a : A.obj ⦋n⦌) :
    d A n a = ∑ j ∈ Finset.range (n + 2), (-1 : ℤ) ^ j • ev (n + 1) (skip j) a := by
  rw [Finset.sum_range]
  unfold d
  rw [AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← δ_ev]
  rfl

lemma cup_ev {p q n : ℕ} (h : p + q = n) (a : A.obj ⦋p⦌) (b : A.obj ⦋q⦌) :
    cup A h a b = ev n OrderHom.id a * ev n (sh p) b := by
  rw [ev_eq (n := n) OrderHom.id (show p ≤ n by omega), ev_eq (sh p) (show q + p ≤ n by omega)]
  rfl

lemma mem_normal {n : ℕ} (a : A.obj ⦋n⦌) :
    a ∈ Normal A n ↔ ∀ k < n, ev (n - 1) (coll k) a = 0 := by
  obtain _ | n := n
  · exact ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => AddSubgroup.mem_top a⟩
  · change a ∈ (⨅ i : Fin (n + 1), ((A.σ i).hom : A.obj ⦋n + 1⦌ →+ A.obj ⦋n⦌).ker) ↔ _
    rw [AddSubgroup.mem_iInf]
    constructor
    · intro h k hk
      exact (σ_ev ⟨k, hk⟩ a).symm.trans (h ⟨k, hk⟩)
    · intro h i
      exact (σ_ev i a).trans (h i i.2)

/-- normalized functions vanish on degenerate faces -/
lemma ev_zero {p n : ℕ} {a : A.obj ⦋p⦌} (ha : a ∈ Normal A p) (u : ℕ →o ℕ) (k : ℕ) (hk : k < p)
    (h : u k = u (k + 1)) : ev n u a = 0 := by
  by_cases hu : u p ≤ n
  · have h1 := (mem_normal a).1 ha k hk
    have h2 : ev n (u.comp (skip (k + 1))) (ev (p - 1) (coll k) a) = ev n u a := by
      rw [ev_ev]
      · apply ev_congr
        intro l hl
        change u (skip (k + 1) (coll k l)) = u l
        rw [skip_apply, coll_apply]
        split_ifs with h3 h4 h4
        · rfl
        · omega
        · have : l = k + 1 := by omega
          subst this
          exact h
        · congr 1; omega
      · rw [coll_apply]; split_ifs <;> omega
      · refine le_trans (u.monotone ?_) hu
        rw [skip_apply]; split_ifs <;> omega
    rw [← h2, h1, map_zero]
  · rw [ev, dif_neg hu]; rfl

lemma d_normal {n : ℕ} {a : A.obj ⦋n⦌} (ha : a ∈ Normal A n) : d A n a ∈ Normal A (n + 1) := by
  rw [mem_normal]
  intro k hk
  rw [d_ev, map_sum]
  have hc : ∀ j ∈ Finset.range (n + 2), ev (n + 1 - 1) (coll k) ((-1 : ℤ) ^ j • ev (n + 1) (skip j) a) =
      (-1 : ℤ) ^ j • ev n ((coll k).comp (skip j)) a := by
    intro j _
    rw [map_zsmul]
    congr 1
    apply ev_ev
    · rw [skip_apply]; split_ifs <;> omega
    · rw [coll_apply]; split_ifs <;> omega
  rw [Finset.sum_congr rfl hc, Finset.sum_eq_add k (k + 1) (by omega)]
  · rw [ev_id, ev_id, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
    all_goals
      intro l hl
      change coll k (skip _ l) = l
      rw [coll_apply, skip_apply]
      split_ifs <;> omega
  · intro j hj ⟨h1, h2⟩
    rw [Finset.mem_range] at hj
    rcases lt_or_gt_of_ne h1 with h3 | h3
    · rw [ev_zero ha _ (k - 1) (by omega), smul_zero]
      change coll k (skip j (k - 1)) = coll k (skip j (k - 1 + 1))
      simp only [coll_apply, skip_apply]
      split_ifs <;> omega
    · rw [ev_zero ha _ k (by omega), smul_zero]
      change coll k (skip j k) = coll k (skip j (k + 1))
      simp only [coll_apply, skip_apply]
      split_ifs <;> omega
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma d_d {n : ℕ} (a : A.obj ⦋n⦌) : d A (n + 1) (d A n a) = 0 := by
  let B : CosimplicialObject AddCommGrpCat.{u} :=
    ((CosimplicialObject.whiskering _ _).obj (forget₂ CommRingCat.{u} RingCat.{u} ⋙
      forget₂ RingCat.{u} AddCommGrpCat.{u})).obj A
  have key : ∀ (m : ℕ) (x : A.obj ⦋m⦌),
      AlgebraicTopology.AlternatingCofaceMapComplex.objD B m x = d A m x := by
    intro m x
    have h : ∀ (s : Finset (Fin (m + 2))) (f : Fin (m + 2) → (B.obj ⦋m⦌ ⟶ B.obj ⦋m + 1⦌)),
        (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ← ih]
        rfl
    unfold AlgebraicTopology.AlternatingCofaceMapComplex.objD d
    rw [AddMonoidHom.finsetSum_apply]
    refine (h _ _).trans ?_
    rfl
  have h := ConcreteCategory.congr_hom (AlgebraicTopology.AlternatingCofaceMapComplex.d_squared B n) a
  rw [← key, ← key]
  exact h


lemma ev_id' {p n : ℕ} (h : p = n) (u v : ℕ →o ℕ) (huv : ∀ k ≤ p, u k = v k) (a : A.obj ⦋p⦌) :
    ev n u a = ev n v a := ev_congr huv a

/-! ### products of faces -/

/-- evaluating a product of two faces on a face -/
lemma ev_prod {p q n m : ℕ} (u v w : ℕ →o ℕ) (hu : u p ≤ n) (hv : v q ≤ n) (hw : w n ≤ m)
    (a : A.obj ⦋p⦌) (b : A.obj ⦋q⦌) :
    ev m w (ev n u a * ev n v b) = ev m (w.comp u) a * ev m (w.comp v) b := by
  rw [ev_mul, ev_ev _ _ hu hw, ev_ev _ _ hv hw]

lemma skip_le {j n : ℕ} : skip j n ≤ n + 1 := by rw [skip_apply]; split_ifs <;> omega

lemma coll_le {k n : ℕ} (h : k < n) : coll k n ≤ n - 1 := by rw [coll_apply]; split_ifs <;> omega

lemma cup_normal {p q n : ℕ} (h : p + q = n) {a : A.obj ⦋p⦌} {b : A.obj ⦋q⦌} (ha : a ∈ Normal A p)
    (hb : b ∈ Normal A q) : cup A h a b ∈ Normal A n := by
  rw [mem_normal]
  intro k hk
  rw [cup_ev, ev_prod _ _ _ (show p ≤ n by omega) (show q + p ≤ n by omega) (coll_le hk)]
  rcases lt_or_ge k p with h1 | h1
  · rw [ev_zero ha _ k h1, zero_mul]
    change coll k k = coll k (k + 1)
    simp only [coll_apply]; split_ifs <;> omega
  · rw [ev_zero hb _ (k - p) (by omega), mul_zero]
    change coll k (k - p + p) = coll k (k - p + 1 + p)
    simp only [coll_apply]; split_ifs <;> omega

lemma cup_assoc {p q r s t n : ℕ} (h₁ : p + q = s) (h₂ : s + r = n) (h₃ : q + r = t)
    (h₄ : p + t = n) (a : A.obj ⦋p⦌) (b : A.obj ⦋q⦌) (c : A.obj ⦋r⦌) :
    cup A h₂ (cup A h₁ a b) c = cup A h₄ a (cup A h₃ b c) := by
  rw [cup_ev h₂, cup_ev h₁, cup_ev h₄, cup_ev h₃,
    ev_prod _ _ _ (show p ≤ s by omega) (show q + p ≤ s by omega) (show s ≤ n by omega),
    ev_prod _ _ _ (show q ≤ t by omega) (show r + q ≤ t by omega) (show t + p ≤ n by omega),
    mul_assoc]
  congr 1
  congr 1
  apply ev_congr
  intro k _
  change k + s = k + q + p
  omega

lemma leibniz {p q n : ℕ} (h : p + q = n) (a : A.obj ⦋p⦌) (b : A.obj ⦋q⦌) :
    d A n (cup A h a b) = cup A (by omega : p + 1 + q = n + 1) (d A p a) b +
      (-1) ^ p * cup A (by omega : p + (q + 1) = n + 1) a (d A q b) := by
  subst h
  rw [d_ev, cup_ev, cup_ev, cup_ev, d_ev, d_ev, map_sum, map_sum, Finset.sum_mul, Finset.mul_sum,
    Finset.mul_sum]
  have e1 : ∀ j ∈ Finset.range (p + q + 2), (-1 : ℤ) ^ j • ev (p + q + 1) (skip j)
      (ev (p + q) OrderHom.id a * ev (p + q) (sh p) b) =
      (-1 : ℤ) ^ j • (ev (p + q + 1) (skip j) a * ev (p + q + 1) ((skip j).comp (sh p)) b) := by
    intro j _
    rw [ev_prod _ _ _ (show p ≤ p + q by omega) (show q + p ≤ p + q by omega) skip_le]
    rfl
  rw [Finset.sum_congr rfl e1]
  have e2 : ∀ j ∈ Finset.range (p + 2), ev (p + q + 1) OrderHom.id ((-1 : ℤ) ^ j •
      ev (p + 1) (skip j) a) * ev (p + q + 1) (sh (p + 1)) b =
      (-1 : ℤ) ^ j • (ev (p + q + 1) (skip j) a * ev (p + q + 1) (sh (p + 1)) b) := by
    intro j _
    rw [map_zsmul, ev_ev _ _ skip_le (show p + 1 ≤ p + q + 1 by omega), smul_mul_assoc]
    rfl
  have e3 : ∀ j ∈ Finset.range (q + 2), (-1) ^ p * (ev (p + q + 1) OrderHom.id a *
      ev (p + q + 1) (sh p) ((-1 : ℤ) ^ j • ev (q + 1) (skip j) b)) =
      (-1 : ℤ) ^ (p + j) • (ev (p + q + 1) OrderHom.id a *
        ev (p + q + 1) ((sh p).comp (skip j)) b) := by
    intro j _
    rw [map_zsmul, ev_ev _ _ skip_le (show q + 1 + p ≤ p + q + 1 by omega), pow_add]
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    ring
  rw [Finset.sum_congr rfl e2, Finset.sum_congr rfl e3, show p + q + 2 = (p + 1) + (q + 1) by ring,
    Finset.sum_range_add, Finset.sum_range_succ _ (p + 1), Finset.sum_range_succ' _ (q + 1)]
  have f1 : ∑ j ∈ Finset.range (p + 1), (-1 : ℤ) ^ j • (ev (p + q + 1) (skip j) a *
      ev (p + q + 1) ((skip j).comp (sh p)) b) = ∑ j ∈ Finset.range (p + 1), (-1 : ℤ) ^ j •
      (ev (p + q + 1) (skip j) a * ev (p + q + 1) (sh (p + 1)) b) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    congr 2
    apply ev_congr
    intro k _
    change skip j (k + p) = k + (p + 1)
    rw [skip_apply, if_neg (by omega)]; omega
  have f2 : ∑ j ∈ Finset.range (q + 1), (-1 : ℤ) ^ (p + 1 + j) • (ev (p + q + 1) (skip (p + 1 + j)) a *
      ev (p + q + 1) ((skip (p + 1 + j)).comp (sh p)) b) = ∑ j ∈ Finset.range (q + 1),
      (-1 : ℤ) ^ (p + (j + 1)) • (ev (p + q + 1) OrderHom.id a *
        ev (p + q + 1) ((sh p).comp (skip (j + 1))) b) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show p + 1 + j = p + (j + 1) by ring]
    congr 2
    · apply ev_congr
      intro k hk
      change skip _ k = k
      rw [skip_apply, if_pos (by omega)]
    · apply ev_congr
      intro k _
      change skip _ (k + p) = skip (j + 1) k + p
      simp only [skip_apply]; split_ifs <;> omega
  have f3 : (-1 : ℤ) ^ (p + 1) • (ev (p + q + 1) (skip (p + 1)) a * ev (p + q + 1) (sh (p + 1)) b) +
      (-1 : ℤ) ^ (p + 0) • (ev (p + q + 1) OrderHom.id a *
        ev (p + q + 1) ((sh p).comp (skip 0)) b) = 0 := by
    have g1 : ev (p + q + 1) (skip (p + 1)) a = ev (p + q + 1) OrderHom.id a := by
      apply ev_congr
      intro k hk
      change skip _ k = k
      rw [skip_apply, if_pos (by omega)]
    have g2 : ev (p + q + 1) ((sh p).comp (skip 0)) b = ev (p + q + 1) (sh (p + 1)) b := by
      apply ev_congr
      intro k _
      change skip 0 k + p = k + (p + 1)
      rw [skip_apply, if_neg (by omega)]; omega
    rw [g1, g2, pow_succ, add_zero, mul_neg_one, neg_smul, neg_add_cancel]
  rw [f1, f2]
  linear_combination -f3

/-! ### weights -/

lemma weight_map {n m w : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌) {x : A.obj ⦋n⦌} (hx : x ∈ weight A n w) :
    A.map φ x ∈ weight A m w := by
  have h : weight A n w ≤ (weight A m w).comap (A.map φ).hom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨l, hl, rfl⟩
    refine Ideal.subset_span ⟨l.map (fun f => ⟨f.p, f.φ ≫ φ, f.a⟩), ?_, ?_⟩
    · rw [List.map_map]
      exact hl
    · change (A.map φ).hom _ = _
      rw [map_list_prod, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun f _ => ?_
      change _ = A.map (f.φ ≫ φ) f.a.1
      rw [A.map_comp]
      rfl
  exact h hx

lemma weight_ev {n m w : ℕ} (u : ℕ →o ℕ) {x : A.obj ⦋n⦌} (hx : x ∈ weight A n w) :
    ev m u x ∈ weight A m w := by
  by_cases h : u n ≤ m
  · rw [ev_eq u h]; exact weight_map _ hx
  · rw [ev, dif_neg h]; exact (weight A m w).zero_mem

lemma weight_mul {n v w : ℕ} {x y : A.obj ⦋n⦌} (hx : x ∈ weight A n v) (hy : y ∈ weight A n w) :
    x * y ∈ weight A n (v + w) := by
  have h : weight A n v * weight A n w ≤ weight A n (v + w) := by
    unfold weight
    rw [Ideal.span_mul_span']
    refine Ideal.span_mono ?_
    rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨l', hl', rfl⟩, rfl⟩
    refine ⟨l ++ l', ?_, ?_⟩
    · rw [List.map_append, List.sum_append]; omega
    · rw [List.map_append, List.prod_append]
  exact h (Ideal.mul_mem_mul hx hy)

lemma weight_anti {n v w : ℕ} (h : v ≤ w) : weight A n w ≤ weight A n v :=
  Ideal.span_mono fun _ ⟨l, hl, e⟩ => ⟨l, h.trans hl, e⟩

lemma weight_normal {p : ℕ} {a : A.obj ⦋p⦌} (ha : a ∈ Normal A p) : a ∈ weight A p p := by
  refine Ideal.subset_span ⟨[⟨p, 𝟙 _, ⟨a, ha⟩⟩], by simp, ?_⟩
  change a = A.map (𝟙 _) a * 1
  rw [A.map_id, mul_one]
  rfl

lemma mem_high {n : ℕ} {a : A.obj ⦋n⦌} : a ∈ High A n ↔ a ∈ Normal A n ∧ a ∈ weight A n (n + 1) :=
  Iff.rfl

lemma high_cup {p q n : ℕ} (h : p + q = n) {a : A.obj ⦋p⦌} {b : A.obj ⦋q⦌} (ha : a ∈ High A p)
    (hb : b ∈ Normal A q) : cup A h a b ∈ High A n := by
  refine ⟨cup_normal h ha.1 hb, ?_⟩
  have := weight_mul (weight_ev (m := n) OrderHom.id ha.2) (weight_ev (m := n) (sh p)
    (weight_normal hb))
  rw [cup_ev]
  exact weight_anti (by omega) this

lemma cup_high {p q n : ℕ} (h : p + q = n) {a : A.obj ⦋p⦌} {b : A.obj ⦋q⦌} (ha : a ∈ Normal A p)
    (hb : b ∈ High A q) : cup A h a b ∈ High A n := by
  refine ⟨cup_normal h ha hb.1, ?_⟩
  have := weight_mul (weight_ev (m := n) OrderHom.id (weight_normal ha)) (weight_ev (m := n) (sh p)
    hb.2)
  rw [cup_ev]
  exact weight_anti (by omega) this

lemma high_rel {n : ℕ} {a : A.obj ⦋n⦌} (ha : a ∈ High A n) : a ∈ Rel A n := by
  obtain _ | n := n
  · exact ha
  · exact AddSubgroup.mem_sup_left (T := (High A n).map (d A n)) ha

lemma d_high_rel {n : ℕ} {a : A.obj ⦋n⦌} (ha : a ∈ High A n) : d A n a ∈ Rel A (n + 1) :=
  AddSubgroup.mem_sup_right (S := High A (n + 1)) ⟨a, ha, rfl⟩

lemma rel_cases {n : ℕ} {a : A.obj ⦋n⦌} (ha : a ∈ Rel A n) : a ∈ High A n ∨
    ∃ (m : ℕ) (e : n = m + 1) (b : A.obj ⦋n⦌) (c : A.obj ⦋m⦌), b ∈ High A n ∧ c ∈ High A m ∧
      a = b + e ▸ d A m c := by
  obtain _ | n := n
  · exact Or.inl ha
  · obtain ⟨b, hb, _, ⟨c, hc, rfl⟩, e⟩ := AddSubgroup.mem_sup.1
      (show a ∈ High A (n + 1) ⊔ (High A n).map (d A n) from ha)
    exact Or.inr ⟨n, rfl, b, c, hb, hc, e.symm⟩

lemma rel_normal {n : ℕ} : Rel A n ≤ Normal A n := by
  intro a ha
  rcases rel_cases ha with h | ⟨m, rfl, b, c, hb, hc, rfl⟩
  · exact h.1
  · exact add_mem hb.1 (d_normal hc.1)

lemma d_rel {n : ℕ} {a : A.obj ⦋n⦌} (ha : a ∈ Rel A n) : d A n a ∈ Rel A (n + 1) := by
  rcases rel_cases ha with h | ⟨m, rfl, b, c, hb, hc, rfl⟩
  · exact d_high_rel h
  · rw [map_add]
    refine add_mem (d_high_rel hb) ?_
    change d A (m + 1) (d A m c) ∈ _
    rw [d_d]
    exact zero_mem _

lemma cup_add_left {p q n : ℕ} (h : p + q = n) (a a' : A.obj ⦋p⦌) (b : A.obj ⦋q⦌) :
    cup A h (a + a') b = cup A h a b + cup A h a' b := by
  rw [cup_ev, cup_ev, cup_ev, map_add, add_mul]

lemma cup_add_right {p q n : ℕ} (h : p + q = n) (a : A.obj ⦋p⦌) (b b' : A.obj ⦋q⦌) :
    cup A h a (b + b') = cup A h a b + cup A h a b' := by
  rw [cup_ev, cup_ev, cup_ev, map_add, mul_add]

lemma sign_mem {n : ℕ} (H : AddSubgroup (A.obj ⦋n⦌)) (k : ℕ) {x : A.obj ⦋n⦌} (hx : x ∈ H) :
    (-1) ^ k * x ∈ H := by
  rcases neg_one_pow_eq_or (A.obj ⦋n⦌) k with h | h <;> rw [h]
  · rwa [one_mul]
  · rw [neg_one_mul]; exact neg_mem hx

lemma rel_cup {p q n : ℕ} (h : p + q = n) {a : A.obj ⦋p⦌} {b : A.obj ⦋q⦌} (ha : a ∈ Rel A p)
    (hb : b ∈ Normal A q) : cup A h a b ∈ Rel A n := by
  rcases rel_cases ha with h' | ⟨m, rfl, x, c, hx, hc, rfl⟩
  · exact high_rel (high_cup h h' hb)
  · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨m + q, by omega⟩
    rw [cup_add_left]
    refine add_mem (high_rel (high_cup h hx hb)) ?_
    have hl := leibniz (show m + q = n by omega) c b
    have h1 : cup A h (d A m c) b = d A n (cup A (show m + q = n by omega) c b) -
        (-1) ^ m * cup A (by omega) c (d A q b) := by
      rw [hl, add_sub_cancel_right]
    change cup A h (d A m c) b ∈ _
    rw [h1]
    exact sub_mem (d_high_rel (high_cup _ hc hb))
      (sign_mem _ _ (high_rel (high_cup _ hc (d_normal hb))))

lemma cup_rel {p q n : ℕ} (h : p + q = n) {a : A.obj ⦋p⦌} {b : A.obj ⦋q⦌} (ha : a ∈ Normal A p)
    (hb : b ∈ Rel A q) : cup A h a b ∈ Rel A n := by
  rcases rel_cases hb with h' | ⟨m, rfl, x, c, hx, hc, rfl⟩
  · exact high_rel (cup_high h ha h')
  · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨p + m, by omega⟩
    rw [cup_add_right]
    refine add_mem (high_rel (cup_high h ha hx)) ?_
    have hl := leibniz (show p + m = n by omega) a c
    have h2 : ((-1) ^ p * (-1) ^ p : A.obj ⦋n + 1⦌) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have h1 : cup A h a (d A m c) = (-1) ^ p * (d A n (cup A (show p + m = n by omega) a c) -
        cup A (by omega) (d A p a) c) := by
      rw [hl, add_sub_cancel_left, ← mul_assoc, h2, one_mul]
    change cup A h a (d A m c) ∈ _
    rw [h1]
    exact sign_mem _ _ (sub_mem (d_high_rel (cup_high _ ha hc))
      (high_rel (cup_high _ (d_normal ha) hc)))


/-! ### graded commutativity -/

/-- the telescoping sum behind the homotopy between `a ∪ b` and `b ∪ a` -/
lemma telescope {R : Type*} [CommRing R] (p q : ℕ) (X : ℕ → ℕ → R) (T Y : ℕ → R) (V : ℕ → ℕ → R)
    (D : ℕ → R)
    (hX0 : ∀ m, X m m = T m) (hX1 : ∀ m, X m (m + 1) = T (m + 1))
    (hV0 : ∀ i, V i 0 = Y (i + 1)) (hV1 : ∀ i, V i (q + 1) = Y i)
    (hRa : ∀ m ≤ p, (∑ k ∈ Finset.range (p + 2), (-1 : R) ^ k * X m k) * Y m = 0)
    (hRb : ∀ i < p, T (i + 1) * (∑ k ∈ Finset.range (q + 2), (-1 : R) ^ k * V i k) = 0)
    (hD : ∀ i < p, D i = (∑ j ∈ Finset.range (i + 1), (-1 : R) ^ j * X (i + 1) j) * Y (i + 1) +
      (∑ t ∈ Finset.range q, (-1 : R) ^ (i + 1 + t) * V i (t + 1)) * T (i + 1) +
      (∑ t ∈ Finset.range (p - i), (-1 : R) ^ (i + 1 + q + t) * X i (i + 2 + t)) * Y i) :
    ∑ i ∈ Finset.range p, (-1 : R) ^ ((q + 1) * (i + 1)) * D i =
      (-1) ^ (p * q) * (T (p + 1) * Y p) - T 0 * Y 0 := by
  have sq : ∀ k : ℕ, ((-1 : R) ^ k) * (-1) ^ k = 1 := fun k => by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have ra : ∀ r ≤ p, (∑ k ∈ Finset.range r, (-1 : R) ^ k * X r k) * Y r + (-1) ^ r * T r * Y r -
      (-1) ^ r * T (r + 1) * Y r +
      (∑ t ∈ Finset.range (p - r), (-1 : R) ^ (r + 2 + t) * X r (r + 2 + t)) * Y r = 0 := by
    intro r hr
    have h := hRa r hr
    rw [show p + 2 = r + 2 + (p - r) by omega, Finset.sum_range_add, Finset.sum_range_succ,
      Finset.sum_range_succ, hX0, hX1, pow_succ] at h
    linear_combination h
  have claim : ∀ r ≤ p, ∑ i ∈ Finset.range r, (-1 : R) ^ ((q + 1) * (i + 1)) * D i =
      (-1) ^ ((q + 1) * r) * ((∑ k ∈ Finset.range r, (-1 : R) ^ k * X r k) * Y r +
        (-1) ^ r * T r * Y r) - T 0 * Y 0 := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [Finset.sum_range_succ, ih (by omega), hD r (by omega)]
      have h1 := ra r (by omega)
      have h2 := hRb r (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ', hV0, hV1] at h2
      have e1 : ∑ t ∈ Finset.range q, (-1 : R) ^ (r + 1 + t) * V r (t + 1) =
          (-1) ^ r * ∑ t ∈ Finset.range q, (-1 : R) ^ (t + 1) * V r (t + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← mul_assoc, ← pow_add]
        congr 2; ring
      have e2 : ∑ t ∈ Finset.range (p - r), (-1 : R) ^ (r + 1 + q + t) * X r (r + 2 + t) =
          (-1) ^ (q + 1) * ∑ t ∈ Finset.range (p - r), (-1 : R) ^ (r + 2 + t) * X r (r + 2 + t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← mul_assoc, ← pow_add]
        congr 1
        rw [show q + 1 + (r + 2 + t) = r + 1 + q + t + 2 by ring, pow_add _ _ 2]
        simp
      rw [e1, e2]
      have e3 : (-1 : R) ^ ((q + 1) * (r + 1)) = (-1) ^ ((q + 1) * r) * (-1) ^ (q + 1) := by
        rw [← pow_add]; congr 1
      have hs := sq (q + 1)
      rw [e3]
      generalize ∑ t ∈ Finset.range (p - r), (-1 : R) ^ (r + 2 + t) * X r (r + 2 + t) = S3 at *
      generalize ∑ t ∈ Finset.range q, (-1 : R) ^ (t + 1) * V r (t + 1) = S2 at *
      generalize ∑ k ∈ Finset.range r, (-1 : R) ^ k * X r k = S0 at *
      generalize ∑ k ∈ Finset.range (r + 1), (-1 : R) ^ k * X (r + 1) k = S1 at *
      rw [pow_succ (-1 : R) q] at *
      rw [pow_succ (-1 : R) r, pow_zero] at *
      generalize (-1 : R) ^ ((q + 1) * r) = E at *
      generalize (-1 : R) ^ q = F at *
      generalize (-1 : R) ^ r = G at *
      linear_combination E * h1 - E * F * G * h2 + (E * S3 * Y r - E * G * T (r + 1) * Y r) * hs
  rw [claim p le_rfl]
  have h := ra p le_rfl
  rw [Nat.sub_self, Finset.sum_range_zero, zero_mul, add_zero] at h
  have e : (-1 : R) ^ ((q + 1) * p) * (-1) ^ p = (-1) ^ (p * q) := by
    rw [← pow_add, show (q + 1) * p + p = p * q + (p + p) by ring, pow_add, pow_add, sq, mul_one]
  linear_combination (-1) ^ ((q + 1) * p) * h + (T (p + 1) * Y p) * e

/-- the terms of the homotopy -/
def hterm (p q n i : ℕ) (a : A.obj ⦋p⦌) (b : A.obj ⦋q⦌) : A.obj ⦋n⦌ :=
  ev n (gap i q) a * ev n (sh i) b

lemma hterm_high {p q n i : ℕ} (hn : p + q = n + 1) (hi : i < p) {a : A.obj ⦋p⦌} {b : A.obj ⦋q⦌}
    (ha : a ∈ Normal A p) (hb : b ∈ Normal A q) : hterm p q n i a b ∈ High A n := by
  refine mem_high.2 ⟨?_, ?_⟩
  · rw [mem_normal]
    intro k hk
    have h1 : gap i q p ≤ n := by rw [gap_apply]; split_ifs <;> omega
    have h2 : sh i q ≤ n := by rw [sh_apply]; omega
    unfold hterm
    rw [ev_prod _ _ _ h1 h2 (coll_le hk)]
    by_cases c1 : k < i
    · rw [ev_zero ha _ k (by omega), zero_mul]
      change coll k (gap i q k) = coll k (gap i q (k + 1))
      simp only [coll_apply, gap_apply]; split_ifs <;> omega
    · by_cases c2 : k < i + q
      · rw [ev_zero hb _ (k - i) (by omega), mul_zero]
        change coll k (sh i (k - i)) = coll k (sh i (k - i + 1))
        simp only [coll_apply, sh_apply]; split_ifs <;> omega
      · rw [ev_zero ha _ (k + 1 - q) (by omega), zero_mul]
        change coll k (gap i q (k + 1 - q)) = coll k (gap i q (k + 1 - q + 1))
        simp only [coll_apply, gap_apply]; split_ifs <;> omega
  · have := weight_mul (weight_ev (m := n) (gap i q) (weight_normal ha))
      (weight_ev (m := n) (sh i) (weight_normal hb))
    exact weight_anti (by omega) this

/-- vertices of the first factor in the telescoping sum -/
def tv (q m : ℕ) : ℕ →o ℕ :=
  match m with
  | 0 => sh q
  | m + 1 => gap m (q + 1)

lemma comm_mod {p q n : ℕ} (hn : p + q = n + 1) {a : A.obj ⦋p⦌} {b : A.obj ⦋q⦌}
    (ha : a ∈ Normal A p) (hb : b ∈ Normal A q) :
    (∑ i ∈ Finset.range p, (-1) ^ ((q + 1) * (i + 1)) * d A n (hterm p q n i a b)) -
      ((-1) ^ (p * q) * cup A hn a b - cup A (by omega : q + p = n + 1) b a) ∈
      weight A (n + 1) (n + 2) := by
  let W := weight A (n + 1) (n + 2)
  let π := Ideal.Quotient.mk W
  have zero_mul' : ∀ {r s : ℕ} {x : A.obj ⦋r⦌} {y : A.obj ⦋s⦌} (_ : x ∈ Normal A r)
      (_ : y ∈ Normal A s) (_ : r + s = n + 2) (u v : ℕ →o ℕ),
      π (ev (n + 1) u x) * π (ev (n + 1) v y) = 0 := by
    intro r s x y hx hy hrs u v
    rw [← map_mul]
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    have := weight_mul (weight_ev (m := n + 1) u (weight_normal hx))
      (weight_ev (m := n + 1) v (weight_normal hy))
    rwa [hrs] at this
  have hsum : ∀ {r : ℕ} (x : A.obj ⦋r⦌) (u : ℕ →o ℕ) (_ : u (r + 1) ≤ n + 1),
      π (ev (n + 1) u (d A r x)) = ∑ k ∈ Finset.range (r + 2), (-1) ^ k *
        π (ev (n + 1) (u.comp (skip k)) x) := by
    intro r x u hu
    rw [d_ev, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, ev_ev _ _ skip_le hu]
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, map_mul, map_pow, map_neg,
      map_one]
  have hT := telescope p q (fun m k => π (ev (n + 1) ((gap m q).comp (skip k)) a))
    (fun m => π (ev (n + 1) (tv q m) a)) (fun m => π (ev (n + 1) (sh m) b))
    (fun i k => π (ev (n + 1) ((sh i).comp (skip k)) b))
    (fun i => π (d A n (hterm p q n i a b))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    change π _ = 0
    rw [map_sub, map_sum, sub_eq_zero]
    have e1 : ∀ i ∈ Finset.range p, π ((-1) ^ ((q + 1) * (i + 1)) * d A n (hterm p q n i a b)) =
        (-1) ^ ((q + 1) * (i + 1)) * π (d A n (hterm p q n i a b)) := by
      intro i _
      simp only [map_mul, map_pow, map_neg, map_one]
    rw [Finset.sum_congr rfl e1, hT, cup_ev, cup_ev]
    simp only [map_sub, map_mul, map_pow, map_neg, map_one]
    have g1 : ev (n + 1) (tv q (p + 1)) a = ev (n + 1) OrderHom.id a := by
      apply ev_congr
      intro k hk
      change gap p (q + 1) k = k
      rw [gap_apply, if_pos hk]
    have g2 : ev (n + 1) (sh 0) b = ev (n + 1) OrderHom.id b := ev_congr (fun k _ => rfl) b
    have g3 : ev (n + 1) (tv q 0) a = ev (n + 1) (sh q) a := rfl
    rw [g1, g2, g3, mul_comm (π (ev (n + 1) (sh q) a))]
  · intro m
    change π _ = π _
    congr 1
    apply ev_congr
    intro k _
    cases m with
    | zero =>
      change gap 0 q (skip 0 k) = k + q
      rw [gap_apply, skip_apply]; split_ifs <;> omega
    | succ m =>
      change gap (m + 1) q (skip (m + 1) k) = gap m (q + 1) k
      rw [gap_apply, gap_apply, skip_apply]; split_ifs <;> omega
  · intro m
    change π _ = π _
    congr 1
    apply ev_congr
    intro k _
    change gap m q (skip (m + 1) k) = gap m (q + 1) k
    rw [gap_apply, gap_apply, skip_apply]; split_ifs <;> omega
  · intro i
    change π _ = π _
    congr 1
    apply ev_congr
    intro k _
    change skip 0 k + i = k + (i + 1)
    rw [skip_apply]; split_ifs <;> omega
  · intro i
    change π _ = π _
    congr 1
    apply ev_congr
    intro k hk
    change skip (q + 1) k + i = k + i
    rw [skip_apply]; split_ifs <;> omega
  · intro m hm
    rw [← hsum a (gap m q) (by rw [gap_apply]; split_ifs <;> omega)]
    exact zero_mul' (d_normal ha) hb (by omega) _ _
  · intro i hi
    rw [← hsum b (sh i) (by rw [sh_apply]; omega)]
    exact zero_mul' ha (d_normal hb) (by omega) _ _
  · intro i hi
    have h1 : gap i q p ≤ n := by rw [gap_apply]; split_ifs <;> omega
    have h2 : sh i q ≤ n := by rw [sh_apply]; omega
    change π (d A n (ev n (gap i q) a * ev n (sh i) b)) = _
    rw [d_ev, map_sum]
    have e : ∀ j ∈ Finset.range (n + 2), π ((-1 : ℤ) ^ j • ev (n + 1) (skip j)
        (ev n (gap i q) a * ev n (sh i) b)) = (-1) ^ j *
        (π (ev (n + 1) ((skip j).comp (gap i q)) a) * π (ev (n + 1) ((skip j).comp (sh i)) b)) := by
      intro j _
      rw [ev_prod _ _ _ h1 h2 skip_le]
      simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, map_mul, map_pow, map_neg,
        map_one]
    rw [Finset.sum_congr rfl e, show n + 2 = (i + 1) + q + (p - i) by omega, Finset.sum_range_add,
      Finset.sum_range_add, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have g1 : ev (n + 1) ((skip j).comp (gap i q)) a =
            ev (n + 1) ((gap (i + 1) q).comp (skip j)) a := by
          apply ev_congr
          intro k _
          change skip j (gap i q k) = gap (i + 1) q (skip j k)
          simp only [skip_apply, gap_apply]; split_ifs <;> omega
        have g2 : ev (n + 1) ((skip j).comp (sh i)) b = ev (n + 1) (sh (i + 1)) b := by
          apply ev_congr
          intro k _
          change skip j (k + i) = k + (i + 1)
          simp only [skip_apply]; split_ifs <;> omega
        rw [g1, g2, mul_assoc]
      · refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mem_range] at ht
        have g1 : ev (n + 1) ((skip (i + 1 + t)).comp (gap i q)) a =
            ev (n + 1) (tv q (i + 1)) a := by
          apply ev_congr
          intro k _
          change skip (i + 1 + t) (gap i q k) = gap i (q + 1) k
          simp only [skip_apply, gap_apply]; split_ifs <;> omega
        have g2 : ev (n + 1) ((skip (i + 1 + t)).comp (sh i)) b =
            ev (n + 1) ((sh i).comp (skip (t + 1))) b := by
          apply ev_congr
          intro k _
          change skip (i + 1 + t) (k + i) = skip (t + 1) k + i
          simp only [skip_apply]; split_ifs <;> omega
        rw [g1, g2]
        ring
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      have g1 : ev (n + 1) ((skip (i + 1 + q + t)).comp (gap i q)) a =
          ev (n + 1) ((gap i q).comp (skip (i + 2 + t))) a := by
        apply ev_congr
        intro k _
        change skip (i + 1 + q + t) (gap i q k) = gap i q (skip (i + 2 + t) k)
        simp only [skip_apply, gap_apply]; split_ifs <;> omega
      have g2 : ev (n + 1) ((skip (i + 1 + q + t)).comp (sh i)) b = ev (n + 1) (sh i) b := by
        apply ev_congr
        intro k _
        change skip (i + 1 + q + t) (k + i) = k + i
        simp only [skip_apply]; split_ifs <;> omega
      rw [g1, g2, mul_assoc]

lemma graded_comm {p q n : ℕ} (h : p + q = n) (h' : q + p = n) {a : A.obj ⦋p⦌} {b : A.obj ⦋q⦌}
    (ha : a ∈ Normal A p) (hb : b ∈ Normal A q) :
    cup A h a b - (-1) ^ (p * q) * cup A h' b a ∈ Rel A n := by
  obtain _ | n := n
  · obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    have e : cup A h a b - (-1) ^ (0 * 0) * cup A h' b a = 0 := by
      rw [cup_ev, cup_ev]
      have e1 : ∀ x : A.obj ⦋0⦌, ev 0 (sh 0) x = ev 0 OrderHom.id x := fun x =>
        ev_congr (fun k _ => rfl) x
      rw [e1, e1]
      ring
    rw [e]
    exact zero_mem _
  · have hm := comm_mod h ha hb
    have sq : ((-1 : A.obj ⦋n + 1⦌) ^ (p * q)) * (-1) ^ (p * q) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    let S : A.obj ⦋n + 1⦌ :=
      ∑ i ∈ Finset.range p, (-1) ^ ((q + 1) * (i + 1)) * d A n (hterm p q n i a b)
    have hS : S ∈ Rel A (n + 1) := by
      refine sum_mem fun i hi => sign_mem _ _ (d_high_rel (hterm_high h (Finset.mem_range.1 hi) ha hb))
    have hSN : S ∈ Normal A (n + 1) := rel_normal hS
    let E : A.obj ⦋n + 1⦌ := S - ((-1) ^ (p * q) * cup A h a b - cup A h' b a)
    have hE : E ∈ Rel A (n + 1) := by
      refine high_rel (mem_high.2 ⟨?_, hm⟩)
      exact sub_mem hSN (sub_mem (sign_mem _ _ (cup_normal h ha hb)) (cup_normal h' hb ha))
    have e : cup A h a b - (-1) ^ (p * q) * cup A h' b a = (-1) ^ (p * q) * (S - E) := by
      change _ = (-1) ^ (p * q) * (S - (S - ((-1) ^ (p * q) * cup A h a b - cup A h' b a)))
      linear_combination -(cup A h a b) * sq
    rw [e]
    exact sign_mem _ _ (sub_mem hS hE)

/-! ### degrees zero and one -/

lemma map_as_ev {p n : ℕ} (φ : ⦋p⦌ ⟶ ⦋n⦌) (a : A.obj ⦋p⦌) :
    ∃ u : ℕ →o ℕ, (∀ k, u k ≤ n) ∧ A.map φ a = ev n u a := by
  let u : ℕ →o ℕ := ⟨fun k => (φ.toOrderHom ⟨min k p, show min k p < p + 1 by omega⟩ : Fin (n + 1)), fun x y h =>
    φ.toOrderHom.monotone (show (⟨min x p, _⟩ : Fin (p + 1)) ≤ ⟨min y p, _⟩ from
      min_le_min_right p h)⟩
  have hu : ∀ k, u k ≤ n := fun k => Nat.lt_succ_iff.1 (φ.toOrderHom ⟨min k p, show min k p < p + 1 by omega⟩).2
  refine ⟨u, hu, ?_⟩
  rw [ev_eq u (hu p)]
  congr 3
  apply SimplexCategory.Hom.ext
  ext k
  change _ = ((φ.toOrderHom ⟨min k p, _⟩ : Fin (n + 1)) : ℕ)
  congr 2
  apply Fin.ext
  exact (min_eq_left (Nat.lt_succ_iff.1 k.2)).symm

lemma val_zero {n : ℕ} (f : Factor A n) (h : n < f.p) : f.val = 0 := by
  obtain ⟨u, hu, e⟩ := map_as_ev f.φ f.a.1
  change A.map f.φ f.a.1 = 0
  rw [e]
  by_contra hne
  have hinj : ∀ k < f.p, u k < u (k + 1) := by
    intro k hk
    refine lt_of_le_of_ne (u.monotone (Nat.le_succ k)) fun h' => hne ?_
    exact ev_zero f.a.2 u k hk h'
  have hge : ∀ k ≤ f.p, k ≤ u k := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih => intro hk; have := ih (by omega); have := hinj k (by omega); omega
  have := hge f.p le_rfl
  have := hu f.p
  omega

lemma weight_zero : weight A 0 1 = ⊥ := by
  rw [eq_bot_iff]
  refine Ideal.span_le.2 ?_
  rintro _ ⟨l, hl, rfl⟩
  have : ∃ f ∈ l, 0 < f.p := by
    by_contra hc
    push Not at hc
    have : (l.map (·.p)).sum = 0 := List.sum_eq_zero (by
      intro x hx
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
      exact Nat.le_zero.1 (hc f hf))
    omega
  obtain ⟨f, hf, hp⟩ := this
  exact List.prod_eq_zero (List.mem_map.2 ⟨f, hf, val_zero f hp⟩)

lemma rel_zero : Rel A 0 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h : x ∈ weight A 0 1 := (show x ∈ High A 0 from hx).2
  rw [weight_zero] at h
  exact h

lemma mem_normal_one (x : A.obj ⦋1⦌) : x ∈ Normal A 1 ↔ x ∈ RingHom.ker (A.σ (0 : Fin 1)).hom := by
  rw [mem_normal]
  constructor
  · intro h
    exact (σ_ev (0 : Fin 1) x).trans (h 0 Nat.zero_lt_one)
  · intro h k hk
    obtain rfl : k = 0 := by omega
    exact (σ_ev (0 : Fin 1) x).symm.trans h

lemma val_mem (f : Factor A 1) : f.val ∈ (RingHom.ker (A.σ (0 : Fin 1)).hom) ^ f.p := by
  obtain ⟨p, φ, a⟩ := f
  match p, φ, a with
  | 0, φ, a => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | 1, φ, a =>
    rw [pow_one]
    obtain ⟨u, hu, e⟩ := map_as_ev φ a.1
    change A.map φ a.1 ∈ _
    rw [e]
    by_cases h : u 0 = u 1
    · rw [ev_zero a.2 u 0 Nat.zero_lt_one h]
      exact zero_mem _
    · have h1 : u 0 ≤ u 1 := u.monotone (Nat.zero_le 1)
      have h2 := hu 1
      rw [ev_id u (by
        intro k hk
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        · omega
        · omega), ← mem_normal_one]
      exact a.2
  | p + 2, φ, a =>
    rw [val_zero ⟨p + 2, φ, a⟩ (by change 1 < p + 2; omega)]
    exact zero_mem _

lemma prod_mem (l : List (Factor A 1)) :
    (l.map (·.val)).prod ∈ (RingHom.ker (A.σ (0 : Fin 1)).hom) ^ (l.map (·.p)).sum := by
  induction l with
  | nil =>
    change (1 : A.obj ⦋1⦌) ∈ _ ^ 0
    rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | cons f l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact Ideal.mul_mem_mul (val_mem f) ih

lemma weight_one : weight A 1 2 = (RingHom.ker (A.σ (0 : Fin 1)).hom) ^ 2 := by
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨l, hl, rfl⟩
    exact Ideal.pow_le_pow_right hl (prod_mem l)
  · rw [pow_two, Ideal.mul_le]
    intro x hx y hy
    have h1 : x ∈ weight A 1 1 := weight_normal (p := 1) ((mem_normal_one x).2 hx)
    have h2 : y ∈ weight A 1 1 := weight_normal (p := 1) ((mem_normal_one y).2 hy)
    exact weight_mul (v := 1) (w := 1) h1 h2

lemma rel_one : Rel A 1 = ((RingHom.ker (A.σ (0 : Fin 1)).hom) ^ 2).toAddSubgroup := by
  ext x
  constructor
  · intro hx
    rcases rel_cases hx with h | ⟨m, e, b, c, hb, hc, h⟩
    · have := h.2
      rw [weight_one] at this
      exact this
    · obtain rfl : m = 0 := by omega
      have hc' : c ∈ Rel A 0 := hc
      rw [rel_zero] at hc'
      obtain rfl : c = 0 := hc'
      have hx' : x = b := h.trans (by
        change b + d A 0 0 = b
        rw [map_zero, add_zero])
      have := hb.2
      rw [weight_one, ← hx'] at this
      exact this
  · intro hx
    have hx' : x ∈ (RingHom.ker (A.σ (0 : Fin 1)).hom) ^ 2 := hx
    refine high_rel (mem_high.2 ⟨?_, ?_⟩)
    · have h1 : x ∈ RingHom.ker (A.σ (0 : Fin 1)).hom := Ideal.pow_le_self two_ne_zero hx'
      exact (mem_normal_one x).2 h1
    · change x ∈ weight A 1 2
      rw [weight_one]
      exact hx'

end S220436

theorem OMA.solution : type_of% @OMA.S_mo_220436.main := by
  intro A
  refine ⟨⟨fun n a ha => S220436.d_normal ha, fun n a => S220436.d_d a,
    fun p q n h a ha b hb => ⟨S220436.cup_normal h ha hb, S220436.leibniz h a b⟩,
    fun p q r s t n h₁ h₂ h₃ h₄ a b c => S220436.cup_assoc h₁ h₂ h₃ h₄ a b c⟩,
    ⟨fun n => S220436.rel_normal, fun n a ha => S220436.d_rel ha,
      fun p q n h a ha b hb => S220436.rel_cup h ha hb,
      fun p q n h a ha b hb => S220436.cup_rel h ha hb⟩,
    fun p q n h h' a ha b hb => S220436.graded_comm h h' ha hb,
    S220436.rel_zero, Set.ext fun x => S220436.mem_normal_one x, S220436.rel_one⟩
