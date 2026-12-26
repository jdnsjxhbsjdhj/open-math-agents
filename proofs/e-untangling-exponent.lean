import OMAStatements.S_e_untangling_exponent
import Mathlib

namespace OMA.S_e_untangling_exponent

open scoped BigOperators

section AffineTransforms

/-- Horizontal shear `(x, y) ↦ (x + s * y, y)`. -/
def shear (s : ℝ) (pt : ℝ × ℝ) : ℝ × ℝ := (pt.1 + s * pt.2, pt.2)

lemma shear_neg_left (s : ℝ) (pt : ℝ × ℝ) : shear (-s) (shear s pt) = pt := by
  ext <;> simp [shear]

lemma shear_neg_right (s : ℝ) (pt : ℝ × ℝ) : shear s (shear (-s) pt) = pt := by
  ext <;> simp [shear]

lemma shear_injective (s : ℝ) : Function.Injective (shear s) :=
  Function.LeftInverse.injective (shear_neg_left s)

lemma mem_seg_shear_iff (s : ℝ) (a b x : ℝ × ℝ) :
    shear s x ∈ seg (shear s a) (shear s b) ↔ x ∈ seg a b := by
  constructor
  · rintro ⟨t, ht0, ht1, hx⟩
    refine ⟨t, ht0, ht1, ?_⟩
    have h := congrArg (shear (-s)) hx
    rw [shear_neg_left] at h
    rw [h]
    ext
    · simp [shear]; ring
    · simp [shear]
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨t, ht0, ht1, ?_⟩
    ext
    · simp [shear]; ring
    · simp [shear]

lemma isPlaneDrawing_of_shear {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℝ) (q : Fin n → ℝ × ℝ)
    (h : IsPlaneDrawing G (fun v => shear s (q v))) : IsPlaneDrawing G q := by
  obtain ⟨hinj, hvert, hedge⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    exact hinj (congrArg (shear s) huv)
  · intro u v w hadj hwu hwv hmem
    exact hvert u v w hadj hwu hwv ((mem_seg_shear_iff s (q u) (q v) (q w)).mpr hmem)
  · intro u₁ v₁ u₂ v₂ h1 h2 x hx1 hx2
    have hres := hedge u₁ v₁ u₂ v₂ h1 h2 (shear s x)
      ((mem_seg_shear_iff s _ _ _).mpr hx1) ((mem_seg_shear_iff s _ _ _).mpr hx2)
    rcases hres with ⟨hx, hu⟩ | ⟨hx, hv⟩ | heq
    · exact Or.inl ⟨shear_injective s hx, hu⟩
    · exact Or.inr (Or.inl ⟨shear_injective s hx, hv⟩)
    · exact Or.inr (Or.inr heq)

/-- Horizontal reflection `(x, y) ↦ (-x, y)`. -/
def xRefl (pt : ℝ × ℝ) : ℝ × ℝ := (-pt.1, pt.2)

lemma xRefl_invol (pt : ℝ × ℝ) : xRefl (xRefl pt) = pt := by
  ext <;> simp [xRefl]

lemma xRefl_injective : Function.Injective xRefl :=
  Function.LeftInverse.injective xRefl_invol

lemma mem_seg_xRefl_iff (a b x : ℝ × ℝ) :
    xRefl x ∈ seg (xRefl a) (xRefl b) ↔ x ∈ seg a b := by
  constructor
  · rintro ⟨t, ht0, ht1, hx⟩
    refine ⟨t, ht0, ht1, ?_⟩
    have h := congrArg xRefl hx
    rw [xRefl_invol] at h
    rw [h]
    ext
    · simp [xRefl]; ring
    · simp [xRefl]
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨t, ht0, ht1, ?_⟩
    ext
    · simp [xRefl]; ring
    · simp [xRefl]

lemma isPlaneDrawing_of_xRefl {n : ℕ} (G : SimpleGraph (Fin n)) (q : Fin n → ℝ × ℝ)
    (h : IsPlaneDrawing G (fun v => xRefl (q v))) : IsPlaneDrawing G q := by
  obtain ⟨hinj, hvert, hedge⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    exact hinj (congrArg xRefl huv)
  · intro u v w hadj hwu hwv hmem
    exact hvert u v w hadj hwu hwv ((mem_seg_xRefl_iff (q u) (q v) (q w)).mpr hmem)
  · intro u₁ v₁ u₂ v₂ h1 h2 x hx1 hx2
    have hres := hedge u₁ v₁ u₂ v₂ h1 h2 (xRefl x)
      ((mem_seg_xRefl_iff _ _ _).mpr hx1) ((mem_seg_xRefl_iff _ _ _).mpr hx2)
    rcases hres with ⟨hx, hu⟩ | ⟨hx, hv⟩ | heq
    · exact Or.inl ⟨xRefl_injective hx, hu⟩
    · exact Or.inr (Or.inl ⟨xRefl_injective hx, hv⟩)
    · exact Or.inr (Or.inr heq)

lemma isPlaneDrawing_mono {n : ℕ} {G H : SimpleGraph (Fin n)} (hGH : ∀ u v, G.Adj u v → H.Adj u v)
    {q : Fin n → ℝ × ℝ} (hq : IsPlaneDrawing H q) : IsPlaneDrawing G q :=
  ⟨hq.1,
   fun u v w huv => hq.2.1 u v w (hGH u v huv),
   fun u₁ v₁ u₂ v₂ h1 h2 => hq.2.2 u₁ v₁ u₂ v₂ (hGH u₁ v₁ h1) (hGH u₂ v₂ h2)⟩

/-- For any injective finite point set in `ℝ²`, there exists a shear slope `s` making all
`x`-coordinates pairwise distinct. -/
lemma exists_injective_shear {n : ℕ} (p : Fin n → ℝ × ℝ) (hp : Function.Injective p) :
    ∃ s : ℝ, Function.Injective (fun v : Fin n => (shear s (p v)).1) := by
  let badSlope (uv : Fin n × Fin n) : ℝ :=
    -((p uv.1).1 - (p uv.2).1) / ((p uv.1).2 - (p uv.2).2)
  let s : ℝ := 1 + ∑ uv : Fin n × Fin n, |badSlope uv|
  refine ⟨s, ?_⟩
  intro u v huv
  by_contra hne
  dsimp only [shear] at huv
  by_cases hy : (p u).2 = (p v).2
  · have hx : (p u).1 = (p v).1 := by
      rw [hy] at huv; linarith
    exact hne (hp (Prod.ext hx hy))
  · have hsub_ne : (p u).2 - (p v).2 ≠ 0 := sub_ne_zero.mpr hy
    have hs_eq : s = badSlope (u, v) := by
      unfold badSlope
      field_simp [hsub_ne]
      linarith
    have hle : |badSlope (u, v)| ≤ ∑ uv : Fin n × Fin n, |badSlope uv| :=
      Finset.single_le_sum (f := fun uv => |badSlope uv|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (u, v))
    have hlt : badSlope (u, v) < s := by
      linarith [le_abs_self (badSlope (u, v))]
    linarith

end AffineTransforms

section ErdosSzekeres

open Classical in
/-- Maximum length of a strictly increasing subsequence of `f` ending at `i`. -/
noncomputable def incLen {m : ℕ} (f : Fin m → ℝ) : (i : ℕ) → i < m → ℕ
  | i, hi =>
    1 + (Finset.univ.filter (fun j : Fin i => f ⟨j.val, by omega⟩ < f ⟨i, hi⟩)).sup
      (fun j => incLen f j.val (by omega))

open Classical in
/-- Maximum length of a strictly decreasing subsequence of `f` ending at `i`. -/
noncomputable def decLen {m : ℕ} (f : Fin m → ℝ) : (i : ℕ) → i < m → ℕ
  | i, hi =>
    1 + (Finset.univ.filter (fun j : Fin i => f ⟨i, hi⟩ < f ⟨j.val, by omega⟩)).sup
      (fun j => decLen f j.val (by omega))

open Classical in
lemma incLen_pos {m : ℕ} (f : Fin m → ℝ) (i : ℕ) (hi : i < m) : 1 ≤ incLen f i hi := by
  unfold incLen; omega

open Classical in
lemma decLen_pos {m : ℕ} (f : Fin m → ℝ) (i : ℕ) (hi : i < m) : 1 ≤ decLen f i hi := by
  unfold decLen; omega

open Classical in
lemma incLen_lt_of_lt {m : ℕ} (f : Fin m → ℝ) {i j : Fin m} (hij : i < j) (hflt : f i < f j) :
    incLen f i.val i.isLt < incLen f j.val j.isLt := by
  conv_rhs => unfold incLen
  have hmem : (⟨i.val, hij⟩ : Fin j.val) ∈
      Finset.univ.filter (fun k : Fin j.val => f ⟨k.val, by omega⟩ < f ⟨j.val, j.isLt⟩) := by
    simp [hflt]
  have hle := Finset.le_sup (f := fun k : Fin j.val => incLen f k.val (by omega)) hmem
  dsimp only at hle
  omega

open Classical in
lemma decLen_lt_of_gt {m : ℕ} (f : Fin m → ℝ) {i j : Fin m} (hij : i < j) (hfgt : f j < f i) :
    decLen f i.val i.isLt < decLen f j.val j.isLt := by
  conv_rhs => unfold decLen
  have hmem : (⟨i.val, hij⟩ : Fin j.val) ∈
      Finset.univ.filter (fun k : Fin j.val => f ⟨j.val, j.isLt⟩ < f ⟨k.val, by omega⟩) := by
    simp [hfgt]
  have hle := Finset.le_sup (f := fun k : Fin j.val => decLen f k.val (by omega)) hmem
  dsimp only at hle
  omega

open Classical in
lemma exists_inc_subseq {m : ℕ} (f : Fin m → ℝ) :
    ∀ (k : ℕ) (i : Fin m), incLen f i.val i.isLt = k →
      ∃ S : Finset (Fin m), S.card = k ∧ i ∈ S ∧ (∀ x ∈ S, x ≤ i) ∧
        (∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y)
  | 0, i, hi => by have := incLen_pos f i.val i.isLt; omega
  | 1, i, _ => ⟨{i}, by simp, by simp, by simp,
      fun x hx y hy hlt => by simp at hx hy; subst hx hy; exact (lt_irrefl _ hlt).elim⟩
  | k + 2, i, hi => by
    unfold incLen at hi
    set T := Finset.univ.filter (fun j : Fin i.val => f ⟨j.val, by omega⟩ < f ⟨i.val, i.isLt⟩)
    have hsup : T.sup (fun j => incLen f j.val (by omega)) = k + 1 := by omega
    have hT_ne : T.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sup_empty] at hsup
      simp at hsup
    obtain ⟨j₀, hj₀T, hj₀_eq⟩ := Finset.exists_mem_eq_sup T hT_ne (fun j => incLen f j.val (by omega))
    rw [hsup] at hj₀_eq
    have hj₀_flt : f ⟨j₀.val, by omega⟩ < f i := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀T
      exact hj₀T
    obtain ⟨S₀, hcard₀, hj₀_in, hle₀, hmono₀⟩ :=
      exists_inc_subseq f (k + 1) ⟨j₀.val, by omega⟩ hj₀_eq.symm
    have hi_not : i ∉ S₀ := by
      intro hm
      have := hle₀ i hm
      have : i.val ≤ j₀.val := this
      omega
    refine ⟨insert i S₀, by rw [Finset.card_insert_of_notMem hi_not, hcard₀], by simp, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx₀
      · exact le_refl x
      · exact le_of_lt (lt_of_le_of_lt (hle₀ x hx₀) j₀.isLt)
    · intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx₀ <;> rcases hy with rfl | hy₀
      · exact (lt_irrefl _ hxy).elim
      · exfalso
        have : y.val ≤ j₀.val := hle₀ y hy₀
        have : x.val < y.val := hxy
        omega
      · have hxj := hle₀ x hx₀
        by_cases hxeq : x = ⟨j₀.val, by omega⟩
        · rwa [hxeq]
        · exact lt_trans (hmono₀ x hx₀ _ hj₀_in (lt_of_le_of_ne hxj hxeq)) hj₀_flt
      · exact hmono₀ x hx₀ y hy₀ hxy

open Classical in
lemma exists_dec_subseq {m : ℕ} (f : Fin m → ℝ) :
    ∀ (k : ℕ) (i : Fin m), decLen f i.val i.isLt = k →
      ∃ S : Finset (Fin m), S.card = k ∧ i ∈ S ∧ (∀ x ∈ S, x ≤ i) ∧
        (∀ x ∈ S, ∀ y ∈ S, x < y → f y < f x)
  | 0, i, hi => by have := decLen_pos f i.val i.isLt; omega
  | 1, i, _ => ⟨{i}, by simp, by simp, by simp,
      fun x hx y hy hlt => by simp at hx hy; subst hx hy; exact (lt_irrefl _ hlt).elim⟩
  | k + 2, i, hi => by
    unfold decLen at hi
    set T := Finset.univ.filter (fun j : Fin i.val => f ⟨i.val, i.isLt⟩ < f ⟨j.val, by omega⟩)
    have hsup : T.sup (fun j => decLen f j.val (by omega)) = k + 1 := by omega
    have hT_ne : T.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sup_empty] at hsup
      simp at hsup
    obtain ⟨j₀, hj₀T, hj₀_eq⟩ := Finset.exists_mem_eq_sup T hT_ne (fun j => decLen f j.val (by omega))
    rw [hsup] at hj₀_eq
    have hj₀_fgt : f i < f ⟨j₀.val, by omega⟩ := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀T
      exact hj₀T
    obtain ⟨S₀, hcard₀, hj₀_in, hle₀, hmono₀⟩ :=
      exists_dec_subseq f (k + 1) ⟨j₀.val, by omega⟩ hj₀_eq.symm
    have hi_not : i ∉ S₀ := by
      intro hm
      have : i.val ≤ j₀.val := hle₀ i hm
      omega
    refine ⟨insert i S₀, by rw [Finset.card_insert_of_notMem hi_not, hcard₀], by simp, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx₀
      · exact le_refl x
      · exact le_of_lt (lt_of_le_of_lt (hle₀ x hx₀) j₀.isLt)
    · intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx₀ <;> rcases hy with rfl | hy₀
      · exact (lt_irrefl _ hxy).elim
      · exfalso
        have : y.val ≤ j₀.val := hle₀ y hy₀
        have : x.val < y.val := hxy
        omega
      · have hxj := hle₀ x hx₀
        by_cases hxeq : x = ⟨j₀.val, by omega⟩
        · rwa [hxeq]
        · exact lt_trans hj₀_fgt (hmono₀ x hx₀ _ hj₀_in (lt_of_le_of_ne hxj hxeq))
      · exact hmono₀ x hx₀ y hy₀ hxy

open Classical in
/-- Erdős–Szekeres theorem for injective real sequences: there exists a strictly increasing
or strictly decreasing subsequence of size `k` with `m ≤ k^2`. -/
lemma erdos_szekeres {m : ℕ} (f : Fin m → ℝ) (hf : Function.Injective f) :
    ∃ (dir : Bool) (S : Finset (Fin m)),
      m ≤ S.card ^ 2 ∧
      ∀ x ∈ S, ∀ y ∈ S, x < y → if dir then f x < f y else f y < f x := by
  by_cases hm : m = 0
  · subst hm
    exact ⟨true, ∅, by simp, fun x hx => (Finset.notMem_empty x hx).elim⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    let Imax := Finset.univ.sup (fun i : Fin m => incLen f i.val i.isLt)
    let Dmax := Finset.univ.sup (fun i : Fin m => decLen f i.val i.isLt)
    have hpair_inj : Function.Injective (fun i : Fin m =>
        (incLen f i.val i.isLt, decLen f i.val i.isLt)) := by
      intro i j hij
      by_contra hne
      have h1 : incLen f i.val i.isLt = incLen f j.val j.isLt := congrArg Prod.fst hij
      have h2 : decLen f i.val i.isLt = decLen f j.val j.isLt := congrArg Prod.snd hij
      have hfne : f i ≠ f j := fun h => hne (hf h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases lt_or_gt_of_ne hfne with hfl | hfg
        · have := incLen_lt_of_lt f hlt hfl; omega
        · have := decLen_lt_of_gt f hlt hfg; omega
      · rcases lt_or_gt_of_ne hfne with hfl | hfg
        · have := decLen_lt_of_gt f hgt hfl; omega
        · have := incLen_lt_of_lt f hgt hfg; omega
    have hmaps : ∀ i : Fin m,
        (incLen f i.val i.isLt, decLen f i.val i.isLt) ∈
        Finset.Icc 1 Imax ×ˢ Finset.Icc 1 Dmax := by
      intro i
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨incLen_pos f i.val i.isLt, Finset.le_sup (f := fun j : Fin m => incLen f j.val j.isLt) (Finset.mem_univ i)⟩,
             ⟨decLen_pos f i.val i.isLt, Finset.le_sup (f := fun j : Fin m => decLen f j.val j.isLt) (Finset.mem_univ i)⟩⟩
    have hm_le : m ≤ Imax * Dmax := by
      have h1 := Finset.card_le_card_of_injOn
        (s := (Finset.univ : Finset (Fin m)))
        (t := Finset.Icc 1 Imax ×ˢ Finset.Icc 1 Dmax)
        (fun i : Fin m => (incLen f i.val i.isLt, decLen f i.val i.isLt))
        (fun i _ => hmaps i)
        (fun i _ j _ h => hpair_inj h)
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_product, Nat.card_Icc,
        Nat.add_sub_cancel] at h1
      exact h1
    by_cases hID : Dmax ≤ Imax
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ huniv_ne
        (fun i : Fin m => incLen f i.val i.isLt)
      obtain ⟨S, hcard, _, _, hmono⟩ := exists_inc_subseq f Imax i₀ hi₀.symm
      refine ⟨true, S, ?_, fun x hx y hy hxy => by simp [hmono x hx y hy hxy]⟩
      rw [hcard]; nlinarith
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ huniv_ne
        (fun i : Fin m => decLen f i.val i.isLt)
      obtain ⟨S, hcard, _, _, hmono⟩ := exists_dec_subseq f Dmax i₀ hi₀.symm
      refine ⟨false, S, ?_, fun x hx y hy hxy => by simp [hmono x hx y hy hxy]⟩
      rw [hcard]; nlinarith

end ErdosSzekeres

section Deg2Decomp

/-- A simple path in `G` restricted to vertex subset `S`. -/
def IsSimplePathIn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : List (Fin n)) : Prop :=
  L.Nodup ∧ (∀ v ∈ L, v ∈ S) ∧
  ∀ i : ℕ, ∀ h : i + 1 < L.length, G.Adj L[i] L[i + 1]

/-- A single component of a `maxDeg ≤ 2` graph: either a path `L` (with `apex = none`)
or a cycle `(L, some w)` where `L.length ≥ 2` and `w` closes `L`. -/
structure Comp (n : ℕ) : Type where
  verts : List (Fin n)
  apex : Option (Fin n)

def Comp.allVerts {n : ℕ} (c : Comp n) : List (Fin n) :=
  match c.apex with
  | none => c.verts
  | some w => w :: c.verts

def Comp.Valid {n : ℕ} (G : SimpleGraph (Fin n)) (c : Comp n) : Prop :=
  c.allVerts.Nodup ∧
  2 * c.allVerts.length ≤ 3 * c.verts.length ∧
  (match c.apex with
   | none => True
   | some _ => 2 ≤ c.verts.length) ∧
  (∀ u ∈ c.allVerts, ∀ v : Fin n, G.Adj u v →
    v ∈ c.allVerts ∧
    ((∃ i : ℕ, ∃ h : i + 1 < c.verts.length,
        (u = c.verts[i] ∧ v = c.verts[i + 1]) ∨ (u = c.verts[i + 1] ∧ v = c.verts[i])) ∨
     (∃ w : Fin n, ∃ hne : 0 < c.verts.length, c.apex = some w ∧
        ((u = w ∧ (v = c.verts[0] ∨ v = c.verts[c.verts.length - 1])) ∨
         (v = w ∧ (u = c.verts[0] ∨ u = c.verts[c.verts.length - 1]))))))

lemma deg2_nbhd_sub {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, (Finset.univ.filter (fun u : Fin n => G.Adj v u)).card ≤ 2)
    {v a b x : Fin n} (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) (hx : G.Adj v x) :
    x = a ∨ x = b := by
  by_contra hnot
  push Not at hnot
  have hsub : ({a, b, x} : Finset (Fin n)) ⊆ Finset.univ.filter (fun u => G.Adj v u) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hy with rfl | rfl | rfl <;> assumption
  have hcard3 : ({a, b, x} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Ne.symm hnot.2]
    · simp [hab, Ne.symm hnot.1]
  have hle := Finset.card_le_card hsub
  have hd := hdeg v
  omega

/-- Longest simple path in a nonempty subset `S` closed under `G`-adjacency forms a
connected component (either a path or a cycle) of `G`. -/
lemma extract_component {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, (Finset.univ.filter (fun u : Fin n => G.Adj v u)).card ≤ 2)
    (S : Finset (Fin n)) (hS_ne : S.Nonempty)
    (hclosed : ∀ u ∈ S, ∀ v : Fin n, G.Adj u v → v ∈ S) :
    ∃ c : Comp n,
      c.Valid G ∧
      (∀ v ∈ c.allVerts, v ∈ S) ∧
      c.allVerts.length ≥ 1 := by
  classical
  -- Consider all lengths of simple paths in `S`; bounded above by `S.card`
  have hex_len : ∃ k : ℕ, 1 ≤ k ∧ ∃ L : List (Fin n), L.length = k ∧ IsSimplePathIn G S L := by
    obtain ⟨v₀, hv₀⟩ := hS_ne
    exact ⟨1, le_refl 1, [v₀], rfl, List.nodup_singleton v₀,
      fun v hv => by simp at hv; rwa [hv], fun i hi => by simp at hi⟩
  have hbdd : ∀ L : List (Fin n), IsSimplePathIn G S L → L.length ≤ S.card := by
    intro L ⟨hnd, hsub, _⟩
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card (fun v hv => hsub v (List.mem_toFinset.mp hv))
  -- Find maximum length `k` via `Finset.sup` on `Finset.range (S.card + 1)`
  let validLens := (Finset.range (S.card + 1)).filter
    (fun k => ∃ L : List (Fin n), L.length = k ∧ IsSimplePathIn G S L)
  have hvl_ne : validLens.Nonempty := by
    obtain ⟨k, hk1, L, hlen, hp⟩ := hex_len
    have hkle : k ≤ S.card := hlen ▸ hbdd L hp
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), L, hlen, hp⟩⟩
  let kMax := validLens.max' hvl_ne
  have hkMax_mem : kMax ∈ validLens := Finset.max'_mem validLens hvl_ne
  obtain ⟨L, hL_len, hL_nd, hL_sub, hL_adj⟩ := (Finset.mem_filter.mp hkMax_mem).2
  have hkMax_ge1 : 1 ≤ kMax := by
    obtain ⟨k, hk1, L₀, hlen₀, hp₀⟩ := hex_len
    have hmem : k ∈ validLens :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hlen₀ ▸ hbdd L₀ hp₀; omega), L₀, hlen₀, hp₀⟩
    exact le_trans hk1 (Finset.le_max' validLens k hmem)
  have hmax : ∀ L' : List (Fin n), IsSimplePathIn G S L' → L'.length ≤ L.length := by
    intro L' hp'
    have hleS : L'.length ≤ S.card := hbdd L' hp'
    have hmem : L'.length ∈ validLens :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), L', rfl, hp'⟩
    rw [hL_len]
    exact Finset.le_max' validLens L'.length hmem
  -- No vertex of `L` can be adjacent to any vertex outside `L`!
  have hno_ext : ∀ (i : ℕ) (hi : i < L.length) (v : Fin n), G.Adj L[i] v →
      v ∈ L ∧
      ((∃ j : ℕ, ∃ hj : j + 1 < L.length,
        (i = j ∧ v = L[j + 1]) ∨ (i = j + 1 ∧ v = L[j])) ∨
       (3 ≤ L.length ∧ ((i = 0 ∧ v = L[L.length - 1]) ∨ (i = L.length - 1 ∧ v = L[0])))) := by
    intro i hi v hadj
    -- First show `v ∈ L`: if `v ∉ L`, either `i = 0` or `i = L.length - 1` extends `L`,
    -- or `0 < i < L.length - 1` violates `deg ≤ 2`!
    have hvS : v ∈ S := hclosed L[i] (hL_sub L[i] (List.getElem_mem hi)) v hadj
    have hv_in : v ∈ L := by
      by_contra hv_not
      by_cases hi0 : i = 0
      · have hpath : IsSimplePathIn G S (v :: L) := by
          refine ⟨List.nodup_cons.mpr ⟨hv_not, hL_nd⟩, ?_, ?_⟩
          · intro x hx
            rw [List.mem_cons] at hx
            rcases hx with rfl | hxL
            · exact hvS
            · exact hL_sub x hxL
          · intro j hj
            cases j with
            | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              have : L[0] = L[i] := by congr 1; exact hi0.symm
              rw [this]; exact hadj.symm
            | succ j =>
              simp only [List.getElem_cons_succ]
              exact hL_adj j (by simp at hj; omega)
        have := hmax (v :: L) hpath
        simp at this
      · by_cases hiEnd : i = L.length - 1
        · have hpath : IsSimplePathIn G S (L ++ [v]) := by
            refine ⟨by rw [List.nodup_append]; exact ⟨hL_nd, List.nodup_singleton v,
                fun x hx y hy hxy => by simp at hy; subst hy; rw [hxy] at hx; exact hv_not hx⟩, ?_, ?_⟩
            · intro x hx
              rw [List.mem_append] at hx
              rcases hx with hxL | hxv
              · exact hL_sub x hxL
              · simp at hxv; rwa [hxv]
            · intro j hj
              simp only [List.length_append, List.length_singleton] at hj
              by_cases hj1 : j + 1 < L.length
              · rw [List.getElem_append_left (by omega), List.getElem_append_left hj1]
                exact hL_adj j hj1
              · have hj_eq : j = L.length - 1 := by omega
                rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
                have hidx : j + 1 - L.length = 0 := by omega
                simp only [hidx, List.getElem_singleton]
                have : L[j] = L[i] := by congr 1; omega
                rw [this]; exact hadj
          have := hmax (L ++ [v]) hpath
          simp at this
        · have ha : G.Adj L[i] L[i - 1] := by
            have := hL_adj (i - 1) (by omega)
            have heq : i - 1 + 1 = i := by omega
            simpa [heq] using this.symm
          have hb : G.Adj L[i] L[i + 1] := hL_adj i (by omega)
          have hab : L[i - 1] ≠ L[i + 1] := fun h => by
            have hL_inj := List.nodup_iff_injective_getElem.mp hL_nd
            have : i - 1 = i + 1 := congrArg Fin.val (hL_inj (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨i + 1, by omega⟩) h)
            omega
          rcases deg2_nbhd_sub G hdeg ha hb hab hadj with rfl | rfl
          · exact hv_not (List.getElem_mem (by omega))
          · exact hv_not (List.getElem_mem (by omega))
    refine ⟨hv_in, ?_⟩
    -- Now classify which neighbor `v = L[j]` can be
    obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hv_in
    by_cases hmid : 0 < i ∧ i + 1 < L.length
    · have ha : G.Adj L[i] L[i - 1] := by
        have := hL_adj (i - 1) (by omega)
        have heq : i - 1 + 1 = i := by omega
        simpa [heq] using this.symm
      have hb : G.Adj L[i] L[i + 1] := hL_adj i (by omega)
      have hab : L[i - 1] ≠ L[i + 1] := fun h => by
        have hL_inj := List.nodup_iff_injective_getElem.mp hL_nd
        have : i - 1 = i + 1 := congrArg Fin.val (hL_inj (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨i + 1, by omega⟩) h)
        omega
      rcases deg2_nbhd_sub G hdeg ha hb hab hadj with h1 | h2
      · left; exact ⟨i - 1, by omega, Or.inr ⟨by omega, h1⟩⟩
      · left; exact ⟨i, by omega, Or.inl ⟨rfl, h2⟩⟩
    · -- Either `i = 0` or `i = L.length - 1`
      by_cases hjmid : 0 < j ∧ j + 1 < L.length
      · have ha : G.Adj L[j] L[j - 1] := by
          have := hL_adj (j - 1) (by omega)
          have heq : j - 1 + 1 = j := by omega
          simpa [heq] using this.symm
        have hb : G.Adj L[j] L[j + 1] := hL_adj j (by omega)
        have hab : L[j - 1] ≠ L[j + 1] := fun h => by
          have hL_inj := List.nodup_iff_injective_getElem.mp hL_nd
          have : j - 1 = j + 1 := congrArg Fin.val (hL_inj (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨j + 1, by omega⟩) h)
          omega
        rcases deg2_nbhd_sub G hdeg ha hb hab hadj.symm with h1 | h2
        · have hL_inj := List.nodup_iff_injective_getElem.mp hL_nd
          have hij : i = j - 1 := congrArg Fin.val (hL_inj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j - 1, by omega⟩) h1)
          left; exact ⟨j - 1, by omega, Or.inl ⟨hij, by congr 1; omega⟩⟩
        · have hL_inj := List.nodup_iff_injective_getElem.mp hL_nd
          have hij : i = j + 1 := congrArg Fin.val (hL_inj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j + 1, by omega⟩) h2)
          left; exact ⟨j, by omega, Or.inr ⟨hij, rfl⟩⟩
      · -- Both `i` and `j` are endpoints `{0, L.length - 1}`!
        have hij_ne : i ≠ j := fun h => by subst h; exact G.loopless.irrefl _ hadj
        by_cases hlen3 : 3 ≤ L.length
        · right
          refine ⟨hlen3, ?_⟩
          by_cases hi0 : i = 0
          · left; exact ⟨hi0, by congr 1; omega⟩
          · right; exact ⟨by omega, by congr 1; omega⟩
        · left
          by_cases hi0 : i = 0
          · exact ⟨0, by omega, Or.inl ⟨hi0, by congr 1; omega⟩⟩
          · exact ⟨0, by omega, Or.inr ⟨by omega, by congr 1; omega⟩⟩
  -- Split on whether `L` is a cycle (`3 ≤ L.length ∧ G.Adj L[0] L[L.length - 1]`) or a path!
  by_cases hcyc : ∃ h3 : 3 ≤ L.length, G.Adj L[0] L[L.length - 1]
  · obtain ⟨h3, hadj_end⟩ := hcyc
    let w := L[L.length - 1]
    let L' := L.take (L.length - 1)
    have hL'_len : L'.length = L.length - 1 := by simp [L']
    have hL_eq : L = L' ++ [w] := by
      apply List.ext_getElem
      · simp [hL'_len]; omega
      · intro i hi1 hi2
        by_cases hlt : i < L'.length
        · rw [List.getElem_append_left hlt]; simp [L']
        · have hi_end : i = L.length - 1 := by omega
          rw [List.getElem_append_right (by omega)]
          have h0 : i - L'.length = 0 := by omega
          simp [w, hi_end]
    let c : Comp n := ⟨L', some w⟩
    have hall_perm : ∀ x, x ∈ c.allVerts ↔ x ∈ L := by
      intro x
      simp only [c, Comp.allVerts, List.mem_cons]
      rw [hL_eq, List.mem_append, List.mem_singleton]
      tauto
    have hall_nd : c.allVerts.Nodup := by
      simp only [c, Comp.allVerts, List.nodup_cons]
      rw [hL_eq, List.nodup_append] at hL_nd
      refine ⟨?_, hL_nd.1⟩
      intro hw
      exact hL_nd.2.2 w hw w (by simp) rfl
    have hall_len : c.allVerts.length = L.length := by
      simp [c, Comp.allVerts, hL'_len]; omega
    have hc_verts_len : c.verts.length = L'.length := rfl
    refine ⟨c, ?_, fun v hv => hL_sub v ((hall_perm v).mp hv), by omega⟩
    refine ⟨hall_nd, by omega, by simp [c, hL'_len]; omega, ?_⟩
    intro u hu v hadj
    have huL : u ∈ L := (hall_perm u).mp hu
    obtain ⟨i, hi_lt, rfl⟩ := List.getElem_of_mem huL
    obtain ⟨hvL, hcase⟩ := hno_ext i hi_lt v hadj
    refine ⟨(hall_perm v).mpr hvL, ?_⟩
    have hL'_get : ∀ (j : ℕ) (hj : j < L'.length), L'[j] = L[j] := fun j hj => by simp [L']
    rcases hcase with ⟨j, hj, ⟨hij, rfl⟩ | ⟨hij, rfl⟩⟩ | ⟨_, ⟨hi0, rfl⟩ | ⟨hiE, rfl⟩⟩
    · by_cases hj_last : j + 1 < L'.length
      · left
        refine ⟨j, hj_last, Or.inl ⟨?_, (hL'_get (j + 1) hj_last).symm⟩⟩
        rw [hL'_get j (by omega)]; congr 1
      · have hj_eq : j = L'.length - 1 := by omega
        have hj1_eq : j + 1 = L.length - 1 := by omega
        right
        refine ⟨w, by omega, rfl, Or.inr ⟨by dsimp only [w]; congr 1, Or.inr ?_⟩⟩
        rw [hL'_get (L'.length - 1) (by omega)]; congr 1; omega
    · by_cases hj_last : j + 1 < L'.length
      · left
        refine ⟨j, hj_last, Or.inr ⟨?_, (hL'_get j (by omega)).symm⟩⟩
        rw [hL'_get (j + 1) hj_last]; congr 1
      · have hj_eq : j = L'.length - 1 := by omega
        have hj1_eq : j + 1 = L.length - 1 := by omega
        right
        refine ⟨w, by omega, rfl, Or.inl ⟨by dsimp only [w]; congr 1; omega, Or.inr ?_⟩⟩
        rw [hL'_get (L'.length - 1) (by omega)]; congr 1
    · right
      refine ⟨w, by omega, rfl, Or.inr ⟨rfl, Or.inl ?_⟩⟩
      rw [hL'_get 0 (by omega)]; congr 1
    · right
      refine ⟨w, by omega, rfl, Or.inl ⟨by dsimp only [w]; congr 1, Or.inl ?_⟩⟩
      rw [hL'_get 0 (by omega)]
  · -- Path component (`apex = none`)
    let c : Comp n := ⟨L, none⟩
    refine ⟨c, ?_, hL_sub, by simp [c, Comp.allVerts]; omega⟩
    refine ⟨hL_nd, by simp [c, Comp.allVerts]; omega, trivial, ?_⟩
    intro u hu v hadj
    obtain ⟨i, hi_lt, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨hvL, hcase⟩ := hno_ext i hi_lt v hadj
    refine ⟨hvL, ?_⟩
    rcases hcase with ⟨j, hj, ⟨hij, rfl⟩ | ⟨hij, rfl⟩⟩ | ⟨h3, ⟨hi0, rfl⟩ | ⟨hiE, rfl⟩⟩
    · left; exact ⟨j, hj, Or.inl ⟨by congr 1, rfl⟩⟩
    · left; exact ⟨j, hj, Or.inr ⟨by congr 1, rfl⟩⟩
    · exfalso; apply hcyc; refine ⟨h3, ?_⟩; subst hi0; exact hadj
    · exfalso; apply hcyc; refine ⟨h3, ?_⟩; subst hiE; exact hadj.symm

/-- Full decomposition of any `maxDeg ≤ 2` graph on `Fin n` into disjoint path/cycle components. -/
lemma decompose_deg2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, (Finset.univ.filter (fun u : Fin n => G.Adj v u)).card ≤ 2) :
    ∃ (comps : List (Comp n)),
      (∀ c ∈ comps, c.Valid G) ∧
      (comps.flatMap Comp.allVerts).Nodup ∧
      (∀ v : Fin n, v ∈ comps.flatMap Comp.allVerts) := by
  classical
  have haux : ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k →
      (∀ u ∈ S, ∀ v : Fin n, G.Adj u v → v ∈ S) →
      ∃ comps : List (Comp n),
        (∀ c ∈ comps, c.Valid G) ∧
        (comps.flatMap Comp.allVerts).Nodup ∧
        (∀ v : Fin n, v ∈ comps.flatMap Comp.allVerts ↔ v ∈ S) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro S hcard hclosed
      by_cases hne : S.Nonempty
      · obtain ⟨c, hc_val, hc_sub, hc_len⟩ := extract_component G hdeg S hne hclosed
        let S' := S \ c.allVerts.toFinset
        have hS'_card : S'.card < k := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset, ?_⟩
          intro heq
          have h0 : c.allVerts[0]'(by omega) ∈ c.allVerts := List.getElem_mem (by omega)
          have hmemS : c.allVerts[0]'(by omega) ∈ S := hc_sub _ h0
          rw [← heq] at hmemS
          exact (Finset.mem_sdiff.mp hmemS).2 (List.mem_toFinset.mpr h0)
        have hS'_closed : ∀ u ∈ S', ∀ v : Fin n, G.Adj u v → v ∈ S' := by
          intro u hu v hadj
          rw [Finset.mem_sdiff] at hu ⊢
          refine ⟨hclosed u hu.1 v hadj, ?_⟩
          intro hv_c
          have hv_mem : v ∈ c.allVerts := List.mem_toFinset.mp hv_c
          have hu_mem : u ∈ c.allVerts := (hc_val.2.2.2 v hv_mem u hadj.symm).1
          exact hu.2 (List.mem_toFinset.mpr hu_mem)
        obtain ⟨rest, hrest_val, hrest_nd, hrest_mem⟩ := ih S'.card hS'_card S' rfl hS'_closed
        refine ⟨c :: rest, ?_, ?_, ?_⟩
        · intro c' hc'
          rw [List.mem_cons] at hc'
          rcases hc' with rfl | hc'r
          · exact hc_val
          · exact hrest_val c' hc'r
        · rw [List.flatMap_cons, List.nodup_append]
          refine ⟨hc_val.1, hrest_nd, ?_⟩
          intro u hu v hv huv
          subst huv
          have huS' : u ∈ S' := (hrest_mem u).mp hv
          exact (Finset.mem_sdiff.mp huS').2 (List.mem_toFinset.mpr hu)
        · intro v
          rw [List.flatMap_cons, List.mem_append, hrest_mem]
          simp only [S', Finset.mem_sdiff, List.mem_toFinset]
          constructor
          · rintro (h | ⟨h, _⟩)
            · exact hc_sub v h
            · exact h
          · intro hvS
            by_cases hvc : v ∈ c.allVerts
            · exact Or.inl hvc
            · exact Or.inr ⟨hvS, hvc⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact ⟨[], by simp, by simp, by simp⟩
  obtain ⟨comps, hval, hnd, hmem⟩ := haux n Finset.univ (by simp) (fun _ _ _ _ => Finset.mem_univ _)
  exact ⟨comps, hval, hnd, fun v => (hmem v).mpr (Finset.mem_univ v)⟩

/-- Flat specification of a polyline + disjoint cycle apexes covering all vertices and edges of `G`. -/
structure PolylineDecomp (n : ℕ) (G : SimpleGraph (Fin n)) where
  m : ℕ
  hm : 2 * n ≤ 3 * m
  pathV : Fin m → Fin n
  pathV_inj : Function.Injective pathV
  cycles : List (Fin n × ℕ × ℕ)
  cycles_nodup : (cycles.map Prod.fst).Nodup
  cycles_disj_path : ∀ c ∈ cycles, ∀ i : Fin m, c.1 ≠ pathV i
  cycles_bounds : ∀ c ∈ cycles, c.2.1 < c.2.2 ∧ c.2.2 < m
  cycles_disj_int : ∀ (i j : Fin cycles.length), i ≠ j →
    cycles[i.val].2.2 < cycles[j.val].2.1 ∨ cycles[j.val].2.2 < cycles[i.val].2.1
  cover_edges : ∀ u v : Fin n, G.Adj u v →
    (∃ i : ℕ, ∃ h : i + 1 < m,
      (u = pathV ⟨i, by omega⟩ ∧ v = pathV ⟨i + 1, h⟩) ∨
      (u = pathV ⟨i + 1, h⟩ ∧ v = pathV ⟨i, by omega⟩)) ∨
    (∃ c ∈ cycles, ∃ ha : c.2.1 < m, ∃ hb : c.2.2 < m,
      (u = c.1 ∧ (v = pathV ⟨c.2.1, ha⟩ ∨ v = pathV ⟨c.2.2, hb⟩)) ∨
      (v = c.1 ∧ (u = pathV ⟨c.2.1, ha⟩ ∨ u = pathV ⟨c.2.2, hb⟩)))

/-- Build the list of `(w, a, b)` cycle records with exact start/end offsets along `comps.flatMap Comp.verts`. -/
def buildCycles {n : ℕ} : ℕ → List (Comp n) → List (Fin n × ℕ × ℕ)
  | _, [] => []
  | off, c :: rest =>
    let tail := buildCycles (off + c.verts.length) rest
    match c.apex with
    | none => tail
    | some w => (w, off, off + c.verts.length - 1) :: tail

lemma buildCycles_bounds {n : ℕ} :
    ∀ (off : ℕ) (comps : List (Comp n)),
      (∀ c ∈ comps, match c.apex with | none => True | some _ => 2 ≤ c.verts.length) →
      ∀ x ∈ buildCycles off comps,
        off ≤ x.2.1 ∧ x.2.1 < x.2.2 ∧ x.2.2 < off + (comps.flatMap Comp.verts).length
  | _, [], _, x, hx => by simp [buildCycles] at hx
  | off, c :: rest, hval, x, hx => by
    have hrest := buildCycles_bounds (off + c.verts.length) rest (fun c' hc' => hval c' (by simp [hc']))
    have hflen : ((c :: rest).flatMap Comp.verts).length =
        c.verts.length + (rest.flatMap Comp.verts).length := by simp
    rw [hflen]
    unfold buildCycles at hx
    cases hap : c.apex with
    | none =>
      simp only [hap] at hx
      obtain ⟨h1, h2, h3⟩ := hrest x hx
      omega
    | some w =>
      simp only [hap, List.mem_cons] at hx
      rcases hx with rfl | hxt
      · have hlen2 : 2 ≤ c.verts.length := by
          have := hval c (by simp); rwa [hap] at this
        dsimp only; omega
      · obtain ⟨h1, h2, h3⟩ := hrest x hxt
        omega

lemma buildCycles_mem_allVerts {n : ℕ} :
    ∀ (off : ℕ) (comps : List (Comp n)) (x : Fin n × ℕ × ℕ),
      x ∈ buildCycles off comps → x.1 ∈ comps.flatMap Comp.allVerts
  | _, [], _, hx => by simp [buildCycles] at hx
  | off, c :: rest, x, hx => by
    unfold buildCycles at hx
    rw [List.flatMap_cons, List.mem_append]
    cases hap : c.apex with
    | none =>
      simp only [hap] at hx
      exact Or.inr (buildCycles_mem_allVerts _ rest x hx)
    | some w =>
      simp only [hap, List.mem_cons] at hx
      rcases hx with rfl | hxt
      · left; simp [Comp.allVerts, hap]
      · exact Or.inr (buildCycles_mem_allVerts _ rest x hxt)

lemma buildCycles_nodup_and_disj {n : ℕ} :
    ∀ (off : ℕ) (comps : List (Comp n)),
      (comps.flatMap Comp.allVerts).Nodup →
      (∀ c ∈ comps, match c.apex with | none => True | some _ => 2 ≤ c.verts.length) →
      ((buildCycles off comps).map Prod.fst).Nodup ∧
      (∀ x ∈ buildCycles off comps, x.1 ∉ comps.flatMap Comp.verts) ∧
      (∀ (i j : ℕ) (hi : i < (buildCycles off comps).length) (hj : j < (buildCycles off comps).length),
        i < j → (buildCycles off comps)[i].2.2 < (buildCycles off comps)[j].2.1)
  | _, [], _, _ => ⟨by simp [buildCycles], fun _ h => by simp [buildCycles] at h,
      fun _ _ hi => by simp [buildCycles] at hi⟩
  | off, c :: rest, hnd, hval => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    have hih := buildCycles_nodup_and_disj (off + c.verts.length) rest hnd.2.1
      (fun c' hc' => hval c' (by simp [hc']))
    cases hap : c.apex with
    | none =>
      have heq_bc : buildCycles off (c :: rest) = buildCycles (off + c.verts.length) rest := by
        simp [buildCycles, hap]
      simp only [heq_bc]
      refine ⟨hih.1, ?_, hih.2.2⟩
      intro x hx
      rw [List.flatMap_cons, List.mem_append]
      rintro (hxc | hxr)
      · have hxrest : x.1 ∈ rest.flatMap Comp.allVerts := buildCycles_mem_allVerts _ rest x hx
        have hxall : x.1 ∈ c.allVerts := by simp [Comp.allVerts, hap, hxc]
        exact hnd.2.2 x.1 hxall x.1 hxrest rfl
      · exact hih.2.1 x hx hxr
    | some w =>
      have heq_bc : buildCycles off (c :: rest) =
          (w, off, off + c.verts.length - 1) :: buildCycles (off + c.verts.length) rest := by
        simp [buildCycles, hap]
      simp only [heq_bc, List.map_cons, List.nodup_cons]
      have hw_nd : w ∉ c.verts := by
        have := hnd.1; simp only [Comp.allVerts, hap, List.nodup_cons] at this; exact this.1
      have hw_not_rest : w ∉ rest.flatMap Comp.allVerts := by
        intro hw
        exact hnd.2.2 w (by simp [Comp.allVerts, hap]) w hw rfl
      refine ⟨⟨fun h => hw_not_rest (by
          rw [List.mem_map] at h
          obtain ⟨y, hy, rfl⟩ := h
          exact buildCycles_mem_allVerts _ rest y hy), hih.1⟩, ?_, ?_⟩
      · intro x hx
        rw [List.mem_cons] at hx
        rw [List.flatMap_cons, List.mem_append]
        rcases hx with rfl | hxt
        · rintro (h | h)
          · exact hw_nd h
          · apply hw_not_rest
            rw [List.mem_flatMap] at h ⊢
            obtain ⟨c', hc', hwc'⟩ := h
            refine ⟨c', hc', ?_⟩
            cases hc'a : c'.apex <;> simp [Comp.allVerts, hc'a, hwc']
        · rintro (h | h)
          · have hxrest := buildCycles_mem_allVerts _ rest x hxt
            have hxall : x.1 ∈ c.allVerts := by simp [Comp.allVerts, hap, h]
            exact hnd.2.2 x.1 hxall x.1 hxrest rfl
          · exact hih.2.1 x hxt h
      · intro i j hi hj hij
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have hj' : j < (buildCycles (off + c.verts.length) rest).length := by
              simp only [List.length_cons] at hj; omega
            have hmem : (buildCycles (off + c.verts.length) rest)[j]'hj' ∈
                buildCycles (off + c.verts.length) rest := List.getElem_mem hj'
            have hbd := (buildCycles_bounds (off + c.verts.length) rest
              (fun c' hc' => hval c' (by simp [hc'])) _ hmem).1
            have hlen2 : 2 ≤ c.verts.length := by
              have := hval c (by simp); rwa [hap] at this
            omega
        | succ i =>
          cases j with
          | zero => omega
          | succ j =>
            simp only [List.getElem_cons_succ]
            simp only [List.length_cons] at hi hj
            exact hih.2.2 i j (by omega) (by omega) (by omega)

/-- Convert component decomposition into a `PolylineDecomp`. -/
lemma exists_polyline_decomp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, (Finset.univ.filter (fun u : Fin n => G.Adj v u)).card ≤ 2) :
    Nonempty (PolylineDecomp n G) := by
  obtain ⟨comps, hval, hnd_all, hcov⟩ := decompose_deg2 G hdeg
  let pathList : List (Fin n) := comps.flatMap Comp.verts
  have hsub_all : ∀ x, x ∈ pathList → x ∈ comps.flatMap Comp.allVerts := by
    intro x hx
    rw [List.mem_flatMap] at hx ⊢
    obtain ⟨c, hc, hxc⟩ := hx
    refine ⟨c, hc, ?_⟩
    cases ha : c.apex <;> simp [Comp.allVerts, ha, hxc]
  have hnd_path : pathList.Nodup := by
    have haux : ∀ cs : List (Comp n), (cs.flatMap Comp.allVerts).Nodup → (cs.flatMap Comp.verts).Nodup := by
      intro cs hcs
      induction cs with
      | nil => simp
      | cons c rest ih =>
        rw [List.flatMap_cons, List.nodup_append] at hcs
        rw [List.flatMap_cons, List.nodup_append]
        have hc_nd : c.verts.Nodup := by
          have := hcs.1; cases ha : c.apex <;> simp [Comp.allVerts, ha] at this
          · exact this
          · exact this.2
        refine ⟨hc_nd, ih hcs.2.1, ?_⟩
        intro u hu v hv huv
        subst huv
        have hu_all : u ∈ c.allVerts := by cases ha : c.apex <;> simp [Comp.allVerts, ha, hu]
        have hv_all : u ∈ rest.flatMap Comp.allVerts := by
          rw [List.mem_flatMap] at hv ⊢
          obtain ⟨c', hc', huc'⟩ := hv
          refine ⟨c', hc', ?_⟩
          cases ha : c'.apex <;> simp [Comp.allVerts, ha, huc']
        exact hcs.2.2 u hu_all u hv_all rfl
    exact haux comps hnd_all
  have hlen_all : (comps.flatMap Comp.allVerts).length = n := by
    rw [← List.toFinset_card_of_nodup hnd_all]
    have heq : (comps.flatMap Comp.allVerts).toFinset = Finset.univ := by
      ext v; simp [hcov v]
    rw [heq, Finset.card_univ, Fintype.card_fin]
  have h23 : 2 * n ≤ 3 * pathList.length := by
    have haux : ∀ cs : List (Comp n), (∀ c ∈ cs, c.Valid G) →
        2 * (cs.flatMap Comp.allVerts).length ≤ 3 * (cs.flatMap Comp.verts).length := by
      intro cs hcs
      induction cs with
      | nil => simp
      | cons c rest ih =>
        simp only [List.flatMap_cons, List.length_append]
        have h1 := (hcs c (by simp)).2.1
        have h2 := ih (fun c' hc' => hcs c' (by simp [hc']))
        omega
    have h1 := haux comps hval
    change 2 * (comps.flatMap Comp.allVerts).length ≤ 3 * pathList.length at h1
    omega
  let cycles := buildCycles 0 comps
  have hval2 : ∀ c ∈ comps, match c.apex with | none => True | some _ => 2 ≤ c.verts.length :=
    fun c hc => (hval c hc).2.2.1
  obtain ⟨hcyc_nd, hcyc_disj_p, hcyc_ord⟩ := buildCycles_nodup_and_disj 0 comps hnd_all hval2
  have hcyc_bd := buildCycles_bounds 0 comps hval2
  refine ⟨⟨pathList.length, h23, fun i => pathList[i.val],
    fun i j hij => List.nodup_iff_injective_getElem.mp hnd_path hij,
    cycles, hcyc_nd, ?_, ?_, ?_, ?_⟩⟩
  · intro c hc i heq
    exact hcyc_disj_p c hc (heq ▸ List.getElem_mem i.isLt)
  · intro c hc
    obtain ⟨_, h2, h3⟩ := hcyc_bd c hc
    exact ⟨h2, by simpa [pathList] using h3⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Or.inl (hcyc_ord i.val j.val i.isLt j.isLt hlt)
    · exact Or.inr (hcyc_ord j.val i.val j.isLt i.isLt hgt)
  · -- Cover all edges of `G`!
    have hcov_edge : ∀ (off : ℕ) (cs : List (Comp n)) (u v : Fin n),
        (∀ c ∈ cs, c.Valid G) →
        u ∈ cs.flatMap Comp.allVerts → G.Adj u v →
        (∃ i : ℕ, ∃ h : i + 1 < (cs.flatMap Comp.verts).length,
          (u = (cs.flatMap Comp.verts)[i] ∧ v = (cs.flatMap Comp.verts)[i + 1]) ∨
          (u = (cs.flatMap Comp.verts)[i + 1] ∧ v = (cs.flatMap Comp.verts)[i])) ∨
        (∃ x ∈ buildCycles off cs, ∃ ha : x.2.1 - off < (cs.flatMap Comp.verts).length,
          ∃ hb : x.2.2 - off < (cs.flatMap Comp.verts).length,
          (u = x.1 ∧ (v = (cs.flatMap Comp.verts)[x.2.1 - off] ∨ v = (cs.flatMap Comp.verts)[x.2.2 - off])) ∨
          (v = x.1 ∧ (u = (cs.flatMap Comp.verts)[x.2.1 - off] ∨ u = (cs.flatMap Comp.verts)[x.2.2 - off]))) := by
      intro off cs
      induction cs generalizing off with
      | nil => intro u _ _ hu; simp at hu
      | cons c rest ih =>
        intro u v hcs hu hadj
        rw [List.flatMap_cons, List.mem_append] at hu
        have hcval := hcs c (by simp)
        rcases hu with huc | hur
        · have hce := (hcval.2.2.2 u huc v hadj).2
          rcases hce with ⟨i, hi, hpair⟩ | ⟨w, hne, hap, hpair⟩
          · left
            refine ⟨i, by simp only [List.flatMap_cons, List.length_append]; omega, ?_⟩
            simp only [List.flatMap_cons]
            rw [List.getElem_append_left (by omega), List.getElem_append_left hi]
            exact hpair
          · right
            refine ⟨(w, off, off + c.verts.length - 1), ?_,
              by simp only [List.flatMap_cons, List.length_append]; omega,
              by simp only [List.flatMap_cons, List.length_append]; omega, ?_⟩
            · unfold buildCycles; simp [hap]
            · simp only [List.flatMap_cons]
              rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
              have h0 : off - off = 0 := Nat.sub_self off
              have h1 : off + c.verts.length - 1 - off = c.verts.length - 1 := by omega
              simpa [h0, h1] using hpair
        · obtain ⟨i, hi, hpair⟩ | ⟨x, hx, ha, hb, hpair⟩ :=
            ih (off + c.verts.length) u v (fun c' hc' => hcs c' (by simp [hc'])) hur hadj
          · left
            refine ⟨c.verts.length + i, by simp only [List.flatMap_cons, List.length_append]; omega, ?_⟩
            simp only [List.flatMap_cons]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have h1 : c.verts.length + i - c.verts.length = i := by omega
            have h2 : c.verts.length + i + 1 - c.verts.length = i + 1 := by omega
            simpa [h1, h2] using hpair
          · right
            have hxbd := buildCycles_bounds (off + c.verts.length) rest
              (fun c' hc' => (hcs c' (by simp [hc'])).2.2.1) x hx
            have hx_mem : x ∈ buildCycles off (c :: rest) := by
              unfold buildCycles; cases c.apex <;> simp [hx]
            refine ⟨x, hx_mem,
              by simp only [List.flatMap_cons, List.length_append]; omega,
              by simp only [List.flatMap_cons, List.length_append]; omega, ?_⟩
            simp only [List.flatMap_cons]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have h1 : x.2.1 - off - c.verts.length = x.2.1 - (off + c.verts.length) := by omega
            have h2 : x.2.2 - off - c.verts.length = x.2.2 - (off + c.verts.length) := by omega
            simpa [h1, h2] using hpair
    intro u v hadj
    simpa [pathList, cycles] using hcov_edge 0 comps u v hval (hcov u) hadj

end Deg2Decomp

section PlaneDrawingConstruction

/-- Affine `y`-coordinate of the line through `a` and `b` at horizontal coordinate `t`. -/
noncomputable def lineY (a b : ℝ × ℝ) (t : ℝ) : ℝ :=
  ((b.1 - t) * a.2 + (t - a.1) * b.2) / (b.1 - a.1)

lemma lineY_left {a b : ℝ × ℝ} (hab : a.1 < b.1) : lineY a b a.1 = a.2 := by
  unfold lineY
  have hne : b.1 - a.1 ≠ 0 := by linarith
  field_simp [hne]; ring

lemma lineY_right {a b : ℝ × ℝ} (hab : a.1 < b.1) : lineY a b b.1 = b.2 := by
  unfold lineY
  have hne : b.1 - a.1 ≠ 0 := by linarith
  field_simp [hne]; ring

lemma lineY_mid {a b : ℝ × ℝ} (hab : a.1 < b.1) :
    lineY a b ((a.1 + b.1) / 2) = (a.2 + b.2) / 2 := by
  unfold lineY
  have hne : b.1 - a.1 ≠ 0 := by linarith
  field_simp [hne]; ring

lemma seg_props {a b x : ℝ × ℝ} (hab : a.1 < b.1) (hx : x ∈ seg a b) :
    a.1 ≤ x.1 ∧ x.1 ≤ b.1 ∧ x.2 = lineY a b x.1 := by
  obtain ⟨t, ht0, ht1, rfl⟩ := hx
  have h1 : a.1 ≤ (1 - t) * a.1 + t * b.1 := by nlinarith
  have h2 : (1 - t) * a.1 + t * b.1 ≤ b.1 := by nlinarith
  refine ⟨h1, h2, ?_⟩
  unfold lineY
  have hne : b.1 - a.1 ≠ 0 := by linarith
  field_simp [hne]; ring

lemma seg_symm (a b : ℝ × ℝ) : seg a b = seg b a := by
  ext x
  constructor <;> (rintro ⟨t, ht0, ht1, rfl⟩; refine ⟨1 - t, by linarith, by linarith, ?_⟩; ext <;> dsimp only <;> ring)

/-- Strict inequality of two affine functions on an interval from endpoint inequalities. -/
lemma lineY_lt_of_endpoints {a₁ b₁ a₂ b₂ : ℝ × ℝ} (h1 : a₁.1 < b₁.1) (h2 : a₂.1 < b₂.1)
    {u v t : ℝ} (huv : u < v) (htu : u ≤ t) (htv : t ≤ v)
    (hL : lineY a₁ b₁ u ≤ lineY a₂ b₂ u) (hR : lineY a₁ b₁ v ≤ lineY a₂ b₂ v)
    (hstrict : (u < t ∧ lineY a₁ b₁ v < lineY a₂ b₂ v) ∨ (t < v ∧ lineY a₁ b₁ u < lineY a₂ b₂ u)) :
    lineY a₁ b₁ t < lineY a₂ b₂ t := by
  -- Express `lineY a b t` as convex combination `((v - t)/(v - u)) * lineY a b u + ((t - u)/(v - u)) * lineY a b v`
  have hconv : ∀ (a b : ℝ × ℝ), a.1 < b.1 →
      (v - u) * lineY a b t = (v - t) * lineY a b u + (t - u) * lineY a b v := by
    intro a b hab
    unfold lineY
    have hne : b.1 - a.1 ≠ 0 := by linarith
    field_simp [hne]; ring
  have h1c := hconv a₁ b₁ h1
  have h2c := hconv a₂ b₂ h2
  have hpos : 0 < v - u := by linarith
  have hdiff : (v - u) * (lineY a₂ b₂ t - lineY a₁ b₁ t) =
      (v - t) * (lineY a₂ b₂ u - lineY a₁ b₁ u) + (t - u) * (lineY a₂ b₂ v - lineY a₁ b₁ v) := by
    linarith
  have hprod_pos : 0 < (v - u) * (lineY a₂ b₂ t - lineY a₁ b₁ t) := by
    rw [hdiff]
    rcases hstrict with ⟨hut, hlt⟩ | ⟨htv', hlt⟩
    · nlinarith
    · nlinarith
  nlinarith

open Classical in
/-- Given a nonempty subset `F ⊆ Fin m` on which `x`-coordinates of `p'` are strictly increasing,
construct `q_path : Fin m → ℝ × ℝ` agreeing with `p'` on `F` with strictly increasing `x`-coordinates. -/
lemma extend_monotone_polyline {m : ℕ} (p' : Fin m → ℝ × ℝ) (F : Finset (Fin m)) (hF_ne : F.Nonempty)
    (hF_mono : ∀ i ∈ F, ∀ j ∈ F, i < j → (p' i).1 < (p' j).1) :
    ∃ q : Fin m → ℝ × ℝ,
      (∀ i ∈ F, q i = p' i) ∧ StrictMono (fun i : Fin m => (q i).1) := by
  let jMin := F.min' hF_ne
  let jMax := F.max' hF_ne
  have hjMin_mem : jMin ∈ F := Finset.min'_mem F hF_ne
  have hjMax_mem : jMax ∈ F := Finset.max'_mem F hF_ne
  let q (i : Fin m) : ℝ × ℝ :=
    if hL : (F.filter (· ≤ i)).Nonempty then
      let j := (F.filter (· ≤ i)).max' hL
      if hR : (F.filter (i ≤ ·)).Nonempty then
        let r := (F.filter (i ≤ ·)).min' hR
        if j = r then p' i
        else
          let lam : ℝ := ((i.val : ℝ) - (j.val : ℝ)) / ((r.val : ℝ) - (j.val : ℝ))
          ((1 - lam) * (p' j).1 + lam * (p' r).1, (1 - lam) * (p' j).2 + lam * (p' r).2)
      else
        ((p' jMax).1 + ((i.val : ℝ) - (jMax.val : ℝ)), (p' jMax).2)
    else
      ((p' jMin).1 - ((jMin.val : ℝ) - (i.val : ℝ)), (p' jMin).2)
  refine ⟨q, ?_, ?_⟩
  · -- Agrees with `p'` on `F`
    intro i hi
    have hL : (F.filter (· ≤ i)).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, le_refl i⟩⟩
    have hR : (F.filter (i ≤ ·)).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, le_refl i⟩⟩
    have hj_eq : (F.filter (· ≤ i)).max' hL = i := by
      apply le_antisymm
      · exact (Finset.mem_filter.mp (Finset.max'_mem _ hL)).2
      · exact Finset.le_max' (F.filter (· ≤ i)) i (Finset.mem_filter.mpr ⟨hi, le_refl i⟩)
    have hr_eq : (F.filter (i ≤ ·)).min' hR = i := by
      apply le_antisymm
      · exact Finset.min'_le (F.filter (i ≤ ·)) i (Finset.mem_filter.mpr ⟨hi, le_refl i⟩)
      · exact (Finset.mem_filter.mp (Finset.min'_mem _ hR)).2
    simp [q, hL, hR, hj_eq, hr_eq]
  · -- Strictly increasing `x`-coordinates
    have hstep_all : ∀ (i i1 : Fin m), i1.val = i.val + 1 → (q i).1 < (q i1).1 := by
      intro i i1 hi1_val
      have hii1 : i < i1 := by change i.val < i1.val; omega
      -- Helper: formula for `(q x).1` in all 3 regions (`x ≤ jMin`, `jMin ≤ x ≤ jMax`, `jMax ≤ x`)
      have hbelow : ∀ x : Fin m, x < jMin → (q x).1 = (p' jMin).1 - ((jMin.val : ℝ) - (x.val : ℝ)) := by
        intro x hx
        have hL : ¬ (F.filter (· ≤ x)).Nonempty := by
          rintro ⟨y, hy⟩
          rw [Finset.mem_filter] at hy
          have := Finset.min'_le F y hy.1
          exact not_le_of_gt hx (le_trans this hy.2)
        simp [q, hL]
      have habove : ∀ x : Fin m, jMax < x → (q x).1 = (p' jMax).1 + ((x.val : ℝ) - (jMax.val : ℝ)) := by
        intro x hx
        have hL : (F.filter (· ≤ x)).Nonempty := ⟨jMax, Finset.mem_filter.mpr ⟨hjMax_mem, le_of_lt hx⟩⟩
        have hR : ¬ (F.filter (x ≤ ·)).Nonempty := by
          rintro ⟨y, hy⟩
          rw [Finset.mem_filter] at hy
          have := Finset.le_max' F y hy.1
          exact not_le_of_gt hx (le_trans hy.2 this)
        simp [q, hL, hR]
      have hatF : ∀ x : Fin m, x ∈ F → (q x).1 = (p' x).1 := by
        intro x hx
        have hL : (F.filter (· ≤ x)).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, le_refl x⟩⟩
        have hR : (F.filter (x ≤ ·)).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, le_refl x⟩⟩
        have hj_eq : (F.filter (· ≤ x)).max' hL = x :=
          le_antisymm (Finset.mem_filter.mp (Finset.max'_mem _ hL)).2
            (Finset.le_max' (F.filter (· ≤ x)) x (Finset.mem_filter.mpr ⟨hx, le_refl x⟩))
        have hr_eq : (F.filter (x ≤ ·)).min' hR = x :=
          le_antisymm (Finset.min'_le (F.filter (x ≤ ·)) x (Finset.mem_filter.mpr ⟨hx, le_refl x⟩))
            (Finset.mem_filter.mp (Finset.min'_mem _ hR)).2
        simp [q, hL, hR, hj_eq, hr_eq]
      have hmid : ∀ (x j r : Fin m), j ∈ F → r ∈ F → j ≤ x → x ≤ r → j < r →
          (∀ y ∈ F, y ≤ x → y ≤ j) → (∀ y ∈ F, x ≤ y → r ≤ y) →
          (q x).1 = (1 - ((x.val : ℝ) - (j.val : ℝ)) / ((r.val : ℝ) - (j.val : ℝ))) * (p' j).1 +
                    (((x.val : ℝ) - (j.val : ℝ)) / ((r.val : ℝ) - (j.val : ℝ))) * (p' r).1 := by
        intro x j r hj hr hjx hxr hjr hmaxj hminr
        have hL : (F.filter (· ≤ x)).Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hjx⟩⟩
        have hR : (F.filter (x ≤ ·)).Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr, hxr⟩⟩
        have hjeq : (F.filter (· ≤ x)).max' hL = j :=
          le_antisymm (Finset.max'_le _ _ _ (fun y hy => hmaxj y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2))
            (Finset.le_max' (F.filter (· ≤ x)) j (Finset.mem_filter.mpr ⟨hj, hjx⟩))
        have hreq : (F.filter (x ≤ ·)).min' hR = r :=
          le_antisymm (Finset.min'_le (F.filter (x ≤ ·)) r (Finset.mem_filter.mpr ⟨hr, hxr⟩))
            (Finset.le_min' _ _ _ (fun y hy => hminr y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2))
        have hne : j ≠ r := ne_of_lt hjr
        simp only [q, dif_pos hL, dif_pos hR, hjeq, hreq, if_neg hne]
      -- Case analysis on where `i` and `i1 = i + 1` sit relative to `jMin` and `jMax`
      by_cases h1 : i1 < jMin
      · rw [hbelow i (lt_trans hii1 h1), hbelow i1 h1]
        have : (i1.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast hi1_val
        linarith
      · by_cases h2 : i1 = jMin
        · rw [hbelow i (by rw [← h2]; exact hii1), h2, hatF jMin hjMin_mem]
          have : (jMin.val : ℝ) = (i.val : ℝ) + 1 := by rw [← h2]; exact_mod_cast hi1_val
          linarith
        · by_cases h3 : jMax < i
          · rw [habove i h3, habove i1 (lt_trans h3 hii1)]
            have : (i1.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast hi1_val
            linarith
          · by_cases h4 : i = jMax
            · rw [h4, hatF jMax hjMax_mem, habove i1 (by rw [← h4]; exact hii1)]
              have : (i1.val : ℝ) = (jMax.val : ℝ) + 1 := by rw [← h4]; exact_mod_cast hi1_val
              linarith
            · -- Both `i` and `i1` lie in `[jMin, jMax]`!
              have hi_ge : jMin ≤ i := by
                have : jMin.val < i1.val := lt_of_le_of_ne (not_lt.mp h1) (fun h => h2 (Fin.ext h.symm))
                change jMin.val ≤ i.val; omega
              have hi1_le : i1 ≤ jMax := by
                have : i.val < jMax.val := lt_of_le_of_ne (not_lt.mp h3) (fun h => h4 (Fin.ext h))
                change i1.val ≤ jMax.val; omega
              -- Let `j` be max of `F` ≤ `i`, and `r` be min of `F` ≥ `i1`!
              have hL : (F.filter (· ≤ i)).Nonempty := ⟨jMin, Finset.mem_filter.mpr ⟨hjMin_mem, hi_ge⟩⟩
              have hR : (F.filter (i1 ≤ ·)).Nonempty := ⟨jMax, Finset.mem_filter.mpr ⟨hjMax_mem, hi1_le⟩⟩
              let j := (F.filter (· ≤ i)).max' hL
              let r := (F.filter (i1 ≤ ·)).min' hR
              have hjF : j ∈ F := (Finset.mem_filter.mp (Finset.max'_mem _ hL)).1
              have hji : j ≤ i := (Finset.mem_filter.mp (Finset.max'_mem _ hL)).2
              have hrF : r ∈ F := (Finset.mem_filter.mp (Finset.min'_mem _ hR)).1
              have hi1r : i1 ≤ r := (Finset.mem_filter.mp (Finset.min'_mem _ hR)).2
              have hjr : j < r := lt_of_le_of_lt hji (lt_of_lt_of_le hii1 hi1r)
              have hpx : (p' j).1 < (p' r).1 := hF_mono j hjF r hrF hjr
              have hden : (0 : ℝ) < (r.val : ℝ) - (j.val : ℝ) := by
                have : j.val < r.val := hjr
                have : (j.val : ℝ) < (r.val : ℝ) := by exact_mod_cast this
                linarith
              -- Formula for `(q i).1`
              have hqi : (q i).1 =
                  (1 - ((i.val : ℝ) - (j.val : ℝ)) / ((r.val : ℝ) - (j.val : ℝ))) * (p' j).1 +
                  (((i.val : ℝ) - (j.val : ℝ)) / ((r.val : ℝ) - (j.val : ℝ))) * (p' r).1 := by
                by_cases hij : i = j
                · rw [hij, hatF j hjF]
                  have : (j.val : ℝ) - (j.val : ℝ) = 0 := sub_self _
                  rw [this, zero_div]; ring
                · apply hmid i j r hjF hrF hji (le_of_lt (lt_of_lt_of_le hii1 hi1r)) hjr
                  · intro y hy hyi
                    exact Finset.le_max' (F.filter (· ≤ i)) y (Finset.mem_filter.mpr ⟨hy, hyi⟩)
                  · intro y hy hiy
                    have hyi1 : i1 ≤ y := by
                      by_contra hlt
                      have hle : y ≤ i := by
                        have : y.val < i1.val := not_le.mp hlt
                        change y.val ≤ i.val; omega
                      have hyj : y ≤ j := Finset.le_max' (F.filter (· ≤ i)) y (Finset.mem_filter.mpr ⟨hy, hle⟩)
                      have hji_eq : i ≤ j := le_trans hiy hyj
                      exact hij (le_antisymm hji_eq hji)
                    exact Finset.min'_le (F.filter (i1 ≤ ·)) y (Finset.mem_filter.mpr ⟨hy, hyi1⟩)
              -- Formula for `(q i1).1`
              have hqi1 : (q i1).1 =
                  (1 - ((i1.val : ℝ) - (j.val : ℝ)) / ((r.val : ℝ) - (j.val : ℝ))) * (p' j).1 +
                  (((i1.val : ℝ) - (j.val : ℝ)) / ((r.val : ℝ) - (j.val : ℝ))) * (p' r).1 := by
                by_cases hi1r_eq : i1 = r
                · rw [hi1r_eq, hatF r hrF]
                  rw [div_self (ne_of_gt hden)]; ring
                · apply hmid i1 j r hjF hrF (le_of_lt (lt_of_le_of_lt hji hii1)) hi1r hjr
                  · intro y hy hyi1
                    have hyi : y ≤ i := by
                      by_contra hgt
                      have hge : i1 ≤ y := by
                        have : i.val < y.val := not_le.mp hgt
                        change i1.val ≤ y.val; omega
                      have hry : r ≤ y := Finset.min'_le (F.filter (i1 ≤ ·)) y (Finset.mem_filter.mpr ⟨hy, hge⟩)
                      exact hi1r_eq (le_antisymm hi1r (le_trans hry hyi1))
                    exact Finset.le_max' (F.filter (· ≤ i)) y (Finset.mem_filter.mpr ⟨hy, hyi⟩)
                  · intro y hy hi1y
                    exact Finset.min'_le (F.filter (i1 ≤ ·)) y (Finset.mem_filter.mpr ⟨hy, hi1y⟩)
              rw [hqi, hqi1]
              have hstep : (i1.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast hi1_val
              have hdiff : ((i1.val : ℝ) - (j.val : ℝ)) / ((r.val : ℝ) - (j.val : ℝ)) -
                  ((i.val : ℝ) - (j.val : ℝ)) / ((r.val : ℝ) - (j.val : ℝ)) =
                  1 / ((r.val : ℝ) - (j.val : ℝ)) := by
                rw [hstep]; field_simp [ne_of_gt hden]; ring
              have hpos_step : 0 < 1 / ((r.val : ℝ) - (j.val : ℝ)) := by positivity
              nlinarith
    intro a b hab
    suffices ∀ d : ℕ, ∀ x y : Fin m, y.val = x.val + d + 1 → (q x).1 < (q y).1 from
      this (b.val - a.val - 1) a b (by change a.val < b.val at hab; omega)
    intro d
    induction d with
    | zero => intro x y h; exact hstep_all x y (by omega)
    | succ d ih =>
      intro x y h
      let z : Fin m := ⟨x.val + d + 1, by omega⟩
      exact lt_trans (ih x z rfl) (hstep_all z y (by dsimp [z]; omega))

open Classical in
/-- Given a `PolylineDecomp` and a strictly `x`-monotone drawing `q_path` of the `m` path vertices,
place all cycle apexes underneath their respective disjoint strips to obtain a crossing-free
straight-line drawing `q` of `G` agreeing with `q_path` on all path vertices! -/
lemma place_cycle_apexes {n : ℕ} (G : SimpleGraph (Fin n)) (D : PolylineDecomp n G)
    (q_path : Fin D.m → ℝ × ℝ) (hmono : StrictMono (fun i : Fin D.m => (q_path i).1)) :
    ∃ q : Fin n → ℝ × ℝ,
      IsPlaneDrawing G q ∧ ∀ i : Fin D.m, q (D.pathV i) = q_path i := by
  -- For each cycle record `c = (w, a, b)` with `a < b < D.m`, define `apexPt c`
  let apexPt (c : Fin n × ℕ × ℕ) : ℝ × ℝ :=
    if h : c.2.1 < c.2.2 ∧ c.2.2 < D.m then
      let a : Fin D.m := ⟨c.2.1, by omega⟩
      let a1 : Fin D.m := ⟨c.2.1 + 1, by omega⟩
      let b : Fin D.m := ⟨c.2.2, h.2⟩
      let xw : ℝ := ((q_path a).1 + (q_path a1).1) / 2
      -- Lower bound strictly below all `y`-values and all secant extrapolations from `b` through `i` (`a < i < b`)
      let secBound (i : Fin D.m) : ℝ :=
        if hi : c.2.1 < i.val ∧ i.val < c.2.2 then
          let lam := ((q_path b).1 - (q_path i).1) / ((q_path b).1 - xw)
          ((q_path i).2 - (1 - lam) * (q_path b).2) / lam
        else 0
      let yw : ℝ := -1 - (∑ i : Fin D.m, (|(q_path i).2| + |secBound i|))
      (xw, yw)
    else (0, 0)
  -- Define `q : Fin n → ℝ × ℝ` on path vertices and cycle apexes
  -- Note: every vertex of `Fin n` is either in `range D.pathV` or in `D.cycles.map Prod.fst`
  -- (actually `D` doesn't force isolated non-path vertices to be in `cycles`, so handle any leftover cleanly?
  -- Wait: in `exists_polyline_decomp`, every vertex IS in `range D.pathV ∪ cycles`! Let's check: we can assign
  -- any hypothetical leftover to `(xMax + v.val + 1, 0)` so we don't even need a cover_verts field!)
  let xMax : ℝ := ∑ i : Fin D.m, |(q_path i).1|
  have hpath_le_xMax : ∀ i : Fin D.m, (q_path i).1 ≤ xMax := fun i =>
    le_trans (le_abs_self _) (Finset.single_le_sum (f := fun j : Fin D.m => |(q_path j).1|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  let q (v : Fin n) : ℝ × ℝ :=
    if hp : ∃ i : Fin D.m, D.pathV i = v then
      q_path (Classical.choose hp)
    else if hc : ∃ c ∈ D.cycles, c.1 = v then
      apexPt (Classical.choose hc)
    else
      (xMax + (v.val : ℝ) + 1, 0)
  have hq_path : ∀ i : Fin D.m, q (D.pathV i) = q_path i := by
    intro i
    have hp : ∃ j : Fin D.m, D.pathV j = D.pathV i := ⟨i, rfl⟩
    simp only [q, dif_pos hp]
    congr 1
    exact D.pathV_inj (Classical.choose_spec hp)
  have hq_cyc : ∀ c ∈ D.cycles, q c.1 = apexPt c := by
    intro c hc
    have hnotp : ¬ ∃ i : Fin D.m, D.pathV i = c.1 := by
      rintro ⟨i, hi⟩; exact D.cycles_disj_path c hc i hi.symm
    have hce : ∃ c' ∈ D.cycles, c'.1 = c.1 := ⟨c, hc, rfl⟩
    simp only [q, dif_neg hnotp, dif_pos hce]
    have hspec := Classical.choose_spec hce
    have heq : Classical.choose hce = c := by
      obtain ⟨i, hi, heqi⟩ := List.getElem_of_mem hspec.1
      obtain ⟨j, hj, heqj⟩ := List.getElem_of_mem hc
      have hfst : (D.cycles.map Prod.fst)[i]'(by simp [hi]) = (D.cycles.map Prod.fst)[j]'(by simp [hj]) := by
        simp [heqi, heqj, hspec.2]
      have hinj := List.nodup_iff_injective_getElem.mp D.cycles_nodup
      have hij : i = j := congrArg Fin.val (hinj (a₁ := ⟨i, by simp [hi]⟩) (a₂ := ⟨j, by simp [hj]⟩) hfst)
      subst hij; exact heqi.symm.trans heqj
    rw [heq]
  -- Key geometric properties of `apexPt c` for `c ∈ D.cycles`
  have hapex_props : ∀ c (hc : c ∈ D.cycles),
      let h := D.cycles_bounds c hc
      let a : Fin D.m := ⟨c.2.1, by omega⟩
      let a1 : Fin D.m := ⟨c.2.1 + 1, by omega⟩
      let b : Fin D.m := ⟨c.2.2, h.2⟩
      (q_path a).1 < (q c.1).1 ∧ (q c.1).1 < (q_path a1).1 ∧
      (q c.1).1 = ((q_path a).1 + (q_path a1).1) / 2 ∧
      (q c.1).2 < (q_path a).2 ∧ (q c.1).2 < (q_path a1).2 ∧
      (q c.1).2 < lineY (q_path a) (q_path a1) (q c.1).1 ∧
      ∀ i : Fin D.m, c.2.1 < i.val → i.val < c.2.2 →
        lineY (q c.1) (q_path b) (q_path i).1 < (q_path i).2 := by
    intro c hc
    have h := D.cycles_bounds c hc
    let a : Fin D.m := ⟨c.2.1, by omega⟩
    let a1 : Fin D.m := ⟨c.2.1 + 1, by omega⟩
    let b : Fin D.m := ⟨c.2.2, h.2⟩
    have ha_a1 : (q_path a).1 < (q_path a1).1 := hmono (show a < a1 by change c.2.1 < c.2.1 + 1; omega)
    have hqc : q c.1 = apexPt c := hq_cyc c hc
    rw [hqc]
    unfold apexPt
    rw [dif_pos h]
    dsimp only
    set xw : ℝ := ((q_path a).1 + (q_path a1).1) / 2
    set secBound : Fin D.m → ℝ := fun i =>
      if hi : c.2.1 < i.val ∧ i.val < c.2.2 then
        let lam := ((q_path b).1 - (q_path i).1) / ((q_path b).1 - xw)
        ((q_path i).2 - (1 - lam) * (q_path b).2) / lam
      else 0
    set yw : ℝ := -1 - ∑ i : Fin D.m, (|(q_path i).2| + |secBound i|)
    have hyw_lt : ∀ i : Fin D.m, yw < (q_path i).2 := by
      intro i
      have h1 : |(q_path i).2| + |secBound i| ≤ ∑ j : Fin D.m, (|(q_path j).2| + |secBound j|) :=
        Finset.single_le_sum (f := fun j => |(q_path j).2| + |secBound j|) (fun j _ => by positivity) (Finset.mem_univ i)
      linarith [neg_abs_le (q_path i).2, abs_nonneg (secBound i)]
    have hyw_lt_sec : ∀ i : Fin D.m, yw < secBound i := by
      intro i
      have h1 : |(q_path i).2| + |secBound i| ≤ ∑ j : Fin D.m, (|(q_path j).2| + |secBound j|) :=
        Finset.single_le_sum (f := fun j => |(q_path j).2| + |secBound j|) (fun j _ => by positivity) (Finset.mem_univ i)
      linarith [neg_abs_le (secBound i), abs_nonneg (q_path i).2]
    refine ⟨by dsimp only [xw, a, a1]; linarith, by dsimp only [xw, a, a1]; linarith, rfl, hyw_lt a, hyw_lt a1, ?_, ?_⟩
    · rw [lineY_mid ha_a1]; linarith [hyw_lt a, hyw_lt a1]
    · intro i hi1 hi2
      have ha1_i : (q_path a1).1 ≤ (q_path i).1 := by
        rcases eq_or_lt_of_le (show a1 ≤ i by change c.2.1 + 1 ≤ i.val; omega) with rfl | hlt
        · exact le_refl _
        · exact le_of_lt (hmono hlt)
      have hi_b : (q_path i).1 < (q_path b).1 := hmono (show i < b by change i.val < c.2.2; omega)
      have hxw_a1 : xw < (q_path a1).1 := by dsimp only [xw]; linarith
      have hxw_b : xw < (q_path b).1 := by linarith
      have hlam_pos : 0 < ((q_path b).1 - (q_path i).1) / ((q_path b).1 - xw) := by
        apply div_pos <;> linarith
      have hsec_eq : secBound i =
          ((q_path i).2 - (1 - ((q_path b).1 - (q_path i).1) / ((q_path b).1 - xw)) * (q_path b).2) /
          (((q_path b).1 - (q_path i).1) / ((q_path b).1 - xw)) := by
        simp [secBound, hi1, hi2]
      have hlt_s := hyw_lt_sec i
      rw [hsec_eq] at hlt_s
      have hmul := (lt_div_iff₀ hlam_pos).mp hlt_s
      unfold lineY
      dsimp only
      have hne : (q_path b).1 - xw ≠ 0 := by linarith
      have hrew : (((q_path b).1 - (q_path i).1) * yw + ((q_path i).1 - xw) * (q_path b).2) /
          ((q_path b).1 - xw) =
          yw * (((q_path b).1 - (q_path i).1) / ((q_path b).1 - xw)) +
          (1 - ((q_path b).1 - (q_path i).1) / ((q_path b).1 - xw)) * (q_path b).2 := by
        field_simp [hne]; ring
      rw [hrew]; linarith
  -- Notice `x`-coordinates of ALL vertices of `Fin n` are PAIRWISE DISTINCT!
  have hqx_inj : Function.Injective (fun v : Fin n => (q v).1) := by
    have hcyc_le_xMax : ∀ c ∈ D.cycles, (q c.1).1 < xMax := by
      intro c hc
      have hp := hapex_props c hc
      have h := D.cycles_bounds c hc
      exact lt_of_lt_of_le hp.2.1 (hpath_le_xMax ⟨c.2.1 + 1, by omega⟩)
    intro u v huv
    dsimp only at huv
    by_cases huP : ∃ i : Fin D.m, D.pathV i = u
    · obtain ⟨i, rfl⟩ := huP
      rw [hq_path i] at huv
      by_cases hvP : ∃ j : Fin D.m, D.pathV j = v
      · obtain ⟨j, rfl⟩ := hvP
        rw [hq_path j] at huv
        exact congrArg D.pathV (hmono.injective huv)
      · by_cases hvC : ∃ c ∈ D.cycles, c.1 = v
        · obtain ⟨c, hc, rfl⟩ := hvC
          exfalso
          have hp := hapex_props c hc
          have h := D.cycles_bounds c hc
          by_cases hia : i.val ≤ c.2.1
          · have h1 : (q_path i).1 ≤ (q_path ⟨c.2.1, by omega⟩).1 :=
              hmono.monotone (show i ≤ ⟨c.2.1, by omega⟩ from hia)
            linarith [hp.1]
          · have h1 : (q_path ⟨c.2.1 + 1, by omega⟩).1 ≤ (q_path i).1 :=
              hmono.monotone (show ⟨c.2.1 + 1, by omega⟩ ≤ i by change c.2.1 + 1 ≤ i.val; omega)
            linarith [hp.2.1]
        · exfalso
          simp only [q, dif_neg hvP, dif_neg hvC] at huv
          have := hpath_le_xMax i
          have : (0 : ℝ) ≤ (v.val : ℝ) := Nat.cast_nonneg _
          linarith
    · by_cases huC : ∃ c ∈ D.cycles, c.1 = u
      · obtain ⟨c₁, hc₁, rfl⟩ := huC
        by_cases hvP : ∃ j : Fin D.m, D.pathV j = v
        · obtain ⟨j, rfl⟩ := hvP
          rw [hq_path j] at huv
          exfalso
          have hp := hapex_props c₁ hc₁
          have h := D.cycles_bounds c₁ hc₁
          by_cases hja : j.val ≤ c₁.2.1
          · have h1 : (q_path j).1 ≤ (q_path ⟨c₁.2.1, by omega⟩).1 :=
              hmono.monotone (show j ≤ ⟨c₁.2.1, by omega⟩ from hja)
            linarith [hp.1]
          · have h1 : (q_path ⟨c₁.2.1 + 1, by omega⟩).1 ≤ (q_path j).1 :=
              hmono.monotone (show ⟨c₁.2.1 + 1, by omega⟩ ≤ j by change c₁.2.1 + 1 ≤ j.val; omega)
            linarith [hp.2.1]
        · by_cases hvC : ∃ c ∈ D.cycles, c.1 = v
          · obtain ⟨c₂, hc₂, rfl⟩ := hvC
            by_contra hne
            obtain ⟨i₁, hi₁, heq₁⟩ := List.getElem_of_mem hc₁
            obtain ⟨i₂, hi₂, heq₂⟩ := List.getElem_of_mem hc₂
            have hi_ne : (⟨i₁, hi₁⟩ : Fin D.cycles.length) ≠ ⟨i₂, hi₂⟩ := by
              intro h; apply hne
              have : i₁ = i₂ := congrArg Fin.val h
              subst this; exact congrArg Prod.fst (heq₁.symm.trans heq₂)
            have hdisj := D.cycles_disj_int ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hi_ne
            rw [heq₁, heq₂] at hdisj
            have hp₁ := hapex_props c₁ hc₁
            have hp₂ := hapex_props c₂ hc₂
            have hb₁ := D.cycles_bounds c₁ hc₁
            have hb₂ := D.cycles_bounds c₂ hc₂
            rcases hdisj with h12 | h21
            · have : (q_path ⟨c₁.2.1 + 1, by omega⟩).1 ≤ (q_path ⟨c₂.2.1, by omega⟩).1 :=
                hmono.monotone (show (⟨c₁.2.1 + 1, by omega⟩ : Fin D.m) ≤ ⟨c₂.2.1, by omega⟩ by
                  change c₁.2.1 + 1 ≤ c₂.2.1; omega)
              linarith [hp₁.2.1, hp₂.1]
            · have : (q_path ⟨c₂.2.1 + 1, by omega⟩).1 ≤ (q_path ⟨c₁.2.1, by omega⟩).1 :=
                hmono.monotone (show (⟨c₂.2.1 + 1, by omega⟩ : Fin D.m) ≤ ⟨c₁.2.1, by omega⟩ by
                  change c₂.2.1 + 1 ≤ c₁.2.1; omega)
              linarith [hp₂.2.1, hp₁.1]
          · exfalso
            simp only [q, dif_neg hvP, dif_neg hvC] at huv
            have := hcyc_le_xMax c₁ hc₁
            have : (0 : ℝ) ≤ (v.val : ℝ) := Nat.cast_nonneg _
            linarith
      · by_cases hvP : ∃ j : Fin D.m, D.pathV j = v
        · obtain ⟨j, rfl⟩ := hvP
          exfalso
          simp only [q, dif_neg huP, dif_neg huC, hq_path] at huv
          have := hpath_le_xMax j
          have : (0 : ℝ) ≤ (u.val : ℝ) := Nat.cast_nonneg _
          linarith
        · by_cases hvC : ∃ c ∈ D.cycles, c.1 = v
          · obtain ⟨c, hc, rfl⟩ := hvC
            exfalso
            have := hcyc_le_xMax c hc
            simp only [q, dif_neg huP, dif_neg huC] at huv
            have : (0 : ℝ) ≤ (u.val : ℝ) := Nat.cast_nonneg _
            linarith
          · simp only [q, dif_neg huP, dif_neg huC, dif_neg hvP, dif_neg hvC] at huv
            have : (u.val : ℝ) = (v.val : ℝ) := by linarith
            exact Fin.ext (by exact_mod_cast this)
  have hq_inj : Function.Injective q := fun u v h => hqx_inj (congrArg Prod.fst h)
  -- Helper: canonical orientation of any edge `(u, v)` of `G` with `(q u).1 < (q v).1`
  -- Classifies every oriented edge `(u, v)` with `(q u).1 < (q v).1` into:
  -- (1) path edge `(pathV i, pathV (i+1))`
  -- (2) left cycle edge `(pathV a, w)` for `(w, a, b) ∈ D.cycles`
  -- (3) right cycle edge `(w, pathV b)` for `(w, a, b) ∈ D.cycles`
  have hEdgeClassify : ∀ u v : Fin n, G.Adj u v → (q u).1 < (q v).1 →
      (∃ i : ℕ, ∃ h : i + 1 < D.m, u = D.pathV ⟨i, by omega⟩ ∧ v = D.pathV ⟨i + 1, h⟩) ∨
      (∃ c ∈ D.cycles, ∃ ha : c.2.1 < D.m, u = D.pathV ⟨c.2.1, ha⟩ ∧ v = c.1) ∨
      (∃ c ∈ D.cycles, ∃ hb : c.2.2 < D.m, u = c.1 ∧ v = D.pathV ⟨c.2.2, hb⟩) := by
    intro u v hadj hlt
    rcases D.cover_edges u v hadj with ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨c, hc, ha, hb, ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩⟩
    · exact Or.inl ⟨i, hi, rfl, rfl⟩
    · exfalso
      rw [hq_path, hq_path] at hlt
      have := hmono (show (⟨i, by omega⟩ : Fin D.m) < ⟨i + 1, hi⟩ by change i < i + 1; omega)
      linarith
    · exfalso
      have hp := hapex_props c hc
      rw [hq_path] at hlt
      linarith [hp.1]
    · exact Or.inr (Or.inr ⟨c, hc, hb, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨c, hc, ha, rfl, rfl⟩)
    · exfalso
      have hp := hapex_props c hc
      have h := D.cycles_bounds c hc
      have h1 : (q_path ⟨c.2.1 + 1, by omega⟩).1 ≤ (q_path ⟨c.2.2, hb⟩).1 :=
        hmono.monotone (show (⟨c.2.1 + 1, by omega⟩ : Fin D.m) ≤ ⟨c.2.2, hb⟩ by
          change c.2.1 + 1 ≤ c.2.2; omega)
      rw [hq_path] at hlt
      linarith [hp.2.1]
  -- Helper: any oriented edge `(u, v)` with `(q u).1 < (q v).1` has NO other vertex on `seg (q u) (q v)`!
  have hno_vert_orient : ∀ u v w : Fin n, G.Adj u v → (q u).1 < (q v).1 →
      w ≠ u → w ≠ v → q w ∉ seg (q u) (q v) := by
    intro u v w hadj hlt hwu hwv hmem
    obtain ⟨hx1, hx2, hy⟩ := seg_props hlt hmem
    have hx_ne_u : (q w).1 ≠ (q u).1 := fun h => hwu (hqx_inj h)
    have hx_ne_v : (q w).1 ≠ (q v).1 := fun h => hwv (hqx_inj h)
    have hx_strict1 : (q u).1 < (q w).1 := lt_of_le_of_ne hx1 (Ne.symm hx_ne_u)
    have hx_strict2 : (q w).1 < (q v).1 := lt_of_le_of_ne hx2 hx_ne_v
    rcases hEdgeClassify u v hadj hlt with ⟨i, hi, rfl, rfl⟩ | ⟨c, hc, ha, rfl, rfl⟩ | ⟨c, hc, hb, rfl, rfl⟩
    · -- Path edge `(pathV i, pathV (i+1))`: ONLY possible `w` with `x ∈ (x_i, x_{i+1})` is a cycle apex with `a = i`!
      simp only [hq_path] at hx_strict1 hx_strict2 hy
      by_cases hwP : ∃ j : Fin D.m, D.pathV j = w
      · obtain ⟨j, rfl⟩ := hwP
        rw [hq_path] at hx_strict1 hx_strict2
        have hj1 : i < j.val := by
          have : (⟨i, by omega⟩ : Fin D.m) < j := hmono.lt_iff_lt.mp hx_strict1
          exact this
        have hj2 : j.val < i + 1 := by
          have : j < ⟨i + 1, hi⟩ := hmono.lt_iff_lt.mp hx_strict2
          exact this
        omega
      · by_cases hwC : ∃ c ∈ D.cycles, c.1 = w
        · obtain ⟨c, hc, rfl⟩ := hwC
          have hp := hapex_props c hc
          have hcb := D.cycles_bounds c hc
          have hca_eq : c.2.1 = i := by
            by_contra hne
            by_cases hlt' : c.2.1 < i
            · have : (q_path ⟨c.2.1 + 1, by omega⟩).1 ≤ (q_path ⟨i, by omega⟩).1 :=
                hmono.monotone (show (⟨c.2.1 + 1, by omega⟩ : Fin D.m) ≤ ⟨i, by omega⟩ by
                  change c.2.1 + 1 ≤ i; omega)
              linarith [hp.2.1]
            · have : (q_path ⟨i + 1, hi⟩).1 ≤ (q_path ⟨c.2.1, by omega⟩).1 :=
                hmono.monotone (show (⟨i + 1, hi⟩ : Fin D.m) ≤ ⟨c.2.1, by omega⟩ by
                  change i + 1 ≤ c.2.1; omega)
              linarith [hp.1]
          have h1 := hp.2.2.2.2.2.1
          have heq1 : (⟨c.2.1, by omega⟩ : Fin D.m) = ⟨i, by omega⟩ := Fin.ext hca_eq
          have heq2 : (⟨c.2.1 + 1, by omega⟩ : Fin D.m) = ⟨i + 1, hi⟩ := Fin.ext (by dsimp only; omega)
          rw [heq1, heq2] at h1
          linarith
        · simp only [q, dif_neg hwP, dif_neg hwC] at hx_strict2
          have := hpath_le_xMax ⟨i + 1, hi⟩
          have : (0 : ℝ) ≤ (w.val : ℝ) := Nat.cast_nonneg _
          linarith
    · -- Left cycle edge `(pathV a, c.1)`: `x ∈ (x_a, x_w) ⊂ (x_a, x_{a+1})`, NO vertex can sit strictly inside `(x_a, x_w)`!
      have hp := hapex_props c hc
      have hcb := D.cycles_bounds c hc
      rw [hq_path] at hx_strict1
      by_cases hwP : ∃ j : Fin D.m, D.pathV j = w
      · obtain ⟨j, rfl⟩ := hwP
        rw [hq_path] at hx_strict1 hx_strict2
        have hj1 : c.2.1 < j.val := hmono.lt_iff_lt.mp hx_strict1
        have hj2 : j.val < c.2.1 + 1 := hmono.lt_iff_lt.mp (lt_trans hx_strict2 hp.2.1)
        omega
      · by_cases hwC : ∃ c' ∈ D.cycles, c'.1 = w
        · obtain ⟨c', hc', rfl⟩ := hwC
          obtain ⟨i₁, hi₁, heq₁⟩ := List.getElem_of_mem hc
          obtain ⟨i₂, hi₂, heq₂⟩ := List.getElem_of_mem hc'
          have hi_ne : (⟨i₁, hi₁⟩ : Fin D.cycles.length) ≠ ⟨i₂, hi₂⟩ := by
            intro h; apply hwv
            have : i₁ = i₂ := congrArg Fin.val h
            subst this; exact congrArg Prod.fst (heq₂.symm.trans heq₁)
          have hdisj := D.cycles_disj_int ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hi_ne
          rw [heq₁, heq₂] at hdisj
          have hp' := hapex_props c' hc'
          have hcb' := D.cycles_bounds c' hc'
          rcases hdisj with h12 | h21
          · have : (q_path ⟨c.2.1 + 1, by omega⟩).1 ≤ (q_path ⟨c'.2.1, by omega⟩).1 :=
              hmono.monotone (show (⟨c.2.1 + 1, by omega⟩ : Fin D.m) ≤ ⟨c'.2.1, by omega⟩ by
                change c.2.1 + 1 ≤ c'.2.1; omega)
            linarith [hp.2.1, hp'.1]
          · have : (q_path ⟨c'.2.1 + 1, by omega⟩).1 ≤ (q_path ⟨c.2.1, by omega⟩).1 :=
              hmono.monotone (show (⟨c'.2.1 + 1, by omega⟩ : Fin D.m) ≤ ⟨c.2.1, by omega⟩ by
                change c'.2.1 + 1 ≤ c.2.1; omega)
            linarith [hp'.2.1, hp.1]
        · simp only [q, dif_neg hwP, dif_neg hwC] at hx_strict2
          have := hpath_le_xMax ⟨c.2.1 + 1, by omega⟩
          have : (0 : ℝ) ≤ (w.val : ℝ) := Nat.cast_nonneg _
          linarith [hp.2.1]
    · -- Right cycle edge `(c.1, pathV b)`: `x ∈ (x_w, x_b)`, only path vertices `a < j < b` can lie inside, and for them `lineY < y_j`!
      have hp := hapex_props c hc
      have hcb := D.cycles_bounds c hc
      rw [hq_path] at hx_strict2 hy
      by_cases hwP : ∃ j : Fin D.m, D.pathV j = w
      · obtain ⟨j, rfl⟩ := hwP
        rw [hq_path] at hx_strict1 hx_strict2 hy
        have hj1 : c.2.1 < j.val := hmono.lt_iff_lt.mp (lt_trans hp.1 hx_strict1)
        have hj2 : j.val < c.2.2 := hmono.lt_iff_lt.mp hx_strict2
        have hlt_y := hp.2.2.2.2.2.2 j hj1 hj2
        linarith
      · by_cases hwC : ∃ c' ∈ D.cycles, c'.1 = w
        · obtain ⟨c', hc', rfl⟩ := hwC
          obtain ⟨i₁, hi₁, heq₁⟩ := List.getElem_of_mem hc
          obtain ⟨i₂, hi₂, heq₂⟩ := List.getElem_of_mem hc'
          have hi_ne : (⟨i₁, hi₁⟩ : Fin D.cycles.length) ≠ ⟨i₂, hi₂⟩ := by
            intro h; apply hwu
            have : i₁ = i₂ := congrArg Fin.val h
            subst this; exact congrArg Prod.fst (heq₂.symm.trans heq₁)
          have hdisj := D.cycles_disj_int ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hi_ne
          rw [heq₁, heq₂] at hdisj
          have hp' := hapex_props c' hc'
          have hcb' := D.cycles_bounds c' hc'
          rcases hdisj with h12 | h21
          · have : (q_path ⟨c.2.2, hb⟩).1 ≤ (q_path ⟨c'.2.1, by omega⟩).1 :=
              hmono.monotone (show (⟨c.2.2, hb⟩ : Fin D.m) ≤ ⟨c'.2.1, by omega⟩ by
                change c.2.2 ≤ c'.2.1; omega)
            linarith [hp'.1]
          · have : (q_path ⟨c'.2.1 + 1, by omega⟩).1 ≤ (q_path ⟨c.2.1, by omega⟩).1 :=
              hmono.monotone (show (⟨c'.2.1 + 1, by omega⟩ : Fin D.m) ≤ ⟨c.2.1, by omega⟩ by
                change c'.2.1 + 1 ≤ c.2.1; omega)
            linarith [hp'.2.1, hp.1]
        · simp only [q, dif_neg hwP, dif_neg hwC] at hx_strict2
          have := hpath_le_xMax ⟨c.2.2, hb⟩
          have : (0 : ℝ) ≤ (w.val : ℝ) := Nat.cast_nonneg _
          linarith
  -- Helper: two oriented edges `(u₁, v₁)` and `(u₂, v₂)` with `x(u₁) < x(v₁)` and `x(u₂) < x(v₂)`
  -- intersect ONLY at a shared endpoint (or are identical)!
  have hedge_orient : ∀ u₁ v₁ u₂ v₂ : Fin n, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
      (q u₁).1 < (q v₁).1 → (q u₂).1 < (q v₂).1 →
      ∀ x : ℝ × ℝ, x ∈ seg (q u₁) (q v₁) → x ∈ seg (q u₂) (q v₂) →
        (x = q u₁ ∧ (u₁ = u₂ ∨ u₁ = v₂)) ∨
        (x = q v₁ ∧ (v₁ = u₂ ∨ v₁ = v₂)) ∨
        ({u₁, v₁} : Finset (Fin n)) = {u₂, v₂} := by
    intro u₁ v₁ u₂ v₂ h1 h2 hx1 hx2 x hm1 hm2
    obtain ⟨hu1x, hv1x, hy1⟩ := seg_props hx1 hm1
    obtain ⟨hu2x, hv2x, hy2⟩ := seg_props hx2 hm2
    have hpt_left : ∀ a b : Fin n, (q a).1 < (q b).1 → x ∈ seg (q a) (q b) → x.1 = (q a).1 → x = q a := by
      intro a b hab hm hx_eq
      obtain ⟨_, _, hy⟩ := seg_props hab hm
      exact Prod.ext hx_eq (by rw [hy, hx_eq, lineY_left hab])
    have hpt_right : ∀ a b : Fin n, (q a).1 < (q b).1 → x ∈ seg (q a) (q b) → x.1 = (q b).1 → x = q b := by
      intro a b hab hm hx_eq
      obtain ⟨_, _, hy⟩ := seg_props hab hm
      exact Prod.ext hx_eq (by rw [hy, hx_eq, lineY_right hab])
    -- Check if `x.1` equals any endpoint's `x`-coordinate first!
    by_cases heq_u1 : x.1 = (q u₁).1
    · have hxu1 : x = q u₁ := hpt_left u₁ v₁ hx1 hm1 heq_u1
      by_cases h12 : u₁ = u₂ ∨ u₁ = v₂
      · exact Or.inl ⟨hxu1, h12⟩
      · exfalso
        push Not at h12
        exact hno_vert_orient u₂ v₂ u₁ h2 hx2 h12.1 h12.2 (hxu1 ▸ hm2)
    · by_cases heq_v1 : x.1 = (q v₁).1
      · have hxv1 : x = q v₁ := hpt_right u₁ v₁ hx1 hm1 heq_v1
        by_cases h12 : v₁ = u₂ ∨ v₁ = v₂
        · exact Or.inr (Or.inl ⟨hxv1, h12⟩)
        · exfalso
          push Not at h12
          exact hno_vert_orient u₂ v₂ v₁ h2 hx2 h12.1 h12.2 (hxv1 ▸ hm2)
      · by_cases heq_u2 : x.1 = (q u₂).1
        · have hxu2 : x = q u₂ := hpt_left u₂ v₂ hx2 hm2 heq_u2
          exfalso
          have hne1 : u₂ ≠ u₁ := fun h => heq_u1 (by rw [heq_u2, h])
          have hne2 : u₂ ≠ v₁ := fun h => heq_v1 (by rw [heq_u2, h])
          exact hno_vert_orient u₁ v₁ u₂ h1 hx1 hne1 hne2 (hxu2 ▸ hm1)
        · by_cases heq_v2 : x.1 = (q v₂).1
          · have hxv2 : x = q v₂ := hpt_right u₂ v₂ hx2 hm2 heq_v2
            exfalso
            have hne1 : v₂ ≠ u₁ := fun h => heq_u1 (by rw [heq_v2, h])
            have hne2 : v₂ ≠ v₁ := fun h => heq_v1 (by rw [heq_v2, h])
            exact hno_vert_orient u₁ v₁ v₂ h1 hx1 hne1 hne2 (hxv2 ▸ hm1)
          · -- STRICTLY INTERIOR crossing: `(q u₁).1 < x.1 < (q v₁).1` and `(q u₂).1 < x.1 < (q v₂).1`!
            -- Only possible if the two edges are IDENTICAL!
            have hu1_lt : (q u₁).1 < x.1 := lt_of_le_of_ne hu1x (Ne.symm heq_u1)
            have hv1_gt : x.1 < (q v₁).1 := lt_of_le_of_ne hv1x heq_v1
            have hu2_lt : (q u₂).1 < x.1 := lt_of_le_of_ne hu2x (Ne.symm heq_u2)
            have hv2_gt : x.1 < (q v₂).1 := lt_of_le_of_ne hv2x heq_v2
            -- Helper for Path vs Left/Right cycle edge strict interior separation
            have hpath_vs_left : ∀ (i : ℕ) (hi : i + 1 < D.m) (c : Fin n × ℕ × ℕ) (hc : c ∈ D.cycles)
                (ha : c.2.1 < D.m),
                (q (D.pathV ⟨i, by omega⟩)).1 < x.1 → x.1 < (q (D.pathV ⟨i + 1, hi⟩)).1 →
                (q (D.pathV ⟨c.2.1, ha⟩)).1 < x.1 → x.1 < (q c.1).1 →
                lineY (q (D.pathV ⟨i, by omega⟩)) (q (D.pathV ⟨i + 1, hi⟩)) x.1 =
                lineY (q (D.pathV ⟨c.2.1, ha⟩)) (q c.1) x.1 → False := by
              intro i hi c hc ha hpi1 hpi2 hcl1 hcl2 hyeq
              have hp := hapex_props c hc
              have hcb := D.cycles_bounds c hc
              simp only [hq_path] at hpi1 hpi2 hyeq
              rw [hq_path] at hcl1
              have hci : c.2.1 = i := by
                by_contra hne
                by_cases hlt' : c.2.1 < i
                · have : (q_path ⟨c.2.1 + 1, by omega⟩).1 ≤ (q_path ⟨i, by omega⟩).1 :=
                    hmono.monotone (show (⟨c.2.1 + 1, by omega⟩ : Fin D.m) ≤ ⟨i, by omega⟩ by
                      change c.2.1 + 1 ≤ i; omega)
                  linarith [hp.2.1]
                · have : (q_path ⟨i + 1, hi⟩).1 ≤ (q_path ⟨c.2.1, by omega⟩).1 :=
                    hmono.monotone (show (⟨i + 1, hi⟩ : Fin D.m) ≤ ⟨c.2.1, by omega⟩ by
                      change i + 1 ≤ c.2.1; omega)
                  linarith [hp.1]
              have heq1 : (⟨c.2.1, by omega⟩ : Fin D.m) = ⟨i, by omega⟩ := Fin.ext hci
              have heq2 : (⟨c.2.1 + 1, by omega⟩ : Fin D.m) = ⟨i + 1, hi⟩ := Fin.ext (by dsimp only; omega)
              have h1 := hp.1; have h2 := hp.2.1; have hmid := hp.2.2.2.2.2.1
              rw [heq1] at h1 hmid hcl1; rw [heq2] at h2 hmid
              have hpi_lt : (q_path ⟨i, by omega⟩).1 < (q_path ⟨i + 1, hi⟩).1 := lt_trans h1 h2
              have hlt_line := lineY_lt_of_endpoints h1 hpi_lt h1 (le_of_lt hcl1) (le_of_lt hcl2)
                (by rw [lineY_left h1, lineY_left hpi_lt])
                (by rw [lineY_right h1]; exact le_of_lt hmid)
                (Or.inl ⟨hcl1, by rw [lineY_right h1]; exact hmid⟩)
              rw [heq1] at hyeq
              linarith
            have hpath_vs_right : ∀ (i : ℕ) (hi : i + 1 < D.m) (c : Fin n × ℕ × ℕ) (hc : c ∈ D.cycles)
                (hb : c.2.2 < D.m),
                (q (D.pathV ⟨i, by omega⟩)).1 < x.1 → x.1 < (q (D.pathV ⟨i + 1, hi⟩)).1 →
                (q c.1).1 < x.1 → x.1 < (q (D.pathV ⟨c.2.2, hb⟩)).1 →
                lineY (q (D.pathV ⟨i, by omega⟩)) (q (D.pathV ⟨i + 1, hi⟩)) x.1 =
                lineY (q c.1) (q (D.pathV ⟨c.2.2, hb⟩)) x.1 → False := by
              intro i hi c hc hb hpi1 hpi2 hcr1 hcr2 hyeq
              have hp := hapex_props c hc
              have hcb := D.cycles_bounds c hc
              simp only [hq_path] at hpi1 hpi2 hyeq
              rw [hq_path] at hcr2
              have hi_ge : c.2.1 ≤ i := by
                by_contra hlt'
                have : (q_path ⟨i + 1, hi⟩).1 ≤ (q_path ⟨c.2.1, by omega⟩).1 :=
                  hmono.monotone (show (⟨i + 1, hi⟩ : Fin D.m) ≤ ⟨c.2.1, by omega⟩ by
                    change i + 1 ≤ c.2.1; omega)
                linarith [hp.1]
              have hi_lt : i < c.2.2 := by
                by_contra hge'
                have : (q_path ⟨c.2.2, hb⟩).1 ≤ (q_path ⟨i, by omega⟩).1 :=
                  hmono.monotone (show (⟨c.2.2, hb⟩ : Fin D.m) ≤ ⟨i, by omega⟩ by
                    change c.2.2 ≤ i; omega)
                linarith
              have hwb : (q c.1).1 < (q_path ⟨c.2.2, hb⟩).1 := lt_trans hcr1 hcr2
              have hpi_lt : (q_path ⟨i, by omega⟩).1 < (q_path ⟨i + 1, hi⟩).1 := lt_trans hpi1 hpi2
              by_cases hia : i = c.2.1
              · -- Overlap on `[x_w, x_{a+1}]`!
                have heq1 : (⟨c.2.1, by omega⟩ : Fin D.m) = ⟨i, by omega⟩ := Fin.ext hia.symm
                have heq2 : (⟨c.2.1 + 1, by omega⟩ : Fin D.m) = ⟨i + 1, hi⟩ := Fin.ext (by dsimp only; omega)
                have hxw_lt : (q c.1).1 < (q_path ⟨i + 1, hi⟩).1 := by rw [← heq2]; exact hp.2.1
                have hL_lt : lineY (q c.1) (q_path ⟨c.2.2, hb⟩) (q c.1).1 <
                    lineY (q_path ⟨i, by omega⟩) (q_path ⟨i + 1, hi⟩) (q c.1).1 := by
                  rw [lineY_left hwb, ← heq1, ← heq2]; exact hp.2.2.2.2.2.1
                have hR_le : lineY (q c.1) (q_path ⟨c.2.2, hb⟩) (q_path ⟨i + 1, hi⟩).1 ≤
                    lineY (q_path ⟨i, by omega⟩) (q_path ⟨i + 1, hi⟩) (q_path ⟨i + 1, hi⟩).1 := by
                  rw [lineY_right hpi_lt]
                  by_cases hi1b : i + 1 = c.2.2
                  · have : (⟨i + 1, hi⟩ : Fin D.m) = ⟨c.2.2, hb⟩ := Fin.ext hi1b
                    rw [this, lineY_right hwb]
                  · exact le_of_lt (hp.2.2.2.2.2.2 ⟨i + 1, hi⟩ (by dsimp only; omega) (by dsimp only; omega))
                have hlt_line := lineY_lt_of_endpoints hwb hpi_lt hxw_lt (le_of_lt hcr1) (le_of_lt hpi2)
                  (le_of_lt hL_lt) hR_le (Or.inr ⟨hpi2, hL_lt⟩)
                linarith
              · -- `c.2.1 < i < c.2.2`: overlap on `[x_i, x_{i+1}]`!
                have hL_lt : lineY (q c.1) (q_path ⟨c.2.2, hb⟩) (q_path ⟨i, by omega⟩).1 <
                    lineY (q_path ⟨i, by omega⟩) (q_path ⟨i + 1, hi⟩) (q_path ⟨i, by omega⟩).1 := by
                  rw [lineY_left hpi_lt]
                  exact hp.2.2.2.2.2.2 ⟨i, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
                have hR_le : lineY (q c.1) (q_path ⟨c.2.2, hb⟩) (q_path ⟨i + 1, hi⟩).1 ≤
                    lineY (q_path ⟨i, by omega⟩) (q_path ⟨i + 1, hi⟩) (q_path ⟨i + 1, hi⟩).1 := by
                  rw [lineY_right hpi_lt]
                  by_cases hi1b : i + 1 = c.2.2
                  · have : (⟨i + 1, hi⟩ : Fin D.m) = ⟨c.2.2, hb⟩ := Fin.ext hi1b
                    rw [this, lineY_right hwb]
                  · exact le_of_lt (hp.2.2.2.2.2.2 ⟨i + 1, hi⟩ (by dsimp only; omega) (by dsimp only; omega))
                have hlt_line := lineY_lt_of_endpoints hwb hpi_lt hpi_lt (le_of_lt hpi1) (le_of_lt hpi2)
                  (le_of_lt hL_lt) hR_le (Or.inr ⟨hpi2, hL_lt⟩)
                linarith
            -- Helper: two different cycle edges cannot share an interior `x`-coordinate!
            have hdiff_cyc_x : ∀ (c₁ c₂ : Fin n × ℕ × ℕ) (hc₁ : c₁ ∈ D.cycles) (hc₂ : c₂ ∈ D.cycles),
                c₁ ≠ c₂ →
                let h₁ := D.cycles_bounds c₁ hc₁
                let h₂ := D.cycles_bounds c₂ hc₂
                (q_path ⟨c₁.2.1, by omega⟩).1 < x.1 → x.1 < (q_path ⟨c₁.2.2, h₁.2⟩).1 →
                (q_path ⟨c₂.2.1, by omega⟩).1 < x.1 → x.1 < (q_path ⟨c₂.2.2, h₂.2⟩).1 → False := by
              intro c₁ c₂ hc₁ hc₂ hne h₁ h₂ ha1 hb1 ha2 hb2
              obtain ⟨i₁, hi₁, heq₁⟩ := List.getElem_of_mem hc₁
              obtain ⟨i₂, hi₂, heq₂⟩ := List.getElem_of_mem hc₂
              have hi_ne : (⟨i₁, hi₁⟩ : Fin D.cycles.length) ≠ ⟨i₂, hi₂⟩ := by
                intro h; apply hne
                have : i₁ = i₂ := congrArg Fin.val h
                subst this; exact heq₁.symm.trans heq₂
              have hdisj := D.cycles_disj_int ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hi_ne
              rw [heq₁, heq₂] at hdisj
              rcases hdisj with h12 | h21
              · have : (q_path ⟨c₁.2.2, h₁.2⟩).1 ≤ (q_path ⟨c₂.2.1, by omega⟩).1 :=
                  hmono.monotone (show (⟨c₁.2.2, h₁.2⟩ : Fin D.m) ≤ ⟨c₂.2.1, by omega⟩ by
                    change c₁.2.2 ≤ c₂.2.1; omega)
                linarith
              · have : (q_path ⟨c₂.2.2, h₂.2⟩).1 ≤ (q_path ⟨c₁.2.1, by omega⟩).1 :=
                  hmono.monotone (show (⟨c₂.2.2, h₂.2⟩ : Fin D.m) ≤ ⟨c₁.2.1, by omega⟩ by
                    change c₂.2.2 ≤ c₁.2.1; omega)
                linarith
            rcases hEdgeClassify u₁ v₁ h1 hx1 with ⟨i₁, hi₁, rfl, rfl⟩ | ⟨c₁, hc₁, ha₁, rfl, rfl⟩ | ⟨c₁, hc₁, hb₁, rfl, rfl⟩ <;>
            rcases hEdgeClassify u₂ v₂ h2 hx2 with ⟨i₂, hi₂, rfl, rfl⟩ | ⟨c₂, hc₂, ha₂, rfl, rfl⟩ | ⟨c₂, hc₂, hb₂, rfl, rfl⟩
            · -- Path vs Path
              have hi_eq : i₁ = i₂ := by
                rw [hq_path] at hu1_lt hv1_gt hu2_lt hv2_gt
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have : (q_path ⟨i₁ + 1, hi₁⟩).1 ≤ (q_path ⟨i₂, by omega⟩).1 :=
                    hmono.monotone (show (⟨i₁ + 1, hi₁⟩ : Fin D.m) ≤ ⟨i₂, by omega⟩ by
                      change i₁ + 1 ≤ i₂; omega)
                  linarith
                · have : (q_path ⟨i₂ + 1, hi₂⟩).1 ≤ (q_path ⟨i₁, by omega⟩).1 :=
                    hmono.monotone (show (⟨i₂ + 1, hi₂⟩ : Fin D.m) ≤ ⟨i₁, by omega⟩ by
                      change i₂ + 1 ≤ i₁; omega)
                  linarith
              subst hi_eq
              exact Or.inr (Or.inr rfl)
            · -- Path vs Left
              exact (hpath_vs_left i₁ hi₁ c₂ hc₂ ha₂ hu1_lt hv1_gt hu2_lt hv2_gt (hy1.symm.trans hy2)).elim
            · -- Path vs Right
              exact (hpath_vs_right i₁ hi₁ c₂ hc₂ hb₂ hu1_lt hv1_gt hu2_lt hv2_gt (hy1.symm.trans hy2)).elim
            · -- Left vs Path
              exact (hpath_vs_left i₂ hi₂ c₁ hc₁ ha₁ hu2_lt hv2_gt hu1_lt hv1_gt (hy2.symm.trans hy1)).elim
            · -- Left vs Left
              by_cases heq : c₁ = c₂
              · subst heq; exact Or.inr (Or.inr rfl)
              · exfalso
                have hp₁ := hapex_props c₁ hc₁; have hp₂ := hapex_props c₂ hc₂
                have hb₁ := D.cycles_bounds c₁ hc₁; have hb₂ := D.cycles_bounds c₂ hc₂
                have h1b : (q c₁.1).1 < (q_path ⟨c₁.2.2, hb₁.2⟩).1 :=
                  lt_of_lt_of_le hp₁.2.1 (hmono.monotone (show (⟨c₁.2.1 + 1, by omega⟩ : Fin D.m) ≤ ⟨c₁.2.2, hb₁.2⟩ by
                    change c₁.2.1 + 1 ≤ c₁.2.2; omega))
                have h2b : (q c₂.1).1 < (q_path ⟨c₂.2.2, hb₂.2⟩).1 :=
                  lt_of_lt_of_le hp₂.2.1 (hmono.monotone (show (⟨c₂.2.1 + 1, by omega⟩ : Fin D.m) ≤ ⟨c₂.2.2, hb₂.2⟩ by
                    change c₂.2.1 + 1 ≤ c₂.2.2; omega))
                rw [hq_path] at hu1_lt hu2_lt
                exact hdiff_cyc_x c₁ c₂ hc₁ hc₂ heq hu1_lt (lt_trans hv1_gt h1b) hu2_lt (lt_trans hv2_gt h2b)
            · -- Left vs Right
              by_cases heq : c₁ = c₂
              · subst heq; linarith
              · exfalso
                have hp₁ := hapex_props c₁ hc₁; have hp₂ := hapex_props c₂ hc₂
                have hb₁ := D.cycles_bounds c₁ hc₁; have hb₂ := D.cycles_bounds c₂ hc₂
                have h1b : (q c₁.1).1 < (q_path ⟨c₁.2.2, hb₁.2⟩).1 :=
                  lt_of_lt_of_le hp₁.2.1 (hmono.monotone (show (⟨c₁.2.1 + 1, by omega⟩ : Fin D.m) ≤ ⟨c₁.2.2, hb₁.2⟩ by
                    change c₁.2.1 + 1 ≤ c₁.2.2; omega))
                rw [hq_path] at hu1_lt hv2_gt
                exact hdiff_cyc_x c₁ c₂ hc₁ hc₂ heq hu1_lt (lt_trans hv1_gt h1b) (lt_trans hp₂.1 hu2_lt) hv2_gt
            · -- Right vs Path
              exact (hpath_vs_right i₂ hi₂ c₁ hc₁ hb₁ hu2_lt hv2_gt hu1_lt hv1_gt (hy2.symm.trans hy1)).elim
            · -- Right vs Left
              by_cases heq : c₁ = c₂
              · subst heq; linarith
              · exfalso
                have hp₁ := hapex_props c₁ hc₁; have hp₂ := hapex_props c₂ hc₂
                have hb₁ := D.cycles_bounds c₁ hc₁; have hb₂ := D.cycles_bounds c₂ hc₂
                have h2b : (q c₂.1).1 < (q_path ⟨c₂.2.2, hb₂.2⟩).1 :=
                  lt_of_lt_of_le hp₂.2.1 (hmono.monotone (show (⟨c₂.2.1 + 1, by omega⟩ : Fin D.m) ≤ ⟨c₂.2.2, hb₂.2⟩ by
                    change c₂.2.1 + 1 ≤ c₂.2.2; omega))
                rw [hq_path] at hv1_gt hu2_lt
                exact hdiff_cyc_x c₁ c₂ hc₁ hc₂ heq (lt_trans hp₁.1 hu1_lt) hv1_gt hu2_lt (lt_trans hv2_gt h2b)
            · -- Right vs Right
              by_cases heq : c₁ = c₂
              · subst heq; exact Or.inr (Or.inr rfl)
              · exfalso
                have hp₁ := hapex_props c₁ hc₁; have hp₂ := hapex_props c₂ hc₂
                rw [hq_path] at hv1_gt hv2_gt
                exact hdiff_cyc_x c₁ c₂ hc₁ hc₂ heq (lt_trans hp₁.1 hu1_lt) hv1_gt (lt_trans hp₂.1 hu2_lt) hv2_gt
  -- Assemble `IsPlaneDrawing G q` handling both orientations of each edge!
  refine ⟨q, ⟨hq_inj, ?_, ?_⟩, hq_path⟩
  · intro u v w hadj hwu hwv
    have hne : (q u).1 ≠ (q v).1 := fun h => G.loopless.irrefl u (hqx_inj h ▸ hadj)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno_vert_orient u v w hadj hlt hwu hwv
    · rw [seg_symm]
      exact hno_vert_orient v u w hadj.symm hgt hwv hwu
  · intro u₁ v₁ u₂ v₂ h1 h2 x hm1 hm2
    have hne1 : (q u₁).1 ≠ (q v₁).1 := fun h => G.loopless.irrefl u₁ (hqx_inj h ▸ h1)
    have hne2 : (q u₂).1 ≠ (q v₂).1 := fun h => G.loopless.irrefl u₂ (hqx_inj h ▸ h2)
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1 <;> rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
    · exact hedge_orient u₁ v₁ u₂ v₂ h1 h2 hlt1 hlt2 x hm1 hm2
    · rw [seg_symm (q u₂) (q v₂)] at hm2
      have hres := hedge_orient u₁ v₁ v₂ u₂ h1 h2.symm hlt1 hgt2 x hm1 hm2
      rcases hres with ⟨hx, h⟩ | ⟨hx, h⟩ | heq
      · exact Or.inl ⟨hx, h.symm⟩
      · exact Or.inr (Or.inl ⟨hx, h.symm⟩)
      · exact Or.inr (Or.inr (by rw [heq, Finset.pair_comm]))
    · rw [seg_symm (q u₁) (q v₁)] at hm1
      have hres := hedge_orient v₁ u₁ u₂ v₂ h1.symm h2 hgt1 hlt2 x hm1 hm2
      rcases hres with ⟨hx, h⟩ | ⟨hx, h⟩ | heq
      · exact Or.inr (Or.inl ⟨hx, h⟩)
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (Or.inr (by rw [Finset.pair_comm u₁ v₁]; exact heq))
    · rw [seg_symm (q u₁) (q v₁)] at hm1
      rw [seg_symm (q u₂) (q v₂)] at hm2
      have hres := hedge_orient v₁ u₁ v₂ u₂ h1.symm h2.symm hgt1 hgt2 x hm1 hm2
      rcases hres with ⟨hx, h⟩ | ⟨hx, h⟩ | heq
      · exact Or.inr (Or.inl ⟨hx, h.symm⟩)
      · exact Or.inl ⟨hx, h.symm⟩
      · exact Or.inr (Or.inr (by rw [Finset.pair_comm u₁ v₁, heq, Finset.pair_comm]))

end PlaneDrawingConstruction

open Classical in
theorem main_proof :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v : Fin n, (Finset.univ.filter (fun u : Fin n => G.Adj v u)).card ≤ 2) →
      ∀ (p : Fin n → ℝ × ℝ), Function.Injective p →
        ∃ q : Fin n → ℝ × ℝ,
          IsPlaneDrawing G q ∧
          Real.sqrt ((2 * (n : ℝ)) / 3) ≤
            ((Finset.univ.filter (fun v : Fin n => q v = p v)).card : ℝ) := by
  intro n G _ hdeg p hp
  by_cases hn : n = 0
  · subst hn
    refine ⟨p, ⟨hp, fun u => Fin.elim0 u, fun u => Fin.elim0 u⟩, ?_⟩
    simp
  · obtain ⟨D⟩ := exists_polyline_decomp G hdeg
    have hm_pos : 0 < D.m := by have := D.hm; omega
    obtain ⟨s, hs_inj⟩ := exists_injective_shear p hp
    let p₁ : Fin n → ℝ × ℝ := fun v => shear s (p v)
    let f : Fin D.m → ℝ := fun i => (p₁ (D.pathV i)).1
    have hf_inj : Function.Injective f := fun i j hij => D.pathV_inj (hs_inj hij)
    obtain ⟨dir, F, hF_sq, hF_mono⟩ := erdos_szekeres f hf_inj
    have hF_ne : F.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.card_empty] at hF_sq
      omega
    -- Apply horizontal reflection if `dir = false` so `x`-coordinates on `F` are strictly increasing
    let reflFlag (pt : ℝ × ℝ) : ℝ × ℝ := if dir then pt else xRefl pt
    have hrefl_invol : ∀ pt : ℝ × ℝ, reflFlag (reflFlag pt) = pt := by
      intro pt; cases dir <;> simp [reflFlag, xRefl_invol]
    let p₂ : Fin n → ℝ × ℝ := fun v => reflFlag (p₁ v)
    have hF_inc : ∀ i ∈ F, ∀ j ∈ F, i < j → (p₂ (D.pathV i)).1 < (p₂ (D.pathV j)).1 := by
      intro i hi j hj hij
      have hm := hF_mono i hi j hj hij
      cases dir with
      | true => simpa [p₂, reflFlag, f] using hm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hm
        simp only [p₂, reflFlag, Bool.false_eq_true, ↓reduceIte, xRefl]
        linarith
    obtain ⟨q_path, hq_fix, hq_mono⟩ := extend_monotone_polyline (fun i => p₂ (D.pathV i)) F hF_ne hF_inc
    obtain ⟨q₂, hq₂_plane, hq₂_path⟩ := place_cycle_apexes G D q_path hq_mono
    -- Undo reflection and shear to get `q : Fin n → ℝ × ℝ`
    let q₁ : Fin n → ℝ × ℝ := fun v => reflFlag (q₂ v)
    let q : Fin n → ℝ × ℝ := fun v => shear (-s) (q₁ v)
    have hq₁_plane : IsPlaneDrawing G q₁ := by
      cases dir with
      | true => simpa [q₁, reflFlag] using hq₂_plane
      | false =>
        apply isPlaneDrawing_of_xRefl
        have : (fun v => xRefl (q₁ v)) = q₂ := by
          funext v; simp [q₁, reflFlag, xRefl_invol]
        rwa [this]
    have hq_plane : IsPlaneDrawing G q := by
      apply isPlaneDrawing_of_shear G s
      have : (fun v => shear s (q v)) = q₁ := by
        funext v; simp [q, shear_neg_right]
      rwa [this]
    refine ⟨q, hq_plane, ?_⟩
    -- Count fixed vertices: every `D.pathV i` for `i ∈ F` is fixed!
    have hfix_sub : F.image D.pathV ⊆ Finset.univ.filter (fun v : Fin n => q v = p v) := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨i, hiF, rfl⟩ := hv
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [q, q₁, hq₂_path i, hq_fix i hiF, p₂, hrefl_invol, p₁, shear_neg_left]
    have hcard_ge : F.card ≤ (Finset.univ.filter (fun v : Fin n => q v = p v)).card := by
      have h1 := Finset.card_le_card hfix_sub
      rwa [Finset.card_image_of_injective F D.pathV_inj] at h1
    have hsq : (2 * (n : ℝ)) / 3 ≤ ((Finset.univ.filter (fun v : Fin n => q v = p v)).card : ℝ) ^ 2 := by
      have hnat : 2 * n ≤ 3 * (Finset.univ.filter (fun v : Fin n => q v = p v)).card ^ 2 := by
        have h1 : D.m ≤ (Finset.univ.filter (fun v : Fin n => q v = p v)).card ^ 2 :=
          le_trans hF_sq (Nat.pow_le_pow_left hcard_ge 2)
        have h2 := D.hm
        omega
      have hreal : (2 * (n : ℝ)) ≤ 3 * ((Finset.univ.filter (fun v : Fin n => q v = p v)).card : ℝ) ^ 2 := by
        exact_mod_cast hnat
      linarith
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, hsq⟩

end OMA.S_e_untangling_exponent

theorem OMA.solution : type_of% @OMA.S_e_untangling_exponent.main :=
  OMA.S_e_untangling_exponent.main_proof

