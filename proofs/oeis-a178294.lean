import OMAStatements.S_oeis_a178294

-- Credit: @xor2k
-- Credit: @KoaOkano
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A178294
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/19415

/- Count ordered collinear triples for any finite alphabet embedded in the
   rationals. Each nonconstant coordinate determines the same affine ratio.
   For each ratio the coordinate choices are independent. -/

open Finset

namespace OMA.GridTriples
variable {α : Type} [DecidableEq α] [Fintype α] {n : ℕ}

private abbrev T (α : Type) := α × α × α
private abbrev P (α : Type) (n : ℕ) := Fin n → α
private def pts (t : T α) : Finset α := {t.1, t.2.1, t.2.2}

private lemma six (s : Finset α) (hs : s.card = 3) :
    ((univ : Finset (T α)).filter fun t => pts t = s).card = 6 := by
  obtain ⟨x,y,z,h,k,l,rfl⟩ := card_eq_three.mp hs
  have eq : ((univ : Finset (T α)).filter fun t => pts t = {x,y,z}) =
      {(x,y,z), (x,z,y), (y,x,z), (y,z,x), (z,x,y), (z,y,x)} := by
    ext ⟨a,b,c⟩
    rw [mem_filter]
    simp only [mem_univ, true_and, pts, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · intro e
      have he := fun u => (Finset.ext_iff.mp e u)
      simp only [mem_insert, mem_singleton] at he
      have := he x
      have := he y
      have := he z
      grind
    · intro e
      ext u
      simp only [mem_insert, mem_singleton]
      grind
  rw [eq]
  simp [h, h.symm, k, k.symm, l, l.symm]

private def rows (f : α → ℚ) (r : ℚ) : Finset (T α) :=
  univ.filter fun a => f a.1 - f a.2.1 = r * (f a.2.2 - f a.2.1)

private def fits (f : α → ℚ) (r : ℚ) (x y z : P α n) : Prop :=
  ∀ i, f (x i) - f (y i) = r * (f (z i) - f (y i))

private def choices (f : α → ℚ) (n : ℕ) (r : ℚ) : Finset (T (P α n)) :=
  (Fintype.piFinset (fun _ : Fin n => rows f r)).image
    (fun a => (fun i => (a i).1, fun i => (a i).2.1, fun i => (a i).2.2))

private lemma mem_choices (f : α → ℚ) (r : ℚ) (x y z : P α n) :
    (x,y,z) ∈ choices f n r ↔ fits f r x y z := by
  simp only [choices, mem_image, Fintype.mem_piFinset, rows, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    exact ha
  · exact fun h => ⟨fun i => (x i,y i,z i), h, rfl⟩

private lemma card_choices (f : α → ℚ) (r : ℚ) (n : ℕ) :
    (choices f n r).card = (rows f r).card ^ n := by
  unfold choices
  rw [card_image_of_injective, Fintype.card_piFinset_const]
  intro a b h
  simp only [Prod.mk.injEq, funext_iff] at h
  exact funext fun i => Prod.ext (h.1 i) (Prod.ext (h.2.1 i) (h.2.2 i))

private def diag (α : Type) [DecidableEq α] [Fintype α] (n : ℕ) : Finset (T (P α n)) :=
  univ.image fun x => (x,x,x)

private def family (f : α → ℚ) (n : ℕ) (r : ℚ) := choices f n r \ diag α n

private lemma mem_family {f : α → ℚ} (hf : Function.Injective f)
    (r : ℚ) (x y z : P α n) :
    (x,y,z) ∈ family f n r ↔ fits f r x y z ∧ y ≠ z := by
  rw [family, mem_sdiff, mem_choices]
  simp only [diag, mem_image, mem_univ, true_and, Prod.mk.injEq]
  refine and_congr_right fun h => ?_
  constructor
  · rintro ne rfl
    have : x = y := funext fun i => hf (by simpa [sub_eq_zero] using h i)
    exact (ne ⟨x,rfl,this,this⟩).elim
  · grind

private lemma card_family (f : α → ℚ) (r : ℚ) (n : ℕ) :
    (family f n r).card + Fintype.card α ^ n = (rows f r).card ^ n := by
  have hs : diag α n ⊆ choices f n r := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact (mem_choices _ _ _ _ _).mpr fun i => by simp
  have hd : (diag α n).card = Fintype.card α ^ n := by
    unfold diag
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    simp [P]
  rw [← hd, ← card_choices]
  exact card_sdiff_add_card_eq_card hs

private noncomputable def realPt (f : α → ℚ) (x : P α n) : Fin n → ℝ := fun i => (f (x i) : ℝ)

omit [DecidableEq α] [Fintype α] in
private lemma real_inj {f : α → ℚ} (hf : Function.Injective f) :
    Function.Injective (realPt (n := n) f) := by
  intro x y h
  exact funext fun i => hf (Rat.cast_injective (α := ℝ) (congrFun h i))

omit [DecidableEq α] [Fintype α] in
private lemma ratio_unique {f : α → ℚ} (hf : Function.Injective f) {r s : ℚ}
    {x y z : P α n} (hne : y ≠ z) (hr : fits f r x y z) (hs : fits f s x y z) : r = s := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact mul_right_cancel₀ (sub_ne_zero.mpr (hf.ne hi.symm)) ((hr i).symm.trans (hs i))

private lemma characterize {f : α → ℚ} (hf : Function.Injective f) (S : Finset ℚ)
    (hs : ∀ r ∈ S, r ≠ 0 ∧ r ≠ 1)
    (hc : ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c → (f a - f b) / (f c - f b) ∈ S)
    (x y z : P α n) :
    (x,y,z) ∈ S.biUnion (family f n) ↔
      ({x,y,z} : Finset (P α n)).card = 3 ∧
      Collinear ℝ {realPt f x, realPt f y, realPt f z} := by
  simp only [mem_biUnion, mem_family hf]
  constructor
  · rintro ⟨r,hr,h,hne⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hd := sub_ne_zero.mpr (hf.ne hi.symm)
    have hxy : x ≠ y := by
      rintro rfl
      exact mul_ne_zero (hs r hr).1 hd ((h i).symm.trans (sub_self _))
    have hxz : x ≠ z := by
      rintro rfl
      exact (hs r hr).2 (mul_right_cancel₀ hd ((h i).symm.trans (one_mul _).symm))
    refine ⟨card_eq_three.mpr ⟨_,_,_,hxy,hxz,hne,rfl⟩, collinear_insert_of_mem_affineSpan_pair ?_⟩
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(r : ℝ), funext fun j => ?_⟩
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, realPt]
    exact eq_sub_iff_add_eq.mp (by exact_mod_cast h j :
      (f (x j) : ℝ) - ↑(f (y j)) = ↑r * (↑(f (z j)) - ↑(f (y j)))).symm
  · rintro ⟨hcard, h⟩
    have hxy : x ≠ y := fun e => by subst y; simp [card_insert_eq_ite] at hcard; split at hcard <;> omega
    have hxz : x ≠ z := fun e => by subst z; simp [card_insert_eq_ite] at hcard; split at hcard <;> omega
    have hyz : y ≠ z := fun e => by subst z; simp [card_insert_eq_ite] at hcard; split at hcard <;> omega
    obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
      (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ((real_inj hf).ne hyz) (p₃ := realPt f x))
    have eq (j : Fin n) : (f (x j) : ℝ) - ↑(f (y j)) = r * (↑(f (z j)) - ↑(f (y j))) := by
      have hv := congrFun hr j
      simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, realPt] at hv
      exact (eq_sub_iff_add_eq.mpr hv).symm
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hyz
    let q := (f (x i) - f (y i)) / (f (z i) - f (y i))
    have he : (q : ℝ) = r := by
      unfold q
      push_cast
      exact (div_eq_iff (sub_ne_zero.mpr (Rat.cast_injective.ne (hf.ne hi.symm)))).mpr (eq i)
    rw [← he] at eq
    have hq : fits f q x y z := fun j => by exact_mod_cast eq j
    have hq0 : q ≠ 0 := fun e => hxy (funext fun j => hf (by simpa [e, sub_eq_zero] using hq j))
    have hq1 : q ≠ 1 := fun e => hxz (funext fun j => hf (by simpa [e] using hq j))
    refine ⟨q, hc _ _ _ ?_ ?_ hi, hq, hyz⟩
    · exact fun e => hq0 (by simp [q, e])
    · exact fun e => hq1 (by simp [q, e, sub_ne_zero.mpr (hf.ne hi.symm)])

private theorem count_grid {f : α → ℚ} (hf : Function.Injective f) (S : Finset ℚ)
    (hs : ∀ r ∈ S, r ≠ 0 ∧ r ≠ 1)
    (hc : ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c → (f a - f b) / (f c - f b) ∈ S)
    (n : ℕ) :
    6 * {s : Finset (P α n) | s.card = 3 ∧ Collinear ℝ (realPt f '' (s : Set (P α n)))}.ncard +
      S.card * Fintype.card α ^ n = ∑ r ∈ S, (rows f r).card ^ n := by
  classical
  let G : Finset (Finset (P α n)) :=
    univ.filter fun s => s.card = 3 ∧ Collinear ℝ (realPt f '' (s : Set (P α n)))
  let U := S.biUnion (family f n)
  have hu (t : T (P α n)) : t ∈ U ↔ pts t ∈ G := by
    rcases t with ⟨x,y,z⟩
    simp [U, G, pts, Set.image_insert_eq, characterize hf S hs hc]
  have decomp : U.card = 6 * G.card := by
    have hm : (U : Set _).MapsTo pts (G : Set _) := fun t h => (hu t).mp h
    rw [card_eq_sum_card_fiberwise hm]
    calc
      _ = ∑ _ ∈ G, 6 := by
        refine sum_congr rfl fun s h => ?_
        have he : {t ∈ U | pts t = s} = ((univ : Finset (T (P α n))).filter fun t => pts t = s) := by
          ext t
          simp [hu]
          grind
        rw [he]
        exact six s (mem_filter.mp h).2.1
      _ = _ := by simp [mul_comm]
  have hd : (S : Set ℚ).PairwiseDisjoint (family f n) := by
    intro r _ s _ h
    rw [Function.onFun, disjoint_left]
    rintro ⟨x,y,z⟩ hr ht
    obtain ⟨he, hn⟩ := (mem_family hf _ _ _ _).mp hr
    exact h (ratio_unique hf hn he ((mem_family hf _ _ _ _).mp ht).1)
  have hG : {s : Finset (P α n) | s.card = 3 ∧ Collinear ℝ (realPt f '' (s : Set (P α n)))} =
      (G : Set _) := by ext; simp [G]
  rw [hG, Set.ncard_coe_finset, ← decomp]
  unfold U
  rw [card_biUnion hd]
  simp_rw [← card_family f _ n]
  rw [sum_add_distrib]
  simp

private def slopes : List ℚ := [-1, 2, 1/2, -2, -1/2, 1/3, 2/3, 3/2, 3]
private def val (x : Fin 4) : ℚ := (x.val : ℚ)

private lemma complete4 :
    ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      (val a - val b) / (val c - val b) ∈ slopes.toFinset := by
  decide +kernel

set_option maxRecDepth 4000 in
private lemma tally :
    slopes.map (fun r => (rows val r).card) = [8,8,8,6,6,6,6,6,6] := by
  decide +kernel

private lemma count4 (n : ℕ) :
    6 * {s : Finset (P (Fin 4) n) | s.card = 3 ∧
      Collinear ℝ (realPt val '' (s : Set (P (Fin 4) n)))}.ncard + 9 * 4 ^ n =
      3 * 8 ^ n + 6 * 6 ^ n := by
  have hi : Function.Injective val := fun a b e => Fin.ext (Nat.cast_injective (R := ℚ) e)
  have hs : ∀ r ∈ slopes.toFinset, r ≠ 0 ∧ r ≠ 1 := by decide +kernel
  have no : slopes.Nodup := by decide +kernel
  have h := count_grid hi slopes.toFinset hs complete4 n
  rw [Fintype.card_fin, show slopes.toFinset.card = 9 by decide +kernel, List.sum_toFinset _ no] at h
  have e : slopes.map (fun r => (rows val r).card ^ n) =
      (slopes.map (fun r => (rows val r).card)).map (· ^ n) := by rw [List.map_map]; rfl
  rw [e, tally] at h
  rw [h]
  simp
  ring

open OMA.S_oeis_a178294 PowerSeries

private lemma closed (n : ℕ) : 2 * (a n : ℤ) = 8 ^ n - 3 * 4 ^ n + 2 * 6 ^ n := by
  have h : 6 * a n + 9 * 4 ^ n = 3 * 8 ^ n + 6 * 6 ^ n := by
    have he : realPt (n := n) val = toReal := by
      funext x i
      simp [realPt, val, toReal]
    have t := count4 n
    rw [he] at t
    exact t
  have g : 6 * (a n : ℤ) + 9 * 4 ^ n = 3 * 8 ^ n + 6 * 6 ^ n := by exact_mod_cast h
  linarith

private noncomputable def geo (r : ℚ) : PowerSeries ℚ := mk fun n => r ^ n

private lemma geo_mul (r : ℚ) : geo r * (C r * X - 1) = -1 := by
  rw [mul_comm, sub_mul, mul_assoc, one_mul]
  ext n
  rw [map_sub, coeff_C_mul, map_neg, coeff_one]
  cases n with
  | zero => simp [geo, coeff_zero_eq_constantCoeff]
  | succ n => rw [coeff_succ_X_mul]; simp [geo, pow_succ', sub_self]

end OMA.GridTriples

open OMA.GridTriples OMA.S_oeis_a178294 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a178294.main := by
  refine ⟨closed, ?_, ?_⟩
  · intro n hn
    obtain ⟨m,rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
      Nat.add_sub_cancel]
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    linear_combination closed (m+3) - 18 * closed (m+2) + 104 * closed (m+1) - 192 * closed m
  · let A := mk fun n => (a n : ℚ)
    have ha : 2 * A = geo 8 - 3 * geo 4 + 2 * geo 6 := by
      ext n
      rw [map_add, map_sub, ← map_ofNat C 2, ← map_ofNat C 3,
        coeff_C_mul, coeff_C_mul, coeff_C_mul]
      unfold A geo
      simp only [coeff_mk]
      simpa using congrArg (Int.castRingHom ℚ) (closed n)
    have h2 : (2 : PowerSeries ℚ) ≠ 0 := by
      rw [← map_ofNat C 2]
      intro e
      have := congrArg constantCoeff e
      norm_num at this
    have h6 := geo_mul 6
    have h8 := geo_mul 8
    have h4 := geo_mul 4
    rw [map_ofNat] at h6 h8 h4
    rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    apply mul_left_cancel₀ h2
    change 2 * (A * _) = _
    linear_combination (6*X-1)*(8*X-1)*(4*X-1) * ha + (6*X-1)*(4*X-1) * h8 -
      3*(6*X-1)*(8*X-1) * h4 + 2*(8*X-1)*(4*X-1) * h6
