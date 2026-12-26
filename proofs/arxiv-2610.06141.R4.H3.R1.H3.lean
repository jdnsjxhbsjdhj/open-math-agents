import OMAReductions.R_arxiv_2610_06141_R4_H3_R1

/-!
Simultaneous clipping at 14/15.

The weighted selection and splitting strategy comes from B. Deregowska and
B. Lewandowska, "Linear Stability in the Finite-Dimensional Pλ Problem near
λ=1", arXiv:2612.13590, Lemma 3.1 and Theorem 3.1. Here the splitting test
uses simultaneous coordinate peaks. A quadratic estimate on the active
blocks bounds their combined excess, including when three or more contribute.
-/

open Finset Matrix
open scoped BigOperators Matrix
namespace FrameClip
noncomputable section

-- Obtain the contact representation by maximizing a weighted Gram determinant.
open Filter Topology
variable {N d : ℕ}

private def gram (r : Fin N → Fin d → ℝ) (a : Fin N → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j, ((d : ℝ) * a j) • vecMulVec (r j) (r j)

private lemma gram_eval (r : Fin N → Fin d → ℝ) (a : Fin N → ℝ) (x y : Fin d → ℝ) :
    x ⬝ᵥ (gram r a *ᵥ y) = ∑ j, (d : ℝ) * a j * (r j ⬝ᵥ x) * (r j ⬝ᵥ y) := by
  rw [gram, sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_mulVec, vecMulVec_mulVec, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, op_smul_eq_mul, dotProduct_comm x]
  ring

private lemma gram_pos (r : Fin N → Fin d → ℝ) (hd : 0 < d) (a : Fin N → ℝ)
    (ha : ∀ i, 0 < a i) (hr : ∀ x, (∀ j, r j ⬝ᵥ x = 0) → x = 0) :
    0 < (gram r a).det := by
  apply PosDef.det_pos
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · apply IsHermitian.ext
    intro i j
    simp only [gram, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, star_trivial]
    exact sum_congr rfl fun k _ => by ring
  · intro x hx
    rw [star_trivial, gram_eval]
    apply sum_pos'
    · intro i _
      rw [mul_assoc]
      exact mul_nonneg (mul_nonneg (by positivity) (ha i).le) (mul_self_nonneg _)
    · obtain ⟨i,hi⟩ := not_forall.mp (mt (hr x) hx)
      refine ⟨i,mem_univ _,?_⟩
      rw [mul_assoc]
      exact mul_pos (mul_pos (by positivity) (ha i)) (mul_self_pos.mpr hi)

private lemma update_det (A : Matrix (Fin d) (Fin d) ℝ) (h : IsUnit A.det)
    (v : Fin d → ℝ) (t : ℝ) :
    (A + t • vecMulVec v v).det = A.det * (1 + t * (v ⬝ᵥ (A⁻¹ *ᵥ v))) := by
  have eq : t • vecMulVec v v = replicateCol Unit v * replicateRow Unit (t • v) := by
    ext i j
    simp [Matrix.mul_apply, vecMulVec_apply, mul_left_comm]
  rw [eq, det_add_replicateCol_mul_replicateRow h, det_unique (n := Unit), Matrix.add_apply,
    Matrix.one_apply_eq, Matrix.mul_assoc]
  congr 2
  change (t • v) ⬝ᵥ (A⁻¹ *ᵥ v) = _
  rw [smul_dotProduct, smul_eq_mul]

private lemma deriv_bound (hd : 0 < d) (q : ℝ)
    (h : ∀ t : ℝ, 0 < t → 1 + t * d * q ≤ (1 + t)^d) : q ≤ 1 := by
  have der : HasDerivAt (fun t : ℝ => (1+t)^d) (d : ℝ) 0 := by
    simpa [Pi.pow_def] using (((hasDerivAt_id' (0 : ℝ)).const_add 1).pow d)
  have hl : (d : ℝ)*q ≤ d := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds der.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    simp only [zero_add, add_zero, one_pow, smul_eq_mul]
    rw [← div_eq_inv_mul, le_div_iff₀ ht]
    linarith [h t ht]
  exact le_of_mul_le_mul_left (by simpa using hl : (d : ℝ)*q ≤ d*1) (by positivity : (0:ℝ)<d)
private lemma gram_upper (r : Fin N → Fin d → ℝ) (hd : 0 < d) (a : Fin N → ℝ)
    (ha : a ∈ stdSimplex ℝ (Fin N)) (hdet : 0 < (gram r a).det)
    (hmax : IsMaxOn (fun b => (gram r b).det) (stdSimplex ℝ (Fin N)) a)
    (j : Fin N) : r j ⬝ᵥ ((gram r a)⁻¹ *ᵥ r j) ≤ 1 := by
  apply deriv_bound hd
  intro t ht
  let b := fun i => (1+t)⁻¹ * (a i + if i=j then t else 0)
  have hb : b ∈ stdSimplex ℝ (Fin N) := by
    constructor
    · intro i
      have := ha.1 i
      dsimp [b]
      split <;> positivity
    · simp only [b, ← Finset.mul_sum, Finset.sum_add_distrib, ha.2, Finset.sum_ite_eq',
        mem_univ, if_true, inv_mul_cancel₀ (by positivity : (1:ℝ)+t≠0)]
  have eq : gram r b = (1+t)⁻¹ • (gram r a + (t*d) • vecMulVec (r j) (r j)) := by
    have eq' : (t*d) • vecMulVec (r j) (r j) =
        ∑ i, ((if i = j then t else 0) * d) • vecMulVec (r i) (r i) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij]
      · simp
    rw [eq', gram, gram, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← add_smul, smul_smul]
    congr 1
    dsimp [b]
    ring
  have hm : (gram r b).det ≤ (gram r a).det := hmax hb
  rw [eq, det_smul, Fintype.card_fin, update_det _ (isUnit_iff_ne_zero.mpr hdet.ne'),
    inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity)] at hm
  exact le_of_mul_le_mul_left hm hdet

private lemma optimal (r : Fin N → Fin d → ℝ) (hN : 0 < N) (hd : 0 < d)
    (hr : ∀ x, (∀ j, r j ⬝ᵥ x = 0) → x = 0) :
    ∃ a : Fin N → ℝ, a ∈ stdSimplex ℝ (Fin N) ∧ IsUnit (gram r a).det ∧
      ∀ j, r j ⬝ᵥ ((gram r a)⁻¹ *ᵥ r j) ≤ 1 ∧
        (0 < a j → r j ⬝ᵥ ((gram r a)⁻¹ *ᵥ r j) = 1) := by
  let b := fun _ : Fin N => (N : ℝ)⁻¹
  have hb : b ∈ stdSimplex ℝ (Fin N) := by
    exact ⟨fun _ => by dsimp [b]; positivity, by simp [b, nsmul_eq_mul, hN.ne']⟩
  have hc : Continuous (fun a => (gram r a).det) := by
    apply Continuous.matrix_det
    unfold gram
    fun_prop
  obtain ⟨a,ha,hmax⟩ := (isCompact_stdSimplex ℝ (Fin N)).exists_isMaxOn ⟨b,hb⟩ hc.continuousOn
  have hp : 0 < (gram r a).det :=
    (gram_pos r hd b (fun _ => by dsimp [b]; positivity) hr).trans_le (hmax hb)
  have hu := isUnit_iff_ne_zero.mpr hp.ne'
  have hle := gram_upper r hd a ha hp hmax
  let M := (gram r a)⁻¹
  have heq : ∑ j, ((d:ℝ)*a j) * (r j ⬝ᵥ (M *ᵥ r j)) = ∑ j, (d:ℝ)*a j := by
    have h : (M * gram r a).trace = (d:ℝ) := by
      rw [show M * gram r a = 1 from nonsing_inv_mul _ hu, trace_one, Fintype.card_fin]
    rw [gram, Finset.mul_sum, trace_sum] at h
    conv_rhs => rw [← Finset.mul_sum, ha.2, mul_one]
    conv_rhs => rw [← h]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, mul_vecMulVec, trace_smul, trace_vecMulVec, smul_eq_mul,
      dotProduct_comm (r j)]
  refine ⟨a, ha, hu, fun j => ⟨hle j, fun hj => ?_⟩⟩
  have he := (Finset.sum_eq_sum_iff_of_le (s := univ)
    (fun i _ => mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (ha.1 i)) (hle i))).mp heq j (mem_univ _)
  exact mul_left_cancel₀ (by positivity : (d:ℝ)*a j ≠ 0) (he.trans (mul_one _).symm)

abbrev Space (N : ℕ) := Fin N → ℝ

private def B (w : Space N) (x y : Space N) := ∑ j, w j * x j * y j

private structure Frame (V : Submodule ℝ (Space N)) where
  w : Space N
  u : Fin N → Space N
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = (Module.finrank ℝ V : ℝ)
  mem : ∀ i, u i ∈ V
  rep : ∀ x ∈ V, ∀ i, B w x (u i) = x i
  upper : ∀ i, u i i ≤ 1
  touch : ∀ i, 0 < w i → u i i = 1

private lemma frame_exists (V : Submodule ℝ (Space N)) (hd : 0 < Module.finrank ℝ V) :
    Nonempty (Frame V) := by
  let d := Module.finrank ℝ V
  have hN : 0 < N := by
    have hh := V.finrank_le
    simpa [Space] using hd.trans_le hh
  let b := Module.finBasis ℝ V
  let L : (Fin d → ℝ) ≃ₗ[ℝ] V := b.equivFun.symm
  let r : Fin N → Fin d → ℝ := fun j i => (b i : Space N) j
  have eval (x : Fin d → ℝ) (j : Fin N) : r j ⬝ᵥ x = (L x : Space N) j := by
    rw [dotProduct_comm]
    simp [L, Module.Basis.equivFun_symm_apply, Finset.sum_apply, dotProduct, r]
    rfl
  have hr : ∀ x, (∀ j, r j ⬝ᵥ x = 0) → x = 0 := by
    intro x hx
    apply L.injective
    rw [map_zero]
    exact Subtype.ext (funext fun j => (eval x j).symm.trans (hx j))
  obtain ⟨a,ha,hu,ht⟩ := optimal r hN hd hr
  let w : Space N := fun j => (d:ℝ) * a j
  let v := fun j => (gram r a)⁻¹ *ᵥ r j
  let u : Fin N → Space N := fun j => (L (v j) : Space N)
  refine ⟨⟨w,u, fun j => mul_nonneg (Nat.cast_nonneg _) (ha.1 j), ?_,
    fun j => (L (v j)).property, ?_, ?_, ?_⟩⟩
  · simp only [w, ← Finset.mul_sum, ha.2, mul_one, d]
  · intro z hz j
    obtain ⟨x,hx⟩ := L.surjective ⟨z,hz⟩
    have ex : (L x : Space N) = z := congrArg Subtype.val hx
    rw [← ex, ← eval, dotProduct_comm]
    have hv : gram r a *ᵥ v j = r j := by
      dsimp [v]
      rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    have hg := gram_eval r a x (v j)
    rw [hv] at hg
    rw [hg]
    exact sum_congr rfl fun i _ => by rw [eval,eval]
  · intro i
    exact (eval (v i) i).symm.trans_le (ht i).1
  · intro i hi
    exact (eval (v i) i).symm.trans ((ht i).2 (pos_of_mul_pos_right hi (Nat.cast_nonneg _)))

variable {V : Submodule ℝ (Space N)}

private lemma symmB (w x y : Space N) : B w x y = B w y x :=
  sum_congr rfl fun i _ => by ring

private lemma Frame.symm (F : Frame V) (i j : Fin N) : F.u i j = F.u j i := by
  rw [← F.rep _ (F.mem i) j, symmB, F.rep _ (F.mem j)]

private lemma Frame.bound (F : Frame V) {x : Space N} (hx : x ∈ V) (i : Fin N) :
    (x i)^2 ≤ B F.w x x := by
  let y := F.u i
  have hp : 0 ≤ ∑ j, F.w j * (x j - x i * y j)^2 :=
    sum_nonneg fun j _ => mul_nonneg (F.nonneg j) (sq_nonneg _)
  have he : ∑ j, F.w j * (x j - x i * y j)^2 =
      B F.w x x - 2 * x i * B F.w x y + (x i)^2 * B F.w y y := by
    unfold B
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [he, F.rep _ hx i, F.rep _ (F.mem i) i] at hp
  linarith only [hp, mul_le_mul_of_nonneg_left (F.upper i) (sq_nonneg (x i))]

private lemma Frame.unit (F : Frame V) (i : Fin N) (hi : 0 < F.w i) : ‖F.u i‖ = 1 := by
  have he := F.touch i hi
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro j
    have h := F.bound (F.mem i) j
    rw [F.rep _ (F.mem i), he] at h
    rw [Real.norm_eq_abs]
    exact le_of_sq_le_sq (by rw [sq_abs,one_pow]; exact h) zero_le_one
  · simpa [he] using norm_le_pi_norm (F.u i) i

-- Select contacts with multiplicity one or two, totaling the dimension.

private def score (F : Frame V) (k : Fin N → ℕ) (i j : Fin N) : ℝ :=
  (k i : ℝ) * (F.u i j)^2

private structure Good (F : Frame V) (s : Finset (Fin N)) (k : Fin N → ℕ) : Prop where
  pos : ∀ i ∈ s, 0 < F.w i
  wt : ∀ i ∈ s, k i = 1 ∨ k i = 2
  sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (k i : ℝ) * (k j : ℝ) * (F.u i j)^2 ≤ 2/3
  budget : ∑ i ∈ s, k i ≤ Module.finrank ℝ V

private lemma Good.card {F : Frame V} {s : Finset (Fin N)} {k : Fin N → ℕ}
    (g : Good F s k) : s.card ≤ ∑ i ∈ s, k i := by
  simpa using Finset.sum_le_sum (s := s) (f := fun _ => 1) (g := k)
    (fun i hi => by rcases g.wt i hi with h|h <;> omega)

private lemma Good.fresh {F : Frame V} {s : Finset (Fin N)} {k : Fin N → ℕ}
    (g : Good F s k) (hlt : ∑ i ∈ s, k i < Module.finrank ℝ V) :
    ∃ j ∉ s, 0 < F.w j ∧ ∑ i ∈ s, score F k i j < 1 := by
  have hsum : ∑ j, F.w j * ∑ i ∈ s, score F k i j < ∑ j, F.w j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, F.total]
    have hi : ∀ i ∈ s, ∑ j, F.w j * score F k i j = (k i : ℝ) := by
      intro i hi
      calc
        _ = k i * B F.w (F.u i) (F.u i) := by
          rw [B, Finset.mul_sum]
          exact sum_congr rfl fun j _ => by unfold score; ring
        _ = _ := by rw [F.rep _ (F.mem i), F.touch i (g.pos i hi), mul_one]
    rw [sum_congr rfl hi]
    exact_mod_cast hlt
  obtain ⟨j,_,hj⟩ := exists_lt_of_sum_lt hsum
  have hw : 0 < F.w j := lt_of_le_of_ne (F.nonneg j) (by intro he; rw [← he,zero_mul] at hj; exact lt_irrefl _ hj)
  have ht : ∑ i ∈ s, score F k i j < 1 :=
    lt_of_mul_lt_mul_left (by simpa using hj : F.w j * _ < F.w j * 1) hw.le
  refine ⟨j,?_,hw,ht⟩
  intro h
  have hv := single_le_sum (f := fun i => score F k i j)
    (fun i _ => by unfold score; positivity) h
  have hh := hv.trans_lt ht
  rcases g.wt j h with he|he <;> norm_num [score,F.touch j hw,he] at hh

private lemma bounded_max (P : ℕ → Prop) (h : P 0) (n : ℕ) :
    ∃ a ≤ n, P a ∧ ∀ b ≤ n, P b → b ≤ a := by
  classical
  let t := (range (n+1)).filter P
  have ht : t.Nonempty := ⟨0,by simp [t,h]⟩
  obtain ⟨i,hi,hm⟩ := exists_max_image t id ht
  simp only [t,mem_filter,mem_range,Nat.lt_succ_iff,id_eq] at hi hm
  exact ⟨i,hi.1,hi.2,fun b h1 h2 => hm b ⟨h1,h2⟩⟩

private lemma Good.enlarge {F : Frame V} {s : Finset (Fin N)} {k : Fin N → ℕ}
    (g : Good F s k) (hlt : ∑ i ∈ s, k i < Module.finrank ℝ V) :
    ∃ t l, Good F t l ∧ (s.card < t.card ∨
      (s.card = t.card ∧ ∑ i ∈ s, k i < ∑ i ∈ t, l i)) := by
  obtain ⟨w,hw,hpos,hwlt⟩ := g.fresh hlt
  have hn (i) (_ : i ∈ s) : 0 ≤ score F k i w := by unfold score; positivity
  by_cases h : ∀ i ∈ s, (F.u i w)^2 ≤ 2/3
  · refine ⟨insert w s, fun _ => 1, ⟨?_,fun _ _ => .inl rfl,?_,?_⟩,
      .inl (by simp [card_insert_of_notMem hw])⟩
    · exact fun i hi => (mem_insert.mp hi).elim (fun e => e.symm ▸ hpos) (g.pos i)
    · intro i hi0 j hj hij
      simp only [Nat.cast_one, one_mul]
      rcases mem_insert.mp hi0 with rfl|hi
      · rw [F.symm]
        exact h j ((mem_insert.mp hj).resolve_left (Ne.symm hij))
      rcases mem_insert.mp hj with rfl|hj
      · exact h i hi
      have hp := g.sep i hi j hj hij
      have hk (l) (hl : l ∈ s) : 1 ≤ (k l : ℝ) := by
        rcases g.wt l hl with e|e <;> norm_num [e]
      exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le
        (hk i hi) (hk j hj))).trans hp
    · simpa [card_insert_of_notMem hw] using Nat.succ_le_of_lt (g.card.trans_lt hlt)
  push Not at h
  obtain ⟨a,ha,hl⟩ := h
  have hsa := (single_le_sum hn ha).trans_lt hwlt
  have he : k a = 1 := by
    rcases g.wt a ha with he|he
    · exact he
    norm_num [score,he] at hsa
    linarith
  let t := s.erase a
  let l := Function.update k w 2
  have hwt : w ∉ t := fun ht => hw (mem_of_mem_erase ht)
  have lold : ∀ i ∈ t, l i = k i := by
    intro i hi
    exact Function.update_of_ne (show i ≠ w from fun e => hwt (e ▸ hi)) _ _
  have lw : l w = 2 := Function.update_self ..
  have ht : ∑ i ∈ t, score F k i w < 1/3 := by
    have hh := sum_erase_add _ (fun i => score F k i w) ha
    change ∑ i ∈ t, score F k i w + score F k a w = _ at hh
    have hhigh : 2/3 < score F k a w := by simpa [score,he]
    linarith
  have hsep (i) (hi : i ∈ t) : (l i:ℝ) * (l w:ℝ) * (F.u i w)^2 ≤ 2/3 := by
    have hh := (single_le_sum (f := fun j => score F k j w)
      (fun j hj => hn j (mem_of_mem_erase hj)) hi).trans_lt ht
    rw [lold i hi, lw]
    unfold score at hh
    push_cast
    linarith
  have hsum : ∑ i ∈ insert w t, l i = (∑ i ∈ s, k i) + 1 := by
    rw [sum_insert hwt, lw, sum_congr rfl lold, ← sum_erase_add _ k ha, he]
    change 2 + (∑ i ∈ t, k i) = (∑ i ∈ t, k i) + 1 + 1
    omega
  refine ⟨insert w t,l,⟨?_,?_,?_,hsum.trans_le hlt⟩,.inr ⟨?_,by omega⟩⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact hpos
    exact g.pos i (mem_of_mem_erase hi)
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact .inr lw
    rw [lold i hi]
    exact g.wt i (mem_of_mem_erase hi)
  · intro i hi0 j hj hij
    rcases mem_insert.mp hi0 with rfl|hi
    · rw [mul_comm (l _ : ℝ), F.symm]
      exact hsep j ((mem_insert.mp hj).resolve_left (Ne.symm hij))
    rcases mem_insert.mp hj with rfl|hj
    · exact hsep i hi
    rw [lold i hi, lold j hj]
    exact g.sep i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) hij
  · rw [card_insert_of_notMem hwt, show t = s.erase a from rfl, card_erase_of_mem ha]
    have : 0 < s.card := card_pos.mpr ⟨a,ha⟩
    omega

private lemma selection (F : Frame V) :
    ∃ s k, Good F s k ∧ ∑ i ∈ s, k i = Module.finrank ℝ V := by
  let P := fun n => ∃ s k, Good F s k ∧ s.card = n
  have h0 : P 0 := ⟨∅,fun _ => 1,⟨by simp,by simp,by simp,by simp⟩,rfl⟩
  obtain ⟨n,_,⟨s,k,hg,hc⟩,hm⟩ := bounded_max P h0 (Module.finrank ℝ V)
  let Q := fun b => ∃ t l, Good F t l ∧ t.card = n ∧ b ≤ ∑ i ∈ t, l i
  have hq : Q 0 := ⟨s,k,hg,hc,Nat.zero_le _⟩
  obtain ⟨b,_,⟨t,l,ht,he,hb⟩,hm'⟩ := bounded_max Q hq (Module.finrank ℝ V)
  refine ⟨t,l,ht,?_⟩
  by_contra hn
  obtain ⟨u,m,hu,hmore⟩ := ht.enlarge (lt_of_le_of_ne ht.budget hn)
  have hcard := hm u.card (hu.card.trans hu.budget) ⟨u,m,hu,rfl⟩
  rcases hmore with hmore|⟨h1,h2⟩
  · omega
  have := hm' _ hu.budget ⟨u,m,hu,h1.symm.trans he,le_rfl⟩
  omega

-- Off-diagonal savings cover each active block’s diagonal deficit.

private def cutoff (n : ℕ) : ℝ := if n = 1 then 14/15 else 104/125

private def gap (x : ℝ) := 1 - x*x - 2/15*x

private lemma gap_nonneg (n : ℕ) : 0 ≤ gap (cutoff n) := by
  unfold cutoff gap
  split <;> norm_num

private lemma cross_bound {p q : ℕ} (hp : p = 1 ∨ p = 2) (hq : q = 1 ∨ q = 2)
    {x : ℝ} (hx : (p:ℝ)*q*x^2 ≤ 2/3) :
    |x| ≤ cutoff p * cutoff q - gap (cutoff p) := by
  apply le_of_sq_le_sq
  · rw [sq_abs]
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;>
      norm_num [cutoff,gap] at hx ⊢ <;> linarith only [hx]
  · unfold cutoff gap
    split <;> split <;> norm_num

private lemma row_bound {s : Finset (Fin N)} (hs : 2 ≤ s.card) (b : Fin N → ℝ)
    (c : Fin N → ℝ) (i : Fin N) (hi : i ∈ s) (hc : 0 ≤ gap (c i))
    (hd : b i ≤ 1) (ho : ∀ j ∈ s, i ≠ j → b j ≤ c i*c j - gap (c i)) :
    ∑ j ∈ s, b j ≤ c i * (∑ j ∈ s, c j) + 2/15*c i := by
  have hh : ∑ j ∈ s.erase i, b j ≤ ∑ j ∈ s.erase i, (c i*c j - gap (c i)) :=
    sum_le_sum fun j hj => ho j (mem_of_mem_erase hj) (Ne.symm (ne_of_mem_erase hj))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hh
  have hcar : 1 ≤ ((s.erase i).card : ℝ) := by
    exact_mod_cast (by rw [card_erase_of_mem hi]; omega : 1 ≤ (s.erase i).card)
  rw [← sum_erase_add _ b hi, ← sum_erase_add _ c hi]
  have he := mul_le_mul_of_nonneg_right hcar hc
  have hgap : gap (c i) = 1 - c i*c i - 2/15*c i := rfl
  linarith only [hh,hd,he,hgap]

private lemma Bsum (w : Space N) (s : Finset (Fin N)) (x : Fin N → Space N)
    (e : Fin N → ℝ) :
    B w (∑ i ∈ s, e i • x i) (∑ i ∈ s, e i • x i) =
      ∑ i ∈ s, ∑ j ∈ s, e i * e j * B w (x i) (x j) := by
  have aux (y : Space N) : B w (∑ i ∈ s, e i • x i) y = ∑ i ∈ s, e i * B w (x i) y := by
    simp only [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [aux]
  refine sum_congr rfl fun i _ => ?_
  rw [symmB, aux, Finset.mul_sum]
  exact sum_congr rfl fun j _ => by rw [symmB w (x j), mul_assoc]

private lemma total_bound {F : Frame V} {s : Finset (Fin N)} {k : Fin N → ℕ}
    (g : Good F s k) {t : Finset (Fin N)} (ht : t ⊆ s) (hc : 2 ≤ t.card) (j : Fin N) :
    ∑ i ∈ t, |F.u i j| ≤ (∑ i ∈ t, cutoff (k i)) + 1/15 := by
  let e := fun i => if 0 ≤ F.u i j then (1:ℝ) else -1
  let x := ∑ i ∈ t, e i • F.u i
  let c := fun i => cutoff (k i)
  have hx : x ∈ V := V.sum_mem (fun i _ => V.smul_mem _ (F.mem i))
  have xe : x j = ∑ i ∈ t, |F.u i j| := by
    rw [show x = ∑ i ∈ t, e i • F.u i from rfl, Finset.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, e]
    split
    · rw [abs_of_nonneg (by assumption), one_mul]
    · rw [abs_of_neg (lt_of_not_ge (by assumption)), neg_one_mul]
  have ha := F.bound hx j
  rw [xe, show x = ∑ i ∈ t, e i • F.u i from rfl, Bsum] at ha
  have he (i) : |e i| = 1 := by unfold e; split <;> norm_num
  have hb (i l) : e i * e l * B F.w (F.u i) (F.u l) ≤ |F.u i l| := by
    rw [F.rep _ (F.mem i)]
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, he, he, one_mul, one_mul]
  have hh : (∑ i ∈ t, |F.u i j|)^2 ≤ ∑ i ∈ t, (c i * (∑ l ∈ t, c l) + 2/15*c i) := by
    refine ha.trans (sum_le_sum fun i hi => row_bound hc _ c i hi (gap_nonneg _) ?_ ?_)
    · exact (hb i i).trans (by rw [F.touch i (g.pos i (ht hi)), abs_one])
    · intro l hl hil
      exact (hb i l).trans (cross_bound (g.wt i (ht hi)) (g.wt l (ht hl)) (g.sep i (ht hi) l (ht hl) hil))
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hh
  have hp : 0 ≤ ∑ i ∈ t, c i := sum_nonneg fun i _ => by unfold c cutoff; split <;> norm_num
  change _ ≤ (∑ i ∈ t, c i) + 1/15
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hh]

-- Construct the one-vector and two-vector blocks and estimate their excess.

private def excess (a : ℝ) := max (|a| - 14/15) 0

private def cost (xs : List (Space N)) (j : Fin N) :=
  (xs.map fun x => excess (x j)).sum

private lemma cost_nonneg (xs : List (Space N)) (j : Fin N) : 0 ≤ cost xs j := by
  induction xs with
  | nil => simp [cost]
  | cons x xs ih => exact add_nonneg (le_max_right _ _) ih

private lemma cost_append (xs ys : List (Space N)) (j : Fin N) :
    cost (xs ++ ys) j = cost xs j + cost ys j := by
  simp [cost]

private lemma eval_le {x : Space N} (hx : ‖x‖ = 1) (j : Fin N) : |x j| ≤ 1 := by
  simpa [hx] using norm_le_pi_norm x j

private lemma excess_le {a : ℝ} (ha : |a| ≤ 1) : excess a ≤ 1/15 :=
  max_le (by linarith) (by norm_num)

private lemma two_excess (u z x y : ℝ) (hu : |u| ≤ 1) (hz : |z| ≤ 1)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (h1 : 182/15 * |x| ≤ |10*u+3*z|) (h2 : 10 * |y| ≤ |10*u-z|) :
    excess x + excess y ≤ 1/15 ∧
    (0 < excess x + excess y → excess x + excess y ≤ |u| - 104/125) := by
  have ha : |10*u+3*z| ≤ 10*|u| + 3 := by
    have h := abs_add_le (10*u) (3*z)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10),
      abs_of_pos (by norm_num : (0:ℝ)<3)] at h
    linarith
  have hb : |10*u-z| ≤ 10*|u| + 1 := by
    have h := abs_sub (10*u) z
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10)] at h
    linarith
  unfold excess
  by_cases hx' : |x| ≤ 14/15
  · rw [max_eq_right (by linarith : |x|-14/15 ≤ 0),zero_add]
    refine ⟨excess_le hy,?_⟩
    intro h
    rw [max_eq_left (by by_contra! hn; rw [max_eq_right hn.le] at h; linarith)]
    linarith
  rw [max_eq_left (by linarith : 0 ≤ |x|-14/15)]
  by_cases hy' : |y| ≤ 14/15
  · rw [max_eq_right (by linarith : |y|-14/15 ≤ 0), add_zero]
    constructor
    · linarith
    · intro _
      linarith
  rw [max_eq_left (by linarith : 0 ≤ |y|-14/15)]
  have hc : |10*u+3*z| + 3*|10*u-z| ≤ 40*|u| := by
    have hh := abs_le.mp hz
    rcases le_total 0 u with h|h
    · rw [abs_of_nonneg h] at ha
      have h' : 0 ≤ 10*u-z := by linarith
      have h'' : 0 ≤ 10*u+3*z := by linarith
      rw [abs_of_nonneg h', abs_of_nonneg h'', abs_of_nonneg h]
      linarith
    · rw [abs_of_nonpos h] at ha
      have h' : 10*u-z ≤ 0 := by linarith
      have h'' : 10*u+3*z ≤ 0 := by linarith
      rw [abs_of_nonpos h', abs_of_nonpos h'', abs_of_nonpos h]
      linarith
  constructor
  · linarith
  · intro _
    linarith

private def normalized (x : Space N) := ‖x‖⁻¹ • x

private lemma normed {x : Space N} (h : 0 < ‖x‖) : ‖normalized x‖ = 1 := by
  rw [normalized, norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_cancel₀ h.ne']

private lemma normed_bound {x : Space N} {c : ℝ} (h : 0 < ‖x‖) (hc : c ≤ ‖x‖)
    (j : Fin N) : c * |normalized x j| ≤ |x j| := by
  apply (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans_eq
  rw [normalized, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos h,
    ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]

private lemma split_bounds {i : Fin N} {u z : Space N}
    (he : u i = 1) (h0 : z i = 0)
    {j : Fin N} (hj : 14/15 < |u j|) (hj' : 14/15 < |z j|) (hsg : 0 ≤ u j * z j) :
    182/15 ≤ ‖(10:ℝ) • u + (3:ℝ) • z‖ ∧ 10 ≤ ‖(10:ℝ) • u - z‖ := by
  constructor
  · apply le_trans _ (norm_le_pi_norm _ j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    rcases le_total 0 (u j) with h|h
    · rw [abs_of_nonneg h] at hj
      have hz' : 0 ≤ z j := nonneg_of_mul_nonneg_right hsg (by linarith : 0 < u j)
      rw [abs_of_nonneg hz'] at hj'
      exact le_trans (by linarith) (le_abs_self _)
    · rw [abs_of_nonpos h] at hj
      have hz' : z j ≤ 0 := by
        exact le_of_not_gt fun hpos => (not_lt_of_ge hsg) (mul_neg_of_neg_of_pos (by linarith) hpos)
      rw [abs_of_nonpos hz'] at hj'
      exact le_trans (by linarith) (neg_le_abs _)
  · simpa [he,h0] using norm_le_pi_norm ((10:ℝ) • u - z) i

private def Valid (V : Submodule ℝ (Space N)) (xs : List (Space N)) : Prop :=
  ∀ x ∈ xs, x ∈ V ∧ ‖x‖ = 1

private def Clash (V : Submodule ℝ (Space N)) (u : Space N) (i : Fin N) : Prop :=
  ∃ z ∈ V, ‖z‖ = 1 ∧ z i = 0 ∧ ∃ j, 14/15 < |u j| ∧ 14/15 < |z j|

private structure Block (V : Submodule ℝ (Space N)) (u : Space N) (k : ℕ)
    (xs : List (Space N)) : Prop where
  valid : Valid V xs
  len : xs.length = k
  one : ∀ j, cost xs j ≤ 1/15
  active : ∀ j, 0 < cost xs j → cost xs j ≤ |u j| - cutoff k

private lemma single_block {u : Space N} (hm : u ∈ V) (hu : ‖u‖ = 1) :
    Block V u 1 [u] := by
  refine ⟨by simp [Valid,hm,hu],rfl,?_,?_⟩
  · intro j
    simpa [cost] using excess_le (eval_le hu j)
  · intro j
    simp only [cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      excess,cutoff,if_true]
    intro h
    exact (max_eq_left (by by_contra! hn; rw [max_eq_right hn.le] at h; linarith)).le

private lemma double_block {u : Space N} (hm : u ∈ V) (hu : ‖u‖ = 1)
    {i : Fin N} (he : u i = 1) (h : Clash V u i) :
    ∃ xs, Block V u 2 xs := by
  obtain ⟨z,hz,hzn,h0,j,hj,hj'⟩ := h
  have hex : ∃ v ∈ V, ‖v‖ = 1 ∧ v i = 0 ∧ 14/15 < |v j| ∧ 0 ≤ u j * v j := by
    rcases le_total 0 (u j*z j) with hsg|hsg
    · exact ⟨z,hz,hzn,h0,hj',hsg⟩
    · exact ⟨-z,V.neg_mem hz,by simpa using hzn,by simp [h0],by simpa using hj',
        by simpa using hsg⟩
  obtain ⟨v,hv,hvn,hvi,hvj,hsg⟩ := hex
  let p := (10:ℝ) • u + (3:ℝ) • v
  let q := (10:ℝ) • u - v
  have hl : 182/15 ≤ ‖p‖ ∧ 10 ≤ ‖q‖ := split_bounds he hvi hj hvj hsg
  have hp : 0 < ‖p‖ := by linarith
  have hq : 0 < ‖q‖ := by linarith
  let xs := [normalized p, normalized q]
  have hh (a) : cost xs a ≤ 1/15 ∧
      (0 < cost xs a → cost xs a ≤ |u a| - cutoff 2) := by
    have h' := two_excess _ _ _ _ (eval_le hu a) (eval_le hvn a)
      (eval_le (normed hp) a) (eval_le (normed hq) a)
      (normed_bound hp hl.1 a) (normed_bound hq hl.2 a)
    simpa [cost, xs, cutoff] using h'
  refine ⟨xs,⟨?_, rfl, fun a => (hh a).1, fun a => (hh a).2⟩⟩
  have hmp : normalized p ∈ V :=
    V.smul_mem _ (V.add_mem (V.smul_mem _ hm) (V.smul_mem _ hv))
  have hmq : normalized q ∈ V :=
    V.smul_mem _ (V.sub_mem (V.smul_mem _ hm) hv)
  simp [Valid,xs,hmp,hmq,normed hp,normed hq]

private lemma gather {s : Finset (Fin N)} (xs : Fin N → List (Space N))
    (h : ∀ i ∈ s, Valid V (xs i)) :
    ∃ ys, Valid V ys ∧ ys.length = ∑ i ∈ s, (xs i).length ∧
      ∀ j, cost ys j = ∑ i ∈ s, cost (xs i) j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp [Valid],by simp,by simp [cost]⟩
  | @insert a s ha ih =>
    obtain ⟨ys,hv,hl,hc⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    refine ⟨xs a ++ ys, ?_, by rw [List.length_append,hl,sum_insert ha],?_⟩
    · intro x hx
      exact (List.mem_append.mp hx).elim (h a (mem_insert_self ..) x) (hv x)
    · intro j
      rw [cost_append,hc,sum_insert ha]

private lemma assemble {F : Frame V} {s : Finset (Fin N)} {k : Fin N → ℕ}
    (g : Good F s k) (hs : ∑ i ∈ s, k i = Module.finrank ℝ V)
    (h : ∀ i ∈ s, Clash V (F.u i) i) :
    ∃ xs, Valid V xs ∧ xs.length = Module.finrank ℝ V ∧ ∀ j, cost xs j ≤ 1/15 := by
  classical
  have ex : ∀ i, ∃ xs, i ∈ s → Block V (F.u i) (k i) xs := by
    intro i
    by_cases hi : i ∈ s
    · have hu := F.unit i (g.pos i hi)
      rcases g.wt i hi with e|e
      · exact ⟨_,fun _ => e.symm ▸ single_block (F.mem i) hu⟩
      · obtain ⟨xs,hx⟩ := double_block (F.mem i) hu (F.touch i (g.pos i hi)) (h i hi)
        exact ⟨xs, fun _ => e.symm ▸ hx⟩
    · exact ⟨[],fun hi' => (hi hi').elim⟩
  choose xs hx using ex
  obtain ⟨ys,hv,hl,hc⟩ := gather xs (fun i hi => (hx i hi).valid)
  refine ⟨ys,hv,hl.trans ((sum_congr rfl (fun i hi => (hx i hi).len)).trans hs),?_⟩
  intro j
  let t := s.filter (fun i => 0 < cost (xs i) j)
  have ht : t ⊆ s := filter_subset ..
  have he : cost ys j = ∑ i ∈ t, cost (xs i) j := by
    rw [hc]
    symm
    apply sum_subset ht
    intro i hi hn
    exact le_antisymm (not_lt.mp (fun hpos => hn (mem_filter.mpr ⟨hi,hpos⟩))) (cost_nonneg _ _)
  rw [he]
  by_cases h2 : 2 ≤ t.card
  · have hb : ∑ i ∈ t, cost (xs i) j ≤ ∑ i ∈ t, (|F.u i j| - cutoff (k i)) :=
      sum_le_sum fun i hi => (hx i (ht hi)).active j (mem_filter.mp hi).2
    rw [Finset.sum_sub_distrib] at hb
    linarith [total_bound g ht h2 j]
  · calc
      _ ≤ ∑ _i ∈ t, (1:ℝ)/15 := sum_le_sum fun i hi => (hx i (ht hi)).one j
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        have : (t.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : t.card ≤ 1)
        linarith

-- An isolated contact allows induction on its coordinate kernel.

private lemma cut (V : Submodule ℝ (Space N)) (i : Fin N) {u : Space N}
    (h : u ∈ V) (hi : u i = 1) :
    ∃ W : Submodule ℝ (Space N), Module.finrank ℝ W + 1 = Module.finrank ℝ V ∧
      ∀ x ∈ W, x ∈ V ∧ x i = 0 := by
  let f : V →ₗ[ℝ] ℝ := (LinearMap.proj i).comp V.subtype
  have hr : LinearMap.range f = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    refine ⟨a • (⟨u,h⟩ : V), ?_⟩
    change a * u i = a
    rw [hi,mul_one]
  refine ⟨f.ker.map V.subtype, ?_, ?_⟩
  · have hh := f.finrank_range_add_finrank_ker
    rw [hr, finrank_top, Module.finrank_self] at hh
    rw [Submodule.finrank_map_subtype_eq, add_comm]
    exact hh
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
    exact ⟨y.property, hy⟩

private lemma extend_cost {u : Space N} {xs : List (Space N)} (hu : ‖u‖ = 1)
    (hc : ∀ j, cost xs j ≤ 1/15)
    (hx : ∀ x ∈ xs, ∀ j, 14/15 < |u j| → |x j| ≤ 14/15) :
    ∀ j, cost (u :: xs) j ≤ 1/15 := by
  intro j
  change excess (u j) + cost xs j ≤ _
  by_cases h : 14/15 < |u j|
  · have he : cost xs j = 0 := by
      unfold cost
      apply List.sum_eq_zero
      intro b hb
      obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hb
      exact max_eq_right (sub_nonpos.mpr (hx x hx' j h))
    rw [he,add_zero]
    exact excess_le (eval_le hu j)
  · rw [excess, max_eq_right (by linarith : |u j|-14/15 ≤ 0), zero_add]
    exact hc j

private lemma packing (n : ℕ) (V : Submodule ℝ (Space N)) (hd : Module.finrank ℝ V = n) :
    ∃ xs, Valid V xs ∧ xs.length = Module.finrank ℝ V ∧ ∀ j, cost xs j ≤ 1/15 := by
  induction n generalizing V with
  | zero => exact ⟨[],by simp [Valid],hd.symm,by norm_num [cost]⟩
  | succ n ih =>
    obtain ⟨F⟩ := frame_exists V (by omega)
    obtain ⟨s,k,g,hs⟩ := selection F
    by_cases h : ∀ i ∈ s, Clash V (F.u i) i
    · exact assemble g hs h
    push Not at h
    obtain ⟨i,hi,hn⟩ := h
    have hu := F.unit i (g.pos i hi)
    obtain ⟨W,hw,hinc⟩ := cut V i (F.mem i) (F.touch i (g.pos i hi))
    obtain ⟨xs,hv,hl,hc⟩ := ih W (by omega)
    refine ⟨F.u i :: xs, ?_,by rw [List.length_cons,hl,hw],extend_cost hu hc ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨F.mem i, hu⟩
      exact ⟨(hinc x (hv x hx).1).1,(hv x hx).2⟩
    · intro x hx j hj
      obtain ⟨hm,hz⟩ := hinc x (hv x hx).1
      exact le_of_not_gt fun h' => hn ⟨x,hm,(hv x hx).2,hz,j,hj,h'⟩

private lemma indexed (V : Submodule ℝ (Space N)) :
    ∃ x : Fin (Module.finrank ℝ V) → V, (∀ i, ‖x i‖ = 1) ∧
      ∀ j : Fin N, ∑ i, max (|(x i : Space N) j| - (1-1/15)) 0 ≤ 1/15 := by
  obtain ⟨xs,hv,hl,hc⟩ := packing _ V rfl
  rw [← hl]
  refine ⟨fun i => ⟨xs.get i,(hv _ (xs.get_mem i)).1⟩, fun i => (hv _ (xs.get_mem i)).2, ?_⟩
  intro j
  rw [show (1:ℝ)-1/15 = 14/15 by norm_num]
  have he : cost xs j = ∑ i : Fin xs.length, excess (xs.get i j) := by
    unfold cost
    conv_lhs => rw [← List.ofFn_get xs]
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  exact he ▸ hc j

end
end FrameClip

theorem OMA.solution : OMA.R_arxiv_2610_06141_R4_H3_R1.H3 := by
  intro N V _
  exact FrameClip.indexed V
