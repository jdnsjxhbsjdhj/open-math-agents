import OMAReductions.R_Erdos165_erdos_165_variants_conjecture_R2_H2_R2

/-!
A supporting-line version of Shearer's argument. For a cutoff D we use
(log (d/D) + 3/2)/d above D and its tangent at D below D.
The loss per closed neighbourhood deletion is at most 1 + 2/D on average.
-/

open SimpleGraph Finset Filter
open scoped Classical

namespace TriangleBound

noncomputable def A (D t : ℝ) := (2 + 2 * (Real.log t - Real.log D)) / t
noncomputable def B (D t : ℝ) := (1 / 2 + (Real.log t - Real.log D)) / t^2

lemma best {D : ℝ} (hD : 0 < D) (d : ℝ) {t : ℝ} (ht : D ≤ t) :
    A D t - B D t * d ≤ A D (max D d) - B D (max D d) * d := by
  let f := fun u => A D u - B D u * d
  let g := fun u => 2 * (Real.log u - Real.log D) * (d - u) / u^3
  have der : ∀ u, D ≤ u → HasDerivAt f (g u) u := by
    intro u hu
    have hp := hD.trans_le hu
    have i := hasDerivAt_id' u
    have l := (i.log hp.ne').sub_const (Real.log D)
    have a := ((l.const_mul 2).const_add 2).div i hp.ne'
    have b := (l.const_add (1 / 2)).div (i.pow 2) (pow_ne_zero 2 hp.ne')
    convert a.sub (b.mul_const d) using 1 <;> first | rfl | (simp only [g, Pi.pow_apply]; field_simp; ring)
  rcases le_total t (max D d) with h|h
  · have m : MonotoneOn f (Set.Icc D (max D d)) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _)
      · exact fun u hu => (der u hu.1).continuousAt.continuousWithinAt
      · exact fun u hu => (der u (interior_subset hu).1).hasDerivWithinAt
      intro u hu
      rw [interior_Icc] at hu
      have h₁ := sub_nonneg.mpr (Real.log_le_log hD hu.1.le)
      have h₂ := sub_nonneg.mpr ((lt_max_iff.mp hu.2).resolve_left (not_lt.mpr hu.1.le)).le
      have hp := hD.trans hu.1
      dsimp [g]
      positivity
    exact m ⟨ht, h⟩ ⟨le_max_left _ _, le_rfl⟩ h
  · have m : AntitoneOn f (Set.Ici (max D d)) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Ici _)
      · exact fun u hu => (der u ((le_max_left _ _).trans hu)).continuousAt.continuousWithinAt
      · exact fun u hu => (der u ((le_max_left _ _).trans (interior_subset hu))).hasDerivWithinAt
      intro u hu
      have h' : max D d ≤ u := interior_subset hu
      obtain ⟨hu₁, hu₂⟩ := max_le_iff.mp h'
      have h₁ := sub_nonneg.mpr (Real.log_le_log hD hu₁)
      have hp := hD.trans_le hu₁
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hu₂)) (by positivity)
    exact m (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h

lemma cost {D : ℝ} (hD : 0 < D) (d : ℝ) :
    A D (max D d) * (d + 1) - 2 * B D (max D d) * d^2 ≤ 1 + 2 / D := by
  rcases le_total d D with h|h
  · rw [max_eq_left h]
    unfold A B
    rw [sub_self]
    field_simp
    nlinarith [sq_nonneg (d - D)]
  · have hd := hD.trans_le h
    have hl := Real.log_le_sub_one_of_pos (div_pos hd hD)
    rw [Real.log_div hd.ne' hD.ne', le_sub_iff_add_le, le_div_iff₀ hD] at hl
    rw [max_eq_right h]
    unfold A B
    field_simp
    linarith

variable {V : Type} (G : SimpleGraph V)

noncomputable def deg (S : Finset V) (x : V) : ℝ :=
  ((S.filter (G.Adj x)).card : ℝ)

lemma swap (S T : Finset V) (f : V → ℝ) :
    ∑ x ∈ S, ∑ y ∈ T with G.Adj x y, f y = ∑ y ∈ T, deg G S y * f y := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [show ∀ x, G.Adj x y ↔ G.Adj y x from fun x => G.adj_comm x y]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl


lemma removed (ht : G.CliqueFree 3) (S : Finset V) {x : V} (hx : x ∈ S) :
    let N := S.filter (G.Adj x)
    let T := S \ insert x N
    (∑ y ∈ S, deg G S y) =
      (∑ y ∈ T, deg G T y) + 2 * ∑ y ∈ N, deg G S y := by
  intro N T
  have hsub : insert x N ⊆ S := insert_subset hx (filter_subset _ _)
  have hxN : x ∉ N := by simp [N]
  have hxT : x ∉ T := by simp [T]
  have splitSum (f : V → ℝ) :
      (∑ y ∈ S, f y) = (∑ y ∈ T, f y) + (f x + ∑ y ∈ N, f y) := by
    have h := sum_sdiff (f := f) hsub
    rw [sum_insert hxN] at h
    exact h.symm
  have cross : (∑ y ∈ T, deg G S y) = ∑ y ∈ S, deg G T y := by
    simpa [deg] using swap G T S (fun _ => 1)
  have zero : deg G T x = 0 := by
    have he : T.filter (G.Adj x) = ∅ := by
      ext y
      simp [T, N]
      tauto
    simp [deg, he]
  have nb : (∑ y ∈ N, deg G S y) = (∑ y ∈ N, deg G T y) + deg G S x := by
    have he (y : V) (hy : y ∈ N) : deg G S y = deg G T y + 1 := by
      have hxy := (mem_filter.mp hy).2
      have eq : S.filter (G.Adj y) = insert x (T.filter (G.Adj y)) := by
        ext z
        rw [mem_insert, mem_filter, mem_filter]
        constructor
        · rintro ⟨hz, hyz⟩
          by_cases he : z = x
          · exact Or.inl he
          refine Or.inr ⟨mem_sdiff.mpr ⟨hz, ?_⟩, hyz⟩
          intro h
          have hxz := (mem_filter.mp ((mem_insert.mp h).resolve_left he)).2
          exact G.isIndepSet_neighborSet_of_triangleFree ht x hxy hxz hyz.ne hyz
        · rintro (rfl | ⟨hz, hyz⟩)
          · exact ⟨hx, hxy.symm⟩
          · exact ⟨(mem_sdiff.mp hz).1, hyz⟩
      unfold deg
      rw [eq, card_insert_of_notMem (by simp [hxT])]
      push_cast
      rfl
    rw [sum_congr rfl he, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [splitSum (deg G S), cross, splitSum (deg G T), zero]
  linarith


lemma choose_vertex (S : Finset V) (hs : S.Nonempty) {a b c d : ℝ}
    (hd : (S.card : ℝ) * d = ∑ x ∈ S, deg G S x)
    (hb : 0 ≤ b) (hc : a * (d + 1) - 2 * b * d^2 ≤ c) :
    ∃ x ∈ S, a * (deg G S x + 1) - 2 * b * (∑ y ∈ S with G.Adj x y, deg G S y) ≤ c := by
  have var : (S.card : ℝ) * d^2 ≤ ∑ y ∈ S, deg G S y * deg G S y := by
    have h := sum_nonneg (s := S) (fun x _ => sq_nonneg (deg G S x - d))
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      sum_const, nsmul_eq_mul, ← hd] at h
    simp only [← sq]
    linarith
  by_contra! h
  have bad := sum_lt_sum_of_nonempty hs h
  rw [sum_const, nsmul_eq_mul, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_add_distrib,
    sum_const, nsmul_eq_mul, swap, ← hd] at bad
  linarith only [bad, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg S.card),
    mul_le_mul_of_nonneg_left var hb]

lemma shearer (ht : G.CliqueFree 3) {D : ℝ} (hD : 0 < D) (S : Finset V) :
    ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ ∀ t : ℝ, D ≤ t →
      A D t * S.card - B D t * (∑ y ∈ S, deg G S y) ≤ (1 + 2 / D) * I.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · exact ⟨∅, Subset.rfl, by simp [isIndepSet_iff], by simp⟩
    let d := (∑ y ∈ S, deg G S y) / (S.card : ℝ)
    have hn : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
    have hd : (S.card : ℝ) * d = ∑ y ∈ S, deg G S y := mul_div_cancel₀ _ hn.ne'
    let u := max D d
    have hu : D ≤ u := le_max_left _ _
    have hb : 0 ≤ B D u := by
      have h := sub_nonneg.mpr (Real.log_le_log hD hu)
      unfold B
      positivity
    obtain ⟨x, hx, hc⟩ := choose_vertex G S hs hd hb (cost hD d)
    let N := S.filter (G.Adj x)
    let T := S \ insert x N
    have hsub : insert x N ⊆ S := insert_subset hx (filter_subset _ _)
    obtain ⟨I, hi, hind, bound⟩ := ih T (sdiff_ssubset hsub (insert_nonempty _ _))
    have hxI : x ∉ I := fun h => (mem_sdiff.mp (hi h)).2 (mem_insert_self _ _)
    refine ⟨insert x I, insert_subset hx (hi.trans sdiff_subset), ?_, ?_⟩
    · rw [coe_insert, isIndepSet_iff, Set.pairwise_insert_of_notMem hxI]
      refine ⟨hind, ?_⟩
      intro y hy
      have hy' := mem_sdiff.mp (hi hy)
      have hxy : ¬G.Adj x y := fun h =>
        hy'.2 (mem_insert_of_mem (mem_filter.mpr ⟨hy'.1, h⟩))
      exact ⟨hxy, fun h => hxy h.symm⟩
    intro t ht'
    have cmp : A D t * S.card - B D t * (∑ y ∈ S, deg G S y) ≤
        A D u * S.card - B D u * (∑ y ∈ S, deg G S y) := by
      rw [← hd]
      dsimp [u]
      linarith only [mul_le_mul_of_nonneg_left (best hD d ht') hn.le]
    apply cmp.trans
    have cnt : (T.card : ℝ) + (deg G S x + 1) = S.card := by
      have h := card_sdiff_add_card_eq_card hsub
      rw [card_insert_of_notMem (by simp [N])] at h
      unfold deg
      exact_mod_cast h
    rw [card_insert_of_notMem hxI, Nat.cast_add, Nat.cast_one, removed G ht S hx]
    change A D u * S.card - B D u * ((∑ y ∈ T, deg G T y) +
      2 * ∑ y ∈ N, deg G S y) ≤ _
    change A D u * (deg G S x + 1) - 2 * B D u * (∑ y ∈ N, deg G S y) ≤ _ at hc
    rw [← cnt]
    linarith only [bound u hu, hc]


/-- Shearer's estimate with any upper bound t for the average degree. -/
lemma estimate {n k : ℕ} (F : SimpleGraph (Fin n)) (ht : F.CliqueFree 3)
    (hi : F.IndepSetFree k) {D : ℝ} (hD : 0 < D) {t : ℝ} (hu : D ≤ t)
    (hs : (∑ x : Fin n, ((F.neighborSet x).ncard : ℝ)) ≤ n * t) :
    (n : ℝ) * (Real.log t - Real.log D) ≤ (1 + 2 / D) * k * t := by
  obtain ⟨I, _, hI, h⟩ := shearer F ht hD univ
  have hk : I.card < k := by
    by_contra! hle
    obtain ⟨J, hJ, he⟩ := exists_subset_card_eq hle
    exact hi J ⟨Set.Pairwise.mono (show (J : Set (Fin n)) ⊆ I from hJ) hI, he⟩
  have de (x : Fin n) : deg F univ x = ((F.neighborSet x).ncard : ℝ) := by
    rw [← F.coe_neighborFinset x, Set.ncard_coe_finset, neighborFinset_eq_filter]
    rfl
  specialize h t hu
  simp only [de, card_univ, Fintype.card_fin] at h
  have hp := hD.trans_le hu
  have hb : 0 ≤ B D t := by
    have := sub_nonneg.mpr (Real.log_le_log hD hu)
    unfold B
    positivity
  have aux : A D t * n - B D t * (n * t) ≤ (1 + 2 / D) * k :=
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hs hb) _).trans
      (h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hk.le) (by positivity)))
  have eq : (A D t * n - B D t * (n * t)) * t =
      n * (Real.log t - Real.log D + 3 / 2) := by
    unfold A B
    field_simp
    ring
  have a := mul_le_mul_of_nonneg_right aux hp.le
  rw [eq] at a
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma log_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * x := by
  filter_upwards [Real.isLittleO_log_id_atTop.bound hc, eventually_ge_atTop (0 : ℝ)]
    with x hx hx'
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hx'] at hx
  exact (le_abs_self _).trans hx

lemma large {D C : ℝ} (_hD : 0 < D) (hc : 1 < C) :
    ∀ᶠ k : ℕ in atTop, let L := Real.log k
      (2 : ℝ) ≤ k ∧ 4 * L ≤ k ∧ 1 ≤ (C - 1) * k ∧ 5 * C^2 ≤ L ∧
      D ≤ k / L ∧ L ≤ C * (Real.log (k / L) - Real.log D) := by
  have hC : 0 < C := by linarith
  let r := (C - 1) / (2 * C)
  have hr : 0 < r := div_pos (by linarith) (by positivity)
  have nt := tendsto_natCast_atTop_atTop (R := ℝ)
  have lt := Real.tendsto_log_atTop.comp nt
  filter_upwards [nt.eventually_ge_atTop 2, nt.eventually (log_small (by norm_num : (0:ℝ) < 1/4)),
    nt.eventually_ge_atTop (1 / (C - 1)), lt.eventually_ge_atTop (5 * C^2),
    lt.eventually_ge_atTop (Real.log D / r), lt.eventually (log_small hr)] with k hk h1 h2 h3 h4 h5
  let L := Real.log k
  change 5 * C^2 ≤ L at h3
  change Real.log D / r ≤ L at h4
  change Real.log L ≤ r * L at h5
  have hL : 0 < L := lt_of_lt_of_le (by positivity) h3
  have hk' : (0 : ℝ) < k := by linarith
  have h6 : L ≤ C * (Real.log ((k : ℝ) / L) - Real.log D) := by
    rw [Real.log_div hk'.ne' hL.ne']
    have hr' : r * (2 * C) = C - 1 := div_mul_cancel₀ _ (by positivity)
    change L ≤ C * (L - Real.log L - Real.log D)
    linarith only [mul_le_mul_of_nonneg_left h5 hC.le,
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mp h4) hC.le, congrArg (· * L) hr']
  refine ⟨hk, by change Real.log k ≤ 1 / 4 * (k : ℝ) at h1; linarith,
    ?_, h3, ?_, h6⟩
  · rw [mul_comm]
    exact (div_le_iff₀ (by linarith : 0 < C - 1)).mp h2
  · by_contra! h
    have hlog := Real.log_le_log (div_pos hk' hL) h.le
    exact hL.not_ge (h6.trans (mul_nonpos_of_nonneg_of_nonpos hC.le (sub_nonpos.mpr hlog)))


lemma finish {D C k L n S ε : ℝ} (hc : 1 < C) (hcε : C^4 ≤ 1 + ε)
    (hk : 2 ≤ k) (hl : 4 * L ≤ k) (hδ : 1 ≤ (C - 1) * k) (hL : 5 * C^2 ≤ L)
    (ht : D ≤ k / L) (hlog : L ≤ C * (Real.log (k / L) - Real.log D))
    (base : k^2 ≤ (n + 1) * (2 * L))
    (est : ∀ t : ℝ, D ≤ t → S ≤ n * t → n * (Real.log t - Real.log D) ≤ C * k * t) :
    ((n + 1) * (2 * L))^2 ≤ (1 + ε) * k * (4 * S * L) := by
  have hC : 0 < C := by linarith
  have hp : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hk' : 0 < k := by linarith
  have hnk : k ≤ n := by
    by_contra! h
    have hh : (n + 1) * (2 * L) < (k + 1) * (2 * L) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ k + 1 by linarith)]
  have hn := hk'.trans_le hnk
  have step (t : ℝ) (hu : k / L ≤ t) (hs : S ≤ n * t) : n * L ≤ C^2 * k * t := by
    have a := Real.log_le_log (div_pos hk' hp) hu
    have b := hlog.trans (mul_le_mul_of_nonneg_left (sub_le_sub a le_rfl) hC.le)
    linarith only [mul_le_mul_of_nonneg_left b hn.le,
      mul_le_mul_of_nonneg_left (est t (ht.trans hu) hs) hC.le]
  have hd : k / L ≤ S / n := by
    by_contra! h
    have hs := (div_lt_iff₀ hn).mp h
    rw [mul_comm] at hs
    have a := step _ le_rfl hs.le
    rw [← mul_div_assoc, le_div_iff₀ hp] at a
    have low : k^2 ≤ 4 * (n * L) := by
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ n by linarith) hp.le]
    linarith only [mul_le_mul_of_nonneg_left hL (show 0 ≤ n * L by positivity), a,
      mul_le_mul_of_nonneg_left low (sq_nonneg C), show 0 < C^2 * k^2 by positivity]
  have hS : 0 < S := by simpa using (lt_div_iff₀ hn).mp ((div_pos hk' hp).trans_le hd)
  have a := step _ hd (by rw [mul_div_cancel₀ _ hn.ne'])
  rw [← mul_div_assoc, le_div_iff₀ hn] at a
  have b : n + 1 ≤ C * n := by
    linarith [mul_le_mul_of_nonneg_left hnk (sub_nonneg.mpr hc.le)]
  have e := pow_le_pow_left₀ (show 0 ≤ n + 1 by positivity) b 2
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg L),
    mul_le_mul_of_nonneg_left a (show 0 ≤ C^2 * L by positivity),
    mul_le_mul_of_nonneg_right hcε (show 0 ≤ k * S * L by positivity)]

end TriangleBound

open TriangleBound

theorem OMA.solution : OMA.R_Erdos165_erdos_165_variants_conjecture_R2_H2_R2.H1 := by
  intro ε he
  have cont : ContinuousAt (fun x : ℝ => (1 + x)^4) 0 := by fun_prop
  have ev : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), (1 + x)^4 ≤ 1 + ε :=
    (cont.continuousWithinAt (s := Set.Ioi 0)).eventually_le_const (by norm_num; linarith)
  have pos : ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < x := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hε⟩ := (pos.and ev).exists
  change 0 < δ at hδ
  let D := 2 / δ
  have hD : 0 < D := by unfold D; positivity
  have hc : 1 < 1 + δ := by linarith
  filter_upwards [large hD hc] with k h
  intro n G ht hi base
  obtain ⟨hk, hl, h1, h2, h3, h4⟩ := h
  refine finish hc hε hk hl h1 h2 h3 h4 base ?_
  intro t hu hs
  have eq : 2 / D = δ := by unfold D; field_simp
  rw [← eq]
  exact estimate G ht hi hD hu hs

