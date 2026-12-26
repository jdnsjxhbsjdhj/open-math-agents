import FormalConjectures.ErdosProblems.«466»

namespace OMA.E466
open Filter Metric Real

private def val {k : ℕ} (b : ℕ) : {m : ℕ} → (Fin m → Fin (k - 1)) → ℤ
  | 0, _ => 0
  | m + 1, d => val b (fun i => d i.castSucc) + (d (Fin.last m)).1 * (b : ℤ) ^ m

private lemma val_bds {k b : ℕ} (hk : 2 ≤ k) (hb : 2 ≤ b) : ∀ {m} (d : Fin m → Fin (k - 1)),
    0 ≤ (val b d : ℝ) ∧ ((b : ℝ) - 1) * (val b d : ℝ) ≤ ((k : ℝ) - 2) * ((b : ℝ) ^ m - 1) := by
  intro m; induction m with
  | zero => intro d; simp [val]
  | succ m ih =>
    intro d; obtain ⟨hlo, hhi⟩ := ih fun i => d i.castSucc
    have hD : ((d (Fin.last m)).1 : ℝ) ≤ (k : ℝ) - 2 := by
      have : ((d (Fin.last m)).1 : ℝ) + 2 ≤ k := by exact_mod_cast (show (d (Fin.last m)).1 + 2 ≤ k by have := (d (Fin.last m)).isLt; omega)
      linarith
    have hB : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have hd := mul_le_mul_of_nonneg_left hD (show 0 ≤ ((b : ℝ) - 1) * (b : ℝ) ^ m by positivity)
    push_cast [val]; rw [pow_succ]; exact ⟨by positivity, by linarith only [hhi, hd]⟩

private lemma diff_bd {k b m : ℕ} (hk : 2 ≤ k) (hb : 2 ≤ b) (d e : Fin m → Fin (k - 1)) :
    ((b : ℝ) - 1) * |(val b d : ℝ) - val b e| ≤ ((k : ℝ) - 2) * (b : ℝ) ^ m := by
  obtain ⟨hd0, hd⟩ := val_bds hk hb d; obtain ⟨he0, he⟩ := val_bds hk hb e
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rcases le_total (val b d : ℝ) (val b e : ℝ) with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h)]; nlinarith only [he, mul_nonneg (sub_nonneg.2 hb') hd0, hk']
  · rw [abs_of_nonneg (sub_nonneg.2 h)]; nlinarith only [hd, mul_nonneg (sub_nonneg.2 hb') he0, hk']

private lemma spread {c p x y : ℝ} (hc : 1 ≤ c) (hp : 0 ≤ p) (hy : 1 ≤ |y|) (hx : c * |x| ≤ (c - 1) * p) :
    |y| * p ≤ c * |x + y * p| ∧ |x + y * p| ≤ 2 * |y| * p := by
  have hr : |y| * p ≤ |x + y * p| + |x| := by
    simpa [show x + y * p + -x = y * p by ring, abs_mul, abs_of_nonneg hp] using abs_add_le (x + y * p) (-x)
  have hsc := mul_le_mul_of_nonneg_left hr (show 0 ≤ c by linarith)
  have hex := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (sub_nonneg.2 hc)) hp
  have hsm : |x| ≤ p := le_of_mul_le_mul_left (by linarith only [hx, hp] : c * |x| ≤ c * p) (by linarith)
  have habs := abs_add_le x (y * p); rw [abs_mul, abs_of_nonneg hp] at habs
  exact ⟨by linarith only [hsc, hx, hex], by linarith only [habs, hsm, mul_le_mul_of_nonneg_right hy hp]⟩

private lemma dig_sep {k : ℕ} (hk : 2 ≤ k) : ∀ {m} (d e : Fin m → Fin (k - 1)), d ≠ e →
    ∃ i : ℕ, ∃ D : ℝ, 1 ≤ D ∧ D ≤ k ∧
      D * (k : ℝ) ^ i ≤ (k : ℝ) * |(val k d : ℝ) - val k e| ∧ |(val k d : ℝ) - val k e| ≤ 2 * D * (k : ℝ) ^ i ∧
      D * ((k : ℝ) ^ 2) ^ i ≤ 2 * |(val (k ^ 2) d : ℝ) - val (k ^ 2) e| ∧ |(val (k ^ 2) d : ℝ) - val (k ^ 2) e| ≤ 2 * D * ((k : ℝ) ^ 2) ^ i := by
  intro m; induction m with
  | zero => intro d e h; exact (h (Subsingleton.elim _ _)).elim
  | succ m ih =>
    intro d e hne
    let d' : Fin m → Fin (k - 1) := fun i => d i.castSucc
    let e' : Fin m → Fin (k - 1) := fun i => e i.castSucc
    by_cases htop : d (Fin.last m) = e (Fin.last m)
    · obtain ⟨i, D, h⟩ := ih d' e' fun h => hne (funext (Fin.lastCases htop (congrFun h)))
      have hdiff (b : ℕ) : (val b d : ℝ) - val b e = (val b d' : ℝ) - val b e' := by push_cast [val]; rw [htop]; dsimp [d', e']; ring
      rw [hdiff k, hdiff (k ^ 2)]; exact ⟨i, D, h⟩
    · let y : ℝ := (d (Fin.last m)).1 - (e (Fin.last m)).1
      have hnot : (d (Fin.last m)).1 ≠ (e (Fin.last m)).1 := fun h => htop (Fin.ext h)
      have hy : 1 ≤ |y| := by
        rcases lt_or_gt_of_ne hnot with h | h
        · have : ((d (Fin.last m)).1 : ℝ) + 1 ≤ (e (Fin.last m)).1 := by exact_mod_cast h
          rw [abs_of_nonpos (by dsimp [y]; linarith)]; dsimp [y]; linarith
        · have : ((e (Fin.last m)).1 : ℝ) + 1 ≤ (d (Fin.last m)).1 := by exact_mod_cast h
          rw [abs_of_nonneg (by dsimp [y]; linarith)]; dsimp [y]; linarith
      have hyk : |y| ≤ k := by
        have h1 : ((d (Fin.last m)).1 : ℝ) < k := by exact_mod_cast (show (d (Fin.last m)).1 < k by have := (d (Fin.last m)).isLt; omega)
        have h2 : ((e (Fin.last m)).1 : ℝ) < k := by exact_mod_cast (show (e (Fin.last m)).1 < k by have := (e (Fin.last m)).isLt; omega)
        dsimp [y]; rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (d (Fin.last m)).1, Nat.cast_nonneg (α := ℝ) (e (Fin.last m)).1]
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hk2 : 2 ≤ k ^ 2 := by nlinarith
      have ht1 := diff_bd hk hk d' e'; have ht2 := diff_bd hk hk2 d' e'; push_cast at ht2
      set x := |(val k d' : ℝ) - val k e'|; set z := |(val (k ^ 2) d' : ℝ) - val (k ^ 2) e'|
      set p := (k : ℝ) ^ m; set q := ((k : ℝ) ^ 2) ^ m
      have hp0 : 0 ≤ p := by positivity
      have hq0 : 0 ≤ q := by positivity
      have ht1' : (k : ℝ) * x ≤ ((k : ℝ) - 1) * p := le_of_mul_le_mul_left
        (by linarith only [mul_le_mul_of_nonneg_left ht1 (show 0 ≤ (k : ℝ) by positivity), hp0] : ((k : ℝ) - 1) * ((k : ℝ) * x) ≤ ((k : ℝ) - 1) * (((k : ℝ) - 1) * p))
        (by linarith)
      have ht2' : 2 * z ≤ (2 - 1) * q := le_of_mul_le_mul_left
        (by linarith only [mul_le_mul_of_nonneg_left ht2 (by norm_num : (0 : ℝ) ≤ 2),
          mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((k : ℝ) - 1)] : (2 : ℝ) * ((k : ℝ) - 2) ≤ (k : ℝ) ^ 2 - 1) hq0] :
          ((k : ℝ) ^ 2 - 1) * (2 * z) ≤ ((k : ℝ) ^ 2 - 1) * ((2 - 1) * q)) (by nlinarith)
      have hdiff (b : ℕ) : (val b d : ℝ) - val b e = (val b d' : ℝ) - val b e' + y * (b : ℝ) ^ m := by push_cast [val]; dsimp [d', e', y]; ring
      rw [hdiff k, hdiff (k ^ 2)]; push_cast
      have h₁ := spread (c := (k : ℝ)) (by linarith) hp0 hy ht1'
      have h₂ := spread (c := 2) (by norm_num) hq0 hy ht2'
      exact ⟨m, |y|, hy, hyk, h₁.1, h₁.2, h₂.1, h₂.2⟩

private def ht {k m : ℕ} (d : Fin m → Fin (k - 1)) : ℤ := 8 * (k : ℤ) ^ 2 * val (k ^ 2) d
private noncomputable def pt {k m : ℕ} (d : Fin m → Fin (k - 1)) : EuclideanSpace ℝ (Fin 2) := !₂[(val k d : ℝ), (ht d : ℝ)]

private lemma pt_sep {k m : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδh : δ < 1 / 2)
    (hsm : 48 * δ * (k : ℝ) ^ 4 ≤ 1) (d e : Fin m → Fin (k - 1)) (hne : d ≠ e) :
    δ < distToNearestInt (dist (pt d) (pt e)) := by
  obtain ⟨i, D, hD, hDk, hx₁, hx₂, hy₁, hy₂⟩ := dig_sep hk d e hne
  let p : ℝ := (k : ℝ) ^ i; let x : ℝ := |(val k d : ℝ) - val k e|; let a : ℤ := |ht d - ht e|
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < p := by dsimp [p]; positivity
  have hx0 : 0 ≤ x := abs_nonneg _
  rw [show ((k : ℝ) ^ 2) ^ i = p ^ 2 by dsimp [p]; rw [← pow_mul, ← pow_mul, mul_comm]] at hy₁ hy₂
  have haEq : (a : ℝ) = 8 * (k : ℝ) ^ 2 * |(val (k ^ 2) d : ℝ) - val (k ^ 2) e| := by
    dsimp [a, ht]; push_cast; rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  have haLo : 4 * (k : ℝ) ^ 2 * D * p ^ 2 ≤ a := by
    rw [haEq]; linarith only [mul_le_mul_of_nonneg_left hy₁ (show 0 ≤ 4 * (k : ℝ) ^ 2 by positivity)]
  have haHi : (a : ℝ) ≤ 16 * (k : ℝ) ^ 2 * D * p ^ 2 := by
    rw [haEq]; linarith only [mul_le_mul_of_nonneg_left hy₂ (show 0 ≤ 8 * (k : ℝ) ^ 2 by positivity)]
  have ha : 1 ≤ a := by
    have hl : (0 : ℝ) < a := lt_of_lt_of_le (by positivity) haLo
    have : 0 < a := by exact_mod_cast hl
    omega
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hup : x ^ 2 ≤ a := calc
    x ^ 2 ≤ (2 * D * p) ^ 2 := by gcongr
    _ = 4 * D * p ^ 2 * D := by ring
    _ ≤ 4 * D * p ^ 2 * (k : ℝ) ^ 2 := by have : D ≤ (k : ℝ) ^ 2 := hDk.trans (by nlinarith [sq_nonneg ((k : ℝ) - 1)]); gcongr
    _ ≤ a := by linarith only [haLo]
  have hlo : 3 * δ * (a : ℝ) ≤ x ^ 2 := by
    have hlow : (a : ℝ) ≤ 16 * (k : ℝ) ^ 4 * x ^ 2 := calc
      (a : ℝ) ≤ 16 * (k : ℝ) ^ 2 * D * p ^ 2 := haHi
      _ ≤ 16 * (k : ℝ) ^ 2 * (D * p) ^ 2 := by
        have := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (D - 1)] : D ≤ D ^ 2) (show 0 ≤ 16 * (k : ℝ) ^ 2 * p ^ 2 by positivity); linarith only [this]
      _ ≤ 16 * (k : ℝ) ^ 2 * ((k : ℝ) * x) ^ 2 := mul_le_mul_of_nonneg_left (by gcongr : (D * p) ^ 2 ≤ ((k : ℝ) * x) ^ 2) (by positivity)
      _ = _ := by ring
    linarith only [mul_le_mul_of_nonneg_left hlow (show 0 ≤ 3 * δ by positivity), mul_le_mul_of_nonneg_right hsm (sq_nonneg x)]
  have hdist : dist (pt d) (pt e) = sqrt ((a : ℝ) ^ 2 + x ^ 2) := by
    rw [EuclideanSpace.dist_eq]; simp only [Fin.sum_univ_two, pt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.dist_eq, a, Int.cast_abs, Int.cast_sub, x]; rw [add_comm]
  rw [hdist]; set S := sqrt ((a : ℝ) ^ 2 + x ^ 2)
  have hsq : S ^ 2 = (a : ℝ) ^ 2 + x ^ 2 := sq_sqrt (by positivity)
  have hS0 : 0 ≤ S := sqrt_nonneg _
  have hL : (a : ℝ) + δ < S := by
    by_contra! h; have : S ^ 2 ≤ ((a : ℝ) + δ) ^ 2 := by gcongr
    nlinarith only [this, hsq, mul_pos hδ (show 0 < (a : ℝ) - δ by linarith), hlo]
  have hR : S < (a : ℝ) + 1 - δ := by
    by_contra! h
    have h0 : 0 ≤ (a : ℝ) + 1 - δ := by linarith
    have : ((a : ℝ) + 1 - δ) ^ 2 ≤ S ^ 2 := by gcongr
    nlinarith only [this, hsq, mul_nonneg (show 0 ≤ (a : ℝ) by linarith) (show 0 ≤ 1 - 2 * δ by linarith), sq_pos_of_pos (show 0 < 1 - δ by linarith), hup]
  unfold distToNearestInt
  rcases (by omega : round S ≤ a ∨ a + 1 ≤ round S) with h | h
  · have : ((round S : ℤ) : ℝ) ≤ a := by exact_mod_cast h
    exact (show δ < S - round S by linarith).trans_le (le_abs_self _)
  · have : (a : ℝ) + 1 ≤ round S := by exact_mod_cast h
    exact (show δ < -(S - round S) by linarith).trans_le (neg_le_abs _)

private lemma pow_le_N {k m : ℕ} (hk : 2 ≤ k) {δ X : ℝ} (hδ : 0 < δ) (hδh : δ < 1 / 2)
    (hsm : 48 * δ * (k : ℝ) ^ 4 ≤ 1) (hX : 16 * (k : ℝ) ^ 2 * ((k : ℝ) ^ 2) ^ m ≤ X) :
    (k - 1) ^ m ≤ Erdos466.N X δ := by
  classical
  have hbdd : BddAbove {n | ∃ (c : EuclideanSpace ℝ (Fin 2)) (P : Finset (EuclideanSpace ℝ (Fin 2))),
      P.card = n ∧ ↑P ⊆ closedBall c X ∧ (P : Set (EuclideanSpace ℝ (Fin 2))).Pairwise fun x y => δ ≤ distToNearestInt (dist x y)} := by
    obtain ⟨t, _, htfin, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) X) (by positivity : 0 < δ / 3)
    refine ⟨htfin.toFinset.card, ?_⟩; rintro _ ⟨c, P, rfl, hPs, hsep⟩
    have hch : ∀ x ∈ P, ∃ y ∈ t, dist (x - c) y < δ / 3 := fun x hx => by
      have : x - c ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) X := by rw [mem_closedBall]; simpa [dist_eq_norm] using hPs hx
      rcases Set.mem_iUnion.1 (hcov this) with ⟨y, hy⟩; rcases Set.mem_iUnion.1 hy with ⟨h1, h2⟩; exact ⟨y, h1, h2⟩
    let f (x) := if hx : x ∈ P then (hch x hx).choose else 0
    refine Finset.card_le_card_of_injOn f (fun x hx => by simp only [f, dif_pos (Finset.mem_coe.1 hx), Finset.mem_coe, Set.Finite.mem_toFinset]; exact (hch x (Finset.mem_coe.1 hx)).choose_spec.1) fun x hx y hy hxy => by_contra fun hne => ?_
    have hf (z) (hz : z ∈ P) : dist (z - c) (f z) < δ / 3 := by simp only [f, dif_pos hz]; exact (hch z hz).choose_spec.2
    have hlt : dist x y < δ := calc
      dist x y = dist (x - c) (y - c) := by rw [dist_sub_right]
      _ ≤ dist (x - c) (f x) + dist (f x) (y - c) := dist_triangle _ _ _
      _ < δ / 3 + δ / 3 := add_lt_add (hf x hx) (by rw [dist_comm, hxy]; exact hf y hy)
      _ < δ := by linarith
    have hn : distToNearestInt (dist x y) ≤ dist x y := by unfold distToNearestInt; simpa [abs_of_nonneg (dist_nonneg : 0 ≤ dist x y)] using round_le (dist x y) 0
    exact not_le_of_gt hlt ((hsep hx hy hne).trans hn)
  refine le_csSup hbdd ⟨0, (Finset.univ : Finset (Fin m → Fin (k - 1))).image pt, ?_, ?_, ?_⟩
  · have hinj : Function.Injective (@pt k m) := fun d e h => by_contra fun hne => by
      obtain ⟨i, D, hD, _, hx, _⟩ := dig_sep hk d e hne
      have heq : (val k d : ℝ) = val k e := congrArg (· 0) h
      rw [heq, sub_self, abs_zero, mul_zero] at hx; exact not_le_of_gt (by positivity : 0 < D * (k : ℝ) ^ i) hx
    simp [Finset.card_image_of_injective _ hinj]
  · intro x hx; obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 hx
    refine closedBall_subset_closedBall hX ?_
    have hk2 : k ≤ k ^ 2 := by nlinarith
    have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have vle {b} (hkb : k ≤ b) : (val b d : ℝ) ≤ (b : ℝ) ^ m := by
      have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hk.trans hkb
      have hkb' : (k : ℝ) ≤ b := by exact_mod_cast hkb
      have hp : 1 ≤ (b : ℝ) ^ m := one_le_pow₀ (by linarith)
      exact le_of_mul_le_mul_left ((val_bds hk (hk.trans hkb) d).2.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))) (by linarith)
    let B : ℝ := 8 * (k : ℝ) ^ 2 * ((k : ℝ) ^ 2) ^ m
    have hB : 0 ≤ B := by positivity
    have hk2' : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hk2
    have h1 : (val k d : ℝ) ≤ B := (vle le_rfl).trans ((by gcongr : (k : ℝ) ^ m ≤ ((k : ℝ) ^ 2) ^ m).trans
      (by simpa [B] using mul_le_mul_of_nonneg_right (by nlinarith : (1 : ℝ) ≤ 8 * (k : ℝ) ^ 2) (by positivity : 0 ≤ ((k : ℝ) ^ 2) ^ m)))
    have h2 : (ht d : ℝ) ≤ B := by dsimp [ht, B]; push_cast; exact mul_le_mul_of_nonneg_left (by simpa using vle hk2) (by positivity)
    have h10 := (val_bds hk hk d).1; have h20 : 0 ≤ (ht d : ℝ) := by have := (val_bds hk (hk.trans hk2) d).1; dsimp [ht]; push_cast; positivity
    have hs1 : (val k d : ℝ) ^ 2 ≤ B ^ 2 := by gcongr
    have hs2 : (ht d : ℝ) ^ 2 ≤ B ^ 2 := by gcongr
    rw [mem_closedBall, EuclideanSpace.dist_eq]
    simp only [Fin.sum_univ_two, pt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.zero_apply, Real.dist_eq, sub_zero, sq_abs]
    rw [show 16 * (k : ℝ) ^ 2 * ((k : ℝ) ^ 2) ^ m = 2 * B by dsimp [B]; ring, sqrt_le_iff]
    exact ⟨by positivity, by nlinarith only [hs1, hs2, sq_nonneg B]⟩
  · intro x hx y hy hxy
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 hx; obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hy
    exact (pt_sep hk hδ hδh hsm d e fun h => hxy (congrArg pt h)).le

theorem main : type_of% @Erdos466.erdos_466.variants.sarkozy := by
  refine ⟨(1 / 64 : ℝ) ^ 7, by norm_num, fun δ hδ hδ₀ => ?_⟩
  let e := δ ^ (1 / 7 : ℝ); have he : 0 < e := by positivity
  have he7 : e ^ 7 = δ := by dsimp [e]; rw [← rpow_natCast, ← rpow_mul hδ.le]; norm_num
  have he64 : e ≤ 1 / 64 := by
    by_contra! h
    have hp : (1 / 64 : ℝ) ^ 7 < e ^ 7 := by gcongr
    rw [he7] at hp; linarith only [hp, hδ₀]
  let k := ⌈4 / e⌉₊
  have hke : 4 ≤ (k : ℝ) * e := (div_le_iff₀ he).1 (Nat.le_ceil _)
  have hkeu : (k : ℝ) * e ≤ 5 := by
    have := (lt_div_iff₀ he).1 (show (k : ℝ) < (4 + e) / e by rw [add_div, div_self he.ne']; exact Nat.ceil_lt_add_one (by positivity))
    linarith only [this, he64]
  have hk4 : (4 : ℝ) ≤ k := hke.trans (by simpa using mul_le_mul_of_nonneg_left (by linarith : e ≤ 1) (Nat.cast_nonneg k))
  have hk : 2 ≤ k := by exact_mod_cast (show (2 : ℝ) ≤ k by linarith)
  have hsm : 48 * δ * (k : ℝ) ^ 4 ≤ 1 := by
    rw [← he7]; calc 48 * e ^ 7 * (k : ℝ) ^ 4 = 48 * e ^ 3 * ((k : ℝ) * e) ^ 4 := by ring
      _ ≤ 48 * (1 / 64 : ℝ) ^ 3 * 5 ^ 4 := by gcongr
      _ ≤ 1 := by norm_num
  have hlogk : (1 - e) * log k ≤ log ((k - 1 : ℕ) : ℝ) := by
    have hk0 : (0 : ℝ) < k := by linarith
    have hkm0 : 0 < (k : ℝ) - 1 := by linarith
    have hlog1 : 1 ≤ log k := by rw [← log_exp 1]; exact log_le_log (exp_pos _) (by linarith [exp_one_lt_d9])
    have hRat := log_le_sub_one_of_pos (div_pos hk0 hkm0)
    rw [log_div hk0.ne' hkm0.ne', show (k : ℝ) / ((k : ℝ) - 1) - 1 = 1 / ((k : ℝ) - 1) by field_simp; ring] at hRat
    have hRec : 1 / ((k : ℝ) - 1) ≤ e := (div_le_iff₀ hkm0).2 (by linarith only [hke, he64])
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; linarith only [hRat, hRec, mul_le_mul_of_nonneg_left hlog1 he.le]
  let L := log k; let B := 16 * (k : ℝ) ^ 2; let β := (1 - e) / 2
  have hβ : 0 < β := by dsimp [β]; linarith
  have hL : 0 < L := log_pos (by linarith)
  have hB : 0 < B := by positivity
  filter_upwards [eventually_ge_atTop B, tendsto_log_atTop.eventually_ge_atTop (2 * (β * (log B + 2 * L) + 1) / e)] with X hX hLX
  have hX0 : 0 < X := hB.trans_le hX
  let u := (log X - log B) / (2 * L); let m := ⌊u⌋₊
  have hm1 : (m : ℝ) * (2 * L) ≤ log X - log B := (le_div_iff₀ (by positivity : 0 < 2 * L)).1 (Nat.floor_le (div_nonneg (sub_nonneg.2 (log_le_log hB hX)) (by positivity)))
  have hm2 : log X - log B < ((m : ℝ) + 1) * (2 * L) := (div_lt_iff₀ (by positivity : 0 < 2 * L)).1 (Nat.lt_floor_add_one u)
  have hrad : B * ((k : ℝ) ^ 2) ^ m ≤ X := (log_le_log_iff (by positivity) hX0).1 (by
    rw [log_mul hB.ne' (by positivity), log_pow, log_pow]; norm_num only [Nat.cast_ofNat]; linarith only [hm1])
  have hN := pow_le_N hk hδ (hδ₀.trans (by norm_num)) hsm hrad
  have hls : (1 / 2 - e) * log X < (m : ℝ) * log ((k - 1 : ℕ) : ℝ) := calc
    (1 / 2 - e) * log X < β * (log X - log B - 2 * L) := by dsimp [β] at hLX ⊢; linarith only [(div_le_iff₀ he).1 hLX]
    _ < β * ((m : ℝ) * (2 * L)) := mul_lt_mul_of_pos_left (by linarith only [hm2]) hβ
    _ = (m : ℝ) * ((1 - e) * L) := by dsimp [β]; ring
    _ ≤ (m : ℝ) * log ((k - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hlogk (Nat.cast_nonneg m)
  have hkminus : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  exact ((log_lt_log_iff (rpow_pos_of_pos hX0 _) (pow_pos hkminus _)).1 (by rw [log_rpow hX0, log_pow]; exact hls)).trans_le (by exact_mod_cast hN)

end OMA.E466

theorem OMA.solution : type_of% @Erdos466.erdos_466.variants.sarkozy := OMA.E466.main
