import FormalConjectures.ErdosProblems.«660»

open AffineMap Finset
open scoped EuclideanGeometry

namespace OMA.E660
open scoped Classical
noncomputable section

private def turn (a b c : ℝ²) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
private lemma turn_cycle (a b c : ℝ²) : turn b c a = turn a b c := by unfold turn; ring
private lemma turn_swap (a b c : ℝ²) : turn c b a = -turn a b c := by unfold turn; ring

private lemma intercept (σ : ℝ) (p q z A : ℝ²) (h : σ * turn p q A + σ * turn p z q ≠ 0) :
    lineMap z A (σ * turn p z q / (σ * turn p q A + σ * turn p z q)) =
      lineMap p q (σ * turn A p z / (σ * turn p q A + σ * turn p z q)) := by
  have hz (h : 0 < 2) : (⟨0, h⟩ : Fin 2) = 0 := rfl
  have ho (h : 1 < 2) : (⟨1, h⟩ : Fin 2) = 1 := rfl
  ext i
  fin_cases i <;> simp only [lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add' _ _ _ h, div_add' _ _ _ h, div_left_inj' h] <;> simp only [turn, hz, ho] <;> ring

private lemma shorten_left (σ : ℝ) (A p z q B : ℝ²)
    (hv : 0 ≤ σ * turn p q B) (hvu : σ * turn p q B ≤ σ * turn p q A)
    (hw : 0 < σ * turn p z q) (hap : 0 < σ * turn A p z)
    (hqb : 0 ≤ σ * turn z q B) (hab : 0 ≤ σ * turn A z B) (hd : dist A z ≤ dist A B) : dist p z < dist p q := by
  let u := σ * turn p q A; let v := σ * turn p q B; let w := σ * turn p z q
  have hu : 0 ≤ u := hv.trans hvu
  have hu' : 0 < u + w := by positivity
  have hvw : 0 < v + w := by positivity
  let a := σ * turn A p z / (u + w); let b := σ * turn B p z / (v + w); let s := w / (u + w); let t := w / (v + w)
  have ha : 0 < a := div_pos hap hu'
  have hgap : σ * turn B p z * (u + w) - σ * turn A p z * (v + w) = w * (σ * turn A z B) := by dsimp [u, v, w, turn]; ring
  have hab' : a ≤ b := (div_le_div_iff₀ hu' hvw).2 (by nlinarith [mul_nonneg hw.le hab])
  have hb : b ≤ 1 := (div_le_one hvw).2 (by linarith [show v + w - σ * turn B p z = σ * turn z q B by dsimp [v, w, turn]; ring])
  have hst : s ≤ t := div_le_div_of_nonneg_left hw.le hvw (by dsimp [u, v]; linarith)
  have hQR : dist (lineMap z A s) z ≤ dist (lineMap z A s) (lineMap z B t) := by
    have ht : 0 < t := div_pos hw hvw; have hs : 0 ≤ s := div_nonneg hw.le hu'.le
    let P := lineMap z A (s / t)
    have hP : lineMap z P t = lineMap z A s := by rw [show P = _ from rfl, lineMap_lineMap_right]; congr 1; field_simp
    have he : dist A P + dist P z = dist A z := by
      rw [show P = _ from rfl, dist_right_lineMap, dist_lineMap_left, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 ((div_le_one ht).2 hst)), Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs ht.le), dist_comm A z]; ring
    have hdil : dist (lineMap z P t) (lineMap z B t) = |t| * dist P B := by
      rw [dist_eq_norm, lineMap_apply_module', lineMap_apply_module', add_sub_add_right_eq_sub, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
    rw [← hP, dist_lineMap_left, hdil, Real.norm_eq_abs, dist_comm z P]
    exact mul_le_mul_of_nonneg_left (by linarith [dist_triangle A P B]) (abs_nonneg t)
  rw [intercept σ p q z A hu'.ne', intercept σ p q z B hvw.ne', dist_lineMap_lineMap, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hab')] at hQR
  have htri : dist p z < dist p (lineMap p q a) + dist (lineMap p q a) z := dist_lt_dist_add_dist_iff.2 fun ⟨r, _, hr⟩ => by
    have he := congrArg (fun X => σ * turn p X z) hr
    have hlt : ∀ X c, turn p (lineMap p X c) z = c * turn p X z := fun X c => by
      simp only [turn, lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    simp only [hlt] at he
    rw [show turn p z z = 0 by unfold turn; ring, show turn p q z = -turn p z q by unfold turn; ring] at he
    nlinarith [mul_pos ha hw]
  rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_pos ha] at htri
  nlinarith [mul_nonneg (sub_nonneg.2 hb) (dist_nonneg (x := p) (y := q))]

private lemma trim (v : ℕ → ℝ²) (k : ℕ) (orient : ∀ a b c : ℕ, a < b → b < c → c ≤ k → 0 < turn (v a) (v b) (v c))
    (diam : ∀ a b : ℕ, dist (v a) (v b) ≤ dist (v 0) (v k)) (p q : ℕ) (hpq : p + 1 < q) (hqk : q < k) :
    dist (v p) (v (q - 1)) < dist (v p) (v q) ∨ dist (v (p + 1)) (v q) < dist (v p) (v q) := by
  have pq : p < q := by omega
  have zp : 0 ≤ turn (v 0) (v p) (v q) := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [turn]
    · exact (orient 0 p q hp pq hqk.le).le
  have pk : 0 < turn (v p) (v q) (v k) := orient p q k pq hqk le_rfl
  by_cases far : turn (v p) (v q) (v k) ≤ turn (v 0) (v p) (v q)
  · left
    have hp : 0 < p := by
      by_contra! h
      have : p = 0 := by omega
      simp [this, turn] at far pk; linarith
    exact shorten_left 1 (v 0) (v p) (v (q - 1)) (v q) (v k) (by simpa using pk.le) (by simpa only [one_mul, turn_cycle (v 0) (v p) (v q)] using far)
      (by simpa using orient p (q - 1) q (by omega) (by omega) hqk.le) (by simpa using orient 0 p (q - 1) hp (by omega) (by omega))
      (by simpa using (orient (q - 1) q k (by omega) hqk le_rfl).le) (by simpa using (orient 0 (q - 1) k (by omega) (by omega) le_rfl).le) (diam 0 (q - 1))
  · right
    have rev (i j l : ℕ) : (-1 : ℝ) * turn (v l) (v j) (v i) = turn (v i) (v j) (v l) := by rw [turn_swap]; ring
    rw [dist_comm (v (p + 1)) (v q), dist_comm (v p) (v q)]
    refine shorten_left (-1) (v k) (v q) (v (p + 1)) (v p) (v 0) (by rwa [rev]) (by rw [rev, rev, ← turn_cycle (v k) (v p) (v q)]; exact (lt_of_not_ge far).le)
      (by rw [rev]; exact orient p (p + 1) q (by omega) hpq hqk.le) (by rw [rev]; exact orient (p + 1) q k hpq hqk le_rfl)
      (by rw [rev]; rcases Nat.eq_zero_or_pos p with rfl | hp
          · simp [turn]
          · exact (orient 0 p (p + 1) hp (by omega) (by omega)).le)
      (by rw [rev]; exact (orient 0 (p + 1) k (by omega) (by omega) le_rfl).le) (by rw [dist_comm (v k) (v 0)]; exact diam k (p + 1))

private lemma smaller {D : Finset ℝ} {x y : ℝ} (hx : x < y) (hy : y ∈ D) : (D.filter (· ≤ x)).card < (D.filter (· ≤ y)).card :=
  card_lt_card <| Finset.ssubset_iff_subset_ne.2 ⟨fun _ ha => mem_filter.2 ⟨(mem_filter.1 ha).1, (mem_filter.1 ha).2.trans hx.le⟩, fun h => by
    have m : y ∈ D.filter (· ≤ y) := mem_filter.2 ⟨hy, le_rfl⟩; rw [← h] at m; exact hx.not_ge (mem_filter.1 m).2⟩

private lemma chain {D : Finset ℝ} (v : ℕ → ℕ → ℝ) (k : ℕ) (mem : ∀ p q, p < q → q < k → v p q ∈ D)
    (short : ∀ p q, p + 1 < q → q < k → v p (q - 1) < v p q ∨ v (p + 1) q < v p q) (p q : ℕ) (hp : p < q) (hq : q < k) :
    q - p ≤ (D.filter (· ≤ v p q)).card := by
  have hm := mem p q hp hq
  by_cases h1 : p + 1 = q
  · have : 0 < (D.filter (· ≤ v p q)).card := card_pos.2 ⟨v p q, by simp [hm]⟩; omega
  · rcases short p q (by omega) hq with h | h
    · have := chain v k mem short p (q - 1) (by omega) (by omega); have := smaller h hm; omega
    · have := chain v k mem short (p + 1) q (by omega) hq; have := smaller h hm; omega
termination_by q - p

private lemma mod_off {n : ℕ} (hn : 0 < n) (i p : ℕ) (hp : p < n) : (i + p) % n = if i % n + p < n then i % n + p else i % n + p - n := by
  have hi := Nat.mod_lt i hn; rw [Nat.add_mod, Nat.mod_eq_of_lt hp]
  split_ifs with h; exact Nat.mod_eq_of_lt h; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private def dot (a d x : ℝ²) : ℝ := (d 0 - a 0) * (x 0 - a 0) + (d 1 - a 1) * (x 1 - a 1)
private def len (a b : ℝ²) : ℝ := (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2
private def slope (a d x : ℝ²) := turn a d x / dot a d x

private lemma norm_pos {a b : ℝ²} (hne : a ≠ b) : 0 < len a b := by
  by_contra! h; apply hne; dsimp [len] at h
  have : b 0 - a 0 = 0 := by nlinarith [sq_nonneg (b 1 - a 1)]
  have : b 1 - a 1 = 0 := by nlinarith [sq_nonneg (b 0 - a 0)]
  ext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> linarith

private lemma no_tri {P : Finset ℝ²} (hc : ConvexIndependent ℝ ((↑) : ↥(P : Set ℝ²) → ℝ²))
    {a b c x : ℝ²} (ha : a ∈ P) (hb : b ∈ P) (hd : c ∈ P) (hx : x ∈ P) (na : a ≠ x) (nb : b ≠ x) (nc : c ≠ x)
    {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (hlr : l + r ≤ 1) (eq : (1 - l - r) • a + l • b + r • c = x) : False :=
  convexIndependent_set_iff_notMem_convexHull_sdiff.1 hc x hx <|
    mem_convexHull_of_exists_fintype (ι := Fin 3) ![1 - l - r, l, r] ![a, b, c]
      (fun i => by fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three]; ring)
      (fun i => by fin_cases i <;> simp [ha, hb, hd, na, nb, nc]) (by simpa [Fin.sum_univ_three, add_assoc] using eq)

private lemma slope_strict {a d b c : ℝ²} (ad : a ≠ d) (pb : 0 < dot a d b) (pc : 0 < dot a d c) (h : slope a d b < slope a d c) : 0 < turn a b c :=
  pos_of_mul_pos_right (by rw [show len a d * turn a b c = dot a d b * turn a d c - turn a d b * dot a d c by dsimp [dot, turn, len]; ring]; linarith [(div_lt_div_iff₀ pb pc).1 h]) (norm_pos ad).le

private lemma ordering (P : Finset ℝ²) (hn : 2 ≤ P.card) (hc : ConvexIndependent ℝ ((↑) : ↥(P : Set ℝ²) → ℝ²)) :
    ∃ e : Fin P.card ≃ ↥P, ∀ i j k, i < j → j < k → 0 < turn (e i) (e j) (e k) := by
  obtain ⟨u, hu, v, hv, uv⟩ := one_lt_card.1 hn; have non : P.Nonempty := ⟨u, hu⟩
  obtain ⟨⟨a, d⟩, mem, diam⟩ := (P ×ˢ P).exists_max_image (fun w => len w.1 w.2) (non.product non)
  obtain ⟨ha, hd⟩ := mem_product.1 mem
  have ad : a ≠ d := fun e => by have H := diam (u, v) (mem_product.2 ⟨hu, hv⟩); simp [e, len] at H; exact (not_le.2 (norm_pos uv)) H
  have dp (x : ℝ²) (hx : x ∈ P) (ax : x ≠ a) : 0 < dot a d x := by
    have H := diam (d, x) (mem_product.2 ⟨hd, hx⟩); have := norm_pos ax.symm; dsimp [len] at H this; dsimp [dot]; nlinarith
  obtain ⟨x₀, _, hmin⟩ := P.exists_min_image (slope a d) non
  let key (x : ℝ²) : ℝ := if x = a then slope a d x₀ - 1 else slope a d x
  have other (x : ℝ²) (hx : x ∈ P) (nx : x ≠ a) : key a < key x := by simp only [key, if_pos rfl, if_neg nx]; linarith [hmin x hx]
  have amin (x : ℝ²) (hx : x ∈ P) : key a ≤ key x := by by_cases h : x = a; simp [h]; exact (other x hx h).le
  have no_ray (x y : ℝ²) (hx : x ∈ P) (hy : y ∈ P) (ax : a ≠ x) (yx : y ≠ x) (px : 0 < dot a d x) (py : 0 < dot a d y)
      (short : dot a d x ≤ dot a d y) (ray : turn a x y = 0) : False := by
    let l := dot a d x / dot a d y
    refine no_tri hc ha hy ha hx ax yx ax (l := l) (r := 0) (by dsimp [l]; positivity) le_rfl (by dsimp [l]; simpa using (div_le_one py).2 short) ?_
    ext i; simp only [sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_smul, add_zero]; dsimp only [l]; field_simp [py.ne']
    dsimp [turn] at ray; dsimp [dot]; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · linear_combination -(d 1 - a 1) * ray
    · linear_combination (d 0 - a 0) * ray
  have inj : Set.InjOn key P := fun x hx y hy eq => by
    by_cases nx : x = a; · subst x; by_contra ny; exact (other y hy (Ne.symm ny)).ne eq
    by_cases ny : y = a; · subst y; exact ((other x hx nx).ne' eq).elim
    by_contra neq
    have px := dp x hx nx; have py := dp y hy ny
    have cross := (div_eq_div_iff px.ne' py.ne').1 (by simpa [key, nx, ny] using eq : slope a d x = slope a d y)
    have ray : turn a x y = 0 := (mul_eq_zero.1 (by rw [show len a d * turn a x y = dot a d x * turn a d y - turn a d x * dot a d y by dsimp [len, turn, dot]; ring]; linarith)).resolve_left (norm_pos ad).ne'
    rcases le_total (dot a d x) (dot a d y) with h | h
    · exact no_ray x y hx hy (Ne.symm nx) (Ne.symm neq) px py h ray
    · exact no_ray y x hy hx (Ne.symm ny) neq py px h (by dsimp [turn] at ray ⊢; linarith)
  let keys := P.image key
  let g (x : ↥P) : ↥keys := ⟨key x, mem_image_of_mem _ x.2⟩
  let equiv := Equiv.ofBijective g ⟨fun x y eq => Subtype.ext (inj x.2 y.2 (congrArg Subtype.val eq)), fun y => let ⟨x, hx, eq⟩ := mem_image.1 y.2; ⟨⟨x, hx⟩, Subtype.ext eq⟩⟩
  let o := keys.orderIsoOfFin (card_image_of_injOn inj)
  let e : Fin P.card ≃ ↥P := o.toEquiv.trans equiv.symm
  have kval (i : Fin P.card) : key (e i) = (o i).1 := congrArg Subtype.val (equiv.apply_symm_apply (o i))
  have inc {i j : Fin P.card} (lt : i < j) : key (e i) < key (e j) := by rw [kval, kval]; exact o.strictMono lt
  refine ⟨e, fun i j k ij jk => ?_⟩
  have xy := inc ij; have yz := inc jk
  have ny : (e j).1 ≠ a := fun eq => by rw [eq] at xy; exact xy.not_ge (amin _ (e i).2)
  have nz : (e k).1 ≠ a := fun eq => by rw [eq] at yz; exact yz.not_ge (amin _ (e j).2)
  have syz : slope a d (e j) < slope a d (e k) := by simpa [key, ny, nz] using yz
  have tri := slope_strict ad (dp _ (e j).2 ny) (dp _ (e k).2 nz) syz
  by_cases nx : (e i).1 = a; · simpa [nx] using tri
  have sxy : slope a d (e i) < slope a d (e j) := by simpa [key, nx, ny] using xy
  have habc := slope_strict ad (dp _ (e i).2 nx) (dp _ (e j).2 ny) sxy
  have habd := slope_strict ad (dp _ (e i).2 nx) (dp _ (e k).2 nz) (sxy.trans syz)
  by_contra! bad
  have lr : turn a (e j) (e k) / turn a (e i) (e k) + turn a (e i) (e j) / turn a (e i) (e k) ≤ 1 := by
    rw [← add_div, div_le_one habd]; dsimp [turn] at bad ⊢; linarith
  exact no_tri hc ha (e i).2 (e k).2 (e j).2 ny.symm (fun eq => xy.ne (congrArg key eq)) (fun eq => yz.ne' (congrArg key eq))
    (by positivity) (by positivity) lr <| by
      ext m; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [habd.ne']; dsimp [turn]; rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> ring

end
end OMA.E660

open Finset OMA.E660 in
theorem OMA.solution : type_of% @Erdos660.erdos_660.variants.altman_planar := by
  classical
  intro n P card extreme _
  subst n; by_cases hn : 2 ≤ P.card; swap; · omega
  obtain ⟨e, pos⟩ := ordering P hn extreme
  have nz : 0 < P.card := by omega
  let u (i : ℕ) : ℝ² := e ⟨i % P.card, Nat.mod_lt _ nz⟩
  have periodic (i : ℕ) : u (i + P.card) = u i := by simp [u]
  have inside (i : ℕ) : u i ∈ P := (e _).2
  have apart (i k : ℕ) (hk : 0 < k) (kn : k < P.card) : u i ≠ u (i + k) := fun eq => by
    have h := congrArg Fin.val (e.injective (Subtype.ext eq))
    have hi := Nat.mod_lt i nz
    have h0 := mod_off nz i 0 (by omega); have h1 := mod_off nz i k kn
    simp only [u, Nat.add_zero] at h h0; split_ifs at h0 h1 <;> omega
  let D := distanceSet P
  have mem (x y : ℝ²) (hx : x ∈ P) (hy : y ∈ P) (ne : x ≠ y) : dist x y ∈ D := mem_image.2 ⟨(x, y), mem_offDiag.2 ⟨hx, hy, ne⟩, rfl⟩
  let d := D.max' ⟨_, mem _ _ (inside 0) (inside 1) (apart 0 1 (by decide) (by omega))⟩
  obtain ⟨⟨x, y⟩, hxy, xy⟩ := mem_image.1 (max'_mem D _); obtain ⟨hx, hy, hne⟩ := mem_offDiag.1 hxy
  have maxd (i j : ℕ) : dist (u i) (u j) ≤ d := by
    by_cases eq : u i = u j; · rw [eq, dist_self, ← show dist x y = d from xy]; exact dist_nonneg
    · exact le_max' _ _ (mem _ _ (inside _) (inside _) eq)
  have pick (z : ↥P) : u (e.symm z).1 = z := by simp [u, Nat.mod_eq_of_lt (e.symm z).2]
  let a := e.symm ⟨x, hx⟩; let b := e.symm ⟨y, hy⟩
  have ne : a.1 ≠ b.1 := fun h => hne ((pick _).symm.trans ((congrArg u h).trans (pick _)))
  have att : ∃ i k : ℕ, 0 < k ∧ k < P.card ∧ dist (u i) (u (i + k)) = d := (lt_or_gt_of_ne ne).elim
    (fun ab => ⟨a.1, b.1 - a.1, by omega, by have := b.2; omega, by rwa [show a.1 + (b.1 - a.1) = b.1 by omega, pick, pick]⟩)
    (fun ba => ⟨b.1, a.1 - b.1, by omega, by have := a.2; omega, by rwa [show b.1 + (a.1 - b.1) = a.1 by omega, pick, pick, dist_comm]⟩)
  let K := (range P.card).filter fun k => 0 < k ∧ ∃ i, dist (u i) (u (i + k)) = d
  have defK (k : ℕ) : k ∈ K ↔ k < P.card ∧ 0 < k ∧ ∃ i, dist (u i) (u (i + k)) = d := by simp [K]
  obtain ⟨i₀, k₀, hk₀, hn', hd₀⟩ := att
  let k := K.max' ⟨k₀, (defK k₀).2 ⟨hn', hk₀, i₀, hd₀⟩⟩
  obtain ⟨kn, kpos, i, di⟩ := (defK k).1 (max'_mem ..)
  have rev (j c : ℕ) (hcp : 0 < c) (hcn : c < P.card) (h : dist (u j) (u (j + c)) = d) : P.card - c ≤ k :=
    le_max' _ _ ((defK _).2 ⟨by omega, by omega, j + c, by rw [show j + c + (P.card - c) = j + P.card by omega, periodic, dist_comm, h]⟩)
  have back := rev i k kpos kn di
  have dmem : d ∈ D := di ▸ mem _ _ (inside _) (inside _) (apart i k kpos kn)
  change P.card / 2 ≤ D.card
  by_cases low : k = 1; · have : 0 < D.card := card_pos.2 ⟨_, dmem⟩; omega
  let v (p q : ℕ) := dist (u (i + p)) (u (i + q))
  have vm (p q : ℕ) (pq : p < q) (qk : q < k) : v p q ∈ D := by
    have := mem _ _ (inside (i + p)) (inside (i + p + (q - p))) (apart (i + p) (q - p) (by omega) (by omega))
    simpa only [show i + p + (q - p) = i + q by omega] using this
  have hshort : ∀ p q, p + 1 < q → q < k → v p (q - 1) < v p q ∨ v (p + 1) q < v p q :=
    trim (fun t => u (i + t)) k (fun p q r pq qr rk => by
      let fa : Fin P.card := ⟨(i + p) % P.card, Nat.mod_lt _ nz⟩
      let fb : Fin P.card := ⟨(i + q) % P.card, Nat.mod_lt _ nz⟩
      let fc : Fin P.card := ⟨(i + r) % P.card, Nat.mod_lt _ nz⟩
      have hi := Nat.mod_lt i nz
      have ord : (fa < fb ∧ fb < fc) ∨ (fb < fc ∧ fc < fa) ∨ (fc < fa ∧ fa < fb) := by
        change ((i + p) % P.card < (i + q) % P.card ∧ (i + q) % P.card < (i + r) % P.card) ∨
          ((i + q) % P.card < (i + r) % P.card ∧ (i + r) % P.card < (i + p) % P.card) ∨
          ((i + r) % P.card < (i + p) % P.card ∧ (i + p) % P.card < (i + q) % P.card)
        rw [mod_off nz i p (by omega), mod_off nz i q (by omega), mod_off nz i r (by omega)]; split_ifs <;> omega
      rcases ord with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact pos _ _ _ h1 h2
      · exact (turn_cycle _ _ _).symm ▸ (turn_cycle _ _ _).symm ▸ pos _ _ _ h1 h2
      · exact (turn_cycle _ _ _).symm ▸ pos _ _ _ h1 h2)
      (fun p q => by simpa only [Nat.add_zero, di] using maxd (i + p) (i + q))
  have steps := chain v k vm hshort 0 (k - 1) (by omega) (by omega); simp only [Nat.sub_zero] at steps
  have le : (D.filter (· ≤ v 0 (k - 1))).card ≤ D.card := card_filter_le _ _
  by_cases half : P.card / 2 ≤ k - 1; · omega
  have lt : v 0 (k - 1) < d := lt_of_le_of_ne (maxd _ _) fun h => by have := rev i (k - 1) (by omega) (by omega) (by simpa [v] using h); omega
  have inc := smaller lt dmem; have full : (D.filter (· ≤ d)).card ≤ D.card := card_filter_le _ _; omega
