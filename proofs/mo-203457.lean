import OMAStatements.S_mo_203457

open Finset OMA.S_mo_203457

namespace TorusLattice

variable {n : ℕ} {q : ℤ} {x e : DivClass n} {S : Finset (Fin n)}

private abbrev A (n : ℕ) : DivClass n := uniformClass 3 1 univ
private abbrev root (S : Finset (Fin n)) := uniformClass 1 1 S
private def reflectIn (S : Finset (Fin n)) (x : DivClass n) :=
  x + intersection x (root S) • root S

private lemma symmPair (x y : DivClass n) : intersection x y = intersection y x := by
  simp only [intersection, mul_comm]

private lemma pairUniform (x : DivClass n) (d m : ℤ) (S : Finset (Fin n)) :
    intersection x (uniformClass d m S) = x.1 * d - (∑ i ∈ S, x.2 i) * m := by
  simp [intersection, uniformClass, mul_ite, sum_mul]

private lemma selfUniform (d m : ℤ) (S : Finset (Fin n)) :
    intersection (uniformClass d m S) (uniformClass d m S) =
      d * d - S.card * m * m := by
  rw [pairUniform]
  have ht : (∑ i ∈ S, (uniformClass d m S).2 i) = ∑ _i ∈ S, m :=
    sum_congr rfl fun _ hi => if_pos hi
  rw [ht]
  simp [uniformClass]

private lemma antiUniform (d m : ℤ) (S : Finset (Fin n)) :
    intersection (uniformClass d m S) (A n) = 3 * d - S.card * m := by
  rw [symmPair, pairUniform]
  simp [A, uniformClass]

private lemma pairShift (x y z : DivClass n) (t : ℤ) :
    intersection (x + t • y) z = intersection x z + t * intersection y z := by
  simp only [intersection, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_assoc,
    ← mul_sum]
  ring

private lemma reflectPair (x y : DivClass n) (S : Finset (Fin n)) :
    intersection (reflectIn S x) y =
      intersection x y + intersection x (root S) * intersection (root S) y :=
  pairShift _ _ _ _

private lemma rootSq (h : S.card = 3) : intersection (root S) (root S) = -2 := by
  norm_num [root, selfUniform, h]

private lemma reflectAnti (h : S.card = 3) (x : DivClass n) :
    intersection (reflectIn S x) (A n) = intersection x (A n) := by
  rw [reflectPair, antiUniform, h]
  norm_num

private lemma reflectAdj (x y : DivClass n) (S : Finset (Fin n)) :
    intersection (reflectIn S x) y = intersection x (reflectIn S y) := by
  rw [reflectPair, symmPair x (reflectIn S y), reflectPair, symmPair y x,
    symmPair (root S) y, symmPair (root S) x, mul_comm (intersection x (root S))]

private lemma reflectTwice (h : S.card = 3) (x : DivClass n) :
    reflectIn S (reflectIn S x) = x := by
  have hr : intersection (reflectIn S x) (root S) = -intersection x (root S) := by
    rw [reflectPair, rootSq h]
    ring
  unfold reflectIn at hr ⊢
  rw [hr, neg_smul, add_neg_cancel_right]

private lemma reflectSq (h : S.card = 3) (x : DivClass n) :
    intersection (reflectIn S x) (reflectIn S x) = intersection x x := by
  rw [reflectAdj, reflectTwice h]

private lemma reflectDeg (x : DivClass n) (S : Finset (Fin n)) :
    (reflectIn S x).1 = 2 * x.1 - ∑ i ∈ S, x.2 i := by
  unfold reflectIn root
  rw [pairUniform]
  change x.1 + (x.1 * 1 - (∑ i ∈ S, x.2 i) * 1) * (1 : ℤ) = _
  ring

private lemma subsetSquares (x : DivClass n) (S : Finset (Fin n)) :
    (∑ i ∈ S, x.2 i) ^ 2 ≤ (S.card : ℤ) * (x.1 ^ 2 - intersection x x) := by
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℤ)) x.2
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp only [intersection, sq, sub_sub_cancel]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mul_self_nonneg _)

-- Small degrees need integrality as well as Cauchy-Schwarz.
private lemma exceptionalSmall (he : 0 ≤ e.1) (hs : intersection e e = -1)
    (ha : intersection e (A n) = 1) (h : e.1 ≤ 1) (S : Finset (Fin n)) :
    (∑ i ∈ S, e.2 i) ≤ 2 * e.1 := by
  unfold intersection at hs
  rw [pairUniform] at ha
  by_cases hd : e.1 = 0
  · have hle : (∑ i ∈ S, (e.2 i * e.2 i + e.2 i)) ≤
        ∑ i, (e.2 i * e.2 i + e.2 i) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro i _ _
      nlinarith [Int.le_self_sq (-e.2 i)]
    rw [sum_add_distrib, sum_add_distrib] at hle
    have hn : 0 ≤ ∑ i ∈ S, e.2 i * e.2 i := sum_nonneg fun i _ => mul_self_nonneg _
    rw [hd] at hs ha ⊢
    linarith
  · have hd1 : e.1 = 1 := by omega
    have hle : (∑ i ∈ S, e.2 i) ≤ ∑ i, e.2 i * e.2 i := by
      calc
        _ ≤ ∑ i ∈ S, e.2 i * e.2 i :=
          sum_le_sum fun i _ => by simpa [sq] using Int.le_self_sq (e.2 i)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => mul_self_nonneg _
    rw [hd1] at hs ⊢
    linarith

private lemma boundThree (he : 0 ≤ e.1) (hs : intersection e e = -1)
    (ha : intersection e (A n) = 1) (hS : S.card ≤ 3) :
    (∑ i ∈ S, e.2 i) ≤ 2 * e.1 := by
  by_cases h : e.1 ≤ 1
  · exact exceptionalSmall he hs ha h S
  have hb := subsetSquares e S
  rw [hs] at hb
  have hc : (S.card : ℤ) ≤ 3 := by exact_mod_cast hS
  have ht := hb.trans (mul_le_mul_of_nonneg_right hc (by nlinarith))
  by_contra! hn
  have hd : 2 ≤ e.1 := by omega
  nlinarith [sq_nonneg ((∑ i ∈ S, e.2 i) - 2 * e.1)]

private lemma boundEight (he : 0 ≤ e.1) (hs : intersection e e = -1)
    (ha : intersection e (A n) = 1) (hS : S.card ≤ 8) :
    (∑ i ∈ S, e.2 i) ≤ 3 * e.1 := by
  by_cases h : e.1 ≤ 1
  · linarith [exceptionalSmall he hs ha h S]
  have hb := subsetSquares e S
  rw [hs] at hb
  have hc : (S.card : ℤ) ≤ 8 := by exact_mod_cast hS
  have ht := hb.trans (mul_le_mul_of_nonneg_right hc (by nlinarith))
  by_contra! hn
  have hd : 2 ≤ e.1 := by omega
  have hg : 3 * e.1 + 1 ≤ ∑ i ∈ S, e.2 i := by omega
  nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 3 * e.1 + 1) hg]

private lemma preserve (hq : 0 < q) (hx : torusData x q) (h : S.card = 3) :
    torusData (reflectIn S x) q := by
  obtain ⟨hd, hs, ha, hp⟩ := hx
  refine ⟨?_, (reflectSq h x).trans hs, (reflectAnti h x).trans ha, ?_⟩
  · rw [reflectDeg]
    have hb := subsetSquares x S
    rw [h, hs] at hb
    norm_num at hb
    by_contra! hn
    have hg : 2 * x.1 ≤ ∑ i ∈ S, x.2 i := by linarith
    nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 2 * x.1) hg]
  · intro e he hes hea
    rw [reflectAdj]
    apply hp _ _ ((reflectSq h e).trans hes) ((reflectAnti h e).trans hea)
    rw [reflectDeg]
    exact sub_nonneg.mpr (boundThree he hes hea h.le)

private lemma cubic (hq : 0 < q) (hc : (S.card : ℤ) = 9 - q) :
    torusData (uniformClass 3 1 S) q := by
  refine ⟨by change (0 : ℤ) < 3; decide, ?_, ?_, ?_⟩
  · rw [selfUniform, hc]
    ring
  · rw [antiUniform, hc]
    ring
  · intro e he hs ha
    rw [symmPair, pairUniform]
    have hS : S.card ≤ 8 := by omega
    linarith [boundEight he hs ha hS]

private lemma quartic (hc : S.card = 2) : torusData (uniformClass 4 2 S) 8 := by
  refine ⟨by change (0 : ℤ) < 4; decide, ?_, ?_, ?_⟩
  · norm_num [selfUniform, hc]
  · rw [antiUniform, hc]
    norm_num
  · intro e he hs ha
    rw [symmPair, pairUniform]
    have hS : S.card ≤ 3 := by omega
    linarith [boundThree he hs ha hS]

private lemma orbit {y : DivClass n} (hq : 0 < q) (hy : torusData y q)
    (h : Relation.ReflTransGen cremonaStep y x) : torusData x q := by
  induction h with
  | refl => exact hy
  | tail _ h ih =>
    obtain ⟨S, hS, rfl⟩ := h
    exact preserve hq ih hS

-- Pairings with Eᵢ and H − Eᵢ − Eⱼ.
private lemma nonneg (hx : torusData x q) (i : Fin n) : 0 ≤ x.2 i := by
  have h := hx.2.2.2 (uniformClass 0 (-1) {i}) (by exact le_rfl)
    (by norm_num [selfUniform]) (by rw [antiUniform]; norm_num)
  simpa [pairUniform] using h

private lemma pairBound (hx : torusData x q) {i j : Fin n} (hij : i ≠ j) :
    x.2 i + x.2 j ≤ x.1 := by
  have h := hx.2.2.2 (uniformClass 1 1 {i, j}) (by change (0 : ℤ) ≤ 1; decide)
    (by norm_num [selfUniform, hij]) (by rw [antiUniform]; norm_num [hij])
  simpa [pairUniform, hij, sub_nonneg] using h

-- Adjunction in plane coordinates, with the two largest multiplicities
-- removed from the sums when needed.
private def wt (a : ℤ) : ℤ := a * (a - 1)

private lemma genus (hx : torusData x q) :
    (∑ i, wt (x.2 i)) = x.1 * (x.1 - 3) := by
  have hs := hx.2.1
  have ha := hx.2.2.1
  unfold intersection at hs
  rw [pairUniform] at ha
  simp only [wt, mul_sub, mul_one, sum_sub_distrib]
  linarith

private lemma smallWt {a : ℤ} (ha : 0 ≤ a) (hb : a < 2) : wt a = 0 := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> norm_num [wt]

private lemma anotherLarge (hx : torusData x q) {i : Fin n} (hi : 2 ≤ x.2 i) :
    ∃ j ∈ (univ.erase i), 2 ≤ x.2 j := by
  by_contra! hn
  have hw := genus hx
  rw [sum_eq_single_of_mem i (mem_univ i) (fun j hj hji =>
    smallWt (nonneg hx j) (hn j (mem_erase.mpr ⟨hji, hj⟩)))] at hw
  unfold wt at hw
  have hd := hx.1
  by_cases ht : x.1 ≤ x.2 i + 1
  · have hp : 0 ≤ (x.2 i + 1 - x.1) * (x.2 i + x.1 - 2) :=
      mul_nonneg (by omega) (by omega)
    nlinarith only [hw, hp]
  · have hp : 0 ≤ (x.1 - x.2 i - 2) * (x.1 + x.2 i - 1) :=
      mul_nonneg (by omega) (by omega)
    nlinarith only [hw, hp, hi]

private lemma twoLarge {a b d : ℤ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : a + b ≤ d)
    (hw : wt a + wt b = d * (d - 3)) : d = 4 ∧ a = 2 ∧ b = 2 := by
  unfold wt at hw
  have h₁ : 0 ≤ (d - a - b) * (d + a + b - 3) := mul_nonneg (by omega) (by omega)
  have h₂ : 0 ≤ (a - 2) * (b - 2) := mul_nonneg (by omega) (by omega)
  have he : a + b = 4 := by nlinarith only [h₁, h₂, hw, ha, hb]
  have h : a = 2 := by omega
  have h' : b = 2 := by omega
  subst a b
  exact ⟨by nlinarith, rfl, rfl⟩

private lemma noThird {a b c d : ℤ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 1 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) (hd : a + b + c ≤ d)
    (hw : d * (d - 3) ≤ wt a + wt b + (3 * d - 1 - a - b) * (c - 1)) :
    False := by
  unfold wt at hw
  have h₁ : 0 ≤ (d - a - b - c) * (d + a + b - 2 * c) :=
    mul_nonneg (by omega) (by omega)
  have h₂ := mul_le_mul hca hcb (by omega : 0 ≤ c) (by omega : 0 ≤ a)
  by_cases h : c = 1
  · subst c
    have h₃ := mul_le_mul ha hb (by decide : (0 : ℤ) ≤ 2) (by omega : 0 ≤ a)
    nlinarith only [hw, h₁, h₃]
  · have h₃ : 2 ≤ c := by omega
    nlinarith only [hw, h₁, h₂, h₃]

private def reduced (x : DivClass n) : Prop :=
  ∀ S : Finset (Fin n), S.card = 3 → (∑ i ∈ S, x.2 i) ≤ x.1

private lemma splitTwo (f : Fin n → ℤ) {i j : Fin n} (hji : j ≠ i) :
    (∑ k, f k) = f i + f j + ∑ k ∈ (univ.erase i).erase j, f k := by
  rw [← add_sum_erase _ f (mem_univ i),
    ← add_sum_erase _ f (mem_erase.mpr ⟨hji, mem_univ j⟩), add_assoc]

private lemma restZero (hq : 0 < q) (hx : torusData x q) (hr : reduced x)
    {i j : Fin n} (hji : j ≠ i) (hi : 2 ≤ x.2 i) (hj : 2 ≤ x.2 j)
    (hmax : ∀ k ∈ (univ.erase i).erase j, x.2 k ≤ x.2 i ∧ x.2 k ≤ x.2 j) :
    ∀ k ∈ (univ.erase i).erase j, x.2 k = 0 := by
  let T := (univ.erase i).erase j
  intro l hl
  by_contra hne
  obtain ⟨k, hk, hm⟩ := exists_max_image T x.2 ⟨l, hl⟩
  have hc : 1 ≤ x.2 k := by have := hm l hl; have := nonneg hx l; omega
  obtain ⟨hki, hkj⟩ := hmax k hk
  obtain ⟨hkj', hk'⟩ := mem_erase.mp hk
  have hki' := (mem_erase.mp hk').1
  have ht : x.2 i + x.2 j + x.2 k ≤ x.1 := by
    have h := hr {i, j, k} (by simp [hji.symm, hki'.symm, hkj'.symm])
    simpa [hji.symm, hki'.symm, hkj'.symm, add_assoc] using h
  apply noThird hi hj hc hki hkj ht
  have hw := genus hx
  rw [splitTwo _ hji] at hw
  have ha := hx.2.2.1
  rw [pairUniform, splitTwo _ hji] at ha
  rw [← hw]
  refine add_le_add le_rfl ?_
  calc
    (∑ t ∈ T, wt (x.2 t)) ≤ ∑ t ∈ T, x.2 t * (x.2 k - 1) :=
      sum_le_sum fun t ht' =>
        mul_le_mul_of_nonneg_left (sub_le_sub_right (hm t ht') 1) (nonneg hx t)
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by omega)
      unfold T
      omega

private def normalForms (x : DivClass n) (q : ℤ) : Prop :=
  (∃ S : Finset (Fin n), (S.card : ℤ) = 9 - q ∧
    Relation.ReflTransGen cremonaStep (uniformClass 3 1 S) x) ∨
  (q = 8 ∧ ∃ S : Finset (Fin n), S.card = 2 ∧
    Relation.ReflTransGen cremonaStep (uniformClass 4 2 S) x)

private lemma classifyReduced (hq : 0 < q) (hx : torusData x q) (hr : reduced x) :
    normalForms x q := by
  have hw := genus hx
  have hs := hx.2.1
  by_cases h : ∃ l, 2 ≤ x.2 l
  · obtain ⟨l, hl⟩ := h
    obtain ⟨i, _, hmi⟩ := exists_max_image univ x.2 ⟨l, mem_univ _⟩
    have hi := hl.trans (hmi l (mem_univ _))
    obtain ⟨r, hr', hr2⟩ := anotherLarge hx hi
    obtain ⟨j, hj', hmj⟩ := exists_max_image (univ.erase i) x.2 ⟨r, hr'⟩
    have hj := hr2.trans (hmj r hr')
    have hji := (mem_erase.mp hj').1
    have hz := restZero hq hx hr hji hi hj
      (fun k hk => ⟨hmi k (mem_univ _), hmj k (mem_erase.mp hk).2⟩)
    have hsum : (∑ k ∈ (univ.erase i).erase j, wt (x.2 k)) = 0 :=
      sum_eq_zero fun k hk => by simp [hz k hk, wt]
    rw [splitTwo _ hji, hsum, add_zero] at hw
    obtain ⟨hd, hai, haj⟩ := twoLarge hi hj (pairBound hx hji.symm) hw
    have he : x = uniformClass 4 2 {i, j} := by
      refine Prod.ext hd (funext fun k => ?_)
      by_cases hki : k = i
      · subst k
        simp [uniformClass, hai]
      by_cases hkj : k = j
      · subst k
        simp [uniformClass, haj]
      have hk := hz k (by simp [hki, hkj])
      simp [hk, uniformClass, hki, hkj]
    rw [he, selfUniform] at hs
    norm_num [hji.symm] at hs
    rw [he]
    exact Or.inr ⟨by omega, {i, j}, by simp [hji.symm], .refl⟩
  · push Not at h
    have hz : (∑ i, wt (x.2 i)) = 0 :=
      sum_eq_zero fun i _ => smallWt (nonneg hx i) (h i)
    have hd : x.1 = 3 := by
      have hh := mul_eq_zero.mp (hw.symm.trans hz)
      have := hx.1
      omega
    let S := univ.filter (fun i => x.2 i = 1)
    have he : x = uniformClass 3 1 S := by
      refine Prod.ext hd (funext fun i => ?_)
      have := nonneg hx i
      have hi := h i
      simp [uniformClass, S]
      split <;> omega
    rw [he, selfUniform] at hs
    rw [he]
    exact Or.inl ⟨S, by linarith, .refl⟩

private lemma classify (hq : 0 < q) (hx : torusData x q) : normalForms x q := by
  generalize hm : x.1.toNat = m
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases hr : reduced x
    · exact classifyReduced hq hx hr
    unfold reduced at hr
    push Not at hr
    obtain ⟨S, hS, hlt⟩ := hr
    have hy := preserve hq hx hS
    have hl : (reflectIn S x).1.toNat < m := by
      rw [reflectDeg]
      have := hx.1
      omega
    have hstep : cremonaStep (reflectIn S x) x := ⟨S, hS, (reflectTwice hS x).symm⟩
    rcases ih _ hl hy rfl with ⟨T, hc, ht⟩ | ⟨h8, T, hc, ht⟩
    · exact Or.inl ⟨T, hc, ht.tail hstep⟩
    · exact Or.inr ⟨h8, T, hc, ht.tail hstep⟩

private lemma realize (hq : 0 < q) (h : normalForms x q) : torusData x q := by
  rcases h with ⟨S, hc, ht⟩ | ⟨rfl, S, hc, ht⟩
  · exact orbit hq (cubic hq hc) ht
  · exact orbit hq (quartic hc) ht

private lemma possible (n : ℕ) (hq : 0 < q) :
    (∃ x : DivClass n, torusData x q) ↔ q ≤ 9 ∧ 9 - q ≤ (n : ℤ) := by
  constructor
  · rintro ⟨x, hx⟩
    rcases classify hq hx with ⟨S, hc, _⟩ | ⟨h8, S, hc, _⟩
    · have := card_le_univ S
      simp only [Fintype.card_fin] at this
      omega
    · have := card_le_univ S
      simp only [Fintype.card_fin] at this
      omega
  · rintro ⟨h₁, h₂⟩
    have hcard : (9 - q).toNat ≤ (univ : Finset (Fin n)).card := by
      rw [card_univ, Fintype.card_fin]
      omega
    obtain ⟨S, _, hs⟩ := exists_subset_card_eq hcard
    exact ⟨uniformClass 3 1 S, cubic hq (by omega)⟩

end TorusLattice

open TorusLattice in
theorem OMA.solution : type_of% @OMA.S_mo_203457.main := by
  intro n q hq
  exact ⟨possible n hq, fun _ => ⟨classify hq, realize hq⟩⟩
