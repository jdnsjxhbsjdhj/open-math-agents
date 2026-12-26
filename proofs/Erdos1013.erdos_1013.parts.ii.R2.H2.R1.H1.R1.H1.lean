import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R2_H2_R1_H1_R1

/-! A variable-by-variable counting proof of a weak off-diagonal Ramsey bound. -/

open Finset SimpleGraph
open scoped Classical

namespace RamseyCount

variable {n q s : ℕ} [NeZero q]

private def edges (a : Finset (Fin n)) := a.offDiag.image (Function.uncurry Sym2.mk)

private lemma edge_mem {a : Finset (Fin n)} {x y : Fin n} :
    s(x,y) ∈ edges a ↔ x ∈ a ∧ y ∈ a ∧ x ≠ y := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,hu,hv⟩ := mem_image.mp h
    obtain ⟨ha,hb,hc⟩ := mem_offDiag.mp hu
    change s(u,v) = s(x,y) at hv
    rcases Sym2.eq_iff.mp hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨ha,hb,hc⟩
    · exact ⟨hb,ha,Ne.symm hc⟩
  · exact fun h => mem_image.mpr ⟨(x,y),mem_offDiag.mpr h,rfl⟩

private lemma size_edges (a : Finset (Fin n)) :
    2 * (edges a).card = a.card * a.card - a.card :=
  (Sym2.two_mul_card_image_offDiag a).trans a.offDiag_card

private abbrev E (n : ℕ) := Sym2 (Fin n)

private def Safe (s : ℕ) (S : Finset (E n)) (f : E n → Fin q) :=
  ∀ a : Finset (Fin n), edges a ⊆ S →
    (a.card = 3 → ¬ ∀ i ∈ edges a, f i = 0) ∧
    (a.card = s → ¬ ∀ i ∈ edges a, f i ≠ 0)

private noncomputable def good (s q : ℕ) [NeZero q] (S : Finset (E n)) :=
  univ.filter fun f : E n → Fin q => (∀ i, i ∉ S → f i = 0) ∧ Safe s S f

private lemma mem_good {S : Finset (E n)} {f : E n → Fin q} :
    f ∈ good s q S ↔ (∀ i, i ∉ S → f i = 0) ∧ Safe s S f := by
  simp [good]

private noncomputable def cut (S : Finset (E n)) (f : E n → Fin q) :=
  fun i => if i ∈ S then f i else 0

private lemma restrict_good {S T : Finset (E n)} {f : E n → Fin q}
    (h : T ⊆ S) (hf : Safe s S f) : cut T f ∈ good s q T := by
  refine mem_good.mpr ⟨fun i hi => if_neg hi, fun a ha => ?_⟩
  have H := hf a (ha.trans h)
  exact ⟨fun b c => H.1 b fun i hi => (if_pos (ha hi) : cut T f i = f i).symm.trans (c i hi),
    fun b c => H.2 b fun i hi => by simpa [cut, ha hi] using c i hi⟩

private lemma count_bad (S D : Finset (E n)) (B : Finset (Fin q))
    (X : Finset (E n → Fin q))
    (hx : ∀ f ∈ X, (∀ i, i ∉ S → f i = 0) ∧ Safe s (S \ D) f ∧ ∀ i ∈ D, f i ∈ B) :
    X.card ≤ (good s q (S \ D)).card * B.card ^ D.card := by
  let P := Fintype.piFinset fun i : E n => if i ∈ D then B else {0}
  have hp : P.card = B.card ^ D.card := by
    simp [P, apply_ite Finset.card, prod_ite_mem]
  rw [← hp, ← card_product]
  apply card_le_card_of_injOn (fun f => (cut (S \ D) f, cut D f))
  · intro f hf
    obtain ⟨_,h,k⟩ := hx f hf
    refine mem_product.mpr ⟨restrict_good (Subset.refl _) h, Fintype.mem_piFinset.mpr ?_⟩
    intro i
    by_cases hi : i ∈ D
    · simpa [cut, hi] using k i hi
    · simp [cut, hi]
  · intro f hf g hg he
    funext i
    by_cases hi : i ∈ D
    · simpa [cut,hi] using congrFun (congrArg Prod.snd he) i
    by_cases hj : i ∈ S
    · simpa [cut,hi,hj] using congrFun (congrArg Prod.fst he) i
    exact ((hx f hf).1 i hj).trans ((hx g hg).1 i hj).symm

private noncomputable def family (S : Finset (E n)) (e : E n) (k : ℕ) :=
  (univ.powersetCard k).filter fun a : Finset (Fin n) => e ∈ edges a ∧ edges a ⊆ S

private lemma fam_mem {S : Finset (E n)} {e : E n} {k : ℕ} {a : Finset (Fin n)} :
    a ∈ family S e k ↔ a.card = k ∧ e ∈ edges a ∧ edges a ⊆ S := by
  simp [family]

private lemma tri_bound (S : Finset (E n)) (e : E n) :
    (family S e 3).card ≤ n := by
  induction e using Sym2.ind with
  | _ x y =>
    suffices family S s(x,y) 3 ⊆ univ.image (fun z : Fin n => ({x,y,z} : Finset _)) from
      (card_le_card this).trans (card_image_le.trans (by simp))
    intro a ha
    obtain ⟨h,he,_⟩ := fam_mem.mp ha
    obtain ⟨hx,hy,hxy⟩ := edge_mem.mp he
    have hsub : ({x,y} : Finset _) ⊆ a := insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
    have hh : (a \ {x,y}).card = 1 := by rw [card_sdiff_of_subset hsub,h]; simp [hxy]
    obtain ⟨z,hz⟩ := card_eq_one.mp hh
    refine mem_image.mpr ⟨z,mem_univ _,?_⟩
    have H := sdiff_union_of_subset hsub
    rw [hz] at H
    exact Eq.trans (by ext; simp; tauto) H

private noncomputable def candidates (s q : ℕ) [NeZero q] (S : Finset (E n)) (e : E n) :=
  univ.filter fun f : E n → Fin q => (∀ i, i ∉ S → f i = 0) ∧ Safe s (S.erase e) f

private lemma extensions (S : Finset (E n)) {e : E n} (he : e ∈ S) :
    (good s q (S.erase e)).card * q ≤ (candidates s q S e).card := by
  simpa only [card_product,card_univ,Fintype.card_fin] using (show
    (good s q (S.erase e) ×ˢ (univ : Finset (Fin q))).card ≤ (candidates s q S e).card from by
    apply card_le_card_of_injOn (fun p => Function.update p.1 e p.2)
    · rintro ⟨f,v⟩ hp
      obtain ⟨hf,hs⟩ := mem_good.mp (mem_product.mp hp).1
      refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
      · intro i hi
        change Function.update f e v i = 0
        rw [Function.update_of_ne (show i ≠ e by rintro rfl; contradiction)]
        exact hf i (fun h => hi (mem_erase.mp h).2)
      · intro a ha
        have H := hs a ha
        have eq (i) (hi : i ∈ edges a) : Function.update f e v i = f i :=
          Function.update_of_ne (mem_erase.mp (ha hi)).1 _ _
        exact ⟨fun b c => H.1 b fun i hi => (eq i hi).symm.trans (c i hi),
          fun b c => H.2 b fun i hi => by change f i ≠ 0; rw [← eq i hi]; exact c i hi⟩
    · rintro ⟨f,v⟩ hf ⟨g,w⟩ hg h
      change Function.update f e v = Function.update g e w at h
      apply Prod.ext
      · funext i
        by_cases hi : i = e
        · subst i
          exact ((mem_good.mp (mem_product.mp hf).1).1 e (by simp)).trans
            ((mem_good.mp (mem_product.mp hg).1).1 e (by simp)).symm
        simpa [hi] using congrFun h i
      · simpa using congrFun h e)

private noncomputable def bad (s : ℕ) (S : Finset (E n)) (e : E n)
    (k : ℕ) (B : Finset (Fin q)) :=
  (family S e k).biUnion fun a =>
    (candidates s q S e).filter fun f => ∀ i ∈ edges a, f i ∈ B

private lemma cover (S : Finset (E n)) (e : E n) :
    candidates s q S e ⊆ good s q S ∪ bad s S e 3 {0} ∪ bad s S e s (univ.erase 0) := by
  intro f hf
  obtain ⟨_,h,hf'⟩ := mem_filter.mp hf
  by_cases H : Safe s S f
  · exact mem_union_left _ (mem_union_left _ (mem_good.mpr ⟨h,H⟩))
  unfold Safe at H
  push Not at H
  obtain ⟨a,ha,H⟩ := H
  have he : e ∈ edges a := by
    by_contra hn
    have hh := hf' a (subset_erase.mpr ⟨ha,hn⟩)
    grind
  by_cases htri : a.card = 3 ∧ ∀ i ∈ edges a, f i = 0
  · obtain ⟨hk,hb⟩ := htri
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨a,fam_mem.mpr ⟨hk,he,ha⟩,mem_filter.mpr ⟨hf,by simpa using hb⟩⟩))
  · obtain ⟨hk,hb⟩ := H (by push Not at htri; exact htri)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨a,fam_mem.mpr ⟨hk,he,ha⟩,mem_filter.mpr ⟨hf,by simpa using hb⟩⟩)


private noncomputable def N (s q : ℕ) [NeZero q] (S : Finset (E n)) : ℝ :=
  (good s q S).card

private def Growth (s q : ℕ) [NeZero q] (c : ℝ) (S : Finset (E n)) :=
  ∀ T ⊆ S, N s q T * c ^ (S.card - T.card) ≤ N s q S

private lemma loss {c : ℝ} (hc : 0 < c) (S : Finset (E n)) {e : E n} (he : e ∈ S)
    (ih : Growth s q c (S.erase e)) (k r : ℕ) (hr : 2*r = k*k-k) (B : Finset (Fin q)) :
    ((bad s S e k B).card : ℝ) ≤
      (family S e k).card * (c * (B.card / c)^r) * N s q (S.erase e) := by
  unfold bad
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum,mul_assoc,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro a ha
  obtain ⟨hk,hh,hs⟩ := fam_mem.mp ha
  have hd : (edges a).card = r := by
    have h := size_edges a
    rw [hk] at h
    omega
  have hsub : S \ edges a ⊆ S.erase e := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,h1⟩
  refine le_trans (Nat.cast_le.mpr (count_bad (s := s) S (edges a) B _ ?_)) ?_
  · intro f hf
    obtain ⟨hf,hb⟩ := mem_filter.mp hf
    obtain ⟨_,hu,hv⟩ := mem_filter.mp hf
    exact ⟨hu,fun b h => hv b (h.trans hsub),hb⟩
  · have h := ih _ hsub
    have heq : (S.erase e).card - (S \ edges a).card + 1 = r := by
      have := card_le_card hsub
      rw [card_erase_of_mem he, card_sdiff_of_subset hs,hd] at this ⊢
      have := card_pos.mpr ⟨e,he⟩
      have hh1 := card_le_card hs
      rw [hd] at hh1
      omega
    rw [Nat.cast_mul,Nat.cast_pow,hd,div_pow]
    apply (mul_le_mul_iff_left₀ (pow_pos hc r)).mp
    calc
      _ = (B.card : ℝ)^r * c * (N s q (S \ edges a) *
          c ^ ((S.erase e).card - (S \ edges a).card)) := by
            unfold N
            rw [← heq,pow_succ c]
            ring
      _ ≤ (B.card : ℝ)^r * c * N s q (S.erase e) := by gcongr
      _ = _ := by field_simp

private lemma growth {c : ℝ} (hc : 0 < c) (r : ℕ) (hr : 2*r = s*s-s)
    (h1 : (n : ℝ) * (c * (1 / c)^3) ≤ 1/4)
    (h2 : (n : ℝ)^s * (c * (((q : ℝ)-1) / c)^r) ≤ 1/4)
    (hq : c = q - (1/2 : ℝ)) (S : Finset (E n)) : Growth s q c S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro T ht
    by_cases eq : S ⊆ T
    · simp [Subset.antisymm ht eq]
    obtain ⟨e,he,hn⟩ := not_subset.mp eq
    have H := ih _ (erase_ssubset he)
    have hT := H T (subset_erase.mpr ⟨ht,hn⟩)
    have hle := card_le_card (show T ⊆ S.erase e from subset_erase.mpr ⟨ht,hn⟩)
    have hd : S.card - T.card = (S.erase e).card - T.card + 1 := by
      rw [card_erase_of_mem he] at *
      have := card_pos.mpr ⟨e,he⟩
      omega
    rw [hd,pow_succ,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hT hc.le).trans ?_
    have hp : 0 ≤ N s q (S.erase e) := Nat.cast_nonneg _
    have a := loss hc S he H 3 3 (by decide) {0}
    rw [card_singleton,Nat.cast_one] at a
    have b := loss hc S he H s r hr (univ.erase 0)
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      Nat.cast_sub ((NeZero.one_le : 1 ≤ q)),Nat.cast_one] at b
    have hf : (family S e s).card ≤ n^s := by
      refine (card_filter_le _ _).trans ?_
      rw [card_powersetCard,card_univ,Fintype.card_fin]
      exact Nat.choose_le_pow _ _
    have ha := a.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (tri_bound S e)) (by positivity)).trans h1) hp)
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
    have hb := b.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (show ((family S e s).card : ℝ) ≤ (n : ℝ)^s by
        exact_mod_cast hf) (by have := sub_nonneg.mpr hq1; positivity)).trans h2) hp)
    have hh := (extensions (s := s) (q := q) S he).trans ((card_le_card (cover S e)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
    have hreal := Nat.cast_le (α := ℝ) |>.mpr hh
    push_cast at hreal
    unfold N at *
    rw [hq]
    linarith


private lemma graph_exists (c : ℝ) (hc : 0 < c) (hs : 2 ≤ s) (r : ℕ) (hr : 2*r = s*s-s)
    (h1 : (n : ℝ) * (c * (1 / c)^3) ≤ 1/4)
    (h2 : (n : ℝ)^s * (c * (((q : ℝ)-1) / c)^r) ≤ 1/4)
    (hq : c = q - (1/2 : ℝ)) (j : ℕ) (hj : j*s < n) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ ¬G.Colorable j := by
  have H := growth hc r hr h1 h2 hq (univ : Finset (E n)) ∅ (empty_subset _)
  have h0 : (0 : ℝ) < N s q (∅ : Finset (E n)) := by
    apply Nat.cast_pos.mpr
    refine card_pos.mpr ⟨fun _ => 0,mem_good.mpr ⟨fun _ _ => rfl,?_⟩⟩
    intro a ha
    have h := size_edges a
    rw [subset_empty.mp ha,card_empty] at h
    have : a.card < 2 := by
      by_contra! h'
      have := Nat.mul_le_mul_right a.card h'
      omega
    exact ⟨by omega,by omega⟩
  obtain ⟨f,hf⟩ := card_pos.mp (Nat.cast_pos.mp ((mul_pos h0 (pow_pos hc _)).trans_le H))
  have safe := (mem_good.mp hf).2
  let G : SimpleGraph (Fin n) :=
    { Adj := fun x y => x ≠ y ∧ f s(x,y) = 0
      symm := by constructor; intro x y h; exact ⟨h.1.symm,by rw [Sym2.eq_swap]; exact h.2⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  refine ⟨G,?_,?_⟩
  · intro a h
    apply (safe a (subset_univ _)).1 h.2
    intro i hi
    induction i using Sym2.ind with
    | _ x y =>
      obtain ⟨hx,hy,hxy⟩ := edge_mem.mp hi
      exact (h.1 hx hy hxy).2
  · rintro ⟨C⟩
    obtain ⟨y,_,hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := univ) (t := univ) (f := ⇑C) (fun _ _ => mem_univ _) (n := s) (by simpa using hj)
    obtain ⟨a,ha,hs'⟩ := exists_subset_card_eq hy.le
    apply (safe a (subset_univ _)).2 hs'
    intro i hi
    induction i using Sym2.ind with
    | _ x z =>
      obtain ⟨hx,hz,hxz⟩ := edge_mem.mp hi
      exact fun he => C.valid (show G.Adj x z from ⟨hxz,he⟩)
        ((mem_filter.mp (ha hx)).2.trans (mem_filter.mp (ha hz)).2.symm)

private lemma trim (G : SimpleGraph (Fin n)) (hf : G.CliqueFree 3) (j : ℕ)
    (hj : ¬ G.Colorable j) :
    ∃ F : SimpleGraph (Fin n), F.CliqueFree 3 ∧ F.chromaticNumber = ↑(j+1) := by
  let P (k : ℕ) : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj x y ∧ x.val < k ∧ y.val < k
      symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have ex : ∃ k, ¬ (P k).Colorable j := by
    refine ⟨n,fun ⟨C⟩ => hj ⟨Coloring.mk C (fun {x y} h => C.valid ?_)⟩⟩
    exact ⟨h,x.isLt,y.isLt⟩
  let k := Nat.find ex
  have hk : ¬ (P k).Colorable j := Nat.find_spec ex
  refine ⟨P k,(fun a ha => hf a ⟨fun _ hx _ hy h => (ha.1 hx hy h).1, ha.2⟩),?_⟩
  rw [Nat.cast_add,Nat.cast_one,chromaticNumber_eq_iff_colorable_not_colorable]
  refine ⟨?_,hk⟩
  by_cases h0 : k = 0
  · exact ⟨Coloring.mk (fun _ => 0) (fun h => (Nat.not_lt_zero _ (h0 ▸ h.2.1)).elim)⟩
  obtain ⟨C⟩ := not_not.mp (Nat.find_min ex (show k-1 < k by omega))
  refine ⟨Coloring.mk (fun x => if x.val = k-1 then 0 else (C x).succ) ?_⟩
  intro x y h
  obtain ⟨hxy,hx,hy⟩ := h
  split_ifs with a b b
  · exact (hxy.ne (Fin.ext (a.trans b.symm))).elim
  · exact (Fin.succ_ne_zero _).symm
  · exact Fin.succ_ne_zero _
  · exact fun eq => C.valid (show (P (k-1)).Adj x y from ⟨hxy,by omega,by omega⟩)
      (Fin.succ_injective _ eq)


private lemma small_loss (n q s r : ℕ) (c u : ℝ) (hc : 1 ≤ c)
    (hq : c = (q : ℝ) - 1/2) (hs : 1 ≤ s)
    (hu : (s : ℝ) * (u / 128) ≤ r / (2*c))
    (hex : 4*c*n ≤ Real.exp (u/128)) :
    (n : ℝ)^s * (c * (((q : ℝ)-1) / c)^r) ≤ 1/4 := by
  have hc' : 0 < c := by linarith
  have hq' : 0 ≤ (q : ℝ)-1 := by linarith
  have a : ((q : ℝ)-1)/c ≤ Real.exp (-(1/(2*c))) := by
    apply le_trans _ (Real.add_one_le_exp _)
    field_simp
    linarith
  have b : 4*c*(n : ℝ)^s ≤ Real.exp ((s : ℝ)*(u/128)) := by
    rw [Real.exp_nat_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hex s)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by omega)) (by positivity)
  have d := mul_le_mul b (pow_le_pow_left₀ (by positivity) a r)
    (by positivity) (Real.exp_pos _).le
  rw [← Real.exp_nat_mul,← Real.exp_add] at d
  have h : (s : ℝ)*(u/128) + r * -(1/(2*c)) ≤ 0 := by
    rw [mul_neg,← mul_div_assoc (r : ℝ),mul_one]
    linarith
  have H := d.trans (Real.exp_le_one_iff.mpr h)
  linarith

private def threshold : ℕ := 512 * 128^16 * Nat.factorial 16 + 2

private lemma exponential (u : ℕ) (hu : threshold ≤ u) :
    4 * (16 * (u : ℝ)^5 - 1/2) * (8 * (u : ℝ)^10) ≤ Real.exp (u/128) := by
  have h : (512 : ℝ) * 128^16 * (Nat.factorial 16 : ℝ) ≤ u := by
    exact_mod_cast (show 512 * 128^16 * Nat.factorial 16 ≤ u from
      le_trans (Nat.le_add_right _ 2) hu)
  refine le_trans ?_ (Real.pow_div_factorial_le_exp _ (by positivity) 16)
  have hp : (0 : ℝ) < Nat.factorial 16 := by positivity
  calc
    _ ≤ 512 * (u : ℝ)^15 := by nlinarith [show (0 : ℝ) ≤ (u : ℝ)^10 by positivity]
    _ ≤ _ := by
      rw [div_pow]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (u : ℝ)^15 by positivity)]


private lemma scale (u j : ℕ) (hu : threshold ≤ u) (hj : j ≤ 4*u^4) :
    ∃ F : SimpleGraph (Fin (8*u^10)), F.CliqueFree 3 ∧ F.chromaticNumber = ↑(j+1) := by
  have hu2 : 2 ≤ u := by unfold threshold at hu; omega
  have hu0 : 0 < u := by omega
  let q := 16*u^5
  let s := u^6
  let c : ℝ := q - (1/2 : ℝ)
  haveI : NeZero q := ⟨by unfold q; positivity⟩
  have hs : 2 ≤ s := hu2.trans (le_self_pow₀ (by omega) (by decide : 6 ≠ 0))
  let r := (edges (univ : Finset (Fin s))).card
  have hr : 2*r = s*s-s := by simpa using size_edges (univ : Finset (Fin s))
  have hc : c = 16 * (u : ℝ)^5 - 1/2 := by unfold c q; push_cast <;> rfl
  have hp : (1 : ℝ) ≤ (u : ℝ)^5 := one_le_pow₀ (by exact_mod_cast hu0)
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have h1 : ((8*u^10 : ℕ) : ℝ) * (c * (1/c)^3) ≤ 1/4 := by
    push_cast
    field_simp
    nlinarith [sq_nonneg (c - 8 * (u : ℝ)^5),
      mul_le_mul_of_nonneg_right (show 8 * (u : ℝ)^5 ≤ c by linarith)
        (show 0 ≤ (u : ℝ)^5 by positivity)]
  have h2 : (s : ℝ) * (u / 128 : ℝ) ≤ r / (2*c) := by
    have hr' : 2 * (r : ℝ) = (s : ℝ)*s-s := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast (show 2*r + s = s*s by
        have := Nat.le_mul_of_pos_left s (show 0 < s by omega)
        omega)
    have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
    rw [le_div_iff₀ (by positivity)]
    have hc' : (u : ℝ)*c ≤ 16*s := by
      rw [hc]
      unfold s
      push_cast
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hc' (show (0 : ℝ) ≤ s by positivity)]
  have h3 : 4*c*((8*u^10 : ℕ) : ℝ) ≤ Real.exp (u/128) := by
    rw [hc]
    push_cast
    exact exponential u hu
  have hj' : j*s < 8*u^10 := by
    calc
      _ ≤ 4*u^4*u^6 := Nat.mul_le_mul_right _ hj
      _ = 4*u^10 := by ring
      _ < _ := by gcongr; norm_num
  obtain ⟨G,hf,hg⟩ := graph_exists (q := q) c hc0 hs r hr h1
    (small_loss _ _ _ _ c u hc1 rfl (by omega) h2 h3) rfl j hj'
  exact trim G hf j hg

end RamseyCount

open RamseyCount in
theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_parts_ii_R2_H2_R1_H1_R1.H1 := by
  refine ⟨8*4^5,threshold^2,?_⟩
  intro t j ht hj h
  let u := Nat.sqrt t + 1
  have hu : threshold ≤ u := Nat.le_succ_of_le (Nat.le_sqrt'.mpr ht)
  have hpos : 1 ≤ Nat.sqrt t := le_trans (show 1 ≤ threshold by unfold threshold; omega)
    (Nat.le_sqrt'.mpr ht)
  have ht1 : t ≤ u^2 := (Nat.lt_succ_sqrt' t).le
  have ht2 : u^2 ≤ 4*t := by
    unfold u
    nlinarith [Nat.sqrt_le' t]
  have hj' : j ≤ 4*u^4 := h.trans (by
    rw [show u^4 = (u^2)^2 by ring]
    gcongr)
  have hj0 : 0 < j := by
    have : 0 < t := by nlinarith [Nat.sqrt_le' t]
    exact lt_of_lt_of_le (by positivity) hj
  refine ⟨8*u^10,?_,?_⟩
  · calc
      _ = 8*(u^2)^5 := by ring
      _ ≤ 8*(4*t)^5 := by gcongr
      _ = _ := by ring
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
    exact scale u k hu (by omega)

