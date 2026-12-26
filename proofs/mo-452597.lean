import OMAStatements.S_mo_452597
import Mathlib

open Pointwise
namespace OMA_H_S
open OMA.S_mo_452597

variable {G X I A B C : Type} [Group G] [MulAction G X] [MulAction G I] [AddCommGroup A] [DistribMulAction G A]
    [AddCommGroup B] [DistribMulAction G B] [AddCommGroup C] [DistribMulAction G C]

lemma cap_single (mu : A →+ B →+ C) (n : ℕ) (f : List I → X → A) (l : List I) (e : X → B) :
    cap mu n f (Finsupp.single l e) = if n < l.length then Finsupp.single (l.drop n) (mulBy mu (f (l.take (n+1))) e) else 0 := by
  simp only [cap, Finsupp.liftAddHom_apply_single]
  split_ifs <;> rfl

lemma bd_single {M : Type} [AddCommGroup M] (l : List I) (e : X → M) :
    bd (Finsupp.single l e) = if l.length ≤ 1 then 0 else ∑ i ∈ Finset.range l.length, (-1 : ℤ)^i • Finsupp.single (l.eraseIdx i) e := by
  simp only [bd, Finsupp.liftAddHom_apply_single]
  split_ifs
  · rfl
  · simp [AddMonoidHom.finset_sum_apply]

lemma ident (mu : A →+ B →+ C) (n : ℕ) (f : List I → X → A) (c : List I →₀ (X → B)) :
    bd (cap mu n f c) = (-1 : ℤ) ^ n • (cap mu n f (bd c) - cap mu (n + 1) (dc f) c) := by
  have key : bd.comp (cap mu n f) = (-1 : ℤ) ^ n • ((cap mu n f).comp bd - cap mu (n + 1) (dc f)) := by
    refine Finsupp.addHom_ext fun l e => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, AddMonoidHom.sub_apply]
    rcases Nat.lt_or_ge l.length (n+2) with h | h
    · have h2 : cap mu (n+1) (dc f) (Finsupp.single l e) = 0 := by
        rw [cap_single, if_neg (by omega)]
      have h3 : cap mu n f (bd (Finsupp.single l e)) = 0 := by
        rw [bd_single]
        split_ifs
        · simp
        · rw [map_sum]
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [map_zsmul, cap_single, if_neg (by rw [List.length_eraseIdx_of_lt hi]; omega), smul_zero]
      have h1 : bd (cap mu n f (Finsupp.single l e)) = 0 := by
        rw [cap_single]
        split_ifs
        · rw [bd_single, if_pos (by rw [List.length_drop]; omega)]
        · simp
      rw [h1, h2, h3]; simp
    · obtain ⟨t, ht⟩ : ∃ t, l.length = (n+1) + t := ⟨l.length - (n+1), by omega⟩
      rw [cap_single, if_pos (by omega), cap_single, if_pos (by omega), bd_single, bd_single,
        if_neg (by rw [List.length_drop]; omega), if_neg (by omega), map_sum]
      have e1 : (l.drop n).length = t + 1 := by rw [List.length_drop]; omega
      rw [e1, ht, Finset.sum_range_add _ (n+1) t, Finset.sum_range_succ']
      have a : ∀ i ∈ Finset.range (n+1), cap mu n f ((-1 : ℤ)^i • Finsupp.single (l.eraseIdx i) e)
          = (-1 : ℤ)^i • Finsupp.single (l.drop (n+1)) (mulBy mu (f ((l.take (n+2)).eraseIdx i)) e) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hi' : i < l.length := by omega
        rw [map_zsmul, cap_single, if_pos (by rw [List.length_eraseIdx_of_lt hi']; omega)]
        have p : (l.eraseIdx i).drop n = l.drop (n+1) := by
          apply List.ext_getElem?
          intro k
          simp only [List.getElem?_drop, List.getElem?_eraseIdx]
          rw [if_neg (by omega)]
          congr 1; omega
        have q : (l.eraseIdx i).take (n+1) = (l.take (n+2)).eraseIdx i := by
          apply List.ext_getElem?
          intro k
          simp only [List.getElem?_take, List.getElem?_eraseIdx]
          split_ifs <;> first | rfl | omega
        rw [p, q]
      have b : ∀ j ∈ Finset.range t, cap mu n f ((-1 : ℤ)^(n+1+j) • Finsupp.single (l.eraseIdx (n+1+j)) e)
          = (-1 : ℤ)^n • ((-1 : ℤ)^(j+1) • Finsupp.single ((l.drop n).eraseIdx (j+1)) (mulBy mu (f (l.take (n+1))) e)) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hi' : n+1+j < l.length := by omega
        rw [map_zsmul, cap_single, if_pos (by rw [List.length_eraseIdx_of_lt hi']; omega)]
        have p : (l.eraseIdx (n+1+j)).drop n = (l.drop n).eraseIdx (j+1) := by
          apply List.ext_getElem?
          intro k
          simp only [List.getElem?_drop, List.getElem?_eraseIdx]
          split_ifs <;> first | rfl | omega | (congr 1; omega)
        have q : (l.eraseIdx (n+1+j)).take (n+1) = l.take (n+1) := by
          apply List.ext_getElem?
          intro k
          simp only [List.getElem?_take, List.getElem?_eraseIdx]
          split_ifs <;> first | rfl | omega
        rw [p, q, smul_smul, ← pow_add, show n + (j+1) = n+1+j by omega]
      rw [Finset.sum_congr rfl a, Finset.sum_congr rfl b]
      have d : mulBy mu (dc f (l.take (n+2))) e = (∑ i ∈ Finset.range (n+1), (-1 : ℤ)^i • mulBy mu (f ((l.take (n+2)).eraseIdx i)) e)
          + (-1 : ℤ)^(n+1) • mulBy mu (f (l.take (n+1))) e := by
        have len : (l.take (n+2)).length = n+2 := by rw [List.length_take]; omega
        have last : (l.take (n+2)).eraseIdx (n+1) = l.take (n+1) := by
          apply List.ext_getElem?
          intro k
          simp only [List.getElem?_take, List.getElem?_eraseIdx]
          split_ifs <;> first | rfl | omega
        have : dc f (l.take (n+2)) = ∑ i ∈ Finset.range (n+2), (-1 : ℤ)^i • f ((l.take (n+2)).eraseIdx i) := by
          show (if _ then _ else _) = _
          rw [if_neg (by omega), len]
        rw [this, Finset.sum_range_succ, last]
        funext x
        simp [mulBy, Finset.sum_apply, map_sum, map_zsmul, AddMonoidHom.finset_sum_apply]
      have ds : Finsupp.single (l.drop (n+1)) (mulBy mu (dc f (l.take (n+2))) e)
          = (∑ i ∈ Finset.range (n+1), (-1 : ℤ)^i • Finsupp.single (l.drop (n+1)) (mulBy mu (f ((l.take (n+2)).eraseIdx i)) e))
          + (-1 : ℤ)^(n+1) • Finsupp.single (l.drop (n+1)) (mulBy mu (f (l.take (n+1))) e) := by
        rw [d, Finsupp.single_add, ← Finsupp.singleAddHom_apply (l.drop (n+1)) (∑ i ∈ _, _), map_sum]
        simp only [map_zsmul, Finsupp.singleAddHom_apply, Finsupp.smul_single]
      have z : (l.drop n).eraseIdx 0 = l.drop (n+1) := by
        rw [List.eraseIdx_zero, List.tail_drop]
      have s1 : (-1 : ℤ)^n * (-1)^(n+1) = -1 := by
        rw [← pow_add]; exact Odd.neg_one_pow ⟨n, by omega⟩
      have s2 : (-1 : ℤ)^n * (-1)^n = 1 := by
        rw [← pow_add]; exact Even.neg_one_pow ⟨n, rfl⟩
      rw [show n+1+1 = n+2 from rfl, ds, z, pow_zero, one_smul, ← Finset.smul_sum, add_sub_add_left_eq_sub,
        smul_sub, smul_smul, smul_smul, s1, s2, one_smul, neg_smul, one_smul, sub_neg_eq_add]
  exact DFunLike.congr_fun key c

variable (D : Setting G X I A B C)

lemma inter_sub {l m : List I} (h : ∀ i ∈ m, i ∈ l) : inter D.U l ⊆ inter D.U m :=
  fun _ hx i hi => hx i (h i hi)

lemma capChain (n s : ℕ) (f : List I → X → A) (hf : f ∈ Coch G D.U D.F n) (c) (hc : c ∈ Chain D.U D.E (n+s)) :
    cap D.mu n f c ∈ Chain D.U D.E' s := by
  rw [← Finsupp.sum_single c, map_finsuppSum]
  refine sum_mem fun l _ => ?_
  dsimp only
  rw [cap_single]
  split_ifs with h
  swap
  · exact zero_mem _
  intro m
  classical
  rw [Finsupp.single_apply]
  split_ifs with hm
  swap
  · exact ⟨zero_mem _, fun _ => rfl⟩
  subst hm
  by_cases hl : l.length = n+s+1
  swap
  · rw [(hc l).2 hl, map_zero]; exact ⟨zero_mem _, fun _ => rfl⟩
  refine ⟨?_, fun h' => absurd (show (l.drop n).length = s+1 by rw [List.length_drop]; omega) h'⟩
  have len : (l.take (n+1)).length = n+1 := by rw [List.length_take]; omega
  have hF := D.F_res _ _ (inter_sub D (l := l) (m := l.take (n+1)) fun i hi => List.mem_of_mem_take hi) (hf _ len).1
  exact D.E'_ext _ _ (inter_sub D fun i hi => List.mem_of_mem_drop hi) (D.mu_mem _ _ hF _ (hc l).1)

lemma capCoinv (n s : ℕ) (f : List I → X → A) (hf : f ∈ Coch G D.U D.F n) (b) (hb : b ∈ Coinv G D.U D.E (n+s)) :
    cap D.mu n f b ∈ Coinv G D.U D.E' s := by
  suffices Coinv G D.U D.E (n+s) ≤ (Coinv G D.U D.E' s).comap (cap D.mu n f) from this hb
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨g, c, hc, rfl⟩
  refine AddSubgroup.subset_closure ⟨g, cap D.mu n f c, capChain D n s f hf c hc, ?_⟩
  rw [map_sub]
  congr 1
  have : ∀ l, cap D.mu n f (gc G g (Finsupp.single l (c l))) = gc G g (cap D.mu n f (Finsupp.single l (c l))) := by
    intro l
    by_cases hl : l.length = n+s+1
    swap
    · rw [(hc l).2 hl]; simp
    have g1 : ∀ {N : Type} [AddCommGroup N] [DistribMulAction G N] (l : List I) (e : X → N),
        gc G g (Finsupp.single l e) = Finsupp.single (l.map (g • ·)) (tw g e) := by
      intro N _ _ l e
      simp [gc]
    rw [g1, cap_single, cap_single, List.length_map, if_pos (by omega), if_pos (by omega), g1, List.map_drop, ← List.map_take]
    congr 1
    funext x
    show D.mu (f ((l.take (n+1)).map (g • ·)) x) (g • c l (g⁻¹ • x)) = g • D.mu (f (l.take (n+1)) (g⁻¹ • x)) (c l (g⁻¹ • x))
    by_cases hx : x ∈ inter D.U ((l.take (n+1)).map (g • ·))
    · have len : (l.take (n+1)).length = n+1 := by rw [List.length_take]; omega
      rw [(hf _ len).2 g x hx]
      exact D.mu_smul _ _ _
    · have : c l (g⁻¹ • x) = 0 := by
        refine D.E_supp _ _ (hc l).1 _ fun h => hx fun i hi => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
        rw [D.U_smul, Set.mem_smul_set_iff_inv_smul_mem]
        exact h j (List.mem_of_mem_take hj)
      simp [this]
  rw [← Finsupp.sum_single c]
  simp only [map_finsuppSum]
  exact Finsupp.sum_congr fun l _ => this l

lemma capCongr (n : ℕ) (f f' : List I → X → A) (c : List I →₀ (X → B)) (r : ℕ) (hc : c ∈ Chain D.U D.E r)
    (h : ∀ l : List I, l.length = n+1 → ∀ x ∈ inter D.U l, f l x = f' l x) (hr : n ≤ r) : cap D.mu n f c = cap D.mu n f' c := by
  rw [← Finsupp.sum_single c, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun l hl => ?_
  have len : l.length = r+1 := by
    by_contra hh
    exact Finsupp.mem_support_iff.1 hl ((hc l).2 hh)
  rw [cap_single, cap_single, if_pos (by omega), if_pos (by omega)]
  congr 1
  funext x
  show D.mu (f (l.take (n+1)) x) (c l x) = D.mu (f' (l.take (n+1)) x) (c l x)
  by_cases hx : x ∈ inter D.U l
  · rw [h _ (by rw [List.length_take]; omega) x (inter_sub D (fun i hi => List.mem_of_mem_take hi) hx)]
  · rw [D.E_supp _ _ (hc l).1 x hx]; simp

lemma capZero (n : ℕ) (c : List I →₀ (X → B)) : cap D.mu n (0 : List I → X → A) c = 0 := by
  have : cap D.mu n (0 : List I → X → A) = 0 := by
    refine Finsupp.addHom_ext fun l e => ?_
    rw [cap_single]
    split_ifs
    · have : mulBy D.mu ((0 : List I → X → A) (l.take (n+1))) e = 0 := by
        funext x; simp [mulBy]
      rw [this]; simp
    · rfl
  rw [this]; rfl

lemma capAdd (n : ℕ) (f f' : List I → X → A) (c : List I →₀ (X → B)) : cap D.mu n (f+f') c = cap D.mu n f c + cap D.mu n f' c := by
  have : cap D.mu n (f+f') = cap D.mu n f + cap D.mu n f' := by
    refine Finsupp.addHom_ext fun l e => ?_
    rw [AddMonoidHom.add_apply, cap_single, cap_single, cap_single]
    split_ifs
    · rw [← Finsupp.single_add]
      congr 1
      funext x; simp [mulBy]
    · simp
  rw [this]; rfl

lemma capZ (n s : ℕ) (f : Zc G D.U D.F n) (c : Zh G D.U D.E (n+s)) : cap D.mu n f.1 c.1 ∈ Zh G D.U D.E' s := by
  have h1 := capChain D n s f.1 f.2.1 c.1 c.2.1
  refine ⟨h1, ?_⟩
  show bd (cap D.mu n f.1 c.1) ∈ Coinv G D.U D.E' (s-1)
  cases s with
  | zero =>
    have : bd (cap D.mu n f.1 c.1) = 0 := by
      rw [← Finsupp.sum_single (cap D.mu n f.1 c.1), map_finsuppSum]
      refine Finset.sum_eq_zero fun l hl => ?_
      have len : l.length = 0+1 := by
        by_contra hh
        exact Finsupp.mem_support_iff.1 hl ((h1 l).2 hh)
      dsimp only
      rw [bd_single, if_pos (by omega)]
    rw [this]; exact zero_mem _
  | succ s =>
    have h0 : cap D.mu (n+1) (dc f.1) c.1 = 0 := by
      rw [capCongr D (n+1) (dc f.1) 0 c.1 _ c.2.1 (fun l hl x hx => f.2.2 l hl x hx) (by omega), capZero]
    rw [ident, h0, sub_zero]
    exact zsmul_mem (capCoinv D n s f.1 f.2.1 _ c.2.2) _

end OMA_H_S

open OMA.S_mo_452597 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_452597.main := by
  intro G X I A B C _ _ _ _ _ _ _ _ _ D n
  refine ⟨fun f c => ident D.mu n f c, fun s => ?_⟩
  let q := fun (f : Zc G D.U D.F n) => (QuotientAddGroup.mk' ((Bh G D.U D.E' s).addSubgroupOf (Zh G D.U D.E' s))).comp
    (AddMonoidHom.mk' (fun c : Zh G D.U D.E (n+s) => (⟨_, capZ D n s f c⟩ : Zh G D.U D.E' s))
      (fun a b => Subtype.ext (map_add (cap D.mu n f.1) a.1 b.1)))
  have qk : ∀ f, (Bh G D.U D.E (n+s)).addSubgroupOf (Zh G D.U D.E (n+s)) ≤ (q f).ker := by
    intro f c hc
    refine (QuotientAddGroup.eq_zero_iff _).2 ?_
    show cap D.mu n f.1 c.1 ∈ Bh G D.U D.E' s
    obtain ⟨b, hb, k, hk, e⟩ := AddSubgroup.mem_sup.1 (show c.1 ∈ Bh G D.U D.E (n+s) from hc)
    obtain ⟨w, hw, rfl⟩ := hb
    rw [← e, map_add]
    refine add_mem (AddSubgroup.mem_sup_left ?_) (AddSubgroup.mem_sup_right (capCoinv D n s f.1 f.2.1 k hk))
    have h0 : cap D.mu (n+1) (dc f.1) w = 0 := by
      rw [capCongr D (n+1) (dc f.1) 0 w _ hw (fun l hl x hx => f.2.2 l hl x hx) (by omega), capZero]
    refine ⟨(-1 : ℤ)^n • cap D.mu n f.1 w, zsmul_mem (capChain D n (s+1) f.1 f.2.1 w hw) _, ?_⟩
    rw [map_zsmul, ident, h0, sub_zero, smul_smul, ← pow_add, Even.neg_one_pow ⟨n, rfl⟩, one_smul]
  let Q := fun f => QuotientAddGroup.lift _ (q f) (qk f)
  have rk : ∀ (f : Zc G D.U D.F n), f.1 ∈ Bc G D.U D.F n → ∀ c : Zh G D.U D.E (n+s), cap D.mu n f.1 c.1 ∈ Bh G D.U D.E' s := by
    intro f hf c
    obtain ⟨h, h1, h2⟩ := (show f.1 ∈ Bc G D.U D.F n from hf)
    rw [capCongr D n f.1 (dc h) c.1 _ c.2.1 h2 (by omega)]
    cases n with
    | zero =>
      rw [capCongr D 0 (dc h) 0 c.1 _ c.2.1 (fun l hl x _ => by
        have : dc h l = 0 := if_pos (by omega)
        rw [this]; rfl) (by omega), capZero]
      exact zero_mem _
    | succ m =>
      have hh := h1 m rfl
      have hc : c.1 ∈ Chain D.U D.E (m+(s+1)) := by
        rw [show m+(s+1) = m+1+s by omega]; exact c.2.1
      have hz : bd c.1 ∈ Coinv G D.U D.E (m+s) := by
        have := c.2.2
        rw [show m+s = m+1+s-1 by omega]; exact this
      have i := ident D.mu m h c.1
      have e : cap D.mu (m+1) (dc h) c.1 = cap D.mu m h (bd c.1) - (-1 : ℤ)^m • bd (cap D.mu m h c.1) := by
        rw [i, smul_smul, ← pow_add, Even.neg_one_pow ⟨m, rfl⟩, one_smul]; abel
      rw [e]
      refine sub_mem (AddSubgroup.mem_sup_right (capCoinv D m s h hh _ hz)) (zsmul_mem (AddSubgroup.mem_sup_left ?_) _)
      exact ⟨_, capChain D m (s+1) h hh _ hc, rfl⟩
  have wd : ∀ (f f' : Zc G D.U D.F n), (QuotientAddGroup.leftRel ((Bc G D.U D.F n).addSubgroupOf (Zc G D.U D.F n))) f f' →
      ∀ c, Q f c = Q f' c := by
    intro f f' h c
    rw [QuotientAddGroup.leftRel_apply] at h
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
    show QuotientAddGroup.mk _ = QuotientAddGroup.mk _
    rw [QuotientAddGroup.eq]
    show -(cap D.mu n f.1 c.1) + cap D.mu n f'.1 c.1 ∈ Bh G D.U D.E' s
    have := rk (-f + f') h c
    have e : cap D.mu n f'.1 c.1 = cap D.mu n f.1 c.1 + cap D.mu n (-f+f').1 c.1 := by
      rw [← capAdd]
      congr 2
      show f'.1 = f.1 + (-f.1 + f'.1)
      abel
    rw [e, neg_add_cancel_left]
    exact this
  let P : Hc G D.U D.F n → Hh G D.U D.E (n+s) → Hh G D.U D.E' s :=
    fun a c => Quotient.liftOn' a (fun f => Q f c) (fun f f' h => wd f f' h c)
  refine ⟨P, fun a a' c => ?_, fun a c c' => ?_, fun f c => ⟨capZ D n s f c, rfl⟩⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨a', rfl⟩ := QuotientAddGroup.mk_surjective a'
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
    show QuotientAddGroup.mk _ = QuotientAddGroup.mk _ + QuotientAddGroup.mk _
    rw [← QuotientAddGroup.mk_add]
    exact congrArg _ (Subtype.ext (capAdd D n a.1 a'.1 c.1))
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    exact map_add (Q a) c c'
