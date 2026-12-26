import OMAStatements.S_mo_51817

namespace OMA.P51817

open OMA.S_mo_51817 unitInterval Topology Filter

/-! ### Continuity on lists -/

lemma nhds_cons_eq {α : Type} [TopologicalSpace α] (a : α) (l : List α) :
    𝓝 (a :: l) = map (fun p : α × List α => p.1 :: p.2) (𝓝 a ×ˢ 𝓝 l) := by
  apply le_antisymm
  · have h : Tendsto (id : List α → List α) (𝓝 (a :: l))
        (map (fun p : α × List α => p.1 :: p.2) (𝓝 a ×ˢ 𝓝 l)) :=
      List.tendsto_cons_iff.2 tendsto_map
    exact h
  · have h := (List.continuous_cons (α := α)).tendsto (a, l)
    rwa [nhds_prod_eq] at h

lemma cont_list {S α β : Type} [TopologicalSpace S] [TopologicalSpace α] [TopologicalSpace β]
    (f : S × List α → β) (ψ : S × α → S) (Φ : (S × α) × β → β) (hψ : Continuous ψ)
    (hΦ : Continuous Φ) (h0 : Continuous fun s => f (s, []))
    (h1 : ∀ s a l, f (s, a :: l) = Φ ((s, a), f (ψ (s, a), l))) : Continuous f := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s, l⟩
  induction l generalizing s with
  | nil =>
    show Tendsto f (𝓝 (s, [])) _
    rw [nhds_prod_eq, nhds_nil, prod_pure, tendsto_map'_iff]
    exact h0.tendsto s
  | cons a l ih =>
    show Tendsto f (𝓝 (s, a :: l)) _
    rw [nhds_prod_eq, nhds_cons_eq, ← map_id (f := 𝓝 s), prod_map_map_eq, tendsto_map'_iff,
      ← nhds_prod_eq, ← nhds_prod_eq, h1]
    have e : (f ∘ fun p : S × α × List α => (id p.1, p.2.1 :: p.2.2)) =
        fun p => Φ ((p.1, p.2.1), f (ψ (p.1, p.2.1), p.2.2)) := by
      funext p; exact h1 _ _ _
    rw [e]
    have k1 : ContinuousAt (fun p : S × α × List α => f (ψ (p.1, p.2.1), p.2.2)) (s, a, l) :=
      ContinuousAt.comp (f := fun p : S × α × List α => (ψ (p.1, p.2.1), p.2.2)) (ih (ψ (s, a)))
        (by fun_prop)
    have k2 : ContinuousAt (fun p : S × α × List α =>
        (((p.1, p.2.1), f (ψ (p.1, p.2.1), p.2.2)) : (S × α) × β)) (s, a, l) :=
      ContinuousAt.prodMk (by fun_prop) k1
    exact ContinuousAt.comp (g := Φ) hΦ.continuousAt k2

lemma cont_append {α : Type} [TopologicalSpace α] :
    Continuous fun p : List α × List α => p.1 ++ p.2 := by
  have h := cont_list (fun p : List α × List α => p.2 ++ p.1) (fun p => p.1)
    (fun p => p.1.2 :: p.2) (by fun_prop)
    (List.continuous_cons.comp (by fun_prop : Continuous fun p : (List α × α) × List α =>
      (p.1.2, p.2))) continuous_id (fun _ _ _ => rfl)
  exact h.comp continuous_swap

lemma cont_flat {S α β : Type} [TopologicalSpace S] [TopologicalSpace α] [TopologicalSpace β]
    (g : S → α → List β) (hg : Continuous fun p : S × α => g p.1 p.2) :
    Continuous fun p : S × List α => p.2.flatMap (g p.1) := by
  refine cont_list _ (fun p => p.1) (fun p => g p.1.1 p.1.2 ++ p.2) (by fun_prop) ?_ ?_ ?_
  · exact cont_append.comp ((hg.comp continuous_fst).prodMk continuous_snd)
  · simpa using continuous_const
  · intro s a l; simp

lemma cont_map {S α β : Type} [TopologicalSpace S] [TopologicalSpace α] [TopologicalSpace β]
    (g : S → α → β) (hg : Continuous fun p : S × α => g p.1 p.2) :
    Continuous fun p : S × List α => p.2.map (g p.1) := by
  refine cont_list _ (fun p => p.1) (fun p => g p.1.1 p.1.2 :: p.2) (by fun_prop) ?_ ?_ ?_
  · exact List.continuous_cons.comp ((hg.comp continuous_fst).prodMk continuous_snd)
  · simpa using continuous_const
  · intro s a l; simp

/-! ### Strict homomorphisms as A-infinity maps -/

section incl
variable {X Y : Type} [Semigroup X] [Semigroup Y]

lemma total_cons (x : X) (t : I) (y : X) (l : List (I × X)) :
    total (x, (t, y) :: l) = total (x * y, l) := rfl

lemma total_mul (l : List (I × X)) : ∀ x y : X, total (x * y, l) = x * total (y, l) := by
  induction l with
  | nil => intro x y; rfl
  | cons p l ih => intro x y; obtain ⟨t, z⟩ := p; rw [total_cons, total_cons, mul_assoc, ih]

lemma total_append (l : List (I × X)) : ∀ (x : X) (t : I) (y : X) (m : List (I × X)),
    total (x, l ++ (t, y) :: m) = total (x, l) * total (y, m) := by
  induction l with
  | nil => intro x t y m; exact total_mul m x y
  | cons p l ih => intro x t y m; obtain ⟨s, z⟩ := p; exact ih (x * z) t y m

variable [TopologicalSpace X] [ContinuousMul X] [TopologicalSpace Y]

lemma cont_total : Continuous (total : Chain X → X) :=
  cont_list _ (fun p : X × (I × X) => p.1 * p.2.2) (fun p => p.2) (by fun_prop) (by fun_prop)
    continuous_id (fun _ _ _ => rfl)

def incl (f : Strict X Y) : AInf X Y :=
  ⟨⟨fun c => f.1 (total c), f.1.continuous.comp cont_total⟩, by
    refine ⟨fun x l y m => ?_, fun x y m => rfl, fun x l t y z m => ?_⟩
    · show f.1 (total _) = f.1 (total _) * f.1 (total _)
      rw [total_append, f.2]
    · show f.1 (total _) = f.1 (total _)
      rw [total_append, total_append, total_cons]⟩

lemma incl_embedding : IsEmbedding (incl : Strict X Y → AInf X Y) := by
  have c1 : Continuous (incl : Strict X Y → AInf X Y) := by
    refine Continuous.subtype_mk ?_ _
    exact (ContinuousMap.continuous_precomp ⟨total, cont_total⟩).comp continuous_subtype_val
  let back : AInf X Y → C(X, Y) := fun h => h.1.comp ⟨fun x => (x, []), by fun_prop⟩
  have c2 : Continuous back :=
    (ContinuousMap.continuous_precomp _).comp continuous_subtype_val
  have e : back ∘ incl = (Subtype.val : Strict X Y → C(X, Y)) := by
    funext f; ext x; rfl
  exact IsEmbedding.of_comp c1 c2 (by rw [e]; exact IsEmbedding.subtypeVal)

end incl

/-! ### The deformation for a free semigroup -/

section free
variable {A Y : Type} [Semigroup Y]

/-- A letter of the free semigroup. -/
def let1 (a : A) : Free A := (a, [])

/-- The letters of a word, each preceded by the parameter `s`. -/
def spread (s : I) (l : List A) : List (I × Free A) := l.map fun b => (s, let1 b)

/-- Split one item of a chain into letters. -/
def split (s : I) (p : I × Free A) : List (I × Free A) :=
  (max p.1 s, let1 p.2.1) :: spread s p.2.2

/-- Split a chain into letters, with parameter at least `s` everywhere. -/
def K (s : I) (c : Chain (Free A)) : Chain (Free A) :=
  (let1 c.1.1, spread s c.1.2 ++ c.2.flatMap (split s))

/-- The word with first letter `a` and further letters `l`. -/
def wd (a : A) (l : List A) : Free A := (a, l)

lemma mul_fst (x y : Free A) : (x * y).1 = x.1 := rfl
lemma mul_snd (x y : Free A) : (x * y).2 = x.2 ++ y.1 :: y.2 := rfl
lemma wd_mul (a b : A) (l : List A) : wd a l * let1 b = wd a (l ++ [b]) := rfl

lemma spread_append (s : I) (l m : List A) : spread s (l ++ m) = spread s l ++ spread s m :=
  List.map_append

lemma spread_cons (s : I) (a : A) (m : List A) :
    spread s (a :: m) = (s, let1 a) :: spread s m := rfl

lemma max_zero (s : I) : max 0 s = s := max_eq_right bot_le
lemma max_zero' (s : I) : max s 0 = s := max_eq_left bot_le
lemma one_max (s : I) : max 1 s = 1 := max_eq_left le_top
lemma one_max' (s : I) : max s 1 = 1 := max_eq_right le_top

lemma K_ainf {h : Chain (Free A) → Y} (hh : IsAInf h) (s : I) : IsAInf fun c => h (K s c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x l y m
    show h (K s _) = h (K s _) * h (K s _)
    simp only [K, List.flatMap_append, List.flatMap_cons, split, one_max]
    rw [← hh.1]
    simp only [List.append_assoc, List.cons_append]
  · intro x y m
    show h (K s _) = h (K s _)
    simp only [K, mul_fst, mul_snd, List.flatMap_cons, split, max_zero, spread_append, spread_cons,
      List.append_assoc, List.cons_append]
  · intro x l t y z m
    show h (K s _) = h (K s _)
    simp only [K, mul_fst, mul_snd, List.flatMap_append, List.flatMap_cons, split, max_zero,
      spread_append, spread_cons, List.append_assoc, List.cons_append]

/-- What is needed to undo a splitting. -/
def Merges {Q : Type} (s : I) (h : Chain (Free A) → Q) : Prop :=
  (∀ x y m, h (x, (s, y) :: m) = h (x * y, m)) ∧
  (∀ x l t y z m, h (x, l ++ (t, y) :: (s, z) :: m) = h (x, l ++ (t, y * z) :: m))

lemma merge1 {Q : Type} {s : I} {h : Chain (Free A) → Q} (hh : Merges s h) (a : A) (m : List A) :
    ∀ l r, h (wd a l, spread s m ++ r) = h (wd a (l ++ m), r) := by
  induction m with
  | nil => intro l r; simp [spread]
  | cons b m ih =>
    intro l r
    rw [spread_cons, List.cons_append, hh.1, wd_mul, ih, List.append_assoc]
    rfl

lemma merge2 {Q : Type} {s : I} {h : Chain (Free A) → Q} (hh : Merges s h) (x : Free A)
    (p : List (I × Free A)) (t : I) (b : A) (m : List A) :
    ∀ l r, h (x, p ++ (t, wd b l) :: (spread s m ++ r)) = h (x, p ++ (t, wd b (l ++ m)) :: r) := by
  induction m with
  | nil => intro l r; simp [spread]
  | cons c m ih =>
    intro l r
    rw [spread_cons, List.cons_append, hh.2, wd_mul, ih, List.append_assoc]
    rfl

lemma merge3 {Q : Type} {s : I} {h : Chain (Free A) → Q} (hh : Merges s h)
    (ht : ∀ x p t y r, h (x, p ++ (max t s, y) :: r) = h (x, p ++ (t, y) :: r))
    (x : Free A) (L : List (I × Free A)) :
    ∀ p, h (x, p ++ L.flatMap (split s)) = h (x, p ++ L) := by
  induction L with
  | nil => intro p; simp
  | cons q L ih =>
    intro p
    obtain ⟨t, y⟩ := q
    rw [List.flatMap_cons]
    show h (x, p ++ ((max t s, wd y.1 []) :: spread s y.2 ++ L.flatMap (split s))) = _
    rw [List.cons_append, merge2 hh, ht, List.nil_append]
    have := ih (p ++ [(t, y)])
    rw [List.append_assoc, List.append_assoc] at this
    exact this

lemma merge_all {Q : Type} {s : I} {h : Chain (Free A) → Q} (hh : Merges s h)
    (ht : ∀ x p t y r, h (x, p ++ (max t s, y) :: r) = h (x, p ++ (t, y) :: r))
    (c : Chain (Free A)) : h (K s c) = h c := by
  obtain ⟨x, L⟩ := c
  show h (wd x.1 [], spread s x.2 ++ L.flatMap (split s)) = _
  rw [merge1 hh, List.nil_append]
  exact merge3 hh ht _ L []

lemma K_zero {h : Chain (Free A) → Y} (hh : IsAInf h) (c) : h (K 0 c) = h c :=
  merge_all ⟨hh.2.1, hh.2.2⟩ (fun x p t y r => by rw [max_zero']) c

lemma K_total (s : I) (c : Chain (Free A)) : total (K s c) = total c := by
  refine merge_all (h := total) ⟨fun x y m => rfl, fun x l t y z m => ?_⟩
    (fun x p t y r => ?_) c
  · rw [total_append, total_append, total_cons]
  · rw [total_append, total_append]

lemma K_one_total (c : Chain (Free A)) : K 1 c = K 1 (total c, []) := by
  obtain ⟨x, L⟩ := c
  induction L generalizing x with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨t, y⟩ := p
    rw [total_cons, ← ih]
    simp only [K, mul_fst, mul_snd, List.flatMap_cons, split, one_max', spread_append, spread_cons,
      List.append_assoc, List.cons_append]

variable [TopologicalSpace A] [TopologicalSpace Y]

lemma cont_let1 : Continuous (let1 : A → Free A) :=
  (continuous_id.prodMk continuous_const : Continuous fun a : A => (a, ([] : List A)))

lemma cont_fst : Continuous (fun x : Free A => x.1) :=
  (continuous_fst : Continuous fun x : A × List A => x.1)
lemma cont_snd : Continuous (fun x : Free A => x.2) :=
  (continuous_snd : Continuous fun x : A × List A => x.2)

lemma cont_mul : ContinuousMul (Free A) := by
  refine ⟨?_⟩
  have h1 : Continuous fun p : Free A × Free A => p.1.2 ++ p.2.1 :: p.2.2 :=
    cont_append.comp ((cont_snd.comp continuous_fst).prodMk
      (List.continuous_cons.comp ((cont_fst.comp continuous_snd).prodMk
        (cont_snd.comp continuous_snd))))
  exact (((cont_fst.comp continuous_fst).prodMk h1 :
    Continuous fun p : Free A × Free A => ((p.1.1, p.1.2 ++ p.2.1 :: p.2.2) : A × List A)))

lemma cont_spread : Continuous fun p : I × List A => spread p.1 p.2 :=
  cont_map (fun s b => (s, let1 b)) (continuous_fst.prodMk (cont_let1.comp continuous_snd))

lemma cont_split : Continuous fun p : I × (I × Free A) => split p.1 p.2 :=
  List.continuous_cons.comp
    (((continuous_snd.fst.max continuous_fst).prodMk
      (cont_let1.comp (cont_fst.comp continuous_snd.snd))).prodMk
      (cont_spread.comp (continuous_fst.prodMk (cont_snd.comp continuous_snd.snd))))

lemma cont_K : Continuous fun p : I × Chain (Free A) => K p.1 p.2 :=
  (cont_let1.comp (cont_fst.comp continuous_snd.fst)).prodMk
    (cont_append.comp ((cont_spread.comp
      (continuous_fst.prodMk (cont_snd.comp continuous_snd.fst))).prodMk
      ((cont_flat split cont_split).comp (continuous_fst.prodMk continuous_snd.snd))))

/-- The deformation. -/
def Hfun (p : I × AInf (Free A) Y) : AInf (Free A) Y :=
  ⟨p.2.1.comp ⟨K p.1, cont_K.comp (continuous_const.prodMk continuous_id)⟩, K_ainf p.2.2 p.1⟩

lemma cont_comp {S Z W : Type} [TopologicalSpace S] [LocallyCompactSpace S] [TopologicalSpace Z]
    [TopologicalSpace W] (k : C(S × Z, Z)) :
    Continuous fun p : S × C(Z, W) =>
      p.2.comp ⟨fun z => k (p.1, z), k.continuous.comp (continuous_const.prodMk continuous_id)⟩ := by
  rw [ContinuousMap.continuous_compactOpen]
  intro C hC U hU
  rw [isOpen_iff_mem_nhds]
  rintro ⟨s, h⟩ hs
  have hW : IsOpen (k ⁻¹' (h ⁻¹' U)) := (hU.preimage h.continuous).preimage k.continuous
  obtain ⟨u, v, hu, hv, su, sv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := s)) hC hW
    (by rintro ⟨a, z⟩ ⟨ha, hz⟩; rw [Set.mem_singleton_iff] at ha; subst ha; exact hs hz)
  obtain ⟨N, hN, hNs, hNu⟩ := exists_compact_subset hu (su rfl)
  have hD : IsCompact (k '' (N ×ˢ C)) := (hN.prod hC).image k.continuous
  have hO := ContinuousMap.isOpen_setOf_mapsTo (Y := W) hD hU
  have hmem : interior N ×ˢ {g : C(Z, W) | Set.MapsTo g (k '' (N ×ˢ C)) U} ∈ 𝓝 (s, h) :=
    (isOpen_interior.prod hO).mem_nhds ⟨hNs, by
      rintro _ ⟨⟨a, z⟩, ⟨ha, hz⟩, rfl⟩
      exact huv ⟨hNu ha, sv hz⟩⟩
  refine Filter.mem_of_superset hmem ?_
  rintro ⟨a, g⟩ ⟨ha, hg⟩ z hz
  exact hg ⟨(a, z), ⟨interior_subset ha, hz⟩, rfl⟩

lemma cont_H : Continuous (Hfun : I × AInf (Free A) Y → AInf (Free A) Y) := by
  refine Continuous.subtype_mk ?_ _
  exact (cont_comp (W := Y) ⟨fun p : I × Chain (Free A) => K p.1 p.2, cont_K⟩).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

end free

/-! ### The counterexample -/

/-- The open unit interval under multiplication. -/
abbrev J : Type := Set.Ioo (0 : ℝ) 1

lemma contJ : ContinuousMul J :=
  ⟨Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)) _⟩

/-- The sum of the parameters. -/
def ts (l : List (I × Unit)) : ℝ := (l.map fun p => (p.1 : ℝ)).sum

lemma ts_nonneg (l) : 0 ≤ ts l := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
  exact p.1.2.1

lemma cont_ts : Continuous ts := by
  have h := cont_list (S := Unit) (fun p : Unit × List (I × Unit) => ts p.2) (fun p => p.1)
    (fun p => (p.1.2.1 : ℝ) + p.2) (by fun_prop) (by fun_prop) (by simpa [ts] using continuous_const)
    (fun _ _ _ => by simp [ts])
  exact h.comp (continuous_const.prodMk continuous_id : Continuous fun l => ((), l))

noncomputable def hJ : AInf Unit J :=
  ⟨⟨fun c => ⟨(1 / 2 : ℝ) ^ (1 + ts c.2), by positivity,
      Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith [ts_nonneg c.2])⟩, by
      refine Continuous.subtype_mk ?_ _
      exact Continuous.rpow continuous_const (continuous_const.add (cont_ts.comp continuous_snd))
        (fun _ => Or.inl (by norm_num))⟩, by
    refine ⟨fun x l y m => ?_, fun x y m => ?_, fun x l t y z m => ?_⟩
    · apply Subtype.ext
      show (1 / 2 : ℝ) ^ (1 + ts _) = (1 / 2 : ℝ) ^ (1 + ts _) * (1 / 2 : ℝ) ^ (1 + ts _)
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      simp [ts]; ring
    · apply Subtype.ext
      show (1 / 2 : ℝ) ^ (1 + ts _) = (1 / 2 : ℝ) ^ (1 + ts _)
      congr 1
      simp [ts]
    · apply Subtype.ext
      show (1 / 2 : ℝ) ^ (1 + ts _) = (1 / 2 : ℝ) ^ (1 + ts _)
      congr 1
      simp [ts]⟩

end OMA.P51817

open OMA.P51817 OMA.S_mo_51817 unitInterval in
theorem OMA.solution : type_of% @OMA.S_mo_51817.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y _ _ _ _ _ _
    exact ⟨incl, fun f c => rfl, incl_embedding⟩
  · intro A Y _ _ _ _
    haveI := cont_mul (A := A)
    refine ⟨cont_mul, ⟨incl, incl_embedding.continuous⟩, fun f c => rfl, ?_⟩
    have h0 : ∀ h : AInf (Free A) Y, Hfun (0, h) = h := fun h =>
      Subtype.ext (ContinuousMap.ext fun c => K_zero h.2 c)
    have h1 : ∀ (h : AInf (Free A) Y) (c : Chain (Free A)),
        h.1 (K 1 c) = h.1 (K 1 (total c, [])) := fun h c => by rw [K_one_total]
    let f1 : AInf (Free A) Y → Strict (Free A) Y := fun h =>
      ⟨(Hfun (1, h)).1.comp ⟨fun x => (x, []), by fun_prop⟩, fun x y => by
        have e := (Hfun (1, h)).2.1 x [] y []
        exact (h1 h (x, [(1, y)])).symm.trans e⟩
    have e1 : ∀ h : AInf (Free A) Y, Hfun (1, h) = incl (f1 h) := fun h =>
      Subtype.ext (ContinuousMap.ext fun c => h1 h c)
    have e2 : ∀ (s : I) (f : Strict (Free A) Y), Hfun (s, incl f) = incl f := fun s f =>
      Subtype.ext (ContinuousMap.ext fun c => congrArg f.1 (K_total s c))
    have cf1 : Continuous f1 := by
      refine Continuous.subtype_mk ?_ _
      exact (ContinuousMap.continuous_precomp _).comp (continuous_subtype_val.comp
        (cont_H.comp (continuous_const.prodMk continuous_id)))
    refine ⟨⟨⟨Hfun, cont_H⟩, h0, fun h => ⟨f1 h, (e1 h).symm⟩, e2⟩, ?_⟩
    refine ⟨⟨⟨incl, incl_embedding.continuous⟩, ⟨f1, cf1⟩, ?_, ?_⟩, rfl⟩
    · have : (ContinuousMap.mk f1 cf1).comp ⟨incl, incl_embedding.continuous⟩ =
          ContinuousMap.id (Strict (Free A) Y) := by
        ext1 f
        apply incl_embedding.injective
        show incl (f1 (incl f)) = incl f
        rw [← e1, e2]
      rw [this]
    · exact ⟨(ContinuousMap.Homotopy.mk ⟨Hfun, cont_H⟩ h0 e1).symm⟩
  · refine ⟨J, inferInstance, inferInstance, contJ, ?_, ⟨hJ⟩, ⟨fun f => ?_⟩⟩
    · exact (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1 / 2, by norm_num, by norm_num⟩
    · have h := congrArg Subtype.val (f.2 () ())
      have h2 : ((f.1 ()) : ℝ) = (f.1 () : ℝ) * (f.1 () : ℝ) := h
      have h3 := (f.1 ()).2.1
      have h4 := (f.1 ()).2.2
      nlinarith
