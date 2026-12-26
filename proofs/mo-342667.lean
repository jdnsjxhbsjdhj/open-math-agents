import OMAStatements.S_mo_342667

/-!
# The controlling Lie algebra of deformations of an A-infinity algebra

Source: https://mathoverflow.net/questions/342667
Credit: @Kay0k1
-/

open OMA.S_mo_342667

private noncomputable def Hop {k B : Type} [CommRing k] (h : List B → (B →₀ k)) :
    (List B →₀ k) →ₗ[k] (List B →₀ k) := Finsupp.linearCombination k (head h)

private noncomputable def Zz {k B : Type} [CommRing k] (p : B → Bool) (f : List B → (B →₀ k)) :
    (List B → (B →₀ k)) → List B → (List B →₀ k)
  | h, [] => app (h []) (Dw p f [])
  | h, b :: t => app (h []) (Dw p f (b :: t)) + sgn (k := k) p b • Zz p f (fun m => h (b :: m)) t

private noncomputable def Tw {k B : Type} [CommRing k] (p : B → Bool) (f : List B → (B →₀ k)) :
    List B → (List B →₀ k)
  | [] => 0
  | b :: t => sgn (k := k) p b • pre b (Dw p f t)

private noncomputable def Tq {k B : Type} [CommRing k] (p : B → Bool) (f : List B → (B →₀ k)) :
    (List B →₀ k) →ₗ[k] (List B →₀ k) := Finsupp.linearCombination k (Tw p f)

section
variable {k B : Type} [CommRing k] (p : B → Bool)

private lemma lc_single {α M : Type} [AddCommMonoid M] [Module k M] (v : α → M) (a : α) :
    Finsupp.linearCombination k v (Finsupp.single a 1) = v a := by
  rw [Finsupp.linearCombination_single, one_smul]

private lemma pre_single (b : B) (w : List B) (c : k) :
    pre b (Finsupp.single w c) = Finsupp.single (b :: w) c := by
  simp [pre, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private lemma app_single (x : B) (c : k) : app (Finsupp.single x c) = c • pre (k := k) x := by
  simp [app, Finsupp.linearCombination_single]

private lemma head_add (g h : List B → (B →₀ k)) (w : List B) :
    head (g + h) w = head g w + head h w := by
  induction w generalizing g h with
  | nil => simp [head, map_add]
  | cons b t ih =>
    have e : (fun m => (g + h) (b :: m)) = (fun m => g (b :: m)) + (fun m => h (b :: m)) := rfl
    simp only [head]
    rw [e, ih]
    simp only [Pi.add_apply, map_add, LinearMap.add_apply]
    abel

private lemma head_smul (c : k) (h : List B → (B →₀ k)) (w : List B) :
    head (c • h) w = c • head h w := by
  induction w generalizing h with
  | nil => simp [head, map_smul]
  | cons b t ih =>
    have e : (fun m => (c • h) (b :: m)) = c • (fun m => h (b :: m)) := rfl
    simp only [head]
    rw [e, ih]
    simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_add]

private lemma head_zero (w : List B) : head (0 : List B → (B →₀ k)) w = 0 := by
  have h := head_smul (0 : k) (0 : List B → (B →₀ k)) w
  simpa using h

private lemma head_sum {ι : Type} (s : Finset ι) (g : ι → List B → (B →₀ k)) (w : List B) :
    head (∑ i ∈ s, g i) w = ∑ i ∈ s, head (g i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [head_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, head_add, ih]

private lemma Hop_pre (h : List B → (B →₀ k)) (b : B) (y : List B →₀ k) :
    Hop h (pre b y) = app (h []) (pre b y) + Hop (fun m => h (b :: m)) y := by
  have e : Hop h ∘ₗ pre b = app (h []) ∘ₗ pre b + Hop (fun m => h (b :: m)) := by
    apply Finsupp.lhom_ext'
    intro w
    apply LinearMap.ext_ring
    simp [Hop, pre_single, lc_single, head]
  exact LinearMap.congr_fun e y

private lemma Hop_app (h : List B → (B →₀ k)) (v : B →₀ k) (w : List B) :
    Hop h (app v (Finsupp.single w 1)) =
      app (h []) (app v (Finsupp.single w 1)) +
        head (fun m => Finsupp.linearCombination k h (v.mapDomain (fun x => x :: m))) w := by
  induction v using Finsupp.induction_linear with
  | zero =>
    have e : (fun m : List B => Finsupp.linearCombination k h
        (Finsupp.mapDomain (fun x => x :: m) (0 : B →₀ k))) = 0 := by
      funext m
      simp
    rw [e, head_zero]
    simp
  | add u v hu hv =>
    have e : (fun m : List B => Finsupp.linearCombination k h
        (Finsupp.mapDomain (fun x => x :: m) (u + v)))
        = (fun m => Finsupp.linearCombination k h (Finsupp.mapDomain (fun x => x :: m) u))
          + (fun m => Finsupp.linearCombination k h (Finsupp.mapDomain (fun x => x :: m) v)) := by
      funext m
      simp [Finsupp.mapDomain_add]
    rw [e, head_add]
    simp only [map_add, LinearMap.add_apply]
    rw [hu, hv]
    abel
  | single x c =>
    have e : (fun m : List B => Finsupp.linearCombination k h
        (Finsupp.mapDomain (fun x => x :: m) (Finsupp.single x c)))
        = c • (fun m => h (x :: m)) := by
      funext m
      simp [Finsupp.mapDomain_single, Finsupp.linearCombination_single]
    rw [e, head_smul, app_single]
    simp only [LinearMap.smul_apply, map_smul, pre_single]
    have h1 : Hop h (Finsupp.single (x :: w) 1) = head h (x :: w) := lc_single _ _
    rw [h1]
    simp only [head, smul_add]

private lemma Hop_head (h g : List B → (B →₀ k)) (w : List B) :
    Hop h (head g w) = app (h []) (head g w) +
      head (fun n => Finsupp.linearCombination k h (head g n)) w := by
  have key : ∀ (v : B →₀ k), v.mapDomain (fun x => [x]) = app v (Finsupp.single [] 1) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp [Finsupp.mapDomain_add, hu, hv]
    | single x c => simp [app_single, pre_single, Finsupp.mapDomain_single]
  have key2 : ∀ (v : B →₀ k) (m : List B),
      app v (Finsupp.single m 1) = v.mapDomain (fun x => x :: m) := by
    intro v m
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp [Finsupp.mapDomain_add, hu, hv]
    | single x c => simp [app_single, pre_single, Finsupp.mapDomain_single]
  induction w generalizing g with
  | nil =>
    simp only [head]
    rw [Hop_app]
    simp only [head]
    simp only [key2]
  | cons b t ih =>
    have e : (fun n => Finsupp.linearCombination k h
          (app (g []) (Finsupp.single (b :: n) 1) + head (fun m => g (b :: m)) n))
        = (fun n => Finsupp.linearCombination k h ((g []).mapDomain (fun x => x :: (b :: n))))
          + (fun n => Finsupp.linearCombination k h (head (fun m => g (b :: m)) n)) := by
      funext n
      simp only [map_add, Pi.add_apply, key2]
    simp only [head]
    rw [map_add, Hop_app, ih, e, head_add]
    simp only [head, map_add, key2]
    abel

private lemma comp_nil (h f : List B → (B →₀ k)) :
    comp p h f [] = Finsupp.linearCombination k h (head f []) := by
  simp only [comp, Dw]

private lemma lc_pre (h : List B → (B →₀ k)) (b : B) (y : List B →₀ k) :
    Finsupp.linearCombination k h (pre b y)
      = Finsupp.linearCombination k (fun m => h (b :: m)) y := by
  simp only [pre, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
  rfl

private lemma comp_cons (h f : List B → (B →₀ k)) (b : B) :
    (fun m => comp p h f (b :: m))
      = (fun m => Finsupp.linearCombination k h (head f (b :: m)))
        + sgn (k := k) p b • comp p (fun m => h (b :: m)) f := by
  funext m
  simp only [comp, Dw, map_add, map_smul, lc_pre, Pi.add_apply, Pi.smul_apply]

private lemma Hop_D (f h : List B → (B →₀ k)) (t : List B) :
    Hop h (Dw p f t) = head (comp p h f) t + Zz p f h t := by
  induction t generalizing h with
  | nil =>
    simp only [Dw, Zz]
    rw [Hop_head]
    simp only [head, comp_nil]
    rw [add_comm]
  | cons b t ih =>
    have hd : head (comp p h f) (b :: t)
        = app (Finsupp.linearCombination k h (head f [])) (Finsupp.single (b :: t) 1)
          + head (fun m => Finsupp.linearCombination k h (head f (b :: m))) t
          + sgn (k := k) p b • head (comp p (fun m => h (b :: m)) f) t := by
      have u : head (comp p h f) (b :: t)
          = app (comp p h f []) (Finsupp.single (b :: t) 1)
            + head (fun m => comp p h f (b :: m)) t := rfl
      rw [u, comp_nil, comp_cons, head_add, head_smul, add_assoc]
    have hh : Hop h (head f (b :: t)) = app (h []) (head f (b :: t))
        + (app (Finsupp.linearCombination k h (head f [])) (Finsupp.single (b :: t) 1)
          + head (fun m => Finsupp.linearCombination k h (head f (b :: m))) t) := by
      rw [Hop_head h f (b :: t)]
      rfl
    rw [hd]
    simp only [Dw, Zz]
    rw [map_add, map_smul, Hop_pre, ih, hh]
    simp only [map_add, map_smul, smul_add]
    abel

private lemma Tq_pre (f : List B → (B →₀ k)) (b : B) (y : List B →₀ k) :
    Tq p f (pre b y) = sgn (k := k) p b • pre b (D p f y) := by
  have e : Tq p f ∘ₗ pre b = sgn (k := k) p b • (pre b ∘ₗ D p f) := by
    apply Finsupp.lhom_ext'
    intro w
    apply LinearMap.ext_ring
    simp [Tq, D, pre_single, lc_single, Tw]
  exact LinearMap.congr_fun e y

private lemma Tq_app (f : List B → (B →₀ k)) (v : B →₀ k) (c : k)
    (hv : ∀ x, v x ≠ 0 → sgn (k := k) p x = c) (y : List B →₀ k) :
    Tq p f (app v y) = c • app v (D p f y) := by
  have e : ∀ z : List B →₀ k, app v z = ∑ x ∈ v.support, v x • pre x z := by
    intro z
    simp only [app, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
      LinearMap.smul_apply]
  rw [e, e, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [map_smul, Tq_pre, hv x (Finsupp.mem_support_iff.mp hx), smul_comm]

private lemma sgn_sq (b : B) : sgn (k := k) p b * sgn (k := k) p b = 1 := by
  unfold sgn
  split <;> simp

private lemma Tq_head (f g : List B → (B →₀ k)) (c : k)
    (hg : ∀ m x, g m x ≠ 0 → sgn (k := k) p x = c * sg p m) (w : List B) :
    Tq p f (head g w) = c • Zz p f g w := by
  have h0 : ∀ (g : List B → (B →₀ k)) (c : k),
      (∀ m x, g m x ≠ 0 → sgn (k := k) p x = c * sg p m) → ∀ x, g [] x ≠ 0 → sgn (k := k) p x = c := by
    intro g c hg x hx
    simpa [sg] using hg [] x hx
  induction w generalizing g c with
  | nil =>
    simp only [head, Zz]
    rw [Tq_app p f _ c (h0 g c hg)]
    simp only [D, lc_single]
  | cons b t ih =>
    have hg' : ∀ m x, g (b :: m) x ≠ 0 →
        sgn (k := k) p x = (c * sgn (k := k) p b) * sg p m := by
      intro m x hx
      rw [hg (b :: m) x hx]
      simp [sg, mul_assoc]
    simp only [head, Zz]
    rw [map_add, Tq_app p f _ c (h0 g c hg), ih _ _ hg']
    simp only [D, lc_single, smul_add, mul_smul]

private lemma D_split (f : List B → (B →₀ k)) (y : List B →₀ k) :
    D p f y = Hop f y + Tq p f y := by
  have e : D p f = Hop f + Tq p f := by
    apply Finsupp.lhom_ext'
    intro w
    apply LinearMap.ext_ring
    cases w <;> simp [D, Hop, Tq, lc_single, Dw, Tw]
  exact LinearMap.congr_fun e y

private lemma Dw_split (f : List B → (B →₀ k)) (w : List B) :
    Dw p f w = head f w + Tw p f w := by
  cases w <;> simp [Dw, Tw]

private lemma square_word (f : List B → (B →₀ k)) (hf : Odd1 p f) (w : List B) :
    D p f (Dw p f w) = head (comp p f f) w + Tq p f (Tw p f w) := by
  have hodd : ∀ m x, f m x ≠ 0 → sgn (k := k) p x = (-1) * sg p m := by
    intro m x hx
    rw [hf m x hx, neg_one_mul]
  rw [D_split, Hop_D]
  conv_lhs => arg 2; rw [Dw_split]
  rw [map_add, Tq_head p f f (-1) hodd, neg_one_smul]
  abel

private lemma square (f : List B → (B →₀ k)) (hf : Odd1 p f) (w : List B) :
    D p f (Dw p f w) = Ew (comp p f f) w := by
  induction w with
  | nil =>
    rw [square_word p f hf]
    simp [Tw, Ew]
  | cons b t ih =>
    rw [square_word p f hf]
    simp only [Tw, Ew]
    rw [map_smul, Tq_pre, smul_smul, sgn_sq, one_smul, ih]

private lemma square_op (f : List B → (B →₀ k)) (hf : Odd1 p f) :
    D p f ∘ₗ D p f = E (comp p f f) := by
  apply Finsupp.lhom_ext'
  intro w
  apply LinearMap.ext_ring
  have h1 : D p f (Finsupp.single w 1) = Dw p f w := lc_single _ _
  have h2 : E (comp p f f) (Finsupp.single w 1) = Ew (comp p f f) w := lc_single _ _
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, h1, h2]
  exact square p f hf w

private lemma head_nil_word (g : List B → (B →₀ k)) (w : List B) : head g w [] = 0 := by
  have key : ∀ (v : B →₀ k) (y : List B →₀ k), app v y [] = 0 := by
    intro v y
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | single x c =>
      rw [app_single, LinearMap.smul_apply, Finsupp.smul_apply]
      have : pre x y [] = 0 := by
        rw [pre, Finsupp.lmapDomain_apply]
        exact Finsupp.mapDomain_notin_range _ _ (by simp)
      rw [this, smul_zero]
  induction w generalizing g with
  | nil => simp only [head, key]
  | cons b t ih => simp only [head, Finsupp.add_apply, key, ih, add_zero]

private lemma Ew_nil_word (g : List B → (B →₀ k)) (w : List B) : Ew g w [] = 0 := by
  cases w with
  | nil => simp only [Ew, head_nil_word]
  | cons b t =>
    have : pre b (Ew g t) [] = 0 := by
      rw [pre, Finsupp.lmapDomain_apply]
      exact Finsupp.mapDomain_notin_range _ _ (by simp)
    simp only [Ew, Finsupp.add_apply, head_nil_word, this, add_zero]

private lemma app_coeff (v : B →₀ k) (m : List B) (x : B) :
    app v (Finsupp.single m 1) [x] = if m = [] then v x else 0 := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, hu, hv]
    split <;> simp
  | single y c =>
    rw [app_single, LinearMap.smul_apply, pre_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    cases m with
    | nil => simp [Finsupp.single_apply]
    | cons a t => simp

private lemma head_coeff (g : List B → (B →₀ k)) (w : List B) (x : B) : head g w [x] = g w x := by
  induction w generalizing g with
  | nil => simp only [head, app_coeff, if_true]
  | cons b t ih =>
    simp only [head, Finsupp.add_apply, app_coeff, ih]
    simp

private lemma Ew_coeff (g : List B → (B →₀ k)) (w : List B) (x : B) : Ew g w [x] = g w x := by
  classical
  cases w with
  | nil => simp only [Ew, head_coeff]
  | cons b t =>
    have : pre b (Ew g t) [x] = 0 := by
      by_cases h : b = x
      · subst h
        rw [pre, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_apply (List.cons_injective), Ew_nil_word]
      · rw [pre, Finsupp.lmapDomain_apply]
        exact Finsupp.mapDomain_notin_range _ _ (by simp [h])
    simp only [Ew, Finsupp.add_apply, head_coeff, this, add_zero]

private lemma E_eq_zero (g : List B → (B →₀ k)) : E g = 0 ↔ ∀ w, g w = 0 := by
  constructor
  · intro h w
    ext x
    have h1 : E g (Finsupp.single w 1) = Ew g w := lc_single _ _
    rw [h, LinearMap.zero_apply] at h1
    rw [← Ew_coeff g w x, ← h1]
    rfl
  · intro h
    have hg : g = 0 := funext h
    subst hg
    have : ∀ w : List B, Ew (0 : List B → (B →₀ k)) w = 0 := by
      intro w
      induction w with
      | nil => simp only [Ew, head_zero]
      | cons b t ih => simp only [Ew, head_zero, ih, map_zero, add_zero]
    apply Finsupp.lhom_ext'
    intro w
    apply LinearMap.ext_ring
    simp [E, lc_single, this]

private lemma Dw_add (f g : List B → (B →₀ k)) (w : List B) :
    Dw p (f + g) w = Dw p f w + Dw p g w := by
  induction w with
  | nil => simp only [Dw, head_add]
  | cons b t ih =>
    simp only [Dw, head_add, ih, map_add, smul_add]
    abel

private lemma D_add (f g : List B → (B →₀ k)) : D p (f + g) = D p f + D p g := by
  apply Finsupp.lhom_ext'
  intro w
  apply LinearMap.ext_ring
  simp [D, lc_single, Dw_add]

private lemma comp_add (f g : List B → (B →₀ k)) (w : List B) :
    comp p (f + g) (f + g) w
      = comp p f f w + (comp p f g w + comp p g f w) + comp p g g w := by
  have hl : ∀ y, Finsupp.linearCombination k (f + g) y
      = Finsupp.linearCombination k f y + Finsupp.linearCombination k g y := by
    intro y
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
  simp only [comp, Dw_add, map_add, hl]
  abel

private lemma E_add (f g : List B → (B →₀ k)) : E (f + g) = E f + E g := by
  have h : ∀ w, Ew (f + g) w = Ew f w + Ew g w := by
    intro w
    induction w with
    | nil => simp only [Ew, head_add]
    | cons b t ih =>
      simp only [Ew, head_add, ih, map_add]
      abel
  apply Finsupp.lhom_ext'
  intro w
  apply LinearMap.ext_ring
  simp [E, lc_single, h]

private lemma odd_add (f g : List B → (B →₀ k)) (hf : Odd1 p f) (hg : Odd1 p g) :
    Odd1 p (f + g) := by
  intro w x hx
  by_cases h : f w x = 0
  · apply hg w x
    intro h'
    apply hx
    simp [h, h']
  · exact hf w x h

end

theorem OMA.solution : type_of% @OMA.S_mo_342667.main := by
  intro k B _ p
  have part2 : ∀ f : List B → (B →₀ k), Odd1 p f →
      (D p f ∘ₗ D p f = 0 ↔ ∀ w, comp p f f w = 0) := by
    intro f hf
    rw [square_op p f hf, E_eq_zero]
  refine ⟨fun f hf => square_op p f hf, part2, ?_⟩
  intro m μ hm hμ hsq
  have h0 := (part2 m hm).mp hsq
  refine ⟨?_, ?_, ?_⟩
  · rw [part2 _ (odd_add p m μ hm hμ)]
    refine forall_congr' (fun w => ?_)
    rw [comp_add, h0 w, zero_add]
  · have h := square_op p _ (odd_add p m μ hm hμ)
    have e : comp p (m + μ) (m + μ)
        = comp p m m + (comp p m μ + comp p μ m) + comp p μ μ := by
      funext w
      simp only [Pi.add_apply, comp_add]
    rw [e, E_add, E_add, ← square_op p m hm, ← square_op p μ hμ, D_add,
      LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add] at h
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel
  · intro X
    have e : D p m ∘ₗ (D p m ∘ₗ X + X ∘ₗ D p m) - (D p m ∘ₗ X + X ∘ₗ D p m) ∘ₗ D p m
        = (D p m ∘ₗ D p m) ∘ₗ X - X ∘ₗ (D p m ∘ₗ D p m) := by
      simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_assoc]
      abel
    rw [e, hsq]
    ext t
    simp
