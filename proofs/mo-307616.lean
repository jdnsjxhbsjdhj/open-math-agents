import OMAStatements.S_mo_307616

open OMA.S_mo_307616

namespace Sol307616

variable {K : Type} [Field K] {E X : Type} [Fintype E] [Fintype X] [DecidableEq E] [DecidableEq X]
variable (D : X → Fin 4 → E)

def At (x : X) (b : Bool) (c : E → Bool) : Prop :=
  if b then c (D x 1) = c (D x 2) ∧ c (D x 3) = c (D x 0)
    else c (D x 0) = c (D x 1) ∧ c (D x 2) = c (D x 3)

lemma compat_iff (v c) : Compat D v c ↔ ∀ x, At D x (v x) c := Iff.rfl

lemma compat_update {v c} (h : Compat D v c) {x b} (hx : At D x b c) :
    Compat D (Function.update v x b) c := by
  rw [compat_iff] at *
  intro y
  by_cases hy : y = x
  · subst hy; simpa using hx
  · rw [Function.update_of_ne hy]; exact h y

def Free (c : E → Bool) (x : X) : Prop := At D x false c ∧ At D x true c

lemma frozen_iff (p : Gen D) :
    (∀ x, p.1.2 (D x 0) ≠ p.1.2 (D x 2) ∧ p.1.2 (D x 1) ≠ p.1.2 (D x 3)) ↔
      ∀ x, ¬ Free D p.1.2 x := by
  refine forall_congr' fun x => ?_
  have h := p.2 x
  revert h
  unfold Free At
  generalize p.1.2 (D x 0) = a
  generalize p.1.2 (D x 1) = b
  generalize p.1.2 (D x 2) = c
  generalize p.1.2 (D x 3) = d
  cases p.1.1 x <;> revert a b c d <;> decide

def sgn [LinearOrder X] (v : X → Bool) (x : X) : K :=
  (-1) ^ (Finset.univ.filter fun y => y < x ∧ v y = true).card

lemma sgn_update_lt [LinearOrder X] (v : X → Bool) {x y : X} (hxy : x < y) (hv : v x = false) :
    (sgn (Function.update v x true) y : K) = - sgn v y := by
  have : (Finset.univ.filter fun z => z < y ∧ Function.update v x true z = true)
      = insert x (Finset.univ.filter fun z => z < y ∧ v z = true) := by
    ext z
    by_cases hz : z = x
    · subst hz; simp [hxy]
    · simp [Function.update_of_ne hz, hz]
  unfold sgn
  rw [this, Finset.card_insert_of_notMem (by simp [hv]), pow_succ]
  ring

lemma sgn_update_gt [LinearOrder X] (v : X → Bool) {x y : X} (hxy : y < x) (b : Bool) :
    (sgn (Function.update v x b) y : K) = sgn v y := by
  unfold sgn
  congr 2
  apply Finset.filter_congr
  intro z _
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;>
    rwa [Function.update_of_ne (h1.trans hxy).ne] at *

open Classical in
noncomputable def ext (f : Gen D → K) (v : X → Bool) (c : E → Bool) : K :=
  if h : Compat D v c then f ⟨(v, c), h⟩ else 0

open Classical in
lemma diff_apply (lam : (X → Bool) → X → (E → Bool) → K) (f : Gen D → K) (p : Gen D) :
    diff D lam f p = ∑ x, if p.1.1 x = true ∧ At D x false p.1.2 then
      lam (Function.update p.1.1 x false) x p.1.2 *
        ext D f (Function.update p.1.1 x false) p.1.2 else 0 := by
  show (∑ x, _) = _
  refine Finset.sum_congr rfl fun x _ => ?_
  have key : Compat D (Function.update p.1.1 x false) p.1.2 ↔ At D x false p.1.2 := by
    constructor
    · intro h
      have := (compat_iff D _ _).1 h x
      rwa [Function.update_self] at this
    · exact compat_update D p.2
  by_cases h : p.1.1 x = true ∧ At D x false p.1.2
  · have h' : p.1.1 x = true ∧ Compat D (Function.update p.1.1 x false) p.1.2 := ⟨h.1, key.2 h.2⟩
    rw [dif_pos h', if_pos h]
    unfold ext
    rw [dif_pos h'.2]
  · have h' : ¬ (p.1.1 x = true ∧ Compat D (Function.update p.1.1 x false) p.1.2) :=
      fun h'' => h ⟨h''.1, key.1 h''.2⟩
    rw [dif_neg h', if_neg h]

open Classical in
lemma ext_diff (lam : (X → Bool) → X → (E → Bool) → K) (f : Gen D → K) {v c} (h : Compat D v c) :
    ext D (diff D lam f) v c = ∑ x, if v x = true ∧ At D x false c then
      lam (Function.update v x false) x c * ext D f (Function.update v x false) c else 0 := by
  unfold ext
  rw [dif_pos h]
  exact diff_apply D lam f ⟨(v, c), h⟩

lemma exists_good : ∃ lam : (X → Bool) → X → (E → Bool) → K, Good D lam := by
  classical
  letI : LinearOrder X := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  refine ⟨fun v x _ => sgn v x, fun v x c _ _ _ => pow_ne_zero _ (by norm_num), ?_⟩
  refine LinearMap.ext fun f => funext fun p => ?_
  obtain ⟨⟨v, c⟩, hp⟩ := p
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  rw [diff_apply]
  set F : X → X → K := fun x y =>
    if (v x = true ∧ At D x false c) ∧ (Function.update v x false y = true ∧ At D y false c) then
      sgn (Function.update v x false) x *
        (sgn (Function.update (Function.update v x false) y false) y *
          ext D f (Function.update (Function.update v x false) y false) c)
    else 0 with hF
  have h1 : ∀ x, (if v x = true ∧ At D x false c then
      sgn (Function.update v x false) x * ext D (diff D (fun v x _ => sgn v x) f)
        (Function.update v x false) c else 0) = ∑ y, F x y := by
    intro x
    by_cases hx : v x = true ∧ At D x false c
    · rw [if_pos hx, ext_diff D _ f (compat_update D hp hx.2), Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hF, hx, true_and]
      split <;> simp
    · rw [if_neg hx]
      symm
      refine Finset.sum_eq_zero fun y _ => ?_
      simp only [hF]
      rw [if_neg (fun h => hx h.1)]
  rw [Finset.sum_congr rfl fun x _ => h1 x]
  have anti : ∀ x y, x < y → F x y + F y x = 0 := by
    intro x y hxy
    have hne : x ≠ y := hxy.ne
    simp only [hF, Function.update_of_ne hne, Function.update_of_ne hne.symm]
    by_cases hc : (v x = true ∧ At D x false c) ∧ (v y = true ∧ At D y false c)
    · rw [if_pos hc, if_pos hc.symm, Function.update_comm hne false false v]
      set w := Function.update (Function.update v y false) x false with hw
      have e1 : (sgn (Function.update v x false) x : K) = sgn v x := by
        unfold sgn
        congr 2
        apply Finset.filter_congr
        intro z _
        constructor <;> rintro ⟨a, b⟩ <;> refine ⟨a, ?_⟩ <;>
          rwa [Function.update_of_ne a.ne] at *
      have e2 : (sgn (Function.update v y false) y : K) = sgn v y := by
        unfold sgn
        congr 2
        apply Finset.filter_congr
        intro z _
        constructor <;> rintro ⟨a, b⟩ <;> refine ⟨a, ?_⟩ <;>
          rwa [Function.update_of_ne a.ne] at *
      have e3 : (sgn w x : K) = sgn v x := by
        rw [hw, show (sgn (Function.update (Function.update v y false) x false) x : K)
            = sgn (Function.update v y false) x by
          unfold sgn
          congr 2
          apply Finset.filter_congr
          intro z _
          constructor <;> rintro ⟨a, b⟩ <;> refine ⟨a, ?_⟩ <;>
            simpa only [Function.update_of_ne a.ne] using b]
        exact sgn_update_gt v hxy false
      have e4 : (sgn w y : K) = - sgn v y := by
        have hwx : w x = false := by rw [hw]; simp
        have hu : Function.update w x true = Function.update v y false := by
          rw [hw, Function.update_idem]
          apply Function.update_eq_self_iff.2
          rw [Function.update_of_ne hne]
          exact hc.1.1.symm
        have := sgn_update_lt (K := K) w hxy hwx
        rw [hu, e2] at this
        rw [this, neg_neg]
      have hcomm : Function.update (Function.update v x false) y false = w :=
        Function.update_comm hne false false v
      have e5 : (sgn (Function.update (Function.update v x false) y false) y : K) = - sgn v y := by
        rw [hcomm]; exact e4
      try rw [hcomm]
      rw [e1, e2, e3]
      try rw [e4]
      try rw [e5]
      ring
    · rw [if_neg hc, if_neg (fun h => hc h.symm), add_zero]
  have diag : ∀ x, F x x = 0 := by
    intro x
    simp [hF]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun q _ => (q.2, q.1)) ?_ ?_ (by simp) (by simp)
  · rintro ⟨x, y⟩ _
    rcases lt_trichotomy x y with h | h | h
    · exact anti x y h
    · subst h; simp [diag]
    · rw [add_comm]; exact anti y x h
  · rintro ⟨x, y⟩ _ hne h
    have : y = x := congrArg Prod.fst h
    subst this
    exact hne (diag _)

section homology

variable (lam : (X → Bool) → X → (E → Bool) → K)

open Classical in
noncomputable def pivot (c : E → Bool) : Option X :=
  if h : ∃ x, Free D c x then some (Classical.choose h) else none

lemma pivot_some {c x} (h : pivot D c = some x) : Free D c x := by
  unfold pivot at h
  split at h
  · rename_i hh
    cases h
    exact Classical.choose_spec hh
  · simp at h

lemma pivot_none {c} (h : pivot D c = none) : ∀ x, ¬ Free D c x := by
  unfold pivot at h
  split at h
  · simp at h
  · rename_i hh
    exact fun x hx => hh ⟨x, hx⟩

noncomputable def hom (f : Gen D → K) (p : Gen D) : K :=
  match pivot D p.1.2 with
  | none => 0
  | some x => if p.1.1 x = false then
      (lam p.1.1 x p.1.2)⁻¹ * ext D f (Function.update p.1.1 x true) p.1.2 else 0

open Classical in
lemma homotopy (hg : Good D lam) (f : Gen D → K) (hf : diff D lam f = 0) (p : Gen D)
    (hp : pivot D p.1.2 ≠ none) : diff D lam (hom D lam f) p = f p := by
  obtain ⟨x0, hx0⟩ := Option.ne_none_iff_exists'.1 hp
  have free := pivot_some D hx0
  obtain ⟨⟨v, c⟩, hv⟩ := p
  simp only at hx0 free ⊢
  have hext : ∀ w, Compat D w c → ext D (hom D lam f) w c =
      if w x0 = false then (lam w x0 c)⁻¹ * ext D f (Function.update w x0 true) c else 0 := by
    intro w hw
    unfold ext
    rw [dif_pos hw]
    unfold hom
    simp only [hx0]
    rfl
  cases hv0 : v x0 with
  | true =>
    have extv : ext D f v c = f ⟨(v, c), hv⟩ := by unfold ext; rw [dif_pos hv]
    have upd : Function.update (Function.update v x0 false) x0 true = v := by
      rw [Function.update_idem, Function.update_eq_self_iff]
      exact hv0.symm
    have lne : lam (Function.update v x0 false) x0 c ≠ 0 :=
      hg.1 _ _ _ (by simp) (compat_update D hv free.1) (by rw [upd]; exact hv)
    rw [diff_apply, Finset.sum_eq_single x0]
    · simp only [hv0, free.1, and_self, if_true]
      rw [hext _ (compat_update D hv free.1)]
      simp only [Function.update_self, if_true]
      rw [upd, extv, ← mul_assoc, mul_inv_cancel₀ lne, one_mul]
    · intro y _ hy
      split
      · rename_i h
        rw [hext _ (compat_update D hv h.2), if_neg, mul_zero]
        simp [Function.update_of_ne hy.symm, hv0]
      · rfl
    · simp
  | false =>
    set w := Function.update v x0 true with hw
    have hwc : Compat D w c := compat_update D hv free.2
    have back : Function.update w x0 false = v := by
      rw [hw, Function.update_idem, Function.update_eq_self_iff]
      exact hv0.symm
    have lne : lam v x0 c ≠ 0 := hg.1 _ _ _ hv0 hv hwc
    have extv : ext D f v c = f ⟨(v, c), hv⟩ := by unfold ext; rw [dif_pos hv]
    have hz : ∑ y, (if w y = true ∧ At D y false c then
        lam (Function.update w y false) y c * ext D f (Function.update w y false) c else 0) = 0 := by
      rw [← ext_diff D lam f hwc, hf]
      unfold ext
      split <;> rfl
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0)] at hz
    have hwx : w x0 = true := by rw [hw]; simp
    rw [if_pos ⟨hwx, free.1⟩, back, extv] at hz
    rw [diff_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ x0)]
    simp only [hv0, Bool.false_eq_true, false_and, if_false, zero_add]
    have each : ∀ y ∈ Finset.univ.erase x0,
        (if v y = true ∧ At D y false c then
          lam (Function.update v y false) y c *
            ext D (hom D lam f) (Function.update v y false) c else 0)
        = -(lam v x0 c)⁻¹ * (if w y = true ∧ At D y false c then
          lam (Function.update w y false) y c * ext D f (Function.update w y false) c else 0) := by
      intro y hy
      have hy' : y ≠ x0 := (Finset.mem_erase.1 hy).1
      have wy : w y = v y := by rw [hw, Function.update_of_ne hy']
      rw [wy]
      split
      · rename_i h
        set u := Function.update v y false with hu
        have huc : Compat D u c := compat_update D hv h.2
        have ux : u x0 = false := by rw [hu, Function.update_of_ne hy'.symm, hv0]
        have huw : Function.update w y false = Function.update u x0 true := by
          rw [hw, hu, Function.update_comm hy'.symm]
        have huwc : Compat D (Function.update u x0 true) c := compat_update D huc free.2
        have lne' : lam u x0 c ≠ 0 := hg.1 _ _ _ ux huc huwc
        rw [hext u huc, if_pos ux, huw]
        -- anticommutation of the square
        have sq : lam v x0 c * lam u y c + lam (Function.update u x0 true) y c * lam u x0 c = 0 := by
          let δ : Gen D → K := fun q => if q = ⟨(u, c), huc⟩ then 1 else 0
          have h0 := congrFun (LinearMap.congr_fun hg.2 δ) ⟨(w, c), hwc⟩
          simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply] at h0
          have h1 : ext D (diff D lam (diff D lam δ)) w c = 0 := by
            unfold ext
            rw [dif_pos hwc]
            exact h0
          have extδ : ∀ z, Compat D z c → ext D δ z c = if z = u then 1 else 0 := by
            intro z hz
            unfold ext
            rw [dif_pos hz]
            simp [δ, Subtype.ext_iff]
          have vne : v ≠ u := by
            intro e
            have := congrFun e y
            rw [hu, Function.update_self] at this
            have h' : v y = true := h.1
            rw [h'] at this
            exact Bool.noConfusion this
          have uw : Function.update w y false = Function.update u x0 true := huw
          have inner : ∀ z, Compat D z c → (∀ t, z t = true → At D t false c →
              Function.update z t false = u → True) → ext D (diff D lam δ) z c =
              ∑ t, if z t = true ∧ At D t false c ∧ Function.update z t false = u then
                lam u t c else 0 := by
            intro z hz _
            rw [ext_diff D lam δ hz]
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases ht : z t = true ∧ At D t false c
            · rw [if_pos ht, extδ _ (compat_update D hz ht.2)]
              by_cases he : Function.update z t false = u
              · simp [he, ht]
              · simp [he]
            · rw [if_neg ht, if_neg (fun h' => ht ⟨h'.1, h'.2.1⟩)]
          have i1 : ext D (diff D lam δ) v c = lam u y c := by
            rw [inner v hv (fun _ _ _ _ => trivial), Finset.sum_eq_single y]
            · rw [if_pos ⟨h.1, h.2, hu.symm⟩]
            · intro t _ ht
              rw [if_neg]
              rintro ⟨-, -, e⟩
              have := congrFun e y
              rw [Function.update_of_ne ht.symm, hu, Function.update_self] at this
              have h' : v y = true := h.1
              rw [h'] at this
              exact Bool.noConfusion this
            · simp
          have i2 : ext D (diff D lam δ) (Function.update u x0 true) c = lam u x0 c := by
            rw [inner _ huwc (fun _ _ _ _ => trivial), Finset.sum_eq_single x0]
            · rw [if_pos]
              refine ⟨by simp, free.1, ?_⟩
              rw [Function.update_idem, Function.update_eq_self_iff]
              exact ux.symm
            · intro t _ ht
              rw [if_neg]
              rintro ⟨-, -, e⟩
              have := congrFun e x0
              rw [Function.update_of_ne ht.symm] at this
              simp [ux] at this
            · simp
          have i3 : ∀ t, t ≠ x0 → t ≠ y → w t = true → At D t false c →
              ext D (diff D lam δ) (Function.update w t false) c = 0 := by
            intro t tx ty _ ha
            rw [inner _ (compat_update D hwc ha) (fun _ _ _ _ => trivial)]
            refine Finset.sum_eq_zero fun s _ => ?_
            rw [if_neg]
            rintro ⟨-, -, e⟩
            have := congrFun e x0
            rw [ux] at this
            by_cases hs : s = x0
            · subst hs
              have e2 := congrFun e t
              rw [Function.update_of_ne tx, Function.update_self, hu,
                Function.update_of_ne ty] at e2
              have : w t = v t := by rw [hw, Function.update_of_ne tx]
              simp_all
            · rw [Function.update_of_ne (Ne.symm hs), Function.update_of_ne tx.symm, hwx] at this
              exact Bool.noConfusion this
          rw [ext_diff D lam _ hwc, ← Finset.add_sum_erase _ _ (Finset.mem_univ x0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hy', Finset.mem_univ y⟩),
            Finset.sum_eq_zero, add_zero] at h1
          · rw [if_pos ⟨hwx, free.1⟩, if_pos ⟨by rw [wy]; exact h.1, h.2⟩, back, uw, i1, i2] at h1
            exact h1
          · intro t ht
            obtain ⟨ty, ht'⟩ := Finset.mem_erase.1 ht
            have tx := (Finset.mem_erase.1 ht').1
            split
            · rename_i hh
              rw [i3 t tx ty hh.1 hh.2, mul_zero]
            · rfl
        field_simp
        linear_combination (ext D f (Function.update u x0 true) c) * sq
      · simp
    rw [Finset.sum_congr rfl each, ← Finset.mul_sum]
    have : ∑ y ∈ Finset.univ.erase x0, (if w y = true ∧ At D y false c then
        lam (Function.update w y false) y c * ext D f (Function.update w y false) c else 0)
        = -(lam v x0 c * f ⟨(v, c), hv⟩) := by linear_combination hz
    rw [this, neg_mul_neg, ← mul_assoc, inv_mul_cancel₀ lne, one_mul]

lemma diff_frozen (f : Gen D → K) (p : Gen D) (hp : ∀ x, ¬ Free D p.1.2 x) :
    diff D lam f p = 0 := by
  classical
  rw [diff_apply]
  refine Finset.sum_eq_zero fun x _ => if_neg fun h => hp x ⟨h.2, ?_⟩
  have := p.2 x
  rw [h.1] at this
  exact this

lemma diff_supp (g : Gen D → K) (hg0 : ∀ q : Gen D, (∀ x, ¬ Free D q.1.2 x) → g q = 0) (p : Gen D)
    (hp : ∀ x, ¬ Free D p.1.2 x) : diff D lam g p = 0 := diff_frozen D lam g p hp

lemma homology (hg : Good D lam) :
    ∃ e : (LinearMap.ker (diff D lam) ⧸
          (LinearMap.range (diff D lam)).comap (LinearMap.ker (diff D lam)).subtype)
        ≃ₗ[K] (Frozen D → K),
      ∀ (z : LinearMap.ker (diff D lam)) (p : Frozen D),
        e (Submodule.Quotient.mk z) p = (z : Gen D → K) p.1 := by
  classical
  let r : LinearMap.ker (diff D lam) →ₗ[K] (Frozen D → K) :=
    (LinearMap.funLeft K K (Subtype.val : Frozen D → Gen D)) ∘ₗ (LinearMap.ker (diff D lam)).subtype
  have rsurj : Function.Surjective r := by
    intro g
    let f : Gen D → K := fun p =>
      if h : ∀ x, p.1.2 (D x 0) ≠ p.1.2 (D x 2) ∧ p.1.2 (D x 1) ≠ p.1.2 (D x 3)
      then g ⟨p, h⟩ else 0
    have hf : diff D lam f = 0 := by
      funext p
      rw [diff_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      split
      · rename_i h
        have free : Free D p.1.2 x := by
          refine ⟨h.2, ?_⟩
          have := p.2 x
          rw [h.1] at this
          exact this
        unfold ext
        split
        · rename_i hc
          simp only [f]
          rw [dif_neg, mul_zero]
          intro hz
          exact (frozen_iff D ⟨(Function.update p.1.1 x false, p.1.2), hc⟩).1 hz x free
        · rw [mul_zero]
      · rfl
    refine ⟨⟨f, hf⟩, funext fun p => ?_⟩
    show f p.1 = g p
    simp only [f]
    rw [dif_pos p.2]
  have rker : LinearMap.ker r
      = (LinearMap.range (diff D lam)).comap (LinearMap.ker (diff D lam)).subtype := by
    ext ⟨z, hz⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_range]
    rw [LinearMap.mem_ker] at hz
    constructor
    · intro h
      refine ⟨hom D lam z, funext fun p => ?_⟩
      by_cases hp : pivot D p.1.2 = none
      · have fr := pivot_none D hp
        rw [diff_frozen D lam _ p fr]
        exact (congrFun h ⟨p, (frozen_iff D p).2 fr⟩).symm
      · exact homotopy D lam hg z hz p hp
    · rintro ⟨g, rfl⟩
      funext p
      exact diff_frozen D lam g p.1 ((frozen_iff D p.1).1 p.2)
  refine ⟨(Submodule.quotEquivOfEq _ _ rker.symm).trans (r.quotKerEquivOfSurjective rsurj), ?_⟩
  intro z p
  rfl

end homology

lemma frozen_card (par : E → Bool)
    (hpar : ∀ x, par (D x 2) = !par (D x 0) ∧ par (D x 3) = !par (D x 1)) :
    Nat.card (Frozen D) = 2 ^ Nat.card (Quot (Strand D)) := by
  classical
  let O := {o : E → Bool // ∀ a b, Strand D a b → o a = o b}
  have e1 : O ≃ (Quot (Strand D) → Bool) :=
    { toFun := fun o => Quot.lift o.1 o.2
      invFun := fun g => ⟨fun e => g (Quot.mk _ e), fun a b h => by
        show g _ = g _
        rw [Quot.sound h]⟩
      left_inv := fun o => Subtype.ext rfl
      right_inv := fun g => funext fun q => Quot.inductionOn q fun _ => rfl }
  have key : ∀ a b p q : Bool, q = !p → (xor a p = xor b q ↔ a ≠ b) := by decide
  have flip : ∀ (o : E → Bool), (∀ a b, Strand D a b → o a = o b) → ∀ x,
      xor (o (D x 0)) (par (D x 0)) ≠ xor (o (D x 2)) (par (D x 2)) ∧
      xor (o (D x 1)) (par (D x 1)) ≠ xor (o (D x 3)) (par (D x 3)) := by
    intro o ho x
    rw [← ho _ _ ⟨x, Or.inl ⟨rfl, rfl⟩⟩, ← ho _ _ ⟨x, Or.inr ⟨rfl, rfl⟩⟩,
      (hpar x).1, (hpar x).2]
    constructor
    · cases o (D x 0) <;> cases par (D x 0) <;> decide
    · cases o (D x 1) <;> cases par (D x 1) <;> decide
  let res : (E → Bool) → X → Bool := fun c x => !(c (D x 0) == c (D x 1))
  have comp : ∀ c : E → Bool, (∀ x, c (D x 0) ≠ c (D x 2) ∧ c (D x 1) ≠ c (D x 3)) →
      Compat D (res c) c := by
    intro c hc x
    have l : ∀ a b d f : Bool, a ≠ d ∧ b ≠ f →
        if (!(a == b)) = true then b = d ∧ f = a else a = b ∧ d = f := by decide
    exact l _ _ _ _ (hc x)
  have uniq : ∀ p : Frozen D, p.1.1.1 = res p.1.1.2 := by
    intro p
    funext x
    have h1 := p.1.2 x
    have h2 := p.2 x
    revert h1 h2
    simp only [res]
    generalize p.1.1.2 (D x 0) = a
    generalize p.1.1.2 (D x 1) = b
    generalize p.1.1.2 (D x 2) = d
    generalize p.1.1.2 (D x 3) = f
    cases p.1.1.1 x <;> revert a b d f <;> decide
  have e2 : Frozen D ≃ O :=
    { toFun := fun p => ⟨fun e => xor (p.1.1.2 e) (par e), by
        rintro a b ⟨x, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
        · exact (key _ _ _ _ (hpar x).1).2 (p.2 x).1
        · exact (key _ _ _ _ (hpar x).2).2 (p.2 x).2⟩
      invFun := fun o =>
        ⟨⟨(res (fun e => xor (o.1 e) (par e)), fun e => xor (o.1 e) (par e)),
          comp (fun e => xor (o.1 e) (par e)) (flip o.1 o.2)⟩, flip o.1 o.2⟩
      left_inv := fun p => by
        have h : (fun e => xor (xor (p.1.1.2 e) (par e)) (par e)) = p.1.1.2 := by
          funext e; simp [Bool.xor_assoc]
        refine Subtype.ext (Subtype.ext (Prod.ext ?_ h))
        exact (congrArg res h).trans (uniq p).symm
      right_inv := fun o => Subtype.ext (funext fun e => by simp [Bool.xor_assoc]) }
  rw [Nat.card_congr (e2.trans e1), Nat.card_fun]
  simp

end Sol307616

theorem OMA.solution : type_of% @OMA.S_mo_307616.main := by
  intro K _ E X _ _ _ _ D
  refine ⟨Sol307616.exists_good D, fun lam hg => ?_⟩
  obtain ⟨e, he⟩ := Sol307616.homology D lam hg
  refine ⟨⟨e, he⟩, fun par hpar => ?_⟩
  classical
  rw [e.finrank_eq, Module.finrank_pi, ← Nat.card_eq_fintype_card,
    Sol307616.frozen_card D par hpar]
