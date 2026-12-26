import OMAStatements.S_mo_479934

/-! ## The geometric-series finite difference -/

namespace Exponent479
open OMA.S_mo_479934 Finset Filter
open scoped Classical
noncomputable section

variable {A : Type} [AddCommGroup A] {h : A →+ ℤ} {v : A → A} {s : Finset A} {w : List A}

def Positive (h : A →+ ℤ) (w : List A) := ∀ a ∈ w, 0 < h a

def Above (h : A →+ ℤ) (f : A → ℤ) := ∀ x, h x < 0 → f x = 0

def tr (u : A) (f : A → ℤ) : A → ℤ := fun x => f (x-u)

def diff (u : A) (f : A → ℤ) := f - tr u f

lemma taking {α : Type} {g : α → ℤ} (nz : ∑ᶠ a, g a ≠ 0) : ∃ a, g a ≠ 0 := by
  by_contra! z
  exact nz (finsum_eq_zero_of_forall_eq_zero z)

lemma pos_cons {u : A} : Positive h (u::w) ↔ 0 < h u ∧ Positive h w := by
  simp [Positive]

lemma pos_head {u : A} (hu : 0 < h u) (hw : Positive h w) : Positive h (u::w) :=
  pos_cons.mpr ⟨hu,hw⟩

lemma above (hw : Positive h w) : Above h (part w) := by
  induction w with
  | nil => intro x hx; rw [part,if_neg (by intro e; rw [e,map_zero] at hx; omega)]
  | cons u w ih =>
    obtain ⟨hu,hw⟩ := pos_cons.mp hw
    intro x hx
    rw [part]
    apply finsum_eq_zero_of_forall_eq_zero
    intro j
    apply ih hw
    rw [map_sub,map_nsmul,nsmul_eq_mul]
    have := mul_nonneg (Int.natCast_nonneg j) hu.le
    omega

lemma diff_above {u : A} {f : A → ℤ} (hu : 0 < h u) (hf : Above h f) :
    Above h (diff u f) := by
  intro x hx
  change f x - f (x-u) = 0
  rw [hf _ hx,hf _ (by rw [map_sub]; omega),sub_zero]

lemma diff_cancel {u : A} {f g : A → ℤ} (hu : 0 < h u)
    (hf : Above h f) (hg : Above h g) (e : diff u f = diff u g) : f = g := by
  funext x
  induction hx : (h x).toNat using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases neg : h x < 0
    · rw [hf _ neg,hg _ neg]
    have step : f (x-u) = g (x-u) := by
      by_cases small : h (x-u) < 0
      · rw [hf _ small,hg _ small]
      rw [map_sub] at small
      exact ih _ (by rw [map_sub]; omega) _ rfl
    have eq : f x - f (x-u) = g x - g (x-u) := congrFun e x
    omega

lemma diff_comm (u v : A) (f : A → ℤ) : diff u (diff v f) = diff v (diff u f) := by
  funext x
  simp only [diff,tr,Pi.sub_apply]
  rw [sub_right_comm x]
  ring

lemma diff_cons {u : A} (hu : 0 < h u) (hw : Positive h w) :
    diff u (part (u::w)) = part w := by
  funext x
  let n := (h x).toNat
  let g := fun j : ℕ => part w (x-j • u)
  have van (j : ℕ) (hj : n < j) : g j = 0 := by
    apply above hw
    rw [map_sub,map_nsmul,nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left (show 1 ≤ h u by omega) (Int.natCast_nonneg j)
    unfold n at hj
    omega
  have front : part (u::w) x = ∑ j ∈ range (n+1), g j := by
    rw [part]
    exact finsum_eq_sum_of_support_subset g (by
      intro j hj
      exact mem_range.mpr (by by_contra! he; exact hj (van _ (by omega))))
  have back : part (u::w) (x-u) = ∑ j ∈ range n, g (j+1) := by
    rw [part]
    have eq : (fun j : ℕ => part w (x-u-j • u)) = fun j => g (j+1) := by
      funext j
      simp only [g,add_smul,one_smul,← sub_add_eq_sub_sub]
      rw [add_comm u]
    rw [eq]
    exact finsum_eq_sum_of_support_subset _ (by
      intro j hj
      exact mem_range.mpr (by by_contra! he; exact hj (van _ (by omega))))
  change part (u::w) x - part (u::w) (x-u) = part w x
  rw [front,back,sum_range_succ',add_sub_cancel_left]
  simp [g]

lemma perm (hw : Positive h w) {l : List A} (e : w.Perm l) : part w = part l := by
  induction e with
  | nil => rfl
  | cons u e ih =>
    funext x
    rw [part,part,ih (pos_cons.mp hw).2]
  | swap u v w =>
    obtain ⟨hv,hu,hw⟩ := (show 0 < h v ∧ 0 < h u ∧ Positive h w by simpa only [pos_cons] using hw)
    have p := pos_head hv (pos_head hu hw)
    have q := pos_head hu (pos_head hv hw)
    apply diff_cancel hv (above p) (above q)
    apply diff_cancel hu (diff_above hv (above p)) (diff_above hv (above q))
    rw [diff_cons hv (pos_head hu hw),diff_cons hu hw,diff_comm,
      diff_cons hu (pos_head hv hw),diff_cons hv hw]
  | trans e _ ih ih' =>
    exact (ih hw).trans (ih' fun u hu => hw u (e.mem_iff.mpr hu))

end
end Exponent479

/-! ## Unique coordinates and the support of a partition function -/

namespace Exponent479
open OMA.S_mo_479934 Finset Filter
open scoped Classical
noncomputable section

variable {A : Type} [AddCommGroup A] {h : A →+ ℤ} {v : A → A} {s : Finset A} {w : List A}

variable {i : A} {t u : A → ℕ}

lemma point_reset (hi : i ∈ s) (t : A → ℕ) (m : ℕ) :
    point s v (Function.update t i m) =
      (∑ j ∈ s.erase i, t j • v j) + m • v i := by
  unfold point
  rw [← sum_erase_add _ _ hi,Function.update_self]
  exact congrArg (· + m • v i) (sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (mem_erase.mp hj).1])

lemma point_plus (hi : i ∈ s) (t : A → ℕ) (m : ℕ) :
    point s v (Function.update t i (t i + m)) = point s v t + m • v i := by
  rw [point_reset hi,point,← sum_erase_add s _ hi,add_smul,add_assoc]

lemma point_unique (free : FreeRays s v) (eq : point s v t = point s v u) :
    ∀ i ∈ s, t i = u i := by
  have h : (∑ i ∈ s, ((t i : ℤ) - (u i : ℤ)) • v i) = 0 := by
    simp [sub_smul,sum_sub_distrib]
    exact sub_eq_zero.mpr eq
  intro j hj
  exact_mod_cast sub_eq_zero.mp (free _ h j hj)

lemma reaches (hw : ∀ i ∈ w, i ∈ s) {x : A} (nz : part (w.map v) x ≠ 0) :
    ∃ t : A → ℕ, x = point s v t := by
  induction w generalizing x with
  | nil =>
    have : x = 0 := by simpa [part] using nz
    exact ⟨0,by simp [point,this]⟩
  | cons i w ih =>
    rw [List.map_cons,part] at nz
    obtain ⟨j,hj⟩ := taking nz
    obtain ⟨u,hu⟩ := ih (fun b hb => hw b (by simp [hb])) hj
    refine ⟨Function.update u i (u i + j),?_⟩
    rw [point_plus (hw i (by simp)),← hu,sub_add_cancel]

lemma no_previous (hw : ∀ j ∈ w, j ∈ s) (free : FreeRays s v)
    (hi : i ∈ s) (ht : t i = 0) :
    part (w.map v) (point s v t - v i) = 0 := by
  by_contra nz
  obtain ⟨u,hu⟩ := reaches hw nz
  have e : point s v (Function.update u i (u i + 1)) = point s v t := by
    rw [point_plus hi,one_smul,← hu,sub_add_cancel]
  have g := point_unique free e i hi
  rw [Function.update_self,ht] at g
  omega

def factors (s : Finset A) (w : List A) (t : A → ℕ) :=
  ∏ i ∈ s, (Nat.multichoose (w.count i) (t i) : ℤ)

omit [AddCommGroup A] in
lemma factors_cons (hi : i ∈ s) :
    factors s (i::w) t = (∏ j ∈ s.erase i, (Nat.multichoose (w.count j) (t j) : ℤ)) *
      (Nat.multichoose (w.count i + 1) (t i) : ℤ) := by
  rw [factors,← prod_erase_mul _ _ hi,List.count_cons_self]
  refine congrArg (· * _) (prod_congr rfl fun j hj => ?_)
  rw [List.count_cons_of_ne (mem_erase.mp hj).1.symm]

omit [AddCommGroup A] in
lemma factors_prev (hi : i ∈ s) (t : A → ℕ) (m : ℕ) :
    factors s (i::w) (Function.update t i m) =
      (∏ j ∈ s.erase i, (Nat.multichoose (w.count j) (t j) : ℤ)) *
      (Nat.multichoose (w.count i + 1) m : ℤ) := by
  rw [factors_cons hi,Function.update_self]
  refine congrArg (· * _) (prod_congr rfl fun j hj => ?_)
  rw [Function.update_of_ne (mem_erase.mp hj).1]

end
end Exponent479

/-! ## A binomial product for independent rays -/

namespace Exponent479
open OMA.S_mo_479934 Finset Filter
open scoped Classical
noncomputable section

variable {A : Type} [AddCommGroup A] {h : A →+ ℤ} {v : A → A} {s : Finset A} {w : List A}

lemma positive_map (hw : ∀ i ∈ w, i ∈ s) (hv : ∀ i ∈ s, 0 < h (v i)) :
    Positive h (w.map v) := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  exact hv i (hw _ hi)

lemma empty_factor (free : FreeRays s v) (t : A → ℕ) :
    part [] (point s v t) = factors s [] t := by
  rw [part,factors]
  split
  next eq =>
    have e : point s v t = point s v 0 := by simpa [point] using eq
    symm
    apply prod_eq_one
    intro j hj
    simp [point_unique free e j hj]
  next ne =>
    have hl : ∃ i ∈ s, t i ≠ 0 := by
      by_contra! z
      exact ne (sum_eq_zero fun i hi => by rw [z i hi,zero_smul])
    obtain ⟨i,hi,ht⟩ := hl
    symm
    apply prod_eq_zero hi
    cases eq : t i with
    | zero => contradiction
    | succ j => simp

lemma evaluate (hw : ∀ i ∈ w, i ∈ s) (hv : ∀ i ∈ s, 0 < h (v i))
    (free : FreeRays s v) (t : A → ℕ) :
    part (w.map v) (point s v t) = factors s w t := by
  induction w generalizing t with
  | nil => exact empty_factor free t
  | cons i w ih =>
    have hi := hw i (by simp)
    have sub : ∀ j ∈ w, j ∈ s := fun j hj => hw j (by simp [hj])
    have step := diff_cons (hv _ hi) (positive_map sub hv)
    rw [List.map_cons]
    induction ht : t i generalizing t with
    | zero =>
      have eq := congrFun step (point s v t)
      change part (v i :: w.map v) _ - part (v i :: w.map v) _ = _ at eq
      have below := no_previous hw free hi ht
      rw [List.map_cons] at below
      rw [below,sub_zero,ih sub] at eq
      rw [eq,factors_cons hi,factors,← prod_erase_mul s _ hi,ht]
      simp
    | succ m prev =>
      let u := Function.update t i m
      have pu : point s v t - v i = point s v u := by
        unfold u
        rw [point_reset hi,point,← sum_erase_add s _ hi,ht,add_smul,one_smul,
          ← add_assoc,add_sub_cancel_right]
      have eq := congrFun step (point s v t)
      change part (v i :: w.map v) _ - part (v i :: w.map v) _ = _ at eq
      rw [pu,prev u (by simp [u]),ih sub] at eq
      rw [sub_eq_iff_eq_add.mp eq,factors_cons (t := t) hi]
      unfold u
      rw [factors_prev hi,factors,← prod_erase_mul s _ hi,ht,Nat.multichoose_succ_succ,
        Nat.cast_add,mul_add]

end
end Exponent479

/-! ## Translations, differences and scaling a ray -/

namespace Exponent479
open OMA.S_mo_479934 Finset Filter
open scoped Classical
noncomputable section

variable {A : Type} [AddCommGroup A] {h : A →+ ℤ} {v : A → A} {s : Finset A} {w : List A}

variable {f : A → ℤ} {d : ℕ}

def solved (h : A →+ ℤ) (d : ℕ) := Submodule.span ℤ {f | Chart h d f}

lemma chart_tr (a : A) (hf : Chart h d f) : Chart h d (tr a f) := by
  obtain ⟨s,v,w,b,free,pos,eq,len,eval,reach⟩ := hf
  refine ⟨s,v,w,a+b,free,pos,eq,len,?_,?_⟩
  · intro t
    rw [tr,add_assoc,add_sub_cancel_left,eval]
  · intro x hx
    obtain ⟨t,ht⟩ := reach (x-a) hx
    exact ⟨t,by rw [add_assoc,← ht,add_sub_cancel]⟩

lemma shift (a : A) (hf : f ∈ solved h d) : tr a f ∈ solved h d := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (chart_tr a hx)
  | zero => exact (solved h d).zero_mem
  | add f g _ _ h1 h2 => exact (solved h d).add_mem h1 h2
  | smul c f _ hh => exact (solved h d).smul_mem c hh

def differences (h : A →+ ℤ) (d : ℕ) (f : A → ℤ) : AddSubgroup A where
  carrier := {u | diff u f ∈ solved h d}
  zero_mem' := by
    change diff 0 f ∈ solved h d
    have e : diff 0 f = 0 := by ext; simp [diff,tr]
    rw [e]; exact (solved h d).zero_mem
  add_mem' := by
    intro a b ha hb
    change diff (a+b) f ∈ solved h d
    have e : diff (a+b) f = diff a f + tr a (diff b f) := by
      ext; simp only [diff,tr,Pi.sub_apply,Pi.add_apply,sub_add_eq_sub_sub]; ring
    rw [e]
    exact (solved h d).add_mem ha (shift a hb)
  neg_mem' := by
    intro a ha
    change diff (-a) f ∈ solved h d
    have e : diff (-a) f = -tr (-a) (diff a f) := by
      ext; simp [diff,tr]
    rw [e]
    exact (solved h d).neg_mem (shift _ ha)

lemma pos_multiple {a : A} {m : ℕ} (ha : 0 < h a) (hm : 0 < m) :
    0 < h (m • a) := by
  rw [map_nsmul,nsmul_eq_mul]
  exact mul_pos (by omega) ha

lemma scale (a : A) (m : ℕ) (hm : 0 < m) (ha : 0 < h a) (hw : Positive h w) :
    part (a::w) = ∑ j ∈ range m, tr (j • a) (part ((m • a)::w)) := by
  let g := part ((m • a)::w)
  have pos := above (pos_head (pos_multiple ha hm) hw)
  apply diff_cancel ha (above (pos_head ha hw))
  · intro x hx
    rw [Finset.sum_apply]
    refine sum_eq_zero fun j _ => pos _ ?_
    rw [map_sub,map_nsmul,nsmul_eq_mul]
    have := mul_nonneg (Int.natCast_nonneg j) ha.le
    omega
  · rw [diff_cons ha hw,← diff_cons (pos_multiple ha hm) hw]
    funext x
    change g x - g (x - m • a) =
      (∑ j ∈ range m, tr (j • a) g) x - (∑ j ∈ range m, tr (j • a) g) (x-a)
    rw [Finset.sum_apply,Finset.sum_apply,← sum_sub_distrib]
    have telescopes (r : ℕ) :
        (∑ j ∈ range r, (g (x-j • a) - g (x-a-j • a))) = g x - g (x-r • a) := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [sum_range_succ,ih,add_smul,one_smul,sub_add_eq_sub_sub,sub_right_comm x a]
        ring
    exact (telescopes m).symm

lemma scale_back {a : A} {m : ℕ} (hm : 0 < m) (ha : 0 < h a) (hw : Positive h w)
    (ok : part ((m • a)::w) ∈ solved h d) : part (a::w) ∈ solved h d := by
  rw [scale a m hm ha hw]
  exact Submodule.sum_mem _ (fun _ _ => shift _ ok)

end
end Exponent479

/-! ## Eliminating a dependent column without dividing coefficients -/

namespace Exponent479
open OMA.S_mo_479934 Finset Filter
open scoped Classical
noncomputable section

variable {A : Type} [AddCommGroup A] {h : A →+ ℤ} {v : A → A} {s : Finset A} {w : List A}

variable {d : ℕ}

lemma app_pos {l : List A} (hw : Positive h w) (hl : Positive h l) : Positive h (w ++ l) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (hw i) (hl i)

lemma rescale {u : A → A} (hw : ∀ i ∈ w, i ∈ s) (hp : ∀ i ∈ s, 0 < h (v i))
    (hq : ∀ i ∈ s, 0 < h (u i)) (e : ∀ i, ∃ m : ℕ, 0 < m ∧ u i = m • v i)
    (l : List A) (hl : Positive h l) (ok : part (w.map u ++ l) ∈ solved h d) :
    part (w.map v ++ l) ∈ solved h d := by
  induction w generalizing l with
  | nil => exact ok
  | cons i w ih =>
    have hi := hw i (by simp)
    have sub : ∀ j ∈ w, j ∈ s := fun j hj => hw j (by simp [hj])
    have input : part (w.map u ++ u i :: l) ∈ solved h d := by
      rw [perm (app_pos (positive_map sub hq) (pos_head (hq _ hi) hl)) List.perm_middle]
      exact ok
    have out := ih sub _ (pos_head (hq _ hi) hl) input
    rw [perm (app_pos (positive_map sub hp) (pos_head (hq _ hi) hl)) List.perm_middle] at out
    obtain ⟨m,hm,em⟩ := e i
    rw [em] at out
    exact scale_back hm (hp _ hi) (app_pos (positive_map sub hp) hl) out

def Done (h : A →+ ℤ) (s : Finset A) (v : A → A) :=
  ∀ l : List A, (∀ i ∈ l, i ∈ s) → part (l.map v) ∈ solved h l.length

lemma pivot {p : A} (hp : p ∈ s) (pos : ∀ i ∈ s, 0 < h (v i))
    (dep : ∀ T : AddSubgroup A, (∀ i ∈ s.erase p, v i ∈ T) → v p ∈ T)
    (smaller : ∀ t ⊂ s, Done h t v) : Done h s v := by
  intro w hw
  induction e : (w.filter (· != p)).length using Nat.strong_induction_on generalizing w with
  | h m ih =>
    by_cases all : ∀ j ∈ s, j ∈ w
    · let f := part (v p :: w.map v)
      have step : v p ∈ differences h w.length f := by
        apply dep
        intro i hi
        obtain ⟨ne,mem⟩ := mem_erase.mp hi
        have hw' : ∀ j ∈ w.erase i, j ∈ s := fun j hj => hw _ (List.erase_subset hj)
        have eq := List.perm_cons_erase (all i mem)
        have less : ((p :: w.erase i).filter (· != p)).length < m := by
          have count := (eq.filter (· != p)).length_eq
          simp [ne] at count ⊢
          omega
        have sub : ∀ j ∈ p :: w.erase i, j ∈ s := by
          intro j hj
          rcases List.mem_cons.mp hj with rfl|h'
          · exact hp
          · exact hw' _ h'
        have inner := ih _ less _ sub rfl
        have len : (p :: w.erase i).length = w.length := by
          rw [eq.length_eq]; simp
        rw [len,List.map_cons] at inner
        change diff (v i) (part (v p :: w.map v)) ∈ solved h w.length
        have arrange : (v p :: w.map v).Perm (v i :: v p :: (w.erase i).map v) :=
          ((eq.map v).cons (v p)).trans (List.Perm.swap _ _ _)
        rw [perm (pos_head (pos _ hp) (positive_map hw pos)) arrange,
          diff_cons (pos _ mem) (pos_head (pos _ hp) (positive_map hw' pos))]
        exact inner
      change diff (v p) (part (v p :: w.map v)) ∈ solved h w.length at step
      rwa [diff_cons (pos _ hp) (positive_map hw pos)] at step
    · push Not at all
      obtain ⟨i,hi,missing⟩ := all
      refine smaller _ (erase_ssubset hi) w ?_
      intro j hj
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,hw _ hj⟩

lemma dependent (fail : ¬ FreeRays s v) : ∃ (p : A) (m : ℕ),
    p ∈ s ∧ 0 < m ∧ ∀ T : AddSubgroup A, (∀ i ∈ s.erase p, v i ∈ T) → m • v p ∈ T := by
  unfold FreeRays at fail
  push Not at fail
  obtain ⟨c,rel,p,hp,nonzero⟩ := fail
  refine ⟨p,(c p).natAbs,hp,Int.natAbs_pos.mpr nonzero,?_⟩
  intro T ht
  have sum : (∑ i ∈ s.erase p, c i • v i) ∈ T :=
    T.sum_mem fun i hi => T.zsmul_mem (ht i hi) _
  rw [← sum_erase_add _ _ hp,add_comm] at rel
  have t : c p • v p ∈ T := by rw [eq_neg_of_add_eq_zero_left rel]; exact T.neg_mem sum
  rcases Int.natAbs_eq (c p) with e|e
  · rw [e] at t
    simpa only [natCast_zsmul] using t
  · rw [e] at t
    simpa only [natCast_zsmul,neg_smul,neg_neg] using T.neg_mem t

end
end Exponent479

/-! ## A fixed finite expansion on independent cones -/

namespace Exponent479
open OMA.S_mo_479934 Finset Filter
open scoped Classical
noncomputable section

variable {A : Type} [AddCommGroup A] {h : A →+ ℤ} {v : A → A} {s : Finset A} {w : List A}

lemma done (s : Finset A) (h : A →+ ℤ) (v : A → A) (hp : ∀ i ∈ s, 0 < h (v i)) :
    Done h s v := by
  induction s using Finset.strongInductionOn generalizing v with
  | _ s ih =>
    by_cases free : FreeRays s v
    · intro w hw
      by_cases eq : w.toFinset = s
      · apply Submodule.subset_span
        refine ⟨s,v,w,0,free,hp,eq.symm,rfl,?_,?_⟩
        · intro t
          rw [zero_add]; exact evaluate hw hp free t
        · intro x nz
          obtain ⟨t,he⟩ := reaches hw nz
          exact ⟨t,by rw [zero_add,he]⟩
      · have hs : w.toFinset ⊂ s :=
          Finset.ssubset_iff_subset_ne.mpr ⟨fun i h => hw _ (List.mem_toFinset.mp h),eq⟩
        exact ih _ hs v (fun i h => hp _ (hs.1 h)) w (fun i hi => List.mem_toFinset.mpr hi)
    obtain ⟨p,m,mem,pos,lin⟩ := dependent free
    let u := Function.update v p (m • v p)
    have scaled : ∀ i, ∃ t : ℕ, 0 < t ∧ u i = t • v i := by
      intro i
      by_cases e : i = p
      · subst i; exact ⟨m,pos,Function.update_self _ _ _⟩
      · exact ⟨1,by decide,by simp [u,e]⟩
    have positive : ∀ i ∈ s, 0 < h (u i) := by
      intro i hi
      obtain ⟨t,ht,e⟩ := scaled i
      rw [e]; exact pos_multiple (hp i hi) ht
    have dep : ∀ T : AddSubgroup A, (∀ i ∈ s.erase p, u i ∈ T) → u p ∈ T := by
      intro T sub
      rw [show u p = m • v p from Function.update_self _ _ _]
      apply lin
      intro i hi
      simpa [u,(mem_erase.mp hi).1] using sub i hi
    have normal : Done h s u :=
      pivot mem positive dep fun t ht => ih t ht u (fun i hi => positive _ (ht.1 hi))
    intro w hw
    have result := rescale hw hp positive scaled [] (by simp [Positive])
      (show part (w.map u ++ []) ∈ solved h w.length from by simpa using normal w hw)
    simpa using result

lemma finite_expansion (hw : Positive h w) :
    ∃ c : (A → ℤ) →₀ ℤ, (∀ f ∈ c.support, Chart h w.length f) ∧
      ∀ x, part w x = ∑ f ∈ c.support, c f * f x := by
  have mem := done w.toFinset h id
    (fun i hi => hw _ (List.mem_toFinset.mp hi)) w (fun i hi => List.mem_toFinset.mpr hi)
  rw [List.map_id] at mem
  have good : part w ∈ Submodule.span ℤ (id '' {f | Chart h w.length f}) := by
    rw [Set.image_id]; exact mem
  obtain ⟨c,hc,eq⟩ := (Finsupp.mem_span_image_iff_linearCombination ℤ).mp good
  refine ⟨c,fun f hf => (Finsupp.mem_supported ℤ _).mp hc hf,?_⟩
  intro x
  have hx := congrFun eq.symm x
  simpa [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply] using hx

end
end Exponent479

/-! ## Removing the independent simple-root variables -/

namespace Exponent479
open OMA.S_mo_479934 Finset Filter
open scoped Classical
noncomputable section

variable {A : Type} [AddCommGroup A] {h : A →+ ℤ} {v : A → A} {s : Finset A} {w : List A}

variable {I W D : Type} [Fintype I] [Fintype W] [AddCommGroup D]
  {p : List I} {r : List (Weight I)} {ε : W → ℤ}

lemma ht_sub (b c : Weight I) : height (b-c) = height b - height c := by
  simp [height,sum_sub_distrib]

lemma ht_mul (t : ℕ) (b : Weight I) : height (t • b) = (t:ℤ) * height b := by
  simp [height,mul_sum]

lemma ht_simple (i : I) : height (simple i) = 1 := by simp [height,simple]

def Fits (p : List I) (b : Weight I) (d : ℤ) :=
  (∀ i, 0 ≤ b i) ∧ (∀ i ∉ p, b i = 0) ∧ d = height b

lemma fits_cons {i : I} (hi : i ∉ p) (b : Weight I) (d : ℤ) (t : ℕ) :
    Fits p (b - t • simple i) (d-t) ↔ Fits (i::p) b d ∧ b i = t := by
  unfold Fits
  rw [ht_sub,ht_mul,ht_simple,mul_one,sub_left_inj]
  constructor
  · rintro ⟨pos,z,ht⟩
    have e := z i hi
    simp [simple,nsmul_eq_mul] at e
    have eq := sub_eq_zero.mp e
    refine ⟨⟨?_,?_,ht⟩,eq⟩
    · intro j
      by_cases ji : j = i
      · rw [ji,eq]; omega
      · simpa [simple,ji] using pos j
    · intro j hj
      simp only [List.mem_cons,not_or] at hj
      simpa [simple,hj.1] using z _ hj.2
  · rintro ⟨⟨pos,z,ht⟩,eq⟩
    refine ⟨?_,?_,ht⟩
    · intro j
      by_cases ji : j = i
      · simp [ji,simple,eq,nsmul_eq_mul]
      · simpa [simple,ji] using pos j
    · intro j hj
      by_cases ji : j = i
      · simp [ji,simple,eq,nsmul_eq_mul]
      · simpa [simple,ji] using z j (by simp [ji,hj])

omit [Fintype I] in
lemma pair_sub (b c : Weight I) (d : ℤ) (t : ℕ) :
    (b,d) - t • (c,(1:ℤ)) = (b - t • c,d-t) := by ext <;> simp [nsmul_eq_mul]

lemma simple_case (hp : p.Nodup) (b : Weight I) (d : ℤ) :
    part (columns p [] (1 : ℤ)) (b,d) = if Fits p b d then 1 else 0 := by
  induction p generalizing b d with
  | nil =>
    have e : Fits [] b d ↔ (b,d) = 0 := by
      constructor
      · rintro ⟨h,z,rfl⟩
        have eq : b = 0 := funext fun i => z i (by simp)
        simp [eq,height]
      · intro eq
        have f : b = 0 := congrArg Prod.fst eq
        have g : d = 0 := congrArg Prod.snd eq
        simp [Fits,f,g,height]
    by_cases z : (b,d) = 0 <;> simp only [columns,List.map_nil,List.nil_append,part,e,z,if_pos]
  | cons i p ih =>
    obtain ⟨hi,hp⟩ := List.nodup_cons.mp hp
    change part ((simple i,(1:ℤ))::columns p [] 1) _ = _
    rw [part]
    simp_rw [pair_sub,ih hp,fits_cons hi]
    by_cases e : Fits (i::p) b d
    · rw [finsum_eq_single _ (b i).toNat]
      · rw [if_pos ⟨e,(Int.toNat_of_nonneg (e.1 i)).symm⟩,if_pos e]
      · intro x hx
        exact if_neg fun he => hx (by omega)
    · rw [if_neg e]
      exact finsum_eq_zero_of_forall_eq_zero fun t => if_neg fun h => e h.1

end
end Exponent479

/-! ## An expanding band of exact agreement at the upper edge -/

namespace Exponent479
open OMA.S_mo_479934 Finset Filter
open scoped Classical
noncomputable section

variable {A : Type} [AddCommGroup A] {h : A →+ ℤ} {v : A → A} {s : Finset A} {w : List A}

variable {I W D : Type} [Fintype I] [Fintype W] [AddCommGroup D]
  {p : List I} {r : List (Weight I)} {ε : W → ℤ}

lemma top_band (hr : Roots p r) (b : Weight I) (j : ℤ) (small : ∀ i, j ≤ b i) :
    part (columns p r (1 : ℤ)) (b,height b - j) =
      part (r.map fun a => height a - 1) j := by
  induction r generalizing b j with
  | nil =>
    rw [simple_case hr.1]
    have iff : Fits p b (height b-j) ↔ j = 0 := by
      constructor
      · intro h; exact sub_eq_self.mp h.2.2
      · rintro rfl
        exact ⟨small,fun i hi => False.elim (hi (hr.2.1 i)),sub_zero _⟩
    rw [List.map_nil,part]
    split
    next h => exact (if_pos (iff.mp h)).symm
    next h => exact (if_neg (mt iff.mpr h)).symm
  | cons a r ih =>
    have coord := (hr.2.2 a (by simp)).2
    have ht : Roots p r := ⟨hr.1,hr.2.1,fun x hx => hr.2.2 _ (by simp [hx])⟩
    change part ((a,(1:ℤ))::columns p r 1) _ = _
    rw [part,List.map_cons,part]
    refine finsum_congr fun m => ?_
    rw [pair_sub]
    have e : height b - j - m = height (b-m • a) - (j - m • (height a - 1)) := by
      rw [ht_sub,ht_mul,nsmul_eq_mul]
      ring
    rw [e]
    apply ih ht
    intro i
    rw [Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul,nsmul_eq_mul]
    have le := mul_le_mul_of_nonneg_left
      (show a i ≤ height a - 1 by have := coord i; omega) (Int.natCast_nonneg m)
    exact sub_le_sub (small i) le

lemma below (hr : Roots p r) (j : ℤ) (neg : j < 0) :
    part (r.map fun a => height a - 1) j = 0 := by
  apply above (h := AddMonoidHom.id ℤ) _ j neg
  intro t ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  exact sub_pos.mpr (hr.2.2 a ha).1

lemma coord_le {b : Weight I} (pos : ∀ i, 0 ≤ b i) (j : I) : b j ≤ height b :=
  single_le_sum (fun i _ => pos i) (mem_univ j)

lemma cutoff (hr : Roots p r) (ε : W → ℤ) (l : Weight I) (δ : W → Weight I)
    (J : Finset W) (e : W → ℤ) (R : ℤ) (pos : ∀ w i, 0 ≤ δ w i)
    (floor : ∀ i, R ≤ l i) (near : ∀ w ∈ J, height (δ w) = e w)
    (far : ∀ w ∉ J, R < height (δ w)) (j : ℤ) (hj : j ≤ R) :
    profile p r ε l δ (1 : ℤ) (height l - j) = edge r ε J e j := by
  have term (w : W) : part (columns p r (1:ℤ)) (l-δ w,height l-j) =
      part (r.map fun a => height a - 1) (j-height (δ w)) := by
    have t := top_band hr (l-δ w) (j - height (δ w)) fun i =>
      sub_le_sub (hj.trans (floor i)) (coord_le (pos w) i)
    rwa [ht_sub,sub_sub_sub_cancel_right] at t
  unfold profile edge
  simp_rw [term]
  refine (sum_subset (subset_univ J) ?_).symm.trans ?_
  · intro w _ hw
    rw [below hr _ (sub_neg.mpr (hj.trans_lt (far w hw))),mul_zero]
  · refine sum_congr rfl fun w hw => ?_
    rw [near w hw]

lemma wall (hr : Roots p r) (ε : W → ℤ) (l : ℕ → Weight I)
    (δ : ℕ → W → Weight I) (J : Finset W) (e : W → ℤ)
    (pos : ∀ n w i, 0 ≤ δ n w i) (h : AtWall l δ J e) (R : ℤ) :
    ∀ᶠ n in atTop, ∀ j ≤ R, profile p r ε (l n) (δ n) (1 : ℤ) (height (l n) - j) =
      edge r ε J e j := by
  have floor : ∀ᶠ n in atTop, ∀ i, R ≤ l n i :=
    eventually_all.mpr fun i => (h.1 i).eventually (eventually_ge_atTop R)
  have near : ∀ᶠ n in atTop, ∀ w ∈ J, height (δ n w) = e w :=
    eventually_all.mpr fun w => eventually_all.mpr fun hw => h.2.1 _ hw
  have far : ∀ᶠ n in atTop, ∀ w ∉ J, R < height (δ n w) :=
    eventually_all.mpr fun w => eventually_all.mpr fun hw =>
      (h.2.2 _ hw).eventually (eventually_gt_atTop R)
  filter_upwards [floor,near,far] with n a b c
  exact cutoff hr ε _ _ _ _ _ (pos n) a b c

end
end Exponent479

/-! ## A uniform exclusion box at the lower edge -/

namespace Exponent479
open OMA.S_mo_479934 Finset Filter
open scoped Classical
noncomputable section

variable {A : Type} [AddCommGroup A] {h : A →+ ℤ} {v : A → A} {s : Finset A} {w : List A}

variable {I W D : Type} [Fintype I] [Fintype W] [AddCommGroup D]
  {p : List I} {r : List (Weight I)} {ε : W → ℤ}

omit [Fintype I] in
lemma box {l : List (Weight I)} {b : Weight I} {d H : ℤ}
    (bound : ∀ a ∈ l, ∀ i, 0 ≤ a i ∧ a i ≤ H)
    (nz : part (l.map fun a => (a,(1 : ℤ))) (b,d) ≠ 0) :
    ∀ i, 0 ≤ b i ∧ b i ≤ d*H := by
  induction l generalizing b d with
  | nil =>
    have eq : (b,d) = 0 := by simpa [part] using nz
    have s : b = 0 := congrArg Prod.fst eq
    have t : d = 0 := congrArg Prod.snd eq
    simp [s,t]
  | cons a l ih =>
    rw [List.map_cons,part] at nz
    obtain ⟨m,hm⟩ := taking nz
    rw [pair_sub] at hm
    intro i
    have prev := ih (fun t ht => bound t (by simp [ht])) hm i
    rw [Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul,sub_mul] at prev
    obtain ⟨lo,hi⟩ := bound a (by simp) i
    have low := mul_nonneg (Int.natCast_nonneg m) lo
    have high := mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg m)
    omega

lemma exclusion (hr : Roots p r) (ε : W → ℤ) (H : ℤ) (big : 1 ≤ H)
    (bound : ∀ a ∈ r, height a ≤ H) (l : Weight I) (δ : W → Weight I)
    (k : ℕ) (far : ∀ w, ∃ i, (l - δ w) i < 0 ∨ (k:ℤ)*H < (l - δ w) i) :
    profile p r ε l δ (1 : ℤ) k = 0 := by
  have all : ∀ a ∈ r ++ p.map simple, ∀ i, 0 ≤ a i ∧ a i ≤ H := by
    intro a ha i
    rcases List.mem_append.mp ha with hr'|hs
    · obtain ⟨x,y⟩ := (hr.2.2 a hr').2 i
      exact ⟨x,y.le.trans (bound _ hr')⟩
    · obtain ⟨j,-,rfl⟩ := List.mem_map.mp hs
      unfold simple
      split <;> omega
  apply sum_eq_zero
  intro w _
  suffices part (columns p r (1:ℤ)) (l-δ w,(k:ℤ)) = 0 by rw [this,mul_zero]
  by_contra ne
  obtain ⟨i,h⟩ := far w
  have e := box all ne i
  omega

lemma escapes (hr : Roots p r) (ε : W → ℤ) (l : ℕ → Weight I)
    (δ : ℕ → W → Weight I) (h : Grows l δ) (k : ℕ) :
    ∀ᶠ n in atTop, profile p r ε (l n) (δ n) (1 : ℤ) k = 0 := by
  obtain ⟨M,hM⟩ := (r.toFinset.finite_toSet.image height).bddAbove
  let H := max 1 M
  have bound (a) (ha : a ∈ r) : height a ≤ H :=
    le_max_of_le_right (hM ⟨a,List.mem_toFinset.mpr ha,rfl⟩)
  have out : ∀ᶠ n in atTop, ∀ w, ∃ i, (l n - δ n w) i < 0 ∨ (k:ℤ)*H < (l n - δ n w) i :=
    eventually_all.mpr (fun w => h w _)
  exact out.mono fun n hn => exclusion hr ε H (le_max_left _ _) bound _ _ _ hn

end
end Exponent479

/-! ## Bulk coefficients and totals over congruence classes -/

namespace Exponent479
open OMA.S_mo_479934 Finset Filter
open scoped Classical
noncomputable section

variable {A : Type} [AddCommGroup A] {h : A →+ ℤ} {v : A → A} {s : Finset A} {w : List A}

variable {I W D : Type} [Fintype I] [Fintype W] [AddCommGroup D]
  {p : List I} {r : List (Weight I)} {ε : W → ℤ}

lemma profiles (hr : Roots p r) (ε : W → ℤ) (u : D) :
    ∃ c : (Weight I × D → ℤ) →₀ ℤ,
      (∀ f ∈ c.support, Chart htTag (r.length + p.length) f) ∧
      ∀ l δ z, profile p r ε l δ u z =
        ∑ w, ε w * ∑ f ∈ c.support, c f * f (l - δ w,z) := by
  have pos : Positive htTag (columns p r u) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    change 0 < height a
    rcases List.mem_append.mp ha with ha|ha
    · exact lt_trans zero_lt_one (hr.2.2 _ ha).1
    · obtain ⟨i,-,rfl⟩ := List.mem_map.mp ha
      rw [ht_simple]; exact zero_lt_one
  obtain ⟨c,hc,eq⟩ := finite_expansion pos
  have len : (columns p r u).length = r.length + p.length := by simp [columns]
  rw [len] at hc
  exact ⟨c,hc,fun l δ z => sum_congr rfl fun w _ => congrArg (ε w * ·) (eq _)⟩

end
end Exponent479

open OMA.S_mo_479934 Exponent479

theorem OMA.solution : type_of% @OMA.S_mo_479934.main := by
  intro I W _ _ p r ε hr
  refine ⟨exclusion hr ε, escapes hr ε, cutoff hr ε, wall hr ε, ?_⟩
  intro D _ u
  exact profiles hr ε u
