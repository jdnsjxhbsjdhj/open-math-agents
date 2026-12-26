import OMAStatements.S_pr_vs_npr
open OMA.S_pr_vs_npr
namespace OMA_Helpers
noncomputable section
open Filter Topology Polynomial

open AlgebraicIndependent Cardinal
lemma samples (N : ℕ) : ∃ f : ℕ → ℝ, (∀ i, 0 < f i) ∧
    ∀ g : Fin N → ℝ, ∃ i < N+1, Transcendental (Algebra.adjoin ℚ (Set.range g)) (f i) := by
  obtain ⟨s,hs⟩ := (matroid ℚ ℝ).exists_isBasis (Set.Ioi 0)
  obtain ⟨hi,hp,ha⟩ := matroid_isBasis_iff.mp hs
  have hh : AlgebraicIndependent ℚ ((↑) : s → ℝ) := hi
  have : Infinite s := by
    by_contra! h
    have : Countable (Algebra.adjoin ℚ s) := by
      have : Countable (MvPolynomial s ℚ) := by
        apply mk_le_aleph0_iff.mp
        exact MvPolynomial.cardinalMk_le_max.trans (by simp)
      have ht := hh.aevalEquiv.symm.injective.countable
      simpa using ht
    have hc := (Algebraic.countable (Algebra.adjoin ℚ s) ℝ).mono (show Set.Ioi (0:ℝ) ⊆ _ from ha)
    exact aleph0_lt_continuum.not_ge (by rw [← mk_Ioi_real 0]; exact hc.le_aleph0)
  let e := Infinite.natEmbedding s
  refine ⟨fun i => (e i).val, fun i => hp (e i).property, fun g => ?_⟩
  let u := fun i : Fin (N+1) => (e i.val).val
  have hu : Function.Injective u := fun _ _ h => Fin.ext (e.injective (Subtype.ext h))
  by_contra! h
  have hl : Set.range u ⊆ (matroid ℚ ℝ).closure (Set.range g) := by
    rw [matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    exact show IsAlgebraic (Algebra.adjoin ℚ (Set.range g)) (u i) from by simpa [Transcendental,u] using h i i.isLt
  have hn := (matroid ℚ ℝ).eRk_mono hl
  rw [(hs.indep.subset (show Set.range u ⊆ s by rintro _ ⟨i,rfl⟩; exact (e i).property)).eRk_eq_encard,
    Matroid.eRk_closure_eq] at hn
  have hl' := hn.trans ((matroid ℚ ℝ).eRk_le_encard _)
  have hl' := hu.encard_range.trans hl'
  have := hl'.trans (show (Set.range g).encard ≤ (Set.univ : Set (Fin N)).encard by simpa using Set.encard_image_le g Set.univ)
  simp only [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_le] at this
  omega

variable {K : Subalgebra ℚ ℝ} {a : ℝ} {f g : ℝ → ℝ}
def Good (K : Subalgebra ℚ ℝ) (a : ℝ) (f : ℝ → ℝ) :=
  ∃ p q : K[X], aeval a q ≠ (0:ℝ) ∧ ∀ᶠ t in 𝓝 a, f t = aeval t p / aeval t q

lemma gc {c : ℝ} (hc : c ∈ K) : Good K a (fun _ => c) :=
  ⟨C ⟨c,hc⟩,1,by simp, by simp⟩

lemma Good.cont (h : Good K a f) : ContinuousAt f a := by
  obtain ⟨p,q,hq,h⟩ := h
  have ct (r : K[X]) : Continuous (fun t : ℝ => aeval t r) := by
    simp_rw [aeval_def, ← eval_map]
    exact Polynomial.continuous _
  exact ((ct p).continuousAt.div (ct q).continuousAt hq).congr (h.mono fun _ e => e.symm)

lemma Good.nz (h : Good K a f) (ht : Transcendental K a) (hz : f a = 0) :
    ∀ᶠ t in 𝓝 a, f t = 0 := by
  obtain ⟨p,q,hq,h⟩ := h
  have hp : aeval a p = (0:ℝ) := (div_eq_zero_iff.mp (h.self_of_nhds.symm.trans hz)).resolve_right hq
  have he : p = 0 := by by_contra hn; exact ht ⟨p,hn,hp⟩
  simpa [he] using h

lemma Good.sign (h : Good K a f) (ht : Transcendental K a) :
    ∀ᶠ t in 𝓝 a, (0 ≤ f t ↔ 0 ≤ f a) := by
  rcases lt_trichotomy (f a) 0 with l|l|l
  · filter_upwards [h.cont.eventually (gt_mem_nhds l)] with t ht' using iff_of_false (not_le.mpr ht') (not_le.mpr l)
  · filter_upwards [h.nz ht l] with t ht' using by rw [ht',l]
  · filter_upwards [h.cont.eventually (lt_mem_nhds l)] with t ht' using iff_of_true (le_of_lt ht') l.le

lemma Good.ops (h : Good K a f) (k : Good K a g) (ht : Transcendental K a) :
    Good K a (fun t => f t + g t) ∧ Good K a (fun t => f t - g t) ∧
    Good K a (fun t => f t * g t) ∧ Good K a (fun t => f t / g t) := by
  have nf {r : K[X]} (hr : aeval a r ≠ (0:ℝ)) : ∀ᶠ t in 𝓝 a, aeval t r ≠ (0:ℝ) :=
    (show Good K a (fun t => aeval t r) from ⟨r,1,by simp,by simp⟩).cont.eventually_ne hr
  have z := k.nz ht
  obtain ⟨p,q,hq,h⟩ := h
  obtain ⟨r,s,hs,k⟩ := k
  have d : aeval a (q*s) ≠ (0:ℝ) := by rw [map_mul]; exact mul_ne_zero hq hs
  refine ⟨⟨p*s+r*q,q*s,d,?_⟩,⟨p*s-r*q,q*s,d,?_⟩,⟨p*r,q*s,d,?_⟩,?_⟩
  · filter_upwards [h,k,nf hq,nf hs] with t u v w y
    simp only [u,v,map_mul,map_add]; field_simp
  · filter_upwards [h,k,nf hq,nf hs] with t u v w y
    simp only [u,v,map_mul,map_sub]; field_simp
  · filter_upwards [h,k] with t u v
    simp only [u,v,map_mul,div_mul_div_comm]
  · by_cases hr : aeval a r = (0:ℝ)
    · refine ⟨0,1,by simp,?_⟩
      filter_upwards [z (by rw [k.self_of_nhds,hr,zero_div])] with t u
      simp [u]
    · refine ⟨p*s,q*r,by rw [map_mul]; exact mul_ne_zero hq hr,?_⟩
      filter_upwards [h,k] with t u v
      simp only [u,v,map_mul,div_eq_mul_inv,mul_inv_rev,inv_inv]; ring

variable {n : ℕ} (M : Machine n)
abbrev State (n : ℕ) := Fin n × (ℕ → ℝ)
def win (c : State n) := (M c.1).1 = 7 ∧ 0 < c.2 0
def run (T : ℕ) (c : State n) := win M ((stepM M)^[T] c)
lemma tick (T : ℕ) (c : State n) : run M (T+1) c ↔ run M T (stepM M c) := by
  simp [run,Function.iterate_succ_apply]
lemma finish (hn : 0 < n) (x : RealWord) (T : ℕ) :
    AcceptsIn M hn x T ↔ run M T (initConfig hn x) := by
  refine ⟨?_,fun h => ⟨T,le_rfl,h⟩⟩
  rintro ⟨m,hm,h⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [run,add_comm,Function.iterate_add_apply]
  have e : stepM M ((stepM M)^[m] (initConfig hn x)) = (stepM M)^[m] (initConfig hn x) := by
    generalize (stepM M)^[m] (initConfig hn x) = c at h ⊢
    unfold stepM
    simp only [h.1]
  rw [Function.iterate_fixed e]
  exact h

lemma upd {x : ℝ → ℕ → ℝ} (h : ∀ i, Good K a (fun t => x t i))
    (i : ℕ) (hf : Good K a f) (j : ℕ) :
    Good K a (fun t => Function.update (x t) i (f t) j) := by
  by_cases e : j = i
  · simpa [e]
  · simpa [Function.update_of_ne e] using h j

lemma stable (ht : Transcendental K a) (hc : ∀ v, (M v).2.2.2.2.1 ∈ K)
    (T : ℕ) (v : Fin n) (x : ℝ → ℕ → ℝ) (hx : ∀ i, Good K a (fun t => x t i))
    (h : run M T (v,x a)) : ∀ᶠ t in 𝓝 a, run M T (v,x t) := by
  induction T generalizing v x with
  | zero =>
    change win M (v,x a) at h
    filter_upwards [(hx 0).cont.eventually (lt_mem_nhds h.2)] with t l using ⟨h.1,l⟩
  | succ T ih =>
    have cp := hc v
    obtain ⟨h1,h2,h3,h4⟩ := (hx (M v).2.2.1).ops (hx (M v).2.2.2.1) ht
    let i := (M v).2.1
    match hb : (M v).1 with
    | 0 => simp only [tick,stepM,hb] at h ⊢; exact ih _ _ (upd hx i h1) h
    | 1 => simp only [tick,stepM,hb] at h ⊢; exact ih _ _ (upd hx i h2) h
    | 2 => simp only [tick,stepM,hb] at h ⊢; exact ih _ _ (upd hx i h3) h
    | 3 => simp only [tick,stepM,hb] at h ⊢; exact ih _ _ (upd hx i h4) h
    | 4 => simp only [tick,stepM,hb] at h ⊢; exact ih _ _ (upd hx i (gc cp)) h
    | 5 =>
      simp only [tick,stepM,hb] at h ⊢
      filter_upwards [(hx i).sign ht, ih _ x hx h] with t e r
      simp only [i] at e
      simpa only [e] using r
    | 6 => simp only [tick,stepM,hb] at h ⊢; exact ih _ (fun t m => x t (m+1)) (fun m => hx (m+1)) h
    | b+7 => simp only [tick,stepM,hb] at h ⊢; exact ih v x hx h

def Bound (B : ℕ) := 0 < B ∧ ∀ v, (M v).2.1 < B ∧ (M v).2.2.1 < B ∧ (M v).2.2.2.1 < B

lemma advance {B d : ℕ} (hb : Bound M B) (hd : B < d) (v : Fin n) (x : ℕ → ℝ)
    (hz : ∀ j > d, x j = 0) :
    ∃ (w : Fin n) (y : ℕ → ℝ) (e : ℕ), B ≤ e ∧ (∀ j > e, y j = 0) ∧
      ∀ t : ℝ, stepM M (v,Function.update x d t) = (w,Function.update y e t) := by
  obtain ⟨hi,hj,hk⟩ := hb.2 v
  have hu (c : ℝ) : ∀ j > d, Function.update x (M v).2.1 c j = 0 := by
    intro j h
    rw [Function.update_of_ne (by omega : j ≠ (M v).2.1),hz j h]
  have hi' := (hi.trans hd).ne
  have hj' := (hj.trans hd).ne
  have hk' := (hk.trans hd).ne
  let next := if h : (M v).2.2.2.2.2.1 < n then (⟨_,h⟩ : Fin n) else v
  match h : (M v).1 with
  | 0 =>
    simp only [stepM,h,Function.update_of_ne hj',Function.update_of_ne hk']
    exact ⟨next,_,d,hd.le,hu _,fun t => Prod.ext rfl (Function.update_comm hi'.symm _ _ _)⟩
  | 1 =>
    simp only [stepM,h,Function.update_of_ne hj',Function.update_of_ne hk']
    exact ⟨next,_,d,hd.le,hu _,fun t => Prod.ext rfl (Function.update_comm hi'.symm _ _ _)⟩
  | 2 =>
    simp only [stepM,h,Function.update_of_ne hj',Function.update_of_ne hk']
    exact ⟨next,_,d,hd.le,hu _,fun t => Prod.ext rfl (Function.update_comm hi'.symm _ _ _)⟩
  | 3 =>
    simp only [stepM,h,Function.update_of_ne hj',Function.update_of_ne hk']
    exact ⟨next,_,d,hd.le,hu _,fun t => Prod.ext rfl (Function.update_comm hi'.symm _ _ _)⟩
  | 4 =>
    simp only [stepM,h]
    exact ⟨next,_,d,hd.le,hu _,fun t => Prod.ext rfl (Function.update_comm hi'.symm _ _ _)⟩
  | 5 =>
    simp only [stepM,h,Function.update_of_ne hi']
    exact ⟨(stepM M (v,x)).1,x,d,hd.le,hz,fun t => by simp [stepM,h]⟩
  | 6 =>
    simp only [stepM,h]
    refine ⟨next,fun j => x (j+1),d-1,by omega,fun j l => hz _ (by omega),fun t => Prod.ext rfl ?_⟩
    funext j
    simp [Function.update_apply,show j + 1 = d ↔ j = d - 1 by omega]
  | b+7 =>
    simp only [stepM,h]
    exact ⟨v,x,d,hd.le,hz,fun t => rfl⟩

lemma lower {B : ℕ} (hb : Bound M B) (f : ℕ → ℝ)
    (hf : ∀ g : Fin (B+n) → ℝ, ∃ i < B+n+1, Transcendental (Algebra.adjoin ℚ (Set.range g)) (f i))
    (T d : ℕ) (hd : B ≤ d) (v : Fin n) (x : ℕ → ℝ) (hz : ∀ j > d, x j = 0)
    (ha : ∀ i < B+n+1, run M T (v,Function.update x d (f i))) :
    ∃ a : ℝ, ∀ᶠ t in 𝓝 a, run M T (v,Function.update x d t) := by
  induction T generalizing d v x with
  | zero =>
    have h := ha 0 (by omega)
    simp only [run,win,Function.iterate_zero_apply,Function.update_of_ne (hb.1.trans_le hd).ne] at h ⊢
    exact ⟨0,Eventually.of_forall fun _ => h⟩
  | succ T ih =>
    rcases hd.eq_or_lt with rfl|l
    · let g := Fin.append (fun j : Fin B => x j) (fun w : Fin n => (M w).2.2.2.2.1)
      let K := Algebra.adjoin ℚ (Set.range g)
      obtain ⟨i,hi,ht⟩ := hf g
      refine ⟨f i,stable M ht ?_ _ v (fun t => Function.update x B t) ?_ (ha i hi)⟩
      · intro w
        exact Algebra.subset_adjoin ⟨Fin.natAdd B w,by simp [g]⟩
      · intro j
        rcases lt_trichotomy j B with h|h|h
        · simp only [Function.update_of_ne h.ne]
          exact gc (Algebra.subset_adjoin ⟨Fin.castAdd n (⟨j,h⟩ : Fin B),by simp only [g,Fin.append_left]⟩)
        · simp only [h,Function.update_self]
          exact ⟨X,1,by simp,by simp⟩
        · simp only [Function.update_of_ne h.ne',hz j h]
          exact gc (zero_mem K)
    · obtain ⟨w,y,e,he,hy,hr⟩ := advance M hb l v x hz
      simp only [tick,hr] at ha ⊢
      exact ih e he w y hy ha

def V : Machine 17 := fun i =>
  match i.val with
  | 0 => (5,3,0,0,0,1,10)
  | 1 => (4,2,0,0,2,2,0)
  | 2 => (1,0,0,2,0,3,0)
  | 3 => (4,2,0,0,0,4,0)
  | 4 => (5,0,0,0,0,5,6)
  | 5 => (0,2,3,2,0,7,0)
  | 6 => (0,2,1,2,0,7,0)
  | 7 => (4,1,0,0,0,8,0)
  | 8 => (0,1,0,1,0,9,0)
  | 9 => (6,0,0,0,0,0,0)
  | 10 => (1,0,1,4,0,11,0)
  | 11 => (2,0,0,0,0,12,0)
  | 12 => (4,1,0,0,0,13,0)
  | 13 => (1,0,1,0,0,14,0)
  | 14 => (5,0,0,0,0,15,16)
  | 15 => (4,0,0,0,1,16,0)
  | _ => (7,0,0,0,0,0,0)

def move (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then x 0 - 2 else if j = 1 then (if 0 ≤ x 0 - 2 then x 3 else x 1) else x (j+1)

lemma cycleV (x : ℕ → ℝ) (hx : 0 ≤ x 3) (T : ℕ) :
    run V (T+9) (0,x) ↔ run V T (0,move x) := by
  by_cases e : 0 ≤ x 0 - 2
  all_goals
    norm_num [tick,stepM,V,Function.update_apply,hx,e]
    apply iff_of_eq
    congr 2
    funext m
    simp [move,e,show ∀ m : ℕ, m + 1 = 2 ↔ m = 1 from fun m => by omega]
    split_ifs <;> rfl

lemma halted (x : ℕ → ℝ) (T : ℕ) : run V T (⟨16,by decide⟩,x) ↔ 0 < x 0 := by
  rw [run,Function.iterate_fixed (show stepM V (⟨16,by decide⟩,x) = (⟨16,by decide⟩,x) by rfl)]
  exact and_iff_right rfl

lemma stopV (x : ℕ → ℝ) (hx : x 3 < 0) (T : ℕ) :
    run V (T+7) (0,x) ↔ x 1 = x 4 := by
  have hn := not_le.mpr hx
  by_cases e : x 1 = x 4
  · norm_num [tick,stepM,V,Function.update_apply,hn,e,halted]
  · have l := mul_self_pos.mpr (sub_ne_zero.mpr e)
    have h := not_le.mpr l
    norm_num [tick,stepM,V,Function.update_apply,hn,e,h,halted,l.le]

lemma scan (x : ℕ → ℝ) (k T : ℕ) (hx : ∀ i < k, 0 ≤ x (i+3)) :
    ∃ y : ℕ → ℝ, (run V (T+9*k) (0,x) ↔ run V T (0,y)) ∧
    y 0 = x 0 - 2*k ∧ (∀ j ≥ 3, y j = x (k+j)) ∧
    (∃ j ≤ k+2, 0 < j ∧ y 1 = x j) ∧
    (∀ i < k, x 0 = 2*((i:ℝ)+1) → y 1 = x (i+3)) := by
  induction k generalizing T with
  | zero =>
    exact ⟨x,by simp,by simp,by simp,⟨1,by decide,by decide,rfl⟩,by simp⟩
  | succ k ih =>
    obtain ⟨y,hr,h0,hy,⟨j,hj,hp,hj'⟩,hi⟩ := ih (T+9) (fun i l => hx i (by omega))
    have h3 := hy 3 le_rfl
    refine ⟨move y,?_,?_,?_,?_,?_⟩
    · rw [show T+9*(k+1) = T+9+9*k by omega,hr,cycleV y (by rw [h3]; exact hx k (by omega))]
    · simp [move,h0]; ring
    · intro m hm
      simp only [move,if_neg (show m ≠ 0 by omega),if_neg (show m ≠ 1 by omega),hy _ (by omega : m+1 ≥ 3)]
      congr 1; omega
    · simp only [move,one_ne_zero,↓reduceIte]
      split
      · exact ⟨k+3,by omega,by omega,h3⟩
      · exact ⟨j,by omega,hp,hj'⟩
    · intro i l he
      simp only [move,one_ne_zero,↓reduceIte,h0,he]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|lt
      · rw [if_pos (by linarith),h3]
      · have : (i:ℝ) < k := by exact_mod_cast lt
        rw [if_neg (by linarith),hi i lt he]

def L : Set RealWord := {x | ∃ w : RealWord, w.1 ≤ x.1 ∧
  AcceptsIn V (by decide) (catW x w) (9*x.1)}

lemma easy : InNPR L := by
  refine ⟨17,by decide,V,C 9 * X,X,fun x => ?_⟩
  simp [L]

def word (N : ℕ) (f : ℕ → ℝ) (t : ℝ) : RealWord :=
  ⟨2*N+10,fun i => if i.val+1 = 2*N+10 then t else
    if i.val+1 = 2*N+9 then -1 else f (i.val+1-(N+7))⟩

lemma readW (N : ℕ) (f : ℕ → ℝ) (t : ℝ) (w : RealWord)
    (j : ℕ) (hj : 0 < j) (hu : j ≤ 2*N+10) :
    (initConfig (n := 17) (by decide) (catW (word N f t) w)).2 j =
      if j = 2*N+10 then t else if j = 2*N+9 then -1 else f (j-(N+7)) := by
  simp only [initConfig,word,catW,if_neg hj.ne',dif_pos (show j-1 < 2*N+10+w.1 by omega),
    dif_pos (show j-1 < 2*N+10 by omega),Nat.sub_add_cancel hj]

lemma spec (N : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 < f i) (t : ℝ) (w : RealWord) :
    let A := AcceptsIn V (by decide) (catW (word N f t) w) (9*(2*N+10))
    (A → ∃ j ≤ 2*N+8, t = f j) ∧ (∀ i < N+1, w.1 = 2*i → t = f i → A) := by
  let x := (initConfig (n := 17) (by decide) (catW (word N f t) w)).2
  have data (j : ℕ) (h : 0 < j) (u : j ≤ 2*N+8) : x j = f (j-(N+7)) := by
    rw [show x j = _ from readW N f t w j h (by omega),if_neg (by omega),if_neg (by omega)]
  have mark : x (2*N+9) = -1 := by
    simp [x,readW N f t w _ (by omega : 0 < 2*N+9) (by omega)]
  have query : x (2*N+10) = t := by
    simp [x,readW N f t w _ (by omega : 0 < 2*N+10) le_rfl]
  obtain ⟨y,hr,_,hy,⟨j,hj,hp,hj'⟩,hi⟩ := scan x (2*N+6) (29+7) (by
    intro i l
    rw [data _ (by omega) (by omega)]
    exact (hf _).le)
  have he : AcceptsIn V (by decide) (catW (word N f t) w) (9*(2*N+10)) ↔ y 1 = t := by
    rw [finish,show 9*(2*N+10) = 29+7+9*(2*N+6) by omega]
    change run V _ (0,x) ↔ _
    rw [hr,stopV y (by rw [hy 3 le_rfl,mark]; norm_num),hy 4 (by decide),query]
  dsimp only
  rw [he]
  constructor
  · intro l
    exact ⟨j-(N+7),by omega,l.symm.trans (hj'.trans (data j hp (by omega)))⟩
  · intro i l hw ht
    rw [hi (N+4+i) (by omega) (by simp [x,initConfig,catW,word,hw]; ring),
      data _ (by omega) (by omega),show N+4+i+3-(N+7) = i by omega,ht]

lemma hard : ¬ InPR L := by
  rintro ⟨n,hn,M,p,hM⟩
  let size := fun v : Fin n => (M v).2.1 + (M v).2.2.1 + (M v).2.2.2.1
  let B := Finset.univ.sup size + 1
  have hb : Bound M B := by
    refine ⟨Nat.succ_pos _,fun v => ?_⟩
    have h : size v < B := Nat.lt_succ_of_le (Finset.le_sup (f := size) (Finset.mem_univ v))
    unfold size at h
    omega
  let N := B+n
  obtain ⟨f,hf,hs⟩ := samples N
  let d := 2*N+10
  let x := (initConfig hn (word N f 0)).2
  have hz : ∀ j > d, x j = 0 := by
    intro j l
    unfold d at l
    simp [x,initConfig,word,show j ≠ 0 by omega,show ¬ j-1 < 2*N+10 by omega]
  have eq (t : ℝ) : initConfig hn (word N f t) = (⟨0,hn⟩,Function.update x d t) := by
    refine Prod.ext rfl ?_
    funext j
    by_cases h : j = d
    · subst j
      simp only [Function.update_self]
      simp [d,initConfig,word]
    · simp only [Function.update_of_ne h]
      unfold d at h
      simp only [x,initConfig,word]
      split
      · rfl
      split
      · rw [if_neg (by omega : j-1+1 ≠ 2*N+10),if_neg (by omega : j-1+1 ≠ 2*N+10)]
      · rfl
  have iffL (t : ℝ) : word N f t ∈ L ↔ run M (p.eval d) (⟨0,hn⟩,Function.update x d t) := by
    rw [hM,finish,eq]
    rfl
  obtain ⟨a,ha⟩ := lower M hb f hs (p.eval d) d (by unfold d N; omega) ⟨0,hn⟩ x hz (by
    intro i hi
    apply (iffL _).mp
    let w : RealWord := ⟨2*i,fun _ => 0⟩
    exact ⟨w,show 2*i ≤ 2*N+10 by unfold N; omega,(spec N f hf _ w).2 i hi rfl rfl⟩)
  let s := f '' Set.Iic (2*N+8)
  have fin : s.Finite := (Set.finite_Iic _).image f
  have mem : s ∈ 𝓝 a := by
    filter_upwards [ha] with t ht
    obtain ⟨w,_,hw⟩ := (iffL _).mpr ht
    obtain ⟨j,hj,e⟩ := (spec N f hf t w).1 hw
    exact ⟨j,hj,e.symm⟩
  obtain ⟨b,c,⟨hb',hc⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp mem
  exact (Set.Ioo_infinite (hb'.trans hc)) (fin.subset sub)

end
end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_pr_vs_npr.main) := by
  intro h
  exact OMA_Helpers.hard ((h _).mpr OMA_Helpers.easy)
