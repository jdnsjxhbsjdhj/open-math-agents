import OMAStatements.S_arxiv_2301_08858
import Mathlib

namespace OMA_Helpers
open OMA.S_arxiv_2301_08858

/-- The first coordinate lies in the open image of the interval. -/
def Inn {n : ℕ} (L : Interval) (p : ℝ × Disc n) : Prop := L.c - L.r < p.1 ∧ p.1 < L.c + L.r

theorem shrink_fix {n : ℕ} (L : Interval) {f : Map n} (hf : IsFramedLongKnot f)
    (p : ℝ × Disc n) (hp : ¬ Inn L p) : shrink L f p = p := by
  have hr := L.pos
  have h : 1 ≤ |(p.1 - L.c) / L.r| := by
    by_contra h
    rw [not_le, abs_lt, lt_div_iff₀ hr, div_lt_iff₀ hr] at h
    exact hp ⟨by linarith [h.1], by linarith [h.2]⟩
  unfold shrink
  rw [hf.2.2 _ _ h]
  ext1
  · simp only
    field_simp
    ring
  · rfl

theorem shrink_inj {n : ℕ} (L : Interval) {f : Map n} (hf : IsFramedLongKnot f) :
    Function.Injective (shrink L f) := by
  have hr := L.pos.ne'
  intro p q h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [shrink] at h1 h2
  have h3 := hf.2.1 (Prod.ext (mul_left_cancel₀ hr (add_right_cancel h1)) h2)
  have h4 := congrArg Prod.fst h3
  have h5 := congrArg Prod.snd h3
  simp only at h4 h5
  refine Prod.ext ?_ h5
  field_simp at h4
  linarith

theorem shrink_inn {n : ℕ} (L : Interval) {f : Map n} (hf : IsFramedLongKnot f)
    (p : ℝ × Disc n) (hp : Inn L p) : Inn L (shrink L f p) := by
  by_contra h
  have := shrink_inj L hf (shrink_fix L hf _ h)
  rw [this] at h
  exact h hp

theorem shrink_comm {n : ℕ} (L M : Interval) {f g : Map n} (hf : IsFramedLongKnot f)
    (hg : IsFramedLongKnot g) (h : L.Disj M) :
    shrink L f ∘ shrink M g = shrink M g ∘ shrink L f := by
  have key : ∀ p : ℝ × Disc n, Inn L p → ¬ Inn M p := by
    rintro p ⟨h1, h2⟩ ⟨h3, h4⟩
    rcases h with h | h <;> linarith
  funext p
  simp only [Function.comp]
  by_cases hL : Inn L p
  · rw [shrink_fix M hg p (key p hL), shrink_fix M hg _ (key _ (shrink_inn L hf p hL))]
  · rw [shrink_fix L hf p hL]
    by_cases hM : Inn M p
    · exact shrink_fix L hf _ fun h' => key _ h' (shrink_inn M hg p hM)
    · rw [shrink_fix M hg p hM, shrink_fix L hf p hL]

theorem shrink_cont {n : ℕ} {Z : Type} [TopologicalSpace Z] (L : Z → Interval) (f : Z → Map n)
    (hr : Continuous fun z => (L z).r) (hc : Continuous fun z => (L z).c)
    (hf : Continuous fun q : Z × (ℝ × Disc n) => f q.1 q.2) :
    Continuous fun q : Z × (ℝ × Disc n) => shrink (L q.1) (f q.1) q.2 := by
  have hr' : Continuous fun q : Z × (ℝ × Disc n) => (L q.1).r := hr.comp continuous_fst
  have hc' : Continuous fun q : Z × (ℝ × Disc n) => (L q.1).c := hc.comp continuous_fst
  have h1 : Continuous fun q : Z × (ℝ × Disc n) => (q.2.1 - (L q.1).c) / (L q.1).r :=
    ((continuous_fst.comp continuous_snd).sub hc').div hr' fun q => (L q.1).pos.ne'
  have h2 : Continuous fun q : Z × (ℝ × Disc n) =>
      f q.1 ((q.2.1 - (L q.1).c) / (L q.1).r, q.2.2) :=
    hf.comp (continuous_fst.prodMk (h1.prodMk (continuous_snd.comp continuous_snd)))
  exact ((hr'.mul (continuous_fst.comp h2)).add hc').prodMk (continuous_snd.comp h2)

theorem shrink_knot {n : ℕ} (L : Interval) {f : Map n} (hf : IsFramedLongKnot f) :
    IsFramedLongKnot (shrink L f) := by
  refine ⟨?_, shrink_inj L hf, fun t x ht => shrink_fix L hf _ ?_⟩
  · exact (shrink_cont (Z := Unit) (fun _ => L) (fun _ => f) continuous_const continuous_const
      (hf.1.comp continuous_snd)).comp (Continuous.prodMk_right ())
  · rintro ⟨h1, h2⟩
    have := L.lo
    have := L.hi
    simp only at h1 h2
    exact absurd (abs_lt.2 ⟨by linarith, by linarith⟩) (not_lt.2 ht)

theorem comp_knot {n : ℕ} {f g : Map n} (hf : IsFramedLongKnot f) (hg : IsFramedLongKnot g) :
    IsFramedLongKnot (f ∘ g) :=
  ⟨hf.1.comp hg.1, hf.2.1.comp hg.2.1, fun t x h => by
    simp only [Function.comp, hg.2.2 t x h, hf.2.2 t x h]⟩

theorem shrink_one {n : ℕ} (f : Map n) : shrink Interval.one f = f := by
  funext p
  simp [shrink, Interval.one]

theorem shrink_id {n : ℕ} (L : Interval) : shrink L (id : Map n) = id := by
  have := L.pos.ne'
  funext p
  refine Prod.ext ?_ rfl
  simp only [shrink, id]
  field_simp
  ring

theorem shrink_comp {n : ℕ} (L : Interval) (f g : Map n) :
    shrink L (f ∘ g) = shrink L f ∘ shrink L g := by
  have := L.pos.ne'
  funext p
  simp [shrink, Function.comp, this]

theorem shrink_shrink {n : ℕ} (L M : Interval) (f : Map n) :
    shrink (L.comp M) f = shrink L (shrink M f) := by
  have h1 := L.pos.ne'
  have h2 := M.pos.ne'
  funext p
  have : (p.1 - (L.r * M.c + L.c)) / (L.r * M.r) = ((p.1 - L.c) / L.r - M.c) / M.r := by
    field_simp
    ring
  simp only [shrink, Interval.comp, this]
  refine Prod.ext ?_ rfl
  simp only
  ring

theorem kappa_cons {n : ℕ} {I : Type} (L : I → Interval) (a : I) (o : List I) (f : I → Map n) :
    kappa L (a :: o) f = shrink (L a) (f a) ∘ kappa L o f := rfl

theorem kappa_append {n : ℕ} {I : Type} (L : I → Interval) (o o' : List I) (f : I → Map n) :
    kappa L (o ++ o') f = kappa L o f ∘ kappa L o' f := by
  induction o with
  | nil => rfl
  | cons a t ih => rw [List.cons_append, kappa_cons, ih, kappa_cons]; rfl

theorem kappa_middle {n : ℕ} {I : Type} (L : I → Interval) (f : I → Map n)
    (hf : ∀ i, IsFramedLongKnot (f i)) (a : I) (s t : List I) (h : ∀ b ∈ s, (L b).Disj (L a)) :
    kappa L (s ++ a :: t) f = shrink (L a) (f a) ∘ kappa L (s ++ t) f := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [List.cons_append, kappa_cons, ih fun c hc => h c (List.mem_cons_of_mem _ hc),
      List.cons_append, kappa_cons, ← Function.comp_assoc,
      shrink_comm _ _ (hf b) (hf a) (h b List.mem_cons_self), Function.comp_assoc]

theorem kappa_class {n : ℕ} {I : Type} (L : I → Interval) (f : I → Map n)
    (hf : ∀ i, IsFramedLongKnot (f i)) (o : List I) : ∀ o' : List I, o.Nodup → o'.Perm o →
      SameClass L o o' → kappa L o f = kappa L o' f := by
  classical
  induction o with
  | nil => intro o' _ hp _; rw [hp.eq_nil]
  | cons a t ih =>
    intro o' hn hp hs
    obtain ⟨s1, s2, rfl⟩ := List.append_of_mem (hp.mem_iff.2 List.mem_cons_self)
    have hn' := hp.nodup_iff.2 hn
    have hat : a ∉ t := (List.nodup_cons.1 hn).1
    have hp' : (s1 ++ s2).Perm t := (List.perm_cons a).1 (List.perm_middle.symm.trans hp)
    have has : a ∉ s1 ++ s2 := fun h => hat (hp'.mem_iff.1 h)
    have ha1 : a ∉ s1 := fun h => has (List.mem_append_left _ h)
    have he : (s1 ++ a :: s2).erase a = s1 ++ s2 := by
      rw [List.erase_append_right _ ha1, List.erase_cons_head]
    rw [kappa_middle L f hf a s1 s2, kappa_cons, ih (s1 ++ s2) (List.nodup_cons.1 hn).2 hp']
    · intro i j hij hd
      constructor
      · intro h
        have h3 := ((hs i j hij hd).1 (h.cons a)).erase a
        rwa [he, List.erase_of_not_mem fun h' => hat (h.subset h')] at h3
      · intro h
        have h3 := ((hs i j hij hd).2 (h.trans
          ((List.Sublist.refl s1).append (List.sublist_cons_self a s2)))).erase a
        rwa [List.erase_cons_head, List.erase_of_not_mem fun h' => has (h.subset h')] at h3
    · intro b hb
      by_contra hd
      have hba : b ≠ a := fun h => ha1 (h ▸ hb)
      have h1 : List.Sublist [b, a] (s1 ++ a :: s2) :=
        (List.singleton_sublist.2 hb).append (List.singleton_sublist.2 List.mem_cons_self)
      have h2 := (hs b a hba hd).2 h1
      cases h2 with
      | cons _ h => exact hat (h.subset (by simp))
      | cons_cons _ h => exact hba rfl

/-- The left (e = -1) or right (e = 1) interval of radius max s (1 - s). -/
noncomputable def side (e : ℝ) (he : |e| ≤ 1) (s : unitInterval) : Interval where
  r := max (s : ℝ) (1 - s)
  c := e * (1 - max (s : ℝ) (1 - s))
  pos := by
    rcases le_total (s : ℝ) (1 - s) with h | h
    · rw [max_eq_right h]; linarith [s.2.1]
    · rw [max_eq_left h]; linarith [s.2.1]
  lo := by
    have h : max (s : ℝ) (1 - s) ≤ 1 := max_le s.2.2 (by linarith [s.2.1])
    nlinarith [(abs_le.1 he).1]
  hi := by
    have h : max (s : ℝ) (1 - s) ≤ 1 := max_le s.2.2 (by linarith [s.2.1])
    nlinarith [(abs_le.1 he).2]

theorem side_cont {n : ℕ} (e : ℝ) (he : |e| ≤ 1) {f : Map n} (hf : IsFramedLongKnot f) :
    Continuous fun q : unitInterval × (ℝ × Disc n) => shrink (side e he q.1) f q.2 := by
  refine shrink_cont (side e he) (fun _ => f) ?_ ?_ (hf.1.comp continuous_snd)
  · simp only [side]; fun_prop
  · simp only [side]; fun_prop

theorem side_end (e : ℝ) (he : |e| ≤ 1) (s : unitInterval) (hs : max (s : ℝ) (1 - s) = 1) :
    side e he s = Interval.one := by
  simp [side, Interval.one, hs]

theorem homotopy {n : ℕ} (f g : Map n) (hf : IsFramedLongKnot f) (hg : IsFramedLongKnot g) :
    ∃ H : unitInterval → Map n, (Continuous fun q : unitInterval × (ℝ × Disc n) => H q.1 q.2) ∧
        (∀ s, IsFramedLongKnot (H s)) ∧ H 0 = f ∘ g ∧ H 1 = g ∘ f := by
  have h1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have h2 : |(1 : ℝ)| ≤ 1 := by norm_num
  refine ⟨fun s => if (s : ℝ) ≤ 1 / 2 then shrink (side (-1) h1 s) f ∘ shrink (side 1 h2 s) g
    else shrink (side 1 h2 s) g ∘ shrink (side (-1) h1 s) f, ?_, ?_, ?_, ?_⟩
  · have hF := side_cont (-1) h1 hf
    have hG := side_cont 1 h2 hg
    have hFG := hF.comp (continuous_fst.prodMk hG)
    have hGF := hG.comp (continuous_fst.prodMk hF)
    have := Continuous.if_le hFG hGF
      (f := fun q : unitInterval × (ℝ × Disc n) => (q.1 : ℝ)) (g := fun _ => (1 / 2 : ℝ))
      (by fun_prop) continuous_const (by
        intro q hq
        refine congrFun (shrink_comm (side (-1) h1 q.1) (side 1 h2 q.1) hf hg (Or.inl ?_)) q.2
        simp only [side, hq]
        norm_num)
    refine this.congr fun q => ?_
    dsimp only
    split_ifs <;> rfl
  · intro s
    dsimp only
    split_ifs
    · exact comp_knot (shrink_knot _ hf) (shrink_knot _ hg)
    · exact comp_knot (shrink_knot _ hg) (shrink_knot _ hf)
  · dsimp only
    rw [if_pos (by simp), side_end _ _ _ (by simp), side_end _ _ _ (by simp), shrink_one,
      shrink_one]
  · dsimp only
    rw [if_neg (by norm_num), side_end _ _ _ (by simp), side_end _ _ _ (by simp), shrink_one,
      shrink_one]

end OMA_Helpers

open OMA.S_arxiv_2301_08858 OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_08858.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, homotopy⟩
  · intro I L o f hf
    induction o with
    | nil => exact ⟨continuous_id, Function.injective_id, fun _ _ _ => rfl⟩
    | cons a t ih =>
      rw [kappa_cons]
      exact comp_knot (shrink_knot _ (hf a)) ih
  · intro I L o o' f hf ho ho' hs
    exact kappa_class L f hf o o' ho.1
      ((List.perm_ext_iff_of_nodup ho'.1 ho.1).2 fun i => by simp [ho.2 i, ho'.2 i]) hs
  · intro f
    exact shrink_one f
  · intro I J e L o f
    simp [kappa, List.map_map, Function.comp_def]
  · intro I J L M o u f
    induction o with
    | nil => rfl
    | cons a t ih =>
      rw [List.flatMap_cons, kappa_append, ih, kappa_cons]
      congr 1
      generalize u a = v
      induction v with
      | nil => exact (shrink_id _).symm
      | cons b v ih' =>
        rw [List.map_cons, kappa_cons, ih', kappa_cons, shrink_comp, shrink_shrink]
  · intro Z _ I L o f hr hc hf
    induction o with
    | nil => exact continuous_snd
    | cons a t ih =>
      exact (shrink_cont (fun z => L z a) (fun z => f z a) (hr a) (hc a) (hf a)).comp
        (continuous_fst.prodMk ih)
