import OMAStatements.S_mo_288884
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_288884 MeasureTheory Set

lemma res_len (f : ℕ → ℝ) (n : ℕ) : (res f n).length = n := by simp [res]

lemma res_get (f : ℕ → ℝ) (n k : ℕ) (h : k < (res f n).length) : (res f n)[k] = f k := by
  simp [res]

lemma res_succ (f : ℕ → ℝ) (n : ℕ) : res f (n+1) = res f n ++ [f n] := by
  simp [res, List.range_succ]

lemma res_eq_get {f : ℕ → ℝ} {σ : List ℝ} (h : res f σ.length = σ) (k : ℕ) (hk : k < σ.length) :
    σ[k] = f k := by
  have h1 := res_get f σ.length k (by rw [res_len]; exact hk)
  rw [← h1]
  congr 1
  exact h.symm

lemma cover {ε : ENNReal} (N : Set ℝ) (hN : volume N < ε) :
    ∃ U : Set ℝ, N ⊆ U ∧ IsOpen U ∧ volume (U ∩ Icc 0 1) < ε := by
  obtain ⟨U, hU, ho, hm⟩ := Set.exists_isOpen_lt_of_lt N ε hN
  exact ⟨U, hU, ho, lt_of_le_of_lt (measure_mono inter_subset_left) hm⟩

lemma mk {ε : ENNReal} {T : Set (List ℝ)} {s : List ℝ} (hε : 0 < ε) (hs : s ∈ T)
    (pre : ∀ σ ∈ T, ∀ τ, τ <+: σ → τ ∈ T) (val : ∀ σ ∈ T, ∀ r ∈ σ, r ∈ Icc (0 : ℝ) 1)
    (nd : ∀ σ ∈ T, σ.Nodup) (cmp : ∀ σ ∈ T, σ <+: s ∨ s <+: σ) (av : Avoids ε T s) :
    EpsRobust ε T ∧ IsStem T s := by
  have hst : IsStem T s := by
    refine ⟨hs, cmp, fun t ht hc => ?_⟩
    rcases cmp t ht with h | ⟨l, rfl⟩
    · exact h
    rcases l with _ | ⟨r, l⟩
    · simp
    exfalso
    obtain ⟨U, hr, ho, hm⟩ := cover (ε := ε) {r} (by rw [Real.volume_singleton]; exact hε)
    obtain ⟨f, hf, hfs, ha⟩ := av s hs (List.prefix_refl s) U ho hm
    have h1 := hf (s.length + 1)
    rw [res_succ, hfs] at h1
    have h2 := ha s.length le_rfl
    have : f s.length = r := by
      rcases hc _ h1 with h | h
      · rw [List.prefix_append_right_inj] at h
        exact (List.cons_prefix_cons.1 h).1
      · rw [List.prefix_append_right_inj] at h
        exact (List.cons_prefix_cons.1 h).1.symm
    exact h2 (this ▸ hr rfl)
  refine ⟨⟨hε, ⟨⟨s, hs⟩, pre, val, fun σ hσ => ?_⟩, nd, s, hst, av⟩, hst⟩
  have key : s <+: σ → ∃ r, σ ++ [r] ∈ T := fun h => by
    obtain ⟨f, hf, hfs, -⟩ := av σ hσ h ∅ isOpen_empty (by simpa using hε)
    have h1 := hf (σ.length + 1)
    rw [res_succ, hfs] at h1
    exact ⟨_, h1⟩
  rcases cmp σ hσ with ⟨l, hl⟩ | h
  · rcases l with _ | ⟨r, l⟩
    · exact key (by simp [← hl])
    · exact ⟨r, pre s hs _ ⟨l, by simp [← hl]⟩⟩
  · exact key h

lemma stem_unique {T : Set (List ℝ)} {s t : List ℝ} (hs : IsStem T s) (ht : IsStem T t) : s = t :=
  (ht.2.2 s hs.1 hs.2.1).eq_of_length_le (hs.2.2 t ht.1 ht.2.1).length_le

lemma part1 (T : Set (List ℝ)) (ε : ENNReal) (s : List ℝ) (V : Set ℝ) (hT : EpsRobust ε T)
    (hs : IsStem T s) (hV : IsOpen V) (hm : volume (V ∩ Icc 0 1) < ε) :
    EpsRobust (ε - volume (V ∩ Icc 0 1)) (Prune T s V) ∧ IsStem (Prune T s V) s := by
  obtain ⟨hε, ht, nd, s', hs', av⟩ := hT
  obtain rfl := stem_unique hs hs'
  refine mk (tsub_pos_of_lt hm) ⟨hs.1, fun k h h' => absurd h (by omega)⟩ ?_
    (fun σ h => ht.values σ h.1) (fun σ h => nd σ h.1) (fun σ h => hs.2.1 σ h.1) ?_
  · rintro σ ⟨h1, h2⟩ τ hτ
    refine ⟨ht.prefixes σ h1 τ hτ, fun k h hk => ?_⟩
    rw [hτ.getElem h]
    exact h2 k _ hk
  · rintro σ ⟨h1, h2⟩ hσ U hU hUm
    obtain ⟨f, hf, hfs, ha⟩ := av σ h1 hσ (U ∪ V) (hU.union hV) (by
      rw [union_inter_distrib_right]
      exact lt_of_le_of_lt (measure_union_le _ _) (lt_tsub_iff_right.1 hUm))
    refine ⟨f, fun n => ⟨hf n, fun k h hk => ?_⟩, hfs, fun k hk h => ha k hk (Or.inl h)⟩
    rw [res_get]
    by_cases hkσ : k < σ.length
    · rw [← res_eq_get hfs k hkσ]
      exact h2 k hkσ hk
    · exact fun h => ha k (by omega) (Or.inr h)

lemma part2 (T : Set (List ℝ)) (s : List ℝ) (N : Set ℝ) (hT : Robust T) (hs : IsStem T s)
    (hN : volume N = 0) : ∃ T' ⊆ T, Robust T' ∧ IsStem T' s ∧
        ∀ σ ∈ T', ∀ k (h : k < σ.length), s.length ≤ k → σ[k] ∉ N := by
  obtain ⟨ε, hT⟩ := hT
  obtain ⟨U, hU, ho, hm⟩ := cover (ε := ε) N (by rw [hN]; exact hT.1)
  have := part1 T ε s U hT hs ho hm
  exact ⟨_, fun σ h => h.1, ⟨_, this.1⟩, this.2, fun σ h k hk hk' hn => h.2 k hk hk' (hU hn)⟩

def H (b : Bool) : Set ℝ := if b then Ioc (1/2) 1 else Icc 0 (1/2)

lemma H_sub (b : Bool) : H b ⊆ Icc 0 1 := by
  intro r hr
  cases b <;> simp only [H, if_true, if_false, Bool.false_eq_true, mem_Ioc, mem_Icc] at hr ⊢ <;>
    constructor <;> linarith [hr.1, hr.2]

lemma H_vol (b : Bool) : volume (H b) = ENNReal.ofReal (1/2) := by
  cases b <;> simp only [H, if_true, if_false, Bool.false_eq_true, Real.volume_Icc, Real.volume_Ioc]
    <;> norm_num

lemma H_disj {b c : Bool} {r : ℝ} (hb : r ∈ H b) (hc : r ∈ H c) : b = c := by
  cases b <;> cases c <;> first | rfl | exfalso
  all_goals
    simp only [H, if_true, if_false, Bool.false_eq_true, mem_Ioc, mem_Icc] at hb hc
    linarith [hb.1, hb.2, hc.1, hc.2]

def A (x : ℕ → Bool) : Set (List ℝ) := {σ | σ.Nodup ∧ ∀ k (h : k < σ.length), σ[k] ∈ H (x k)}

lemma H_inf (b : Bool) (U : Set ℝ) (hm : volume (U ∩ Icc 0 1) < ENNReal.ofReal (1/2))
    (σ : List ℝ) : ((H b \ U) \ {r | r ∈ σ}).Infinite := by
  refine Set.Infinite.diff (fun hfin => ?_) (List.finite_toSet σ)
  have h1 : H b ⊆ (H b \ U) ∪ (U ∩ Icc 0 1) := fun r hr => by
    by_cases h : r ∈ U
    · exact Or.inr ⟨h, H_sub b hr⟩
    · exact Or.inl ⟨hr, h⟩
  have h2 := (measure_mono h1).trans (measure_union_le (μ := volume) _ _)
  rw [H_vol, hfin.measure_zero, zero_add] at h2
  exact absurd hm (not_lt.2 h2)

lemma A_avoids (x : ℕ → Bool) : Avoids (ENNReal.ofReal (1/2)) (A x) [] := by
  rintro σ ⟨h1, h2⟩ - U hU hm
  let φ := fun b => (H_inf b U hm σ).natEmbedding
  have hφ : ∀ b n, ((φ b n : ℝ) ∈ H b ∧ (φ b n : ℝ) ∉ U) ∧ (φ b n : ℝ) ∉ σ := fun b n => (φ b n).2
  let f : ℕ → ℝ := fun k => if h : k < σ.length then σ[k] else φ (x k) k
  have f1 : ∀ k (h : k < σ.length), f k = σ[k] := fun k h => dif_pos h
  have f2 : ∀ k (h : ¬ k < σ.length), f k = φ (x k) k := fun k h => dif_neg h
  have fH : ∀ k, f k ∈ H (x k) := fun k => by
    by_cases h : k < σ.length
    · rw [f1 k h]; exact h2 k h
    · rw [f2 k h]; exact (hφ _ _).1.1
  have finj : Function.Injective f := by
    intro i j hij
    by_cases hi : i < σ.length <;> by_cases hj : j < σ.length
    · rw [f1 i hi, f1 j hj] at hij
      exact (h1.getElem_inj_iff).1 hij
    · rw [f1 i hi, f2 j hj] at hij
      exact absurd (hij ▸ List.getElem_mem hi) (hφ (x j) j).2
    · rw [f2 i hi, f1 j hj] at hij
      exact absurd (hij ▸ List.getElem_mem hj) (hφ (x i) i).2
    · have hx : x i = x j := H_disj (fH i) (hij ▸ fH j)
      rw [f2 i hi, f2 j hj, hx] at hij
      exact (φ (x j)).injective (Subtype.ext hij)
  refine ⟨f, fun n => ⟨List.nodup_range.map finj, fun k h => ?_⟩, ?_, fun k hk => ?_⟩
  · rw [res_get]; exact fH k
  · refine List.ext_getElem (res_len _ _) fun k h h' => ?_
    rw [res_get, f1 k h']
  · rw [f2 k (by omega)]; exact (hφ _ _).1.2

lemma A_robust (x : ℕ → Bool) : Robust (A x) ∧ IsStem (A x) [] := by
  have := mk (ε := ENNReal.ofReal (1/2)) (T := A x) (s := []) (by simp) ⟨by simp, by simp⟩ ?_ ?_
    (fun σ h => h.1) (fun σ _ => Or.inr List.nil_prefix) (A_avoids x)
  · exact ⟨⟨_, this.1⟩, this.2⟩
  · rintro σ ⟨h1, h2⟩ τ hτ
    refine ⟨h1.sublist hτ.sublist, fun k h => ?_⟩
    rw [hτ.getElem h]
    exact h2 k _
  · rintro σ ⟨h1, h2⟩ r hr
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    exact H_sub _ (h2 k hk)

lemma long {T : Set (List ℝ)} (hT : IsTree T) (n : ℕ) : ∃ σ ∈ T, n ≤ σ.length := by
  induction n with
  | zero => exact hT.nonempty.imp fun σ h => ⟨h, by simp⟩
  | succ n ih =>
    obtain ⟨σ, h, hn⟩ := ih
    obtain ⟨r, hr⟩ := hT.extend σ h
    exact ⟨_, hr, by simpa using hn⟩

lemma part3 : ∃ A : (ℕ → Bool) → Set (List ℝ), (∀ x, Robust (A x) ∧ IsStem (A x) []) ∧
      ∀ x y, x ≠ y → ¬ ∃ T, Robust T ∧ T ⊆ A x ∧ T ⊆ A y := by
  refine ⟨A, A_robust, ?_⟩
  rintro x y hxy ⟨T, ⟨ε, hT⟩, hx, hy⟩
  apply hxy
  funext n
  obtain ⟨σ, hσ, hn⟩ := long hT.2.1 (n+1)
  exact H_disj ((hx hσ).2 n hn) ((hy hσ).2 n hn)

lemma part4 (hc : Cardinal.continuum.{0} = Cardinal.aleph 1) :
      ∃ e : ℝ → (Cardinal.aleph.{0} 1).ord.ToType, ∀ T, Robust T → ∀ a,
        ∃ T' ⊆ T, Robust T' ∧ ∃ s, IsStem T' s ∧ ∃ k, ∃ h : k < s.length, a < e s[k] := by
  have h0 : Cardinal.mk ℝ = Cardinal.mk (Cardinal.aleph.{0} 1).ord.ToType := by
    rw [Cardinal.mk_real, hc, Cardinal.mk_ord_toType]
  obtain ⟨e⟩ := Cardinal.eq.1 h0
  refine ⟨e, ?_⟩
  rintro T ⟨ε, hε, ht, nd, s, hs, av⟩ a
  have hcount : (Iic a).Countable := by
    rw [← Iio_insert]
    refine Set.Countable.insert _ ?_
    rw [← Cardinal.le_aleph0_iff_set_countable, ← Order.lt_succ_iff, Cardinal.succ_aleph0]
    exact Cardinal.mk_Iio_toType_ord_lt a
  have hnull : volume (e ⁻¹' Iic a) = 0 := (hcount.preimage e.injective).measure_zero _
  obtain ⟨U, hU, ho, hm⟩ := cover (ε := ε) (e ⁻¹' Iic a) (by rw [hnull]; exact hε)
  obtain ⟨f, hf, hfs, ha⟩ := av s hs.1 (List.prefix_refl s) U ho hm
  have h1 := hf (s.length + 1)
  rw [res_succ, hfs] at h1
  have h2 : a < e (f s.length) := not_le.1 fun h => ha _ le_rfl (hU h)
  obtain ⟨t, htdef⟩ : ∃ t, t = s ++ [f s.length] := ⟨_, rfl⟩
  rw [← htdef] at h1
  have hst : s <+: t := htdef ▸ List.prefix_append _ _
  have := mk (ε := ε) (T := {σ | σ ∈ T ∧ (σ <+: t ∨ t <+: σ)}) (s := t) hε
    ⟨h1, Or.inl (List.prefix_refl t)⟩ ?_ (fun σ h => ht.values σ h.1) (fun σ h => nd σ h.1)
    (fun σ h => h.2) ?_
  · exact ⟨_, fun σ h => h.1, ⟨ε, this.1⟩, t, this.2, s.length, by simp [htdef],
      by simpa [htdef] using h2⟩
  · rintro σ ⟨h3, h4⟩ τ hτ
    refine ⟨ht.prefixes σ h3 τ hτ, ?_⟩
    rcases h4 with h4 | h4
    · exact Or.inl (hτ.trans h4)
    · exact List.prefix_or_prefix_of_prefix hτ h4
  · rintro σ ⟨h3, h4⟩ h5 V hV hVm
    obtain ⟨g, hg, hgs, hga⟩ := av σ h3 (hst.trans h5) V hV hVm
    refine ⟨g, fun n => ⟨hg n, ?_⟩, hgs, hga⟩
    have pre : ∀ m n, m ≤ n → res g m <+: res g n := fun m n h => by
      induction h with
      | refl => exact List.prefix_refl _
      | step _ ih => exact ih.trans (by rw [res_succ]; exact List.prefix_append _ _)
    rcases le_total n σ.length with h | h
    · have := pre _ _ h
      rw [hgs] at this
      exact List.prefix_or_prefix_of_prefix this h5
    · have := pre _ _ h
      rw [hgs] at this
      exact Or.inr (h5.trans this)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_288884.main := by
  exact ⟨OMA_Helpers.part1, OMA_Helpers.part2, OMA_Helpers.part3, OMA_Helpers.part4⟩
