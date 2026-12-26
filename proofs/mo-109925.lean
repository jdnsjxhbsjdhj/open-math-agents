import OMAStatements.S_mo_109925

namespace OMA.P_mo_109925

open OMA.S_mo_109925

universe u

lemma pos_succ (a : ℕ → Re) (n : ℕ) : pos a (n + 1) = pos a n ++ [a n] := by
  simp [pos, List.range_succ]

lemma pos_len (a : ℕ → Re) (n : ℕ) : (pos a n).length = n := by simp [pos]

lemma prefix_pos (a : ℕ → Re) (n : ℕ) (r : List Re) (h : r <+: pos a n) : ∃ m ≤ n, r = pos a m := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simpa [pos] using h⟩
  | succ n ih =>
    rw [pos_succ, List.prefix_concat_iff] at h
    rcases h with h | h
    · exact ⟨n + 1, le_rfl, by rw [h, pos_succ]⟩
    · obtain ⟨m, hm, e⟩ := ih h
      exact ⟨m, by omega, e⟩

lemma live_append {e : ℕ} {q : List Re → Re → Prop} {p : List Re} {y : Re} :
    Live e q (p ++ [y]) ↔ Live e q p ∧ (p.length % 2 = e → q p y) := by
  constructor
  · intro h
    exact ⟨fun r z hr hl => h r z (hr.trans (List.prefix_append _ _)) hl, h p y List.prefix_rfl⟩
  · rintro ⟨h1, h2⟩ r z hr hl
    rw [List.prefix_concat_iff] at hr
    rcases hr with hr | hr
    · obtain ⟨rfl, h3⟩ := List.append_inj' hr rfl
      obtain rfl : z = y := by simpa using h3
      exact h2 hl
    · exact h1 r z hr hl

lemma live_nil {e : ℕ} {q : List Re → Re → Prop} : Live e q [] := by
  intro r y h
  simp at h

lemma live_pos {e : ℕ} {q : List Re → Re → Prop} {a : ℕ → Re} (h : ∀ n, n % 2 = e → q (pos a n) (a n)) (n : ℕ) :
    Live e q (pos a n) := by
  induction n with
  | zero => exact live_nil
  | succ n ih =>
    rw [pos_succ, live_append, pos_len]
    exact ⟨ih, h n⟩

lemma code_inj : Function.Injective code := by
  intro p q h
  have key : ∀ i j, (if h : i < p.length then p[i] j + 1 else 0) = if h : i < q.length then q[i] j + 1 else 0 := by
    intro i j
    have := congrFun h (Nat.pair i j)
    simp only [code] at this
    rw [Nat.unpair_pair] at this
    exact this
  have hlen : ∀ i, i < p.length ↔ i < q.length := by
    intro i
    have := key i 0
    by_cases h1 : i < p.length <;> by_cases h2 : i < q.length <;> simp [h1, h2] at this ⊢
  have hl : p.length = q.length := by
    have h1 := hlen p.length
    have h2 := hlen q.length
    omega
  refine List.ext_getElem hl fun i h1 h2 => funext fun j => ?_
  have := key i j
  simpa [h1, h2] using this

section
variable {κ : Type u} [LinearOrder κ]

lemma br_congr {T : Set (List (ℕ × ℕ × κ))} {x : Re} {z : ℕ → ℕ × κ}
    (h : ∀ n, ∃ w ∈ Br T x, ∀ i < n, w i = z i) : z ∈ Br T x := by
  intro n
  obtain ⟨w, hw, e⟩ := h n
  have := hw n
  have h2 : ((List.range n).map fun i => (x i, w i)) = (List.range n).map fun i => (x i, z i) := by
    refine List.map_congr_left fun i hi => ?_
    rw [e i (List.mem_range.1 hi)]
  rwa [h2] at this

lemma leftmost_unique {T : Set (List (ℕ × ℕ × κ))} {x : Re} {z w : ℕ → ℕ × κ} (hz : Leftmost T x z)
    (hw : Leftmost T x w) : z = w := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := hz.2 w hw.1 n fun i hi => (ih i hi).symm
    have h2 := hw.2 z hz.1 n fun i hi => ih i hi
    rcases h1 with h1 | ⟨h1, h1'⟩
    · rcases h2 with h2 | ⟨h2, _⟩ <;> omega
    · rcases h2 with h2 | ⟨_, h2'⟩
      · omega
      · exact Prod.ext h1 (le_antisymm h1' h2')

/-- The branches which are leftmost at the first `n` places. -/
def Lm (T : Set (List (ℕ × ℕ × κ))) (x : Re) : ℕ → Set (ℕ → ℕ × κ)
  | 0 => Br T x
  | n + 1 => {z | z ∈ Lm T x n ∧ ∀ w ∈ Lm T x n, (z n).1 < (w n).1 ∨ ((z n).1 = (w n).1 ∧ (z n).2 ≤ (w n).2)}

lemma exists_leftmost [WellFoundedLT κ] {T : Set (List (ℕ × ℕ × κ))} {x : Re} (h : (Br T x).Nonempty) :
    ∃ z, Leftmost T x z := by
  have hne : ∀ n, (Lm T x n).Nonempty := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      obtain ⟨w1, h1, hm1⟩ := WellFounded.has_min (measure fun w : ℕ → ℕ × κ => (w n).1).wf (Lm T x n) ih
      obtain ⟨w2, ⟨h2, h2'⟩, hm2⟩ := WellFounded.has_min
        (InvImage.wf (fun w : ℕ → ℕ × κ => (w n).2) (wellFounded_lt (α := κ)))
        {w | w ∈ Lm T x n ∧ (w n).1 = (w1 n).1} ⟨w1, h1, rfl⟩
      refine ⟨w2, h2, fun w hw => ?_⟩
      have h3 : (w1 n).1 ≤ (w n).1 := not_lt.1 (hm1 w hw)
      rcases h3.lt_or_eq with h4 | h4
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, not_lt.1 (hm2 w ⟨hw, h4.symm⟩)⟩
  choose zz hzz using hne
  have hanti : ∀ m n, m ≤ n → Lm T x n ⊆ Lm T x m := by
    intro m n hmn
    induction hmn with
    | refl => exact subset_rfl
    | step _ ih => exact fun z hz => ih hz.1
  let z : ℕ → ℕ × κ := fun i => zz (i + 1) i
  have hval : ∀ i n, i < n → ∀ w ∈ Lm T x n, w i = z i := by
    intro i n hin w hw
    have h1 := (hanti (i + 1) n hin hw)
    have h2 := hzz (i + 1)
    have h3 := h1.2 _ h2.1
    have h4 := h2.2 _ h1.1
    rcases h3 with h3 | ⟨h3, h3'⟩
    · rcases h4 with h4 | ⟨h4, _⟩ <;> omega
    · rcases h4 with h4 | ⟨_, h4'⟩
      · omega
      · exact Prod.ext h3 (le_antisymm h3' h4')
  refine ⟨z, br_congr fun n => ⟨zz n, hanti 0 n (Nat.zero_le _) (hzz n), fun i hi => hval i n hi _ (hzz n)⟩,
    fun w hw n hn => ?_⟩
  have hmem : ∀ m ≤ n, w ∈ Lm T x m := by
    intro m
    induction m with
    | zero => exact fun _ => hw
    | succ m ih =>
      intro hm
      refine ⟨ih (by omega), fun v hv => ?_⟩
      rw [hn m (by omega)]
      exact (hzz (m + 1)).2 v hv
  exact (hzz (n + 1)).2 w (hmem n le_rfl)

lemma sel_proj {T : Set (List (ℕ × ℕ × κ))} {p : List Re} {y : Re} (h : Sel T p y) : Proj T (code p) y := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.1⟩

lemma sel_unique {T : Set (List (ℕ × ℕ × κ))} {p : List Re} {y y' : Re} (h : Sel T p y) (h' : Sel T p y') :
    y = y' := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  have := leftmost_unique hf hf'
  exact funext fun i => congrArg Prod.fst (congrFun this i)

lemma sel_exists [WellFoundedLT κ] {T : Set (List (ℕ × ℕ × κ))} {p : List Re} (h : ∃ y, Proj T (code p) y) :
    ∃ y, Sel T p y := by
  obtain ⟨y, f, hf⟩ := h
  obtain ⟨z, hz⟩ := exists_leftmost ⟨_, hf⟩
  exact ⟨fun i => (z i).1, fun i => (z i).2, hz⟩

lemma suslin_wins [WellFoundedLT κ] {T : Set (List (ℕ × ℕ × κ))} {e : ℕ} {q : List Re → Re → Prop} {W : Set (ℕ → Re)}
    (hT : ∀ p y, p.length % 2 = e → (q p y ↔ Proj T (code p) y)) (hq : QuasiWins e q W) : Wins e (Sel T) W := by
  have hsub : ∀ p y, p.length % 2 = e → Sel T p y → q p y := fun p y hp h => (hT p y hp).2 (sel_proj h)
  have hlive : ∀ p, Live e (Sel T) p → Live e q p := fun p h r y hr hl => hsub r y hl (h r y hr hl)
  have hex : ∀ p, Live e (Sel T) p → p.length % 2 = e → ∃ y, Sel T p y := by
    intro p h hp
    obtain ⟨y, hy⟩ := hq.1 p (hlive p h) hp
    exact sel_exists ⟨y, (hT p y hp).1 hy⟩
  refine ⟨⟨hex, fun a ha => hq.2 a fun n hn => hsub _ _ (by rwa [pos_len]) (ha n hn)⟩, fun p h hp => ?_⟩
  obtain ⟨y, hy⟩ := hex p h hp
  exact ⟨y, hy, fun y' hy' => sel_unique hy' hy⟩

end

section
variable {G : Set (List Re)} {e : ℕ}

lemma ranked_mono {α β : Ordinal.{0}} (h : α ≤ β) {p : List Re} (hp : Ranked G e α p) : Ranked G e β p := by
  rw [Ranked] at hp ⊢
  rcases hp with hp | ⟨h1, y, γ, h2, h3⟩ | ⟨h1, h2⟩
  · exact Or.inl hp
  · exact Or.inr (Or.inl ⟨h1, y, γ, h2.trans_le h, h3⟩)
  · refine Or.inr (Or.inr ⟨h1, fun y => ?_⟩)
    obtain ⟨γ, h3, h4⟩ := h2 y
    exact ⟨γ, h3.trans_le h, h4⟩

lemma ranked_of_G {α : Ordinal.{0}} {p : List Re} (h : ∃ r ∈ G, r <+: p) : Ranked G e α p := by
  rw [Ranked]; exact Or.inl h

lemma open_wins (h0 : ∃ α, Ranked G e α []) : QuasiWins e (Descend G e) (Reach G) := by
  have hlive : ∀ p, Live e (Descend G e) p → ∃ α, Ranked G e α p := by
    intro p
    induction p using List.reverseRecOn with
    | nil => exact fun _ => h0
    | append_singleton r y ih =>
      intro h
      rw [live_append] at h
      obtain ⟨α, hα⟩ := ih h.1
      have hG : (∃ s ∈ G, s <+: r) → ∃ α, Ranked G e α (r ++ [y]) := fun ⟨s, h1, h2⟩ =>
        ⟨0, ranked_of_G ⟨s, h1, h2.trans (List.prefix_append _ _)⟩⟩
      by_cases hr : r.length % 2 = e
      · rcases h.2 hr with h1 | ⟨β, h1, _⟩
        · exact hG h1
        · exact ⟨β, h1⟩
      · rw [Ranked] at hα
        rcases hα with h1 | ⟨h1, _⟩ | ⟨_, h1⟩
        · exact hG h1
        · exact absurd h1 hr
        · obtain ⟨β, _, h2⟩ := h1 y
          exact ⟨β, h2⟩
  refine ⟨fun p hp hl => ?_, fun a ha => ?_⟩
  · obtain ⟨α, hα, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Ordinal.{0})) {α | Ranked G e α p} (hlive p hp)
    have hα' := hα
    simp only [Set.mem_ofPred_eq] at hα'
    rw [Ranked] at hα'
    rcases hα' with h1 | ⟨_, y, β, h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨0, Or.inl h1⟩
    · exact ⟨y, Or.inr ⟨β, h2, fun h3 => hmin β h3 h1⟩⟩
    · exact absurd hl h1
  · by_contra hcon
    have hno : ∀ n, ¬ ∃ r ∈ G, r <+: pos a n := by
      rintro n ⟨r, h1, h2⟩
      obtain ⟨m, _, rfl⟩ := prefix_pos a n r h2
      exact hcon ⟨m, h1⟩
    have key : ∀ α : Ordinal.{0}, ∀ n, ¬ Ranked G e α (pos a n) := by
      intro α
      induction α using WellFoundedLT.induction with
      | _ α ih =>
        intro n hn
        by_cases hl : n % 2 = e
        · rcases ha n hl with h1 | ⟨β, h1, h2⟩
          · exact hno n h1
          · rw [← pos_succ] at h1
            refine ih β ?_ (n + 1) h1
            by_contra h3
            exact h2 (ranked_mono (not_lt.1 h3) hn)
        · rw [Ranked, pos_len] at hn
          rcases hn with h1 | ⟨h1, _⟩ | ⟨_, h1⟩
          · exact hno n h1
          · exact hl h1
          · obtain ⟨β, h2, h3⟩ := h1 (a n)
            rw [← pos_succ] at h3
            exact ih β h2 (n + 1) h3
    obtain ⟨α, hα⟩ := h0
    exact key α 0 (by simpa [pos] using hα)

lemma closed_wins (he : e < 2) (h0 : ¬ ∃ α, Ranked G e α []) : QuasiWins (1 - e) (Avoid G e) (Reach G)ᶜ := by
  have hlive : ∀ p, Live (1 - e) (Avoid G e) p → ¬ ∃ α, Ranked G e α p := by
    intro p
    induction p using List.reverseRecOn with
    | nil => exact fun _ => h0
    | append_singleton r y ih =>
      rintro h ⟨β, hβ⟩
      rw [live_append] at h
      by_cases hr : r.length % 2 = 1 - e
      · exact h.2 hr β hβ
      · refine ih h.1 ⟨Order.succ β, ?_⟩
        rw [Ranked]
        exact Or.inr (Or.inl ⟨by omega, y, β, Order.lt_succ β, hβ⟩)
  refine ⟨fun p hp hl => ?_, fun a ha => ?_⟩
  · by_contra hcon
    simp only [Avoid, not_exists, not_forall, not_not] at hcon
    choose β hβ using hcon
    refine hlive p hp ⟨Order.succ (⨆ y, β y), ?_⟩
    rw [Ranked]
    refine Or.inr (Or.inr ⟨by omega, fun y => ⟨β y, ?_, hβ y⟩⟩)
    exact Order.lt_succ_of_le (le_ciSup (Ordinal.bddAbove_of_small) y)
  · rintro ⟨n, hn⟩
    exact hlive _ (live_pos ha n) ⟨0, ranked_of_G ⟨_, hn, List.prefix_rfl⟩⟩

end

lemma head_pos (a : ℕ → Re) (n : ℕ) (hn : 0 < n) : (pos a n).headD 0 = a 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [pos, List.range_succ_eq_map]

lemma unif_iff (Q : Re → Re → Prop) (f : Re → Re) :
    Wins 1 (fun p y => y = f (p.headD 0)) {a | Q (a 0) (a 1)} ↔ ∀ x, Q x (f x) := by
  constructor
  · intro h x
    have := h.1.2 (fun n => if n % 2 = 1 then f x else x) fun n hn => by
      beta_reduce
      rw [head_pos _ _ (by omega)]
      simp [hn]
    simpa using this
  · intro h
    refine ⟨⟨fun p _ _ => ⟨_, rfl⟩, fun a ha => ?_⟩, fun p _ _ => ⟨_, rfl, fun y hy => hy⟩⟩
    have h1 := ha 1 rfl
    beta_reduce at h1
    rw [head_pos _ _ one_pos] at h1
    change Q (a 0) (a 1)
    rw [h1]
    exact h _

open Classical in
/-- The positions of a play against the relation `s` which starts with `x`. -/
noncomputable def move (s : List Re → Re → Prop) (x : Re) (p : List Re) : Re :=
  if h : p.length % 2 = 1 ∧ ∃ y, s p y then h.2.choose else x

noncomputable def run (s : List Re → Re → Prop) (x : Re) : ℕ → List Re
  | 0 => []
  | n + 1 => run s x n ++ [move s x (run s x n)]

lemma unif_of_wins {Q : Re → Re → Prop} {s : List Re → Re → Prop} (h : Wins 1 s {a | Q (a 0) (a 1)}) (x : Re) :
    ∃! y, s [x] y ∧ Q x y := by
  let a : ℕ → Re := fun n => move s x (run s x n)
  have hrun : ∀ n, pos a n = run s x n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pos_succ, ih]; rfl
  have hlen : ∀ n, (run s x n).length = n := fun n => by rw [← hrun, pos_len]
  have hstep : ∀ n, n % 2 = 1 → Live 1 s (run s x n) → s (run s x n) (a n) := by
    intro n hn hl
    have h1 := h.1.1 _ hl (by rwa [hlen])
    have h2 : (run s x n).length % 2 = 1 ∧ ∃ y, s (run s x n) y := ⟨by rwa [hlen], h1⟩
    change s _ (move s x (run s x n))
    rw [move, dif_pos h2]
    exact h2.2.choose_spec
  have hlive : ∀ n, Live 1 s (run s x n) := by
    intro n
    induction n with
    | zero => exact live_nil
    | succ n ih => exact live_append.2 ⟨ih, fun hl => hstep n (by rwa [hlen] at hl) ih⟩
  have hQ : Q (a 0) (a 1) := h.1.2 a fun n hn => by rw [hrun]; exact hstep n hn (hlive n)
  have ha0 : a 0 = x := by simp [a, run, move]
  have hr1 : run s x 1 = [x] := by rw [← hrun, pos_succ, ha0]; rfl
  have hs := hstep 1 rfl (hlive 1)
  have hl1 := hlive 1
  rw [hr1] at hs hl1
  rw [ha0] at hQ
  exact ⟨a 1, ⟨hs, hQ⟩, fun y hy => (h.2 [x] hl1 rfl).unique hy.1 hs⟩

theorem mainT : type_of% @OMA.S_mo_109925.main.{u} := by
  refine ⟨code_inj, fun κ _ _ T e q W hT hq => suslin_wins hT hq, fun G e he => ?_, fun Q =>
    ⟨unif_iff Q, fun s hs x => unif_of_wins hs x⟩⟩
  by_cases h0 : ∃ α, Ranked G e α []
  · exact Or.inl (open_wins h0)
  · exact Or.inr (closed_wins he h0)

end OMA.P_mo_109925

theorem OMA.solution : type_of% @OMA.S_mo_109925.main :=
  OMA.P_mo_109925.mainT
