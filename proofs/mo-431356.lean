import OMAStatements.S_mo_431356

open OMA.S_mo_431356 Ordinal

namespace OMA.P431356

/-! ### Diagonalization -/

lemma diag {ι X : Type} (hι : Cardinal.mk ι ≤ Cardinal.continuum) (P : ι → Set X)
    (hP : ∀ i, Cardinal.continuum ≤ Cardinal.mk (P i)) (E : Setoid X)
    (hE : ∀ x, {y | E y x}.Countable) :
    ∃ f : ι → X, (∀ i, f i ∈ P i) ∧ ∀ i j, i ≠ j → ¬ E (f i) (f j) := by
  obtain ⟨r, wo, hr⟩ := Cardinal.exists_ord_eq ι
  have key : ∀ (i : ι) (g : {j // r j i} → X), ∃ x ∈ P i, ∀ j, ¬ E x (g j) := by
    intro i g
    by_contra hcon
    push Not at hcon
    have hen : ∀ j, ∃ e : ℕ → X, {y | E y (g j)} = Set.range e := fun j =>
      (hE (g j)).exists_eq_range ⟨g j, E.refl _⟩
    choose e he using hen
    have hsub : P i ⊆ Set.range fun p : {j // r j i} × ℕ => e p.1 p.2 := by
      intro x hx
      obtain ⟨j, hj⟩ := hcon x hx
      have : x ∈ Set.range (e j) := by rw [← he j]; exact hj
      obtain ⟨n, hn⟩ := this
      exact ⟨(j, n), hn⟩
    have h1 := ((hP i).trans (Cardinal.mk_le_mk_of_subset hsub)).trans Cardinal.mk_range_le
    have h2 : Cardinal.mk {j // r j i} < Cardinal.continuum := by
      refine lt_of_lt_of_le ?_ hι
      have := Cardinal.card_typein_lt (r := r) i hr
      rwa [card_typein] at this
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat] at h1
    exact absurd h1 (not_le.2 (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum h2
      Cardinal.aleph0_lt_continuum))
  choose F hF1 hF2 using key
  have hwf : WellFounded r := IsWellFounded.wf
  let f : ι → X := hwf.fix fun i g => F i fun j => g j.1 j.2
  have hf : ∀ i, f i = F i fun j => f j.1 := fun i => hwf.fix_eq _ i
  refine ⟨f, fun i => by rw [hf]; exact hF1 _ _, ?_⟩
  have hlt : ∀ i j, r j i → ¬ E (f i) (f j) := by
    intro i j hj
    rw [hf i]
    exact hF2 i _ ⟨j, hj⟩
  intro i j hij
  rcases trichotomous_of r i j with h | h | h
  · exact fun h' => hlt j i h (E.symm h')
  · exact absurd h hij
  · exact hlt i j h


/-! ### Plays -/

section plays
variable {X : Type}

lemma pre_succ (x : ℕ → X) (n : ℕ) : pre x (n + 1) = pre x n ++ [x n] := by
  simp [pre, List.range_succ]

lemma pre_length (x : ℕ → X) (n : ℕ) : (pre x n).length = n := by simp [pre]

lemma pre_get (x : ℕ → X) {m n : ℕ} (h : m < n) : (pre x n)[m]? = some (x m) := by
  simp [pre, h]

lemma pre_eq_iff {x y : ℕ → X} {n : ℕ} : pre x n = pre y n ↔ ∀ m < n, x m = y m := by
  constructor
  · intro h m hm
    have := pre_get x hm
    rw [h, pre_get y hm] at this
    exact (Option.some.inj this).symm
  · intro h
    exact List.map_congr_left fun m hm => h m (List.mem_range.1 hm)

lemma pre_mono {x y : ℕ → X} {n m : ℕ} (h : pre x n = pre y n) (hm : m ≤ n) :
    pre x m = pre y m :=
  pre_eq_iff.2 fun k hk => pre_eq_iff.1 h k (by omega)

lemma exists_play (c : ℕ) (s : List X → X) (y : ℕ → X) :
    ∃ x, Follows c s x ∧ ∀ n, n % 2 ≠ c → x n = y (n / 2) := by
  let x : ℕ → X := fun n => @Nat.strongRec (fun _ => X) (fun n g =>
    if n % 2 = c then s ((List.range n).attach.map fun m => g m.1 (List.mem_range.1 m.2))
    else y (n / 2)) n
  have hx : ∀ n, x n = if n % 2 = c then s (pre x n) else y (n / 2) := by
    intro n
    show @Nat.strongRec (fun _ => X) _ n = _
    rw [Nat.strongRec_eq]
    split_ifs
    · congr 1
      unfold pre
      conv_rhs => rw [← List.attach_map_subtype_val (List.range n), List.map_map]
      rfl
    · rfl
  exact ⟨x, fun n hn => by rw [hx, if_pos hn], fun n hn => by rw [hx, if_neg hn]⟩

end plays

/-! ### Open determinacy on a tree -/

section tree
variable {Y : Type} (T : Set (List Y)) (B : (ℕ → Y) → Prop)

/-- Positions from which player I can force the open set `B`. -/
inductive W : List Y → Prop
  | hit (p) (h : ∀ y : ℕ → Y, (∀ n, pre y n ∈ T) → pre y p.length = p → B y) : W p
  | one (p : List Y) (hp : p.length % 2 = 0) (b : Y) (hb : p ++ [b] ∈ T) (h : W (p ++ [b])) : W p
  | two (p : List Y) (hp : p.length % 2 = 1) (h : ∀ b, p ++ [b] ∈ T → W (p ++ [b])) : W p

variable {T B}

lemma W.strategy (hext : ∀ p ∈ T, ∃ y, p ++ [y] ∈ T) (d : List Y → Y)
    (hd : ∀ p ∈ T, p ++ [d p] ∈ T) {p : List Y} (h : W T B p) :
    ∃ σ, Legal T 0 σ ∧ ∀ x : ℕ → Y, (∀ n, pre x n ∈ T) → pre x p.length = p →
      (∀ n, p.length ≤ n → n % 2 = 0 → x n = σ (pre x n)) → B x := by
  classical
  induction h with
  | hit p h => exact ⟨d, fun p hp _ => hd p hp, fun x hx hxp _ => h x hx hxp⟩
  | one p hp b hb h ih =>
    obtain ⟨σ, hσ, hw⟩ := ih
    refine ⟨fun q => if q = p then b else σ q, ?_, ?_⟩
    · intro q hq hq'
      by_cases hqp : q = p
      · subst hqp; simpa using hb
      · simpa [hqp] using hσ q hq hq'
    · intro x hx hxp hf
      have h0 := hf p.length le_rfl hp
      rw [hxp] at h0
      beta_reduce at h0
      rw [if_pos rfl] at h0
      refine hw x hx ?_ ?_
      · rw [List.length_append, List.length_singleton, pre_succ, hxp, h0]
      · intro n hn hn'
        rw [List.length_append, List.length_singleton] at hn
        have h1 := hf n (by omega) hn'
        beta_reduce at h1
        rwa [if_neg] at h1
        intro h2
        have := congrArg List.length h2
        rw [pre_length] at this
        omega
  | two p hp h ih =>
    choose! s hs1 hs2 using ih
    refine ⟨fun q => if h : ∃ b, p ++ [b] ∈ T ∧ q[p.length]? = some b then s h.choose q else d q,
      ?_, ?_⟩
    · intro q hq hq'
      beta_reduce
      split_ifs with hb
      · exact hs1 _ hb.choose_spec.1 q hq hq'
      · exact hd q hq
    · intro x hx hxp hf
      have hb : p ++ [x p.length] ∈ T := by
        have := hx (p.length + 1)
        rwa [pre_succ, hxp] at this
      refine hs2 _ hb x hx ?_ ?_
      · rw [List.length_append, List.length_singleton, pre_succ, hxp]
      · intro n hn hn'
        rw [List.length_append, List.length_singleton] at hn
        have h1 := hf n (by omega) hn'
        have h2 : ∃ b, p ++ [b] ∈ T ∧ (pre x n)[p.length]? = some b :=
          ⟨_, hb, pre_get x (by omega)⟩
        beta_reduce at h1
        rw [dif_pos h2] at h1
        have h3 : h2.choose = x p.length := by
          have h4 : (pre x n)[p.length]? = some (x p.length) := pre_get x (by omega)
          exact Option.some.inj (h2.choose_spec.2.symm.trans h4)
        rwa [h3] at h1

lemma gale_stewart (hnil : [] ∈ T) (hext : ∀ p ∈ T, ∃ y, p ++ [y] ∈ T)
    (hB : ∀ x : ℕ → Y, (∀ n, pre x n ∈ T) → B x → ∃ n, ∀ y : ℕ → Y, (∀ n, pre y n ∈ T) →
      pre y n = pre x n → B y) :
    (∃ σ, Legal T 0 σ ∧ ∀ x : ℕ → Y, (∀ n, pre x n ∈ T) → Follows 0 σ x → B x) ∨
    (∃ τ, Legal T 1 τ ∧ ∀ x : ℕ → Y, (∀ n, pre x n ∈ T) → Follows 1 τ x → ¬ B x) := by
  classical
  obtain ⟨y0, -⟩ := hext [] hnil
  let d : List Y → Y := fun p => if h : ∃ y, p ++ [y] ∈ T then h.choose else y0
  have hd : ∀ p ∈ T, p ++ [d p] ∈ T := by
    intro p hp
    simp only [d, dif_pos (hext p hp)]
    exact (hext p hp).choose_spec
  by_cases h : W T B []
  · obtain ⟨σ, hσ, hw⟩ := h.strategy hext d hd
    exact Or.inl ⟨σ, hσ, fun x hx hf => hw x hx rfl fun n _ hn => hf n hn⟩
  · right
    refine ⟨fun q => if h : ∃ b, q ++ [b] ∈ T ∧ ¬ W T B (q ++ [b]) then h.choose else d q, ?_, ?_⟩
    · intro q hq _
      beta_reduce
      split_ifs with hb
      · exact hb.choose_spec.1
      · exact hd q hq
    · intro x hx hf hBx
      have key : ∀ n, ¬ W T B (pre x n) := by
        intro n
        induction n with
        | zero => exact h
        | succ n ih =>
          have hmem := hx (n + 1)
          rw [pre_succ] at hmem ⊢
          rcases Nat.mod_two_eq_zero_or_one n with hn | hn
          · exact fun h1 => ih (.one _ (by rwa [pre_length]) _ hmem h1)
          · have h1 : ∃ b, pre x n ++ [b] ∈ T ∧ ¬ W T B (pre x n ++ [b]) := by
              by_contra hcon
              push Not at hcon
              exact ih (.two _ (by rwa [pre_length]) hcon)
            have h2 := hf n hn
            beta_reduce at h2
            rw [dif_pos h1] at h2
            rw [h2]
            exact h1.choose_spec.2
      obtain ⟨n, hn⟩ := hB x hx hBx
      exact key n (.hit _ fun y hy hyp => hn y hy (by rwa [pre_length] at hyp))

end tree

/-! ### Coverings -/

lemma exists_image (C : Covering) (x : ℕ → C.Y) (hx : ∀ n, pre x n ∈ C.T) :
    ∃ z : ℕ → ℕ, ∀ n, C.proj (pre x n) = pre z n := by
  have h1 : ∀ n, ∃ m, C.proj (pre x (n + 1)) = C.proj (pre x n) ++ [m] := by
    intro n
    have := hx (n + 1)
    rw [pre_succ] at this ⊢
    exact C.proj_append _ _ this
  choose z hz using h1
  refine ⟨z, fun n => ?_⟩
  induction n with
  | zero => exact C.proj_nil
  | succ n ih => rw [hz, ih, pre_succ]

lemma image_unique {z w : ℕ → ℕ} (h : ∀ n, pre z n = pre w n) : z = w :=
  funext fun n => pre_eq_iff.1 (h (n + 1)) n (Nat.lt_succ_self n)

lemma determined_of_unravelable {A : Set (ℕ → ℕ)} (h : Unravelable A) : Determined A := by
  obtain ⟨C, hC⟩ := h
  rcases gale_stewart (T := C.T)
    (B := fun x => ∀ z : ℕ → ℕ, (∀ n, C.proj (pre x n) = pre z n) → z ∈ A) C.nil_mem C.extend
    (by
      intro x hx hB
      obtain ⟨n, hn⟩ := hC x hx
      obtain ⟨z, hz⟩ := exists_image C x hx
      exact ⟨n, fun y hy hyx w hw => (hn y hy hyx z w hz hw).1 (hB z hz)⟩) with
    ⟨σ, hσ, hw⟩ | ⟨τ, hτ, hw⟩
  · left
    refine ⟨C.lift 0 σ, fun z hz => ?_⟩
    obtain ⟨x, hx, hf, hxz⟩ := C.lift_play 0 (by omega) σ hσ z hz
    exact hw x hx hf z hxz
  · right
    refine ⟨C.lift 1 τ, fun z hz hzA => ?_⟩
    obtain ⟨x, hx, hf, hxz⟩ := C.lift_play 1 (by omega) τ hτ z hz
    refine hw x hx hf fun w hw' => ?_
    have : z = w := image_unique fun n => by rw [← hxz n, hw' n]
    rwa [← this]

lemma clopen_decided {C : Set (ℕ → ℕ)} (hC : IsClopen C) (z : ℕ → ℕ) :
    ∃ n, ∀ w : ℕ → ℕ, pre w n = pre z n → (z ∈ C ↔ w ∈ C) := by
  have key : ∀ U : Set (ℕ → ℕ), IsOpen U → z ∈ U → ∃ n, ∀ w : ℕ → ℕ, pre w n = pre z n → w ∈ U := by
    intro U hU hz
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hU z hz
    refine ⟨I.sup id + 1, fun w hw => hsub fun i hi => ?_⟩
    have hi' : i ≤ I.sup id := Finset.le_sup (f := id) hi
    rw [pre_eq_iff.1 hw i (by omega)]
    exact (hu i hi).2
  by_cases hz : z ∈ C
  · obtain ⟨n, hn⟩ := key C hC.isOpen hz
    exact ⟨n, fun w hw => iff_of_true hz (hn w hw)⟩
  · obtain ⟨n, hn⟩ := key Cᶜ hC.compl.isOpen hz
    exact ⟨n, fun w hw => iff_of_false hz (hn w hw)⟩

def idCov : Covering where
  Y := ℕ
  T := Set.univ
  nil_mem := trivial
  of_append := fun _ _ _ => trivial
  extend := fun _ _ => ⟨0, trivial⟩
  proj := id
  proj_nil := rfl
  proj_append := fun _ y _ => ⟨y, rfl⟩
  lift := fun _ σ => σ
  lift_local := fun _ _ _ _ _ _ _ h q hq hq' => h q trivial hq hq'
  lift_play := fun _ _ _ _ z hz => ⟨z, fun _ => trivial, hz, fun _ => rfl⟩

lemma unravelable_clopen {C : Set (ℕ → ℕ)} (hC : IsClopen C) : Unravelable C := by
  refine ⟨idCov, fun x _ => ?_⟩
  obtain ⟨n, hn⟩ := clopen_decided hC x
  refine ⟨n, fun y _ hyx z w hz hw => ?_⟩
  have h1 : x = z := image_unique hz
  have h2 : y = w := image_unique hw
  rw [← h1, ← h2]
  exact hn y hyx

lemma unravelable_inter {A C : Set (ℕ → ℕ)} (hC : IsClopen C) (hA : Unravelable A) :
    Unravelable (A ∩ C) := by
  obtain ⟨D, hD⟩ := hA
  refine ⟨D, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hD x hx
  obtain ⟨z0, hz0⟩ := exists_image D x hx
  obtain ⟨m, hm⟩ := clopen_decided hC z0
  refine ⟨max n m, fun y hy hyx z w hz hw => ?_⟩
  have h1 : z0 = z := image_unique fun k => by rw [← hz0 k, hz k]
  subst h1
  have h2 := hn y hy (pre_mono hyx (le_max_left _ _)) z0 w hz hw
  have h3 := hm w (by rw [← hz, ← hw, pre_mono hyx (le_max_right _ _)])
  exact and_congr h2 h3

lemma unravelable_compl {A : Set (ℕ → ℕ)} (hA : Unravelable A) : Unravelable Aᶜ := by
  obtain ⟨D, hD⟩ := hA
  refine ⟨D, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hD x hx
  exact ⟨n, fun y hy hyx z w hz hw => not_congr (hn y hy hyx z w hz hw)⟩

/-! ### An undetermined set -/

lemma card_follows (c : ℕ) (hc : c < 2) (s : List ℕ → ℕ) :
    Cardinal.continuum ≤ Cardinal.mk {x : ℕ → ℕ | Follows c s x} := by
  choose g hg1 hg2 using exists_play c s
  have : Cardinal.mk (ℕ → ℕ) = Cardinal.continuum := by simp
  rw [← this]
  refine Cardinal.mk_le_of_injective (f := fun y => (⟨g y, hg1 y⟩ : {x | Follows c s x})) ?_
  intro y y' h
  have h' : g y = g y' := congrArg Subtype.val h
  funext m
  have h1 : (2 * m + (1 - c)) % 2 ≠ c := by omega
  have h2 : (2 * m + (1 - c)) / 2 = m := by omega
  have h3 := hg2 y _ h1
  have h4 := hg2 y' _ h1
  rw [h2] at h3 h4
  rw [← h3, ← h4, h']

lemma exists_undetermined : ∃ N : Set (ℕ → ℕ), ¬ Determined N := by
  have hcard : Cardinal.mk ((List ℕ → ℕ) ⊕ (List ℕ → ℕ)) ≤ Cardinal.continuum := by
    simp
  obtain ⟨f, hf1, hf2⟩ := diag hcard
    (Sum.elim (fun s => {x | Follows 0 s x}) (fun s => {x | Follows 1 s x}))
    (by rintro (s | s); exacts [card_follows 0 (by omega) s, card_follows 1 (by omega) s]) ⊥
    (fun x => (Set.countable_singleton x).mono fun y hy => hy)
  refine ⟨{x | ∃ s, x = f (Sum.inr s)}, ?_⟩
  rintro (⟨s, hs⟩ | ⟨s, hs⟩)
  · obtain ⟨t, ht⟩ := hs _ (hf1 (Sum.inl s))
    exact hf2 (Sum.inl s) (Sum.inr t) (by simp) ht
  · exact hs _ (hf1 (Sum.inr s)) ⟨s, rfl⟩

/-- The play that starts with `a`, `b` and continues with `y`. -/
def cc (a b : ℕ) (y : ℕ → ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | n + 2 => y n

lemma pre_cc (a b : ℕ) (y : ℕ → ℕ) (n : ℕ) : pre (cc a b y) (n + 2) = a :: b :: pre y n := by
  unfold pre
  rw [List.range_succ_eq_map, List.range_succ_eq_map]
  simp [Function.comp_def, cc]

lemma follows_cc {c : ℕ} {σ : List ℕ → ℕ} {a b : ℕ} {y : ℕ → ℕ} (h0 : 0 = c → a = σ [])
    (h1 : 1 = c → b = σ [a]) (h : Follows c (fun q => σ (a :: b :: q)) y) :
    Follows c σ (cc a b y) := by
  intro n hn
  match n with
  | 0 => exact h0 hn
  | 1 => exact h1 hn
  | n + 2 =>
    rw [pre_cc]
    exact h n (by omega)

lemma undetermined_shift {N : Set (ℕ → ℕ)} (hN : ¬ Determined N) :
    ¬ Determined {x | x 0 = 1 ∧ (fun n => x (n + 2)) ∈ N} := by
  rintro (⟨σ, hσ⟩ | ⟨τ, hτ⟩)
  · refine hN (Or.inl ⟨fun q => σ (1 :: 0 :: q), fun y hy => ?_⟩)
    have h1 : 1 = σ [] := by
      obtain ⟨x, hx, -⟩ := exists_play 0 σ (fun _ => 0)
      have h2 := hx 0 rfl
      rw [(hσ x hx).1] at h2
      exact h2
    exact (hσ _ (follows_cc (fun _ => h1) (by omega) hy)).2
  · refine hN (Or.inr ⟨fun q => τ (1 :: τ [1] :: q), fun y hy hyN => ?_⟩)
    exact hτ _ (follows_cc (a := 1) (b := τ [1]) (by omega) (fun _ => rfl) hy) ⟨rfl, hyN⟩

end OMA.P431356

open OMA.P431356

theorem OMA.solution : type_of% @OMA.S_mo_431356.main := by
  refine ⟨fun A => determined_of_unravelable, fun C hC => ⟨unravelable_clopen hC, fun A hA =>
    ⟨unravelable_inter hC hA, unravelable_compl hA⟩⟩, ?_⟩
  obtain ⟨N, hN⟩ := exists_undetermined
  set N' : Set (ℕ → ℕ) := {x | x 0 = 1 ∧ (fun n => x (n + 2)) ∈ N} with hN'
  have h1 : IsClopen {x : ℕ → ℕ | x 0 = 1} :=
    (isClopen_discrete ({1} : Set ℕ)).preimage (continuous_apply 0)
  have h2 : (N' ∪ {x | x 0 = 0}) ∩ {x : ℕ → ℕ | x 0 = 1} = N' := by
    ext x
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · have h3 : x 0 = 0 := h
        have h4 : x 0 = 1 := h'
        omega
    · exact fun h => ⟨Or.inl h, h.1⟩
  have h3 : ¬ Determined ((N' ∪ {x | x 0 = 0}) ∩ {x : ℕ → ℕ | x 0 = 1}) := by
    rw [h2]; exact undetermined_shift hN
  exact ⟨N' ∪ {x | x 0 = 0}, {x | x 0 = 1},
    Or.inl ⟨fun _ => 0, fun x hx => Or.inr (hx 0 rfl)⟩, h1, h3,
    fun h => h3 (determined_of_unravelable (unravelable_inter h1 h))⟩
