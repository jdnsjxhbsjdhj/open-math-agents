import OMAStatements.S_mo_163524

open OMA.S_mo_163524

namespace U163524

def cut (x : ℕ → ℕ) (k : ℕ) : ℕ := (∑ i ∈ Finset.range (k + 1), x i) + k

def cnt (c : ℕ → ℕ) (m : ℕ) : ℕ := ((Finset.range (m + 1)).filter (fun k => c k ≤ m)).card

def S (c : ℕ → ℕ) : Set ℕ := {m | Even (cnt c m)}

def moves (c : ℕ → ℕ) (k : ℕ) : ℕ := if k = 0 then c 0 else c k - c (k - 1) - 1

def skip (j : ℕ) (c : ℕ → ℕ) (k : ℕ) : ℕ := if k < j then c k else c (k + 1)

lemma cut_succ (x : ℕ → ℕ) (k : ℕ) : cut x (k + 1) = cut x k + x (k + 1) + 1 := by
  unfold cut
  rw [Finset.sum_range_succ _ (k + 1)]
  omega

lemma cut_moves (c : ℕ → ℕ) (hc : ∀ n, c n < c (n + 1)) : cut (moves c) = c := by
  funext k
  induction k with
  | zero => simp [cut, moves]
  | succ k ih =>
    rw [cut_succ, ih]
    have h := hc k
    have : moves c (k + 1) = c (k + 1) - c k - 1 := by simp [moves]
    omega

lemma skip_mono (j : ℕ) (c : ℕ → ℕ) (hc : ∀ n, c n < c (n + 1)) :
    ∀ n, skip j c n < skip j c (n + 1) := by
  intro n
  have hmono := strictMono_nat_of_lt_succ hc
  unfold skip
  split_ifs <;> exact hmono (by omega)

lemma le_apply (c : ℕ → ℕ) (hc : ∀ n, c n < c (n + 1)) (n : ℕ) : n ≤ c n :=
  (strictMono_nat_of_lt_succ hc).le_apply

lemma cnt_skip (j : ℕ) (c : ℕ → ℕ) (hc : ∀ n, c n < c (n + 1)) (m : ℕ) (hm : c j ≤ m) :
    cnt c m = cnt (skip j c) m + 1 := by
  have h1 : j ≤ m := le_trans (le_apply c hc j) hm
  have himg : (Finset.range (m + 1)).filter (fun k => c k ≤ m)
      = insert j (((Finset.range (m + 1)).filter (fun k => skip j c k ≤ m)).image
          (fun k => if k < j then k else k + 1)) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hci⟩
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inr ⟨i, ⟨hi, by simpa [skip, h] using hci⟩, by simp [h]⟩
      · exact Or.inl h
      · have e : ¬ i - 1 < j := by omega
        have e2 : i - 1 + 1 = i := by omega
        refine Or.inr ⟨i - 1, ⟨by omega, ?_⟩, ?_⟩
        · simp only [skip, if_neg e, e2]
          exact hci
        · rw [if_neg e, e2]
    · rintro (rfl | ⟨k, ⟨hk1, hk⟩, rfl⟩)
      · exact ⟨by omega, hm⟩
      by_cases h : k < j
      · rw [if_pos h]
        exact ⟨hk1, by simpa [skip, h] using hk⟩
      · rw [if_neg h]
        have hk' : c (k + 1) ≤ m := by simpa [skip, h] using hk
        have := le_apply c hc (k + 1)
        exact ⟨by omega, hk'⟩
  unfold cnt
  rw [himg, Finset.card_insert_of_notMem, Finset.card_image_of_injective]
  · intro a b hab
    by_cases ha : a < j <;> by_cases hb : b < j <;> simp [ha, hb] at hab <;> omega
  · intro h
    rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
    by_cases hk0 : k < j
    · rw [if_pos hk0] at hk
      omega
    · rw [if_neg hk0] at hk
      omega

lemma parity (j : ℕ) (c : ℕ → ℕ) (hc : ∀ n, c n < c (n + 1)) (m : ℕ) (hm : c j ≤ m) :
    m ∈ S c ↔ m ∉ S (skip j c) := by
  simp only [S, Set.mem_ofPred_eq]
  rw [cnt_skip j c hc m hm, Nat.even_add_one]

lemma not_both (U : Ultrafilter ℕ) (hU : ∀ a : ℕ, U ≠ pure a) (j : ℕ) (c : ℕ → ℕ)
    (hc : ∀ n, c n < c (n + 1)) (h : S c ∈ U ↔ S (skip j c) ∈ U) : False := by
  have hfin : ∀ s : Set ℕ, s.Finite → s ∉ U := by
    intro s hs hmem
    obtain ⟨a, _, ha⟩ := Ultrafilter.eq_pure_of_finite_mem hs hmem
    exact hU a ha
  have hlow : {m | m < c j}ᶜ ∈ U :=
    Ultrafilter.compl_mem_iff_notMem.mpr (hfin _ (Set.finite_lt_nat (c j)))
  by_cases hS : S c ∈ U
  · have hT := h.mp hS
    have : (S c ∩ S (skip j c)) ∩ {m | m < c j}ᶜ ∈ U :=
      Filter.inter_mem (Filter.inter_mem hS hT) hlow
    obtain ⟨m, ⟨h1, h2⟩, h3⟩ := Ultrafilter.nonempty_of_mem this
    have h3' : c j ≤ m := by simpa using h3
    exact (parity j c hc m h3').mp h1 h2
  · have hT : S (skip j c) ∉ U := fun t => hS (h.mpr t)
    have : ((S c)ᶜ ∩ (S (skip j c))ᶜ) ∩ {m | m < c j}ᶜ ∈ U :=
      Filter.inter_mem (Filter.inter_mem (Ultrafilter.compl_mem_iff_notMem.mpr hS)
        (Ultrafilter.compl_mem_iff_notMem.mpr hT)) hlow
    obtain ⟨m, ⟨h1, h2⟩, h3⟩ := Ultrafilter.nonempty_of_mem this
    have h3' : c j ≤ m := by simpa using h3
    exact h1 ((parity j c hc m h3').mpr h2)

/-- Course-of-values recursion on finite prefixes. -/
def pref (f : List ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => pref f n ++ [f (pref f n)]

def seq (f : List ℕ → ℕ) (n : ℕ) : ℕ := f (pref f n)

lemma pref_eq (f : List ℕ → ℕ) (n : ℕ) : pref f n = (List.range n).map (seq f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, ← ih]
    rfl

lemma getD_pref (f : List ℕ → ℕ) (n i : ℕ) (h : i < n) : (pref f n).getD i 0 = seq f i := by
  rw [pref_eq]
  simp [List.getD_eq_getElem?_getD, h]

lemma moves_congr (c d : ℕ → ℕ) (k : ℕ) (h : ∀ i ≤ k, c i = d i) : moves c k = moves d k := by
  unfold moves
  split
  · exact h 0 (Nat.zero_le _)
  · rw [h k le_rfl, h (k - 1) (Nat.sub_le _ _)]

lemma hist (c d : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, c i = d i) :
    (List.range n).map (moves c) = (List.range n).map (moves d) := by
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  exact moves_congr c d k (fun i hi => h i (by omega))

lemma moves_eq (c : ℕ → ℕ) (k v : ℕ) (h : c (k + 1) = c k + 1 + v) : moves c (k + 1) = v := by
  have : moves c (k + 1) = c (k + 1) - c k - 1 := by simp [moves]
  omega

lemma no_I (U : Ultrafilter ℕ) (hU : ∀ a : ℕ, U ≠ pure a) (σ : List ℕ → ℕ)
    (hσ : ∀ x : ℕ → ℕ, (∀ n, x (2 * n) = σ ((List.range (2 * n)).map x)) →
      S (cut x) ∈ U) : False := by
  let f : List ℕ → ℕ := fun l =>
    if l.length = 0 then σ []
    else l.getD (l.length - 1) 0 + 1 +
      (if l.length = 1 then 0
       else if l.length % 2 = 1 then
         σ ((List.range (l.length - 1)).map (moves (skip 1 (fun i => l.getD i 0))))
       else σ ((List.range l.length).map (moves (fun i => l.getD i 0))))
  let d := seq f
  have hlen : ∀ n, (pref f n).length = n := by
    intro n
    simp [pref_eq]
  have d0 : d 0 = σ [] := by simp [d, seq, f, pref]
  have dstep : ∀ m, d (m + 1) = d m + 1 +
      (if m = 0 then 0
       else if m % 2 = 0 then σ ((List.range m).map (moves (skip 1 d)))
       else σ ((List.range (m + 1)).map (moves d))) := by
    intro m
    have hget : (pref f (m + 1)).getD m 0 = d m := getD_pref f (m + 1) m (by omega)
    change f (pref f (m + 1)) = _
    simp only [f, hlen, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero m), hget]
    congr 1
    by_cases h0 : m = 0
    · simp [h0]
    rw [if_neg (by omega : m + 1 ≠ 1), if_neg h0]
    by_cases he : m % 2 = 0
    · rw [if_pos (by omega : (m + 1) % 2 = 1), if_pos he]
      congr 1
      apply hist
      intro i hi
      unfold skip
      split
      · exact getD_pref f _ _ (by omega)
      · exact getD_pref f _ _ (by omega)
    · rw [if_neg (by omega : ¬ (m + 1) % 2 = 1), if_neg he]
      congr 1
      apply hist
      intro i hi
      exact getD_pref f _ _ hi
  have hd : ∀ n, d n < d (n + 1) := by
    intro n
    rw [dstep n]
    omega
  have hx : S (cut (moves d)) ∈ U := by
    apply hσ
    intro n
    cases n with
    | zero => simpa [moves] using d0
    | succ n =>
      have e : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [e]
      apply moves_eq
      rw [dstep (2 * n + 1), if_neg (by omega), if_neg (by omega)]
  have hy : S (cut (moves (skip 1 d))) ∈ U := by
    apply hσ
    intro n
    cases n with
    | zero => simpa [moves, skip] using d0
    | succ n =>
      have e : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [e]
      apply moves_eq
      have a1 : skip 1 d (2 * n + 1 + 1) = d (2 * n + 2 + 1) := by
        unfold skip
        rw [if_neg (by omega)]
      have a2 : skip 1 d (2 * n + 1) = d (2 * n + 2) := by
        unfold skip
        rw [if_neg (by omega)]
      rw [a1, a2, dstep (2 * n + 2), if_neg (by omega), if_pos (by omega)]
  rw [cut_moves d hd] at hx
  rw [cut_moves _ (skip_mono 1 d hd)] at hy
  exact not_both U hU 1 d hd ⟨fun _ => hy, fun _ => hx⟩

lemma no_II (U : Ultrafilter ℕ) (hU : ∀ a : ℕ, U ≠ pure a) (τ : List ℕ → ℕ)
    (hτ : ∀ x : ℕ → ℕ, (∀ n, x (2 * n + 1) = τ ((List.range (2 * n + 1)).map x)) →
      S (cut x) ∉ U) : False := by
  let f : List ℕ → ℕ := fun l =>
    if l.length = 0 then 0
    else l.getD (l.length - 1) 0 + 1 +
      (if l.length % 2 = 1 then
         τ ((List.range l.length).map (moves (fun i => l.getD i 0)))
       else τ ((List.range (l.length - 1)).map (moves (skip 0 (fun i => l.getD i 0)))))
  let d := seq f
  have hlen : ∀ n, (pref f n).length = n := by
    intro n
    simp [pref_eq]
  have dstep : ∀ m, d (m + 1) = d m + 1 +
      (if m % 2 = 0 then τ ((List.range (m + 1)).map (moves d))
       else τ ((List.range m).map (moves (skip 0 d)))) := by
    intro m
    have hget : (pref f (m + 1)).getD m 0 = d m := getD_pref f (m + 1) m (by omega)
    change f (pref f (m + 1)) = _
    simp only [f, hlen, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero m), hget]
    congr 1
    by_cases he : m % 2 = 0
    · rw [if_pos (by omega : (m + 1) % 2 = 1), if_pos he]
      congr 1
      apply hist
      intro i hi
      exact getD_pref f _ _ hi
    · rw [if_neg (by omega : ¬ (m + 1) % 2 = 1), if_neg he]
      congr 1
      apply hist
      intro i hi
      unfold skip
      split
      · exact getD_pref f _ _ (by omega)
      · exact getD_pref f _ _ (by omega)
  have hd : ∀ n, d n < d (n + 1) := by
    intro n
    rw [dstep n]
    omega
  have hx : S (cut (moves d)) ∉ U := by
    apply hτ
    intro n
    apply moves_eq
    rw [dstep (2 * n), if_pos (by omega)]
  have hy : S (cut (moves (skip 0 d))) ∉ U := by
    apply hτ
    intro n
    apply moves_eq
    have a1 : ∀ k, skip 0 d k = d (k + 1) := fun k => by simp [skip]
    rw [a1, a1, dstep (2 * n + 1), if_neg (by omega)]
  rw [cut_moves d hd] at hx
  rw [cut_moves _ (skip_mono 0 d hd)] at hy
  exact not_both U hU 0 d hd ⟨fun t => absurd t hx, fun t => absurd t hy⟩

lemma main_proof (U : Ultrafilter ℕ) :
    ((∃ σ : List ℕ → ℕ, ∀ x : ℕ → ℕ,
        (∀ n, x (2 * n) = σ ((List.range (2 * n)).map x)) → S (cut x) ∈ U) ∨
      (∃ τ : List ℕ → ℕ, ∀ x : ℕ → ℕ,
        (∀ n, x (2 * n + 1) = τ ((List.range (2 * n + 1)).map x)) → S (cut x) ∉ U)) ↔
    ∃ a : ℕ, U = pure a := by
  constructor
  · intro h
    by_contra hne
    have hU : ∀ a : ℕ, U ≠ pure a := fun a ha => hne ⟨a, ha⟩
    rcases h with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
    · exact no_I U hU σ hσ
    · exact no_II U hU τ hτ
  · rintro ⟨a, rfl⟩
    left
    refine ⟨fun _ => a + 1, fun x hx => ?_⟩
    have h0 : x 0 = a + 1 := by simpa using hx 0
    have hc : ∀ k, a < cut x k := by
      intro k
      induction k with
      | zero => simp [cut, h0]
      | succ k ih =>
        rw [cut_succ]
        omega
    have : cnt (cut x) a = 0 := by
      unfold cnt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _
      have := hc k
      omega
    change a ∈ S (cut x)
    simp [S, this]

end U163524


namespace P163524

open U163524 (seq pref pref_eq)

theorem seq_eq (f : List ℕ → ℕ) (n : ℕ) : seq f n = f ((List.range n).map (seq f)) := by
  conv_lhs => unfold seq
  rw [pref_eq]

/-- the two options offered by the first player -/
def opt (a b : ℕ) (r : ℕ) : ℕ := if r = 0 then a else if b = a then a + 1 else b

def dec (m : ℕ) : List ℕ × ℕ × ℕ := Denumerable.ofNat (List ℕ × ℕ × ℕ) m

/-- the block added by one round -/
def block (m r : ℕ) : List ℕ := (dec m).1 ++ [opt (dec m).2.1 (dec m).2.2 r]

/-- the finite sequence built after k rounds -/
def R (x : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => R x k ++ block (x (2 * k)) (x (2 * k + 1))

/-- the real built in a play -/
def phi (x : ℕ → ℕ) (i : ℕ) : ℕ := (R x (i + 1)).getD i 0

theorem R_congr {x y : ℕ → ℕ} {k : ℕ} (h : ∀ i < 2 * k, x i = y i) : R x k = R y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [R]
    rw [ih fun i hi => h i (by omega), h (2 * k) (by omega), h (2 * k + 1) (by omega)]

theorem le_length (x : ℕ → ℕ) (k : ℕ) : k ≤ (R x k).length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => simp only [R, block, List.length_append, List.length_singleton]; omega

theorem R_pre (x : ℕ → ℕ) {k l : ℕ} (h : k ≤ l) : R x k <+: R x l := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (List.prefix_append _ _)

theorem getD_of_prefix {s t : List ℕ} (h : s <+: t) {i : ℕ} (hi : i < s.length) :
    t.getD i 0 = s.getD i 0 := by
  obtain ⟨u, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

theorem phi_eq (x : ℕ → ℕ) (k i : ℕ) (hi : i < (R x k).length) : phi x i = (R x k).getD i 0 := by
  unfold phi
  rcases le_total k (i + 1) with h | h
  · exact getD_of_prefix (R_pre x h) hi
  · exact (getD_of_prefix (R_pre x h) (le_length x (i + 1))).symm

theorem continuous_of_local {X : Type} [TopologicalSpace X] [DiscreteTopology X]
    (F : (ℕ → X) → (ℕ → ℕ)) (N : ℕ → ℕ)
    (h : ∀ i x y, (∀ j < N i, x j = y j) → F x i = F y i) : Continuous F := by
  refine continuous_pi fun i => ?_
  refine continuous_def.2 fun U _ => ?_
  refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
  refine ⟨⋂ j ∈ Finset.range (N i), {y | y j = x j}, ?_, ?_, ?_⟩
  · intro y hy
    have : F y i = F x i := h i y x fun j hj => by
      have := Set.mem_iInter₂.1 hy j (Finset.mem_range.2 hj)
      exact this
    simpa [this] using hx
  · refine isOpen_biInter_finset fun j _ => ?_
    exact (isOpen_discrete ({x j} : Set X)).preimage (continuous_apply (A := fun _ : ℕ => X) j)
  · exact Set.mem_iInter₂.2 fun j _ => rfl

theorem continuous_phi : Continuous phi := by
  refine continuous_of_local phi (fun i => 2 * (i + 1)) fun i x y h => ?_
  unfold phi
  rw [R_congr h]

theorem range_map_congr {x y : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, x i = y i) :
    (List.range n).map x = (List.range n).map y :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

theorem opt_ne (a b : ℕ) : opt a b 0 ≠ opt a b 1 := by
  unfold opt
  split_ifs <;> simp_all <;> omega

/-- the entry chosen in round k -/
theorem R_last (x : ℕ → ℕ) (k : ℕ) :
    phi x ((R x k).length + (dec (x (2 * k))).1.length) =
      opt (dec (x (2 * k))).2.1 (dec (x (2 * k))).2.2 (x (2 * k + 1)) := by
  rw [phi_eq x (k + 1) _ (by simp [R, block])]
  simp only [R, block]
  rw [← List.append_assoc, List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem perfect_of_I {A : Set (ℕ → ℕ)} (σ : List ℕ → ℕ)
    (hσ : ∀ x : ℕ → ℕ, (∀ n, x (2 * n) = σ ((List.range (2 * n)).map x)) → phi x ∈ A) :
    HasPerfectSubset A := by
  let f : (ℕ → Bool) → List ℕ → ℕ := fun z l =>
    if l.length % 2 = 0 then σ l else if z (l.length / 2) then 0 else 1
  let X : (ℕ → Bool) → ℕ → ℕ := fun z => seq (f z)
  have hev : ∀ z n, X z (2 * n) = σ ((List.range (2 * n)).map (X z)) := by
    intro z n
    simp only [X]
    rw [seq_eq]
    simp only [f, List.length_map, List.length_range]
    rw [if_pos (by omega)]
  have hodd : ∀ z n, X z (2 * n + 1) = if z n then 0 else 1 := by
    intro z n
    simp only [X]
    rw [seq_eq]
    simp only [f, List.length_map, List.length_range]
    rw [if_neg (by omega)]
    have : (2 * n + 1) / 2 = n := by omega
    rw [this]
  have hloc : ∀ n, ∀ z z', (∀ j < n, z j = z' j) → ∀ i < 2 * n + 1, X z i = X z' i := by
    intro n z z' h i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
      · rw [hev, hev, range_map_congr fun j hj => ih j hj (by omega)]
      · rw [hodd, hodd, h k (by omega)]
  refine ⟨fun z => phi (X z), ?_, ?_, fun z => hσ _ (hev z)⟩
  · refine continuous_of_local _ (fun i => i + 1) fun i z z' h => ?_
    unfold phi
    rw [R_congr fun j hj => hloc (i + 1) z z' h j (by omega)]
  · intro z z' hzz
    funext n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h1 := hloc n z z' ih
      have h2 := R_last (X z) n
      have h3 := R_last (X z') n
      have hzz' : phi (X z) = phi (X z') := hzz
      rw [← h1 (2 * n) (by omega), ← R_congr (k := n) fun j hj => h1 j (by omega), ← hzz', h2,
        hodd, hodd] at h3
      by_contra hne
      have h4 := opt_ne (dec (X z (2 * n))).2.1 (dec (X z (2 * n))).2.2
      cases h5 : z n <;> cases h6 : z' n <;> simp [h5, h6] at h3 hne
      · exact h4 h3.symm
      · exact h4 h3

theorem countable_of_II {A : Set (ℕ → ℕ)} (τ : List ℕ → ℕ)
    (hτ : ∀ x : ℕ → ℕ, (∀ n, x (2 * n + 1) = τ ((List.range (2 * n + 1)).map x)) → phi x ∉ A) :
    A.Countable := by
  classical
  let f : (ℕ → ℕ) → List ℕ → ℕ := fun u l => if l.length % 2 = 0 then u (l.length / 2) else τ l
  let X : (ℕ → ℕ) → ℕ → ℕ := fun u => seq (f u)
  have hodd : ∀ u n, X u (2 * n + 1) = τ ((List.range (2 * n + 1)).map (X u)) := by
    intro z n
    simp only [X]
    rw [seq_eq]
    simp only [f, List.length_map, List.length_range]
    rw [if_neg (by omega)]
  have hev : ∀ u n, X u (2 * n) = u n := by
    intro z n
    simp only [X]
    rw [seq_eq]
    simp only [f, List.length_map, List.length_range]
    rw [if_pos (by omega)]
    congr 1
    omega
  have hloc : ∀ n, ∀ z z', (∀ j < n, z j = z' j) → ∀ i < 2 * n, X z i = X z' i := by
    intro n z z' h i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
      · rw [hev, hev, h k (by omega)]
      · rw [hodd, hodd, range_map_congr fun j hj => ih j hj (by omega)]
  let ex : List ℕ → ℕ → ℕ := fun p n => p.getD n 0
  let Rp : List ℕ → List ℕ := fun p => R (X (ex p)) p.length
  let good : List ℕ → (ℕ → ℕ) → Prop := fun p y => ∀ i < (Rp p).length, y i = (Rp p).getD i 0
  -- one more round
  have hstep : ∀ p m, ∃ r, Rp (p ++ [m]) = Rp p ++ block m r := by
    intro p m
    refine ⟨X (ex (p ++ [m])) (2 * p.length + 1), ?_⟩
    simp only [Rp, List.length_append, List.length_singleton, R]
    rw [hev]
    have h1 : ex (p ++ [m]) p.length = m := by simp [ex]
    rw [h1]
    congr 1
    refine R_congr fun i hi => hloc p.length _ _ (fun j hj => ?_) i hi
    simp only [ex]
    exact List.getD_append _ _ _ _ hj
  have hstuck : ∀ y ∈ A, ∃ p, good p y ∧ ∀ m, ¬ good (p ++ [m]) y := by
    intro y hy
    by_contra hcon
    push Not at hcon
    choose! nx hnx using hcon
    let P : ℕ → List ℕ := fun n => Nat.rec [] (fun _ p => p ++ [nx p]) n
    have hP : ∀ n, P (n + 1) = P n ++ [nx (P n)] := fun n => rfl
    have hg : ∀ n, good (P n) y := by
      intro n
      induction n with
      | zero => intro i hi; exact absurd hi (by simp [P, Rp, R])
      | succ n ih => rw [hP]; exact hnx _ ih
    let u : ℕ → ℕ := fun n => nx (P n)
    have hlen : ∀ n, (P n).length = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [hP]; simp [ih]
    have hu : ∀ n, ∀ j < n, ex (P n) j = u j := by
      intro n
      induction n with
      | zero => intro j hj; omega
      | succ n ih =>
        intro j hj
        simp only [ex] at ih ⊢
        rw [hP]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
        · rw [List.getD_append _ _ _ _ (by rw [hlen]; exact h)]
          exact ih j h
        · rw [List.getD_append_right _ _ _ _ (by rw [hlen])]
          simp [hlen, u]
    refine hτ (X u) (hodd u) ?_
    have : phi (X u) = y := by
      funext i
      have h1 : Rp (P (i + 1)) = R (X u) (i + 1) := by
        simp only [Rp, hlen]
        exact R_congr fun j hj => hloc (i + 1) _ _ (hu (i + 1)) j hj
      have h2 := hg (i + 1) i (by rw [h1]; exact le_length _ _)
      rw [h2, h1]
      rfl
    rw [this]
    exact hy
  choose! p hp1 hp2 using hstuck
  refine Set.MapsTo.countable_of_injOn (f := p) (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_
    Set.countable_univ
  intro y hy y' hy' hpp
  have hg := hp1 y hy
  have hg' := hp1 y' hy'
  have hb := hp2 y hy
  have hb' := hp2 y' hy'
  rw [← hpp] at hg' hb'
  set q := p y
  funext i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hi : i < (Rp q).length
    · rw [hg i hi, hg' i hi]
    · by_contra hne
      push Not at hi
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
      let s : List ℕ := (List.range d).map fun j => y ((Rp q).length + j)
      let m : ℕ := Encodable.encode (s, y i, y' i)
      have hm : dec m = (s, y i, y' i) := Denumerable.ofNat_encode _
      obtain ⟨r, hr⟩ := hstep q m
      have key : ∀ w : ℕ → ℕ, (∀ j < i, w j = y j) → good q w →
          w i = opt (y i) (y' i) r → good (q ++ [m]) w := by
        intro w hw hgw hwi j hj
        rw [hr] at hj ⊢
        simp only [block, hm] at hj ⊢
        have hsl : s.length = d := by simp [s]
        by_cases h1 : j < (Rp q).length
        · rw [List.getD_append _ _ _ _ h1]
          exact hgw j h1
        · push Not at h1
          rw [List.getD_append_right _ _ _ _ h1]
          by_cases h2 : j - (Rp q).length < d
          · rw [List.getD_append _ _ _ _ (by rw [hsl]; exact h2)]
            rw [hw j (by omega)]
            simp only [s]
            rw [List.getD_eq_getElem _ _ (by simpa using h2)]
            simp only [List.getElem_map, List.getElem_range]
            congr 1
            omega
          · have h3 : j = i := by
              simp only [List.length_append, List.length_singleton, hsl] at hj
              omega
            rw [List.getD_append_right _ _ _ _ (by rw [hsl]; omega), h3, hwi, hsl]
            have h4 : i - (Rp q).length - d = 0 := by omega
            rw [h4]
            rfl
      by_cases hr0 : r = 0
      · exact hb m (key y (fun _ _ => rfl) hg (by simp [opt, hr0]))
      · refine hb' m (key y' (fun j hj => (ih j hj).symm) hg' ?_)
        simp only [opt, hr0, if_false]
        rw [if_neg (Ne.symm hne)]

theorem psp (G : Set (Set (ℕ → ℕ)))
    (hG : ∀ A ∈ G, ∀ f : (ℕ → ℕ) → (ℕ → ℕ), Continuous f → f ⁻¹' A ∈ G)
    (hD : ∀ A ∈ G, Determined A) (A : Set (ℕ → ℕ)) (hA : A ∈ G) :
    A.Countable ∨ HasPerfectSubset A := by
  rcases hD _ (hG A hA phi continuous_phi) with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
  · exact Or.inr (perfect_of_I σ hσ)
  · exact Or.inl (countable_of_II τ hτ)

theorem exists_undetermined : ∃ A, ¬ Determined A := by
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  refine ⟨{x | U163524.S (U163524.cut x) ∈ U}, fun h => ?_⟩
  obtain ⟨a, ha⟩ := (U163524.main_proof U).1 h
  have h1 : ({a} : Set ℕ) ∈ U := by rw [ha]; exact Ultrafilter.mem_pure.2 rfl
  exact Filter.notMem_hyperfilter_of_finite (Set.finite_singleton a) h1

/-- the reals embed in the Cantor space -/
def emb (x : ℕ → ℕ) (k : ℕ) : Bool := decide (x (Nat.unpair k).1 = (Nat.unpair k).2)

theorem continuous_emb : Continuous emb := by
  refine continuous_pi fun k => ?_
  exact (continuous_of_discreteTopology (f := fun n : ℕ => decide (n = (Nat.unpair k).2))).comp
    (continuous_apply (A := fun _ : ℕ => ℕ) (Nat.unpair k).1)

theorem emb_injective : Function.Injective emb := by
  intro x y h
  funext n
  have h1 := congrFun h (Nat.pair n (x n))
  simp only [emb, Nat.unpair_pair, decide_true] at h1
  exact (of_decide_eq_true h1.symm).symm

theorem hereditary (G : Set (Set (ℕ → ℕ)))
    (hG : ∀ A ∈ G, ∀ f : (ℕ → ℕ) → (ℕ → ℕ), Continuous f → f ⁻¹' A ∈ G)
    (hD : ∀ A ∈ G, Determined A) (S : Set (ℕ → ℕ)) (hS : ∀ A ⊆ S, A ∈ G) : S.Countable := by
  rcases psp G hG hD S (hS S subset_rfl) with h | ⟨f, hf, hfi, hfS⟩
  · exact h
  · exfalso
    obtain ⟨B, hB⟩ := exists_undetermined
    refine hB (hD B ?_)
    have h1 : (f ∘ emb) ⁻¹' ((f ∘ emb) '' B) = B :=
      Set.preimage_image_eq B (hfi.comp emb_injective)
    rw [← h1]
    refine hG _ (hS _ ?_) _ (hf.comp continuous_emb)
    rintro _ ⟨x, -, rfl⟩
    exact hfS _

theorem preim (I : Type) (A : Set (ℕ → ℕ)) (hA : InfBorel I A) (f : (ℕ → ℕ) → (ℕ → ℕ))
    (hf : Continuous f) : InfBorel I (f ⁻¹' A) := by
  induction hA with
  | opn h => exact .opn (h.preimage hf)
  | compl _ ih => exact .compl ih
  | union _ ih => rw [Set.preimage_iUnion]; exact .union ih

theorem meas (I : Type) (hI : Countable I) (A : Set (ℕ → ℕ)) (hA : InfBorel I A) :
    @MeasurableSet _ (borel (ℕ → ℕ)) A := by
  let _ : MeasurableSpace (ℕ → ℕ) := borel (ℕ → ℕ)
  have : BorelSpace (ℕ → ℕ) := ⟨rfl⟩
  induction hA with
  | opn h => exact h.measurableSet
  | compl _ ih => exact ih.compl
  | union _ ih => exact MeasurableSet.iUnion ih

theorem fails (I : Type) (hI : Uncountable I) : ∃ A, InfBorel I A ∧ ¬ Determined A := by
  by_contra hcon
  push Not at hcon
  have h1 : Cardinal.aleph 1 ≤ Cardinal.mk (ℕ → ℕ) := by
    have : Cardinal.mk (ℕ → ℕ) = Cardinal.continuum := by simp
    rw [this]
    exact Cardinal.aleph_one_le_continuum
  obtain ⟨S, hS⟩ := Cardinal.le_mk_iff_exists_set.1 h1
  have hI' : Cardinal.aleph 1 ≤ Cardinal.mk I := by
    have := Cardinal.aleph0_lt_mk_iff.2 hI
    rw [← Cardinal.succ_aleph0]
    exact Order.succ_le_of_lt this
  have h2 : S.Countable := by
    refine hereditary {A | InfBorel I A} (fun A hA f hf => preim I A hA f hf) hcon S ?_
    intro A hA
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact .opn isOpen_empty
    · have h3 : Cardinal.mk A ≤ Cardinal.mk I :=
        ((Cardinal.mk_le_mk_of_subset hA).trans hS.le).trans hI'
      obtain ⟨e⟩ := h3
      have : Nonempty A := hne.to_subtype
      have h4 : A = ⋃ i, {((Function.invFun e i : A) : ℕ → ℕ)} := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_singleton_iff]
        constructor
        · intro hx
          exact ⟨e ⟨x, hx⟩, by rw [Function.leftInverse_invFun e.injective]⟩
        · rintro ⟨i, rfl⟩
          exact (Function.invFun e i : A).2
      rw [h4]
      refine InfBorel.union fun i => ?_
      rw [← compl_compl {((Function.invFun e i : A) : ℕ → ℕ)}]
      exact .compl (.opn isClosed_singleton.isOpen_compl)
  have h5 := Cardinal.mk_le_aleph0_iff.2 h2.to_subtype
  rw [hS] at h5
  exact absurd h5 (not_le.2 Cardinal.aleph0_lt_aleph_one)

end P163524

theorem OMA.solution : type_of% @OMA.S_mo_163524.main :=
  ⟨fun G hG hD => ⟨P163524.psp G hG hD, P163524.hereditary G hG hD⟩, P163524.preim, P163524.meas,
    fun I _ _ hI => P163524.fails I hI⟩
