import OMAReductions.R_oeis_a255370_R1_H1_R1

-- Credit: @GTXFerrari
-- Credit: @HoganV
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/301370

/-!
# The exceptional knight in the coprime spiral

The desk observation of @heitorefernandes singles out the knight
one step forward and two steps inward. The turning coordinates and
the facts about the list of moves adapt @HoganV's axial proof.

In the moving frame all old cells form a filled rectangle and the
already traversed part of the current run. Every old knight except
(1,2) has a two-step link to an immediate neighbour, and hence a prime
that cannot occur in an axial choice. The exceptional knight is next
to the inward axial source (0,2). We can therefore avoid it unless
it is a prime power whose prime is forced by the other source (-2,0).
The only immediate neighbour that could prevent using an alternative
prime of this other source is (0,1).
-/

namespace OMA.R_oeis_a255370_R1_H1_R1_H2_R1
open OMA.S_oeis_a255370 SpiralProgress Finset


/-- Initial entries, including all reserved cells. -/
def H1 : Prop :=
  tab 23 = [1,2,11,4,55,6,25,8,165,14,3,16,15,26,5,12,35,18,7,22,21,32,9]

/-- Squared distances describe the exceptional configuration independently
of orientation. If the prime of the knight is shared with the rear source,
the source has another prime missing from the inward neighbour. -/
def H2 : Prop :=
  ∀ n : ℕ, 23 ≤ n → 0 < a n → ∀ u < n, ∀ v < n, ∀ k < n,
    let D := fun i j => (pos i - pos j).1 ^ 2 + (pos i - pos j).2 ^ 2
    D u n = 4 → D v n = 1 → D k n = 5 → D k u = 13 → D k v = 2 →
    ∀ q : ℕ, (a (k+1)).primeFactors = {q} → q ∈ (a (u+1)).primeFactors →
      ∃ r ∈ (a (u+1)).primeFactors, r ≠ q ∧ r ∉ (a (v+1)).primeFactors

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/oeis-a324480.lean#L56-L57 (via LTS Wiki)
private lemma moves_succ (r : ℕ) : moves (r+1) = moves r ++ List.replicate (r/2+1) (dir r) := by
  simp [moves, List.range_succ]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/oeis-a324480.lean#L62-L64 (via LTS Wiki)
private lemma len_succ (r : ℕ) : (moves (r+1)).length = (moves r).length + (r/2+1) := by
  simp [moves_succ]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/oeis-a324480.lean#L66-L68 (via LTS Wiki)
private lemma sum_succ (r : ℕ) : (moves (r+1)).sum = (moves r).sum + (r/2+1) • dir r := by
  rw [moves_succ, List.sum_append, List.sum_replicate]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/oeis-a324480.lean#L70-L73 (via LTS Wiki)
private lemma len_ge (r : ℕ) : r ≤ (moves r).length := by
  induction r with
  | zero => omega
  | succ r ih => rw [len_succ]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/oeis-a324480.lean#L75-L82 (via LTS Wiki)
private lemma take_stable {r s k : ℕ} (hrs : r ≤ s) (hk : k ≤ (moves r).length) : (moves s).take k = (moves r).take k := by
  induction s, hrs using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    have he := congrArg List.length ih
    simp only [List.length_take, min_eq_left hk] at he
    have hh : k ≤ (moves s).length := by omega
    rw [moves_succ, List.take_append_of_le_length hh, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/oeis-a324480.lean#L84-L91 (via LTS Wiki)
private lemma run_pos {r k : ℕ} (h₁ : (moves r).length ≤ k) (h₂ : k ≤ (moves (r+1)).length) :
    pos k = (moves r).sum + (k - (moves r).length) • dir r := by
  have h := len_ge r
  have hd : k - (moves r).length ≤ r/2+1 := by rw [len_succ] at h₂; omega
  unfold pos
  rw [take_stable (r := r+1) (by omega) h₂, moves_succ, List.take_append,
    List.take_of_length_le h₁, List.take_replicate, min_eq_left hd,
    List.sum_append, List.sum_replicate]

private theorem coordinates (n : ℕ) (late : 23 ≤ n) :
    ∃ f : ℕ → ℤ × ℤ, f n = 0 ∧
      (∀ i j, let b := pos i - pos j
              let c := f i - f j
              ((b.1.natAbs = c.1.natAbs ∧ b.2.natAbs = c.2.natAbs) ∨
               (b.1.natAbs = c.2.natAbs ∧ b.2.natAbs = c.1.natAbs)) ∧
               b.1 ^ 2 + b.2 ^ 2 = c.1 ^ 2 + c.2 ^ 2) ∧
      (∀ i < n, 0 < (f i).2 ∨ (f i).2 = 0 ∧ (f i).1 < 0) ∧
      (∃ v < n, f v = (0,1)) ∧
      (∀ i < n, (f i).1 < 0 → ∃ w < n, f w = (-1,0)) := by
  let frame (r : ℕ) (x : ℤ × ℤ) : ℤ × ℤ :=
    if r%4 = 0 then (x.1, -x.2) else if r%4 = 1 then (-x.2, -x.1)
    else if r%4 = 2 then (-x.1, x.2) else (x.2, x.1)

  have translate (r t : ℕ) (x y : ℤ × ℤ) :
      frame r (x - (y + t • dir r)) =
        ((frame r (x-y)).1 - t, (frame r (x-y)).2) := by
    unfold frame dir
    split_ifs <;> apply Prod.ext <;> simp <;> omega

  have turn (r : ℕ) (x : ℤ × ℤ) :
      frame (r+1) x = ((frame r x).2, -(frame r x).1) := by
    unfold frame
    split_ifs <;> simp <;> omega

  have frame_zero (r : ℕ) : frame r 0 = 0 := by
    unfold frame
    split_ifs <;> rfl

  have on_run (r i : ℕ) :
      frame r ((moves r).sum + (i-(moves r).length) • dir r - (moves r).sum) = (((i-(moves r).length : ℕ) : ℤ), 0) := by
    rw [add_sub_cancel_left]
    unfold frame dir
    split_ifs <;> apply Prod.ext <;> simp
  have box (r : ℕ) :
      (∀ i < (moves r).length, let z := frame r (pos i - (moves r).sum)
          0 ≤ z.1 ∧ z.1 ≤ (r/2 : ℕ) ∧ 0 < z.2 ∧ z.2 ≤ ((r+1)/2 : ℕ)) ∧
      (∀ x y : ℤ, 0 ≤ x → x ≤ (r/2 : ℕ) → 0 < y → y ≤ ((r+1)/2 : ℕ) →
        ∃ i < (moves r).length, frame r (pos i - (moves r).sum) = (x,y)) := by
    induction r with
    | zero =>
      constructor
      · intro i h
        exact (Nat.not_lt_zero i h).elim
      · intro x y _ _ h k
        omega
    | succ r ih =>
      constructor
      · intro i hi
        dsimp only
        rw [sum_succ,turn,translate]
        by_cases h : i < (moves r).length
        · have := ih.1 i h
          dsimp only at this ⊢
          omega
        · rw [run_pos (le_of_not_gt h) hi.le,on_run]
          rw [len_succ] at hi
          dsimp only
          omega
      · intro x y hx ux hy uy
        by_cases zx : x = 0
        · let i := (moves r).length + (r/2 + 1 - y.toNat)
          have hi : i < (moves (r+1)).length := by rw [len_succ]; unfold i; omega
          refine ⟨i,hi,?_⟩
          rw [sum_succ,turn,translate,run_pos (by unfold i; omega) hi.le,on_run]
          apply Prod.ext <;> dsimp [i] <;> omega
        · obtain ⟨i,hi,p⟩ := ih.2 ((r/2 : ℕ)+1-y) x (by omega) (by omega) (by omega) (by omega)
          refine ⟨i,by rw [len_succ]; omega,?_⟩
          rw [sum_succ,turn,translate,p]
          apply Prod.ext <;> dsimp; omega
  have ex : ∃ r, n < (moves (r+1)).length := ⟨n,Nat.lt_of_succ_le (len_ge _)⟩
  let r := Nat.find ex
  have hn : n < (moves (r+1)).length := Nat.find_spec ex
  have lo : (moves r).length ≤ n := by
    by_cases e : r = 0
    · rw [e]; exact Nat.zero_le _
    have h := Nat.find_min ex (show r-1 < r by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ r), not_lt] at h
  have big : 1 ≤ r := by
    by_contra! h
    rw [show r = 0 by omega,len_succ,show (moves 0).length = 0 by rfl] at hn
    omega
  let f := fun i => frame r (pos i - pos n)
  have formula (i) : f i =
      ((frame r (pos i - (moves r).sum)).1 - ↑(n-(moves r).length),
        (frame r (pos i - (moves r).sum)).2) := by
    unfold f
    rw [run_pos lo hn.le,translate]
  refine ⟨f,by simp [f,frame_zero],?_,?_,?_,?_⟩
  · intro i j
    dsimp only [f]
    unfold frame
    split_ifs <;> simp only [Prod.fst_sub,Prod.snd_sub] <;>
      constructor
    all_goals first | omega | ring
  · intro i hi
    rw [formula]
    by_cases h : i < (moves r).length
    · exact Or.inl ((box r).1 i h).2.2.1
    rw [run_pos (le_of_not_gt h) (hi.trans hn).le,on_run]
    exact .inr ⟨rfl,by dsimp; omega⟩
  · have h := hn
    rw [len_succ] at h
    obtain ⟨i,hi,p⟩ := (box r).2 (n-(moves r).length : ℕ) 1
      (by omega) (by omega) (by omega) (by omega)
    exact ⟨i,by omega,by rw [formula,p]; simp⟩
  · intro i hi neg
    have gap : (moves r).length < n := by
      by_contra! h
      have a := (box r).1 i (by omega)
      rw [formula] at neg
      dsimp only at a neg
      omega
    refine ⟨n-1,by omega,?_⟩
    have l : (moves r).length ≤ n - 1 := by omega
    have h : n-1 ≤ (moves (r+1)).length := by omega
    rw [formula,run_pos l h,on_run]
    apply Prod.ext <;> dsimp; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/oeis-a275877.lean#L17-L27 (via LTS Wiki)
private lemma tab_get (n j : ℕ) (h : j < n) : (tab n).getD j 0 = a (j+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases lt_or_eq_of_le (show j ≤ n by omega) with hj | he
    · rw [tab]
      change (tab n ++ [next (tab n)])[j]?.getD 0 = _
      rw [List.getElem?_append_left (by simpa [length_tab] using hj)]
      exact ih hj
    · subst j
      rfl

private lemma val_eq {n j : ℕ} (h : j < n) : OMA.S_oeis_a255370.val (tab n) j = a (j+1) := by
  rw [OMA.S_oeis_a255370.val, length_tab, if_pos h, tab_get n j h]

private theorem pos_inj : Function.Injective pos := by
  have sep (i j : ℕ) (h : i < j) : pos i ≠ pos j := by
    by_cases late : 23 ≤ j
    · obtain ⟨f,z,d,past,_⟩ := coordinates j late
      intro eq
      have t := (d i j).1
      rw [eq,z,sub_zero,sub_self] at t
      have a := past i h
      simp only [Prod.fst_zero,Prod.snd_zero] at t
      omega
    · have chk : ∀ l < 23, ∀ k < l, pos k ≠ pos l := by decide +kernel
      exact chk j (by omega) i h
  intro i j eq
  rcases lt_trichotomy i j with h|h|h
  · exact (sep i j h eq).elim
  · exact h
  · exact (sep j i h eq.symm).elim

private theorem positive (small : H1) {n i : ℕ} (live : 0 < a n) (hi : i < n) :
    0 < a (i+1) ∧ (i ≠ 0 → 1 < a (i+1)) := by
  by_cases e : i < 23
  · rw [← tab_get 23 i e]
    have checked : ∀ j < 23, 0 < (tab 23).getD j 0 ∧ (j ≠ 0 → 1 < (tab 23).getD j 0) := by
      unfold H1 at small
      rw [small]
      decide
    exact checked i e
  have h : 0 < a (i+1) := by
    by_contra! hz
    have h0 := SpiralGeometry.zero_tail (i := i) (by omega) (by omega) (n-i-1)
    rw [show i+(n-i-1)+1 = n by omega] at h0
    omega
  have diff : 1 ≠ a (i+1) := (mem_allowed (by omega : 23 ≤ i) h).2.2.1 0
  exact ⟨h,by omega⟩

private theorem away {n i : ℕ} (late : 23 ≤ n)
    (near : (pos i - pos n).1.natAbs + (pos i - pos n).2.natAbs = 1) : i ≠ 0 := by
  rintro rfl
  have avoid (j : ℕ) (hj : j < 23) : pos n ≠ pos j := fun e => (show n ≠ j by omega) (pos_inj e)
  have e1 : pos n ≠ (1,0) := avoid 1 (by decide)
  have e2 : pos n ≠ (0,-1) := avoid 3 (by decide)
  have e3 : pos n ≠ (-1,0) := avoid 5 (by decide)
  have e4 : pos n ≠ (0,1) := avoid 7 (by decide)
  rw [show pos 0 = (0,0) by rfl] at near
  simp only [Prod.fst_sub,Prod.snd_sub] at near
  simp only [Ne,Prod.ext_iff] at e1 e2 e3 e4
  omega

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem ordered_pair (small : H1) {n i j : ℕ} (live : 0 < a n)
    (hi : i < n) (hj : j < i) :
    let d := pos i - pos j
    (d.1.natAbs + d.2.natAbs = 1 → (a (i+1)).Coprime (a (j+1))) ∧
    (((d.1.natAbs = 2 ∧ d.2 = 0) ∨ (d.1 = 0 ∧ d.2.natAbs = 2)) →
      1 < a (i+1) → 1 < a (j+1) → ¬(a (i+1)).Coprime (a (j+1))) := by
  by_cases late : 23 ≤ i
  · have ok := (mem_allowed late (positive small live hi).1).2.2.2 j
      (by rw [length_tab]; omega) (.inl (by rwa [length_tab]))
    rw [length_tab,val_eq hj] at ok
    dsimp only [Prod.fst_sub,Prod.snd_sub] at ok ⊢
    exact ⟨fun h => ok.1 (by omega),fun h _ _ => ok.2.1 (by omega)⟩
  have checked : ∀ x < 23, ∀ y < x,
      let d := pos x - pos y
      let b := fun t => (tab 23).getD t 0
      (d.1.natAbs + d.2.natAbs = 1 → (b x).Coprime (b y)) ∧
      (((d.1.natAbs = 2 ∧ d.2 = 0) ∨ (d.1 = 0 ∧ d.2.natAbs = 2)) →
        1 < b x → 1 < b y → ¬(b x).Coprime (b y)) := by
    unfold H1 at small
    rw [small]
    decide +kernel
  have r := checked i (by omega) j hj
  dsimp only at r
  rwa [tab_get _ _ (by omega : i < 23),tab_get _ _ (by omega : j < 23)] at r

private theorem pair (small : H1) {n i j : ℕ} (live : 0 < a n) (hi : i < n) (hj : j < n) :
    let d := pos i - pos j
    (d.1.natAbs + d.2.natAbs = 1 → (a (i+1)).Coprime (a (j+1))) ∧
    (((d.1.natAbs = 2 ∧ d.2 = 0) ∨ (d.1 = 0 ∧ d.2.natAbs = 2)) →
      1 < a (i+1) → 1 < a (j+1) → ¬(a (i+1)).Coprime (a (j+1))) := by
  rcases lt_trichotomy j i with h|rfl|h
  · exact ordered_pair small live hi h
  · simp
  · have ok := ordered_pair small live hj h
    dsimp only [Prod.fst_sub,Prod.snd_sub] at ok ⊢
    exact ⟨fun h => (ok.1 (by omega)).symm,
      fun h a b c => ok.2 (by omega) b a c.symm⟩

/- If every subcollection meeting the axial demands contains the
whole support of a knight, that knight is forced to be at (1,2). -/
set_option maxHeartbeats 1600000 in
private theorem escape (small : H1) (spare : H2) (n : ℕ) (late : 23 ≤ n) (live : 0 < a n)
    (S : Finset ℕ) :
    let F := fun i => (a (i+1)).primeFactors
    let near := fun i => (pos i - pos n).1.natAbs + (pos i - pos n).2.natAbs = 1
    let far := fun i => let d := pos i - pos n
                        (d.1.natAbs = 2 ∧ d.2 = 0) ∨ (d.1 = 0 ∧ d.2.natAbs = 2)
    let jump := fun i => let d := pos i - pos n
                         (d.1.natAbs = 1 ∧ d.2.natAbs = 2) ∨ (d.1.natAbs = 2 ∧ d.2.natAbs = 1)
    (∀ i < n, near i → Disjoint S (F i)) →
    (∀ u < n, ∀ q ∈ F u, (∀ i < n, near i → q ∉ F i) → q ∈ S) →
    (∀ u < n, far u → ¬Disjoint S (F u)) →
    (∀ T ⊆ S, (∀ u < n, far u → ¬Disjoint T (F u)) →
      ∃ k < n, jump k ∧ 1 < a (k+1) ∧ F k ⊆ T) → False := by
  intro F near far jump avoid maxS hits blocked
  obtain ⟨f,z,iso,past,⟨v,hv,fv⟩,left⟩ := coordinates n late
  have inj : Function.Injective f := by
    intro i j h
    apply pos_inj
    have t := (iso i j).1
    rw [h,sub_self] at t
    simp only [Prod.fst_zero,Prod.snd_zero,Prod.fst_sub,Prod.snd_sub] at t
    apply Prod.ext <;> omega
  have norm (i) : let d := pos i - pos n
                  (d.1.natAbs = (f i).1.natAbs ∧ d.2.natAbs = (f i).2.natAbs) ∨
                  (d.1.natAbs = (f i).2.natAbs ∧ d.2.natAbs = (f i).1.natAbs) := by
    simpa only [z,sub_zero] using (iso i n).1
  have dis (i j) (hi : i < n) (hj : j < n)
      (adj : ((f i).1 - (f j).1).natAbs + ((f i).2 - (f j).2).natAbs = 1) :
      Disjoint (F i) (F j) := by
    apply (Nat.disjoint_primeFactors (positive small live hi).1.ne'
      (positive small live hj).1.ne').mpr
    apply (pair small live hi hj).1
    have t := (iso i j).1
    dsimp only [Prod.fst_sub,Prod.snd_sub] at t ⊢
    omega
  have location (k) (hk : k < n) (jk : jump k) (big : 1 < a (k+1)) (sub : F k ⊆ S) :
      f k = (1,2) := by
    have safe (i) (hi : i < n) (side : (f i).1.natAbs + (f i).2.natAbs = 1)
        (ax : (((f k).1 - (f i).1).natAbs = 2 ∧ (f k).2 = (f i).2) ∨
               ((f k).1 = (f i).1 ∧ ((f k).2 - (f i).2).natAbs = 2)) : False := by
      have ni : near i := by
        have h := norm i
        unfold near
        dsimp only at h
        omega
      have gi := (positive small live hi).2 (away late ni)
      apply (pair small live hk hi).2 _ big gi
      · exact (Nat.disjoint_primeFactors (by omega) (by omega)).mp
          ((avoid i hi ni).mono_left sub)
      · have t := (iso k i).1
        dsimp only [Prod.fst_sub,Prod.snd_sub] at t ⊢
        omega
    have t := norm k
    have pk := past k hk
    dsimp only [jump] at jk
    dsimp only at t
    by_cases one : (f k).2 = 1
    · apply False.elim
      apply safe v hv (by simp [fv])
      rw [fv]
      dsimp only
      omega
    by_cases neg : (f k).1 < 0
    · obtain ⟨w,hw,fw⟩ := left k hk neg
      apply False.elim
      apply safe w hw (by simp [fw])
      rw [fw]
      dsimp only
      omega
    apply Prod.ext <;> dsimp <;> omega
  obtain ⟨k,hk,jk,big,sub⟩ := blocked S (Subset.refl _) hits
  have fk := location k hk jk big sub
  have only (q) (hq : q ∈ F k) :
      ∃ u < n, f u = (-2,0) ∧ q ∈ F u ∧ ∀ r ∈ F u, r ∈ S → r = q := by
    have fails : ¬∀ u < n, far u → ¬Disjoint (S.erase q) (F u) := by
      intro h
      obtain ⟨j,hj,jj,g,t⟩ := blocked _ (erase_subset _ _) h
      have e := inj ((location j hj jj g (fun _ m => (mem_erase.mp (t m)).2)).trans fk.symm)
      subst j
      exact (mem_erase.mp (t hq)).1 rfl
    push Not at fails
    obtain ⟨u,hu,fu,miss⟩ := fails
    have unique (r) (mr : r ∈ F u) (sr : r ∈ S) : r = q := by
      by_contra ne
      exact disjoint_left.mp miss (mem_erase.mpr ⟨ne,sr⟩) mr
    obtain ⟨r,sr,mr⟩ := not_disjoint_iff.mp (hits u hu fu)
    have qu : q ∈ F u := unique r mr sr ▸ mr
    refine ⟨u,hu,?_,qu,unique⟩
    have h := norm u
    have p := past u hu
    dsimp only [far] at fu
    dsimp only at h
    by_cases e : (f u).1 = 0
    · have up : (f u).2 = 2 := by omega
      have adj := dis k u hk hu (by simp [fk,e,up])
      exact (disjoint_left.mp adj hq qu).elim
    apply Prod.ext <;> dsimp <;> omega
  have somePrime : F k ≠ ∅ := by
    unfold F
    rw [Ne,Nat.primeFactors_eq_empty]
    omega
  obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr somePrime
  obtain ⟨u,hu,fu,qu,unique⟩ := only q hq
  have singleton : F k = {q} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr hq)
    intro r mr
    obtain ⟨i,_,fi,ri,_⟩ := only r mr
    have e := inj (fi.trans fu.symm)
    subst i
    exact mem_singleton.mpr (unique r ri (sub mr))
  obtain ⟨r,mr,ne,rv⟩ := spare n late live u hu v hv k hk
    (by dsimp only; rw [(iso u n).2,fu,z]; decide)
    (by dsimp only; rw [(iso v n).2,fv,z]; decide)
    (by dsimp only; rw [(iso k n).2,fk,z]; decide)
    (by dsimp only; rw [(iso k u).2,fk,fu]; decide)
    (by dsimp only; rw [(iso k v).2,fk,fv]; decide) q singleton qu
  apply ne
  apply unique r mr
  apply maxS u hu r mr
  intro i hi ni ri
  have h := norm i
  have p := past i hi
  dsimp only [near] at ni
  dsimp only at h
  by_cases e : (f i).1 = 0
  · have eq : f i = f v := by rw [fv]; apply Prod.ext <;> dsimp <;> omega
    exact rv (inj eq ▸ ri)
  have g : f i = (-1,0) := by apply Prod.ext <;> dsimp <;> omega
  exact disjoint_left.mp (dis u i hu hi (by simp [fu,g])) mr ri

private lemma bound {n i : ℕ} (hi : i < n) : a (i+1) ≤ max 9 ((tab n).toFinset.sup id) := by
  have lt : i < (tab n).length := by rw [length_tab]; exact hi
  have mem : a (i+1) ∈ tab n := by
    rw [← tab_get n i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
    exact List.getElem_mem lt
  exact (Finset.le_sup (f := id) (List.mem_toFinset.mpr mem)).trans (le_max_right _ _)

set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → OMA.R_oeis_a255370_R1_H1_R1.H2 := by
  classical
  intro small spare n late live L B p axis exists_g blocked
  have len : L.length = n := length_tab _
  have extent : max L.length 23 = n := by omega
  have large : p.Prime ∧ B < p := SpiralSupport.large_prime (tab n)
  have fresh (i) (hi : i < n) : p.Coprime (a (i+1)) := by
    apply large.1.coprime_iff_not_dvd.mpr
    exact fun h => large.2.not_ge ((Nat.le_of_dvd (positive small live hi).1 h).trans (bound hi))
  let near := fun i => (pos i - pos n).1.natAbs + (pos i - pos n).2.natAbs = 1
  let F := fun i => (a (i+1)).primeFactors
  let S := B.factorial.primeFactors.filter (fun q => ∀ i < n, near i → q ∉ F i)
  have avail (u) (hu : u < n) (q) (hq : q ∈ F u) (h : ∀ i < n, near i → q ∉ F i) : q ∈ S := by
    have prime := Nat.prime_of_mem_primeFactors hq
    have le : q ≤ B := (Nat.le_of_mem_primeFactors hq).trans (bound hu)
    exact mem_filter.mpr ⟨prime.mem_primeFactors (Nat.dvd_factorial prime.pos le)
      (Nat.factorial_pos _).ne',h⟩
  have nd (i) (hi : i < n) (ni : near i) : Disjoint S (F i) :=
    disjoint_left.mpr (fun _ hq => (mem_filter.mp hq).2 i hi ni)
  refine escape small spare n late live S nd avail ?_ ?_
  · intro u hu source
    obtain ⟨g,div,ax⟩ := exists_g
    have gp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp div).1 (Nat.factorial_pos _)
    have rule (i) (hi : i < n) := ax ⟨i,by omega⟩
      ⟨by dsimp; omega,.inl (by dsimp; omega)⟩
    have need : ¬(p*g).Coprime (a (u+1)) := by
      have e := (rule u hu).2
      simp only [len] at e
      change _ → ¬(p*g).Coprime (OMA.S_oeis_a255370.val (tab n) u) at e
      rw [val_eq hu] at e
      exact e source
    have d : ¬Disjoint g.primeFactors (F u) := fun h =>
      need (Nat.coprime_mul_iff_left.mpr ⟨fresh u hu,
        (Nat.disjoint_primeFactors gp.ne' (positive small live hu).1.ne').mp h⟩)
    obtain ⟨q,qg,qu⟩ := not_disjoint_iff.mp d
    apply not_disjoint_iff.mpr
    refine ⟨q,avail u hu q qu ?_,qu⟩
    intro i hi ni
    have e := (rule i hi).1
    simp only [len] at e
    change _ → (p*g).Coprime (OMA.S_oeis_a255370.val (tab n) i) at e
    rw [val_eq hi] at e
    exact disjoint_left.mp (Nat.coprime_mul_iff_left.mp (e ni)).2.disjoint_primeFactors qg
  · intro T sub meets
    let g := ∏ q ∈ T, q
    have inc : T ⊆ B.factorial.primeFactors := fun _ hq => (mem_filter.mp (sub hq)).1
    have dvd : g ∣ B.factorial :=
      (prod_dvd_prod_of_subset _ _ id inc).trans (Nat.prod_primeFactors_dvd _)
    have gp := Nat.pos_of_dvd_of_pos dvd (Nat.factorial_pos _)
    have supp : g.primeFactors = T :=
      Nat.primeFactors_prod (fun _ hq => Nat.prime_of_mem_primeFactors (inc hq))
    have isAx : axis g := by
      refine ⟨Nat.mem_divisors.mpr ⟨dvd,(Nat.factorial_pos _).ne'⟩,?_⟩
      rintro ⟨j,hj⟩ _
      rw [extent] at hj
      change ((pos j - pos L.length).1.natAbs + (pos j - pos L.length).2.natAbs = 1 →
        (p*g).Coprime (OMA.S_oeis_a255370.val (tab n) j)) ∧
        (let d := pos j - pos L.length
         (d.1.natAbs = 2 ∧ d.2 = 0) ∨ (d.1 = 0 ∧ d.2.natAbs = 2) →
          ¬(p*g).Coprime (OMA.S_oeis_a255370.val (tab n) j))
      rw [len,val_eq hj,Nat.coprime_mul_iff_left]
      constructor
      · intro h
        refine ⟨fresh j hj,(Nat.disjoint_primeFactors gp.ne' (positive small live hj).1.ne').mp ?_⟩
        rw [supp]
        exact (nd j hj h).mono_left sub
      · intro d h c
        apply meets j hj h
        rw [← supp]
        exact c.2.disjoint_primeFactors
    obtain ⟨⟨j,hj⟩,_,jk,big,all⟩ := blocked g isAx
    rw [extent] at hj
    simp only [len] at jk
    change 1 < OMA.S_oeis_a255370.val (tab n) j at big
    change (OMA.S_oeis_a255370.val (tab n) j).primeFactors ⊆ g.primeFactors at all
    rw [val_eq hj] at big all
    exact ⟨j,hj,jk,big,supp ▸ all⟩

end

end OMA.R_oeis_a255370_R1_H1_R1_H2_R1
