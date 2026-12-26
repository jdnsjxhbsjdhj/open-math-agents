import OMAReductions.R_oeis_a332603_R2

-- Step oeis-a332603.R2.H1
-- Credit: @qwe75983

/-!
Every cut eventually stops being used. First keep the 20-letter prefix in a
closed set of 17 words starting from the given seed. Each insertion at cut
1 strictly lowers its rank. Once cuts below r+2 have stopped, use the
11-letter window starting at offset r. There are 204 square-free ternary
windows. An insertion at cut r+2 strictly lowers the new rank.

In both cases an insertion farther to the right never increases the rank.
For a cut inside the window we check square-freeness on the *extended*
window before dropping its last letter. The two rank functions are just
small lookup tables. No injectivity of their indices is assumed.
-/

open OMA.S_oeis_a332603

namespace CutWindows
open Filter

def pass (w : List ℕ) : Bool :=
  (List.range (w.length / 2)).all fun j =>
    let m := j + 1
    (List.range (w.length + 1 - 2 * m)).all fun i =>
      (w.drop i).take m != (w.drop (i + m)).take m

def pref (w : List ℕ) : Bool :=
  (List.range (w.length / 2)).all fun j =>
    w.take (j+1) != (w.drop (j+1)).take (j+1)

def alphabet : List ℕ := [1,2,3]

def words : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun s =>
      (alphabet.map fun a => a :: s).filter pref

def ins (w : List ℕ) (k b : ℕ) := w.take k ++ [b] ++ w.drop k

def code (w : List ℕ) := w.foldl (fun x y => 10*x+y) 0

-- The reachable 20-letter prefixes, listed in lexicographic order.
def initial : List (List ℕ) :=
  [[1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3], [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,2,1,2],
    [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,2,3,1], [1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3],
    [1,2,3,1,3,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1], [1,2,3,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1],
    [1,2,3,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,2], [1,3,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2],
    [1,3,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,2,1], [1,3,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,2,3],
    [1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1], [1,3,2,3,1,2,3,2,1,3,1,2,3,1,3,2,1,2,3,1],
    [1,3,2,3,1,2,3,2,1,3,1,2,3,1,3,2,1,2,3,2], [1,3,2,3,1,2,3,2,1,3,1,2,3,1,3,2,1,3,1,2],
    [1,3,2,3,1,2,3,2,1,3,1,2,3,1,3,2,3,1,2,1], [1,3,2,3,1,2,3,2,1,3,1,2,3,1,3,2,3,1,2,3],
    [1,3,2,3,1,3,2,1,3,1,2,3,1,3,2,1,2,3,1,2]]

def rank1 (w : List ℕ) : ℕ :=
  if Nat.testBit 8598339584 (code w % 49) then 3
  else if Nat.testBit 5370806272 (code w % 49) then 2
  else if Nat.testBit 26663156973570 (code w % 49) then 1
  else 0

def rank2 (w : List ℕ) : ℕ :=
  if Nat.testBit 29235942034204428897120581204932894075323747199258733537640023273203966944116315502492873430240834298405000560795759223429528687486454364230435688395976209250033979795522461521609545364176571815405617985798575549958479804856148333644009086547930976979526972296310721845423090130065649827840 (code w % 988) then 2
  else if Nat.testBit 7484401383808019745302560854355888838532461361142913366518394927871579161929471065632329647212972527925755296747063425216861083532517555633158509601583941138510928773741041080092681997556009201064362358331242183395596487725974948650273731759647991142465273312775913007551956532117017511067696 (code w % 988) then 1
  else 0


def test (c : ℕ) (rank : List ℕ → ℕ) (keep : List ℕ → Bool) (w : List ℕ) : Bool :=
  (List.range w.length).all fun i =>
    decide (i < c) || alphabet.all fun b =>
      let u := ins w i b
      let v := u.take w.length
      (keep v && decide (rank v + (if i = c then 1 else 0) ≤ rank w)) || !pass u

def keep1 (w : List ℕ) := initial.contains w


theorem pass_ok {w : List ℕ} (h : SqFree w) : pass w = true := by
  unfold pass
  apply List.all_eq_true.mpr
  intro j hj
  apply List.all_eq_true.mpr
  intro i hi
  rw [List.mem_range] at hj hi
  exact bne_iff_ne.mpr (h i (by omega) (j+1) (by omega) (by omega) (by omega))

theorem take_ok {w : List ℕ} (h : SqFree w) (r : ℕ) : SqFree (w.take r) := by
  intro i hi m hm hp hb
  simp only [List.length_take] at hi hm hb
  rw [List.drop_take, List.take_take, min_eq_left (by omega),
    List.drop_take, List.take_take, min_eq_left (by omega)]
  exact h i (by omega) m (by omega) hp (by omega)

theorem drop_ok {w : List ℕ} (h : SqFree w) (r : ℕ) : SqFree (w.drop r) := by
  intro i hi m hm hp hb
  simp only [List.length_drop] at hi hm hb
  rw [List.drop_drop, List.drop_drop, ← Nat.add_assoc]
  exact h (r+i) (by omega) m (by omega) hp (by omega)

theorem words_ok {w : List ℕ} (h : SqFree w) (ha : ∀ a ∈ w, a ∈ alphabet) :
    w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    rw [List.length_cons, words]
    refine List.mem_flatMap.mpr ⟨w, ih (by simpa using drop_ok h 1)
      (fun b hb => ha b (by simp [hb])), List.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact List.mem_map.mpr ⟨a, ha a (by simp), rfl⟩
    · let v := a :: w
      apply List.all_eq_true.mpr
      intro j hj
      rw [List.mem_range] at hj
      have hv : SqFree v := h
      change j < v.length / 2 at hj
      simpa only [List.drop_zero, zero_add] using
        (bne_iff_ne.mpr (hv 0 (by omega) (j+1) (by omega) (by omega) (by omega)))

theorem ins_drop (w : List ℕ) {r k : ℕ} (hr : r ≤ k) (hk : k ≤ w.length) (b : ℕ) :
    (ins w k b).drop r = ins (w.drop r) (k-r) b := by
  unfold ins
  rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega),
    List.drop_take, List.drop_drop, Nat.add_sub_of_le hr, List.append_assoc]

theorem ins_take (w : List ℕ) {k d : ℕ} (hk : k < d) (hd : d ≤ w.length) (b : ℕ) :
    (ins w k b).take (d+1) = ins (w.take d) k b := by
  unfold ins
  rw [List.take_append, List.take_of_length_le (by simp; omega),
    List.length_append, List.length_take, List.length_singleton,
    List.take_take, min_eq_left hk.le, List.drop_take, min_eq_left (by omega)]
  rw [show d + 1 - (k + 1) = d - k by omega]

theorem ins_static (w : List ℕ) {k d : ℕ} (hk : d ≤ k) (hd : d ≤ w.length) (b : ℕ) :
    (ins w k b).take d = w.take d := by
  unfold ins
  rw [List.append_assoc, List.take_append_of_le_length (by simp; omega),
    List.take_take, min_eq_left hk]

def view (r d : ℕ) (w : List ℕ) := (w.drop r).take d

theorem step {c r d k b : ℕ} {w : List ℕ} {rank : List ℕ → ℕ} {keep : List ℕ → Bool}
    (hc : c < d) (hw : r + d ≤ w.length) (hb : b ∈ alphabet) (hl : r + c ≤ k) (hk : k ≤ w.length)
    (h : SqFree (ins w k b)) (hkeep : keep (view r d w) = true)
    (ht : test c rank keep (view r d w) = true) :
    keep (view r d (ins w k b)) = true ∧
      rank (view r d (ins w k b)) + (if k = r+c then 1 else 0) ≤ rank (view r d w) := by
  have h1 := ins_drop w (show r ≤ k by omega) hk b
  unfold view at *
  rw [h1]
  by_cases hin : k-r < d
  · have hlen : (w.drop r |>.take d).length = d := by simp; omega
    have hs := take_ok (drop_ok h r) (d+1)
    rw [h1, ins_take _ hin (by simp; omega)] at hs
    have hi := List.all_eq_true.mp ht (k-r) (List.mem_range.mpr (by omega))
    have hk' : ¬ k - r < c := by omega
    simp only [Bool.or_eq_true, decide_eq_true_eq, hk', false_or] at hi
    have hr := List.all_eq_true.mp hi b hb
    simp only [pass_ok hs, Bool.not_true, Bool.or_false, Bool.and_eq_true,
      decide_eq_true_eq, hlen] at hr
    have hv := congrArg (List.take d) (ins_take (w.drop r) hin (by simp; omega) b)
    rw [List.take_take, min_eq_left (by omega)] at hv
    rw [hv]
    simpa only [show k - r = c ↔ k = r + c by omega] using hr
  · rw [ins_static _ (by omega) (by simp; omega), if_neg (by omega)]
    exact ⟨hkeep, le_rfl⟩

theorem progress {c r d N : ℕ} (hc : c < d)
    (w : ℕ → List ℕ) (k : ℕ → ℕ)
    (len : ∀ n, (w n).length = n+1)
    (free : ∀ n, SqFree (w n))
    (grow : ∀ n, k n ≤ (w n).length ∧ ∃ b ∈ alphabet, w (n+1) = ins (w n) (k n) b)
    (enough : r+d ≤ N+1)
    (low : ∀ n ≥ N, r+c ≤ k n)
    (rank : List ℕ → ℕ) (keep : List ℕ → Bool)
    (base : keep (view r d (w N)) = true)
    (checked : ∀ n ≥ N, keep (view r d (w n)) = true →
       test c rank keep (view r d (w n)) = true) :
    ∃ M : ℕ, ∀ n ≥ M, r+c+1 ≤ k n := by
  classical
  let f := fun n => rank (view r d (w n))
  have advance (n) (hn : N ≤ n) (h : keep (view r d (w n)) = true) :
      keep (view r d (w (n+1))) = true ∧
      f (n+1) + (if k n = r+c then 1 else 0) ≤ f n := by
    obtain ⟨hk,b,hb,he⟩ := grow n
    have hs := free (n+1)
    unfold f
    rw [he] at hs ⊢
    exact step hc (by rw [len]; omega) hb (low n hn) hk hs h (checked n hn h)
  have inv (n) (hn : N ≤ n) : keep (view r d (w n)) = true := by
    induction n, hn using Nat.le_induction with
    | base => exact base
    | succ n h ih => exact (advance n h ih).1
  have dec (n) (hn : N ≤ n) := (advance n hn (inv n hn)).2
  have existsVal : ∃ v, ∃ n ≥ N, f n = v := ⟨f N,N,le_rfl,rfl⟩
  obtain ⟨M, hM, he⟩ := Nat.find_spec existsVal
  have const (n) (hn : M ≤ n) : f n = Nat.find existsVal := by
    induction n, hn using Nat.le_induction with
    | base => exact he
    | succ n h ih =>
      have up := dec n (by omega)
      have down := Nat.find_min' existsVal (show ∃ j ≥ N, f j = f (n+1) from ⟨_,by omega,rfl⟩)
      omega
  refine ⟨M, fun n hn => ?_⟩
  have this := dec n (by omega)
  rw [const _ (by omega), const _ hn] at this
  have hlow := low n (by omega)
  split at this <;> omega

-- Split the finite checks to keep each kernel computation small.
theorem both {s : List (List ℕ)} {f : List ℕ → Bool} (m : ℕ)
    (h : (s.take m).all f = true) (g : (s.drop m).all f = true) :
    s.all f = true := by
  have a : (s.take m ++ s.drop m).all f = true := by rw [List.all_append, h, g]; rfl
  rwa [List.take_append_drop] at a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem seed_test : initial.all (test 1 rank1 keep1) = true := by
  iterate 4
    refine both 4 ?_ ?_
    · decide +kernel
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem later_test : (words 11).all (test 2 rank2 (fun _ => true)) = true := by
  iterate 9
    refine both 21 ?_ ?_
    · decide +kernel
  decide +kernel

end CutWindows

open CutWindows Filter

theorem OMA.solution : OMA.R_oeis_a332603_R2.H1 := by
  intro w k len abc free grow seed pos
  have start : ∃ N : ℕ, ∀ n ≥ N, 2 ≤ k n := by
    refine progress (c := 1) (r := 0) (d := 20) (N := 19) (by decide)
      w k len free grow (by decide) pos rank1 keep1 ?_ ?_
    · rw [seed]
      decide
    · intro n _ h
      exact List.all_eq_true.mp seed_test _ (List.contains_iff_mem.mp h)
  have away (r : ℕ) : ∃ N : ℕ, ∀ n ≥ N, r+2 ≤ k n := by
    induction r with
    | zero => exact start
    | succ r ih =>
      obtain ⟨N,hN⟩ := ih
      rw [show r+1+2 = r+2+1 by omega]
      refine progress (c := 2) (r := r) (d := 11) (N := max N (r+11)) (by decide)
        w k len free grow (by omega) (fun n hn => hN n (by omega)) rank2
        (fun _ => true) rfl ?_
      intro n hn _
      have hs := take_ok (drop_ok (free n) r) 11
      have ha : ∀ b ∈ view r 11 (w n), b ∈ alphabet := by
        intro b hb
        exact abc n b (List.mem_of_mem_drop (List.mem_of_mem_take hb))
      have hh := words_ok hs ha
      have hlen : ((w n).drop r |>.take 11).length = 11 := by simp [len]; omega
      rw [hlen] at hh
      exact List.all_eq_true.mp later_test _ hh
  choose N hN using away
  refine ⟨fun i => (w (max (N i) i))[i]'(by rw [len]; omega), fun i => ?_⟩
  apply eventually_atTop.2
  refine ⟨max (N i) i, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rw [List.getElem?_eq_getElem (by rw [len]; omega)]
  | succ n hn ih =>
    obtain ⟨hk,b,_,he⟩ := grow n
    have hi := hN i n (by omega)
    rw [he, List.append_assoc, List.getElem?_append_left (by simp [len]; omega),
      List.getElem?_take_of_lt (by omega)]
    exact ih
