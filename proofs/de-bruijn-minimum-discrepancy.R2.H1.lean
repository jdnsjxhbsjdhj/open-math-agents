import OMAReductions.R_de_bruijn_minimum_discrepancy_R2

-- Credit: @longvvy

/- A circular walk made of permutation rows. The incoming edge of each
row is a loop. On the ordinary letters we translate a zigzag with one
missing difference. Three translates and the unused circuit are cut
and reassembled into four rows, joining the entire walk. -/

namespace PairWalk
open OMA.S_de_bruijn_minimum_discrepancy
open OMA.R_de_bruijn_minimum_discrepancy_R2 (occ_succ)

abbrev Bag := Multiset (ℕ × ℕ)

def arc (x y : ℕ) : Bag := {(x,y)}

def walk (x : ℕ) : List ℕ → Bag
  | [] => 0
  | y :: l => arc x y + walk y l

def stop (x : ℕ) : List ℕ → ℕ
  | [] => x
  | y :: l => stop y l

theorem join (x : ℕ) (l r : List ℕ) :
    walk x (l ++ r) = walk x l + walk (stop x l) r := by
  induction l generalizing x with
  | nil => simp [walk, stop]
  | cons y l ih => simp only [List.cons_append, walk, stop, ih, add_assoc]

theorem lastJoin (x : ℕ) (l r : List ℕ) :
    stop x (l ++ r) = stop (stop x l) r := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => exact ih y

def Fair (k : ℕ) (l : List ℕ) : Prop :=
  ∀ a < k, ∀ b < k, l.count a = l.count b ∧
    ∀ t, (l.take t).count a ≤ (l.take t).count b + 1

def Trip (k x y r : ℕ) (E : Bag) : Prop :=
  ∃ l : List ℕ, l.length = r * k ∧ stop x l = y ∧ walk x l = E ∧
    (∀ z ∈ l, z < k) ∧ Fair k l

variable {k x y z r s : ℕ} {E F : Bag}

theorem Trip.chain (h : Trip k x y r E) (g : Trip k y z s F) : Trip k x z (r+s) (E+F) := by
  obtain ⟨l, hl, rfl, rfl, bl, fl⟩ := h
  obtain ⟨p, hp, rfl, rfl, bp, fp⟩ := g
  refine ⟨l ++ p, by rw [List.length_append, hl, hp, add_mul], lastJoin .., join ..,
    fun a ha => (List.mem_append.mp ha).elim (bl a) (bp a), ?_⟩
  intro a ha b hb
  obtain ⟨e, d⟩ := fl a ha b hb
  obtain ⟨e', d'⟩ := fp a ha b hb
  refine ⟨by simp only [List.count_append, e, e'], fun t => ?_⟩
  rw [List.take_append]
  by_cases ht : t ≤ l.length
  · simpa [Nat.sub_eq_zero_of_le ht] using d t
  · rw [List.take_of_length_le (by omega : l.length ≤ t), List.count_append, List.count_append, e]
    have := d' (t - l.length)
    omega

def bag (l : List ℕ) : Multiset ℕ := l

theorem row {l : List ℕ} (h : bag l = Multiset.range k) (e : stop x l = y) :
    Trip k x y 1 (walk x l) := by
  have hl : l.Perm (List.range k) := Multiset.coe_eq_coe.mp h
  refine ⟨l, by simpa using hl.length_eq, e, rfl,
    fun a ha => List.mem_range.mp (hl.mem_iff.mp ha), ?_⟩
  have c : ∀ a < k, l.count a = 1 := by
    intro a ha
    rw [hl.count_eq, List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr ha)]
  intro a ha b hb
  refine ⟨(c a ha).trans (c b hb).symm, fun t => ?_⟩
  have hle := (List.take_sublist t l).count_le a
  have := c a ha
  omega

def Covers (k : ℕ) (G : Bag) : Prop := ∀ a < k, ∀ b < k, (a,b) ∈ G

def Goal (k : ℕ) := ∃ w : ℕ → Fin k, IsDeBruijn 2 k w ∧
  ∀ s L (a b : Fin k), L ≤ k ^ 2 → occ w a s L ≤ occ w b s L + 2

theorem readEdge {a b x : ℕ} {l : List ℕ} (h : (a,b) ∈ walk x l) :
    ∃ i < l.length, (x :: l)[i]?.getD 0 = a ∧ l[i]?.getD 0 = b := by
  induction l generalizing x with
  | nil => simp [walk] at h
  | cons y l ih =>
    rw [walk, Multiset.mem_add] at h
    rcases h with h | h
    · simp only [arc, Multiset.mem_singleton, Prod.mk.injEq] at h
      exact ⟨0, by simp, h.1.symm, h.2.symm⟩
    · obtain ⟨i, hi, e, f⟩ := ih h
      exact ⟨i+1, by simpa, e, f⟩

theorem addOcc (w : ℕ → Fin k) (a : Fin k) (s t : ℕ) :
    occ w a 0 (s+t) = occ w a 0 s + occ w a s t := by
  induction t with
  | zero => simp [occ]
  | succ t ih => rw [← Nat.add_assoc, occ_succ, ih, occ_succ w a s, zero_add, add_assoc]


theorem stopLast (x : ℕ) (l : List ℕ) : stop x l = (x :: l).getLast?.getD 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => exact ih y

def Limits (k : ℕ) (l : List ℕ) : Prop :=
  ∀ a b : Fin k, l.count a.val = l.count b.val ∧ ∃ d e : ℕ, d + e = 2 ∧
    ∀ i ≤ l.length, (l.take i).count a.val ≤ (l.take i).count b.val + d ∧
      (l.take i).count b.val ≤ (l.take i).count a.val + e

theorem finish {l : List ℕ} (hk : 0 < k) (hl : l.length = k ^ 2)
    (hx : stop x l = x) (hb : ∀ a ∈ l, a < k)
    (hc : Covers k (walk x l)) (hd : Limits k l) : Goal k := by
  have hp : 0 < l.length := by rw [hl]; positivity
  let w (i : ℕ) : Fin k := ⟨l[i % l.length]'(Nat.mod_lt _ hp), hb _ (List.getElem_mem (Nat.mod_lt _ hp))⟩
  have val : ∀ i, i < l.length → (w i).val = l[i]?.getD 0 := by
    intro i hi
    simp [w, Nat.mod_eq_of_lt hi, List.getElem?_eq_getElem hi]
  have per : ∀ i, w (i + l.length) = w i := by intro i; simp [w]
  let f (i : Fin (k^2)) := (w i.val, w (i.val + 1))
  have onto : Function.Surjective f := by
    rintro ⟨a,b⟩
    obtain ⟨i, hi, u, v⟩ := readEdge (hc a.val a.isLt b.val b.isLt)
    cases i with
    | zero =>
      refine ⟨⟨l.length-1, by omega⟩, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · change (w (l.length-1)).val = a.val
        rw [val _ (by omega)]
        rw [stopLast, List.getLast?_eq_getElem?, List.length_cons, Nat.add_sub_cancel] at hx
        rw [show l.length = (l.length-1)+1 by omega, List.getElem?_cons_succ] at hx
        exact hx.trans u
      · change (w (l.length-1+1)).val = b.val
        rw [Nat.sub_add_cancel hp, ← zero_add l.length, per, val _ hp]
        exact v
    | succ i =>
      refine ⟨⟨i, by omega⟩, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · exact (val _ (by omega : i < l.length)).trans u
      · exact (val _ hi).trans v
  have inj := ((Fintype.bijective_iff_surjective_and_card f).2
    ⟨onto, by simp [pow_two]⟩).1
  refine ⟨w, ⟨by simpa only [hl] using per, fun i j hi hj h => ?_⟩, ?_⟩
  · exact congrArg Fin.val (inj (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩)
      (Prod.ext (h 0 (by decide)) (h 1 (by decide))))
  have calcOcc : ∀ (a : Fin k) i, i ≤ l.length →
      occ w a 0 i = (l.take i).count a.val := by
    intro a i
    induction i with
    | zero => simp [occ]
    | succ i ih =>
      intro hi
      have ht : i < l.length := hi
      have he := val i ht
      rw [List.getElem?_eq_getElem ht, Option.getD_some] at he
      rw [occ_succ, ih (by omega), List.take_succ_eq_append_getElem ht, List.count_append]
      simp [Fin.ext_iff, he, List.count_cons]
  intro s L a b _
  obtain ⟨eq, d, e, sum, bd⟩ := hd a b
  have all : ∀ t, occ w a 0 t ≤ occ w b 0 t + d ∧ occ w b 0 t ≤ occ w a 0 t + e := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases ht : t ≤ l.length
      · rw [calcOcc a t ht, calcOcc b t ht]
        exact bd t ht
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge ht)
      have step (c : Fin k) : occ w c 0 (l.length+u) = l.count c.val + occ w c 0 u := by
        rw [addOcc, calcOcc c _ le_rfl, List.take_length]
        simp [occ, add_comm l.length, per]
      rw [step, step]
      have := ih u (by omega)
      omega
  have h₁ := (all (s+L)).1
  rw [addOcc, addOcc] at h₁
  have := (all s).2
  omega

theorem close (hk : 0 < k) (t : Trip k x x k E) (c : Covers k E) : Goal k := by
  obtain ⟨l, hl, hx, rfl, hb, hd⟩ := t
  refine finish hk (by rwa [pow_two]) hx hb c ?_
  intro a b
  exact ⟨(hd _ a.isLt _ b.isLt).1, 1, 1, rfl, fun i _ =>
    ⟨(hd _ a.isLt _ b.isLt).2 i, (hd _ b.isLt _ a.isLt).2 i⟩⟩


def fiveWord : List ℕ :=
  [0,0,1,1,2,3,4,4,0,2,1,3,3,2,0,4,1,0,3,1,4,2,2,4,3]

def spread (a b : ℕ) := if a = b then 1 else
  if a < 2 ∧ a < b then 2 else if b < 2 ∧ b < a then 0 else 1

theorem five : Goal 5 := by
  apply finish (l := fiveWord) (x := 3) (by decide) rfl rfl (by decide)
  · have h : ∀ a b : Fin 5, (a.val,b.val) ∈ walk 3 fiveWord := by decide +kernel
    exact fun a ha b hb => h ⟨a,ha⟩ ⟨b,hb⟩
  · have h : ∀ a b : Fin 5, fiveWord.count a.val = fiveWord.count b.val ∧
        spread a.val b.val + spread b.val a.val = 2 ∧
        ∀ i : Fin 26, (fiveWord.take i.val).count a.val ≤
          (fiveWord.take i.val).count b.val + spread a.val b.val := by decide +kernel
    intro a b
    exact ⟨(h a b).1, _, _, (h a b).2.1, fun i hi =>
      ⟨(h a b).2.2 ⟨i, Nat.lt_succ_of_le hi⟩, (h b a).2.2 ⟨i, Nat.lt_succ_of_le hi⟩⟩⟩

theorem coverFin {G : Bag} (h : ∀ a b : Fin k, (a.val,b.val) ∈ G) : Covers k G :=
  fun a ha b hb => h ⟨a,ha⟩ ⟨b,hb⟩


theorem small6 : Goal 6 := by
  have h0 := row (k := 6) (x := 5) (y := 1) (l := [5,0,4,2,3,1]) (by decide) rfl
  have h1 := row (k := 6) (x := 1) (y := 4) (l := [1,3,2,0,5,4]) (by decide) rfl
  have h2 := row (k := 6) (x := 4) (y := 2) (l := [4,1,0,3,5,2]) (by decide) rfl
  have h3 := row (k := 6) (x := 2) (y := 0) (l := [2,1,5,3,4,0]) (by decide) rfl
  have h4 := row (k := 6) (x := 0) (y := 3) (l := [0,2,5,1,4,3]) (by decide) rfl
  have h5 := row (k := 6) (x := 3) (y := 5) (l := [3,0,1,2,4,5]) (by decide) rfl
  exact close (k := 6) (by decide) ((((((h0.chain h1).chain h2).chain h3).chain h4).chain h5)) (coverFin (by decide +kernel))

theorem small8 : Goal 8 := by
  have h0 := row (k := 8) (x := 7) (y := 0) (l := [7,1,4,3,5,2,6,0]) (by decide) rfl
  have h1 := row (k := 8) (x := 0) (y := 5) (l := [0,4,2,1,3,6,7,5]) (by decide) rfl
  have h2 := row (k := 8) (x := 5) (y := 1) (l := [5,6,2,3,4,7,0,1]) (by decide) rfl
  have h3 := row (k := 8) (x := 1) (y := 6) (l := [1,5,3,2,4,0,7,6]) (by decide) rfl
  have h4 := row (k := 8) (x := 6) (y := 4) (l := [6,3,1,0,2,5,7,4]) (by decide) rfl
  have h5 := row (k := 8) (x := 4) (y := 2) (l := [4,1,6,5,0,3,7,2]) (by decide) rfl
  have h6 := row (k := 8) (x := 2) (y := 3) (l := [2,0,5,4,6,1,7,3]) (by decide) rfl
  have h7 := row (k := 8) (x := 3) (y := 7) (l := [3,0,6,4,5,1,2,7]) (by decide) rfl
  exact close (k := 8) (by decide) ((((((((h0.chain h1).chain h2).chain h3).chain h4).chain h5).chain h6).chain h7)) (coverFin (by decide +kernel))

theorem small10 : Goal 10 := by
  have h0 := row (k := 10) (x := 9) (y := 1) (l := [9,0,5,3,4,8,2,7,6,1]) (by decide) rfl
  have h1 := row (k := 10) (x := 1) (y := 8) (l := [1,7,3,5,4,2,6,0,9,8]) (by decide) rfl
  have h2 := row (k := 10) (x := 8) (y := 6) (l := [8,5,1,3,2,0,4,7,9,6]) (by decide) rfl
  have h3 := row (k := 10) (x := 6) (y := 4) (l := [6,3,8,1,0,7,2,5,9,4]) (by decide) rfl
  have h4 := row (k := 10) (x := 4) (y := 2) (l := [4,1,6,8,7,5,0,3,9,2]) (by decide) rfl
  have h5 := row (k := 10) (x := 2) (y := 0) (l := [2,8,4,5,6,7,1,9,3,0]) (by decide) rfl
  have h6 := row (k := 10) (x := 0) (y := 7) (l := [0,6,2,4,3,1,5,8,9,7]) (by decide) rfl
  have h7 := row (k := 10) (x := 7) (y := 5) (l := [7,4,0,2,1,8,3,6,9,5]) (by decide) rfl
  have h8 := row (k := 10) (x := 5) (y := 3) (l := [5,7,0,8,6,4,9,1,2,3]) (by decide) rfl
  have h9 := row (k := 10) (x := 3) (y := 9) (l := [3,7,8,0,1,4,6,5,2,9]) (by decide) rfl
  exact close (k := 10) (by decide) ((((((((((h0.chain h1).chain h2).chain h3).chain h4).chain h5).chain h6).chain h7).chain h8).chain h9)) (coverFin (by decide +kernel))


/- Ordinary letters are residues 0,...,n-1. Letter n is held fixed.
A template lists the nonzero residues. Its consecutive differences
list every residue except 0 and 1. -/
def plus (n i a : ℕ) := if i+a < n then i+a else i+a-n
def delta (n a b : ℕ) := if a ≤ b then b-a else n+b-a

structure Pattern (n d : ℕ) (f : ℕ → ℕ) : Prop where
  size : 2 ≤ n
  head : f 1 = d
  bd : ∀ j, 1 ≤ j → j < n → 0 < f j ∧ f j < n
  onto : ∀ a, 0 < a → a < n → ∃ j, 1 ≤ j ∧ j < n ∧ f j = a
  dif : ∀ a, 1 < a → a < n → ∃ j, 1 ≤ j ∧ j+1 < n ∧ delta n (f j) (f (j+1)) = a

variable {n d : ℕ} {f : ℕ → ℕ}

def seg (g : ℕ → ℕ) (a b : ℕ) := (List.range' a (b-a)).map g

theorem segLen (g : ℕ → ℕ) (a b : ℕ) : (seg g a b).length = b-a := by simp [seg]

theorem segAdd (g : ℕ → ℕ) {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) :
    seg g a c = seg g a b ++ seg g b c := by
  unfold seg
  rw [← List.map_append]
  have e := List.range'_append (s := a) (m := b-a) (n := c-b) (step := 1)
  rw [one_mul, show a+(b-a) = b by omega, show b-a+(c-b) = c-a by omega] at e
  rw [e]

theorem segOne (g : ℕ → ℕ) {a b : ℕ} (h : b = a+1) : seg g a b = [g a] := by
  rw [seg, show b-a = 1 by omega]
  rfl

theorem segGet (g : ℕ → ℕ) {a b j : ℕ} (u : a ≤ j) (v : j < b) :
    g j ∈ seg g a b := by
  apply List.mem_map.mpr
  exact ⟨j, List.mem_range'.mpr ⟨j-a, by omega, by omega⟩, rfl⟩

theorem segEdge (g : ℕ → ℕ) {a b j : ℕ} (u : a ≤ j) (v : j+1 < b)
    (x : ℕ) : (g j,g (j+1)) ∈ walk x (seg g a b) := by
  rw [segAdd g u (by omega : j ≤ b), join, Multiset.mem_add]
  right
  rw [segAdd g (by omega : j ≤ j+1) (by omega : j+1 ≤ b), segOne g rfl,
    segAdd g (by omega : j+1 ≤ j+2) (by omega : j+2 ≤ b), segOne g rfl]
  simp [walk, arc]

theorem segStop (g : ℕ → ℕ) {a b : ℕ} (u : a < b) (x : ℕ) :
    stop x (seg g a b) = g (b-1) := by
  rw [segAdd g (by omega : a ≤ b-1) (by omega : b-1 ≤ b),
    segOne g (by omega : b = b-1+1), lastJoin]
  simp [stop]

def tr (n : ℕ) (f : ℕ → ℕ) (i j : ℕ) := plus n i (f j)
def block (n : ℕ) (f : ℕ → ℕ) (i : ℕ) := seg (tr n f i) 1 n ++ [n,i]
def std (n d : ℕ) (f : ℕ → ℕ) (i : ℕ) := walk (plus n i d) (block n f i)
def circuit (n : ℕ) := walk 0 (seg id 1 n ++ [0])

theorem blockBag (p : Pattern n d f) {i : ℕ} (hi : i < n) :
    bag (block n f i) = Multiset.range (n+1) := by
  apply Multiset.coe_eq_coe.mpr
  apply List.Perm.symm
  apply List.Subperm.perm_of_length_le
  · apply List.nodup_range.subperm
    intro a ha
    have ha' := List.mem_range.mp ha
    rw [block, List.mem_append]
    by_cases h : a = n ∨ a = i
    · right; simpa using h
    have hb : 0 < delta n i a ∧ delta n i a < n := by
      unfold delta; split <;> omega
    obtain ⟨j, hj, hj', he⟩ := p.onto _ hb.1 hb.2
    have eq : tr n f i j = a := by
      rw [tr, he]
      unfold plus delta
      split_ifs <;> omega
    exact Or.inl (eq ▸ segGet (tr n f i) hj hj')
  · have := p.size
    simp only [block, List.length_append, segLen, List.length_cons, List.length_nil, List.length_range]
    omega

theorem standard (p : Pattern n d f) (i : ℕ) (hi : i < n) :
    Trip (n+1) (plus n i d) i 1 (std n d f i) :=
  row (blockBag p hi) (by rw [block, lastJoin]; simp [stop])

theorem succEdge (hn : 2 ≤ n) (a : ℕ) (ha : a < n) :
    (a,plus n a 1) ∈ circuit n := by
  unfold circuit plus
  rw [join, segStop id (by omega : 1 < n), Multiset.mem_add]
  split
  · left
    by_cases h : a = 0
    · subst a
      rw [segAdd id (by decide : 1 ≤ 2) hn, segOne id rfl]
      simp [walk, arc]
    · exact segEdge id (by omega : 1 ≤ a) (by omega : a+1 < n) 0
  · right
    rw [show a+1-n = 0 by omega, show a = n-1 by omega]
    simp [walk, arc]

theorem translate (ha : x < n) (hb : y < n) :
    delta n x y < n ∧ plus n (delta n x y) x = y := by
  unfold plus delta
  split_ifs <;> omega

theorem total (p : Pattern n d f) (G : Bag) (hX : (n,n) ∈ G)
    (hc : ∀ e ∈ circuit n, e ∈ G)
    (hs : ∀ i < n, ∀ e ∈ std n d f i, e ∈ G) : Covers (n+1) G := by
  intro a ha b hb
  have hn := p.size
  by_cases hx : a = n
  · subst a
    by_cases h : b = n
    · exact h ▸ hX
    apply hs b (by omega)
    rw [std, block, join, Multiset.mem_add]
    right
    simp [walk, arc]
  have ha' : a < n := by omega
  by_cases hy : b = n
  · subst b
    have u := (p.bd (n-1) (by omega) (by omega)).2
    obtain ⟨hi,he⟩ := translate u ha'
    apply hs _ hi
    rw [std, block, join, segStop _ (by omega : 1 < n), tr, he, Multiset.mem_add]
    right
    simp [walk, arc]
  have hb' : b < n := by omega
  by_cases h : a = b
  · subst b
    have u := (p.bd 1 le_rfl (by omega)).2
    rw [p.head] at u
    obtain ⟨hi, he⟩ := translate u ha'
    apply hs _ hi
    rw [std, block, join, segAdd _ (by decide : 1 ≤ 2) hn, segOne _ rfl, he]
    simp [tr, p.head, he, walk, arc]
  by_cases h1 : delta n a b = 1
  · have e : plus n a 1 = b := by
      unfold plus; unfold delta at h1; split_ifs at * <;> omega
    exact hc _ (e ▸ succEdge hn a ha')
  have u : 1 < delta n a b := by unfold delta at *; split_ifs at * <;> omega
  obtain ⟨j,hj,hj',hd⟩ := p.dif _ u (translate ha' hb').1
  have hfj := (p.bd j hj (by omega)).2
  have hfk := (p.bd (j+1) (by omega) hj').2
  obtain ⟨hi, he⟩ := translate hfj ha'
  apply hs _ hi
  rw [std, block, join, Multiset.mem_add]
  left
  have he' : plus n (delta n (f j) a) (f (j+1)) = b := by
    unfold plus delta at he ⊢
    unfold delta at hd
    split_ifs at hd he ⊢ <;> omega
  have hpair := segEdge (tr n f (delta n (f j) a)) hj hj' (plus n (delta n (f j) a) d)
  rwa [tr, tr, he, he'] at hpair


def zig (n j : ℕ) := if j % 2 = 1 then (j+1)/2 else n-j/2

theorem zigPat (hn : 6 ≤ n) (ev : n % 2 = 0) : Pattern n 1 (zig n) where
  size := by omega
  head := by simp [zig]
  bd := by intro j u v; unfold zig; split <;> omega
  onto := by
    intro a ha ha'
    by_cases h : 2*a ≤ n
    · refine ⟨2*a-1, by omega, by omega, ?_⟩
      unfold zig; split <;> omega
    · refine ⟨2*(n-a), by omega, by omega, ?_⟩
      unfold zig; split <;> omega
  dif := by
    intro a ha ha'
    by_cases h : a % 2 = 1
    · refine ⟨a-1, by omega, by omega, ?_⟩
      unfold delta zig; split_ifs <;> omega
    · refine ⟨n-a-1, by omega, by omega, ?_⟩
      unfold delta zig; split_ifs <;> omega

def foldZ (n j : ℕ) :=
  if j ≤ n/2 then (if j % 2 = 1 then j+1 else n+1-j)
  else if j % 2 = 1 then j else n-j

theorem foldDif (hn : 11 ≤ n) (odd : n % 2 = 1) (j : ℕ) (hj : 1 ≤ j) (hj' : j < n/2) :
    (∃ i, 1 ≤ i ∧ i+1 < n ∧ delta n (foldZ n i) (foldZ n (i+1)) = 2*j+1) ∧
    (∃ i, 1 ≤ i ∧ i+1 < n ∧ delta n (foldZ n i) (foldZ n (i+1)) = n-(2*j+1)) := by
  have lo : ∀ i, i ≤ n/2 → foldZ n i = if i%2 = 1 then i+1 else n+1-i :=
    fun i hi => if_pos hi
  have up : ∀ i, n/2 < i → foldZ n i = if i%2 = 1 then i else n-i :=
    fun i hi => if_neg (by omega)
  by_cases h : j % 2 = 1
  · constructor
    · refine ⟨n-1-j, by omega, by omega, ?_⟩
      rw [up _ (by omega), up _ (by omega)]
      unfold delta; split_ifs <;> omega
    · refine ⟨j, hj, by omega, ?_⟩
      rw [lo _ (by omega), lo _ (by omega)]
      unfold delta; split_ifs <;> omega
  · constructor
    · refine ⟨j, hj, by omega, ?_⟩
      rw [lo _ (by omega), lo _ (by omega)]
      unfold delta; split_ifs <;> omega
    · refine ⟨n-1-j, by omega, by omega, ?_⟩
      rw [up _ (by omega), up _ (by omega)]
      unfold delta; split_ifs <;> omega

theorem foldPat (hn : 11 ≤ n) (odd : n % 2 = 1) : Pattern n 2 (foldZ n) where
  size := by omega
  head := by unfold foldZ; split_ifs <;> omega
  bd := by intro j u v; unfold foldZ; split_ifs <;> omega
  onto := by
    intro a ha hb
    by_cases h : a % 2 = 1
    · by_cases h' : a ≤ n/2
      · refine ⟨n-a, by omega, by omega, ?_⟩
        unfold foldZ; split_ifs <;> omega
      · refine ⟨a, ha, hb, ?_⟩
        unfold foldZ; split_ifs; omega
    · by_cases h' : a-1 ≤ n/2
      · refine ⟨a-1, by omega, by omega, ?_⟩
        unfold foldZ; split_ifs <;> omega
      · refine ⟨n+1-a, by omega, by omega, ?_⟩
        unfold foldZ; split_ifs <;> omega
  dif := by
    intro a ha hb
    by_cases e : a = n-1
    · refine ⟨n/2, by omega, by omega, ?_⟩
      unfold delta foldZ
      rw [if_pos le_rfl, if_neg (by omega : ¬ n/2+1 ≤ n/2)]
      split_ifs <;> omega
    by_cases h : a % 2 = 1
    · have t := (foldDif hn odd (a/2) (by omega) (by omega)).1
      rwa [show 2*(a/2)+1 = a by omega] at t
    · have t := (foldDif hn odd ((n-a)/2) (by omega) (by omega)).2
      rwa [show n-(2*((n-a)/2)+1) = a by omega] at t


theorem cutL (g : ℕ → ℕ) {a b : ℕ} (h : a < b) :
    seg g a b = g a :: seg g (a+1) b := by
  rw [segAdd g (by omega : a ≤ a+1) (by omega : a+1 ≤ b), segOne g rfl]
  rfl

theorem cutR (g : ℕ → ℕ) {a b c : ℕ} (h : a ≤ c) (e : c+1 = b) :
    seg g a b = seg g a c ++ [g c] := by
  rw [segAdd g h (by omega : c ≤ b), segOne g e.symm]

theorem segEnd (g : ℕ → ℕ) {a b : ℕ} (h : a+1 ≤ b) :
    stop (g a) (seg g (a+1) b) = g (b-1) := by
  have e := segStop g (a := a) (b := b) (by omega) 0
  rwa [cutL _ (by omega : a < b), stop] at e

theorem idBag (n : ℕ) (hn : 1 ≤ n) : bag (seg id 1 n ++ [0,n]) = Multiset.range (n+1) := by
  apply Multiset.coe_eq_coe.mpr
  apply List.Perm.symm
  apply List.Subperm.perm_of_length_le
  · apply List.nodup_range.subperm
    intro a ha
    have := List.mem_range.mp ha
    by_cases h : a = 0 ∨ a = n
    · exact List.mem_append.mpr (Or.inr (by simpa using h))
    · exact List.mem_append.mpr (Or.inl (segGet id (by omega : 1 ≤ a) (by omega : a < n)))
  · simp only [List.length_range, List.length_append, segLen, List.length_cons, List.length_nil]
    omega

theorem bagCons (x : ℕ) (l : List ℕ) : bag (x :: l) = {x} + bag l := by
  simp [bag]

theorem bagAdd (l p : List ℕ) : bag (l ++ p) = bag l + bag p := rfl
theorem bagNil : bag [] = 0 := rfl


theorem zigTrade {m : ℕ} (hn : 6 ≤ n) (hm : n = 2*m) (p : Pattern n 1 f) (u v w a b : List ℕ)
    (h0 : block n f 0 = [1] ++ u ++ [m-1,m+1,m,n,0])
    (h1 : block n f 1 = [2] ++ v ++ [m+1,n,1])
    (h2 : block n f (m+1) = [m+2] ++ w ++ [0,2,1,n,m+1])
    (h3 : seg id 1 n = [1,2] ++ a ++ [m,m+1,m+2] ++ b)
    (ha : stop 2 a = m-1) :
    ∃ A B C D : Bag,
      Trip (n+1) 1 n 1 A ∧
      Trip (n+1) n (m+1) 1 B ∧
      Trip (n+1) 2 0 1 C ∧
      Trip (n+1) (m+2) 1 1 D ∧
      A + B + C + D = std n 1 f 0 + std n 1 f 1 + std n 1 f (m+1) + circuit n + arc n n := by
  have t0 : Trip (n+1) 1 n 1 (walk 1 ([1,2] ++ v ++ [m+1,n])) := by
    apply row
    · rw [← blockBag p (by omega : 1 < n), h1]
      simp only [bagAdd, bagCons, bagNil, add_zero]
      ac_rfl
    · simp only [lastJoin, stop]
  have t1 : Trip (n+1) n (m+1) 1 (walk n ([n,0,1] ++ u ++ [m-1,m,m+1])) := by
    apply row
    · rw [← blockBag p (by omega : 0 < n), h0]
      simp only [bagAdd, bagCons, bagNil, add_zero]
      ac_rfl
    · simp only [lastJoin, stop]
  have t2 : Trip (n+1) 2 0 1 (walk 2 ([2,1,n,m+1,m+2] ++ w ++ [0])) := by
    apply row
    · rw [← blockBag p (by omega : (m+1) < n), h2]
      simp only [bagAdd, bagCons, bagNil, add_zero]
      ac_rfl
    · simp only [lastJoin, stop]
  have t3 : Trip (n+1) (m+2) 1 1 (walk (m+2) ([m+2] ++ b ++ [0,2] ++ a ++ [m+1,m,n,1])) := by
    apply row
    · rw [← idBag n (by omega), h3]
      simp only [bagAdd, bagCons, bagNil, add_zero]
      ac_rfl
    · simp only [lastJoin, stop]
  refine ⟨_, _, _, _, t0, t1, t2, t3, ?_⟩
  unfold std circuit
  rw [h0, h1, h2, h3,
    show plus n 0 1 = 1 by unfold plus; split <;> omega,
    show plus n 1 1 = 2 by unfold plus; split <;> omega,
    show plus n (m+1) 1 = (m+2) by unfold plus; split <;> omega]
  simp only [join, lastJoin, walk, stop, ha, add_zero]
  ac_rfl


theorem foldZTrade (hn : 11 ≤ n) (p : Pattern n 2 f) (u v w a : List ℕ)
    (h0 : block n f 0 = [2,n-1,4,n-3,6] ++ u ++ [n-4,3,n-2,1,n,0])
    (h1 : block n f 1 = [3,0,5,n-2] ++ v ++ [n-1,2,n,1])
    (h2 : block n f 3 = [5,2,7] ++ w ++ [n-1,6,1,4,n,3])
    (h3 : seg id 1 n = [1,2,3,4,5,6,7] ++ a ++ [n-3,n-2,n-1])
    (ha : stop 7 a = n-4) :
    ∃ A B C D : Bag,
      Trip (n+1) 5 n 1 A ∧
      Trip (n+1) n 3 1 B ∧
      Trip (n+1) 3 1 1 C ∧
      Trip (n+1) 2 0 1 D ∧
      A + B + C + D = std n 2 f 0 + std n 2 f 1 + std n 2 f 3 + circuit n + arc n n := by
  have t0 : Trip (n+1) 5 n 1 (walk 5 ([5,2,3,n-2] ++ v ++ [n-1,0,1,n])) := by
    apply row
    · rw [← blockBag p (by omega : 1 < n), h1]
      simp only [bagAdd, bagCons, bagNil, add_zero]
      ac_rfl
    · simp only [lastJoin, stop]
  have t1 : Trip (n+1) n 3 1 (walk n ([n,0,5,n-2,n-1,4,n-3,6,1,2,7] ++ a ++ [3])) := by
    apply row
    · rw [← idBag n (by omega), h3]
      simp only [bagAdd, bagCons, bagNil, add_zero]
      ac_rfl
    · simp only [lastJoin, stop]
  have t2 : Trip (n+1) 3 1 1 (walk 3 ([3,4,5,6,7] ++ w ++ [n-1,2,n,1])) := by
    apply row
    · rw [← blockBag p (by omega : 3 < n), h2]
      simp only [bagAdd, bagCons, bagNil, add_zero]
      ac_rfl
    · simp only [lastJoin, stop]
  have t3 : Trip (n+1) 2 0 1 (walk 2 ([2,n-1,6] ++ u ++ [n-4,n-3,n-2,1,4,n,3,0])) := by
    apply row
    · rw [← blockBag p (by omega : 0 < n), h0]
      simp only [bagAdd, bagCons, bagNil, add_zero]
      ac_rfl
    · simp only [lastJoin, stop]
  refine ⟨_, _, _, _, t0, t1, t2, t3, ?_⟩
  unfold std circuit
  rw [h0, h1, h2, h3,
    show plus n 0 2 = 2 by unfold plus; split <;> omega,
    show plus n 1 2 = 3 by unfold plus; split <;> omega,
    show plus n 3 2 = 5 by unfold plus; split <;> omega]
  simp only [join, lastJoin, walk, stop, ha, add_zero]
  ac_rfl


/- A run of unmodified rows in descending order of their translation. -/
theorem strip (p : Pattern n d f) (a t : ℕ) (h : a+d*t < n) :
    ∃ G, Trip (n+1) (plus n (a+d*t) d) a (t+1) G ∧
      ∀ j ≤ t, ∀ e ∈ std n d f (a+d*j), e ∈ G := by
  induction t with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero] at h ⊢
    refine ⟨_, standard p a h, ?_⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    simp
  | succ t ih =>
    have ht : a+d*t+d = a+d*(t+1) := by rw [Nat.mul_succ, add_assoc]
    obtain ⟨G, U, V⟩ := ih (by omega)
    rw [show plus n (a+d*t) d = a+d*(t+1) from (if_pos (by omega)).trans ht] at U
    have W := (standard p _ h).chain U
    rw [show 1+(t+1) = t+1+1 by omega] at W
    refine ⟨_, W, fun j hj e he => Multiset.mem_add.mpr ?_⟩
    by_cases heq : j = t+1
    · exact Or.inl (heq ▸ he)
    · exact Or.inr (V j (by omega) e he)

theorem combine {a b c u v t q : ℕ} {A B C D G H : Bag}
    (p : Pattern n d f)
    (he : A+B+C+D = std n d f a + std n d f b + std n d f c + circuit n + arc n n)
    (hg : ∀ j ≤ t, ∀ e ∈ std n d f (u+d*j), e ∈ G)
    (hh : ∀ j ≤ q, ∀ e ∈ std n d f (v+d*j), e ∈ H)
    (all : ∀ i < n, i = a ∨ i = b ∨ i = c ∨
      (∃ j ≤ t, i = u+d*j) ∨ ∃ j ≤ q, i = v+d*j) :
    Covers (n+1) (A+B+C+D+G+H) := by
  rw [he]
  apply total p
  · simp [arc]
  · intro e h; simp [h]
  · intro i hi e h
    rcases all i hi with rfl | rfl | rfl | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [hg j hj e h]
    · simp [hh j hj e h]


theorem zigPieces {m : ℕ} (hn : 6 ≤ n) (hm : n = 2*m) :
    ∃ A B C D : Bag,
      Trip (n+1) 1 n 1 A ∧
      Trip (n+1) n (m+1) 1 B ∧
      Trip (n+1) 2 0 1 C ∧
      Trip (n+1) (m+2) 1 1 D ∧
      A + B + C + D = std n 1 (zig n) 0 + std n 1 (zig n) 1 + std n 1 (zig n) (m+1) + circuit n + arc n n := by
  apply zigTrade hn hm (zigPat hn (by omega))
    (seg (tr n (zig n) 0) 2 (n-3))
    (seg (tr n (zig n) 1) 2 (n-1))
    (seg (tr n (zig n) (m+1)) 2 (n-3))
    (seg id 3 m) (seg id (m+3) n)
  · rw [block, cutL _ (by omega : 1 < n),
      cutR _ (by omega : 2 ≤ n-1) (by omega),
      cutR _ (by omega : 2 ≤ n-2) (by omega),
      cutR _ (by omega : 2 ≤ n-3) (by omega)]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, List.append_cancel_left_eq]
    all_goals repeat' first | apply And.intro | exact True.intro
    all_goals unfold tr plus zig; split_ifs <;> omega
  · rw [block, cutL _ (by omega : 1 < n),
      cutR _ (by omega : 2 ≤ n-1) (by omega)]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, List.append_cancel_left_eq]
    all_goals repeat' first | apply And.intro | exact True.intro
    all_goals unfold tr plus zig; split_ifs <;> omega
  · rw [block, cutL _ (by omega : 1 < n),
      cutR _ (by omega : 2 ≤ n-1) (by omega),
      cutR _ (by omega : 2 ≤ n-2) (by omega),
      cutR _ (by omega : 2 ≤ n-3) (by omega)]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, List.append_cancel_left_eq]
    all_goals repeat' first | apply And.intro | exact True.intro
    all_goals unfold tr plus zig; split_ifs <;> omega
  · rw [segAdd id (by omega : 1 ≤ m) (by omega : m ≤ n),
      cutL _ (by omega : 1 < m), cutL _ (by omega : 2 < m),
      cutL _ (by omega : m < n), cutL _ (by omega : m+1 < n), cutL _ (by omega : m+2 < n)]
    simp only [List.append_assoc, List.cons_append, List.nil_append, id_eq]
  · exact segEnd id (by omega : 2+1 ≤ m)

theorem foldZPieces (hn : 11 ≤ n) (odd : n % 2 = 1) :
    ∃ A B C D : Bag,
      Trip (n+1) 5 n 1 A ∧
      Trip (n+1) n 3 1 B ∧
      Trip (n+1) 3 1 1 C ∧
      Trip (n+1) 2 0 1 D ∧
      A + B + C + D = std n 2 (foldZ n) 0 + std n 2 (foldZ n) 1 + std n 2 (foldZ n) 3 + circuit n + arc n n := by
  apply foldZTrade hn (foldPat hn odd)
    (seg (tr n (foldZ n) 0) 6 (n-4))
    (seg (tr n (foldZ n) 1) 5 (n-2))
    (seg (tr n (foldZ n) 3) 4 (n-4))
    (seg id 8 (n-3))
  · rw [block, cutL _ (by omega : 1 < n),
      cutL _ (by omega : 2 < n),
      cutL _ (by omega : 3 < n),
      cutL _ (by omega : 4 < n),
      cutL _ (by omega : 5 < n),
      cutR _ (by omega : 6 ≤ n-1) (by omega),
      cutR _ (by omega : 6 ≤ n-2) (by omega),
      cutR _ (by omega : 6 ≤ n-3) (by omega),
      cutR _ (by omega : 6 ≤ n-4) (by omega)]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, List.append_cancel_left_eq]
    all_goals repeat' first | apply And.intro | exact True.intro
    all_goals norm_num [tr, plus, foldZ]; split_ifs <;> omega
  · rw [block, cutL _ (by omega : 1 < n),
      cutL _ (by omega : 2 < n),
      cutL _ (by omega : 3 < n),
      cutL _ (by omega : 4 < n),
      cutR _ (by omega : 5 ≤ n-1) (by omega),
      cutR _ (by omega : 5 ≤ n-2) (by omega)]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, List.append_cancel_left_eq]
    all_goals repeat' first | apply And.intro | exact True.intro
    all_goals norm_num [tr, plus, foldZ]; split_ifs <;> omega
  · rw [block, cutL _ (by omega : 1 < n),
      cutL _ (by omega : 2 < n),
      cutL _ (by omega : 3 < n),
      cutR _ (by omega : 4 ≤ n-1) (by omega),
      cutR _ (by omega : 4 ≤ n-2) (by omega),
      cutR _ (by omega : 4 ≤ n-3) (by omega),
      cutR _ (by omega : 4 ≤ n-4) (by omega)]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, List.append_cancel_left_eq]
    all_goals repeat' first | apply And.intro | exact True.intro
    all_goals norm_num [tr, plus, foldZ]; split_ifs <;> omega
  · rw [cutL _ (by omega : 1 < n),
      cutL _ (by omega : 2 < n),
      cutL _ (by omega : 3 < n),
      cutL _ (by omega : 4 < n),
      cutL _ (by omega : 5 < n),
      cutL _ (by omega : 6 < n),
      cutL _ (by omega : 7 < n),
      cutR _ (by omega : 8 ≤ n-1) (by omega),
      cutR _ (by omega : 8 ≤ n-2) (by omega),
      cutR _ (by omega : 8 ≤ n-3) (by omega)]
    simp only [List.append_assoc, List.cons_append, List.nil_append, id_eq]
  · have e := segEnd id (by omega : 7+1 ≤ n-3)
    rwa [show n-3-1 = n-4 by omega] at e


theorem zigDone {m : ℕ} (hn : 6 ≤ n) (hm : n = 2*m) : Goal (n+1) := by
  have p := zigPat hn (by omega)
  obtain ⟨A,B,C,D,hA,hB,hC,hD,he⟩ := zigPieces hn hm
  obtain ⟨G,g,hg⟩ := strip p 2 (m-2) (by omega)
  obtain ⟨H,h,hh⟩ := strip p (m+2) (m-3) (by omega)
  rw [show plus n (2+1*(m-2)) 1 = m+1 by unfold plus; split <;> omega] at g
  rw [show plus n (m+2+1*(m-3)) 1 = 0 by unfold plus; split <;> omega] at h
  have T := (((((hA.chain hB).chain g).chain hC).chain h).chain hD)
  rw [show 1+1+(m-2+1)+1+(m-3+1)+1 = n+1 by omega,
    show A+B+G+C+H+D = A+B+C+D+G+H by ac_rfl] at T
  apply close (by omega) T
  apply combine p he hg hh
  intro i hi
  by_cases lo : i ≤ m
  · by_cases small : i < 2
    · rcases (show i = 0 ∨ i = 1 by omega) with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i-2, by omega, by omega⟩)))
  by_cases eq : i = m+1
  · exact Or.inr (Or.inr (Or.inl eq))
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i-(m+2), by omega, by omega⟩)))

theorem foldDone (hn : 11 ≤ n) (odd : n % 2 = 1) : Goal (n+1) := by
  have p := foldPat hn odd
  obtain ⟨A,B,C,D,hA,hB,hC,hD,he⟩ := foldZPieces hn odd
  obtain ⟨G,g,hg⟩ := strip p 2 (n/2-1) (by omega)
  obtain ⟨H,h,hh⟩ := strip p 5 (n/2-3) (by omega)
  rw [show plus n (2+2*(n/2-1)) 2 = 1 by unfold plus; split <;> omega] at g
  rw [show plus n (5+2*(n/2-3)) 2 = 0 by unfold plus; split <;> omega] at h
  have T := (((((hA.chain hB).chain hC).chain g).chain hD).chain h)
  rw [show 1+1+1+(n/2-1+1)+1+(n/2-3+1) = n+1 by omega,
    show A+B+C+G+D+H = A+B+C+D+G+H by ac_rfl] at T
  apply close (by omega) T
  apply combine p he hg hh
  intro i hi
  by_cases eq : i = 0 ∨ i = 1 ∨ i = 3
  · exact eq.imp_right (fun e => e.imp_right Or.inl)
  by_cases even : i % 2 = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(i-2)/2, by omega, by omega⟩)))
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(i-5)/2, by omega, by omega⟩)))

end PairWalk

theorem OMA.solution : OMA.R_de_bruijn_minimum_discrepancy_R2.H1 := by
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  by_cases h : n = 4
  · subst n; exact PairWalk.five
  by_cases ev : n % 2 = 0
  · exact PairWalk.zigDone (m := n/2) (by omega) (by omega)
  by_cases large : 11 ≤ n
  · exact PairWalk.foldDone large (by omega)
  rcases (show n = 5 ∨ n = 7 ∨ n = 9 by omega) with rfl | rfl | rfl
  · exact PairWalk.small6
  · exact PairWalk.small8
  · exact PairWalk.small10
