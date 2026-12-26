import OMAStatements.S_mdf_002_c_rank_barriers_binary_tensors

-- Problem: mdf-002-c-rank-barriers-binary-tensors
-- Upstream: https://lefttosolve.com/p/mdf-002-c-rank-barriers-binary-tensors
-- Credit: @EugeneDraitsev

/- At every step we exhibit a partition into lines and a matching
lower bound. Each part has one distinguished cell (a token). No box
contained in the support can contain two tokens. -/
namespace RankPath
open OMA.S_mdf_002_c_rank_barriers_binary_tensors Finset Classical
noncomputable section

/- A set lying in one row or one column (with fixed layer) is a box. -/
lemma line_box {B : Table} {p : Cell} (hp : p ∈ B)
    (h : (∀ q ∈ B, q.1 = p.1 ∧ q.2.2 = p.2.2) ∨ ∀ q ∈ B, q.2.1 = p.2.1 ∧ q.2.2 = p.2.2) :
    IsBox B := by
  obtain ⟨a,b,c⟩ := p
  exact ⟨⟨_,hp⟩,{x | (x,b,c) ∈ B},{y | (a,y,c) ∈ B},{c},by ext ⟨x,y,z⟩; simp; grind⟩

lemma partition_keys {S : Table} {F : Finset Cell} {key : Cell → Cell}
    (mem : ∀ p ∈ S, key p ∈ F) (sub : ∀ p ∈ F, p ∈ S) (fixed : ∀ p ∈ F, key p = p)
    (line : ∀ p, (∀ q, key q = p → q.1 = p.1 ∧ q.2.2 = p.2.2) ∨
      ∀ q, key q = p → q.2.1 = p.2.1 ∧ q.2.2 = p.2.2) :
    Partition S F.card := by
  let e := F.equivFin.symm
  refine ⟨fun i => {q ∈ S | key q = e i},fun i => line_box ⟨sub _ (e i).2,fixed _ (e i).2⟩
    ((line _).imp (fun l q h => l q h.2) fun l q h => l q h.2),
    fun i j h => Set.disjoint_left.2 fun _ a b => h (e.injective (Subtype.ext (a.2.symm.trans b.2))),?_⟩
  ext q
  rw [Set.mem_iUnion]
  exact ⟨fun ⟨_,h⟩ => h.1, fun h => (e.surjective ⟨_,mem q h⟩).imp fun i hi => ⟨h,by rw [hi]⟩⟩

lemma partition_bot {S : Table} {F : Finset Cell} (sub : ∀ p ∈ F, p ∈ S)
    (sep : ∀ B, IsBox B → B ⊆ S → ∀ p ∈ F, ∀ q ∈ F, p ∈ B → q ∈ B → p = q)
    {r : ℕ} (h : Partition S r) : F.card ≤ r := by
  obtain ⟨P,hP,_,rfl⟩ := h
  choose f hf using fun p : F => Set.mem_iUnion.1 (sub _ p.2)
  simpa using Fintype.card_le_of_injective f fun p q e =>
    Subtype.ext (sep _ (hP _) (Set.subset_iUnion _ _) _ p.2 _ q.2 (e ▸ hf p) (hf q))

lemma box_cross {B : Table} (hb : IsBox B) {p q : Cell} (hp : p ∈ B) (hq : q ∈ B) :
    (q.1,p.2.1,p.2.2) ∈ B ∧ (p.1,q.2.1,p.2.2) ∈ B ∧ (p.1,p.2.1,q.2.2) ∈ B := by
  obtain ⟨_,X,Y,Z,rfl⟩ := hb
  exact ⟨⟨hq.1,hp.2⟩,⟨hp.1,hq.2.1,hp.2.2⟩,⟨hp.1,hp.2.1,hq.2.2⟩⟩

/- The core is a tridiagonal band. Every occupied position (x,y) has a single
   layer, 0 or 1. In state t the first t pairs of off-diagonal entries have
   changed layers. On the diagonal only position t has reversed parity. -/
def band (K x y : ℕ) : Prop :=
  x ≤ 8*K ∧ y ≤ 8*K ∧ x ≤ y+1 ∧ y ≤ x+1

def diag (t x : ℕ) := if x = t then 1 - x%2 else x%2
def rail (t x : ℕ) := if x < t then 1 - x%2 else x%2
def layer (t x y : ℕ) := if x = y then diag t x else rail t (min x y)

lemma layer_le (t x y : ℕ) : layer t x y ≤ 1 := by
  unfold layer diag rail; split_ifs <;> omega

/- Each private leaf forces a separate box. All core rows and columns
   have one leaf in each layer, except the row 4j and column 4j+1
   (j < 2K), which each have one leaf in the preferred layer only. -/
def leaf (K x z : ℕ) := 8*K+1+2*x+z
def pref (K x : ℕ) := if x < 4*K then 0 else 1
def hasRow (K x z : ℕ) : Prop :=
  x ≤ 8*K ∧ z ≤ 1 ∧ (x%4 ≠ 0 ∨ x = 8*K ∨ z = pref K x)
def hasCol (K y z : ℕ) : Prop :=
  y ≤ 8*K ∧ z ≤ 1 ∧ (y%4 ≠ 1 ∨ z = pref K y)

def pins (K : ℕ) : Table := {p |
  (hasRow K p.1 p.2.2 ∧ p.2.1 = leaf K p.1 p.2.2) ∨
  (hasCol K p.2.1 p.2.2 ∧ p.1 = leaf K p.2.1 p.2.2)}

def state (K t : ℕ) : Table := {p |
  (band K p.1 p.2.1 ∧ p.2.2 = layer t p.1 p.2.1) ∨ p ∈ pins K}

lemma at_pin {K x y z : ℕ} : (x,y,z) ∈ pins K ↔
    (hasRow K x z ∧ y = leaf K x z) ∨ (hasCol K y z ∧ x = leaf K y z) := Iff.rfl

lemma at_state {K t x y z : ℕ} : (x,y,z) ∈ state K t ↔
    (band K x y ∧ z = layer t x y) ∨ (x,y,z) ∈ pins K := Iff.rfl

lemma inside (K t : ℕ) : Inside (24*K+3) (state K t) := by
  rintro ⟨x,y,z⟩ h
  have := layer_le t x y
  simp only [at_state, at_pin, band, hasRow, hasCol, leaf] at h ⊢
  omega

lemma unique {K t x y z w : ℕ} (h : (x,y,z) ∈ state K t)
    (h' : (x,y,w) ∈ state K t) : z = w := by
  simp only [at_state, at_pin, band, leaf] at h h'
  omega

lemma core_corner {K t x y z a b w v : ℕ}
    (h : (x,y,z) ∈ state K t) (u : (a,y,w) ∈ state K t) (r : (x,b,v) ∈ state K t)
    (hx : x ≠ a) (hy : y ≠ b) : band K x y ∧ z = layer t x y := by
  simp only [at_state, at_pin, band, hasRow, hasCol, leaf] at *
  omega

/- One token at each private leaf, plus an extra one for every
selected position (4j,4j+1) in the wrong layer. The first K selected
positions leave the preferred layer before any of the last K enter it. -/
def extra (t j : ℕ) := (4*j,4*j+1,rail t (4*j))
def bad (K t : ℕ) := (range (2*K)).filter (fun j => rail t (4*j) ≠ pref K (4*j))
def tags (K : ℕ) := (range (24*K+3) ×ˢ (range (24*K+3) ×ˢ range (24*K+3))).filter (· ∈ pins K)
def tokens (K t : ℕ) := tags K ∪ (bad K t).image (extra t)

/- Assign each core cell first to a row leaf in its layer, then to
a column leaf if possible, otherwise to itself. -/
def key (K : ℕ) (p : Cell) :=
  if hasRow K p.1 p.2.2 then (p.1, leaf K p.1 p.2.2, p.2.2) else
    if hasCol K p.2.1 p.2.2 then (leaf K p.2.1 p.2.2, p.2.1, p.2.2) else p

lemma mem_tags {K : ℕ} {p : Cell} : p ∈ tags K ↔ p ∈ pins K := by
  simpa [tags] using fun h => inside K 0 p (Or.inr h)

lemma mem_bad {K t j : ℕ} : j ∈ bad K t ↔ j < 2*K ∧ rail t (4*j) ≠ pref K (4*j) := by
  simp [bad]

lemma mem_tok {K t : ℕ} {p : Cell} : p ∈ tokens K t ↔
    p ∈ pins K ∨ ∃ j ∈ bad K t, extra t j = p := by
  rw [tokens, mem_union, mem_tags, mem_image]

lemma in_state {K t : ℕ} (p : Cell) (hp : p ∈ tokens K t) : p ∈ state K t := by
  rcases mem_tok.1 hp with g|⟨j,hj,rfl⟩
  · exact Or.inr g
  have := (mem_bad.1 hj).1
  exact at_state.2 (.inl ⟨by unfold band; omega, by simp [layer]⟩)

lemma extra_free {K t j : ℕ} (hj : j ∈ bad K t) :
    ¬hasRow K (4*j) (rail t (4*j)) ∧ ¬hasCol K (4*j+1) (rail t (4*j)) := by
  have := mem_bad.1 hj
  unfold hasRow hasCol pref at *
  split_ifs at * <;> omega

lemma tok_count (K t : ℕ) : (tokens K t).card = (tags K).card + (bad K t).card := by
  have : Function.Injective (extra t) := fun i j h => by simp [extra] at h; omega
  rw [tokens, card_union_of_disjoint, card_image_of_injective _ this]
  refine Finset.disjoint_left.2 fun p hp h => ?_
  obtain ⟨j,hj,rfl⟩ := mem_image.1 h
  have := (mem_bad.1 hj).1
  simp only [mem_tags, extra, at_pin, leaf] at hp
  omega

lemma bads (K : ℕ) : (bad K 0).card = K ∧ (bad K (8*K)).card = K ∧ (bad K (4*K)).card = 2*K := by
  have : bad K 0 = Ico K (2*K) ∧ bad K (8*K) = range K ∧ bad K (4*K) = range (2*K) := by
    refine ⟨?_,?_,?_⟩ <;> ext <;> simp only [mem_bad, mem_Ico, mem_range, rail, pref] <;> split_ifs <;> omega
  rw [this.1, this.2.1, this.2.2]
  simp; omega

lemma key_in {K t : ℕ} (p : Cell) (h : p ∈ state K t) : key K p ∈ tokens K t := by
  obtain ⟨x,y,z⟩ := p
  simp only [key, mem_tok]
  split_ifs with r c
  · exact .inl (at_pin.2 (.inl ⟨r,rfl⟩))
  · exact .inl (at_pin.2 (.inr ⟨c,rfl⟩))
  refine .inr ?_
  rcases at_state.1 h with ⟨b,e⟩|p
  · have hz : z ≤ 1 := e ▸ layer_le t x y
    unfold band at b
    unfold hasRow at r
    unfold hasCol at c
    obtain rfl : y = x+1 := by omega
    obtain ⟨j,rfl⟩ : ∃ j, x = 4*j := ⟨x/4, by omega⟩
    simp [layer] at e
    exact ⟨j, mem_bad.2 ⟨by omega, by omega⟩, by rw [extra, e]⟩
  · rcases at_pin.1 p with ⟨r',_⟩|⟨c',_⟩ <;> contradiction

lemma key_fixed {K t : ℕ} (p : Cell) (hp : p ∈ tokens K t) : key K p = p := by
  rcases mem_tok.1 hp with g|⟨j,hj,rfl⟩
  · obtain ⟨x,y,z⟩ := p
    rcases at_pin.1 g with ⟨r,rfl⟩|⟨c,rfl⟩
    · simp [key,r]
    · simp [key,c,show ¬hasRow K (leaf K y z) z by unfold hasRow leaf; omega]
  · obtain ⟨r,c⟩ := extra_free hj
    simp [key,extra,r,c]

lemma key_line {K : ℕ} (p : Cell) :
    (∀ q, key K q = p → q.1 = p.1 ∧ q.2.2 = p.2.2) ∨
    ∀ q, key K q = p → q.2.1 = p.2.1 ∧ q.2.2 = p.2.2 := by
  by_cases h : p.1 ≤ 8*K <;> [left; right] <;> intro q e <;> unfold key at e <;>
    split_ifs at e with r <;> subst p <;>
    first | exact ⟨rfl,rfl⟩ | (simp [leaf] at h; omega) | exact absurd r.1 h

/- For the lower bound, a leaf determines its row or column and its layer.
Two distinct extra tokens cannot span a box, since a cross position lies
outside the band. -/
lemma pin_unique {K t : ℕ} {B : Table} (hb : IsBox B) (sub : B ⊆ state K t)
    {p q : Cell} (hp : p ∈ pins K) (hq : q ∈ tokens K t) (a : p ∈ B) (b : q ∈ B) : p = q := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨i,j,w⟩ := q
  obtain ⟨h1,h2,h3⟩ := box_cross hb a b
  obtain rfl : w = z := unique (sub h3) (sub a)
  have f := key_fixed _ hq
  have g1 := sub h1
  have g2 := sub h2
  simp only [at_state, at_pin, band, hasRow, hasCol, leaf] at g1 g2
  rcases at_pin.1 hp with ⟨r,rfl⟩|⟨c,rfl⟩
  · obtain rfl : i = x := by unfold leaf at g1; omega
    simpa [key, r] using f
  · obtain rfl : j = y := by unfold leaf at g2; omega
    unfold key at f
    split_ifs at f with r
    · simp [leaf] at f; have := c.1; omega
    · exact f

lemma extra_unique {K t : ℕ} {B : Table} (hb : IsBox B) (sub : B ⊆ state K t)
    {i j : ℕ} (hi : i ∈ bad K t) (hj : j ∈ bad K t)
    (a : extra t i ∈ B) (b : extra t j ∈ B) : extra t i = extra t j := by
  have := (mem_bad.1 hi).1
  have := (mem_bad.1 hj).1
  have u := sub (box_cross hb a b).1
  simp only [extra, at_state, at_pin, band, leaf] at u
  exact congrArg (extra t) (by omega)

lemma lower {K t r : ℕ} (h : Partition (state K t) r) : (tokens K t).card ≤ r := by
  refine partition_bot in_state (fun B hb sub p hp q hq a b => ?_) h
  rcases mem_tok.1 hp with h|⟨i,hi,rfl⟩
  · exact pin_unique hb sub h hq a b
  rcases mem_tok.1 hq with h|⟨j,hj,rfl⟩
  · exact (pin_unique hb sub h hp b a).symm
  exact extra_unique hb sub hi hj a b

lemma exact_rank (K t : ℕ) : boxRank (state K t) = (tags K).card + (bad K t).card := by
  have h : (tokens K t).card ∈ {r | Partition (state K t) r} :=
    partition_keys key_in in_state key_fixed key_line
  rw [← tok_count]
  exact le_antisymm (Nat.sInf_le h) (lower (Nat.sInf_mem ⟨_,h⟩))

/- The two alternating sets in a consecutive square give the
forward and reverse moves. Everything off that square is unchanged. -/
def tile (i z w : ℕ) := parity i (i+1) i (i+1) z w

lemma four {i z w : ℕ} {S : Table} : tile i z w ⊆ S ↔
    (i,i,z) ∈ S ∧ (i,i+1,w) ∈ S ∧ (i+1,i,w) ∈ S ∧ (i+1,i+1,z) ∈ S := by
  simp [tile, parity, Set.insert_subset_iff]

lemma square {i z w x y v : ℕ} (hp : (x,y,v) ∈ tile i z w) :
    (x = i ∨ x = i+1) ∧ (y = i ∨ y = i+1) := by
  simp [tile, parity] at hp
  omega

lemma on_square {K t i z w x y v : ℕ} (h : tile i z w ⊆ state K t)
    (hp : (x,y,v) ∈ state K t) (hs : (x = i ∨ x = i+1) ∧ (y = i ∨ y = i+1)) :
    (x,y,v) ∈ tile i z w := by
  obtain ⟨a,b,c,d⟩ := four.1 h
  rcases hs with ⟨rfl|rfl,rfl|rfl⟩ <;>
    (first | rw [unique hp a] | rw [unique hp b] | rw [unique hp c] | rw [unique hp d]) <;>
    simp [tile, parity]

lemma tile_in {K i : ℕ} (hi : i < 8*K) :
    tile i (1-i%2) (i%2) ⊆ state K i ∧ tile i (i%2) (1-i%2) ⊆ state K (i+1) := by
  simp [four, at_state, band, layer, diag, rail]
  omega

lemma outside {K i t u x y z : ℕ} (adj : (t = i ∧ u = i+1) ∨ (t = i+1 ∧ u = i))
    (h : ¬((x = i ∨ x = i+1) ∧ (y = i ∨ y = i+1))) (hp : (x,y,z) ∈ state K t) :
    (x,y,z) ∈ state K u := by
  refine at_state.2 ((at_state.1 hp).imp_left fun g => ⟨g.1,g.2.trans ?_⟩)
  have := g.1
  unfold band at this
  unfold layer diag rail
  split_ifs <;> omega

lemma move {K i t u z w : ℕ} (adj : (t = i ∧ u = i+1) ∨ (t = i+1 ∧ u = i))
    (h : tile i z w ⊆ state K t) (g : tile i w z ⊆ state K u) (ne : z ≠ w) :
    Disjoint (state K t) (tile i w z) ∧
    state K u = (state K t \ tile i z w) ∪ tile i w z := by
  refine ⟨Set.disjoint_left.2 fun ⟨x,y,v⟩ hp hq => ?_, ?_⟩
  · have := on_square h hp (square hq)
    simp [tile, parity] at this hq
    omega
  ext ⟨x,y,v⟩
  refine ⟨fun hp => ?_, ?_⟩
  · by_cases hq : (x,y,v) ∈ tile i w z
    · exact Or.inr hq
    exact Or.inl ⟨outside (by omega) (hq ∘ on_square g hp) hp, hq ∘ on_square g hp ∘ square⟩
  · rintro (⟨hp,hn⟩|hp)
    · exact outside adj (hn ∘ on_square h hp) hp
    · exact g hp

lemma path {K t : ℕ} (ht : t ≤ 8*K) :
    Relation.ReflTransGen Switch (state K 0) (state K t) := by
  induction t with
  | zero => exact .refl
  | succ t ih =>
    obtain ⟨a,b⟩ := tile_in ht
    exact .tail (ih (by omega))
      ⟨t,t+1,t,t+1,1-t%2,t%2,by omega,by omega,by omega,a,move (.inl ⟨rfl,rfl⟩) a b (by omega)⟩

/- Two different rows and two different columns can form a switch
   only inside the band. They then have to be the same consecutive
   pair of indices. Their diagonal layers agree precisely at the two
   states bordering that edge of the path, so every move from the path
   stays on the path and changes the index by one. -/
lemma neighbors {K t : ℕ} {S : Table} (h : Switch (state K t) S) :
    ∃ u, u ≤ t+1 ∧ S = state K u := by
  obtain ⟨a,b,c,d,z,w,hab,hcd,hzw,h,_,e⟩ := h
  simp only [parity, Set.insert_subset_iff, Set.singleton_subset_iff] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  obtain ⟨b1,e1⟩ := core_corner h1 h3 h2 hab.ne hcd.ne
  obtain ⟨b2,e2⟩ := core_corner h2 h4 h1 hab.ne hcd.ne'
  obtain ⟨b3,-⟩ := core_corner h3 h1 h4 hab.ne' hcd.ne
  obtain ⟨-,e4⟩ := core_corner h4 h2 h3 hab.ne' hcd.ne'
  unfold band at b1 b2 b3
  obtain ⟨f,g,k⟩ : b = a+1 ∧ c = a ∧ d = a+1 := by omega
  subst b c d
  obtain ⟨g1,g2⟩ := tile_in (show a < 8*K by omega)
  simp [layer,diag,rail] at e1 e2 e4
  obtain ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ :
      (t = a ∧ z = 1-a%2 ∧ w = a%2) ∨ (t = a+1 ∧ z = a%2 ∧ w = 1-a%2) := by
    split_ifs at * <;> omega
  · exact ⟨_,le_rfl,e.trans (move (.inl ⟨rfl,rfl⟩) g1 g2 hzw).2.symm⟩
  · exact ⟨_,by omega,e.trans (move (.inr ⟨rfl,rfl⟩) g2 g1 hzw).2.symm⟩

end
end RankPath

open RankPath in
theorem OMA.solution : type_of% @OMA.S_mdf_002_c_rank_barriers_binary_tensors.main := by
  intro K hk
  refine ⟨24*K+3,by omega,state K 0,state K (8*K),inside _ _,inside _ _,?_,path le_rfl,fun h => ?_⟩
  · rw [exact_rank,exact_rank,(bads K).1,(bads K).2.1]
  obtain ⟨t,ht,e⟩ : ∃ t, t < 4*K ∧ state K (8*K) = state K t := by
    generalize state K (8*K) = S at h
    induction h with
    | refl => exact ⟨0,by omega,rfl⟩
    | tail _ s ih =>
      obtain ⟨t,ht,rfl⟩ := ih
      obtain ⟨u,hu,rfl⟩ := neighbors s.1
      have r := s.2
      rw [exact_rank,exact_rank,(bads K).1] at r
      refine ⟨u,?_,rfl⟩
      by_contra
      obtain rfl : u = 4*K := by omega
      rw [(bads K).2.2] at r
      omega
  have h : (t,t,layer t t t) ∈ state K (8*K) := e ▸ at_state.2 (.inl ⟨by unfold band; omega,rfl⟩)
  simp only [at_state, at_pin, band, leaf, layer, diag] at h
  split_ifs at h <;> omega
