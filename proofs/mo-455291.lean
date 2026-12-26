import OMAStatements.S_mo_455291

/-! A reachable six-turn capture cycle on a 41 by 12 board.
Statement formalization by @grp06, open-math-agents PR 182447.
Proof by @tharunekam, math-work issue 159. -/

open OMA.S_mo_455291

section -- SavageData
/- Finite data for the 41 × 12 cycle.  Mask bit 41*y+x denotes point (x,y).
   Generated from solution/verify.py by solution/generate_lean.py. -/
namespace SavageGoCertificate

abbrev BoardPoint := Point 41 12
abbrev BoardSet := Stones 41 12
abbrev BoardPos := Position 41 12

def pointIndex (p : BoardPoint) : Nat := p.2.val * 41 + p.1.val

def boardSet (mask : Nat) : BoardSet :=
  Finset.univ.filter fun p => mask.testBit (pointIndex p) = true

@[simp] theorem mem_boardSet (p : BoardPoint) (mask : Nat) :
    p ∈ boardSet mask ↔ mask.testBit (pointIndex p) = true := by
  simp [boardSet]

def boardPosition (black white : Nat) (turn : Bool) (allowance : Nat) : BoardPos :=
  ⟨boardSet black, boardSet white, turn, allowance⟩

def seedBlackBits : Nat := 0x1fc07f01f80fe03f80fc055015407e03f80fe0bf015405501f80fe03f80fff80fe03fbffc07f01f5faa02880ae3ff01fc07d02a80aa02a81fc07f01fc0
def seedBlack : BoardSet := boardSet seedBlackBits
def seedWhiteBits : Nat := 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa03e80fa07f01fc07f0007f01fc04003f80fe02001fc47f01800fe03f82fc07d01f407e03f80fe03f
def seedWhite : BoardSet := boardSet seedWhiteBits
def seed : BoardPos :=
  ⟨seedBlack, seedWhite, true, 1⟩

def entryBlackBits : Nat := 0x1fc07f01f80fe03f80fc055015407e03f80fe0bf015405501f80fe03f80fff80fe03fbffc07f01f5faa02a80ae3ff01fc07d02a80aa02a81fc07f01fc0
def entryBlack : BoardSet := boardSet entryBlackBits
def entryWhiteBits : Nat := 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa03e80fa07f01fc07f0007f01fc04003f80fe02001fc07f01800fe03f82fc07d01f407e03f80fe03f
def entryWhite : BoardSet := boardSet entryWhiteBits
def entry : BoardPos :=
  ⟨entryBlack, entryWhite, false, 2⟩

def openingMoveBits : Nat := 0x2000000000000000000000000000000000000
def openingMove : BoardSet := boardSet openingMoveBits
def openingGoneBits : Nat := 0x4000000000000000000000000000000000000
def openingGone : BoardSet := boardSet openingGoneBits

def phase0BlackBits : Nat := 0x1fc07f01f80fe03f80fc055015407e03f80fe0bf015405501f80fe03f80fff80fe03fbffc07f01f5faa02a80ae3ff01fc07d02a80aa02a81fc07f01fc0
def phase0Black : BoardSet := boardSet phase0BlackBits
def phase0WhiteBits : Nat := 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa03e80fa07f01fc07f0007f01fc04003f80fe02001fc07f01800fe03f82fc07d01f407e03f80fe03f
def phase0White : BoardSet := boardSet phase0WhiteBits
def phase0 : BoardPos :=
  ⟨phase0Black, phase0White, false, 5⟩

def move0Bits : Nat := 0x40000000000000000000000000000000000000000040000000000000000000000000000000
def move0 : BoardSet := boardSet move0Bits
def gone0Bits : Nat := 0x1f800000000fc000000007e00000000bf000000001f800000000fc000000003e000000001f00000000038000000000000000000000000000000
def gone0 : BoardSet := boardSet gone0Bits

def phase1BlackBits : Nat := 0x1fc07f00000fe03f8000055015400003f80fe000015405500000fe03f8003f80fe03f81fc07f01f40aa02a80ae07f01fc07d02a80aa02a81fc07f01fc0
def phase1Black : BoardSet := boardSet phase1BlackBits
def phase1WhiteBits : Nat := 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa03e80fe07f01fc07f0007f01fc04003f80fe02001fc07f01c00fe03f82fc07d01f407e03f80fe03f
def phase1White : BoardSet := boardSet phase1WhiteBits
def phase1 : BoardPos :=
  ⟨phase1Black, phase1White, true, 51⟩

def move1Bits : Nat := 0x1f800000000fc02a00a807e00000000a004a0128010000000000800000000000000000008054015005000000000000140250094000000000000
def move1 : BoardSet := boardSet move1Bits
def gone1Bits : Nat := 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa03e80fe07f01fc07f0007f01fc00003f80fe00001fc07f00000fe03f800007d01f400003f80fe000
def gone1 : BoardSet := boardSet gone1Bits

def phase2BlackBits : Nat := 0x1fc07f01f80fe03f80fc07f01fc07e03f80fe0a005f417d01000fe03f8083f80fe03f81fc07f01fc0fe03f80fe07f01fc07d03e82fa0be81fc07f01fc0
def phase2Black : BoardSet := boardSet phase2BlackBits
def phase2WhiteBits : Nat := 0x400000000020000000001c000000002fc000000007e000000003f
def phase2White : BoardSet := boardSet phase2WhiteBits
def phase2 : BoardPos :=
  ⟨phase2Black, phase2White, false, 206⟩

def move2Bits : Nat := 0xfe03f80fe07f01fc07d02a80aa02b81fc07f01f5eaa02a80aafff01fc07f7c07f01fc03e03f80fe01f015405500380fe03f8000055015400003f80fe000
def move2 : BoardSet := boardSet move2Bits
def gone2Bits : Nat := 0x400100000000000000000000000000000000000000000000000000000000000200080000000000000
def gone2 : BoardSet := boardSet gone2Bits

def phase3BlackBits : Nat := 0x1fc07f01f80fe03f80fc07f01fc07e03f80fe0a001f407d01000fe03f8083f80fe03f81fc07f01fc0fe03f80fe07f01fc07d03e80fa03e81fc07f01fc0
def phase3Black : BoardSet := boardSet phase3BlackBits
def phase3WhiteBits : Nat := 0xfe03f80fe07f01fc07d02a80aa02b81fc07f01f5eaa02a80aafff01fc07f7c07f01fc07e03f80fe03f015405501f80fe03f82fc055015407e03f80fe03f
def phase3White : BoardSet := boardSet phase3WhiteBits
def phase3 : BoardPos :=
  ⟨phase3Black, phase3White, true, 5⟩

def move3Bits : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000001000000000000
def move3 : BoardSet := boardSet move3Bits
def gone3Bits : Nat := 0x1e000000000f8000000007c000000007e000000003f000000001f800000002fc000000007e000000003f
def gone3 : BoardSet := boardSet gone3Bits

def phase4BlackBits : Nat := 0x1fc07f01f80fe03f80fc07f01fc07e03f80fe0a101f407d01000fe03f8083f80fe03f81fc07f01fc0fe03f80fe07f01fc07d03e80fa03f81fc07f01fc0
def phase4Black : BoardSet := boardSet phase4BlackBits
def phase4WhiteBits : Nat := 0xfe03f80fe07f01fc07d02a80aa02b81fc07f01f40aa02a80aa07f01fc07f0007f01fc00003f80fe000015405500000fe03f8000055015400003f80fe000
def phase4White : BoardSet := boardSet phase4WhiteBits
def phase4 : BoardPos :=
  ⟨phase4Black, phase4White, false, 52⟩

def move4Bits : Nat := 0x201500540140000000000005009402500000000000000000000040000000002000a802a018000000002fc12804a007e000000003f
def move4 : BoardSet := boardSet move4Bits
def gone4Bits : Nat := 0x1fc07f00000fe03f800007f01fc00003f80fe00001f407d00000fe03f8003f80fe03f81fc07f01fc0fe03f80fe07f01fc07d03e80fa03f81fc07f01fc0
def gone4 : BoardSet := boardSet gone4Bits

def phase5BlackBits : Nat := 0x1f800000000fc000000007e00000000a10000000010000000000800000000000000000000000000000000000000000000000000000000000000
def phase5Black : BoardSet := boardSet phase5BlackBits
def phase5WhiteBits : Nat := 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa0be82fa07f01fc07f0007f01fc04003f80fe02001fc07f01800fe03f82fc17d05f407e03f80fe03f
def phase5White : BoardSet := boardSet phase5WhiteBits
def phase5 : BoardPos :=
  ⟨phase5Black, phase5White, true, 206⟩

def move5Bits : Nat := 0x1fc07f00000fe03f8000055015400003f80fe01e015405500f80fe03f807ff80fe03fbffc07f01f5faa02a80ae3ff01fc07d02a80aa02a81fc07f01fc0
def move5 : BoardSet := boardSet move5Bits
def gone5Bits : Nat := 0x8002000000000000000000000000000000000000000000000000000000010004000000000000000
def gone5 : BoardSet := boardSet gone5Bits

end SavageGoCertificate
end

section -- SavageReflection
open OMA.S_mo_455291

namespace SavageGoProof

variable {w h : ℕ}

def Near (p : Point w h) (H : Stones w h) : Prop := ∃ r ∈ H, adjacent p r

instance (p : Point w h) (H : Stones w h) : Decidable (Near p H) :=
  inferInstanceAs (Decidable (∃ r ∈ H, adjacent p r))

def grow (S X : Stones w h) : Stones w h :=
  X ∪ S.filter (fun q => ∃ r ∈ X, adjacent r q)

private theorem grow_self (S X : Stones w h) : X ⊆ grow S X :=
  Finset.subset_union_left

private theorem grow_mono (S : Stones w h) {X Y : Stones w h} (hXY : X ⊆ Y) :
    grow S X ⊆ grow S Y := by
  intro q hq
  rcases Finset.mem_union.mp hq with hq | hq
  · exact Finset.mem_union_left _ (hXY hq)
  · rcases Finset.mem_filter.mp hq with ⟨hs, r, hr, ha⟩
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, r, hXY hr, ha⟩)

def expand (S X : Stones w h) : ℕ → Stones w h
  | 0 => X
  | n+1 => grow S (expand S X n)

private theorem expand_succ_start (S X : Stones w h) (n : ℕ) :
    expand S X (n+1) = expand S (grow S X) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (grow S) ih

private theorem expand_eq_iterate (S X : Stones w h) (n : ℕ) :
    expand S X n = (grow S)^[n] X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [expand_succ_start, ih]
    rfl

theorem groupAt_eq_expand (S : Stones w h) (p : Point w h) :
    groupAt S p = expand S {p} (w*h) := (expand_eq_iterate S {p} (w*h)).symm

private theorem expand_mono_seed (S : Stones w h) {X Y : Stones w h} (hXY : X ⊆ Y)
    (n : ℕ) : expand S X n ⊆ expand S Y n := by
  induction n with
  | zero => exact hXY
  | succ n ih => exact grow_mono S ih

private theorem expand_mono_time (S X : Stones w h) {i j : ℕ} (hij : i ≤ j) :
    expand S X i ⊆ expand S X j := by
  induction hij with
  | refl => exact fun _ h => h
  | step _ ih => exact Finset.Subset.trans ih (grow_self _ _)

theorem groupAt_self {S : Stones w h} (p : Point w h) : p ∈ groupAt S p := by
  rw [groupAt_eq_expand]
  exact expand_mono_time S {p} (Nat.zero_le (w*h)) (by simp [expand])

theorem groupAt_subset_of_closed {S D : Stones w h} {p : Point w h} (hp : p ∈ D)
    (hclosed : ∀ q ∈ D, ∀ r ∈ S, adjacent q r → r ∈ D) : groupAt S p ⊆ D := by
  rw [groupAt_eq_expand]
  suffices ∀ n : ℕ, expand S {p} n ⊆ D from this _
  intro n
  induction n with
  | zero => simpa [expand] using hp
  | succ n ih =>
    intro r hr
    rcases Finset.mem_union.mp hr with hr | hr
    · exact ih hr
    · rcases Finset.mem_filter.mp hr with ⟨hs, q, hq, ha⟩
      exact hclosed q (ih hq) r hs ha

theorem groupAt_subset {S : Stones w h} {p : Point w h} (hp : p ∈ S) :
    groupAt S p ⊆ S :=
  groupAt_subset_of_closed hp (fun _ _ _ hr _ => hr)

private theorem card_growth_or_fixed (S : Stones w h) (p : Point w h) (n : ℕ) :
    n+1 ≤ (expand S {p} n).card ∨
      grow S (expand S {p} n) = expand S {p} n := by
  induction n with
  | zero => exact Or.inl (by simp [expand])
  | succ n ih =>
    by_cases hh : grow S (expand S {p} n) = expand S {p} n
    · exact Or.inr (by simpa only [expand, hh])
    · have hsize := ih.resolve_right hh
      have hlt : expand S {p} n ⊂ grow S (expand S {p} n) :=
        lt_of_le_of_ne (grow_self _ _) (Ne.symm hh)
      have hc := Finset.card_lt_card hlt
      exact Or.inl (by change n+1+1 ≤ (grow S (expand S {p} n)).card; omega)

theorem groupAt_closed {S : Stones w h} {p q r : Point w h} (hp : p ∈ S)
    (hq : q ∈ groupAt S p) (hr : r ∈ S) (ha : adjacent q r) : r ∈ groupAt S p := by
  rw [groupAt_eq_expand] at hq ⊢
  have hbound : (expand S {p} (w*h)).card ≤ w*h := by
    simpa [Fintype.card_prod] using Finset.card_le_univ (expand S {p} (w*h))
  have hf := (card_growth_or_fixed S p (w*h)).resolve_left (by omega)
  rw [← hf]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, q, hq, ha⟩)

def liveStage (S H : Stones w h) : ℕ → Stones w h
  | 0 => S.filter (fun p => Near p H)
  | n+1 => S.filter (fun p => Near p H ∨ Near p (liveStage S H n))

private theorem liveStage_path {S H : Stones w h} {n : ℕ} {p : Point w h}
    (hp : p ∈ liveStage S H n) : ∃ q ∈ expand S {p} n, Near q H := by
  induction n generalizing p with
  | zero =>
    obtain ⟨_, hnear⟩ := Finset.mem_filter.mp hp
    exact ⟨p, by simp [expand], hnear⟩
  | succ n ih =>
    obtain ⟨_, hnear | hnext⟩ := Finset.mem_filter.mp hp
    · exact ⟨p, expand_mono_time S {p} (Nat.zero_le (n+1)) (by simp [expand]), hnear⟩
    · obtain ⟨r, hr, ha⟩ := hnext
      obtain ⟨q, hq, hlib⟩ := ih hr
      have hrs : r ∈ S := by
        cases n <;> exact (Finset.mem_filter.mp hr).1
      have hseed : ({r} : Stones w h) ⊆ grow S {p} := by
        apply Finset.singleton_subset_iff.mpr
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrs, p, by simp, ha⟩)
      rw [expand_succ_start]
      exact ⟨q, expand_mono_seed S hseed n hq, hlib⟩

theorem bounded_eq_of_certificate {S H D : Stones w h} {n : ℕ}
    (hn : n ≤ w*h) (hsub : D ⊆ S)
    (hclosed : ∀ p ∈ D, ∀ q ∈ S, adjacent p q → q ∈ D)
    (hnolib : ∀ p ∈ D, ¬ Near p H)
    (hlive : S \ D ⊆ liveStage S H n) : bounded S H = D := by
  ext p
  constructor
  · intro hp
    obtain ⟨hs, hdead⟩ := Finset.mem_filter.mp hp
    by_contra hd
    obtain ⟨q, hq, hlib⟩ := liveStage_path (hlive (Finset.mem_sdiff.mpr ⟨hs, hd⟩))
    apply hdead
    refine ⟨q, ?_, hlib⟩
    rw [groupAt_eq_expand]
    exact expand_mono_time S {p} hn hq
  · intro hd
    apply Finset.mem_filter.mpr
    refine ⟨hsub hd, ?_⟩
    rintro ⟨q, hq, hnear⟩
    exact hnolib q (groupAt_subset_of_closed hd hclosed hq) hnear

theorem plays_of_full {s : Position w h} {m : Stones w h}
    (hlegal : legalPlacement s m) (hfull : m.card = s.allowance)
    (hcont : captured s m = ∅ ∨ (enemy s \ captured s m).Nonempty) : plays s m :=
  ⟨hlegal, fun _ hh => hh.2.1.trans hfull.ge, hcont⟩

end SavageGoProof

namespace SavageGoProof

variable {w h : ℕ}

theorem guard_disjoint_bounded {E F G W m : Stones w h} {n : ℕ}
    (hn : n ≤ w*h) (hw : W ⊆ F) (hsize : m.card < W.card)
    (hlive : ∀ r ∈ W, G ⊆ liveStage E {r} n) :
    Disjoint G (bounded E (F \ m)) := by
  classical
  obtain ⟨r, hr, hnot⟩ : ∃ r ∈ W, r ∉ m := by
    by_contra! hs
    exact (Nat.not_le_of_gt hsize) (Finset.card_le_card hs)
  apply Finset.disjoint_left.mpr
  intro p hp hdead
  obtain ⟨q, hq, v, hv, ha⟩ := liveStage_path (hlive r hr hp)
  have hvr : v = r := Finset.mem_singleton.mp hv
  subst v
  apply (Finset.mem_filter.mp hdead).2
  refine ⟨q, ?_, r, Finset.mem_sdiff.mpr ⟨hw hr, hnot⟩, ha⟩
  rw [groupAt_eq_expand]
  exact expand_mono_time E {p} hn hq

private theorem free_avoids_own {s : Position w h} {p : Point w h}
    (hf : p ∈ free s) : p ∉ own s := by
  have hh := (Finset.mem_sdiff.mp hf).2
  cases ht : s.blackToMove with
  | false =>
    intro ho
    exact hh (Finset.mem_union_right _ (by simpa [own, ht] using ho))
  | true =>
    intro ho
    exact hh (Finset.mem_union_left _ (by simpa [own, ht] using ho))

private theorem free_avoids_enemy {s : Position w h} {p : Point w h}
    (hf : p ∈ free s) : p ∉ enemy s := by
  have hh := (Finset.mem_sdiff.mp hf).2
  cases ht : s.blackToMove with
  | false =>
    intro he
    exact hh (Finset.mem_union_left _ (by simpa [enemy, ht] using he))
  | true =>
    intro he
    exact hh (Finset.mem_union_right _ (by simpa [enemy, ht] using he))

theorem legal_subset_of_traps {s : Position w h} {allowed safeStones : Stones w h}
    (hsep : Disjoint (own s) (enemy s)) (hP : safeStones ⊆ enemy s)
    (hguard : ∀ m : Stones w h, m ⊆ free s → m.card ≤ s.allowance →
      Disjoint safeStones (captured s m))
    (htrap : ∀ z ∈ free s, z ∉ allowed → ∃ D : Stones w h, z ∈ D ∧
      D ⊆ own s ∪ {z} ∧ ∀ u ∈ D, ∀ v : Point w h, adjacent u v → v ∈ D ∨ v ∈ safeStones)
    {m : Stones w h} (hlegal : legalPlacement s m) : m ⊆ allowed := by
  classical
  intro z hz
  by_contra hbad
  obtain ⟨D,hzD,hD,hrim⟩ := htrap z (hlegal.1 hz) hbad
  have hfriendly : D ⊆ own s ∪ m := by
    intro p hp
    rcases Finset.mem_union.mp (hD hp) with ho | hsingle
    · exact Finset.mem_union_left _ ho
    · have heq : p = z := Finset.mem_singleton.mp hsingle
      exact Finset.mem_union_right _ (heq ▸ hz)
  have henemy : ∀ p ∈ own s ∪ m, p ∉ enemy s := by
    intro p hp
    rcases Finset.mem_union.mp hp with ho | hm
    · exact Finset.disjoint_left.mp hsep ho
    · exact free_avoids_enemy (hlegal.1 hm)
  have hclosed : ∀ q ∈ D, ∀ r ∈ own s ∪ m, adjacent q r → r ∈ D := by
    intro q hq r hr ha
    exact (hrim q hq r ha).resolve_right (fun h => henemy r hr (hP h))
  have hcap : captured s m ⊆ enemy s := Finset.filter_subset _ _
  have hdead : z ∈ bounded (own s ∪ m) ((free s \ m) ∪ captured s m) := by
    apply Finset.mem_filter.mpr
    refine ⟨hfriendly hzD, ?_⟩
    rintro ⟨q,hq,v,hv,ha⟩
    have hqD := groupAt_subset_of_closed hzD hclosed hq
    rcases hrim q hqD v ha with hvD | hvP
    · rcases Finset.mem_union.mp hv with hfree | hgone
      · obtain ⟨hf, hm⟩ := Finset.mem_sdiff.mp hfree
        rcases Finset.mem_union.mp (hfriendly hvD) with ho | hvM
        · exact free_avoids_own hf ho
        · exact hm hvM
      · exact henemy v (hfriendly hvD) (hcap hgone)
    · rcases Finset.mem_union.mp hv with hfree | hgone
      · exact free_avoids_enemy (Finset.mem_sdiff.mp hfree).1 (hP hvP)
      · exact Finset.disjoint_left.mp (hguard m hlegal.1 hlegal.2.1) hvP hgone
  rw [hlegal.2.2] at hdead
  simpa using hdead

end SavageGoProof
end

section -- SavagePrefix
namespace SavageGoProof

open OMA.S_mo_455291

variable {w h : ℕ}

/-- Every partial coloring of a live target remains live. A partial group with
no current liberty is already closed under every final friendly neighbor. -/
theorem bounded_partial {B W b u : Stones w h}
    (hd : Disjoint B W) (hb : b ⊆ B) (hu : u ⊆ W)
    (hl : bounded B (Finset.univ \ (B ∪ W)) = ∅) :
    bounded b (Finset.univ \ (b ∪ u)) = ∅ := by
  classical
  apply le_antisymm ?_ (Finset.empty_subset _)
  intro p hp
  obtain ⟨hpb, hdead⟩ := Finset.mem_filter.mp hp
  have closed : ∀ q ∈ groupAt b p, ∀ r ∈ B, adjacent q r → r ∈ groupAt b p := by
    intro q hq r hr ha
    by_cases h' : r ∈ b
    · exact groupAt_closed hpb hq h' ha
    · have hru : r ∉ u := fun hru => Finset.disjoint_left.mp hd hr (hu hru)
      have hfree : r ∈ Finset.univ \ (b ∪ u) := by simp [h', hru]
      exact False.elim (hdead ⟨q, hq, r, hfree, ha⟩)
  have incl : groupAt B p ⊆ groupAt b p :=
    groupAt_subset_of_closed (groupAt_self p) closed
  have hf : p ∈ bounded B (Finset.univ \ (B ∪ W)) := by
    apply Finset.mem_filter.mpr
    refine ⟨hb hpb, ?_⟩
    rintro ⟨q, hq, r, hr, ha⟩
    have hr' : r ∈ Finset.univ \ (b ∪ u) := by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hi
      exact (Finset.mem_sdiff.mp hr).2 (Finset.union_subset_union hb hu hi)
    exact hdead ⟨q, incl hq, r, hr', ha⟩
  simpa [hl] using hf

private theorem singletonPlays (s : Position w h) (p : Point w h)
    (hf : p ∈ free s) (ha : s.allowance = 1) (hc : captured s {p} = ∅)
    (hl : bounded (own s ∪ {p}) (free s \ {p}) = ∅) : plays s {p} := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, Or.inl hc⟩
  · simpa using hf
  · simp [ha]
  · simpa [hc] using hl
  · intro m hm
    simpa [ha] using hm.2.1

private theorem blackSingle {b u : Stones w h} {p : Point w h}
    (hpb : p ∉ b) (hpu : p ∉ u)
    (hb : bounded (insert p b) (Finset.univ \ (insert p b ∪ u)) = ∅)
    (hu : bounded u (Finset.univ \ (insert p b ∪ u)) = ∅) :
    step (⟨b, u, true, 1⟩ : Position w h) ⟨insert p b, u, false, 1⟩ := by
  let s : Position w h := ⟨b, u, true, 1⟩
  have hh : free s \ {p} = Finset.univ \ (insert p b ∪ u) := by
    ext x
    simp only [free, s, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hc : captured s {p} = ∅ := by
    change bounded u (free s \ {p}) = ∅
    rwa [hh]
  refine ⟨{p}, singletonPlays s p ?_ rfl hc ?_, ?_⟩
  · simp [free, s, hpb, hpu]
  · rw [hh]
    simpa [own, s, Finset.union_comm] using hb
  · simp [afterMove, hc, s, Finset.union_comm]

private theorem whiteSingle {b u : Stones w h} {p : Point w h}
    (hpb : p ∉ b) (hpu : p ∉ u)
    (hb : bounded b (Finset.univ \ (b ∪ insert p u)) = ∅)
    (hu : bounded (insert p u) (Finset.univ \ (b ∪ insert p u)) = ∅) :
    step (⟨b, u, false, 1⟩ : Position w h) ⟨b, insert p u, true, 1⟩ := by
  let s : Position w h := ⟨b, u, false, 1⟩
  have hh : free s \ {p} = Finset.univ \ (b ∪ insert p u) := by
    ext x
    simp only [free, s, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hc : captured s {p} = ∅ := by
    change bounded b (free s \ {p}) = ∅
    rwa [hh]
  refine ⟨{p}, singletonPlays s p ?_ rfl hc ?_, ?_⟩
  · simp [free, s, hpb, hpu]
  · rw [hh]
    simpa [own, s, Finset.union_comm] using hu
  · simp [afterMove, hc, s, Finset.union_comm]

/-- A disjoint, balanced live coloring is reachable from an empty board by
alternating full one-stone turns, each making no capture. -/
theorem reachBalancedLive (B W : Stones w h) (hd : Disjoint B W)
    (hn : B.card = W.card)
    (hb : bounded B (Finset.univ \ (B ∪ W)) = ∅)
    (hw : bounded W (Finset.univ \ (B ∪ W)) = ∅) :
    Relation.ReflTransGen step (start w h) (⟨B, W, true, 1⟩ : Position w h) := by
  classical
  have live {b u : Stones w h} (hb' : b ⊆ B) (hu' : u ⊆ W) :
      bounded b (Finset.univ \ (b ∪ u)) = ∅ ∧
      bounded u (Finset.univ \ (b ∪ u)) = ∅ := by
    refine ⟨bounded_partial hd hb' hu' hb, ?_⟩
    have hw' : bounded W (Finset.univ \ (W ∪ B)) = ∅ := by
      simpa [Finset.union_comm] using hw
    simpa [Finset.union_comm] using bounded_partial hd.symm hu' hb' hw'
  have all (b : Stones w h) : ∀ u : Stones w h, b ⊆ B → u ⊆ W →
      b.card = u.card →
      Relation.ReflTransGen step (start w h) (⟨b, u, true, 1⟩ : Position w h) := by
    induction b using Finset.induction_on with
    | empty =>
      intro u _ _ heq
      have hz : u.card = 0 := by simpa using heq.symm
      have := Finset.card_eq_zero.mp hz
      subst u
      exact Relation.ReflTransGen.refl
    | @insert x b hxb ih =>
      intro u hxB huW heq
      have hnon : u.Nonempty := Finset.card_pos.mp (by
        rw [← heq, Finset.card_insert_of_notMem hxb]
        omega)
      obtain ⟨y, hy⟩ := hnon
      let v := u.erase y
      have hvu : v ⊆ u := Finset.erase_subset _ _
      have hbx : b ⊆ B := fun z hz => hxB (Finset.mem_insert_of_mem hz)
      have hvW : v ⊆ W := fun z hz => huW (hvu hz)
      have hvcard : b.card = v.card := by
        rw [Finset.card_insert_of_notMem hxb] at heq
        dsimp [v]
        rw [Finset.card_erase_of_mem hy]
        omega
      have prefixPath := ih v hbx hvW hvcard
      have hx : x ∈ B := hxB (Finset.mem_insert_self _ _)
      have hxv : x ∉ v := fun hxv => Finset.disjoint_left.mp hd hx (hvW hxv)
      have hxLive := live hxB hvW
      have first := blackSingle hxb hxv hxLive.1 hxLive.2
      have hyB : y ∉ insert x b := fun hyb => Finset.disjoint_left.mp hd (hxB hyb) (huW hy)
      have hyv : y ∉ v := by simp [v]
      have hyu : insert y v = u := Finset.insert_erase hy
      have ht := live hxB huW
      have second : step (⟨insert x b, v, false, 1⟩ : Position w h)
          ⟨insert x b, u, true, 1⟩ := by
        rw [← hyu]
        apply whiteSingle hyB hyv
        · simpa only [hyu] using ht.1
        · simpa only [hyu] using ht.2
      exact (prefixPath.tail first).tail second
  exact all B W (fun _ h => h) (fun _ h => h) hn

end SavageGoProof
end

section -- SavageConcrete
namespace SavageGoCertificate

open SavageGoProof

/-- Decode an index field.  All witness indices below belong to the board. -/
def witnessPoint (field : Nat) (p : BoardPoint) : BoardPoint :=
  let i := (field >>> (9 * pointIndex p)) % 512
  (⟨i % 41, Nat.mod_lt _ (by decide)⟩, ⟨(i / 41) % 12, Nat.mod_lt _ (by decide)⟩)

def witnessRank (field : Nat) (p : BoardPoint) : Nat :=
  (field >>> (6 * pointIndex p)) % 64

/-- Strictly decreasing ranks certify a path from each live stone to an empty
point. Only the single next point for each stone is looked up. -/
theorem subset_liveStage_of_rank {S H L : BoardSet}
    (rank : BoardPoint → Nat) (next : BoardPoint → BoardPoint)
    (hsub : L ⊆ S)
    (hstep : ∀ p ∈ L, adjacent p (next p) ∧
      (next p ∈ H ∨ (next p ∈ L ∧ rank (next p) < rank p)))
    {n : Nat} (hbound : ∀ p ∈ L, rank p ≤ n) :
    L ⊆ liveStage S H n := by
  suffices h : ∀ k p, p ∈ L → rank p ≤ k → p ∈ liveStage S H k by
    intro p hp
    exact h n p hp (hbound p hp)
  intro k
  induction k with
  | zero =>
    intro p hp hle
    obtain ⟨ha, he | ⟨_, hd⟩⟩ := hstep p hp
    · exact Finset.mem_filter.mpr ⟨hsub hp, ⟨next p, he, ha⟩⟩
    · omega
  | succ k ih =>
    intro p hp hle
    obtain ⟨ha, he | ⟨hl, hd⟩⟩ := hstep p hp
    · exact Finset.mem_filter.mpr ⟨hsub hp, Or.inl ⟨next p, he, ha⟩⟩
    · exact Finset.mem_filter.mpr
        ⟨hsub hp, Or.inr ⟨next p, ih (next p) hl (by omega), ha⟩⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def previous {n : Nat} [NeZero n] (x : Fin n) : Fin n :=
  ⟨(x.val + (n-1)) % n, Nat.mod_lt _ (NeZero.pos _)⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def following {n : Nat} [NeZero n] (x : Fin n) : Fin n :=
  ⟨(x.val + 1) % n, Nat.mod_lt _ (NeZero.pos _)⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def neighbor (p : BoardPoint) (d : Fin 4) : BoardPoint :=
  match d.val with
  | 0 => (previous p.1, p.2)
  | 1 => (following p.1, p.2)
  | 2 => (p.1, previous p.2)
  | _ => (p.1, following p.2)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem horizontal_zero : ∀ x y : Fin 41, x.val.dist y.val = 0 → y = x := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem vertical_zero : ∀ x y : Fin 12, x.val.dist y.val = 0 → y = x := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem horizontal_one : ∀ x y : Fin 41, x.val.dist y.val = 1 →
    y = previous x ∨ y = following x := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem vertical_one : ∀ x y : Fin 12, x.val.dist y.val = 1 →
    y = previous x ∨ y = following x := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem adjacent_neighbor {p q : BoardPoint} (h : adjacent p q) :
    ∃ d : Fin 4, neighbor p d = q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  change x.val.dist u.val + y.val.dist v.val = 1 at h
  by_cases hx : x.val.dist u.val = 0
  · have hy : y.val.dist v.val = 1 := by omega
    have hu := horizontal_zero x u hx
    subst u
    rcases vertical_one y v hy with hv | hv
    · subst v; exact ⟨2,rfl⟩
    · subst v; exact ⟨3,rfl⟩
  · have hy : y.val.dist v.val = 0 := by omega
    have hv := vertical_zero y v hy
    subst v
    rcases horizontal_one x u (by omega) with hu | hu
    · subst u; exact ⟨0,rfl⟩
    · subst u; exact ⟨1,rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def marked (s : Nat) (p : BoardPoint) : Prop := s.testBit (pointIndex p) = true
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
instance (s : Nat) (p : BoardPoint) : Decidable (marked s p) := by unfold marked; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem live_mask {s h l : Nat} (ranks parents : Nat)
    (inside : ∀ p : BoardPoint, marked l p → marked s p)
    (liveSide : ∀ p : BoardPoint, marked l p → adjacent p (witnessPoint parents p) ∧
      (marked h (witnessPoint parents p) ∨
      (marked l (witnessPoint parents p) ∧ witnessRank ranks (witnessPoint parents p) < witnessRank ranks p))) :
    boardSet l ⊆ liveStage (boardSet s) (boardSet h) 63 := by
  apply subset_liveStage_of_rank (witnessRank ranks) (witnessPoint parents)
  · intro p hp
    exact (mem_boardSet _ _).mpr (inside p ((mem_boardSet _ _).mp hp))
  · intro p hp
    obtain ⟨ha, he | ⟨hl,hr⟩⟩ := liveSide p ((mem_boardSet _ _).mp hp)
    · exact ⟨ha, Or.inl ((mem_boardSet _ _).mpr he)⟩
    · exact ⟨ha, Or.inr ⟨(mem_boardSet _ _).mpr hl,hr⟩⟩
  · intro p _
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 64))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bounded_mask {s h d : Nat} (ranks parents : Nat)
    (inside : ∀ p : BoardPoint, marked d p → marked s p)
    (deadSide : ∀ (p : BoardPoint) (i : Fin 4), marked d p →
      adjacent p (neighbor p i) →
      (marked s (neighbor p i) → marked d (neighbor p i)) ∧ ¬ marked h (neighbor p i))
    (liveSide : ∀ p : BoardPoint, marked s p → ¬ marked d p →
      adjacent p (witnessPoint parents p) ∧
        (marked h (witnessPoint parents p) ∨
        (marked s (witnessPoint parents p) ∧ ¬ marked d (witnessPoint parents p) ∧
        witnessRank ranks (witnessPoint parents p) < witnessRank ranks p))) :
    bounded (boardSet s) (boardSet h) = boardSet d := by
  apply bounded_eq_of_certificate (n := 63) (by decide)
  · intro p hp
    exact (mem_boardSet _ _).mpr (inside p ((mem_boardSet _ _).mp hp))
  · intro p hp q hq ha
    obtain ⟨i,rfl⟩ := adjacent_neighbor ha
    exact (mem_boardSet _ _).mpr
      ((deadSide p i ((mem_boardSet _ _).mp hp) ha).1 ((mem_boardSet _ _).mp hq))
  · intro p hp
    rintro ⟨q,hq,ha⟩
    obtain ⟨i,rfl⟩ := adjacent_neighbor ha
    exact (deadSide p i ((mem_boardSet _ _).mp hp) ha).2 ((mem_boardSet _ _).mp hq)
  · apply subset_liveStage_of_rank (witnessRank ranks) (witnessPoint parents)
    · exact Finset.sdiff_subset
    · intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hs,hd⟩
      have rd : ¬ marked d p := fun hm => hd ((mem_boardSet _ _).mpr hm)
      obtain ⟨ha, he | ⟨hl,hnd,hr⟩⟩ := liveSide p ((mem_boardSet _ _).mp hs) rd
      · exact ⟨ha, Or.inl ((mem_boardSet _ _).mpr he)⟩
      · exact ⟨ha, Or.inr ⟨Finset.mem_sdiff.mpr ⟨(mem_boardSet _ _).mpr hl,
          fun hm => hnd ((mem_boardSet _ _).mp hm)⟩,hr⟩⟩
    · intro p _
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 64))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem positionByFields {s t : BoardPos}
    (hb : s.black = t.black) (hw : s.white = t.white)
    (ht : s.blackToMove = t.blackToMove) (hq : s.allowance = t.allowance) : s = t := by
  cases s; cases t; simp_all

-- Generated concrete certificates.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem seedBlackLiveRaw : bounded (boardSet 0x1fc07f01f80fe03f80fc055015407e03f80fe0bf015405501f80fe03f80fff80fe03fbffc07f01f5faa02880ae3ff01fc07d02a80aa02a81fc07f01fc0) (boardSet 0x2a00a8000000000000004a812a040000000000000000000000000000008054013005040000000000150254095000000000000) = boardSet 0x0 := by
  exact bounded_mask 0x2042042042000000000002042042042000000000009207209280000000000040040040040000000000040040040040000000000207187209000000000000000000000000000000000000000000000000000007185187200000000000040040040040000000000040040040040000000000185105187000000000000000000000000000000000000000000000000000005103105180000000000040040040040000000000040040040040000000000103083105081081081080000000000081082041080000000000081081040040081083101001001001000000000001001040001000000000001001000000001001083000000000000000000000000000000000000000000000000000040000001081001001001000000000001001000001000000000001001001001000000000000000000000000000000000000000000000000000000000000000000000001001001001000000000001001001001000000000001001001001000000000 0x1e3dd78771dfdb6d400000000000000075759d3d574751a70000000000000001c7e3677399bcd0000000000000000dd647718fdb6371800000000000000035983d5607517fbf0000000000000000cf676e973b95c4000000000000000644018f00634018d00000000000000018300604017f005fc0000000000000005d6e94ba5526900000000000000002d13fb34f6c93b9d0000000000000000ad4c6b12fab4b6580000000000093002994b91486411f00000000000000013f004f4013b004ec0000000000000004c4012f004b4012d000000000000000123913e5f0f77b00000000000000008b4fe293d894ee7400000000000000021131834be092d9600000000000000007d3e5a0cf67335e8cb79325e0c7630000000000000000732f578e35d2e5700000000000000001b0af6b2b5a8ab55001a0a75329548cb5132540c74f2740000000000000002f528935d245208f0000000000000000af432b508ab002ac00a73f1f4f87b5100140004f0013c000000000000000128004a0000000480000000000000000430010800422ad540000000fc7d3e1e4a077271d4984b00000000000000006b211a480911f0f4000000000000000174685b190c4002f00000000000000a0002700098002600000000000000002100080001f0007c00000000000000006800190006000180000000000000027280949c232612c0000000000000000648417200547c3d00000000000000000b1a0246407180bc0000000000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem seedBlackLive : bounded seedBlack (Finset.univ \ (seedBlack ∪ seedWhite)) = ∅ := by
  have he : (Finset.univ \ (seedBlack ∪ seedWhite) : BoardSet) = boardSet 0x2a00a8000000000000004a812a040000000000000000000000000000008054013005040000000000150254095000000000000 := by
    ext p
    simp [free, own, enemy, seed, seedBlack, seedWhite] <;> revert p <;> decide +kernel
  rw [he]
  have hv := seedBlackLiveRaw
  have hz : boardSet 0 = ∅ := by ext p; simp [boardSet]
  rw [← hz]
  exact hv

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem seedWhiteLiveRaw : bounded (boardSet 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa03e80fa07f01fc07f0007f01fc04003f80fe02001fc47f01800fe03f82fc07d01f407e03f80fe03f) (boardSet 0x2a00a8000000000000004a812a040000000000000000000000000000008054013005040000000000150254095000000000000) = boardSet 0x0 := by
  exact bounded_mask 0x2071851031000000000002071851031000000000002071851051000000000071851030830000000000071851030830000000000071851031030000000001851030810800000000001851030810800000000001851030830800000000051030810010000000000051030810010000000000051030810010000000001030810000000000000001030810000000000000001030810000000000000051030810010000000000051030810010000000000051030810010000000000000000000081c61440c40000000000081c61440c40000000000030000000000000000001c61440c20c00000000001c61440c20c00000000000800000000000000000061440c20420000000000061440c20420000000000010000000000000000001440c20400400000000001440c20400400000000000810010830000000000040c20400000000000000040c20400000000000000030810831000000000001440c20400400000000001440c2040040000000000103083105 0xf57a7d1e7f36f7780000000000000003b9dbed767b1afd70000000000000000e773799cbd172740000000000000070781bfdf6f729930000000000000001b3d96c761afc361400000000000000069749a3d15e74177000000000000033197cb657296bb50000000000000000c56271187c3576b80000000000000002f97bbd5e6a177a7000000000000016fb75b6d96ba1504000000000000000586c15faf5766933000000000000000153a9546a127004940000000000000a35168943a100284000000000000000271379b4d668009a0000000000000000954a65127930024c0000000000000476391b8d466854100000000000000010f87436190b9a4cc00000000000000040600ff7f3f64d25000000000000000000000000000003b5d8eb753a580bf0000000000000000df6f375b8db592c40000000000000002a400000000000000000000000000188c36130580974b00000000000000005b2d568b359225100000000000000001000000000000000000000000000009b4d2653097371b4000000244000000235188b45224c05f00000000000000007f3f0000000000000000000000000391c4e06f37114880000000000000000c86331184c0371b00000000000060002b154fc552a14c000000000000000124904723114004500000000000000003b1d0e47037000dc0000000000000000b458552a14ca40000000000000000401f0f074384522000000000000000009044200f070dc6c00000000000000000803160ac5429 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem seedWhiteLive : bounded seedWhite (Finset.univ \ (seedBlack ∪ seedWhite)) = ∅ := by
  have he : (Finset.univ \ (seedBlack ∪ seedWhite) : BoardSet) = boardSet 0x2a00a8000000000000004a812a040000000000000000000000000000008054013005040000000000150254095000000000000 := by
    ext p
    simp [free, own, enemy, seed, seedBlack, seedWhite] <;> revert p <;> decide +kernel
  rw [he]
  have hv := seedWhiteLiveRaw
  have hz : boardSet 0 = ∅ := by ext p; simp [boardSet]
  rw [← hz]
  exact hv

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem seed_disjoint : Disjoint seedBlack seedWhite := by
  apply Finset.disjoint_left.mpr
  intro p hp; simp [seedBlack, seedWhite] at hp ⊢ <;> revert p <;> decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem seed_equal_card : seedBlack.card = seedWhite.card := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem seedEnemyRaw : bounded (boardSet 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa03e80fa07f01fc07f0007f01fc04003f80fe02001fc47f01800fe03f82fc07d01f407e03f80fe03f) (boardSet 0x2a00a8000000000000004a812a040000000000000000000000000000008054011005040000000000150254095000000000000) = boardSet 0x4000000000000000000000000000000000000 := by
  exact bounded_mask 0x2071851031000000000002071851031000000000002071851051000000000071851030830000000000071851030830000000000071851031030000000001851030810800000000001851030810800000000001851030830800000000051030810010000000000051030810010000000000051030810010000000001030810000000000000001030810000000000000001030810000000000000051030810010000000000051030810010000000000051030810010000000000000000000081c61440c40000000000081c61440c40000000000030000000000000000001c61440c20c00000000001c61440c20c00000000000800000000000000000061440c20420000000000061440c20420000000000010000000000000000001440c20400400000000001440c20400400000000000810010830000000000040c20400000000000000040c20400000000000000030810831000000000001440c20400400000000001440c2040040000000000103083105 0xf57a7d1e7f36f7780000000000000003b9dbed767b1afd70000000000000000e773799cbd172740000000000000070781bfdf6f729930000000000000001b3d96c761afc361400000000000000069749a3d15e74177000000000000033197cb657296bb50000000000000000c56271187c3576b80000000000000002f97bbd5e6a177a7000000000000016fb75b6d96ba1504000000000000000586c15faf5766933000000000000000153a9546a127004940000000000000a35168943a100284000000000000000271379b4d668009a0000000000000000954a65127930024c0000000000000476391b8d466854100000000000000010f87436190b9a4cc00000000000000040600ff7f3f64d25000000000000000000000000000003b5d8eb753a580bf0000000000000000df6f375b8db592c40000000000000002a400000000000000000000000000188c36130580974b00000000000000005b2d568b359225100000000000000001000000000000000000000000000009b4d2653097371b4000000000000000235188b45224c05f00000000000000007f3f0000000000000000000000000391c4e06f37114880000000000000000c86331184c0371b00000000000060002b154fc552a14c000000000000000124904723114004500000000000000003b1d0e47037000dc0000000000000000b458552a14ca40000000000000000401f0f074384522000000000000000009044200f070dc6c00000000000000000803160ac5429 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem seedOwnRaw : bounded (boardSet 0x1fc07f01f80fe03f80fc055015407e03f80fe0bf015405501f80fe03f80fff80fe03fbffc07f01f5faa02a80ae3ff01fc07d02a80aa02a81fc07f01fc0) (boardSet 0x2a00a8000000000000004a812a040000000000000000000000000000008054015005040000000000150254095000000000000) = boardSet 0x0 := by
  exact bounded_mask 0x2042042042000000000002042042042000000000009207209280000000000040040040040000000000040040040040000000000207187209000000000000000000000000000000000000000000000000000007185187200000000000040040040040000000000040040040040000000000185105187000000000000000000000000000000000000000000000000000005103105180000000000040040040040000000000040040040040000000000103083105081081081080000000000081081081080000000000081081040040081083101001001001000000000001001001001000000000001001000000001001083000000000000000000000000000000000000000000000000000040000001081001001001000000000001001001001000000000001001001001000000000000000000000000000000000000000000000000000000000000000000000001001001001000000000001001001001000000000001001001001000000000 0x1e3dd78771dfdb6d400000000000000075759d3d574751a70000000000000001c7e3677399bcd0000000000000000dd647718fdb6371800000000000000035983d5607517fbf0000000000000000cf676e973b95c4000000000000000644018f00634018d00000000000000018300604017f005fc0000000000000005d6e94ba5526900000000000000002d13fb34f6c93b9d0000000000000000ad4c6b12fab4b6580000000000093002994b91486411f00000000000000013f004f4013b004ec0000000000000004c4012f004b4012d000000000000000123913e5f0f77b00000000000000008b4fe293d894ee7400000000000000021131834be092d9600000000000000007d3e5a0cf67335e8cb79325e0c7630000000000000000732f5c8bb712e5700000000000000001b0af6b2b5a8ab55001a0a75329548cb5132540c74f2740000000000000002f528bb492e5208f0000000000000000af432b508ab002ac00a73f1f4f87b5100140004f0013c00000000000000012800490012000480000000000000000430010800422ad540000000fc7d3e1e4a077271d4984b00000000000000006b211a480671f0f4000000000000000174685b190c4002f00000000000000a0002700098002600000000000000002100080001f0007c00000000000000006800190006000180000000000000027280949c232612c0000000000000000648417200547c3d00000000000000000b1a0246407180bc0000000000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem seed_captured : captured seed openingMove = openingGone := by
  have he : free seed \ openingMove = boardSet 0x2a00a8000000000000004a812a040000000000000000000000000000008054011005040000000000150254095000000000000 := by
    ext p
    simp [free, own, enemy, seed, seedBlack, seedWhite, openingMove] <;> revert p <;> decide +kernel
  rw [captured, he]; exact seedEnemyRaw

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem seed_legal : legalPlacement seed openingMove := by
  have he : (free seed \ openingMove) ∪ openingGone = boardSet 0x2a00a8000000000000004a812a040000000000000000000000000000008054015005040000000000150254095000000000000 := by
    ext p
    simp [free, own, enemy, seed, seedBlack, seedWhite, openingMove, openingGone] <;> revert p <;> decide +kernel
  have hu : own seed ∪ openingMove = boardSet 0x1fc07f01f80fe03f80fc055015407e03f80fe0bf015405501f80fe03f80fff80fe03fbffc07f01f5faa02a80ae3ff01fc07d02a80aa02a81fc07f01fc0 := by
    ext p
    simp [free, own, enemy, seed, seedBlack, seedWhite, openingMove] <;> revert p <;> decide +kernel
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro p hp
    simp [free, own, enemy, seed, seedBlack, seedWhite, openingMove] at hp ⊢ <;> revert p <;> decide +kernel
  · rw [seed_captured, he, hu]
    have hz : boardSet 0 = ∅ := by ext p; simp [boardSet]
    rw [← hz]; exact seedOwnRaw

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem seed_continues : captured seed openingMove = ∅ ∨ (enemy seed \ captured seed openingMove).Nonempty := by
  rw [seed_captured]; right; decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem seed_after : afterMove seed openingMove = entry := by
  simp only [afterMove, seed_captured]
  apply positionByFields
  · ext p
    simp [free, own, enemy, seed, seedBlack, seedWhite, openingMove, openingGone, entry, entryBlack, entryWhite] <;> revert p <;> decide +kernel
  · ext p
    simp [free, own, enemy, seed, seedBlack, seedWhite, openingMove, openingGone, entry, entryBlack, entryWhite] <;> revert p <;> decide +kernel
  · rfl
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem seed_plays : plays seed openingMove :=
  plays_of_full seed_legal (by decide +kernel) seed_continues

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem entryEnemyRaw : bounded (boardSet 0x1fc07f01f80fe03f80fc055015407e03f80fe0bf015405501f80fe03f80fff80fe03fbffc07f01f5faa02a80ae3ff01fc07d02a80aa02a81fc07f01fc0) (boardSet 0x2a00a8000000000000004a812a000000000000000000000000000000008054015005000000000000150254095000000000000) = boardSet 0x1f800000000fc000000007e00000000bf000000001f800000000fc000000003e000000001f00000000038000000000000000000000000000000 := by
  exact bounded_mask 0x2042042042000000000002042042042000000000000000000000000000000040040040040000000000040040040040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040040040040000000000040040040040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040040040040000000000040040040040000000000000000000081081081080000000000081081081080000000000081081040040000000001001001001000000000001001001001000000000001001000000000000000000000000000000000000000000000000000000000000000000040000000001001001001000000000001001001001000000000001001001001000000000000000000000000000000000000000000000000000000000000000000000001001001001000000000001001001001000000000001001001001000000000 0x1e3dd78771dfdb6d400000000000000075759d3d574751a7000000000000000000000000000000000000000000000dd647718fdb6371800000000000000035983d5607517fbf000000000000000000000000000000000000000000000644018f00634018d00000000000000018300604017f005fc000000000000000000000000000000000000000000002d13fb34f6c93b9d0000000000000000ad4c6b12fab4b6580000000000000000000000000000000000000000000013f004f4013b004ec0000000000000004c4012f004b4012d0000000000000000000000000000000000000000000008b4fe293d894ee7400000000000000021131834be092d96000000000000000000000000000001e8cb79325e0c7630000000000000000732f5c8bb712e5700000000000000001b0af6b2b5a8ab5500000000000000cb5132540c74f2740000000000000002f528bb492e5208f0000000000000000af432b508ab002ac00000000000005100140004f0013c00000000000000012800490012000480000000000000000430010800422ad5400000000000001e4a077271d4984b00000000000000006b211a480671f0f4000000000000000174685b190c4002f00000000000000a0002700098002600000000000000002100080001f0007c00000000000000006800190006000180000000000000027280949c232612c0000000000000000648417200547c3d00000000000000000b1a0246407180bc0000000000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem entryOwnRaw : bounded (boardSet 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa03e80fe07f01fc07f0007f01fc04003f80fe02001fc07f01c00fe03f82fc07d01f407e03f80fe03f) (boardSet 0x1f800000000fc02a00a807e00000000bf04a812a01f800000000fc000000003e000000009f54015005038000000000150254095000000000000) = boardSet 0x0 := by
  exact bounded_mask 0x2071851031000000000002071851031000000000001851030810000000000071851030830000000000071851030830000000000061440c20400000000001851030810800000000001851030810800000000001440c20400000000000051030810010000000000051030810010000000000040c20400000000000001030810000000000000001030810000000000000001440c20400000000000051030810010000000000051030810010000000000061440c20400000000000000000000081c61440c40000000000081c61440c40000000000000000000000000000001c61440c20c00000000001c61440c20c00000000000000000000000000000061440c20420000000000061440c20420000000000010000000000000000001440c20400400000000001440c20400400000000000810400000000000000040c20400000000000000040c20400000000000000030820410400000000001440c20400400000000001440c20400400000000001030c2082 0xf57a7d1e7f36f7780000000000000003b9dbed767b1afd70000000000000000e773799cbe572790000000000000070781bfdf6f729930000000000000001b3d96c761afc361400000000000000069749a3d1687419f000000000000033197cb657296bb50000000000000000c56271187c3576b80000000000000002f97bbd5e6f14fbb000000000000016fb75b6d96ba1504000000000000000586c15faf5766933000000000000000153a9546a14f005340000000000000a35168943a100284000000000000000271379b4d668009a0000000000000000954a651279353e480000000000000476391b8d466854100000000000000010f87436190b9a4cc00000000000000040600ff7f3f5f8fb000000000000000000000000000003b5d8eb753a580bf0000000000000000df6f375b8db592c400000000000000034400000000000000000000000000188c36130580974b00000000000000005b2d568b359225100000000000000001500000000000000000000000000009b4d2653097371b4000000000000000235188b45224c05f00000000000000007f541f40000000000000000000000391c4e06f37114880000000000000000c86331184c0371b00000000000060002b1fca87d3e1ec000000000000000124904723114004500000000000000003b1d0e47037000dc0000000000000000b4ac2b2a14ca40000000000000000401f0f074384522000000000000000009044200f070dc6c0000000000000000082d010ac5429 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem entry_captured : captured entry move0 = gone0 := by
  have he : free entry \ move0 = boardSet 0x2a00a8000000000000004a812a000000000000000000000000000000008054015005000000000000150254095000000000000 := by
    ext p
    simp [free, own, enemy, entry, entryBlack, entryWhite, move0] <;> revert p <;> decide +kernel
  rw [captured, he]; exact entryEnemyRaw

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem entry_legal : legalPlacement entry move0 := by
  have he : (free entry \ move0) ∪ gone0 = boardSet 0x1f800000000fc02a00a807e00000000bf04a812a01f800000000fc000000003e000000009f54015005038000000000150254095000000000000 := by
    ext p
    simp [free, own, enemy, entry, entryBlack, entryWhite, move0, gone0] <;> revert p <;> decide +kernel
  have hu : own entry ∪ move0 = boardSet 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa03e80fe07f01fc07f0007f01fc04003f80fe02001fc07f01c00fe03f82fc07d01f407e03f80fe03f := by
    ext p
    simp [free, own, enemy, entry, entryBlack, entryWhite, move0] <;> revert p <;> decide +kernel
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro p hp
    simp [free, own, enemy, entry, entryBlack, entryWhite, move0] at hp ⊢ <;> revert p <;> decide +kernel
  · rw [entry_captured, he, hu]
    have hz : boardSet 0 = ∅ := by ext p; simp [boardSet]
    rw [← hz]; exact entryOwnRaw

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem entry_continues : captured entry move0 = ∅ ∨ (enemy entry \ captured entry move0).Nonempty := by
  rw [entry_captured]; right; decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem entry_after : afterMove entry move0 = phase1 := by
  simp only [afterMove, entry_captured]
  apply positionByFields
  · ext p
    simp [free, own, enemy, entry, entryBlack, entryWhite, move0, gone0, phase1, phase1Black, phase1White] <;> revert p <;> decide +kernel
  · ext p
    simp [free, own, enemy, entry, entryBlack, entryWhite, move0, gone0, phase1, phase1Black, phase1White] <;> revert p <;> decide +kernel
  · rfl
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem entry_plays : plays entry move0 :=
  plays_of_full entry_legal (by decide +kernel) entry_continues

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0EnemyRaw : bounded (boardSet 0x1fc07f01f80fe03f80fc055015407e03f80fe0bf015405501f80fe03f80fff80fe03fbffc07f01f5faa02a80ae3ff01fc07d02a80aa02a81fc07f01fc0) (boardSet 0x2a00a8000000000000004a812a000000000000000000000000000000008054015005000000000000150254095000000000000) = boardSet 0x1f800000000fc000000007e00000000bf000000001f800000000fc000000003e000000001f00000000038000000000000000000000000000000 := by
  exact bounded_mask 0x2042042042000000000002042042042000000000000000000000000000000040040040040000000000040040040040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040040040040000000000040040040040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040040040040000000000040040040040000000000000000000081081081080000000000081081081080000000000081081040040000000001001001001000000000001001001001000000000001001000000000000000000000000000000000000000000000000000000000000000000040000000001001001001000000000001001001001000000000001001001001000000000000000000000000000000000000000000000000000000000000000000000001001001001000000000001001001001000000000001001001001000000000 0x1e3dd78771dfdb6d400000000000000075759d3d574751a7000000000000000000000000000000000000000000000dd647718fdb6371800000000000000035983d5607517fbf000000000000000000000000000000000000000000000644018f00634018d00000000000000018300604017f005fc000000000000000000000000000000000000000000002d13fb34f6c93b9d0000000000000000ad4c6b12fab4b6580000000000000000000000000000000000000000000013f004f4013b004ec0000000000000004c4012f004b4012d0000000000000000000000000000000000000000000008b4fe293d894ee7400000000000000021131834be092d96000000000000000000000000000001e8cb79325e0c7630000000000000000732f5c8bb712e5700000000000000001b0af6b2b5a8ab5500000000000000cb5132540c74f2740000000000000002f528bb492e5208f0000000000000000af432b508ab002ac00000000000005100140004f0013c00000000000000012800490012000480000000000000000430010800422ad5400000000000001e4a077271d4984b00000000000000006b211a480671f0f4000000000000000174685b190c4002f00000000000000a0002700098002600000000000000002100080001f0007c00000000000000006800190006000180000000000000027280949c232612c0000000000000000648417200547c3d00000000000000000b1a0246407180bc0000000000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0OwnRaw : bounded (boardSet 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa03e80fe07f01fc07f0007f01fc04003f80fe02001fc07f01c00fe03f82fc07d01f407e03f80fe03f) (boardSet 0x1f800000000fc02a00a807e00000000bf04a812a01f800000000fc000000003e000000009f54015005038000000000150254095000000000000) = boardSet 0x0 := by
  exact bounded_mask 0x2071851031000000000002071851031000000000001851030810000000000071851030830000000000071851030830000000000061440c20400000000001851030810800000000001851030810800000000001440c20400000000000051030810010000000000051030810010000000000040c20400000000000001030810000000000000001030810000000000000001440c20400000000000051030810010000000000051030810010000000000061440c20400000000000000000000081c61440c40000000000081c61440c40000000000000000000000000000001c61440c20c00000000001c61440c20c00000000000000000000000000000061440c20420000000000061440c20420000000000010000000000000000001440c20400400000000001440c20400400000000000810400000000000000040c20400000000000000040c20400000000000000030820410400000000001440c20400400000000001440c20400400000000001030c2082 0xf57a7d1e7f36f7780000000000000003b9dbed767b1afd70000000000000000e773799cbe572790000000000000070781bfdf6f729930000000000000001b3d96c761afc361400000000000000069749a3d1687419f000000000000033197cb657296bb50000000000000000c56271187c3576b80000000000000002f97bbd5e6f14fbb000000000000016fb75b6d96ba1504000000000000000586c15faf5766933000000000000000153a9546a14f005340000000000000a35168943a100284000000000000000271379b4d668009a0000000000000000954a651279353e480000000000000476391b8d466854100000000000000010f87436190b9a4cc00000000000000040600ff7f3f5f8fb000000000000000000000000000003b5d8eb753a580bf0000000000000000df6f375b8db592c400000000000000034400000000000000000000000000188c36130580974b00000000000000005b2d568b359225100000000000000001500000000000000000000000000009b4d2653097371b4000000000000000235188b45224c05f00000000000000007f541f40000000000000000000000391c4e06f37114880000000000000000c86331184c0371b00000000000060002b1fca87d3e1ec000000000000000124904723114004500000000000000003b1d0e47037000dc0000000000000000b4ac2b2a14ca40000000000000000401f0f074384522000000000000000009044200f070dc6c0000000000000000082d010ac5429 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase0_captured : captured phase0 move0 = gone0 := by
  have he : free phase0 \ move0 = boardSet 0x2a00a8000000000000004a812a000000000000000000000000000000008054015005000000000000150254095000000000000 := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White, move0] <;> revert p <;> decide +kernel
  rw [captured, he]; exact phase0EnemyRaw

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase0_legal : legalPlacement phase0 move0 := by
  have he : (free phase0 \ move0) ∪ gone0 = boardSet 0x1f800000000fc02a00a807e00000000bf04a812a01f800000000fc000000003e000000009f54015005038000000000150254095000000000000 := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White, move0, gone0] <;> revert p <;> decide +kernel
  have hu : own phase0 ∪ move0 = boardSet 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa03e80fe07f01fc07f0007f01fc04003f80fe02001fc07f01c00fe03f82fc07d01f407e03f80fe03f := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White, move0] <;> revert p <;> decide +kernel
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro p hp
    simp [free, own, enemy, phase0, phase0Black, phase0White, move0] at hp ⊢ <;> revert p <;> decide +kernel
  · rw [phase0_captured, he, hu]
    have hz : boardSet 0 = ∅ := by ext p; simp [boardSet]
    rw [← hz]; exact phase0OwnRaw

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase0_continues : captured phase0 move0 = ∅ ∨ (enemy phase0 \ captured phase0 move0).Nonempty := by
  rw [phase0_captured]; right; decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase0_after : afterMove phase0 move0 = phase1 := by
  simp only [afterMove, phase0_captured]
  apply positionByFields
  · ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White, move0, gone0, phase1, phase1Black, phase1White] <;> revert p <;> decide +kernel
  · ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White, move0, gone0, phase1, phase1Black, phase1White] <;> revert p <;> decide +kernel
  · rfl
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase1EnemyRaw : bounded (boardSet 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa03e80fe07f01fc07f0007f01fc04003f80fe02001fc07f01c00fe03f82fc07d01f407e03f80fe03f) (boardSet 0x1f000800200f8000000007c000000003e000000001f00000000038000000000010004001000000000000) = boardSet 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa03e80fe07f01fc07f0007f01fc00003f80fe00001fc07f00000fe03f800007d01f400003f80fe000 := by
  exact bounded_mask 0x10000000000000000000000000000000000000000000000000000000000000810400000000000000000000000000000000000000000000000000000000030820410400000000000000000000000000000000000000000000000000001030c2082 0x344000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f541f400000000000000000000000000000000000000000000000000000000000000000000000000000000060002b1fca87d3e1ec0000000000000000000000000000000000000000000000000000000000000000000000000000000b4ac2b2a14ca40000000000000000000000000000000000000000000000000000000000000000000000000000000082d010ac5429 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase1OwnRaw : bounded (boardSet 0x1fc07f01f80fe03f80fc07f01fc07e03f80fe0a005f417d01000fe03f8083f80fe03f81fc07f01fc0fe03f80fe07f01fc07d03e82fa0be81fc07f01fc0) (boardSet 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f5ffa0be82fefff01fc07f7c07f01fc03e03f80fe01f01fc07f00380fe03f800017d05f410003f80fe000) = boardSet 0x0 := by
  exact bounded_mask 0x420c20400000000000000420c20400000000000000420820800000000000010830810000000000000010830810000000000000010410410000000000000420c20400000000000000420c20400000000000000000000000000000000010820400000000000000010820400000000000000000000000000000000000410400000000000000000410400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010410410400000000000000410410400000000000000410410410000000000820820810000000000000010820810000000000000010820820800000000030c3081000000000000000042081000000000000000042081001000000000103081000000000000000001081000000000000000001081000000000000005103081000000000000000042081000000000000000042081001000000000 0x1e5f278fc1dfef77400000000000000075fadd5e9747a1cf0000000000000001c9e4677399bcd0000000000000000de6ef75b7db6d76800000000000000035dadd66a751a7d30000000000000000d05d6e973b95c400000000000000064f2591c7637198b000000000000000185c260f017fbf5f40000000000000005de994ba5526900000000000000002d5699f596c93bb10000000000000000ae56e6157ab4b6a800000000000a700298000000000000000000000050401418b456793b004e40000000000133004ce1107974b4012b000000000000000123000000000000000000000000000773b5d8eb753a6200000000000000001c0df6f375b8db8100000000000000007d0000000000023d1d8e46e35197700000000000000008843e1d0d8642dc000000000000000020501803fdfcfd7e00000000000000f57a3cde4f1633140000000000000002fdcce57238d70b70000000000000000b16c35dacd56a34c00000000000006632d94c94f2753800000000000000012c955e2ed208f4700000000000000004421d5cad2d2acb0000000000000028d44773b1d4987300000000000000006d361acd0671f19400000000000000017cbc5d2d0c4002f00000000000000a04f2713498002500000000000088002210c803f1f00078000000000001b0006c35190c460001800000000000000271309448232608400000000000000006c34190b0547c1300000000000000000d0602c1007180bc0000000000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase1_captured : captured phase1 move1 = gone1 := by
  have he : free phase1 \ move1 = boardSet 0x1f000800200f8000000007c000000003e000000001f00000000038000000000010004001000000000000 := by
    ext p
    simp [free, own, enemy, phase1, phase1Black, phase1White, move1] <;> revert p <;> decide +kernel
  rw [captured, he]; exact phase1EnemyRaw

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase1_legal : legalPlacement phase1 move1 := by
  have he : (free phase1 \ move1) ∪ gone1 = boardSet 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f5ffa0be82fefff01fc07f7c07f01fc03e03f80fe01f01fc07f00380fe03f800017d05f410003f80fe000 := by
    ext p
    simp [free, own, enemy, phase1, phase1Black, phase1White, move1, gone1] <;> revert p <;> decide +kernel
  have hu : own phase1 ∪ move1 = boardSet 0x1fc07f01f80fe03f80fc07f01fc07e03f80fe0a005f417d01000fe03f8083f80fe03f81fc07f01fc0fe03f80fe07f01fc07d03e82fa0be81fc07f01fc0 := by
    ext p
    simp [free, own, enemy, phase1, phase1Black, phase1White, move1] <;> revert p <;> decide +kernel
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro p hp
    simp [free, own, enemy, phase1, phase1Black, phase1White, move1] at hp ⊢ <;> revert p <;> decide +kernel
  · rw [phase1_captured, he, hu]
    have hz : boardSet 0 = ∅ := by ext p; simp [boardSet]
    rw [← hz]; exact phase1OwnRaw

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase1_continues : captured phase1 move1 = ∅ ∨ (enemy phase1 \ captured phase1 move1).Nonempty := by
  rw [phase1_captured]; right; decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase1_after : afterMove phase1 move1 = phase2 := by
  simp only [afterMove, phase1_captured]
  apply positionByFields
  · ext p
    simp [free, own, enemy, phase1, phase1Black, phase1White, move1, gone1, phase2, phase2Black, phase2White] <;> revert p <;> decide +kernel
  · ext p
    simp [free, own, enemy, phase1, phase1Black, phase1White, move1, gone1, phase2, phase2Black, phase2White] <;> revert p <;> decide +kernel
  · rfl
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase1_plays : plays phase1 move1 :=
  plays_of_full phase1_legal (by decide +kernel) phase1_continues

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase2EnemyRaw : bounded (boardSet 0x1fc07f01f80fe03f80fc07f01fc07e03f80fe0a005f417d01000fe03f8083f80fe03f81fc07f01fc0fe03f80fe07f01fc07d03e82fa0be81fc07f01fc0) (boardSet 0x201500540140000000000015009402540000000000000000000000000000000000a802a0000000000000012804a01000000000000) = boardSet 0x400100000000000000000000000000000000000000000000000000000000000200080000000000000 := by
  exact bounded_mask 0x81c61440c40000000000081c61440c40000000000071851030800000000001c61440c20c00000000001c61440c20c00000000001851030810000000000061440c20420000000000061440c20420000000000051030810000000000001440c20400400000000001440c20400400000000001800000000000000000040c20400000000000000040c20400000000000000070000000000000000001440c20400400000000001440c2040040000000000200000000207185103100000000000207185103100000000000207185105100000000007185103083000000000007185103083000000000007185103103000000000185103081080000000000185103081080000000000185103083080000000005103081001000000000005103081001000000000005103081001000000000103081000000000000000103081000000000000000103081000000000000005103081001000000000005103081001000000000005103081001000000000 0x1e3f1787c1dfdb6d4000000000000000757a9d3e974751a70000000000000001c7e371789c3cd0000000000000000dd6e771b7db63718000000000000000359abd56a7517fbf0000000000000000cf677399bcd5c4000000000000000647218fc7636c963000000000000000183c1607017fab5540000000000000005d6e973b95c6900000000000000002d167b3596c93b9d0000000000000000ad566b157ab4b6580000000000093002ec0000000000000000000000000013f9f4f6793b004ec0000000000000004c6612f974b4012d00000000000000014d0000000000000000000000000008b4562913894ee740000000000000002110783416092d96000000000000000092000000000001e8f3793c5e0c763000000000000000073395c8e3712e5700000000000000001b0d76b35558d35500000000000000cb6532590c74f2740000000000000002f578bb5d2e5208f0000000000000000af572b5588355204000000000000051285409f4f1d4e8000000000000000128934924520673300000000000000004321508832d204b000000000000001e4f0773b1d4984b00000000000000006b351a4d0671f0f4000000000000000174b85b2d0c4002f00000000000000a04f27134980026000000000000000021104803f1f0007c00000000000000006833190c460001800000000000000271309448232612c00000000000000006430170b0547c3d00000000000000000b050241007180bc0000000000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase2OwnRaw : bounded (boardSet 0xfe03f80fe07f01fc07d02a80aa02b81fc07f01f5eaa02a80aafff01fc07f7c07f01fc07e03f80fe03f015405501f80fe03f82fc055015407e03f80fe03f) (boardSet 0x201500540140000000000015409502540000000000000000000000000000000000a802a0000000000000012a04a81000000000000) = boardSet 0x0 := by
  exact bounded_mask 0x8108108108000000000008108108108000000000008108104004000000000100100100100000000000100100100100000000000100100000000000000000000000000000000000000000000000000000000000000000004000000000100100100100000000000100100100100000000000100100100100308100000000000000000000000000000000000000000000000000000000010308100100100100100000000000100100100100000000000100100100100510308100000000000204204204200000000000204204204200000000000718510308000000000004004004004000000000004004004004000000000020718510300000000000000000000000000000000000000000000000000000920718510000000000004004004004000000000004004004004000000000028920718500000000000000000000000000000000000000000000000000000b28920718000000000004004004004000000000004004004004000000000030b289207 0xf5707d1bff36f7780000000000000003b9b3ed6c7b1afd70000000000000000e769799a3e568740000000000000070731bfcb6f729930000000000000001b3c56c711afc3614000000000000000696f9a3bd68401a1000000000000033000cb0032800ca0000000000000000c50031000c30030c0000000000000002f800bd002f5a1d0000000000000016fa35b6896ba1504000000000000000586715f9b576693300000000000000015395546512700494014ba55269000a30028800a100284000000000000000270009b00268009a0000000000000000950025000930024c0091486411fa44768d1ba2466854100000000000000010f9c4366d0b9a4cc00000000000000040654ff943f64d25003e5f0f77b47c0000000000000003b588eb613a580bf0000000000000000df5b37568db592c4000000000000000345a0cf67335ec0000000000000001889b6126580974b00000000000000005b235688b5922510000000000000000150a75329548cd00000000000000009b0026400970025c000000000000000234008b00224008900000000000000007f3f1f4f87b52000000000000000039124e04737114880000000000000000c83b310e4c0371b00000000000060002b154a853291ec000000000000000124004700114004500000000000000003b000e40037000dc0000000000000000b4582b150a4a4000000000000000040490f11c3845220000000000000000090ec2039070dc6c00000000000000000803010040029 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase2_captured : captured phase2 move2 = gone2 := by
  have he : free phase2 \ move2 = boardSet 0x201500540140000000000015009402540000000000000000000000000000000000a802a0000000000000012804a01000000000000 := by
    ext p
    simp [free, own, enemy, phase2, phase2Black, phase2White, move2] <;> revert p <;> decide +kernel
  rw [captured, he]; exact phase2EnemyRaw

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase2_legal : legalPlacement phase2 move2 := by
  have he : (free phase2 \ move2) ∪ gone2 = boardSet 0x201500540140000000000015409502540000000000000000000000000000000000a802a0000000000000012a04a81000000000000 := by
    ext p
    simp [free, own, enemy, phase2, phase2Black, phase2White, move2, gone2] <;> revert p <;> decide +kernel
  have hu : own phase2 ∪ move2 = boardSet 0xfe03f80fe07f01fc07d02a80aa02b81fc07f01f5eaa02a80aafff01fc07f7c07f01fc07e03f80fe03f015405501f80fe03f82fc055015407e03f80fe03f := by
    ext p
    simp [free, own, enemy, phase2, phase2Black, phase2White, move2] <;> revert p <;> decide +kernel
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro p hp
    simp [free, own, enemy, phase2, phase2Black, phase2White, move2] at hp ⊢ <;> revert p <;> decide +kernel
  · rw [phase2_captured, he, hu]
    have hz : boardSet 0 = ∅ := by ext p; simp [boardSet]
    rw [← hz]; exact phase2OwnRaw

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase2_continues : captured phase2 move2 = ∅ ∨ (enemy phase2 \ captured phase2 move2).Nonempty := by
  rw [phase2_captured]; right; decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase2_after : afterMove phase2 move2 = phase3 := by
  simp only [afterMove, phase2_captured]
  apply positionByFields
  · ext p
    simp [free, own, enemy, phase2, phase2Black, phase2White, move2, gone2, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  · ext p
    simp [free, own, enemy, phase2, phase2Black, phase2White, move2, gone2, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  · rfl
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase2_plays : plays phase2 move2 :=
  plays_of_full phase2_legal (by decide +kernel) phase2_continues

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3EnemyRaw : bounded (boardSet 0xfe03f80fe07f01fc07d02a80aa02b81fc07f01f5eaa02a80aafff01fc07f7c07f01fc07e03f80fe03f015405501f80fe03f82fc055015407e03f80fe03f) (boardSet 0x201500540140000000000005409502540000000000000000000000000000000000a802a0000000000000012a04a80000000000000) = boardSet 0x1e000000000f8000000007c000000007e000000003f000000001f800000002fc000000007e000000003f := by
  exact bounded_mask 0x81081081080000000000081081081080000000000081081040040000000001001001001000000000001001001001000000000001001000000000000000000000000000000000000000000000000000000000000000000040000000001001001001000000000001001001001000000000001001001001000000000000000000000000000000000000000000000000000000000000000000000001001001001000000000001001001001000000000001001001001000000000000000000002042042042000000000002042042042000000000000000000000000000000040040040040000000000040040040040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040040040040000000000040040040040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040040040040000000000040040040040000000000000000000 0xf5707d1bff36f7780000000000000003b9b3ed6c7b1afd70000000000000000e769799a3e568740000000000000070731bfcb6f729930000000000000001b3c56c711afc3614000000000000000696f9a3bd68401a1000000000000033000cb0032800ca0000000000000000c50031000c30030c0000000000000002f800bd002f5a1d0000000000000016fa35b6896ba1504000000000000000586715f9b5766933000000000000000153955465127004940000000000000a30028800a100284000000000000000270009b00268009a0000000000000000950025000930024c00000000000004768d1ba2466854100000000000000010f9c4366d0b9a4cc00000000000000040654ff943f64d25000000000000000000000000000003b588eb613a580bf0000000000000000df5b37568db592c4000000000000000000000000000000000000000000001889b6126580974b00000000000000005b235688b59225100000000000000000000000000000000000000000000009b0026400970025c000000000000000234008b00224008900000000000000000000000000000000000000000000039124e04737114880000000000000000c83b310e4c0371b000000000000000000000000000000000000000000000124004700114004500000000000000003b000e40037000dc00000000000000000000000000000000000000000000040490f11c3845220000000000000000090ec2039070dc6c00000000000000000000000000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3OwnRaw : bounded (boardSet 0x1fc07f01f80fe03f80fc07f01fc07e03f80fe0a101f407d01000fe03f8083f80fe03f81fc07f01fc0fe03f80fe07f01fc07d03e80fa03f81fc07f01fc0) (boardSet 0x2015005401400000000001e540950254f8000000007c000000007e000000003f00a802a01f800000002fc12a04a807e000000003f) = boardSet 0x0 := by
  exact bounded_mask 0x81c61440c40000000000081c61440c40000000000030820820c00000000001c61440c20c00000000001c61440c20c00000000000810410420000000000061440c20420000000000061440c20420000000000010000000400000000001440c20400400000000001440c20400400000000000000000000000000000040c20400000000000000040c20400000000000000000000000000000000001440c20400400000000001440c20400400000000000000000002071851031000000000002071851031000000000001851030810000000000071851030830000000000071851030830000000000061440c20400000000001851030810800000000001851030810800000000001440c20400000000000051030810010000000000051030810010000000000040c20400000000000001030810000000000000001030810000000000000001440c20400000000000051030810010000000000051030810010000000000061440c2040000000000 0x1e3f1787c1dfdb6d4000000000000000757a9d3e974751a70000000000000001c7cf677399bcd0000000000000000dd6e771b7db63718000000000000000359abd56a7517fbf0000000000000000cf5d6e973b95c4000000000000000647218fc7636c963000000000000000183c1607017fab5540000000000000005d6994ba5526900000000000000002d167b3596c93b9d0000000000000000ad566b157ab4b6580000000000093002980000000011f00000000000000013f9f4f6793b004ec0000000000000004c6612f974b4012d0000000000000001230000000000000000000000000008b4562913894ee740000000000000002110783416092d9600000000000000007d000000000001e8f3793c5e0c763000000000000000073395c8e3712e5700000000000000001b0d76b355a8d36900000000000000cb6532590c74f2740000000000000002f578bb5d2e5208f0000000000000000af572b558ab552a4000000000000051285409f4f1d4e800000000000000012893492452067330000000000000000432150883411650000000000000001e4f0773b1d4984b00000000000000006b351a4d0671f0f4000000000000000174b85b2d164005700000000000000a04f27134980026000000000000000021104803f1f0007c00000000000000006833190c460591700000000000000271309448232612c00000000000000006430170b0547c3d00000000000000000b050241007030140000000000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase3_captured : captured phase3 move3 = gone3 := by
  have he : free phase3 \ move3 = boardSet 0x201500540140000000000005409502540000000000000000000000000000000000a802a0000000000000012a04a80000000000000 := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White, move3] <;> revert p <;> decide +kernel
  rw [captured, he]; exact phase3EnemyRaw

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase3_legal : legalPlacement phase3 move3 := by
  have he : (free phase3 \ move3) ∪ gone3 = boardSet 0x2015005401400000000001e540950254f8000000007c000000007e000000003f00a802a01f800000002fc12a04a807e000000003f := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White, move3, gone3] <;> revert p <;> decide +kernel
  have hu : own phase3 ∪ move3 = boardSet 0x1fc07f01f80fe03f80fc07f01fc07e03f80fe0a101f407d01000fe03f8083f80fe03f81fc07f01fc0fe03f80fe07f01fc07d03e80fa03f81fc07f01fc0 := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White, move3] <;> revert p <;> decide +kernel
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro p hp
    simp [free, own, enemy, phase3, phase3Black, phase3White, move3] at hp ⊢ <;> revert p <;> decide +kernel
  · rw [phase3_captured, he, hu]
    have hz : boardSet 0 = ∅ := by ext p; simp [boardSet]
    rw [← hz]; exact phase3OwnRaw

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase3_continues : captured phase3 move3 = ∅ ∨ (enemy phase3 \ captured phase3 move3).Nonempty := by
  rw [phase3_captured]; right; decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase3_after : afterMove phase3 move3 = phase4 := by
  simp only [afterMove, phase3_captured]
  apply positionByFields
  · ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White, move3, gone3, phase4, phase4Black, phase4White] <;> revert p <;> decide +kernel
  · ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White, move3, gone3, phase4, phase4Black, phase4White] <;> revert p <;> decide +kernel
  · rfl
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase4EnemyRaw : bounded (boardSet 0x1fc07f01f80fe03f80fc07f01fc07e03f80fe0a101f407d01000fe03f8083f80fe03f81fc07f01fc0fe03f80fe07f01fc07d03e80fa03f81fc07f01fc0) (boardSet 0x1e040010004f8000000007c000000003e000000001f00000000078000000000000200080000000000000) = boardSet 0x1fc07f00000fe03f800007f01fc00003f80fe00001f407d00000fe03f8003f80fe03f81fc07f01fc0fe03f80fe07f01fc07d03e80fa03f81fc07f01fc0 := by
  exact bounded_mask 0x30820820c0000000000000000000000000000000000000000000000000000081041042000000000000000000000000000000000000000000000000000001000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1c7cf677399bcd0000000000000000000000000000000000000000000000000000000000000000000000000000000cf5d6e973b95c40000000000000000000000000000000000000000000000000000000000000000000000000000005d6994ba5526900000000000000000000000000000000000000000000000000000000000000000000000000093002980000000011f0000000000000000000000000000000000000000000000000000000000000000000000000000001230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase4OwnRaw : bounded (boardSet 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa0be82fa07f01fc07f0007f01fc04003f80fe02001fc07f01800fe03f82fc17d05f407e03f80fe03f) (boardSet 0x1fc07f00000fe03f800007f01fc00003f80fe01e05f417d04f80fe03f807ff80fe03fbffc07f01fdffe03f80fe7ff01fc07d03e82fa0bf81fc07f01fc0) = boardSet 0x0 := by
  exact bounded_mask 0x1451030810000000000000010830810000000000000010831051000000000041040c20400000000000000420c20400000000000000420c31030000000000c30c3081000000000000001083081000000000000001083083080000000002082081000000000000000042081000000000000000042081001000000000041041000000000000000001041000000000000000001041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001041041000000000000001041041000000000000000000000000000000000042082040000000000000042082040000000000000000000000000000000001082040000000000000001082040000000000000001000000000000000000042040000000000000000042040000000000000000041041040000000000001082040000000000000001082040000000000000001082082 0xe17a7d1e7f3797c80000000000000003bdddee767b1d7eb0000000000000000e873f9dcdd172740000000000000066731bfdf6f779bb0000000000000001b5da6cf61afd76b400000000000000069f4da5d25e7417700000000000002e16fb76572993c90000000000000000c662f1587c3617080000000000000002fd7dbe5e6a177a70000000000000147a3516d96ba15a400000000000000058ec537af576695b000000000000000155aa4a6a1270049400000000000008f4763943a100280000000000009d002750f874d66800990000000000025800964060127930024c00000000000003d5e8f3793c5e1170000000000000000e773395c8e371424000000000000000365b0d76b355a8d30000000000000000000000000000045e2d158a44e24e70000000000000001098441e0d05823640000000000000003440000000000000000000000000018ced763add4bf5f00000000000000005c37dbcdd6e2c5600000000000000001500000000000000000000000000009d4e30d84974b25400000000000000023d1cb55a22510870000000000000000813f00000000000000000000000003a1cce46f37114d80000000000000000cc6532184c0372f000000000000b0002c154fc7d3e1ec000000000004b0012c9447231140043000000000000f4003d1e0e47037000d40000000000000000bc5c552a14ca4000000000000000044211007438450d00000000000000000a04c240f070dc1800000000000000000c05160ac5429 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase4_captured : captured phase4 move4 = gone4 := by
  have he : free phase4 \ move4 = boardSet 0x1e040010004f8000000007c000000003e000000001f00000000078000000000000200080000000000000 := by
    ext p
    simp [free, own, enemy, phase4, phase4Black, phase4White, move4] <;> revert p <;> decide +kernel
  rw [captured, he]; exact phase4EnemyRaw

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase4_legal : legalPlacement phase4 move4 := by
  have he : (free phase4 \ move4) ∪ gone4 = boardSet 0x1fc07f00000fe03f800007f01fc00003f80fe01e05f417d04f80fe03f807ff80fe03fbffc07f01fdffe03f80fe7ff01fc07d03e82fa0bf81fc07f01fc0 := by
    ext p
    simp [free, own, enemy, phase4, phase4Black, phase4White, move4, gone4] <;> revert p <;> decide +kernel
  have hu : own phase4 ∪ move4 = boardSet 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa0be82fa07f01fc07f0007f01fc04003f80fe02001fc07f01800fe03f82fc17d05f407e03f80fe03f := by
    ext p
    simp [free, own, enemy, phase4, phase4Black, phase4White, move4] <;> revert p <;> decide +kernel
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro p hp
    simp [free, own, enemy, phase4, phase4Black, phase4White, move4] at hp ⊢ <;> revert p <;> decide +kernel
  · rw [phase4_captured, he, hu]
    have hz : boardSet 0 = ∅ := by ext p; simp [boardSet]
    rw [← hz]; exact phase4OwnRaw

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase4_continues : captured phase4 move4 = ∅ ∨ (enemy phase4 \ captured phase4 move4).Nonempty := by
  rw [phase4_captured]; right; decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase4_after : afterMove phase4 move4 = phase5 := by
  simp only [afterMove, phase4_captured]
  apply positionByFields
  · ext p
    simp [free, own, enemy, phase4, phase4Black, phase4White, move4, gone4, phase5, phase5Black, phase5White] <;> revert p <;> decide +kernel
  · ext p
    simp [free, own, enemy, phase4, phase4Black, phase4White, move4, gone4, phase5, phase5Black, phase5White] <;> revert p <;> decide +kernel
  · rfl
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase4_plays : plays phase4 move4 :=
  plays_of_full phase4_legal (by decide +kernel) phase4_continues

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase5EnemyRaw : bounded (boardSet 0xfe03f80fe07f01fc07f03f80fe03f81fc07f01f40fa0be82fa07f01fc07f0007f01fc04003f80fe02001fc07f01800fe03f82fc17d05f407e03f80fe03f) (boardSet 0x2a00a8000000000000004a0128040000000000000000000000000000008054015005040000000000140250095000000000000) = boardSet 0x8002000000000000000000000000000000000000000000000000000000010004000000000000000 := by
  exact bounded_mask 0x2071851031000000000002071851031000000000002071851051000000000071851030830000000000071851030830000000000071851031030000000001851030810800000000001851030810800000000001851030830800000000051030810010000000000051030810010000000000051030810010000000001030810000000000000001030810000000000000001030810000000000000051030810010000000000051030810010000000000051030810010000000000000000000081c61440c40000000000081c61440c40000000000030000000000000000001c61440c20c00000000001c61440c20c00000000000800000000000000000061440c20420000000000061440c20420000000000010000000000000000001440c20400400000000001440c20400400000000000810010830000000000040c20400000000000000040c20400000000000000030810831000000000001440c20400400000000001440c2040040000000000103083105 0xf57a7d1e7f36f7780000000000000003b9dbed767b1afd70000000000000000e773799cbd172740000000000000070781bfdf6f729930000000000000001b3d96c761afc361400000000000000069749a3d15e74177000000000000033197cb657296bb50000000000000000c56271187c3576b80000000000000002f97bbd5e6a177a7000000000000016fb75b6d96ba1504000000000000000586c15faf5766933000000000000000153a9546a127004940000000000000a35168943a100284000000000000000271379b4d668009a0000000000000000954a65127930024c0000000000000476391b8d466854100000000000000010f87436190b9a4cc00000000000000040600ff7f3f64d25000000000000000000000000000003b5d8eb753a580bf0000000000000000df6f375b8db592c40000000000000002a400000000000000000000000000188c36130580974b00000000000000005b2d568b359225100000000000000001000000000000000000000000000009b4d2653097371b4000000000000000235188b45224c05f00000000000000007f3f0000000000000000000000000391c4e06f37114880000000000000000c86331184c0371b00000000000060002b154fc552a14c000000000000000124904723114004500000000000000003b1d0e47037000dc0000000000000000b458552a14ca40000000000000000401f0f074384522000000000000000009044200f070dc6c00000000000000000803160ac5429 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase5OwnRaw : bounded (boardSet 0x1fc07f01f80fe03f80fc055015407e03f80fe0bf015405501f80fe03f80fff80fe03fbffc07f01f5faa02a80ae3ff01fc07d02a80aa02a81fc07f01fc0) (boardSet 0x2a00a8000000000000004a812a040000000000000000000000000000008054015005040000000000150254095000000000000) = boardSet 0x0 := by
  exact bounded_mask 0x2042042042000000000002042042042000000000009207209280000000000040040040040000000000040040040040000000000207187209000000000000000000000000000000000000000000000000000007185187200000000000040040040040000000000040040040040000000000185105187000000000000000000000000000000000000000000000000000005103105180000000000040040040040000000000040040040040000000000103083105081081081080000000000081081081080000000000081081040040081083101001001001000000000001001001001000000000001001000000001001083000000000000000000000000000000000000000000000000000040000001081001001001000000000001001001001000000000001001001001000000000000000000000000000000000000000000000000000000000000000000000001001001001000000000001001001001000000000001001001001000000000 0x1e3dd78771dfdb6d400000000000000075759d3d574751a70000000000000001c7e3677399bcd0000000000000000dd647718fdb6371800000000000000035983d5607517fbf0000000000000000cf676e973b95c4000000000000000644018f00634018d00000000000000018300604017f005fc0000000000000005d6e94ba5526900000000000000002d13fb34f6c93b9d0000000000000000ad4c6b12fab4b6580000000000093002994b91486411f00000000000000013f004f4013b004ec0000000000000004c4012f004b4012d000000000000000123913e5f0f77b00000000000000008b4fe293d894ee7400000000000000021131834be092d9600000000000000007d3e5a0cf67335e8cb79325e0c7630000000000000000732f5c8bb712e5700000000000000001b0af6b2b5a8ab55001a0a75329548cb5132540c74f2740000000000000002f528bb492e5208f0000000000000000af432b508ab002ac00a73f1f4f87b5100140004f0013c00000000000000012800490012000480000000000000000430010800422ad540000000fc7d3e1e4a077271d4984b00000000000000006b211a480671f0f4000000000000000174685b190c4002f00000000000000a0002700098002600000000000000002100080001f0007c00000000000000006800190006000180000000000000027280949c232612c0000000000000000648417200547c3d00000000000000000b1a0246407180bc0000000000000 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase5_captured : captured phase5 move5 = gone5 := by
  have he : free phase5 \ move5 = boardSet 0x2a00a8000000000000004a0128040000000000000000000000000000008054015005040000000000140250095000000000000 := by
    ext p
    simp [free, own, enemy, phase5, phase5Black, phase5White, move5] <;> revert p <;> decide +kernel
  rw [captured, he]; exact phase5EnemyRaw

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase5_legal : legalPlacement phase5 move5 := by
  have he : (free phase5 \ move5) ∪ gone5 = boardSet 0x2a00a8000000000000004a812a040000000000000000000000000000008054015005040000000000150254095000000000000 := by
    ext p
    simp [free, own, enemy, phase5, phase5Black, phase5White, move5, gone5] <;> revert p <;> decide +kernel
  have hu : own phase5 ∪ move5 = boardSet 0x1fc07f01f80fe03f80fc055015407e03f80fe0bf015405501f80fe03f80fff80fe03fbffc07f01f5faa02a80ae3ff01fc07d02a80aa02a81fc07f01fc0 := by
    ext p
    simp [free, own, enemy, phase5, phase5Black, phase5White, move5] <;> revert p <;> decide +kernel
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro p hp
    simp [free, own, enemy, phase5, phase5Black, phase5White, move5] at hp ⊢ <;> revert p <;> decide +kernel
  · rw [phase5_captured, he, hu]
    have hz : boardSet 0 = ∅ := by ext p; simp [boardSet]
    rw [← hz]; exact phase5OwnRaw

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase5_continues : captured phase5 move5 = ∅ ∨ (enemy phase5 \ captured phase5 move5).Nonempty := by
  rw [phase5_captured]; right; decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase5_after : afterMove phase5 move5 = phase0 := by
  simp only [afterMove, phase5_captured]
  apply positionByFields
  · ext p
    simp [free, own, enemy, phase5, phase5Black, phase5White, move5, gone5, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  · ext p
    simp [free, own, enemy, phase5, phase5Black, phase5White, move5, gone5, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  · rfl
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase5_plays : plays phase5 move5 :=
  plays_of_full phase5_legal (by decide +kernel) phase5_continues

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group0Eye0 : boardSet 0x3f800000001f400000000ae000000007d000000002a800000001fc0 ⊆ liveStage (enemy phase0) {(⟨7,1⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x1000000000000 = {(⟨7,1⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x207185105100000000000000000000000000000000000000000000000000007185103003000000000000000000000000000000000000000000000000000180100083080000000000000000000000000000000000000000000000000005103081001000000000000000000000000000000000000000000000000000180100000000000000000000000000000000000000000000000000000000005103081001000000000 0x1b0d76b35558d35500000000000000000000000000000000000000000000000000000000000000000000000000000af572b558830020400000000000000000000000000000000000000000000000000000000000000000000000000002f000b8002d204b00000000000000000000000000000000000000000000000000000000000000000000000000000174b85b2d0c4002f00000000000000000000000000000000000000000000000000000000000000000000000000000180005000600018000000000000000000000000000000000000000000000000000000000000000000000000000000b050241007180bc0000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group0Eye1 : boardSet 0x3f800000001f400000000ae000000007d000000002a800000001fc0 ⊆ liveStage (enemy phase0) {(⟨7,4⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x8000000000000000000000000000000000000000000 = {(⟨7,4⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x1440c20400400000000000000000000000000000000000000000000000000040c20400000000000000000000000000000000000000000000000000000001400c00400400000000000000000000000000000000000000000000000000061440c20020000000000000000000000000000000000000000000000000001c01400c00c00000000000000000000000000000000000000000000000000081c6144144000000000 0x1b0d76b355a8ab5500000000000000000000000000000000000000000000000000000000000000000000000000000af572b558ab002ac0000000000000000000000000000000000000000000000000000000000000000000000000000580015c00412ad540000000000000000000000000000000000000000000000000000000000000000000000000000174b85b2d20c008100000000000000000000000000000000000000000000000000000000000000000000000000000bc002e000b4002c000000000000000000000000000000000000000000000000000000000000000000000000000000b050241031030bc0000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group0Eye2 : boardSet 0x3f800000001f400000000ae000000007d000000002a800000001fc0 ⊆ liveStage (enemy phase0) {(⟨9,1⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x4000000000000 = {(⟨9,1⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x185105105180000000000000000000000000000000000000000000000000005103103005000000000000000000000000000000000000000000000000000100080083100000000000000000000000000000000000000000000000000003081001005000000000000000000000000000000000000000000000000000100000000100000000000000000000000000000000000000000000000000003081001083000000000 0x1b0d75735558d55500000000000000000000000000000000000000000000000000000000000000000000000000000af5721558830020400000000000000000000000000000000000000000000000000000000000000000000000000002f000b8002d20d040000000000000000000000000000000000000000000000000000000000000000000000000000174b85b190c4002f00000000000000000000000000000000000000000000000000000000000000000000000000000180019000640003000000000000000000000000000000000000000000000000000000000000000000000000000000b0502464310401c0000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group0Eye3 : boardSet 0x3f800000001f400000000ae000000007d000000002a800000001fc0 ⊆ liveStage (enemy phase0) {(⟨9,3⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x1000000000000000000000000000000000 = {(⟨9,3⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x103081083100000000000000000000000000000000000000000000000000003081001003000000000000000000000000000000000000000000000000000100000001080000000000000000000000000000000000000000000000000003081001003000000000000000000000000000000000000000000000000000100080080100000000000000000000000000000000000000000000000000005103103105000000000 0x1b0d76b2b558d55500000000000000000000000000000000000000000000000000000000000000000000000000000af572b508830020400000000000000000000000000000000000000000000000000000000000000000000000000002f00108004220d040000000000000000000000000000000000000000000000000000000000000000000000000000174b85b4220c008100000000000000000000000000000000000000000000000000000000000000000000000000000bc002e000b4002c000000000000000000000000000000000000000000000000000000000000000000000000000000b050cc1031040bc0000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group0Eye4 : boardSet 0x3f800000001f400000000ae000000007d000000002a800000001fc0 ⊆ liveStage (enemy phase0) {(⟨11,1⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x10000000000000 = {(⟨11,1⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x105105187200000000000000000000000000000000000000000000000000003103105007000000000000000000000000000000000000000000000000000080080105180000000000000000000000000000000000000000000000000001001083007000000000000000000000000000000000000000000000000000000000100180000000000000000000000000000000000000000000000000001001083105000000000 0x160d7572b558d5550000000000000000000000000000000000000000000000000000000000000000000000000000087572155c830020400000000000000000000000000000000000000000000000000000000000000000000000000002f000b8002d20d04000000000000000000000000000000000000000000000000000000000000000000000000000017468332e16c002f0000000000000000000000000000000000000000000000000000000000000000000000000000068001a000100003000000000000000000000000000000000000000000000000000000000000000000000000000000b1a0cc14090401c0000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group0Eye5 : boardSet 0x3f800000001f400000000ae000000007d000000002a800000001fc0 ⊆ liveStage (enemy phase0) {(⟨11,3⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x4000000000000000000000000000000000 = {(⟨11,3⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x81083105180000000000000000000000000000000000000000000000000001001083007000000000000000000000000000000000000000000000000000000000105180000000000000000000000000000000000000000000000000001001083007000000000000000000000000000000000000000000000000000080080100200000000000000000000000000000000000000000000000000003103105187000000000 0x1b0af572b558d56a00000000000000000000000000000000000000000000000000000000000000000000000000000af432155cad002040000000000000000000000000000000000000000000000000000000000000000000000000000430010c002d20d0400000000000000000000000000000000000000000000000000000000000000000000000000001750c852e16c008100000000000000000000000000000000000000000000000000000000000000000000000000000bc002e000b400030000000000000000000000000000000000000000000000000000000000000000000000000000035050cc14310401c0000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group0Guard (m : BoardSet) (hc : m.card ≤ phase0.allowance) :
    Disjoint (boardSet 0x3f800000001f400000000ae000000007d000000002a800000001fc0) (captured phase0 m) := by
  apply guard_disjoint_bounded (W := boardSet 0x8000000005000000000000000000015000000000000) (n := 63) (by decide)
  · intro p hp
    simp [free, own, enemy, phase0, phase0Black, phase0White] at hp ⊢ <;> revert p <;> decide +kernel
  · have hh : (boardSet 0x8000000005000000000000000000015000000000000).card = 6 := by decide +kernel
    rw [hh]; change m.card ≤ 5 at hc; omega
  · intro r hr
    have hh : r = (⟨7,1⟩ : BoardPoint) ∨ r = (⟨7,4⟩ : BoardPoint) ∨ r = (⟨9,1⟩ : BoardPoint) ∨ r = (⟨9,3⟩ : BoardPoint) ∨ r = (⟨11,1⟩ : BoardPoint) ∨ r = (⟨11,3⟩ : BoardPoint) := by
      simp only [mem_boardSet] at hr; revert r; decide +kernel
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
    · exact phase0Group0Eye0
    · exact phase0Group0Eye1
    · exact phase0Group0Eye2
    · exact phase0Group0Eye3
    · exact phase0Group0Eye4
    · exact phase0Group0Eye5

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group1Eye0 : boardSet 0xfe000000007f000000002a800000001fc00000000aa000000007f00000 ⊆ liveStage (enemy phase0) {(⟨21,1⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x4000000000000000 = {(⟨21,1⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x207185105100000000000000000000000000000000000000000000000000007185103103000000000000000000000000000000000000000000000000000180100080080000000000000000000000000000000000000000000000000005103081001000000000000000000000000000000000000000000000000000180100000000000000000000000000000000000000000000000000000000005103081001000000000000000000000000000000 0x73395c8e35d3857000000000000000000000000000000000000000000000000000000000000000000000000000002f578bb5d245708f00000000000000000000000000000000000000000000000000000000000000000000000000000d80035000d00033000000000000000000000000000000000000000000000000000000000000000000000000000006b351a4d0671f0f400000000000000000000000000000000000000000000000000000000000000000000000000000d00030001f0007c000000000000000000000000000000000000000000000000000000000000000000000000000006430170b0547c3d000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group1Eye1 : boardSet 0xfe000000007f000000002a800000001fc00000000aa000000007f00000 ⊆ liveStage (enemy phase0) {(⟨21,3⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x1000000000000000000000000000000000000 = {(⟨21,3⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x185103081080000000000000000000000000000000000000000000000000005103081001000000000000000000000000000000000000000000000000000180100000000000000000000000000000000000000000000000000000000005103081001000000000000000000000000000000000000000000000000000180100080080000000000000000000000000000000000000000000000000007185103103000000000000000000000000000000 0x73395c8e3712e57000000000000000000000000000000000000000000000000000000000000000000000000000002f578bb5d2e5208f00000000000000000000000000000000000000000000000000000000000000000000000000000d80035001200048000000000000000000000000000000000000000000000000000000000000000000000000000006b351a4d0674823c000000000000000000000000000000000000000000000000000000000000000000000000000036000d40034000cc000000000000000000000000000000000000000000000000000000000000000000000000000006430170b0fc283d000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group1Eye2 : boardSet 0xfe000000007f000000002a800000001fc00000000aa000000007f00000 ⊆ liveStage (enemy phase0) {(⟨23,1⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x10000000000000000 = {(⟨23,1⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x185105105180000000000000000000000000000000000000000000000000005103103105000000000000000000000000000000000000000000000000000100080080100000000000000000000000000000000000000000000000000003081001083000000000000000000000000000000000000000000000000000100000000100000000000000000000000000000000000000000000000000003081001083000000000000000000000000000000 0x7339578e35d2e57000000000000000000000000000000000000000000000000000000000000000000000000000002f578935d245748f00000000000000000000000000000000000000000000000000000000000000000000000000000d80035000d00033000000000000000000000000000000000000000000000000000000000000000000000000000006b351a4803f3419c00000000000000000000000000000000000000000000000000000000000000000000000000000d0008000200002800000000000000000000000000000000000000000000000000000000000000000000000000000643017200fc2c15000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group1Eye3 : boardSet 0xfe000000007f000000002a800000001fc00000000aa000000007f00000 ⊆ liveStage (enemy phase0) {(⟨23,3⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x4000000000000000000000000000000000000 = {(⟨23,3⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x103081083100000000000000000000000000000000000000000000000000003081001083000000000000000000000000000000000000000000000000000100000000100000000000000000000000000000000000000000000000000003081001083000000000000000000000000000000000000000000000000000100080080100000000000000000000000000000000000000000000000000005103103105000000000000000000000000000000 0x73395c8bb5d2e57000000000000000000000000000000000000000000000000000000000000000000000000000002f578bb4924574b900000000000000000000000000000000000000000000000000000000000000000000000000000d80049001240033000000000000000000000000000000000000000000000000000000000000000000000000000006b351a524913419c000000000000000000000000000000000000000000000000000000000000000000000000000036000d40034000cc000000000000000000000000000000000000000000000000000000000000000000000000000006430410b0fc2c3d000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group1Eye4 : boardSet 0xfe000000007f000000002a800000001fc00000000aa000000007f00000 ⊆ liveStage (enemy phase0) {(⟨25,1⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x40000000000000000 = {(⟨25,1⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x105105187200000000000000000000000000000000000000000000000000003103105187000000000000000000000000000000000000000000000000000080080100180000000000000000000000000000000000000000000000000001001083105000000000000000000000000000000000000000000000000000000000100180000000000000000000000000000000000000000000000000001001083105000000000000000000000000000000 0x5f39578bb5d2e570000000000000000000000000000000000000000000000000000000000000000000000000000025578935e245748f00000000000000000000000000000000000000000000000000000000000000000000000000000d80035000d00033000000000000000000000000000000000000000000000000000000000000000000000000000006b21104d4693419c00000000000000000000000000000000000000000000000000000000000000000000000000002100084000b00028000000000000000000000000000000000000000000000000000000000000000000000000000006484410c05c2c15000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group1Eye5 : boardSet 0xfe000000007f000000002a800000001fc00000000aa000000007f00000 ⊆ liveStage (enemy phase0) {(⟨25,3⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x10000000000000000000000000000000000000 = {(⟨25,3⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x81083105180000000000000000000000000000000000000000000000000001001083105000000000000000000000000000000000000000000000000000000000100180000000000000000000000000000000000000000000000000001001083105000000000000000000000000000000000000000000000000000080080100180000000000000000000000000000000000000000000000000003103105187000000000000000000000000000000 0x732f578bb5d2e57000000000000000000000000000000000000000000000000000000000000000000000000000002f528935e2ed74b90000000000000000000000000000000000000000000000000000000000000000000000000000128004a000d00033000000000000000000000000000000000000000000000000000000000000000000000000000006b4a24cd4693419c000000000000000000000000000000000000000000000000000000000000000000000000000036000d40034000cc000000000000000000000000000000000000000000000000000000000000000000000000000010c30410c0fc2c3d000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group1Guard (m : BoardSet) (hc : m.card ≤ phase0.allowance) :
    Disjoint (boardSet 0xfe000000007f000000002a800000001fc00000000aa000000007f00000) (captured phase0 m) := by
  apply guard_disjoint_bounded (W := boardSet 0x15000000000000000000054000000000000000) (n := 63) (by decide)
  · intro p hp
    simp [free, own, enemy, phase0, phase0Black, phase0White] at hp ⊢ <;> revert p <;> decide +kernel
  · have hh : (boardSet 0x15000000000000000000054000000000000000).card = 6 := by decide +kernel
    rw [hh]; change m.card ≤ 5 at hc; omega
  · intro r hr
    have hh : r = (⟨21,1⟩ : BoardPoint) ∨ r = (⟨21,3⟩ : BoardPoint) ∨ r = (⟨23,1⟩ : BoardPoint) ∨ r = (⟨23,3⟩ : BoardPoint) ∨ r = (⟨25,1⟩ : BoardPoint) ∨ r = (⟨25,3⟩ : BoardPoint) := by
      simp only [mem_boardSet] at hr; revert r; decide +kernel
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
    · exact phase0Group1Eye0
    · exact phase0Group1Eye1
    · exact phase0Group1Eye2
    · exact phase0Group1Eye3
    · exact phase0Group1Eye4
    · exact phase0Group1Eye5

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group2Eye0 : boardSet 0x3f800000001fc00000000aa000000007f000000002a800000001fc00000000 ⊆ liveStage (enemy phase0) {(⟨35,1⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x10000000000000000000 = {(⟨35,1⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x207185105100000000000000000000000000000000000000000000000000007185103103000000000000000000000000000000000000000000000000000180100080080000000000000000000000000000000000000000000000000005103081001000000000000000000000000000000000000000000000000000180100000000000000000000000000000000000000000000000000000000005103081001000000000000000000000000000000000000000000000000000 0x1e8f3793c590ef6300000000000000000000000000000000000000000000000000000000000000000000000000000cb65325909f6327400000000000000000000000000000000000000000000000000000000000000000000000000003d000f0003b000e800000000000000000000000000000000000000000000000000000000000000000000000000001e4f0773b1d4984b0000000000000000000000000000000000000000000000000000000000000000000000000000050001300098002600000000000000000000000000000000000000000000000000000000000000000000000000000271309448232612c0000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group2Eye1 : boardSet 0x3f800000001fc00000000aa000000007f000000002a800000001fc00000000 ⊆ liveStage (enemy phase0) {(⟨35,3⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x4000000000000000000000000000000000000000 = {(⟨35,3⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x185103081080000000000000000000000000000000000000000000000000005103081001000000000000000000000000000000000000000000000000000180100000000000000000000000000000000000000000000000000000000005103081001000000000000000000000000000000000000000000000000000180100080080000000000000000000000000000000000000000000000000007185103103000000000000000000000000000000000000000000000000000 0x1e8f3793c5e0c76300000000000000000000000000000000000000000000000000000000000000000000000000000cb6532590c74f27400000000000000000000000000000000000000000000000000000000000000000000000000003d000f0004f0013c00000000000000000000000000000000000000000000000000000000000000000000000000001e4f0773b1d53c9d00000000000000000000000000000000000000000000000000000000000000000000000000000f4003c000ec003a000000000000000000000000000000000000000000000000000000000000000000000000000002713094484d1112c0000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group2Eye2 : boardSet 0x3f800000001fc00000000aa000000007f000000002a800000001fc00000000 ⊆ liveStage (enemy phase0) {(⟨37,1⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x40000000000000000000 = {(⟨37,1⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x185105105180000000000000000000000000000000000000000000000000005103103105000000000000000000000000000000000000000000000000000100080080100000000000000000000000000000000000000000000000000003081001083000000000000000000000000000000000000000000000000000100000000100000000000000000000000000000000000000000000000000003081001083000000000000000000000000000000000000000000000000000 0x1e8f3653c590c76300000000000000000000000000000000000000000000000000000000000000000000000000000cb65285909f6427400000000000000000000000000000000000000000000000000000000000000000000000000003d000f0003b000e800000000000000000000000000000000000000000000000000000000000000000000000000001e4f07727134ec75000000000000000000000000000000000000000000000000000000000000000000000000000005000270009c00110000000000000000000000000000000000000000000000000000000000000000000000000000027130949c4d1208c0000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group2Eye3 : boardSet 0x3f800000001fc00000000aa000000007f000000002a800000001fc00000000 ⊆ liveStage (enemy phase0) {(⟨37,3⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x10000000000000000000000000000000000000000 = {(⟨37,3⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x103081083100000000000000000000000000000000000000000000000000003081001083000000000000000000000000000000000000000000000000000100000000100000000000000000000000000000000000000000000000000003081001083000000000000000000000000000000000000000000000000000100080080100000000000000000000000000000000000000000000000000005103103105000000000000000000000000000000000000000000000000000 0x1e8f37932590c76300000000000000000000000000000000000000000000000000000000000000000000000000000cb65325409f6431c00000000000000000000000000000000000000000000000000000000000000000000000000003d001400050000e800000000000000000000000000000000000000000000000000000000000000000000000000001e4f0775027cec7500000000000000000000000000000000000000000000000000000000000000000000000000000f4003c000ec003a00000000000000000000000000000000000000000000000000000000000000000000000000000271313c484d1212c0000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group2Eye4 : boardSet 0x3f800000001fc00000000aa000000007f000000002a800000001fc00000000 ⊆ liveStage (enemy phase0) {(⟨39,1⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x100000000000000000000 = {(⟨39,1⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x105105187200000000000000000000000000000000000000000000000000003103105187000000000000000000000000000000000000000000000000000080080100180000000000000000000000000000000000000000000000000001001083105000000000000000000000000000000000000000000000000000000000100180000000000000000000000000000000000000000000000000001001083105000000000000000000000000000000000000000000000000000 0x198f36532590c76300000000000000000000000000000000000000000000000000000000000000000000000000000a365285949f6427400000000000000000000000000000000000000000000000000000000000000000000000000003d000f0003b000e800000000000000000000000000000000000000000000000000000000000000000000000000001e4a04f3c1dcec7500000000000000000000000000000000000000000000000000000000000000000000000000000a0002800048001100000000000000000000000000000000000000000000000000000000000000000000000000000272813c4c251208c0000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group2Eye5 : boardSet 0x3f800000001fc00000000aa000000007f000000002a800000001fc00000000 ⊆ liveStage (enemy phase0) {(⟨39,3⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x40000000000000000000000000000000000000000 = {(⟨39,3⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x81083105180000000000000000000000000000000000000000000000000001001083105000000000000000000000000000000000000000000000000000000000100180000000000000000000000000000000000000000000000000001001083105000000000000000000000000000000000000000000000000000080080100180000000000000000000000000000000000000000000000000003103105187000000000000000000000000000000000000000000000000000 0x1e8cb6532590c76300000000000000000000000000000000000000000000000000000000000000000000000000000cb5128594c96431c00000000000000000000000000000000000000000000000000000000000000000000000000005100144003b000e800000000000000000000000000000000000000000000000000000000000000000000000000001e544a13c1dcec7500000000000000000000000000000000000000000000000000000000000000000000000000000f4003c000ec003a00000000000000000000000000000000000000000000000000000000000000000000000000000511313c4c4d1212c0000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group2Guard (m : BoardSet) (hc : m.card ≤ phase0.allowance) :
    Disjoint (boardSet 0x3f800000001fc00000000aa000000007f000000002a800000001fc00000000) (captured phase0 m) := by
  apply guard_disjoint_bounded (W := boardSet 0x54000000000000000000150000000000000000000) (n := 63) (by decide)
  · intro p hp
    simp [free, own, enemy, phase0, phase0Black, phase0White] at hp ⊢ <;> revert p <;> decide +kernel
  · have hh : (boardSet 0x54000000000000000000150000000000000000000).card = 6 := by decide +kernel
    rw [hh]; change m.card ≤ 5 at hc; omega
  · intro r hr
    have hh : r = (⟨35,1⟩ : BoardPoint) ∨ r = (⟨35,3⟩ : BoardPoint) ∨ r = (⟨37,1⟩ : BoardPoint) ∨ r = (⟨37,3⟩ : BoardPoint) ∨ r = (⟨39,1⟩ : BoardPoint) ∨ r = (⟨39,3⟩ : BoardPoint) := by
      simp only [mem_boardSet] at hr; revert r; decide +kernel
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
    · exact phase0Group2Eye0
    · exact phase0Group2Eye1
    · exact phase0Group2Eye2
    · exact phase0Group2Eye3
    · exact phase0Group2Eye4
    · exact phase0Group2Eye5

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group3Eye0 : boardSet 0x7f000000003f8000000015400000000fe0000000055000000003f80000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase0) {(⟨14,7⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x2000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨14,7⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x81c61441440000000000000000000000000000000000000000000000000001c61440c40c00000000000000000000000000000000000000000000000000060040020020000000000000000000000000000000000000000000000000001440c20400400000000000000000000000000000000000000000000000000060040000000000000000000000000000000000000000000000000000000001440c2040040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x757a9d3e96a7a1a70000000000000000000000000000000000000000000000000000000000000000000000000000359abd56a701a7bf000000000000000000000000000000000000000000000000000000000000000000000000000015b005640157005540000000000000000000000000000000000000000000000000000000000000000000000000000ad566b157ab4b65800000000000000000000000000000000000000000000000000000000000000000000000000004240107004b4012d00000000000000000000000000000000000000000000000000000000000000000000000000002110783416092d960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group3Eye1 : boardSet 0x7f000000003f8000000015400000000fe0000000055000000003f80000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase0) {(⟨14,9⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨14,9⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x61440c20420000000000000000000000000000000000000000000000000001440c20400400000000000000000000000000000000000000000000000000060040000000000000000000000000000000000000000000000000000000001440c20400400000000000000000000000000000000000000000000000000060040020020000000000000000000000000000000000000000000000000001c61440c40c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x757a9d3e974751a70000000000000000000000000000000000000000000000000000000000000000000000000000359abd56a7517fbf000000000000000000000000000000000000000000000000000000000000000000000000000015b00564017f005fc0000000000000000000000000000000000000000000000000000000000000000000000000000ad566b157ab5fefc000000000000000000000000000000000000000000000000000000000000000000000000000056c01590055c0155000000000000000000000000000000000000000000000000000000000000000000000000000021107834165d03960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group3Eye2 : boardSet 0x7f000000003f8000000015400000000fe0000000055000000003f80000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase0) {(⟨16,7⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x8000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨16,7⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x61441441460000000000000000000000000000000000000000000000000001440c40c41400000000000000000000000000000000000000000000000000040020020040000000000000000000000000000000000000000000000000000c20400420c00000000000000000000000000000000000000000000000000040000000040000000000000000000000000000000000000000000000000000c20400420c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x757a9abe96a751a70000000000000000000000000000000000000000000000000000000000000000000000000000359abc16a701a9bf000000000000000000000000000000000000000000000000000000000000000000000000000015b005640157005540000000000000000000000000000000000000000000000000000000000000000000000000000ad566b12f9755eac0000000000000000000000000000000000000000000000000000000000000000000000000000424012f004bc0103000000000000000000000000000000000000000000000000000000000000000000000000000021107834be5d05820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group3Eye3 : boardSet 0x7f000000003f8000000015400000000fe0000000055000000003f80000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase0) {(⟨16,9⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨16,9⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x40c20420c40000000000000000000000000000000000000000000000000000c20400420c00000000000000000000000000000000000000000000000000040000000040000000000000000000000000000000000000000000000000000c20400420c00000000000000000000000000000000000000000000000000040020020040000000000000000000000000000000000000000000000000001440c40c4140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x757a9d3d56a751a70000000000000000000000000000000000000000000000000000000000000000000000000000359abd560701a9d4000000000000000000000000000000000000000000000000000000000000000000000000000015b006040181005540000000000000000000000000000000000000000000000000000000000000000000000000000ad566b181c055eac000000000000000000000000000000000000000000000000000000000000000000000000000056c01590055c0155000000000000000000000000000000000000000000000000000000000000000000000000000021107984165d05960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group3Eye4 : boardSet 0x7f000000003f8000000015400000000fe0000000055000000003f80000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase0) {(⟨18,7⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x20000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨18,7⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x41441461c80000000000000000000000000000000000000000000000000000c40c41461c00000000000000000000000000000000000000000000000000020020040060000000000000000000000000000000000000000000000000000400420c41400000000000000000000000000000000000000000000000000000000040060000000000000000000000000000000000000000000000000000400420c4140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x6b7a9abd56a751a70000000000000000000000000000000000000000000000000000000000000000000000000000309abc16af01a9bf000000000000000000000000000000000000000000000000000000000000000000000000000015b005640157005540000000000000000000000000000000000000000000000000000000000000000000000000000ad4c66159ac55eac00000000000000000000000000000000000000000000000000000000000000000000000000004c401310041401030000000000000000000000000000000000000000000000000000000000000000000000000000211319841e0d05820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group3Eye5 : boardSet 0x7f000000003f8000000015400000000fe0000000055000000003f80000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase0) {(⟨18,9⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨18,9⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x20420c41460000000000000000000000000000000000000000000000000000400420c41400000000000000000000000000000000000000000000000000000000040060000000000000000000000000000000000000000000000000000400420c41400000000000000000000000000000000000000000000000000020020040060000000000000000000000000000000000000000000000000000c40c41461c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x75759abd56a751a7000000000000000000000000000000000000000000000000000000000000000000000000000035983c16af55a9d400000000000000000000000000000000000000000000000000000000000000000000000000001830060c0157005540000000000000000000000000000000000000000000000000000000000000000000000000000ad60f0559ac55eac000000000000000000000000000000000000000000000000000000000000000000000000000056c01590055c01550000000000000000000000000000000000000000000000000000000000000000000000000000265079841e5d05960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group3Guard (m : BoardSet) (hc : m.card ≤ phase0.allowance) :
    Disjoint (boardSet 0x7f000000003f8000000015400000000fe0000000055000000003f80000000000000000000000000000000000000000000000000000000000000000) (captured phase0 m) := by
  apply guard_disjoint_bounded (W := boardSet 0xa80000000000000000002a000000000000000000000000000000000000000000000000000000000000000000000000000) (n := 63) (by decide)
  · intro p hp
    simp [free, own, enemy, phase0, phase0Black, phase0White] at hp ⊢ <;> revert p <;> decide +kernel
  · have hh : (boardSet 0xa80000000000000000002a000000000000000000000000000000000000000000000000000000000000000000000000000).card = 6 := by decide +kernel
    rw [hh]; change m.card ≤ 5 at hc; omega
  · intro r hr
    have hh : r = (⟨14,7⟩ : BoardPoint) ∨ r = (⟨14,9⟩ : BoardPoint) ∨ r = (⟨16,7⟩ : BoardPoint) ∨ r = (⟨16,9⟩ : BoardPoint) ∨ r = (⟨18,7⟩ : BoardPoint) ∨ r = (⟨18,9⟩ : BoardPoint) := by
      simp only [mem_boardSet] at hr; revert r; decide +kernel
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
    · exact phase0Group3Eye0
    · exact phase0Group3Eye1
    · exact phase0Group3Eye2
    · exact phase0Group3Eye3
    · exact phase0Group3Eye4
    · exact phase0Group3Eye5

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group4Eye0 : boardSet 0x1fc00000000fe0000000055000000003f8000000015400000000fe00000000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase0) {(⟨28,7⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨28,7⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x81c61441440000000000000000000000000000000000000000000000000001c61440c40c00000000000000000000000000000000000000000000000000060040020020000000000000000000000000000000000000000000000000001440c20400400000000000000000000000000000000000000000000000000060040000000000000000000000000000000000000000000000000000000001440c2040040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1e3f1787c1b7ef6d40000000000000000000000000000000000000000000000000000000000000000000000000000dd6e771b7c76d71800000000000000000000000000000000000000000000000000000000000000000000000000005a4016700594016300000000000000000000000000000000000000000000000000000000000000000000000000002d167b3596c93b9d000000000000000000000000000000000000000000000000000000000000000000000000000011700454013b004ec00000000000000000000000000000000000000000000000000000000000000000000000000008b4562913894ee7400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group4Eye1 : boardSet 0x1fc00000000fe0000000055000000003f8000000015400000000fe00000000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase0) {(⟨28,9⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨28,9⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x61440c20420000000000000000000000000000000000000000000000000001440c20400400000000000000000000000000000000000000000000000000060040000000000000000000000000000000000000000000000000000000001440c20400400000000000000000000000000000000000000000000000000060040020020000000000000000000000000000000000000000000000000001c61440c40c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1e3f1787c1dfdb6d40000000000000000000000000000000000000000000000000000000000000000000000000000dd6e771b7db6371800000000000000000000000000000000000000000000000000000000000000000000000000005a4016700634018d00000000000000000000000000000000000000000000000000000000000000000000000000002d167b3596c98dc600000000000000000000000000000000000000000000000000000000000000000000000000001690059c01650058c00000000000000000000000000000000000000000000000000000000000000000000000000008b45629139e4467400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group4Eye2 : boardSet 0x1fc00000000fe0000000055000000003f8000000015400000000fe00000000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase0) {(⟨30,7⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨30,7⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x61441441460000000000000000000000000000000000000000000000000001440c40c41400000000000000000000000000000000000000000000000000040020020040000000000000000000000000000000000000000000000000000c20400420c00000000000000000000000000000000000000000000000000040000000040000000000000000000000000000000000000000000000000000c20400420c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1e3f16e7c1b7db6d40000000000000000000000000000000000000000000000000000000000000000000000000000dd6e721b7c76df1800000000000000000000000000000000000000000000000000000000000000000000000000005a4016700594016300000000000000000000000000000000000000000000000000000000000000000000000000002d167b34f67965b20000000000000000000000000000000000000000000000000000000000000000000000000000117004f4013d0044400000000000000000000000000000000000000000000000000000000000000000000000000008b456293d9e44e2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group4Eye3 : boardSet 0x1fc00000000fe0000000055000000003f8000000015400000000fe00000000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase0) {(⟨30,9⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨30,9⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x40c20420c40000000000000000000000000000000000000000000000000000c20400420c00000000000000000000000000000000000000000000000000040000000040000000000000000000000000000000000000000000000000000c20400420c00000000000000000000000000000000000000000000000000040020020040000000000000000000000000000000000000000000000000001440c40c4140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1e3f178771b7db6d40000000000000000000000000000000000000000000000000000000000000000000000000000dd6e7718fc76df6c00000000000000000000000000000000000000000000000000000000000000000000000000005a4018f0063c016300000000000000000000000000000000000000000000000000000000000000000000000000002d167b363f1d65b200000000000000000000000000000000000000000000000000000000000000000000000000001690059c01650058c00000000000000000000000000000000000000000000000000000000000000000000000000008b4567d139e44e7400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group4Eye4 : boardSet 0x1fc00000000fe0000000055000000003f8000000015400000000fe00000000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase0) {(⟨32,7⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨32,7⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x41441461c80000000000000000000000000000000000000000000000000000c40c41461c00000000000000000000000000000000000000000000000000020020040060000000000000000000000000000000000000000000000000000400420c41400000000000000000000000000000000000000000000000000000000040060000000000000000000000000000000000000000000000000000400420c4140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1bbf16e771b7db6d40000000000000000000000000000000000000000000000000000000000000000000000000000c96e721b9c76df1800000000000000000000000000000000000000000000000000000000000000000000000000005a4016700594016300000000000000000000000000000000000000000000000000000000000000000000000000002d13f9f59ecd65b2000000000000000000000000000000000000000000000000000000000000000000000000000013f004fc01130044400000000000000000000000000000000000000000000000000000000000000000000000000008b4fe7d158a44e2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group4Eye5 : boardSet 0x1fc00000000fe0000000055000000003f8000000015400000000fe00000000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase0) {(⟨32,9⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨32,9⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x20420c41460000000000000000000000000000000000000000000000000000400420c41400000000000000000000000000000000000000000000000000000000040060000000000000000000000000000000000000000000000000000400420c41400000000000000000000000000000000000000000000000000020020040060000000000000000000000000000000000000000000000000000c40c41461c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1e3dd6e771b7db6d40000000000000000000000000000000000000000000000000000000000000000000000000000dd64721b9dc6df6c0000000000000000000000000000000000000000000000000000000000000000000000000000644019100594016300000000000000000000000000000000000000000000000000000000000000000000000000002d191c859ecd65b200000000000000000000000000000000000000000000000000000000000000000000000000001690059c01650058c0000000000000000000000000000000000000000000000000000000000000000000000000000a04567d159e44e7400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0Group4Guard (m : BoardSet) (hc : m.card ≤ phase0.allowance) :
    Disjoint (boardSet 0x1fc00000000fe0000000055000000003f8000000015400000000fe00000000000000000000000000000000000000000000000000000000000000000000) (captured phase0 m) := by
  apply guard_disjoint_bounded (W := boardSet 0x2a0000000000000000000a8000000000000000000000000000000000000000000000000000000000000000000000000000000) (n := 63) (by decide)
  · intro p hp
    simp [free, own, enemy, phase0, phase0Black, phase0White] at hp ⊢ <;> revert p <;> decide +kernel
  · have hh : (boardSet 0x2a0000000000000000000a8000000000000000000000000000000000000000000000000000000000000000000000000000000).card = 6 := by decide +kernel
    rw [hh]; change m.card ≤ 5 at hc; omega
  · intro r hr
    have hh : r = (⟨28,7⟩ : BoardPoint) ∨ r = (⟨28,9⟩ : BoardPoint) ∨ r = (⟨30,7⟩ : BoardPoint) ∨ r = (⟨30,9⟩ : BoardPoint) ∨ r = (⟨32,7⟩ : BoardPoint) ∨ r = (⟨32,9⟩ : BoardPoint) := by
      simp only [mem_boardSet] at hr; revert r; decide +kernel
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
    · exact phase0Group4Eye0
    · exact phase0Group4Eye1
    · exact phase0Group4Eye2
    · exact phase0Group4Eye3
    · exact phase0Group4Eye4
    · exact phase0Group4Eye5

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def phase0Trap (z : BoardPoint) : Nat :=
  if pointIndex z = 48 then 0x20000000001000000000000 else
  if pointIndex z = 55 then 0x1fc00000000fe000000007f000000003f800000001fc00000000fe000 else
  if pointIndex z = 69 then 0x7f000000003f800000001fc00000000fe000000007f000000003f8000000 else
  if pointIndex z = 308 then 0x3f800000001fc00000000fe000000007f000000003f800000001fc000000000000000000000000000000000000000000000000000000000000000000 else
  if pointIndex z = 322 then 0xfe000000007f000000003f800000001fc00000000fe000000007f0000000000000000000000000000000000000000000000000000000000000000000000 else
  (1 : Nat) <<< pointIndex z

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def phase0TrapPointOK (z p : BoardPoint) : Bool := decide (∀ i : Fin 4, adjacent p (neighbor p i) → marked (phase0Trap z) (neighbor p i) ∨ marked 0x1fc07f00000fe03f8000055015400003f80fe000015405500000fe03f8003f80fe03f81fc07f01f40aa02a80ae07f01fc07d02a80aa02a81fc07f01fc0 (neighbor p i))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def phase0TrapOK (z : BoardPoint) : Bool := decide (∀ p : BoardPoint, marked (phase0Trap z) p → phase0TrapPointOK z p = true)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase0TrapBoundary : ∀ z : BoardPoint, marked 0x2a00a8000000000000004a812a040000000000000000000000000000008054015005040000000000150254095000000000000 z → ¬ marked 0x40000000000000000000000000000000000000000040000000000000000000000000000000 z →
    ∀ p : BoardPoint, marked (phase0Trap z) p → ∀ i : Fin 4, adjacent p (neighbor p i) → marked (phase0Trap z) (neighbor p i) ∨ marked 0x1fc07f00000fe03f8000055015400003f80fe000015405500000fe03f8003f80fe03f81fc07f01f40aa02a80ae07f01fc07d02a80aa02a81fc07f01fc0 (neighbor p i) := by
  have raw : ∀ z : BoardPoint, marked 0x2a00a8000000000000004a812a040000000000000000000000000000008054015005040000000000150254095000000000000 z → ¬ marked 0x40000000000000000000000000000000000000000040000000000000000000000000000000 z → phase0TrapOK z = true := by decide +kernel
  intro z hz hzbad p hp
  have good : ∀ p : BoardPoint, marked (phase0Trap z) p → phase0TrapPointOK z p = true := of_decide_eq_true (raw z hz hzbad)
  exact of_decide_eq_true (good p hp)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase0_plays : plays phase0 move0 := by
  refine ⟨phase0_legal, ?_, phase0_continues⟩
  intro m hlegal
  apply Finset.card_le_card
  apply legal_subset_of_traps (safeStones := boardSet 0x1fc07f00000fe03f8000055015400003f80fe000015405500000fe03f8003f80fe03f81fc07f01f40aa02a80ae07f01fc07d02a80aa02a81fc07f01fc0) (s := phase0) (allowed := move0)
  · apply Finset.disjoint_left.mpr; intro p hp
    simp [free, own, enemy, phase0, phase0Black, phase0White] at hp ⊢ <;> revert p <;> decide +kernel
  · intro p hp
    simp [free, own, enemy, phase0, phase0Black, phase0White] at hp ⊢ <;> revert p <;> decide +kernel
  · intro m _ hsize
    apply Finset.disjoint_left.mpr; intro p hp hcap
    have hh : p ∈ boardSet 0x3f800000001f400000000ae000000007d000000002a800000001fc0 ∨ p ∈ boardSet 0xfe000000007f000000002a800000001fc00000000aa000000007f00000 ∨ p ∈ boardSet 0x3f800000001fc00000000aa000000007f000000002a800000001fc00000000 ∨ p ∈ boardSet 0x7f000000003f8000000015400000000fe0000000055000000003f80000000000000000000000000000000000000000000000000000000000000000 ∨ p ∈ boardSet 0x1fc00000000fe0000000055000000003f8000000015400000000fe00000000000000000000000000000000000000000000000000000000000000000000 := by
      clear hcap; simp only [mem_boardSet] at hp ⊢; revert p; decide +kernel
    rcases hh with hh | hh | hh | hh | hh
    · exact Finset.disjoint_left.mp (phase0Group0Guard m hsize) hh hcap
    · exact Finset.disjoint_left.mp (phase0Group1Guard m hsize) hh hcap
    · exact Finset.disjoint_left.mp (phase0Group2Guard m hsize) hh hcap
    · exact Finset.disjoint_left.mp (phase0Group3Guard m hsize) hh hcap
    · exact Finset.disjoint_left.mp (phase0Group4Guard m hsize) hh hcap
  · intro z hz hzbad
    refine ⟨boardSet (phase0Trap z), ?_, ?_, ?_⟩
    · simp [free, own, enemy, phase0, phase0Black, phase0White, move0] at hz hzbad ⊢ <;> revert z <;> decide +kernel
    · intro p hp
      simp [free, own, enemy, phase0, phase0Black, phase0White, move0] at hz hzbad hp ⊢ <;> revert z p <;> decide +kernel
    · intro p hp r ha; obtain ⟨i,rfl⟩ := adjacent_neighbor ha
      have hf : free phase0 = boardSet 0x2a00a8000000000000004a812a040000000000000000000000000000008054015005040000000000150254095000000000000 := by
        ext p
        simp [free, own, enemy, phase0, phase0Black, phase0White] <;> revert p <;> decide +kernel
      rw [hf] at hz
      obtain h := phase0TrapBoundary z ((mem_boardSet _ _).mp hz) (fun hm => hzbad ((mem_boardSet _ _).mpr hm)) p ((mem_boardSet _ _).mp hp) i ha
      exact h.elim (fun h => Or.inl ((mem_boardSet _ _).mpr h)) (fun h => Or.inr ((mem_boardSet _ _).mpr h))
  · exact hlegal

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group0Eye0 : boardSet 0x1fc00000000fe0000000055000000003f8000000015400000000fe000 ⊆ liveStage (enemy phase3) {(⟨14,1⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x80000000000000 = {(⟨14,1⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x81c61441440000000000000000000000000000000000000000000000000001c61440c40c00000000000000000000000000000000000000000000000000060040020020000000000000000000000000000000000000000000000000001440c20400400000000000000000000000000000000000000000000000000060040000000000000000000000000000000000000000000000000000000001440c2040040000000000000000000 0xdf6f375b8b36d2c400000000000000000000000000000000000000000000000000000000000000000000000000005b2d568b3452c5100000000000000000000000000000000000000000000000000000000000000000000000000000194006300184005f00000000000000000000000000000000000000000000000000000000000000000000000000000c86331184c0371b0000000000000000000000000000000000000000000000000000000000000000000000000000013000440037000dc000000000000000000000000000000000000000000000000000000000000000000000000000009044200f070dc6c00000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group0Eye1 : boardSet 0x1fc00000000fe0000000055000000003f8000000015400000000fe000 ⊆ liveStage (enemy phase3) {(⟨14,3⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x20000000000000000000000000000000000 = {(⟨14,3⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x61440c20420000000000000000000000000000000000000000000000000001440c20400400000000000000000000000000000000000000000000000000060040000000000000000000000000000000000000000000000000000000001440c20400400000000000000000000000000000000000000000000000000060040020020000000000000000000000000000000000000000000000000001c61440c40c0000000000000000000 0xdf6f375b8db592c400000000000000000000000000000000000000000000000000000000000000000000000000005b2d568b359225100000000000000000000000000000000000000000000000000000000000000000000000000000194006300224008900000000000000000000000000000000000000000000000000000000000000000000000000000c86331184c0894400000000000000000000000000000000000000000000000000000000000000000000000000000650018c00610017c000000000000000000000000000000000000000000000000000000000000000000000000000009044200f1c0346c00000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group0Eye2 : boardSet 0x1fc00000000fe0000000055000000003f8000000015400000000fe000 ⊆ liveStage (enemy phase3) {(⟨16,1⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x200000000000000 = {(⟨16,1⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x61441441460000000000000000000000000000000000000000000000000001440c40c41400000000000000000000000000000000000000000000000000040020020040000000000000000000000000000000000000000000000000000c20400420c00000000000000000000000000000000000000000000000000040000000040000000000000000000000000000000000000000000000000000c20400420c0000000000000000000 0xdf6f2d5b8b3592c400000000000000000000000000000000000000000000000000000000000000000000000000005b2d518b3452cd100000000000000000000000000000000000000000000000000000000000000000000000000000194006300184005f00000000000000000000000000000000000000000000000000000000000000000000000000000c863310e47061300000000000000000000000000000000000000000000000000000000000000000000000000000013000e400390003400000000000000000000000000000000000000000000000000000000000000000000000000000904420391c03c1c00000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group0Eye3 : boardSet 0x1fc00000000fe0000000055000000003f8000000015400000000fe000 ⊆ liveStage (enemy phase3) {(⟨16,3⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x80000000000000000000000000000000000 = {(⟨16,3⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x40c20420c40000000000000000000000000000000000000000000000000000c20400420c00000000000000000000000000000000000000000000000000040000000040000000000000000000000000000000000000000000000000000c20400420c00000000000000000000000000000000000000000000000000040020020040000000000000000000000000000000000000000000000000001440c40c4140000000000000000000 0xdf6f37568b3592c400000000000000000000000000000000000000000000000000000000000000000000000000005b2d5688b452cd640000000000000000000000000000000000000000000000000000000000000000000000000000194008b0022c005f00000000000000000000000000000000000000000000000000000000000000000000000000000c8633122d14613000000000000000000000000000000000000000000000000000000000000000000000000000000650018c00610017c000000000000000000000000000000000000000000000000000000000000000000000000000009044740f1c03c6c00000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group0Eye4 : boardSet 0x1fc00000000fe0000000055000000003f8000000015400000000fe000 ⊆ liveStage (enemy phase3) {(⟨18,1⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x800000000000000 = {(⟨18,1⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x41441461c80000000000000000000000000000000000000000000000000000c40c41461c00000000000000000000000000000000000000000000000000020020040060000000000000000000000000000000000000000000000000000400420c41400000000000000000000000000000000000000000000000000000000040060000000000000000000000000000000000000000000000000000400420c4140000000000000000000 0xb76f2d568b3592c40000000000000000000000000000000000000000000000000000000000000000000000000000472d518b5452cd100000000000000000000000000000000000000000000000000000000000000000000000000000194006300184005f00000000000000000000000000000000000000000000000000000000000000000000000000000c83b1d18cc46130000000000000000000000000000000000000000000000000000000000000000000000000000003b000ec000f000340000000000000000000000000000000000000000000000000000000000000000000000000000090ec74110803c1c00000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group0Eye5 : boardSet 0x1fc00000000fe0000000055000000003f8000000015400000000fe000 ⊆ liveStage (enemy phase3) {(⟨18,3⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x200000000000000000000000000000000000 = {(⟨18,3⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x20420c41460000000000000000000000000000000000000000000000000000400420c41400000000000000000000000000000000000000000000000000000000040060000000000000000000000000000000000000000000000000000400420c41400000000000000000000000000000000000000000000000000020020040060000000000000000000000000000000000000000000000000000c40c41461c0000000000000000000 0xdf5b2d568b3592c400000000000000000000000000000000000000000000000000000000000000000000000000005b23518b55a2cd640000000000000000000000000000000000000000000000000000000000000000000000000000234008d00184005f00000000000000000000000000000000000000000000000000000000000000000000000000000c88d4618cc4613000000000000000000000000000000000000000000000000000000000000000000000000000000650018c00610017c00000000000000000000000000000000000000000000000000000000000000000000000000001e04474111c03c6c00000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group0Guard (m : BoardSet) (hc : m.card ≤ phase3.allowance) :
    Disjoint (boardSet 0x1fc00000000fe0000000055000000003f8000000015400000000fe000) (captured phase3 m) := by
  apply guard_disjoint_bounded (W := boardSet 0x2a0000000000000000000a80000000000000) (n := 63) (by decide)
  · intro p hp
    simp [free, own, enemy, phase3, phase3Black, phase3White] at hp ⊢ <;> revert p <;> decide +kernel
  · have hh : (boardSet 0x2a0000000000000000000a80000000000000).card = 6 := by decide +kernel
    rw [hh]; change m.card ≤ 5 at hc; omega
  · intro r hr
    have hh : r = (⟨14,1⟩ : BoardPoint) ∨ r = (⟨14,3⟩ : BoardPoint) ∨ r = (⟨16,1⟩ : BoardPoint) ∨ r = (⟨16,3⟩ : BoardPoint) ∨ r = (⟨18,1⟩ : BoardPoint) ∨ r = (⟨18,3⟩ : BoardPoint) := by
      simp only [mem_boardSet] at hr; revert r; decide +kernel
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
    · exact phase3Group0Eye0
    · exact phase3Group0Eye1
    · exact phase3Group0Eye2
    · exact phase3Group0Eye3
    · exact phase3Group0Eye4
    · exact phase3Group0Eye5

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group1Eye0 : boardSet 0x7f000000003f8000000015400000000fe0000000055000000003f8000000 ⊆ liveStage (enemy phase3) {(⟨28,1⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x200000000000000000 = {(⟨28,1⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x81c61441440000000000000000000000000000000000000000000000000001c61440c40c00000000000000000000000000000000000000000000000000060040020020000000000000000000000000000000000000000000000000001440c20400400000000000000000000000000000000000000000000000000060040000000000000000000000000000000000000000000000000000000001440c2040040000000000000000000000000000000000000000 0x3b5d8eb75305d0bf0000000000000000000000000000000000000000000000000000000000000000000000000000188c36130530bf4b0000000000000000000000000000000000000000000000000000000000000000000000000000073001c4006f001b40000000000000000000000000000000000000000000000000000000000000000000000000000391c4e06f37114880000000000000000000000000000000000000000000000000000000000000000000000000000084001f00114004500000000000000000000000000000000000000000000000000000000000000000000000000000401f0f0743845220000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group1Eye1 : boardSet 0x7f000000003f8000000015400000000fe0000000055000000003f8000000 ⊆ liveStage (enemy phase3) {(⟨28,3⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x80000000000000000000000000000000000000 = {(⟨28,3⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x61440c20420000000000000000000000000000000000000000000000000001440c20400400000000000000000000000000000000000000000000000000060040000000000000000000000000000000000000000000000000000000001440c20400400000000000000000000000000000000000000000000000000060040020020000000000000000000000000000000000000000000000000001c61440c40c0000000000000000000000000000000000000000 0x3b5d8eb753a580bf0000000000000000000000000000000000000000000000000000000000000000000000000000188c36130580974b0000000000000000000000000000000000000000000000000000000000000000000000000000073001c400970025c0000000000000000000000000000000000000000000000000000000000000000000000000000391c4e06f3725d2c00000000000000000000000000000000000000000000000000000000000000000000000000001cc0071001bc006d00000000000000000000000000000000000000000000000000000000000000000000000000000401f0f0748c1b220000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group1Eye2 : boardSet 0x7f000000003f8000000015400000000fe0000000055000000003f8000000 ⊆ liveStage (enemy phase3) {(⟨30,1⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x800000000000000000 = {(⟨30,1⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x61441441460000000000000000000000000000000000000000000000000001440c40c41400000000000000000000000000000000000000000000000000040020020040000000000000000000000000000000000000000000000000000c20400420c00000000000000000000000000000000000000000000000000040000000040000000000000000000000000000000000000000000000000000c20400420c0000000000000000000000000000000000000000 0x3b5d8c37530580bf0000000000000000000000000000000000000000000000000000000000000000000000000000188c34d30530c14b0000000000000000000000000000000000000000000000000000000000000000000000000000073001c4006f001b40000000000000000000000000000000000000000000000000000000000000000000000000000391c4e047231bcdc000000000000000000000000000000000000000000000000000000000000000000000000000008400470011c001b00000000000000000000000000000000000000000000000000000000000000000000000000000401f0f11c8c1d0e0000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group1Eye3 : boardSet 0x7f000000003f8000000015400000000fe0000000055000000003f8000000 ⊆ liveStage (enemy phase3) {(⟨30,3⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x200000000000000000000000000000000000000 = {(⟨30,3⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x40c20420c40000000000000000000000000000000000000000000000000000c20400420c00000000000000000000000000000000000000000000000000040000000040000000000000000000000000000000000000000000000000000c20400420c00000000000000000000000000000000000000000000000000040020020040000000000000000000000000000000000000000000000000001440c40c4140000000000000000000000000000000000000000 0x3b5d8eb6130580bf0000000000000000000000000000000000000000000000000000000000000000000000000000188c36126530c1600000000000000000000000000000000000000000000000000000000000000000000000000000073002640099001b40000000000000000000000000000000000000000000000000000000000000000000000000000391c4e0994c1bcdc00000000000000000000000000000000000000000000000000000000000000000000000000001cc0071001bc006d00000000000000000000000000000000000000000000000000000000000000000000000000000401f240748c1d220000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group1Eye4 : boardSet 0x7f000000003f8000000015400000000fe0000000055000000003f8000000 ⊆ liveStage (enemy phase3) {(⟨32,1⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x2000000000000000000 = {(⟨32,1⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x41441461c80000000000000000000000000000000000000000000000000000c40c41461c00000000000000000000000000000000000000000000000000020020040060000000000000000000000000000000000000000000000000000400420c41400000000000000000000000000000000000000000000000000000000040060000000000000000000000000000000000000000000000000000400420c4140000000000000000000000000000000000000000 0x315d8c36130580bf0000000000000000000000000000000000000000000000000000000000000000000000000000138c34d30d30c14b0000000000000000000000000000000000000000000000000000000000000000000000000000073001c4006f001b40000000000000000000000000000000000000000000000000000000000000000000000000000391249071381bcdc0000000000000000000000000000000000000000000000000000000000000000000000000000124004900074001b0000000000000000000000000000000000000000000000000000000000000000000000000000040492407c3c1d0e0000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group1Eye5 : boardSet 0x7f000000003f8000000015400000000fe0000000055000000003f8000000 ⊆ liveStage (enemy phase3) {(⟨32,3⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x800000000000000000000000000000000000000 = {(⟨32,3⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x20420c41460000000000000000000000000000000000000000000000000000400420c41400000000000000000000000000000000000000000000000000000000040060000000000000000000000000000000000000000000000000000400420c41400000000000000000000000000000000000000000000000000020020040060000000000000000000000000000000000000000000000000000c40c41461c0000000000000000000000000000000000000000 0x3b588c36130580bf00000000000000000000000000000000000000000000000000000000000000000000000000001889b4d30d84c160000000000000000000000000000000000000000000000000000000000000000000000000000009b0026c006f001b400000000000000000000000000000000000000000000000000000000000000000000000000003926d3471381bcdc00000000000000000000000000000000000000000000000000000000000000000000000000001cc0071001bc006d00000000000000000000000000000000000000000000000000000000000000000000000000000941f2407c8c1d220000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group1Guard (m : BoardSet) (hc : m.card ≤ phase3.allowance) :
    Disjoint (boardSet 0x7f000000003f8000000015400000000fe0000000055000000003f8000000) (captured phase3 m) := by
  apply guard_disjoint_bounded (W := boardSet 0xa80000000000000000002a00000000000000000) (n := 63) (by decide)
  · intro p hp
    simp [free, own, enemy, phase3, phase3Black, phase3White] at hp ⊢ <;> revert p <;> decide +kernel
  · have hh : (boardSet 0xa80000000000000000002a00000000000000000).card = 6 := by decide +kernel
    rw [hh]; change m.card ≤ 5 at hc; omega
  · intro r hr
    have hh : r = (⟨28,1⟩ : BoardPoint) ∨ r = (⟨28,3⟩ : BoardPoint) ∨ r = (⟨30,1⟩ : BoardPoint) ∨ r = (⟨30,3⟩ : BoardPoint) ∨ r = (⟨32,1⟩ : BoardPoint) ∨ r = (⟨32,3⟩ : BoardPoint) := by
      simp only [mem_boardSet] at hr; revert r; decide +kernel
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
    · exact phase3Group1Eye0
    · exact phase3Group1Eye1
    · exact phase3Group1Eye2
    · exact phase3Group1Eye3
    · exact phase3Group1Eye4
    · exact phase3Group1Eye5

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group2Eye0 : boardSet 0xfe000000007d000000002b800000001f400000000aa000000007f000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase3) {(⟨7,7⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x40000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨7,7⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x207185105100000000000000000000000000000000000000000000000000007185103003000000000000000000000000000000000000000000000000000180100083080000000000000000000000000000000000000000000000000005103081001000000000000000000000000000000000000000000000000000180100000000000000000000000000000000000000000000000000000000005103081001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xe773799cbd172740000000000000000000000000000000000000000000000000000000000000000000000000000069749a3d15e4017700000000000000000000000000000000000000000000000000000000000000000000000000002a800a9002a177a70000000000000000000000000000000000000000000000000000000000000000000000000000153a9546a127004940000000000000000000000000000000000000000000000000000000000000000000000000000810020000930024c000000000000000000000000000000000000000000000000000000000000000000000000000040600ff7f3f64d25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group2Eye1 : boardSet 0xfe000000007d000000002b800000001f400000000aa000000007f000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase3) {(⟨7,10⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨7,10⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x1440c20400400000000000000000000000000000000000000000000000000040c20400000000000000000000000000000000000000000000000000000001400c00400400000000000000000000000000000000000000000000000000061440c20020000000000000000000000000000000000000000000000000001c01400c00c00000000000000000000000000000000000000000000000000081c6144144000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xe773799cbe568740000000000000000000000000000000000000000000000000000000000000000000000000000069749a3d168401a1000000000000000000000000000000000000000000000000000000000000000000000000000034c00d2002f1a1d00000000000000000000000000000000000000000000000000000000000000000000000000000153a9546a179005dc0000000000000000000000000000000000000000000000000000000000000000000000000000aa002a400a80029c000000000000000000000000000000000000000000000000000000000000000000000000000040600ff7f49df925000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group2Eye2 : boardSet 0xfe000000007d000000002b800000001f400000000aa000000007f000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase3) {(⟨9,7⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x100000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨9,7⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x185105105180000000000000000000000000000000000000000000000000005103103005000000000000000000000000000000000000000000000000000100080083100000000000000000000000000000000000000000000000000003081001005000000000000000000000000000000000000000000000000000100000000100000000000000000000000000000000000000000000000000003081001083000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xe773749cbd172f400000000000000000000000000000000000000000000000000000000000000000000000000000697497bd15e4017700000000000000000000000000000000000000000000000000000000000000000000000000002a800a9002a179bc0000000000000000000000000000000000000000000000000000000000000000000000000000153a9546512700494000000000000000000000000000000000000000000000000000000000000000000000000000081002500094001f8000000000000000000000000000000000000000000000000000000000000000000000000000040600ff9449dfcfd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group2Eye3 : boardSet 0xfe000000007d000000002b800000001f400000000aa000000007f000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase3) {(⟨9,9⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨9,9⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x103081083100000000000000000000000000000000000000000000000000003081001003000000000000000000000000000000000000000000000000000100000001080000000000000000000000000000000000000000000000000003081001003000000000000000000000000000000000000000000000000000100080080100000000000000000000000000000000000000000000000000005103103105000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xe773799a3d172f40000000000000000000000000000000000000000000000000000000000000000000000000000069749a3bd5e4017700000000000000000000000000000000000000000000000000000000000000000000000000002a800bd002f579bc0000000000000000000000000000000000000000000000000000000000000000000000000000153a9546f579005dc0000000000000000000000000000000000000000000000000000000000000000000000000000aa002a400a80029c000000000000000000000000000000000000000000000000000000000000000000000000000040601297f49dfd25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group2Eye4 : boardSet 0xfe000000007d000000002b800000001f400000000aa000000007f000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase3) {(⟨11,7⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x400000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨11,7⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x105105187200000000000000000000000000000000000000000000000000003103105007000000000000000000000000000000000000000000000000000080080105180000000000000000000000000000000000000000000000000001001083007000000000000000000000000000000000000000000000000000000000100180000000000000000000000000000000000000000000000000001001083105000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xd373749a3d172f4000000000000000000000000000000000000000000000000000000000000000000000000000005f7497bd25e4017700000000000000000000000000000000000000000000000000000000000000000000000000002a800a9002a179bc0000000000000000000000000000000000000000000000000000000000000000000000000000153954a6a5510049400000000000000000000000000000000000000000000000000000000000000000000000000009500254007f001f800000000000000000000000000000000000000000000000000000000000000000000000000004065529803fdfcfd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group2Eye5 : boardSet 0xfe000000007d000000002b800000001f400000000aa000000007f000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase3) {(⟨11,9⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨11,9⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x81083105180000000000000000000000000000000000000000000000000001001083007000000000000000000000000000000000000000000000000000000000105180000000000000000000000000000000000000000000000000001001083007000000000000000000000000000000000000000000000000000080080100200000000000000000000000000000000000000000000000000003103105187000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xe769749a3d172f940000000000000000000000000000000000000000000000000000000000000000000000000000696f97bd268c017700000000000000000000000000000000000000000000000000000000000000000000000000002f800be002a179bc0000000000000000000000000000000000000000000000000000000000000000000000000000153be5eea551005dc0000000000000000000000000000000000000000000000000000000000000000000000000000aa002a400a8001f800000000000000000000000000000000000000000000000000000000000000000000000000004ae01298049dfcfd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group2Guard (m : BoardSet) (hc : m.card ≤ phase3.allowance) :
    Disjoint (boardSet 0xfe000000007d000000002b800000001f400000000aa000000007f000000000000000000000000000000000000000000000000000000000000000) (captured phase3 m) := by
  apply guard_disjoint_bounded (W := boardSet 0x200000000140000000000000000000540000000000000000000000000000000000000000000000000000000000000000000000000) (n := 63) (by decide)
  · intro p hp
    simp [free, own, enemy, phase3, phase3Black, phase3White] at hp ⊢ <;> revert p <;> decide +kernel
  · have hh : (boardSet 0x200000000140000000000000000000540000000000000000000000000000000000000000000000000000000000000000000000000).card = 6 := by decide +kernel
    rw [hh]; change m.card ≤ 5 at hc; omega
  · intro r hr
    have hh : r = (⟨7,7⟩ : BoardPoint) ∨ r = (⟨7,10⟩ : BoardPoint) ∨ r = (⟨9,7⟩ : BoardPoint) ∨ r = (⟨9,9⟩ : BoardPoint) ∨ r = (⟨11,7⟩ : BoardPoint) ∨ r = (⟨11,9⟩ : BoardPoint) := by
      simp only [mem_boardSet] at hr; revert r; decide +kernel
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
    · exact phase3Group2Eye0
    · exact phase3Group2Eye1
    · exact phase3Group2Eye2
    · exact phase3Group2Eye3
    · exact phase3Group2Eye4
    · exact phase3Group2Eye5

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group3Eye0 : boardSet 0x3f800000001fc00000000aa000000007f000000002a800000001fc000000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase3) {(⟨21,7⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x100000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨21,7⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x207185105100000000000000000000000000000000000000000000000000007185103103000000000000000000000000000000000000000000000000000180100080080000000000000000000000000000000000000000000000000005103081001000000000000000000000000000000000000000000000000000180100000000000000000000000000000000000000000000000000000000005103081001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3b9dbed76761d7d700000000000000000000000000000000000000000000000000000000000000000000000000001b3d96c76187d76140000000000000000000000000000000000000000000000000000000000000000000000000000b1002c000af002b80000000000000000000000000000000000000000000000000000000000000000000000000000586c15faf57669330000000000000000000000000000000000000000000000000000000000000000000000000000220008700268009a000000000000000000000000000000000000000000000000000000000000000000000000000010f87436190b9a4cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group3Eye1 : boardSet 0x3f800000001fc00000000aa000000007f000000002a800000001fc000000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase3) {(⟨21,9⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨21,9⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x185103081080000000000000000000000000000000000000000000000000005103081001000000000000000000000000000000000000000000000000000180100000000000000000000000000000000000000000000000000000000005103081001000000000000000000000000000000000000000000000000000180100080080000000000000000000000000000000000000000000000000007185103103000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3b9dbed767b1afd700000000000000000000000000000000000000000000000000000000000000000000000000001b3d96c761afc36140000000000000000000000000000000000000000000000000000000000000000000000000000b1002c000c30030c0000000000000000000000000000000000000000000000000000000000000000000000000000586c15faf5770d8500000000000000000000000000000000000000000000000000000000000000000000000000002c400b0002bc00ae000000000000000000000000000000000000000000000000000000000000000000000000000010f874361935854cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group3Eye2 : boardSet 0x3f800000001fc00000000aa000000007f000000002a800000001fc000000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase3) {(⟨23,7⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x400000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨23,7⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x185105105180000000000000000000000000000000000000000000000000005103103105000000000000000000000000000000000000000000000000000100080080100000000000000000000000000000000000000000000000000003081001083000000000000000000000000000000000000000000000000000100000000100000000000000000000000000000000000000000000000000003081001083000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3b9dbd976761afd700000000000000000000000000000000000000000000000000000000000000000000000000001b3d96276187d86140000000000000000000000000000000000000000000000000000000000000000000000000000b1002c000af002b80000000000000000000000000000000000000000000000000000000000000000000000000000586c15f9b4d6bd5d0000000000000000000000000000000000000000000000000000000000000000000000000000220009b0026c0085000000000000000000000000000000000000000000000000000000000000000000000000000010f874366d358642c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group3Eye3 : boardSet 0x3f800000001fc00000000aa000000007f000000002a800000001fc000000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase3) {(⟨23,9⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨23,9⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x103081083100000000000000000000000000000000000000000000000000003081001083000000000000000000000000000000000000000000000000000100000000100000000000000000000000000000000000000000000000000003081001083000000000000000000000000000000000000000000000000000100080080100000000000000000000000000000000000000000000000000005103103105000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3b9dbed6c761afd700000000000000000000000000000000000000000000000000000000000000000000000000001b3d96c71187d86bc0000000000000000000000000000000000000000000000000000000000000000000000000000b10031000c4002b80000000000000000000000000000000000000000000000000000000000000000000000000000586c15fc461ebd5d00000000000000000000000000000000000000000000000000000000000000000000000000002c400b0002bc00ae000000000000000000000000000000000000000000000000000000000000000000000000000010f874de1935864cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group3Eye4 : boardSet 0x3f800000001fc00000000aa000000007f000000002a800000001fc000000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase3) {(⟨25,7⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨25,7⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x105105187200000000000000000000000000000000000000000000000000003103105187000000000000000000000000000000000000000000000000000080080100180000000000000000000000000000000000000000000000000001001083105000000000000000000000000000000000000000000000000000000000100180000000000000000000000000000000000000000000000000001001083105000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x369dbd96c761afd7000000000000000000000000000000000000000000000000000000000000000000000000000018bd96276587d86140000000000000000000000000000000000000000000000000000000000000000000000000000b1002c000af002b800000000000000000000000000000000000000000000000000000000000000000000000000005867137b057ebd5d0000000000000000000000000000000000000000000000000000000000000000000000000000270009c002180085000000000000000000000000000000000000000000000000000000000000000000000000000010f9c4de1d0d8642c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group3Eye5 : boardSet 0x3f800000001fc00000000aa000000007f000000002a800000001fc000000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase3) {(⟨25,9⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨25,9⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x81083105180000000000000000000000000000000000000000000000000001001083105000000000000000000000000000000000000000000000000000000000100180000000000000000000000000000000000000000000000000001001083105000000000000000000000000000000000000000000000000000080080100180000000000000000000000000000000000000000000000000003103105187000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3b9b3d96c761afd700000000000000000000000000000000000000000000000000000000000000000000000000001b3c562765b1d86bc0000000000000000000000000000000000000000000000000000000000000000000000000000c50031400af002b800000000000000000000000000000000000000000000000000000000000000000000000000005871589b057ebd5d00000000000000000000000000000000000000000000000000000000000000000000000000002c400b0002bc00ae0000000000000000000000000000000000000000000000000000000000000000000000000000139874de1d35864cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group3Guard (m : BoardSet) (hc : m.card ≤ phase3.allowance) :
    Disjoint (boardSet 0x3f800000001fc00000000aa000000007f000000002a800000001fc000000000000000000000000000000000000000000000000000000000000000000) (captured phase3 m) := by
  apply guard_disjoint_bounded (W := boardSet 0x540000000000000000001500000000000000000000000000000000000000000000000000000000000000000000000000000) (n := 63) (by decide)
  · intro p hp
    simp [free, own, enemy, phase3, phase3Black, phase3White] at hp ⊢ <;> revert p <;> decide +kernel
  · have hh : (boardSet 0x540000000000000000001500000000000000000000000000000000000000000000000000000000000000000000000000000).card = 6 := by decide +kernel
    rw [hh]; change m.card ≤ 5 at hc; omega
  · intro r hr
    have hh : r = (⟨21,7⟩ : BoardPoint) ∨ r = (⟨21,9⟩ : BoardPoint) ∨ r = (⟨23,7⟩ : BoardPoint) ∨ r = (⟨23,9⟩ : BoardPoint) ∨ r = (⟨25,7⟩ : BoardPoint) ∨ r = (⟨25,9⟩ : BoardPoint) := by
      simp only [mem_boardSet] at hr; revert r; decide +kernel
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
    · exact phase3Group3Eye0
    · exact phase3Group3Eye1
    · exact phase3Group3Eye2
    · exact phase3Group3Eye3
    · exact phase3Group3Eye4
    · exact phase3Group3Eye5

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group4Eye0 : boardSet 0xfe000000007f000000002a800000001fc00000000aa000000007f0000000000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase3) {(⟨35,7⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨35,7⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x207185105100000000000000000000000000000000000000000000000000007185103103000000000000000000000000000000000000000000000000000180100080080000000000000000000000000000000000000000000000000005103081001000000000000000000000000000000000000000000000000000180100000000000000000000000000000000000000000000000000000000005103081001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xf57a7d1e7df79778000000000000000000000000000000000000000000000000000000000000000000000000000070781bfdf657799300000000000000000000000000000000000000000000000000000000000000000000000000002e000b7002d800b5000000000000000000000000000000000000000000000000000000000000000000000000000016fb75b6d96ba150400000000000000000000000000000000000000000000000000000000000000000000000000008f0023800a1002840000000000000000000000000000000000000000000000000000000000000000000000000000476391b8d4668541000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group4Eye1 : boardSet 0xfe000000007f000000002a800000001fc00000000aa000000007f0000000000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase3) {(⟨35,9⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨35,9⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x185103081080000000000000000000000000000000000000000000000000005103081001000000000000000000000000000000000000000000000000000180100000000000000000000000000000000000000000000000000000000005103081001000000000000000000000000000000000000000000000000000180100080080000000000000000000000000000000000000000000000000007185103103000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xf57a7d1e7f36f778000000000000000000000000000000000000000000000000000000000000000000000000000070781bfdf6f7299300000000000000000000000000000000000000000000000000000000000000000000000000002e000b70032800ca000000000000000000000000000000000000000000000000000000000000000000000000000016fb75b6d96bca64c0000000000000000000000000000000000000000000000000000000000000000000000000000b8002dc00b6002d40000000000000000000000000000000000000000000000000000000000000000000000000000476391b8d50e3141000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group4Eye2 : boardSet 0xfe000000007f000000002a800000001fc00000000aa000000007f0000000000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase3) {(⟨37,7⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨37,7⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x185105105180000000000000000000000000000000000000000000000000005103103105000000000000000000000000000000000000000000000000000100080080100000000000000000000000000000000000000000000000000003081001083000000000000000000000000000000000000000000000000000100000000100000000000000000000000000000000000000000000000000003081001083000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xf57a781e7df6f77800000000000000000000000000000000000000000000000000000000000000000000000000007078197df6577d9300000000000000000000000000000000000000000000000000000000000000000000000000002e000b7002d800b5000000000000000000000000000000000000000000000000000000000000000000000000000016fb75b68943b65ac00000000000000000000000000000000000000000000000000000000000000000000000000008f0028800a2002300000000000000000000000000000000000000000000000000000000000000000000000000000476391ba250e3519000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group4Eye3 : boardSet 0xfe000000007f000000002a800000001fc00000000aa000000007f0000000000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase3) {(⟨37,9⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨37,9⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x103081083100000000000000000000000000000000000000000000000000003081001083000000000000000000000000000000000000000000000000000100000000100000000000000000000000000000000000000000000000000003081001083000000000000000000000000000000000000000000000000000100080080100000000000000000000000000000000000000000000000000005103103105000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xf57a7d1bfdf6f778000000000000000000000000000000000000000000000000000000000000000000000000000070781bfcb6577dbd00000000000000000000000000000000000000000000000000000000000000000000000000002e000cb0032c00b5000000000000000000000000000000000000000000000000000000000000000000000000000016fb75b72d95b65ac0000000000000000000000000000000000000000000000000000000000000000000000000000b8002dc00b6002d4000000000000000000000000000000000000000000000000000000000000000000000000000047639458d50e3541000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group4Eye4 : boardSet 0xfe000000007f000000002a800000001fc00000000aa000000007f0000000000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase3) {(⟨39,7⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨39,7⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x105105187200000000000000000000000000000000000000000000000000003103105187000000000000000000000000000000000000000000000000000080080100180000000000000000000000000000000000000000000000000001001083105000000000000000000000000000000000000000000000000000000000100180000000000000000000000000000000000000000000000000001001083105000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xe17a781bfdf6f77800000000000000000000000000000000000000000000000000000000000000000000000000006678197e06577d9300000000000000000000000000000000000000000000000000000000000000000000000000002e000b7002d800b5000000000000000000000000000000000000000000000000000000000000000000000000000016fa3516dd6db65ac0000000000000000000000000000000000000000000000000000000000000000000000000000a30028c008d0023000000000000000000000000000000000000000000000000000000000000000000000000000004768d458e46e3519000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group4Eye5 : boardSet 0xfe000000007f000000002a800000001fc00000000aa000000007f0000000000000000000000000000000000000000000000000000000000000000000000 ⊆ liveStage (enemy phase3) {(⟨39,9⟩ : BoardPoint)} 63 := by
  have hs : boardSet 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = {(⟨39,9⟩ : BoardPoint)} := by
    ext p
    simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
  rw [← hs]; exact live_mask 0x81083105180000000000000000000000000000000000000000000000000001001083105000000000000000000000000000000000000000000000000000000000100180000000000000000000000000000000000000000000000000001001083105000000000000000000000000000000000000000000000000000080080100180000000000000000000000000000000000000000000000000003103105187000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xf570781bfdf6f77800000000000000000000000000000000000000000000000000000000000000000000000000007073197e06ff7dbd000000000000000000000000000000000000000000000000000000000000000000000000000033000cc002d800b5000000000000000000000000000000000000000000000000000000000000000000000000000016fcc65edd6db65ac0000000000000000000000000000000000000000000000000000000000000000000000000000b8002dc00b6002d4000000000000000000000000000000000000000000000000000000000000000000000000000051e39458e50e3541000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3Group4Guard (m : BoardSet) (hc : m.card ≤ phase3.allowance) :
    Disjoint (boardSet 0xfe000000007f000000002a800000001fc00000000aa000000007f0000000000000000000000000000000000000000000000000000000000000000000000) (captured phase3 m) := by
  apply guard_disjoint_bounded (W := boardSet 0x1500000000000000000005400000000000000000000000000000000000000000000000000000000000000000000000000000000) (n := 63) (by decide)
  · intro p hp
    simp [free, own, enemy, phase3, phase3Black, phase3White] at hp ⊢ <;> revert p <;> decide +kernel
  · have hh : (boardSet 0x1500000000000000000005400000000000000000000000000000000000000000000000000000000000000000000000000000000).card = 6 := by decide +kernel
    rw [hh]; change m.card ≤ 5 at hc; omega
  · intro r hr
    have hh : r = (⟨35,7⟩ : BoardPoint) ∨ r = (⟨35,9⟩ : BoardPoint) ∨ r = (⟨37,7⟩ : BoardPoint) ∨ r = (⟨37,9⟩ : BoardPoint) ∨ r = (⟨39,7⟩ : BoardPoint) ∨ r = (⟨39,9⟩ : BoardPoint) := by
      simp only [mem_boardSet] at hr; revert r; decide +kernel
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
    · exact phase3Group4Eye0
    · exact phase3Group4Eye1
    · exact phase3Group4Eye2
    · exact phase3Group4Eye3
    · exact phase3Group4Eye4
    · exact phase3Group4Eye5

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def phase3Trap (z : BoardPoint) : Nat :=
  if pointIndex z = 62 then 0xfe000000007f000000003f800000001fc00000000fe000000007f00000 else
  if pointIndex z = 76 then 0x3f800000001fc00000000fe000000007f000000003f800000001fc00000000 else
  if pointIndex z = 294 then 0x800000000040000000000000000000000000000000000000000000000000000000000000000000000000 else
  if pointIndex z = 301 then 0x7f000000003f800000001fc00000000fe000000007f000000003f80000000000000000000000000000000000000000000000000000000000000000 else
  if pointIndex z = 315 then 0x1fc00000000fe000000007f000000003f800000001fc00000000fe00000000000000000000000000000000000000000000000000000000000000000000 else
  (1 : Nat) <<< pointIndex z

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def phase3TrapPointOK (z p : BoardPoint) : Bool := decide (∀ i : Fin 4, adjacent p (neighbor p i) → marked (phase3Trap z) (neighbor p i) ∨ marked 0xfe03f80fe07f01fc07d02a80aa02b81fc07f01f40aa02a80aa07f01fc07f0007f01fc00003f80fe000015405500000fe03f8000055015400003f80fe000 (neighbor p i))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def phase3TrapOK (z : BoardPoint) : Bool := decide (∀ p : BoardPoint, marked (phase3Trap z) p → phase3TrapPointOK z p = true)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem phase3TrapBoundary : ∀ z : BoardPoint, marked 0x201500540140000000000015409502540000000000000000000000000000000000a802a0000000000000012a04a81000000000000 z → ¬ marked 0x10000000000000000000000000000000000000000000000000000000000000000000001000000000000 z →
    ∀ p : BoardPoint, marked (phase3Trap z) p → ∀ i : Fin 4, adjacent p (neighbor p i) → marked (phase3Trap z) (neighbor p i) ∨ marked 0xfe03f80fe07f01fc07d02a80aa02b81fc07f01f40aa02a80aa07f01fc07f0007f01fc00003f80fe000015405500000fe03f8000055015400003f80fe000 (neighbor p i) := by
  have raw : ∀ z : BoardPoint, marked 0x201500540140000000000015409502540000000000000000000000000000000000a802a0000000000000012a04a81000000000000 z → ¬ marked 0x10000000000000000000000000000000000000000000000000000000000000000000001000000000000 z → phase3TrapOK z = true := by decide +kernel
  intro z hz hzbad p hp
  have good : ∀ p : BoardPoint, marked (phase3Trap z) p → phase3TrapPointOK z p = true := of_decide_eq_true (raw z hz hzbad)
  exact of_decide_eq_true (good p hp)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem phase3_plays : plays phase3 move3 := by
  refine ⟨phase3_legal, ?_, phase3_continues⟩
  intro m hlegal
  apply Finset.card_le_card
  apply legal_subset_of_traps (safeStones := boardSet 0xfe03f80fe07f01fc07d02a80aa02b81fc07f01f40aa02a80aa07f01fc07f0007f01fc00003f80fe000015405500000fe03f8000055015400003f80fe000) (s := phase3) (allowed := move3)
  · apply Finset.disjoint_left.mpr; intro p hp
    simp [free, own, enemy, phase3, phase3Black, phase3White] at hp ⊢ <;> revert p <;> decide +kernel
  · intro p hp
    simp [free, own, enemy, phase3, phase3Black, phase3White] at hp ⊢ <;> revert p <;> decide +kernel
  · intro m _ hsize
    apply Finset.disjoint_left.mpr; intro p hp hcap
    have hh : p ∈ boardSet 0x1fc00000000fe0000000055000000003f8000000015400000000fe000 ∨ p ∈ boardSet 0x7f000000003f8000000015400000000fe0000000055000000003f8000000 ∨ p ∈ boardSet 0xfe000000007d000000002b800000001f400000000aa000000007f000000000000000000000000000000000000000000000000000000000000000 ∨ p ∈ boardSet 0x3f800000001fc00000000aa000000007f000000002a800000001fc000000000000000000000000000000000000000000000000000000000000000000 ∨ p ∈ boardSet 0xfe000000007f000000002a800000001fc00000000aa000000007f0000000000000000000000000000000000000000000000000000000000000000000000 := by
      clear hcap; simp only [mem_boardSet] at hp ⊢; revert p; decide +kernel
    rcases hh with hh | hh | hh | hh | hh
    · exact Finset.disjoint_left.mp (phase3Group0Guard m hsize) hh hcap
    · exact Finset.disjoint_left.mp (phase3Group1Guard m hsize) hh hcap
    · exact Finset.disjoint_left.mp (phase3Group2Guard m hsize) hh hcap
    · exact Finset.disjoint_left.mp (phase3Group3Guard m hsize) hh hcap
    · exact Finset.disjoint_left.mp (phase3Group4Guard m hsize) hh hcap
  · intro z hz hzbad
    refine ⟨boardSet (phase3Trap z), ?_, ?_, ?_⟩
    · simp [free, own, enemy, phase3, phase3Black, phase3White, move3] at hz hzbad ⊢ <;> revert z <;> decide +kernel
    · intro p hp
      simp [free, own, enemy, phase3, phase3Black, phase3White, move3] at hz hzbad hp ⊢ <;> revert z p <;> decide +kernel
    · intro p hp r ha; obtain ⟨i,rfl⟩ := adjacent_neighbor ha
      have hf : free phase3 = boardSet 0x201500540140000000000015409502540000000000000000000000000000000000a802a0000000000000012a04a81000000000000 := by
        ext p
        simp [free, own, enemy, phase3, phase3Black, phase3White] <;> revert p <;> decide +kernel
      rw [hf] at hz
      obtain h := phase3TrapBoundary z ((mem_boardSet _ _).mp hz) (fun hm => hzbad ((mem_boardSet _ _).mpr hm)) p ((mem_boardSet _ _).mp hp) i ha
      exact h.elim (fun h => Or.inl ((mem_boardSet _ _).mpr h)) (fun h => Or.inr ((mem_boardSet _ _).mpr h))
  · exact hlegal

end SavageGoCertificate
end

open SavageGoCertificate SavageGoProof

theorem OMA.solution : type_of% @OMA.S_mo_455291.main := by
  have hs : Relation.ReflTransGen step (start 41 12) seed :=
    reachBalancedLive seedBlack seedWhite seed_disjoint seed_equal_card seedBlackLive seedWhiteLive
  have hentry : step seed entry := ⟨openingMove, seed_plays, seed_after⟩
  have hphase : step entry phase1 := ⟨move0, entry_plays, entry_after⟩
  refine ⟨41, 12, by decide, by decide, phase1, (hs.tail hentry).tail hphase,
    move1, phase1_plays, ?_, ?_⟩
  · rw [phase1_captured]
    refine ⟨(⟨13, by decide⟩, ⟨0, by decide⟩), ?_⟩
    change _ ∈ boardSet gone1Bits
    rw [mem_boardSet]
    decide
  · rw [phase1_after]
    have s2 : step phase2 phase3 := ⟨move2, phase2_plays, phase2_after⟩
    have s3 : step phase3 phase4 := ⟨move3, phase3_plays, phase3_after⟩
    have s4 : step phase4 phase5 := ⟨move4, phase4_plays, phase4_after⟩
    have s5 : step phase5 phase0 := ⟨move5, phase5_plays, phase5_after⟩
    have s0 : step phase0 phase1 := ⟨move0, phase0_plays, phase0_after⟩
    exact ((((Relation.ReflTransGen.single s2).tail s3).tail s4).tail s5).tail s0
