import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-!
# Ramsey lower bound R(3, 14) >= 67 (Erdos151.H n = 14 -> 67 <= n)

Pure-kernel Lean 4 verification of M. Kolodyazhny's (2016) 66-vertex triangle-free graph
with 420 edges and independence number 13 (3-14-66-1 from the Ramsey Graph Repository),
following the prior R(3, 14) >= 67 proof by `@MBimrose` (PR #232791) on the sibling branch.
Triangle-freeness is verified via bitwise disjointness of adjacent neighborhoods, and
alpha <= 13 is certified by a balanced branch-and-bound tree with C5 and edge-matching
leaf covers checked completely in the Lean 4 kernel without native_decide.
-/

namespace Erdos151R314Lower67

private def allMask : Nat := 0x3ffffffffffffffff

private def adjMask (v : Nat) : Nat :=
  (if v ≤ 32 then (if v ≤ 16 then (if v ≤ 8 then (if v ≤ 4 then (if v ≤ 2 then (if v ≤ 1 then (if v ≤ 0 then 0x2a400204100050520 else 0x12000002622200078) else 0x12300025a10204040) else (if v ≤ 3 then 0x20118004854101202 else 0xc300004840083282)) else (if v ≤ 6 then (if v ≤ 5 then 0x8801008c8403003 else 0x280a8218101040006) else (if v ≤ 7 then 0x8a92a0180240010 else 0x18041200e40c001))) else (if v ≤ 12 then (if v ≤ 10 then (if v ≤ 9 then 0x8400f0102024418 else 0x100901090f0400201) else (if v ≤ 11 then 0x113040a4013041000 else 0x1a0b020804838)) else (if v ≤ 14 then (if v ≤ 13 then 0x20018002215900030 else 0x1014100481041304) else (if v ≤ 15 then 0x240164311820100 else 0x280122299c00001)))) else (if v ≤ 24 then (if v ≤ 20 then (if v ≤ 18 then (if v ≤ 17 then 0x1053200b080008200 else 0x40428018009048c1) else (if v ≤ 19 then 0x23c402a0080400010 else 0xa6a0700100042008)) else (if v ≤ 22 then (if v ≤ 21 then 0x5440818001400086 else 0x2f044000290520) else (if v ≤ 23 then 0x1180408044205b000 else 0x280000184021e840))) else (if v ≤ 28 then (if v ≤ 26 then (if v ≤ 25 then 0x11b09080800b02 else 0x14622089080002108) else (if v ≤ 27 then 0x1005004d100010120 else 0xc2240040001ac0c)) else (if v ≤ 30 then (if v ≤ 29 then 0x722424800001402 else 0x422422201800438) else (if v ≤ 31 then 0x80004140060b44a0 else 0x11068020081082c1))))) else (if v ≤ 49 then (if v ≤ 41 then (if v ≤ 37 then (if v ≤ 35 then (if v ≤ 34 then (if v ≤ 33 then 0x801a9804001a006 else 0x301a3c010804002) else 0x100409a02104003c) else (if v ≤ 36 then 0x100441000f061404 else 0x840044940033102)) else (if v ≤ 39 then (if v ≤ 38 then 0x800024a840881d else 0x2000400e0e221440) else (if v ≤ 40 then 0x12010101e80200340 else 0xc000000460098a84))) else (if v ≤ 45 then (if v ≤ 43 then (if v ≤ 42 then 0x2f500202008408200 else 0x8010500a04880a80) else (if v ≤ 44 then 0x2410809000211c420 else 0x100060406021810c1)) else (if v ≤ 47 then (if v ≤ 46 then 0x340080890f0100100 else 0x380a8000702241000) else (if v ≤ 48 then 0x37440000602401080 else 0x2a080200174460000)))) else (if v ≤ 57 then (if v ≤ 53 then (if v ≤ 51 then (if v ≤ 50 then 0x2e400201900c04800 else 0x3640d000004020c8) else (if v ≤ 52 then 0x420009000a026408 else 0x10408000745200c0)) else (if v ≤ 55 then (if v ≤ 54 then 0x81a90020082c8200 else 0x50428040001105e0) else (if v ≤ 56 then 0x84014052002091c else 0x20818000424118814))) else (if v ≤ 61 then (if v ≤ 59 then (if v ≤ 58 then 0xd0400743a0001 else 0xc3000022118802a0) else (if v ≤ 60 then 0xa9041900a84800 else 0xf058001180007)) else (if v ≤ 63 then (if v ≤ 62 then 0x895560004240010 else 0x8468e0080100051) else (if v ≤ 64 then 0x1e1000c820c06 else 0x207d40000082049))))))

private def nonadjMask (v : Nat) : Nat :=
  (if v ≤ 32 then (if v ≤ 16 then (if v ≤ 8 then (if v ≤ 4 then (if v ≤ 2 then (if v ≤ 1 then (if v ≤ 0 then 0x15bffdfbefffafade else 0x2dfffffd9dddfff85) else 0x2dcfffda5efdfbfbb) else (if v ≤ 3 then 0x1fee7ffb7abefedf5 else 0x33cffffb7bff7cd6d)) else (if v ≤ 6 then (if v ≤ 5 then 0x3f77feff737bfcfdc else 0x17f57de7efefbffb9) else (if v ≤ 7 then 0x3f756d5fe7fdbff6f else 0x3fe7fbedff1bf3efe))) else (if v ≤ 12 then (if v ≤ 10 then (if v ≤ 9 then 0x3f7bff0fefdfdb9e7 else 0x2ff6fef6f0fbff9fe) else (if v ≤ 11 then 0x2ecfbf5bfecfbe7ff else 0x3fffe5f4fdf7fa7c7)) else (if v ≤ 14 then (if v ≤ 13 then 0x1ffe7ffddea6fdfcf else 0x3efebeffb7efbacfb) else (if v ≤ 15 then 0x3fdbfe9bcee7d7eff else 0x3fd7feddd663efffe)))) else (if v ≤ 24 then (if v ≤ 20 then (if v ≤ 18 then (if v ≤ 17 then 0x2facdff4f7ffd7dff else 0x3bfbd7fe7ff6bb73e) else (if v ≤ 19 then 0x1c3bfd5ff7fb7ffef else 0x3595f8ffeffebdff7)) else (if v ≤ 22 then (if v ≤ 21 then 0x3abbf7e7ffe9fff79 else 0x3ffd0fbbfff96fadf) else (if v ≤ 23 then 0x2e7fbf7fbbd7a4fff else 0x3d7ffffe7bede17bf))) else (if v ≤ 28 then (if v ≤ 26 then (if v ≤ 25 then 0x3ffee4f6f7d7ff4fd else 0x2b9ddf76f7bffdef7) else (if v ≤ 27 then 0x2ffaffb2ef7fefedf else 0x3f3ddbffbeffe53f3)) else (if v ≤ 30 then (if v ≤ 29 then 0x3f8ddbdb7dfffebfd else 0x3fbddbdddbe7ffbc7) else (if v ≤ 31 then 0x37fffbebf79f4bb5f else 0x3eef97fdef7ef7d3e))))) else (if v ≤ 49 then (if v ≤ 41 then (if v ≤ 37 then (if v ≤ 35 then (if v ≤ 34 then (if v ≤ 33 then 0x3f7fe567dbffe5ff9 else 0x3fcfe5c3bef7fbffd) else 0x3effbf657defbffc3) else (if v ≤ 36 then 0x3effbbeeff0f9ebfb else 0x3f7bffb96bffccefd)) else (if v ≤ 39 then (if v ≤ 38 then 0x3ff7fff9b57bf77e2 else 0x3dfffbf71f1ddebbf) else (if v ≤ 40 then 0x2dfefeee17fdffcbf else 0x33ffffdfb9ff6757b))) else (if v ≤ 45 then (if v ≤ 43 then (if v ≤ 42 then 0x10affdbdff7bf7dff else 0x37fefa7f5fb77f57f) else (if v ≤ 44 then 0x1bef7e6fffdee3bdf else 0x2fff9dbf9fde7ef3e)) else (if v ≤ 47 then (if v ≤ 46 then 0xbff7b76f0feffeff else 0x7f577ff8fddbefff) else (if v ≤ 48 then 0x8bbefff9fdbfef7f else 0x15f7ddffe8bb9ffff)))) else (if v ≤ 57 then (if v ≤ 53 then (if v ≤ 51 then (if v ≤ 50 then 0x11bfbdfe6ff3fb7ff else 0x3c9b72fffffbfdf37) else (if v ≤ 52 then 0x3bdeff6fff5fd9bf7 else 0x3ef9f7fff8badff3f)) else (if v ≤ 55 then (if v ≤ 54 then 0x37e16ffdff7d37dff else 0x3af3d7fbfffeefa1f) else (if v ≤ 56 then 0x3f6bfebfadffdf6e3 else 0x1f5e7fffbdbee77eb))) else (if v ≤ 61 then (if v ≤ 59 then (if v ≤ 58 then 0x3fbf2fbff8bc5fffe else 0x334ffffddee77fd5f) else (if v ≤ 60 then 0x3ef56fbe6ff57b7ff else 0x3dff0fa7ffee7fff8)) else (if v ≤ 63 then (if v ≤ 62 then 0x3b76aa9fffbdbffef else 0x377b971ff7fefffae) else (if v ≤ 64 then 0x2fffe1efff37df3f9 else 0x1fdf82bfffff7dfb6))))))

private def clearMask (v : Nat) : Nat := allMask &&& (allMask - (1 <<< v))

private def hasEdge (u v : Nat) : Bool := Nat.testBit (adjMask u) v

private def pop6 (x : Nat) : Nat :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) +
  ((x >>> 3) &&& 1) + ((x >>> 4) &&& 1) + ((x >>> 5) &&& 1)

private def pop66 (u : Nat) : Nat :=
  pop6 (u &&& 63) + pop6 ((u >>> 6) &&& 63) +
  pop6 ((u >>> 12) &&& 63) + pop6 ((u >>> 18) &&& 63) +
  pop6 ((u >>> 24) &&& 63) + pop6 ((u >>> 30) &&& 63) +
  pop6 ((u >>> 36) &&& 63) + pop6 ((u >>> 42) &&& 63) +
  pop6 ((u >>> 48) &&& 63) + pop6 ((u >>> 54) &&& 63) +
  pop6 ((u >>> 60) &&& 63)

private structure Stream where
  cur : Nat
  rem : Nat
  rest : List Nat

private def nextTok (st : Stream) : Nat × Stream :=
  match st.rem with
  | 0 =>
    match st.rest with
    | [] => (127, st)
    | w :: ws => (w &&& 127, ⟨w >>> 7, 35, ws⟩)
  | r + 1 => (st.cur &&& 127, ⟨st.cur >>> 7, r, st.rest⟩)

private def peelC5 : Nat → Nat → Nat → Stream → Option (Nat × Nat × Stream)
  | 0, u, ub, st => some (u, ub, st)
  | n + 1, u, ub, st =>
    let (a, st1) := nextTok st
    let (b, st2) := nextTok st1
    let (c, st3) := nextTok st2
    let (d, st4) := nextTok st3
    let (e, st5) := nextTok st4
    if a < 66 && b < 66 && c < 66 && d < 66 && e < 66 &&
       hasEdge a b && hasEdge b c && hasEdge c d && hasEdge d e && hasEdge e a then
      let u1 := u &&& clearMask a &&& clearMask b &&& clearMask c &&& clearMask d &&& clearMask e
      peelC5 n u1 (ub + 2) st5
    else none

private def peelEdges : Nat → Nat → Nat → Stream → Option (Nat × Nat × Stream)
  | 0, u, ub, st => some (u, ub, st)
  | n + 1, u, ub, st =>
    let (a, st1) := nextTok st
    let (b, st2) := nextTok st1
    if a < 66 && b < 66 && hasEdge a b then
      let u1 := u &&& clearMask a &&& clearMask b
      peelEdges n u1 (ub + 1) st2
    else none

private def checkCert : Nat → Nat → Nat → Stream → Option Stream
  | 0, _, _, _ => none
  | fuel + 1, u, k, st =>
    if k == 0 then none else
    let (tok, st1) := nextTok st
    if tok < 66 then
      match checkCert fuel (u &&& nonadjMask tok) (k - 1) st1 with
      | none => none
      | some st2 => checkCert fuel (u &&& clearMask tok) k st2
    else if tok ≤ 80 then
      match peelC5 (tok - 66) u 0 st1 with
      | none => none
      | some (u1, ub1, st2) =>
        let (nm, st3) := nextTok st2
        match peelEdges nm u1 ub1 st3 with
        | none => none
        | some (u2, ub2, st4) => if ub2 + pop66 u2 < k then some st4 else none
    else none

private def checkRoot (u k : Nat) (ws : List Nat) : Bool :=
  (checkCert 64 u k ⟨0, 0, ws⟩).isSome

private theorem adj_symm : ∀ u v : Fin 66, hasEdge u.val v.val = hasEdge v.val u.val := by decide
private theorem adj_loopless : ∀ u : Fin 66, hasEdge u.val u.val = false := by decide
private theorem adj_tf : ∀ u v : Fin 66, hasEdge u.val v.val = true → adjMask u.val &&& adjMask v.val = 0 := by decide
private theorem nonadj_spec : ∀ u v : Fin 66, Nat.testBit (nonadjMask u.val) v.val = (!(u.val == v.val) && !hasEdge u.val v.val) := by decide
private theorem clear_spec : ∀ u v : Fin 66, Nat.testBit (clearMask u.val) v.val = !(u.val == v.val) := by decide
private theorem all_spec : ∀ v : Fin 66, Nat.testBit allMask v.val = true := by decide

private def G66 : SimpleGraph (Fin 66) where
  Adj u v := hasEdge u.val v.val = true
  symm := ⟨fun u v h => by rwa [adj_symm v u]⟩
  loopless := ⟨fun u h => by rw [adj_loopless u] at h; cases h⟩

private theorem G66_cliqueFree3 : G66.CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp ht
  have hab' : hasEdge a.val b.val = true := hab
  have h0 := adj_tf a b hab'
  have hbit := congrArg (fun m => Nat.testBit m c.val) h0
  rw [Nat.testBit_and, Nat.zero_testBit] at hbit
  have hac' : Nat.testBit (adjMask a.val) c.val = true := hac
  have hbc' : Nat.testBit (adjMask b.val) c.val = true := hbc
  rw [hac', hbc'] at hbit
  cases hbit

private def InMask (u : Nat) (s : Finset (Fin 66)) : Prop :=
  ∀ x ∈ s, Nat.testBit u x.val = true

private theorem pop6_eq : ∀ x : Fin 64,
    pop6 x.val = ((Finset.univ : Finset (Fin 6)).filter fun i => Nat.testBit x.val i.val = true).card := by
  decide

private theorem card_filter_chunk (u c : Nat) (hc : c < 11) :
    ((Finset.univ : Finset (Fin 66)).filter fun x => c * 6 ≤ x.val ∧ x.val < c * 6 + 6 ∧ Nat.testBit u x.val = true).card =
    pop6 ((u >>> (c * 6)) &&& 63) := by
  have hlt : (u >>> (c * 6)) &&& 63 < 64 := by
    have := Nat.and_lt_two_pow (u >>> (c * 6)) (n := 6) (by decide : 63 < 2 ^ 6)
    omega
  rw [pop6_eq ⟨(u >>> (c * 6)) &&& 63, hlt⟩]
  refine Finset.card_bij (fun x hx => ⟨x.val - c * 6, by simp only [Finset.mem_filter] at hx; omega⟩) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [Nat.testBit_and, Nat.testBit_shiftRight]
    have hb63 : Nat.testBit 63 (x.val - c * 6) = true := by
      have : x.val - c * 6 < 6 := by omega
      rcases (show x.val - c * 6 = 0 ∨ x.val - c * 6 = 1 ∨ x.val - c * 6 = 2 ∨
        x.val - c * 6 = 3 ∨ x.val - c * 6 = 4 ∨ x.val - c * 6 = 5 by omega) with h | h | h | h | h | h <;>
        (rw [h]; decide)
    have hadd : c * 6 + (x.val - c * 6) = x.val := by omega
    rw [hadd, hx.2.2, hb63]; rfl
  · intro x hx y hy heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have hval := congrArg Fin.val heq
    dsimp only at hval
    exact Fin.ext (by omega)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hbound : c * 6 + i.val < 66 := by omega
    refine ⟨⟨c * 6 + i.val, hbound⟩, ?_, Fin.ext (by simp)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by omega, by omega, ?_⟩
    rw [Nat.testBit_and, Nat.testBit_shiftRight] at hi
    exact ((Bool.and_eq_true _ _).mp hi).1

private theorem card_le_pop66 {u : Nat} {s : Finset (Fin 66)} (hm : InMask u s) : s.card ≤ pop66 u := by
  let S := (Finset.univ : Finset (Fin 66)).filter fun x => Nat.testBit u x.val = true
  have hsub : s ⊆ S := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm x hx⟩
  have hle : s.card ≤ S.card := Finset.card_le_card hsub
  let chunk := fun c => (Finset.univ : Finset (Fin 66)).filter fun x => c * 6 ≤ x.val ∧ x.val < c * 6 + 6 ∧ Nat.testBit u x.val = true
  have hcov : S ⊆ (Finset.range 11).biUnion chunk := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨x.val / 6, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, hx'⟩⟩
  have hsum : S.card ≤ ∑ c ∈ Finset.range 11, (chunk c).card :=
    le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
  have hc (k : Nat) (hk : k < 11) : (chunk k).card = pop6 ((u >>> (k * 6)) &&& 63) := card_filter_chunk u k hk
  have heq : ∑ c ∈ Finset.range 11, (chunk c).card = pop66 u := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide),
        hc 4 (by decide), hc 5 (by decide), hc 6 (by decide), hc 7 (by decide),
        hc 8 (by decide), hc 9 (by decide), hc 10 (by decide)]
    rfl
  omega

private theorem indep_edge_card {s : Finset (Fin 66)} (hind : G66.IsIndepSet (s : Set (Fin 66)))
    {a b : Fin 66} (hab : G66.Adj a b) : (s.filter fun x => x = a ∨ x = b).card ≤ 1 := by
  by_contra hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (s.filter fun x => x = a ∨ x = b).card)
  simp only [Finset.mem_filter] at hx hy
  rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
  · exact hxy rfl
  · exact hind hx.1 hy.1 hxy hab
  · exact hind hx.1 hy.1 hxy hab.symm
  · exact hxy rfl

private theorem indep_c5_card {s : Finset (Fin 66)} (hind : G66.IsIndepSet (s : Set (Fin 66)))
    {a b c d e : Fin 66} (h1 : G66.Adj a b) (h2 : G66.Adj b c) (h3 : G66.Adj c d)
    (h4 : G66.Adj d e) (h5 : G66.Adj e a) :
    (s.filter fun x => x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e).card ≤ 2 := by
  let T := s.filter fun x => x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e
  change T.card ≤ 2
  have hno {x y : Fin 66} (hx : x ∈ T) (hy : y ∈ T) (hxy : G66.Adj x y) : False :=
    hind (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy.ne hxy
  by_cases ha : a ∈ T
  · have hb : b ∉ T := fun hb => hno ha hb h1
    have he : e ∉ T := fun he => hno he ha h5
    have hT : T ⊆ {a} ∪ (T.filter fun x => x = c ∨ x = d) := by
      intro x hx; rcases (Finset.mem_filter.mp hx).2 with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · exact False.elim (hb hx)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, Or.inr rfl⟩)
      · exact False.elim (he hx)
    have hcd : (T.filter fun x => x = c ∨ x = d).card ≤ 1 := by
      have hle : (T.filter fun x => x = c ∨ x = d) ⊆ (s.filter fun x => x = c ∨ x = d) := by
        intro x hx; simp only [T, Finset.mem_filter] at hx ⊢; exact ⟨hx.1.1, hx.2⟩
      exact le_trans (Finset.card_le_card hle) (indep_edge_card hind h3)
    have hc := le_trans (Finset.card_le_card hT) (Finset.card_union_le _ _)
    simp only [Finset.card_singleton] at hc; omega
  · have hT : T ⊆ (s.filter fun x => x = b ∨ x = c) ∪ (s.filter fun x => x = d ∨ x = e) := by
      intro x hx; have hxs := (Finset.mem_filter.mp hx).1
      rcases (Finset.mem_filter.mp hx).2 with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (ha hx)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxs, Or.inl rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxs, Or.inr rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxs, Or.inl rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxs, Or.inr rfl⟩)
    have hc := le_trans (Finset.card_le_card hT) (Finset.card_union_le _ _)
    have h1' := indep_edge_card hind h2
    have h2' := indep_edge_card hind h4
    omega

private theorem filter_card_split {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn => hn h)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private theorem peelC5_sound : ∀ n u ub st u' ub' st',
    peelC5 n u ub st = some (u', ub', st') →
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask u s →
    ∃ s' : Finset (Fin 66), G66.IsIndepSet (s' : Set (Fin 66)) ∧ InMask u' s' ∧ s.card + ub ≤ s'.card + ub' := by
  intro n; induction n with
  | zero =>
    intro u ub st u' ub' st' h s hind hm
    simp only [peelC5, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨s, hind, hm, le_rfl⟩
  | succ n ih =>
    intro u ub st u' ub' st' h s hind hm
    unfold peelC5 at h
    dsimp only at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩
      let af : Fin 66 := ⟨_, ha⟩; let bf : Fin 66 := ⟨_, hb⟩; let cf : Fin 66 := ⟨_, hc⟩
      let df : Fin 66 := ⟨_, hd⟩; let ef : Fin 66 := ⟨_, he⟩
      let s1 := s.filter fun x => ¬ (x = af ∨ x = bf ∨ x = cf ∨ x = df ∨ x = ef)
      have hind1 : G66.IsIndepSet (s1 : Set (Fin 66)) := fun x hx y hy hne =>
        hind (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hne
      have hm1 : InMask (u &&& clearMask af.val &&& clearMask bf.val &&& clearMask cf.val &&& clearMask df.val &&& clearMask ef.val) s1 := by
        intro x hx
        obtain ⟨hxs, hnot⟩ := Finset.mem_filter.mp hx
        push Not at hnot
        rcases hnot with ⟨x1, x2, x3, x4, x5⟩
        have hcl (z : Fin 66) (hz : x ≠ z) : Nat.testBit (clearMask z.val) x.val = true := by
          rw [clear_spec z x]; simp [Ne.symm (Fin.val_ne_of_ne hz)]
        simp only [Nat.testBit_and, hm x hxs, hcl af x1, hcl bf x2, hcl cf x3, hcl df x4, hcl ef x5]; rfl
      obtain ⟨s', hind', hm', hcard'⟩ := ih _ _ _ _ _ _ h s1 hind1 hm1
      have hsp := filter_card_split s (fun x => x = af ∨ x = bf ∨ x = cf ∨ x = df ∨ x = ef)
      have hc5 := indep_c5_card hind (a := af) (b := bf) (c := cf) (d := df) (e := ef) e1 e2 e3 e4 e5
      change (s.filter _).card + s1.card = s.card at hsp
      exact ⟨s', hind', hm', by omega⟩
    · cases h

private theorem peelEdges_sound : ∀ n u ub st u' ub' st',
    peelEdges n u ub st = some (u', ub', st') →
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask u s →
    ∃ s' : Finset (Fin 66), G66.IsIndepSet (s' : Set (Fin 66)) ∧ InMask u' s' ∧ s.card + ub ≤ s'.card + ub' := by
  intro n; induction n with
  | zero =>
    intro u ub st u' ub' st' h s hind hm
    simp only [peelEdges, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨s, hind, hm, le_rfl⟩
  | succ n ih =>
    intro u ub st u' ub' st' h s hind hm
    unfold peelEdges at h
    dsimp only at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨ha, hb⟩, hab⟩
      let af : Fin 66 := ⟨_, ha⟩; let bf : Fin 66 := ⟨_, hb⟩
      let s1 := s.filter fun x => ¬ (x = af ∨ x = bf)
      have hind1 : G66.IsIndepSet (s1 : Set (Fin 66)) := fun x hx y hy hne =>
        hind (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hne
      have hm1 : InMask (u &&& clearMask af.val &&& clearMask bf.val) s1 := by
        intro x hx
        obtain ⟨hxs, hnot⟩ := Finset.mem_filter.mp hx
        push Not at hnot
        have hcl (z : Fin 66) (hz : x ≠ z) : Nat.testBit (clearMask z.val) x.val = true := by
          rw [clear_spec z x]; simp [Ne.symm (Fin.val_ne_of_ne hz)]
        simp only [Nat.testBit_and, hm x hxs, hcl af hnot.1, hcl bf hnot.2]; rfl
      obtain ⟨s', hind', hm', hcard'⟩ := ih _ _ _ _ _ _ h s1 hind1 hm1
      have hsp := filter_card_split s (fun x => x = af ∨ x = bf)
      have hed := indep_edge_card hind (a := af) (b := bf) hab
      change (s.filter _).card + s1.card = s.card at hsp
      exact ⟨s', hind', hm', by omega⟩
    · cases h

private theorem branch_step {u k : Nat} (v : Nat) (hv : v < 66)
    (hIn : ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask (u &&& nonadjMask v) s → s.card < k - 1)
    (hOut : ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask (u &&& clearMask v) s → s.card < k) :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask u s → s.card < k := by
  intro s hind hm
  let vf : Fin 66 := ⟨v, hv⟩
  by_cases hmem : vf ∈ s
  · let s1 := s.erase vf
    have hind1 : G66.IsIndepSet (s1 : Set (Fin 66)) := fun x hx y hy hne =>
      hind (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hne
    have hm1 : InMask (u &&& nonadjMask v) s1 := by
      intro x hx
      have hne : x ≠ vf := Finset.ne_of_mem_erase hx
      have hxs : x ∈ s := Finset.mem_of_mem_erase hx
      have hna : hasEdge vf.val x.val ≠ true := hind hmem hxs hne.symm
      have hfe : hasEdge vf.val x.val = false := Bool.eq_false_iff.mpr hna
      rw [Nat.testBit_and, hm x hxs, nonadj_spec vf x, hfe]
      simp [Ne.symm (Fin.val_ne_of_ne hne)]
    have h1 := hIn s1 hind1 hm1
    have hc : s1.card = s.card - 1 := Finset.card_erase_of_mem hmem
    have hpos : 0 < s.card := Finset.card_pos.mpr ⟨vf, hmem⟩
    omega
  · refine hOut s hind ?_
    intro x hx
    have hne : x ≠ vf := fun eq => hmem (eq ▸ hx)
    rw [Nat.testBit_and, hm x hx, clear_spec vf x]
    simp [Ne.symm (Fin.val_ne_of_ne hne)]

private theorem checkCert_sound : ∀ fuel u k st st',
    checkCert fuel u k st = some st' →
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask u s → s.card < k := by
  intro fuel; induction fuel with
  | zero => intro u k st st' h; cases h
  | succ fuel ih =>
    intro u k st st' h s hind hm
    unfold checkCert at h
    dsimp only at h
    by_cases hk : k = 0
    · simp [hk] at h
    · have hk' : (k == 0) = false := beq_false_of_ne hk
      rw [hk'] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i hlt
        cases hL : checkCert fuel (u &&& nonadjMask (nextTok st).1) (k - 1) (nextTok st).2 with
        | none => rw [hL] at h; cases h
        | some st2 =>
          rw [hL] at h
          exact branch_step (nextTok st).1 hlt (ih _ _ _ _ hL) (ih _ _ _ _ h) s hind hm
      · split at h
        · cases hC : peelC5 ((nextTok st).1 - 66) u 0 (nextTok st).2 with
          | none => rw [hC] at h; cases h
          | some r1 =>
            rcases r1 with ⟨u1, ub1, st2⟩
            rw [hC] at h; dsimp only at h
            cases hE : peelEdges (nextTok st2).1 u1 ub1 (nextTok st2).2 with
            | none => rw [hE] at h; cases h
            | some r2 =>
              rcases r2 with ⟨u2, ub2, st4⟩
              rw [hE] at h; dsimp only at h
              split at h
              · rename_i hbound
                obtain ⟨s1, hind1, hm1, hc1⟩ := peelC5_sound _ _ _ _ _ _ _ hC s hind hm
                obtain ⟨s2, hind2, hm2, hc2⟩ := peelEdges_sound _ _ _ _ _ _ _ hE s1 hind1 hm1
                have hp := card_le_pop66 hm2
                omega
              · cases h
        · cases h

private theorem checkRoot_sound {u k : Nat} {ws : List Nat} (h : checkRoot u k ws = true) :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask u s → s.card < k := by
  obtain ⟨st', hst⟩ := Option.isSome_iff_exists.mp h
  exact checkCert_sound 64 u k ⟨0, 0, ws⟩ st' hst

private def cert_0 : List Nat :=
  [0x26c489a1a10eae280c610307850088a112e280cd3626c489820745078414caa, 0x419171a605c506d14225ed8983624538a3ab841a065191720605c50aa1136, 0xc2962810021b450b0a36266059d0220006849cbaf44d89824e4589d14b1408, 0xb08c27642c62f6c4d89130411010cb841a1a5218a684589a5c51b13302ce81, 0x187409058a04008ac4f0d28d89b2167408520b1408010da285851b133a04400, 0xb149b67ebcc0b58142116274527865c188642cc1e5c51b1308d069a624512f, 0x7cd0c0b222560509057bf6c4e19d2efdb2f4409e1374c85a722c4e8a5840c0d, 0x16c9d136cfd891128938c3a062ac7cd0527302c28108e88896c4e0ac28fd7c4, 0x782cc101309d3c26d848a3c608220215fb18234a3422e993e8831a0d307813c, 0x84fdf3216f09b66244c10021433f5f046948629b09149d12f7ec608d0a05a3e, 0x4e8978d2860806270590b78c4f05027622744d06853c04ec126f05982044488, 0x2cfd891740228d3435f8004f0996642db1b68444a24e30e818a7963e68d8491, 0x26d84a20212131686d8966c251010909d0c5e301896c6c1a74404eae642de13, 0x2ef1a1b4eb859862583364a0418986e9e132cc91017e0023636d088986d0dbc, 0x3ab859864582b4066939186d991744bda1b4eb8598784c3364a0418986c57a2, 0x342cc132cfc0082294083130d7a25c75a1b4e69e130a4528106261b2785d101, 0x740081d627818188f09a812d87900010eb13c0c0c364353bc2e897ae3ad0da7, 0x10d93e69057bf280082812d879d021de132cc85c33cfd7a812d87bc1610b13, 0x50060b12c1403a3a04194785c8181715b3c26d84a868c4e8f300ca062094085, 0x7ed8d85010ce9706f9a281209faf820ca313ae899620002814af0b8f302e334, 0x50d8d874a447981b0cb3e5c6059b0a0d8bf6c9489626e800a88589a52260583, 0x4b10c3e5c758b216657a250f09b6361d2911e606c300fc03a3ab9f2f322de22, 0x1411e0b64e89b67ec488f364128d0b154225e65e13361423e64e8eae6cfd891, 0xc95b1b0a061ba7cd17145024500744cc0b0c95b1b0a061b12ef972844bcc9d, 0x6c948c57e5171d0295a1b7c68c0b0d040052c4e1897ebe0ae7cd14091458c0b, 0x16d05045e644a844d9290303e23a0af8d1626605837ebe0ae28745000a05a1b, 0x5c50c103a2832f82c859986f09c15ca113e342cc98207450784fc8b17eb9f3c, 0x331128a7c69a0a04bcc895089fb13ab8a41642de136c948181f189b65089f1a, 0x7c680997e51d11163031b6c3cc108705e1382c5422303c23a34f97145efd90b, 0x64fd89134f97141a6db0f30422ba266c822020db3f624479a7cb8a0d882d422, 0x4a317a20315422784c80006e993e5c51b251a607c432c54220265e135e3023a, 0x5cf9a1b782cc0f08a112f32261a574f97141a607900011e0b64e89b636d1409, 0x64589a844bcc8982b8a3f01152af182de0282b9f341ad8d90303d12812640c5, 0x5cf099664a113e3411a1b6c248af3204e8c82b8a3f0114c3436f8d181e0de0b, 0x3634a0f2274610001e13232305bc26686836c6da111e894093205fb22c40045, 0x36d088f44bc61d031192844f8d111e7460436d899620fc0411a5222844f09b6, 0x288978c3a062bf28f05b6120cb1382008225e30e8188d0694784d4092000236, 0x1f1a502488f782c21b6c4cb107e0208d]

private theorem check_sub_0 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x2d456d5a46fdbbf2b s → s.card < 12 :=
  checkRoot_sound (ws := cert_0) (by decide)

private def cert_1 : List Nat :=
  [0x66bcc0b0a042412611f2a626842523119af6244c0b4a0424160f8213866c514, 0x7c104a86868425229e2417c68c0b04cd7c1605941f26104b1229409d8a6db30, 0x302c2b660f8213864541f302c1096c9408434f9a114f10b332c14f813a60584, 0x1614f9308042c310cd7b13a605836c4cfa812212810a0223e66bce810a0041a, 0x5b10d3668a0f936cc19af349d89d302c280109408412aa1b660cd78954c4e98, 0xae9518161170800293b47c1008388c57a06844c0b08042415828eae5458280, 0x58a17a07444c0b680c08411097283e453ae3aa8b181615a3e08041c300b141f, 0x14f9386f98ad550562f4060584747452722a0f852c21f3406042455aa8b05, 0x6abd525261008366b8c0b0e9cd85002a1a85024527362128106cd7b5302c3ba, 0x660c0af6a109ba60605888429a0a4eb99835ed4425302c31374a84848615d30, 0x5c7c984120c0a5302dd000f08d9b4e7c99816200044aa8484030d9aa4a6c42e, 0x680c484267d727302c33a549440086e98355e4cf8010b939816a84878405aaf, 0x2ca8d98164c2065ccc1813b0c8b306254013a9cd981614f916a589c37c01aaf, 0x80432e3ad4d2786a9baf6059a9d5c7d42c4e6d525302c98413081b75eb1430, 0x22f9baf60599ac686cc0b4a043353ab939a507c9841311baf66b14343e4cc0b, 0x7e7d43a3a9cd98161500906052c32c0d9af7e4d6a036214181618e810a58543, 0x3ad539b1094c0b08817b3062619f7e7c527302c1ba27057b3502501b11100af, 0x36605bf08157410604ec32259faf6a74527302cd850b049ba660d00950212c4, 0x302c2010ab8eba349e1a06ebdd1d5c7d42c4e6d025302df8411081b75eb1420, 0x6e14da7150d43a6ebe0ac686cc0b4a042ba3ab939a507df8413120ac7e7d434, 0x4a042433ebdaae3efc2014a60585820c48a590cdb55e812bf08041c15c60586, 0x244c0b680c13f5e804846e212810aba0ac149e2b55ed01c158605b710144a0, 0x40bdb8536217330669faa5a4c24566ba0b026b4c0b08a9faf406db8850b0544, 0x2610da04a042c5660e0b05e80c0b02142aa7e109ad862054160b140a3a60584, 0x502501b6911b88369da9d302c2094094084867e0c15c605826abd98334fd52d, 0x5efc2135a052981615a9d5c7cd33062542c886d39a6a74c0b7e102371094085, 0x6a7572734b553f084e22858a0f856a75727302c2af6e212a07ea969309101b7, 0xab009d302d5090b097b358b552f4014fb53a605868410405029502f6660584, 0x269500908059af6e1562e3ad4d278cd4e810ab199816804855aa9f9f270c99f, 0x605815aa9f9f]

private theorem check_sub_1 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x2c4fbf5a1ad5a0f3b s → s.card < 12 :=
  checkRoot_sound (ws := cert_1) (by decide)

private def cert_2 : List Nat :=
  [0x215f1a740092c8234c0f883129e782cc0f820020c5e8809d68f8d273710a16, 0x1a6939b880139b8235e0b303c2225efc02d74792813b11f3c6efcfae3cd0da2, 0x8ab51014ae8d0d303d63436197b7782c9435cf1b8b303d62f441171e4a04eb4, 0x6abc90b30412881f102ba7e7cd2736d112d08e8f250275e375e485ac8234c0f, 0x5cf9a0d8841f34583cc0d16f18ad4a0432e106c81f86bd72744b58bf7cd023c, 0x4e880c5583cc0d686c1b16ef05924a316a2031173c6a3c422020d8ad182c941, 0x1e0daaf24c4d3c6089693881573c6a2c9315afcf8482b07981ad1f37106d28c, 0x3040dbc60896938cfd9353434c0f58d0dbc268808762dc800250c62520c8598, 0x690581216156331a607a53cd4e8188b5bac1e940826abdbb134fd90b2401a0d, 0x242cc0f0c9c61d028a1c16a78f93583c1a24e30e817ec859201106bf3e6939b, 0x4a04ebf642c90088fd92c1e60f3436d4d1f2600922022210c7e7cd353c95a1b, 0x3cd579f26b078478c1f32168938c3a062001acd63044d0da7343cc1f2619a9e, 0xcc4d08004a1ac18f983f3e09e135ac85b55e4989e364160f108938c3a06331, 0x26f19b436880847cc9f9f34d4a126278c1000207c578d499f7ec9a1b3c61101, 0x4a78c0378d4d1f262d93f004a222369c5983e4d28110002b578c112f86c5641, 0x100092f0afcf935ac929e6a740c43420db404b403f3e4d29e6a740c416d0d88, 0x7cc1e0b64212810a022335e893b5283c4010a15e307cc85c320c5e30686d39a, 0x7c6939b88f9a30449cd814a7c9b2166078784d4034369d12f66d4a1f2660786, 0x3c04e981e0d94160896b5784cf9a8848da53c04e9f26c85981e159bc60897b4, 0x44bda9d0294f181e2229f4a79f1a303c1b216f18417e7c9ad28d57a202762a5, 0xb1939a284813c66bd13030412881e79a9d02162b282c1f3478cc1ad642c914, 0x1f34349df9407058225a4de335e48598209440f3cd4e81]

private theorem check_sub_2 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x2d4bff0a4ed5db923 s → s.card < 12 :=
  checkRoot_sound (ws := cert_2) (by decide)

private def cert_3 : List Nat :=
  [0x20745130815ab624c48b35cacd0388d99a844acd31226081d144c2078450caa, 0x40d08b1340e22e6088c104e2940826102b140c859268ad7330711aa844c9018, 0x88d0e8a6844c1026102336cc112f40c85922910d366089418204c204642c92f, 0x16c9031226081d144c20666d8914070d1313a60813080d9b660897a0642c914, 0x4e28ea5103cc1088c0a3660ac5b24060828104c2064e4589d14cd792280e22b, 0x8821b335e8939a627423c270590b4a207982111a335ed143216acd130815891, 0x32d9290303d391627453e34ac9848ccdb0b56bd1182011391627453e6504984, 0x304223266b8e8a04d142260657a0642c925223cc108a4cd3c66a11025f0590b, 0x66d983432b5128782c92f409488f304233c66b8e8a68a11046cc0caf249488f, 0x56b9983868172b10a05925e80c103a299830efd92d2612191607453f080a0ae, 0x62c96a714cc1836275aaf2460825103e22b7e109ad6a74527242cc1050203b4, 0x6bd9ae3ad4c104a207bf64b49848ad57a714cc1b450c85930818c104a207c3, 0x6480c103a2998311089bc16c969820745281015f2e564c2435e4490b4e29a03, 0x868173c406081d14cc1845d0590b56b4c885089fb624f82457cb890b3221422, 0x864daaf44a12906c3da030afd8ad261218b7e109ba6cd490b30402ad32d1422, 0x78d5d325089f84680c2b15a657926c948181f11fb26249290303c2345089799, 0x64e8eb15ad9290303df34564c245782cc104e281b274758ad7cd1593091042f, 0x6481892169440f30422a84474533060df327ec49204a40c0f88649bc169c502, 0x68a11273260825103e2182074534060d4224e644436cc9a9d660c12868293a2, 0x4e644436c893bf0809d336cd4ebc40c490b4a40c0f1115a3c6ac491d14cc184, 0x6aa1125209c53e08cc186302cc881f0d8bc40c568b566081d14f8241061d422, 0x304138a820c33c66e8eb5862023e820d9ba3ad452744b54081e8129013085bc, 0x14225a65f847c4938a820c33c66e8eb540948181f116a27e11f12]

private theorem check_sub_3 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x2d47feda5271f8d18 s → s.card < 12 :=
  checkRoot_sound (ws := cert_3) (by decide)

private def cert_4 : List Nat :=
  [0x6658c0f7c10334566939b8651d335089699303c21a6af05ab7e5093e0910525, 0x74ccb3f5669f048af1bad449cd981e11a9d74ccb3e68ac592887de0b327d422, 0x86edf1a6ae99945a100a2506c807843c58a78dd6991648c0f08d14224e6da9d, 0x76fca1274cdb35228968c08062887eedf1a10a020144b4a2036403ba66d9a91, 0x403cc105a640841919f3b34ad4224051d11304032d320420c86d9e20304013e, 0x566888f3a3021876f821e66d8d902d10c94508959a04f9dbf2849d3378d489b, 0x767cd1e08186274404ec368cdb0b56d089f2011f3b307820c4e8809d8821422, 0x2110608782d59a3ea088f08f9d983c106274404eb36c6c8168a588361ef0598, 0x6689381080d5b47c4859f7eecc1088d5e207c49a11440423a66d9a9e3efdd98, 0x81860b3204ec36c69b335a89e204e442347c485ab74782013a7dfbb30422ba, 0x36807918cfddb720599a25010f013a1901b68447c3168943c40ecc102cd089e, 0x5089e2076608160875d1e08321b632a11015a6409d18edf843c619bc6e40b34, 0x7661f121e4433378dc8163ae8f041911d337ead4227c4820c0a80d90303e1b5, 0x66d87a074740843d15fbb74cd00f06ada3e242d12718100c46a41fab508901b, 0x68acc0b18b5e200a75d1e08054224e44fc46cf9dbf564858c5a11a28449c8bc, 0xad4f3a665901b68447c478dd01b7c4910108fd5b4507da9174ccb443031f3b, 0x164a33a66b512736807810815fab68a0fbe766059288d5e377eacfa87c49101, 0x3c6eb51332c0dfab68a0fba3c1009d406d3911ef9d98]

private theorem check_sub_4 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0xdcf829a5ef579d12 s → s.card < 12 :=
  checkRoot_sound (ws := cert_4) (by decide)

private def cert_5 : List Nat :=
  [0x566989d303c5000cf991626121945cad422303c1b778d4b0a7ec493e0911d19, 0x5088c0f660c2bf627450086f9e37508971d303cd030afc23e240219678cd422, 0x1e15bb124005335cacd0388f1bb3066959308fd92844009181e2211d78d49ab, 0x1e15a3e349cdc326c85981e099bc60897be34ac9848828a3c6a4c23f64a1118, 0x60897b4566939b88bd1283ef05981ef820568acd27370cb335e894313ac8598, 0x44b618a6abd1284e6cc0b660c2bf6274500864df283ec4eb216607be08159bc, 0x58c45ab4e6da96303d9830ae8eb15a01faf44a0fc478d45ab303d98308c5faf, 0x5ec85981ecc18a0015a28449cdc326b8fa7362cc1308d01ba0019abc60897c3, 0x366078a0015e0b64e983456b998388f1a8b64e800a3e6078568ad733070d135, 0x7ec859201149ba60894181e0d7b5782c93f64b498466b959a07145355ea0fa7, 0x6a74c0f7e102b4566939b16c968025119b044a160f300daaf66b8eb4066939b, 0x645962b16607c444b142e3ad0d8f30fc005782c92f6ec96a2605a21a608941f, 0x862de3758a139b1e60592680c3353ae981686fde375c7c9007e11a030ad4eba, 0x11097b578c0b3258a0798680c34200b9baf3ea139b583da035a003353ae9816, 0x60599375eb15a83ed4ea7363cc34062610074c0b3578dd92d58a07985e49a03, 0x78dd92d58ad41f4e6c7985e49a0310e98166a761bc]

private theorem check_sub_5 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0xd4bff984af5c8c19 s → s.card < 12 :=
  checkRoot_sound (ws := cert_5) (by decide)

private def cert_6 : List Nat :=
  [0x6afd5a8445850c061501b20607c37c818ae56a1116143018530edf041b0db19, 0x60439876f820d86bc52e56a1131246c8201e3018630edf841adde352c2a23c, 0x86d972b10a013c6ad8da07ec493e08316a2020e298782d5ae62b5b0f10a0d90, 0x6ab958b180c0a2506c8081e1068984c5e0b56b9f3b40c4428083430c5a88083, 0xe8938c06061be10fddbc6a80788506c8041a19f2e562c90c5a8808388f9dbc, 0x4c568c5e81abc1649b34060420d7eecc103f19fb66abde20562d8ad3e40c0d, 0xcf9bbc1649a1b20606c41e81a96180c1be6ef0592686c8181b1113f58ad3a2, 0x78d58ad44a022e4e305ab6c497a01ed018108362905c9c62d58a07a06a58181, 0x20c3b55e8189686f9e37403d10106b95ac507db352cc49347cecc0d8a31f3b, 0x44ecc0b24d9bab58d4b055c9d1283ed0684020e22016ad6a2507d39b6c3cc0d, 0x50b07846abdbb12c106b4060620b78dd71f1a11a0308b158b303dab624c4b44, 0x1e376c3cc3b369c22e56b141f6abc9312c106b406062b6369d71f]

private theorem check_sub_6 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0xd8f2f9858b45bd1a s → s.card < 12 :=
  checkRoot_sound (ws := cert_6) (by decide)

private def cert_7 : List Nat :=
  [0x40cde0b3034e8a3c0c0c67ebdabc562cb103ea0da7663439d1478181863d6be, 0x2a2331a60788008188b5615127180c0c33ed5fab4e441283e40b085ed5b1b, 0x6244a0d060429b103cc1086bc53f62a110106305ab26cc686406c8181e9cc88, 0x3c0ca0d88597bf6cac9a844c488466f10141a6c40f3040599020c64516ac9b6, 0x26ac5b6369c89f50506863ac4f030240c0f100220b56a0f9d020db1b4e44798, 0x3c0ca0d66d87882d14f93566d3941a0d9bc16301a20264fa8206078801158bc, 0x8821fab16f10005088c0d0a4db1b2059399103c8c4062d5a000091271874098, 0x26adf941a4001b4e89407182cc813b0c7b626ac598200de331a510224e30e81, 0x3ad4f0303153bf5088f1826593910881e331a51fb6364000c166409d8af1996, 0x3a29610242cc0d0af18225a4e18310c0b135a40c0b2411a0d66b143c6e207a0, 0x631b8a0880d90303e1b532f098b2409a116a7852c6634c1044b461d0315a91, 0x343c88578dc816267451e06322284480d826ef099614757330632218508998d, 0x3a0623c6e28eae58a081b242cc0d0cb51302c4dabc403c8c406cd7284480d8d, 0x34c062d262c93522880873680798210c52c50b8f0a2c40d846834c0f228968c, 0x3c6069a5a8981627159ae6e416282c4d1010ad0da01e45a9e3034d4418cd70d, 0x1a51aa8440c60a001551b20607c326c4cb35cdc82c504859d0215a1b403c8b5, 0x44ecc10360050578a87b66a50684180e22844d4a0c0828004546c8181f0d9b3, 0x28819162000e8a3c106457660800147572b50886840cf10322caa1836cb95a8, 0x764d5ae50899206e280120c6c8181ea998d08301c46af152844ecc035cacd0d, 0x4888f0ca8b32406c9bb3034244764d5ae6481e2a50887910834e8a1108803, 0x360090f221ceae3c106435089d983c1061d56687910d08a1678dc51d5cad422, 0x4a1985089d98206c0121e442ab5c5069a3a28f041911e3c6e6069a56a1120, 0x22159ae56686946e400123a28f0419159ae6480daa5088e8c084d59a0e51b8a, 0x28d6193642de30267c80008d57b35c5112718100c41ed18b2406d52844ec98f, 0x60f15046abd9ac288938c080481f5c20045642cc10002172718c11010cbd9ac, 0x2a1b618d57ae3ec85880011e306c6d5137660684189d101071563b302d936, 0x26ad722020d9bc6a506aa3640c0f3ea0400151572b78a8a0d30411010a7d408, 0x1014a0d08041c314d9aaf44a0d90642c00a020c33660f150f30ec9841b1173b, 0x149cd880110c3b302d5bc548938428342010640fa8100220b56f152f4460828, 0x1e208003e289ab16c820d0ecde35280e1a2608941f02109ab78a82b55ecc194, 0x862d5b5289c51f201008584cc42a1ec8583020d9af6a506a7362000a884d51b, 0x1105ab507da94543c2010a40da714021b36abc5ab78a938a3e402841a50181, 0x78c159a36402a25e30201865078a78c1aaf16ad41f543c2841a50181206d38a, 0x78d4592364020d0acd72b340e1a2764de35364110108cd72b343618c764d90b, 0x764d6b256b8d9008bdabc164820d340c0c46a68d9008041b216ac9ad86cdd93, 0x88cd7b2166081b54acd08501008784c19af642c6303040daa10691010f08994, 0x3034d2b5c40d8850d8922021e10c78c85ab34214182011e336c6d5225e30201, 0x30d48a2021598d34217432631b125e894083640c3b5ac972b0e68684020e1bb, 0x30342335c20d0388899203040daa10a1b126a451010eb998d34ae1b2406d510, 0x31042f40c85ab5cb550850608060834d03030db36242d5b240d489b20149bb, 0x764d6aa5e81a9136403041a68181862c9ab5aa9a91304022f40c85920835983, 0x30402010acc19a56b96b2406d544764d5ae5e49a9106042ad6480daa86359ae, 0x207d12718100c558ad6aa449d920207c5920c4dd981a1218310d5d935e49a91, 0x1e606c464807aa764d10108d15ae663619018b5532402c90368ad6331a4dd98, 0x6c9000242d9ac1e606a250d01818a4d92036a9d9300491010aada283eb99ac, 0x20d6b2164804536d142e4e8980b241152d648078d660c08488417276e40daa, 0x25106b4560572744a0f8d660c0845ac859201147b044607825cad6283ecc684, 0x3010083680d9ac56b93a2507c5b2400094558ad6aa06041ae4e8941f16c9000, 0x16482ab68a0f9a369c88f4111a2b766081f229cf0402745920f0842d66b553b, 0x886dd933ea021e642c20c608809d68acd273648a37200228f76608373c1009d, 0x449cf0402741a028dc400867c5b216acd37287c8920014f18764c20c608809d, 0x3078204189d1013adca12002221f764c21e0275a1108a11273421b944000844, 0x7660f0426d159a4e462b7280513018740bb307821368acd27231403456c903b, 0x5044783642de302c78c3b261062f4404ec5286d92028494086e402226030e81, 0x1cd033c606c326ecc1e5cac99a1af1b9664880920020fa8583c8c318acd1f, 0x78dd71d6458f9124002ab16607ac3c1069a07111375e8809d5ca160f22c8592, 0xb143b303c8873ab8f04030cd375eb8eb02cb400458a0f911e68181083620b, 0xe7d42c1e461806ebd81664b490058a1d981e44684020c4c25cdd7b02cc9692, 0x6ec0b325aecc0d08781813abc9083ea160f230de302cc9baf76606843c0c09d, 0x44bcf040274f900d08a0b608809d04c902f242da03189c8ac2834c108a4c43c, 0x449c89f20b16aa5e803341a10f0386d982d5440f914ebd0341a1a1016cc08a7, 0x585018c4e8809d8a61d98207c8a706f152d6481b3044bc93456b0a038a11b30, 0x58506c56481e2a6c48f9044042b456b0a0d8631b3024bcf9106f10325aa9a2b, 0x211a283e6869228dc800883c61e0604ea7227c80478a96b240d98225e49a2b, 0xcad7141a6a1906ed8c1e440490008d069458ad92078a8b443ec8b1356b8f22, 0x12f10322caa1936cf15166460f2b34d08a2021e1146481d9378a9b126845101, 0x1ec85983c740900015a114e89443284dd983cb95933435b3758a1a114404900, 0x56d089f3510a226ebd13050b08181ea82a000485b24e45a0d34b8f0302762aa, 0x114fb76cb15ae3a480046481e2a2cd089f340e21878a87b63c1019620605b2, 0x164803c6e40b2a68ad60f227819a1a1232c5605bbc543db341a10f0340c8592, 0x507d71d1a1032d645880086c96a83eb8e8d0811e372059843243c1ae3a05032, 0x81d62b5c7d44300497bb309c88d081162b5c7d4325a0081688f1e306ebc5ab, 0x76613911a102366e40b3058ad71f50c85925e822bb302d93660dd796549c88d, 0x200033c16c8b2a34ada114f10f04027480006f1816642da2b347d4441e516aa, 0x5c782018add781642de302cd141f3434eae3c100c5003db30507dd983c1009d, 0x8686b4229d92d0040b1d5c782018af192d5e485ab06dde302c41a283e6869d, 0x8cecc0b64d98375ead61654a0f873435a114e7571e080620024bd62b507dd98, 0x2c56b55283eecc046cdc81660686b4229d90b24bd01d5c78201]

private theorem check_sub_7 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0xd8fffd85ef5fbd1b s → s.card < 13 :=
  checkRoot_sound (ws := cert_7) (by decide)

private def cert_8 : List Nat :=
  [0x4a40d8534ad714071833528b4ca82a0d941608871a62485ab769481b0b1598f, 0x88bcd2b030590b32bd10e785543b4a40d858a51eb102f0aaf443993a60645bb, 0x562cd0306c96b12439da5206c2c460c56bd50ac59a0611e3074c873b4a40d85, 0xb0418684216bc7455e3504a1eb21c896b1242ccbb4a40d8582b959a0719415, 0x42414a2865043a2295b125ef5404766081b0b0572b340e2125ef4c1052e88bb, 0x5cacd0388f5b120c61d85820c22f42414a274c9eb123120b20c61891761422f, 0x22954a2508423b3040d8582b959a071093a2295b2944bcc920c15da1206c2c1, 0x56b8a0374ca0b122ed2b636162ba64458bb0a0cd2b5c501c15e894068841d32, 0xc68186765c81b0b0dd115a19d8506acb90522e1887abd4a250857990c6021a, 0x206c2c45ad983122e952b2e414bb0a501875ac85980d0c43a2295b2e562d4ad, 0x60452a916a0304645dd981c695ae280e21b5cac5a93038d0308e98364a45d97, 0x16a60ae10681c46cb5891522d406761423a60d92aa645c8181c695ae280e2ba, 0x246c28682c1d33070d9ae82c0b924a44d850b08d187aa1d113039d850840bab, 0x76141291648b9082c1eb30711d85820c1291648b9086e842e56214352295017, 0x2aecb9036160ae56681c582c148b5669a914a8141524383bb2e40d8586cda91, 0xca4821508a1ae56a5141060dea842ecc4336e89352295029164870474c1ea8, 0x711eb24060ab522ec2846084829450553d660e2085cad2a01065e987616083, 0x64452a944c0c845ccc19a56a10bb305621b5289a914a801bb4240d8582b959a, 0xc815ae10645c420e94a26065a9176142335cacd03650552540a109030562c1, 0x5c214218af54221d041836cd4320362d5ae106623b6cd510e761608308c5ea8, 0x6a181a9445cc8b82b959a0710dbd7ac4c97361608308d9a864095129166072b, 0x20a45b2862032b42d8aa21cec2842e4148b32d48a5401a0ae10681c57685291, 0x280e2ae280cd31229553042d8aa9166c288845d5a16089b156245d85280c317, 0x1039b3044a0ab528818918c418914aa98196c5423216a510e768481b0a695ae, 0x630d1415ccc1946a698b042a0aa21c6c288842d2c154ec28256b998334c8599, 0x56698c382b998328d4d3160854153038d851108bb5280d9982a6c28482b959a, 0x7111176c550146a4423b302d5a18704435280d9b21c60aa842c0c9b0a1e0ae, 0x1c6c28660d8aa842d4a2062462176085920305589176142a22eac5a966d9a94, 0x624618b1c61d8536a85a92aa02b35cacd036a5103123118335d0550334a4598, 0x42c48b5281172b340d9a84438c15886d733546db155085d85066910e0ed4a20, 0x76141b35cacd036a51031231073666acd2028d48bb0a151282a60743830593b, 0x40c94a208ed0a82a619ae56681c46ccd4a2566989108ed0a82a621946c55421, 0x6cd48b1]

private theorem check_sub_8 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x23c6fef270fb7c968 s → s.card < 12 :=
  checkRoot_sound (ws := cert_8) (by decide)

private def cert_9 : List Nat :=
  [0x8a0abc1c899866a501c420a51140609e0e64e952b5d0142176608000b15b31, 0x56cc335280e22a52880ab5d0142166f1a9406e951b0a0229874c972b543dd85, 0x5cadda5806c28008f0aba64394a250847b30cd4a038ac872252140035d01421, 0x761423c543db1534ad71407103287a8873c6ab95bb0b041866c483201f0dd10, 0x783913534ad71d8d0088f40d4ebb0a11b1578389415cacd0388f5eb21c8a011, 0x44dc2b306114217660a8e648001288a9ac022ec282650550f40d99832849415, 0x44cc18256ba028430c0180add4a21c4a08308e99bd305574050855c440b95a9, 0x64b95bb4b00db21ccc18552894211f0c0294414d8256ba028430593a660e229, 0x806c2b75cadda5745490e10a5128423e1c03615bae56ed2b306154a250847c3, 0x24a110e305622a7aa9e0e44a5d11340c296648000576603284311b2e820d9bd, 0x645829b8cf1ba944a10b22c14d9a0619d0040948c330ed0b240681830cdc280, 0x566a01b50543370a00914863d9a944681827aa0aba00f07120cddda11e452a0, 0x2b00885848904154a4ea23860aa5221602842acd1440c871288160b27694722, 0x2b00daa4a460b21c4804582a949d566a01124382a842ecc15870553b42acd18, 0x4515da5566a01b44399160650337785540686007a93a88e2b34dca045085d98, 0x44a55a106ec29b6c961ba0ced2ab34e8ec036119410651eb70a58abc501890e, 0x1cf0ab64a455a152744c20ac872238ed0a93aacd362a0ca40221400984a9e0e, 0x1c4a23a4471da1527559a0651e800cf07322c5601b6c948c480681947ac8e22, 0x340e0a21cf10293a14b4022221367b00da04aa51052d041857aa10bb30d9bbc, 0x650ab62438c450b0419a5685d9c44a4e8e2419e370a58ac0368129188ece2b, 0x767159a2a5834036a9291820ca20011073c54a4ea2389488480a10ab3481941, 0xeed0a82a621aa820cd2b388949d5459b1280443bb42a0a988681bb6508549d, 0x38acd322c15da15054c4036d9291820ca120115bb6280cd2b388949d8044900, 0x3c6ea4ea2]

private theorem check_sub_9 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x33cee4f273d77c069 s → s.card < 12 :=
  checkRoot_sound (ws := cert_9) (by decide)

private def cert_10 : List Nat :=
  [0x1e2073b0ad0186789172b170d7bd622d5af44d87bb0ad0186783842e490c33a, 0x280e22862d9abb0a0a02848485bc1c207a07ac56a24f0572b680e3315af53b6, 0x2b0d72f443c4270cec28468ad714070de2e4eac5b21cec2846cc1e2a1ecd7b5, 0x70c736603c4270cec294061590e68ac5c35ea87b216d433b0ad01856cc112f, 0x16ada32483c43b0a15b30449cab50ccc19488c1b0b563d5154eec2856619a94, 0x1e4568676142b41c20d0386f5b301ea840e562dd85680c32d28f538686917c0, 0x6d14064e45e2a1ed98456cc16aa0ca0791562dd850c693ae280e18e16ad71d, 0x1e221bc6839130066888f6c55d850cf153d642e1ae0cc968b56ec2833421714, 0x349190e111200b56d0d240651d850ac1eb21c8a18f7ac8a0368add85086a011, 0x78d980f229cd2b16ec28578aa0b21d0d4147aa98226c55d85280c2c022d158b, 0xa1e14068ae0aa76141b217008a4349d10e1111b4164d15bb0a0cd27223c443, 0x8669e4154c11272aec2841e45a0e10c921a562e2345705532483c40e449cabb, 0x5cd893b0a096b27a9d128804478882b95b4071571d223db12761422d64f5422, 0x54b5a1176141b27aa110e86d8d1216ec28254b59201ed98225055a116a681c5, 0x76142b25aa87a082c1b33071144160f59a82a8873422485bb0a1d92d543d043, 0x761608306f552d449e01168ac5c480453a27615a0309099364e45a9d562c90e, 0x1e81a9d4e55d850f0553d660e18e660da2b6a7478876142b080453a286c8708, 0x61041b3484600b251198368ad8226a753957614324230059286aa02d16ac8a4, 0x1a2b5a89a9d4e54788761433d]

private theorem check_sub_10 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x33c7fed952436c968 s → s.card < 12 :=
  checkRoot_sound (ws := cert_10) (by decide)

private def cert_11 : List Nat :=
  [0x64b5da56a7433456b998386c20b0769571d686c23c6e14b1564f54225b10d12, 0x4eed28582c8b33070d43b4ae8ab4060de370a59aad64f542288b94154e6c2b7, 0x2910d3278dda2b769429f09041b37ac96c0369d13a2a59a9d8af1a9d74dc29b, 0x78c1da562754064e6c2800cd15ae280e1af7695a1b0a001a260f0aaf6e199ae, 0x608989d806de150a0033456b8a03861989d5cadda54e6c2800acde35280e1a8, 0x820c3355edc29686e943306d15bb4a0da946ec4eae806c29f78c11272b15da5, 0xab8a0334ae1bc769539b562de0e0a002b35ed4a0386c58ad769539b562de0e, 0x60599836a693ae3b119af769539a562c241605828086520af00b5da54e6c296, 0x6516868abe03456ed28328e8e8562b40052d0d3bc6ebdda55a0029b562c2c1, 0x1cd0daf2acc30582c0b05010cd1476957a2747571f0900d2b686d8bd0014b41, 0x369071f605989d562d3860f097c016ada0e44c20b13a157b30c9cac30aed2a2, 0x7acc32d00bdb852c5621a769589d3e3998682002a744c0b15806da2b1711da5, 0x62ed2ae48ac5836275d302cd0d853e396807a9c3455f0583b4ab8ea21cd0d85, 0x44c20805b00db4562e233769521b3e3a00b6a182800ce98224e55a2b5ccc1c4, 0x70c2c106d158b80b400e3e15bbb4a1dd302cd4ec34edc2bb4ad4ea72a7c705, 0x6e182bd60896807475a962b0572b680e2bd60b43353ae8aa21d0058682b95b4, 0x769521b3e3a00b]

private theorem check_sub_11 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x33cbfe9b4ac744869 s → s.card < 12 :=
  checkRoot_sound (ws := cert_11) (by decide)

private def cert_12 : List Nat :=
  [0x4ad8a832819eaa2c140431cf58b64aed0ab58f122944d01871c20b053f0dd40, 0x5275e9458140444ad92bc4888e3b42a4ebd00195b406516432cad0a93ac4e3b, 0x4214fb62a0040478a9eb248d15ac280d89c44a4ec564915a17855a0308c4e22, 0x3ad8d9406f400684455af42a4e9f1cb0a3d0015b2522d0dbc48695978870b3b, 0x36ecba9161cd245c501c31cf121b6c95d8074754a25e38f94062213c1c897a9, 0x76857a22f0d2215eb0a2e3ad8d8334f4006785d129170c8af42948bd00e8eb6, 0x42ed2b636d019458f40067468fae3af0ba2522e23406516364af403a3aa4586, 0x6c957a1522da030ab841b0a7e1977ac57245e8548b565c2bb4ad8d858639d2f, 0x7614db422c4d0388f173d62d92bb42bd12916ad63c48d01885c20d853f0deb1, 0x340deaa36140457685b15642c1b422c4d037aa8d85011112944bd0bd000db25, 0x2ed0af4471a1b6c948bd28b02808a69e2c1ca45b22eed2846cc10af2ad08b1, 0x4ad98215e562311cd8d8800f592f42112bb0a7c8b456b0a0362711293b1549d, 0x5275291486819408ece0b565db3042bcabd546c2808aa45ab2e501837614daa, 0x56b029b54f40088a45da522d149d585021744705b26cc10af2af551b0a0229a, 0x52741b660897951095d8500718bd280e2ab642ce22527419408d98215e55d97, 0x5275b3042bcac464d019458c4ea916c92056cc112f2af551b100223b6490daa, 0x4814fa22e1553d00212b66085795527589c1714a03686d525100029f0ac4e22, 0x34065161b]

private theorem check_sub_12 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x13c57de36bcf24929 s → s.card < 12 :=
  checkRoot_sound (ws := cert_12) (by decide)

private def cert_13 : List Nat :=
  [0xa581ae388949d686db252311e1d52582ac1c0de0b38ecbb436d929188bde9a, 0x36d92918cf20ac1c4813b2e896a15c705a93ad9b852c55a1b40948c642b60ac, 0x300d71c44a4eb43681291885892842ecc025c711293abe0ac284992d0014b34, 0x3aa511c5085d982b159ac82c192d4a4422e3aa511c5085d982b10dac50856bb, 0x5ecd6145c754a238ed0a82a61a1b54948c664dc2ac6705834221192d549502e, 0x5a002968ad9da15c74c0b06cdb3728b20aa2c1403436812918a89b300a00137, 0x2c948864051b8536d1415303a2415085d973039a1108b20af405171c16a4eaa, 0x5e800442ccd7a160096aa4a80a293ab8e0b68a0a981d142ad42a4e8b38ecbb3, 0x6ebd9ac28b8e0b52756aa36800466e516284a45a1b1c61d970cb8e0b52756a1, 0x2cce18b7854b32227d89d82002bb302d5a18688d946085d974a441b45054c0e, 0x5f0591642c1e17565541f1c61da522c4e464a4589d765d4153e3a0800cbd0b0, 0x6c95e2482001bb302d5a18659e336c5413b302d5a12caa08011108a252740b3, 0x550e0aa768429f6275b15002034217005b24860abc66ad0c10014fb13a22125, 0x3b04004508539148ecbab167220e2ced0ab6860ab66614fb13a0040782c923c, 0x80bdb25507d49d4861d9c82003c256854293b04003765d58b310c8c05ed92a9, 0x66bd0955020718765d58b39148c05e853b64aa0fa93a90c41001dd97782ce43, 0x17017c164d15a14ed92a93ac4e3b30214080014fc378f154164a4e800a11836, 0x6cc20aa4ac8bbb303a22866bd4246275a0e3e15d970d040084aa90b06c553c4, 0x429cab666612293a7c28984d99b456553a93a3840584ee0b35ea4eb13814004, 0x1038f8501159af549549d62712180a858362a9c40e3e140442ed07084b00bab, 0x52d01ba0015d8536d92c35cf18b456a92b248a4eb138160306ccd7a17660aa7, 0x642cc158688dba64b15b64aa513b30d01865e8539b80a04000a7e22f42a1622, 0x740022e66b141f8661aaf769598374002282a6071f86ad5a1769571f660c23a, 0x74a92b22eecc0e88a1aaf522d917769422160e8aa866b071f5d11aaf42c1917, 0x642d4c56abd0b0765d48b0a002ba2ad92aa86397355e2d4ae4ecc1850015b30, 0x60db3074a92b22eecc241c200053f157b406140026cc1d2a4aed0af2a61117, 0xa7da030e95d981c221ac1c7c2884ad9aa9166122742d0188845dd2c562d4b4, 0xa0233406cd62a4aa459848158362a9d0881c7c280885db35802d4a24e855ac, 0x6c948c100e8e0388f14366a95532480dd982a9d0a261005a968ad633062071f, 0x6a7620b52753917470b0508ecc0b565e1b682c96ae56754960aecc2f241939b, 0x8ad949d6e14127368129174ccb353861d97243a2b70aecb824e6d02522e9996, 0x3015525229cd925edc28088c97a0562d49d06e8e2e4e44b2a5a002b22eecc0e, 0x5ed4e03881572b16a539b40942355edc29630ecb921d11d35380d9ae56754bb, 0x22095ae3aa4598765c90e6659a9c071502d549c8a540607122e1572b16a4eb3, 0x562ce038c157b75eb40024e6d52522ad71d522cc3b2e487332cd4e038cb5527, 0x4ad8da45cacba77a2d4868439d3d4ea4e826cc1d114a6122e1039e2a5ac8bb4, 0x76f53bc486db25761212736d928284615ac562d4bd4ed0184785dd98490c43b, 0x36a8b441cd92ae3ea45bc2ed01854e6d2187b0dea77890db616a571f680c342, 0x88b403d4ea4eb02c11a2b16701c34a916807a9d49d5c908a50aece0b565d836, 0x765da0308c1b1b54597084a44fc416d983d4ea4ebb2e10b2a5a00434562ce03, 0x380d6800ec8bbc605a19b785dda5227d49d6c6c4160cd15ae380e1bd5a01ea7, 0x380c32d54584008644bb27661a035a002302ca92b686b962b527571f2295d98, 0x527419c5a003424af0bab58d92a93a0ce3b30b400784598362ec95ac5275d98, 0x242d4b074a96a18a1573660ad6293a0ce3b3020006785d92d550d91778c15ac, 0x11096a17a61da56c4803a44a59160f09a3c7a60ab6645da0308d5e204a4510e, 0x302d48040a8b0476856a22ee990e68462367a61da522e90ad44a40126c6d916, 0x86b54a25a84b92680c23522e981686814a26085a91680c220645c90086a8c3d, 0x445d032164804454a512522d4b3042d018574c8b92010cb92680c13522e9816, 0x16d01857445a962b0d13b4a45aa160894b4064800684c9a915839a0306ed0b0, 0x527620578b07291648bbb4a80db406190b07a016ba22d4b1588ed0bd0080d92, 0x645a0830aed0ad4471b1b100094422b593d30d8925110418568453a156e8e22, 0x6c483b4070562b86b562b806db255275916680c33b429d11c860162b5275e98, 0x36c8b084ad890482b15b406e8e225275ea742ecc455275d1c7a61da54e6c416, 0x76855ac0addb12002221160855ac769489f305598324003b5388949d866d940, 0x44a4ea742ecc158ab15853ea4e8010d01854471da14f0db0338898293a60a84, 0x660d6800ab07122eada9c16a4ec4606e0306e212aa0a7c0120ad15ac660da9c, 0x3ad4b33061a118010402d4244fa93a115ac1c48b987accb158871da5227cc15, 0x30543222ead0ad86cc71f2295da16a74b15660c32b2e8948b8688bab4244fa9, 0x3ae8a96865cc3b164872c5274a96820c3222ead0ad864549d6a44f8e242d2bb, 0x1ce96a156b1e9876960830ad4eba2a58722522c9447a605a95a8471f820c2b5, 0x42b5a0382b148b309029f11084177a9d2a0765e08309005ab42b5ab66e14b44, 0x5b005a982b15b407112bd4e856b407056291661225401dab66e14b436cd5ea7, 0x3e1413b30f53a144b600b52ddb352c220ac56d01c64e85a960a7de9848482a2, 0x16acbb66e14b158a44ea922913956e159830a9552d0081d9c16acbc46039212, 0x8659da1565e00b4e55b374aa949d0eccb35380e1805a8549d050403d660dd9c, 0x660d49d6a705c05a855977695b370b19bb67a9d2a0527419c765c34016ad0ad, 0x2290c158cb55353aa459248dc4004044fa72a21a2b58cc1c376c1395030553d, 0x6c955162aed0a7445e200165c91f0adc4034aa968040d15ac660da9c16a4ea7, 0xcd99bd4e561856c556056e201bb42b511782a8b3307108b406cd6113ed4e84, 0x6cccb08869da0382b16a16a751170a9deb32c561a5680e0aa5a85a9d445d288, 0x42b51176ed8a9611120aa6a75b8806ed0ad445e1b35aa9a0382b1a9d765c2b7, 0x56b198386ed11776855ac660cc156cdcb2a52744422201eaa680e0ac6a7423b, 0x4a9d0a43100b835495b152cd15ac660da9c44a4ec56a754a24e55b372ca82b4, 0x56d01b5388949d30f59962b160ac56d202d0a7d49d2e492180ed4b3306721a7, 0x6c54b088b055293a0ce035a88bab42d99bd30562052300b9248b50853e120ac, 0x5a85395309149d6a70f856e204422ecd62b5274b9206ed0ad44720aa7acc1b7, 0x6c49235388949d8a160aa5b01a2b4848f856e203353aa511c4e85d982b120aa, 0x380da4158754a430156aa7a9d0b76c54b08885da0382a9ea707016a1565cc15, 0x76612126e21a030f09aaa80b553d42ed2126e202c158ada036a711293b10ab5, 0x820da2b58ddb352c222ac56a4eb62490c3710d01864471da14f0d62b429d129, 0x202d5275e98484823b429d11c]

private theorem check_sub_13 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x33cffffb7bdf64929 s → s.card < 13 :=
  checkRoot_sound (ws := cert_13) (by decide)

private def cert_14 : List Nat :=
  [0x761ce8182002b64a78b8f86a1b1b7c69d8782002215e88b9e46a03013b10896, 0x8c8cea22ed849f0f0400536d1f1a490df1a486db2546760800b087217c6939b, 0x66bd3a310003425404faf45040027cd0da4348d3860275b253c5c7bb1238f87, 0x46750af445c7c4370583e68bd980106d22746c4f07765c7b6130dd973cc5b30, 0x13120be68c113b13040045e5538666c4f25467620f7c55d89661a08008c4f25, 0x3b0d7a22ed8488000d89e4a8ceb35e8538688f919d4a201224e84f1776f8ab6, 0x542440004ed0b0445d89e4a8ceb36c553868ad980954ecba70c2000562792a3, 0xa020930e6da3e34921897cd11175424a8746142916274524824db330d10421, 0x3a8c28086a8ea34aa8d24445ca870a0034126d998686d189d46951172a1d986, 0x34887150e0d89d469488a486c280824db330d1589a4845b134438a87661830a, 0x4840bbb0e1ceb13c140c34ebd117203843b0e120b134f95280c042a38829b3e, 0x225cf0500422b41c200102e897be54ec386508c2810d0d8be54d070801057a8, 0x12a12313a5c78500199af82c03c34a9e0aa5e88708761c223501809d68f8d24, 0x682921a86960b35ea120282c03bb26d1f2a1238b8f100081d62782818cf9a0e, 0x762488f8a8ce872a9088376f9a0a125cf05028a2081c254150eccb8f36142be, 0x66bdf1a62745000a6cb8f0f092a83c14d904439987088d4150275f341490d17, 0x26c488536a879720745000a062300ecd7aa36f8d3b263c89d02400088479807, 0x20148b13c2924310c03b35ec4f0368f8d243640b8f100220902c03b35ef8d3b, 0x3690d31223cb9e88c03b35ef8d3b26c488536a8797210c5300ecd7be54ec997, 0x369088f550d795364110e661823134207918629db00ecd7bb26d07100015f2a, 0x3aa84b30c117a2601caa5103cb908815a341c898233a20d313cbca8020cc308, 0x5e5438a486c280889521a542598606c4f2546757a2601ca902e3c4008a90d31, 0x4675f1a1c2598614002b044bca872e798911f10dbe34c4e971e384b30c15822, 0x8c112f2a1cd081e452443cf951a488ce891ccc30560897950ec488f2e7a200, 0x3e545c8330c8c284486989d142488f10398225e543c57ca919d1239986]

private theorem check_sub_14 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x2485b85beecebc7e3 s → s.card < 12 :=
  checkRoot_sound (ws := cert_14) (by decide)

private def cert_15 : List Nat :=
  [0x508d71e58382b67e0101b34f9d971b11fbb508cb9e7c682366e1d01b8704881, 0x1eb14230a1ddbf00b5b091cd0dc46cddd1a765c6b41cb14230d0902e6ebc3ad, 0x76fc02d8869baf4e8dd1e06fc02d0e7cdb47c6922c8234b8f8a25baf7468697, 0x6c3d60e3e1dbaf08a121b4e8da3e765c6c400a11ac1cd0d9e2e11b0f40bdb87, 0x7478f8e06fddbe6ebe0ac1e5c6c43678b8f6cfd7835090da746d06c1583a207, 0x7478f8e0afddbe6eda0ac1e5c6c4765cf3a6ed93a37e7c2af82b07a086d1423, 0xd0560e68361bb82b071f5091d1d08781b41a5dfbb7cddb44409d3a350917a0, 0x6834bc36cdd7ba3a34b837e016873ed929e062622c6ebd41f5a01d1d6c3cf03, 0x5eddf2848e8e971e247060e7df805a781b41a96228490403a3ab439f1c14f03, 0x445c23a3ab921186801bd00e8ea34a90da22e15bb6128034106d1f2c887d0c1, 0x2e1dbb636803c322f971d7401eac1c88bbf0cdc3876c948a4370dfb66ef960e, 0x445c4427d0560e68f9bb67e88b855c75d1a490d03d00fc3415c751be34b0722, 0x7e1a0ac4a8d1176e1c33a3ab921a6c6da0e13120867ed92a33ae803d369048e, 0x3ad0d876ebd12d0f0cd3d00e8d0d2e3d62546d0dbf0c1dbaf44b43c35c25e80, 0x7e7c3c57cd1baf3691f9f08e8f2546756411a5c7c45af403f0d0560f2e792a3, 0x1e11baf44b434158f9a03887d2be686d22f44f400474792a33ab208d2e3db86, 0x6ebd12d0ed0da4340e2875af543a3a5c7a21c15a3e3490dc382f403a3a90d97, 0x76f40026ebd12d0c8ceba3c0e0ac1e5c6c5367df2e3ae8b8f583823f00f5406, 0x8a35a3e76097b70cb513a3c0d19d883d7a246741366ef960f680cf171b1003e, 0x443823e686d21a74447973d103c16eda0ac04edf341a5d7a25a1903a3c0d19d, 0x44382be76fdb3774447973d116a2467521a747823f6c3cbbb86d1fb67aa119d, 0x7154171a0521b6c3c8bf0ca1e805a897a00e8ceba3c0e33e7aa119d406d21a, 0x583cba21c908b41a6971e068cec500b8eb63609fbb0edd7ba00807913c5c69a, 0x74757243515a375e887027e19687768ceae3c0da1b48686c51ed8dbb0edc303, 0xcb07171a096a25e8033f761dbb64675d1e071521e2e056a25e8033f761dbb6, 0x443961d46d8dba2214d033c5c6c30ebd10e58751b636e88bb0e18d033c5c6c3, 0xfddad443961d46e88856cdd7a0366819e2e3622f]

private theorem check_sub_15 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x2ecd0f1bfec82e2cb s → s.card < 12 :=
  checkRoot_sound (ws := cert_15) (by decide)

private def cert_16 : List Nat :=
  [0x62f9527225c6bb0e10eb1340c0c300bd0075a9c880207408582a9f1a1b0cf28, 0x405c80354f9d875a1469a0605391747454574a9f2e2e4138a1a15d87020c3c2, 0x14090af445c82e7cd070888c4eb15a1d02f2e407080b0553e680e1a70b0572f, 0x7474534066840e42bd117211573e5e80b9006908ba3a29a0334207445ae9524, 0x1a7589e06062007cd1d1e1c20e81087c3bb2e421c14ef553e5d043200e11211, 0x62b55347cecb8d88bd0103ed068e10740857cec3ad550cf2c1c7c38268f9d97, 0x86b5e8144b4ea30e812113e4031a7cd07088704f2f401cf9058384030215d1d, 0x1a1072c200043b7c68f8740bd1010d15e813a8d7a04844f90683431a7cb0708, 0x108c18484290ba54f972414008171a857bb0e8c1810c2610e62f55233a908b4, 0x1a043065c9050010ecb903e1e23a54f960010b92034688b9f0e1e12a7488bae, 0x3e69f341c2222100840a22e41211747451a7cd07088a1e0ba54f962f448c1b4, 0x401de810cb554534ecbbd02896903e108ba3a2921a7cd07088888b8122e8e8a, 0x5f0d60e460da11761c0860a88b8d42be1ae00751b4222800344396102eed0af, 0x4829a0d0a7c3bb2e4173e5838444021cf8e58f951148d01a33a04307445c6a1, 0x5a897a00d11a2a74452222e7c3a00c1573e5838434147518388856aa5e81d11, 0x460c12422e8e8a5cf960e10ecb903e1d6a25e8034654e8ea35c201bb2e40f87, 0x1eaa]

private theorem check_sub_16 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x26c12f59fe48365eb s → s.card < 12 :=
  checkRoot_sound (ws := cert_16) (by decide)

private def cert_17 : List Nat :=
  [0x1211e8074758af4234ba288f919d486da0d762423e60897957aa87880110f1f, 0xaf589d74021a5608921b5e55a0d08ed2a30625eb13ae80441e951a43620783, 0x7a002215e88b8d866deb176241a3362022f4234ba286e8da460851175e54189, 0x11084836834ba246757950b09ebd62751aa120da222e004068485d89068ceb1, 0x2e3d10e361423d6269d1360857950f10525765c6b4068ceb144c04aa5e54400, 0x744d60e445c7b042bca878cb8eb4361403d261160e445c7b042bca878869f2e, 0x36161975c20db47ac4189761c2af4234ba286b1d0906140025cf9a1b48f589d, 0x7cb920a123912f761c334068c28d4240d881f105091c2173e7ac57a10a8c1b4, 0x2e543bd001989a06248c336f49b122887150e681a30a19f2a36217431485eb1, 0x1b0c53e5c911177a4ca8708a9f342224eb1340d1881cb02808af971d46b0722, 0x486de93068ceb13c0c8891c20797200028d8a447881c897bd268c1852e40d85, 0x601dd9336a8797208c28d340e2af2ac489720342a30615eb00eec9c310297a2, 0xf144b41c241aa1e4523d265c806626842e3ac112f2a1e2055e5589144381bd, 0x268ceae3c0da1b48686c51ed0da45c751bd2610f313434b9000207ac6089795, 0x882172436a81a31a5dd930abd1300e5482c1c2004462bcaa21c400037ac03bb, 0xabd1300e55a0334908bd546c8008a8ceaf2a908ac2011eb00eec9b40678b8d, 0x119d5c79d935838b8d]

private theorem check_sub_17 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x6c13d43eecabe7a9 s → s.card < 12 :=
  checkRoot_sound (ws := cert_17) (by decide)

private def cert_18 : List Nat :=
  [0x36f8d1e2eec98546a0a813b0d99d46a8dbb260d09e06686be58cc3958888011, 0x3c0c09d1511f2f7cb951b764d60e08dc3b042bd415027519a0678b8d8ac10aa, 0x1b1551b028d408340d60502745307a4d6878a5d4237a4c40e5a1c217206c28d, 0xe55e934438d030b082ae42b8f1d148d43b2611eb00eb552c206c40e340c085, 0x6e1519d14f960e106a08366f49c57ea8da00669b8a58391170e55e931109faa, 0xaf8d0850561b37ea94155a4cb903a282b35c20d0386c02bf546d0222e1ca84, 0xe563227ea9f150e80b903a282bd508969382b841a07109ad54fcb904438e8a, 0xc781813a2963e34207440edc81b4009eaa7eec9a33a28f0382b841a1af9633, 0x7ac14152e341aa7eec9ad6ef971d14b081b103a2837ea9e933640b8d82b9423, 0x2e41b8a3cb1f1a103a23d7ac0095508d01b205c69a6e2960e10a9fbb26b61ae, 0x1b05820360d53f764d6b7205cf0a58f8d081c751a82a0633f768cea03704684, 0x5ecce8104fdd935a01f308234d4436fd780206d39d02120aa7c686c30e79433, 0x4ddf2e4e2828d820c0c47481faf6634d276e40e810b0583e764d52d00807c4, 0x54fdd935a75a9a0605b851a5c84526b5a9d149cb90083598302161be7eecb90, 0x2e3c21a6a74527206c2814b11a9a74cce8106dc52736421bb82cd741609c503, 0xac5fbb0eb5b90369c5446abdfb15a1df2e4a40b8f4e283c20ae9f3774cc3ad, 0x4222a66b939b0475a9a06055251a5c7bf764d6808addaaf7cb928d2e3c083, 0x5ccc18188cd71b200051d021211a76c03b55ecd73b269c5053ac4d03025c685, 0xa352c33afd7b00ecd71036b49971e18e810a0054334d57b15a0939b200051d, 0x88d57bf62b49a5205c7a71419f2e661d8430afd7a736c03ad265c7b30618800, 0x1a38484449d19d030cf3e00d57bf621d83e5cb49971e1939b20005251acc181, 0x120d1a5881d0b55ecc39d6290d9f265c786469d08d4a391010626224367c3b3, 0x36d07098669bb13ab921b549560e445cf930f081ac1cd0da22e0d89d5c90d2a, 0x1e5c6c506dd89d6acd6234ab92222e7c987546da0e130d9ac5c751a5445c22a, 0xe540a53cb8ea368384aa3714d3b267d70e5890d846ec4eb55e893950ec12aa, 0x367c9bb12a8784601dbaf448d3950275a0e58cc6c53cdd7b3583cbbb2611130, 0x2614ea34e540aa4a34b8f8839a1b48b93a33ac42220294697543d60e13103a4, 0x54262bb267d72436a84b55edd8a2603d6084e5409d470c6b55edd8b35c90dbb, 0x26b43b03c1409d5d1579a686d22e66b18223e4c2b75ed4eb1469ca814aecb8f, 0x26d07035ccd60a3c88b9042c03b70a04ac554951bb2e40db41c1160f542453d, 0x5a8ce8a3c04a875840da01f0deb06e29a0e44b40950ab081b403e1ae768cebb, 0x3c9519d861d637205c782406da0e12cd60a3cba0b00eb49c5030583d66d0722, 0x260d1a5206c2c36029a1b445d00906b8f254675eb042b49c4686d1177a4c1ae, 0x2e887090cb8f0546761870e540c15ccde9344b508f2e8d29036162b35c3cbad, 0x44b4709403c2a33ab8f0586c110e1280783467571e0b0c99026f5a1b209508f, 0x4af498e12150ad445c7c35cdc2a33ad070382b99bd26896a13c5e22082c1eb3, 0x66792a33a3848742b51171f0db8536d0f2546756932e3c7090f098370a6da23, 0x62629f68391173e4c1ae10dc5240ab198346c4eb50e822aa42dc29b69049bd, 0x7ec5e9374543b5409511711082ae6a7511774541c162f59ac6ef9a1b10812a3, 0x7a4ceba2a1dac436fd8bd26e8a876a951b714b07222e21a031280dc36828483, 0x3ad07222ee8a8466b20937a9518312822377cdd60a1c258bf4a8d1170d041b3, 0x820d9bd2675d150ed52a012384457ec51177a4c1b53ae8a8740951831311635, 0xad57a062ec997202070544c039502146b3068e20a54f9a3f62292222e8c285, 0x27141b406cd7954e8981720384066a1d0313b0d8a02e41a0306bd1300e561ae, 0x624160e10b9205449d19d030c3b7103962e480d89d6abd0224e543b0765c81f, 0x66341b76278b903a8d395031073140bda9058ec9950215a0e445c6c35c34b9e, 0x403c44244b82b41acd63044dc4044e8ce812ad57a06279d97207c9c55e81d93, 0x68284836abdfb17ac02ba2a1d69340948171f11a0a120dfb17a4dd150ed5290, 0x201a08366f499d74543b5888848368f81317a9c51d2e412881ec1d135a1e2af, 0x103e231820c48e68f89ba08f589d149cb904a207c40ef9a3f628048a483c425, 0x4a40b8f87041b47cf538a4825017201a10874e89b306247032af9a0a4e5c825, 0x2e3e2b53ab49972080484820d9bd60f9a0a4e56208820c48e68f9ea714902a0, 0x48b9f1d62f49ba58391171f152876a756931c241c106cdeb07cd05272a81290, 0x20c4c45cfd8be5ce89bd020d19b202070782bd1171b0c52f7e9cd83120da0a, 0x44fd7ac1e5c683443841b4ef589d744e203744deb17ebd60f08d0d902e34722, 0x1211a1b205c6c16279d137a9d19d031608d68f919d06e89bd6278d90583c444, 0x363cb8a8495d15460c13f62f49bb58284a01ed0d904a362a25cfd7be583c40e, 0x2ae98317eec9ad583d0091cd0d902e3633f62b49bd60e8aaf6adc52c1c241b4, 0x750d7af6ac56a54680d881c15983824dd307a04abe885c5355edc523060de81, 0x2561937c540b17ac112d824dd3307112b15af4083466c8081c9468660f9d93, 0x364100f10391830cc5e8144b60b074cc6c47ec4d90403c40e460d98d0cf9822, 0x5840d881f117b53a90dac1c0d83a2a9deb17e7c9ad40bdb884b14b837eedf15, 0x5b0c83b267c7251a0d13074553ac206c40f88c5f307a9cf8e4a3423a26b589d, 0x4a3423a60f53957cdc40f588871f26b62bf76f8aa77ad4ea01e2070644c1d13, 0x10384867a9d19d030cbbe58f539b483cb8e1215d135ac4ec34abdfbb3681a9d, 0x6241f3074798ad683421b20b0788764cf8e12f53a33a062ba60c56be584cf9b, 0x68f9dbf7a0512d4e8c30f402470886e93a3663478806edf341c2513074540c4, 0x26b51272a04ea31e8048e1115fbb1ad16a24675a9e7c5430f402470886f608d, 0x63046b37490d881e804854a79a9d46fd8bd267e23e44fddbe68359b53c11841, 0x3a8e1881eb198d686d2201215a9e4a8cec3267c9ba2ab07bb1210d884a35a43, 0x3e5c78e1215f2c82c5bc374960ac66f47a012ec4371ad0da47e7dd151294f35, 0x76fcf8e1310dba6a74b8f1c241c158cdeb062fcf935af9a1b4e562bd4e6d23f, 0x4d1f3b2e361b14e8c6971e81e8108f9dbf62de18e7cdd8ad7a041c1583cb8d, 0x4e8df9f4025b887a0433b7cd06978635a3e6e9d1bf3eec4bd021a10f4e8c788, 0x6634bbb267c70988c5f9f26b521b06798c11a5d00f10384bd4e8ce818afa0ac, 0x2a06213765cf3526b47a036902c11acdeb04e8ce812b10727466c415020c7ac, 0x68342c160f59ac4e8ce812aecb8f40262b7106d2353c804846634b8f58751a7, 0x6e20da47e7da9e]

private theorem check_sub_18 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x2ecbbf5bfecabe7ab s → s.card < 13 :=
  checkRoot_sound (ws := cert_18) (by decide)

private def cert_19 : List Nat :=
  [0x4ac10a926cc30370aa0b1228d2a636162330d0551352c10b1228c2868420a94, 0x66d8d0836987187044321508c2818704d313038d8506bd98650860b00ea49c4, 0x524dc0834c48a1508c2818af951b4c151af4211c0834c48b06c4d4878819487, 0x103a1b16a68c0e36141bf62b49a942c1f1551112b366bdf2a3698c0e08d9807, 0x7cfd53e52d488361049ad428cc15021620870a9f3036990810a8d4930c60aa8, 0x52a11b822d4d181c5408642c20935b0cd935ad48b8406d3181c150a846140c3, 0x26a61c160e08b5348c2847ea9693530cab822d4d181c8c28482a9fa9270d0bf, 0x5c0d32f42207290e8c28774a9eb1230db0682c14237045a9a30382810cfd52d, 0x524d89146142af42c039586a9f294c0d18506c03955e85d137ac48c410e4d3e, 0x36161914abcaa9266c284840d82f2ae08827ac03a9268d2a6361621a72681a6, 0x2a1d1a54c6c2c47ac5f2e22957a136142a926e8a87860c8b15e55493068d2a6, 0x2161b572681a66085a91628149310391851108aaa7ac48b87cb97a108a49ba, 0x10b81a65e807186244336601d49346a10810b118a05c20718524d3030a8d421, 0x30e0ae5e802810708c415c05e9846140c30f0570740607230a1212134d9c9a, 0x5c14c23502074302f948740f4c3a223840546a10810b0e0c15cbd0027aa1185, 0x68c2875e803ad430d7a074458ad0ea5f2e30393030f0942f40e88b15a1d4be, 0x36161b042a499b0a0e10360854934c0d185090841562f589174607085cf94a6, 0x4c6d08108e9807524e1a35e85303021519808e9807524e1886085493048d2a6, 0x50e01a64a6071b0a1dd300ea49c36abdf2e4c6cc0e08e9807524e1816abdf2e, 0x410c9887ea531b04f97417269c205ed489374c03ad308d4081d180b55ef9721, 0x7ea5f3082e50ad06997a07a6118510e8a876a4619530d48a6068c2845e85807, 0x26e88b830382c17269f2e469531b0b117a150f49ba7cb88a53038d850f08187, 0x50f50ad70812a63038d851509f1a7455a9152fdc2036996a10f091c15e8543d, 0x60f49ad428c1a636162380669abf526c28460f49ad430d2957c69d156a454bf, 0x36162b9340dc3a60d57bf52f97181c6c2887a4d6a1510d2bf52e4d3522e1004, 0x7269d307ea5f2e30382bd26b50a87045aaf408c1a6]

private theorem check_sub_19 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x2e76be76b0d3a41ea s → s.card < 12 :=
  checkRoot_sound (ws := cert_19) (by decide)

private def cert_20 : List Nat :=
  [0x2211cc11a6083e52fdb1288f183646ac1a6744423976f949030f40851b11788, 0x7c49a914c0c0850b0583a66e61c172f94834ce88810a1613630f4085760d33a, 0x2551926a4428d0ae5dbf52421b082c1fab4649a9152402957cec28186cdfa9, 0x464a08d0ae8ab66a45cbb7ca484482e48297eac1a67c482ba2ad9a918615303, 0x20f07047a61d85030cd3b72414af40e88bd02160ae7c686c346d9fab7a041a6, 0x78382b976f9490820c0851b1102f82e572b7ca41a674440850f08c415cbd029, 0x5cf0aaf243a2257ea579270441c160f19ae4a80d850310c1a5cadea85e81d11, 0xa05e155e487457eed49024381c160f59ae508c2812b110291e6c28282c1eb3, 0x4cd48921c1148f406c84160f598d8855dbf76cd74160e0884523d31b20f5423, 0x214d90883de2e56d4882523d31b20f102f243a0b074cc6bd508c1818cad183, 0x52fd7928b05c8370b95bd306c2857ca5faf250d2bf56f5438060df2e82bc925, 0x56f583a2aa102f6a4529b20606858c0c8b85cadea80705c903034d85020d33e, 0xa11eb074554435ce983e523dcae56f54181c6c28784bd2b91e487027ea5f2e, 0x5298d85021a12f30fd5bd50a479b0a119b982c1d182af890e88fd48f303891b, 0x6634aa846140c522d48b8406d30502120b966e983f56b9f2988e08ba60b95be, 0x46140c360e972b36401bd508c281863d7af40e481b4c487047ea5f2e570583d, 0x60e998d8311423364090e0a3423d0255d3086b87ba60f949072b959b4c15ea8, 0x881583e7eadc205240da62438315508c28186cdfab7c54d90243822846140bd, 0x4ca11921d0468656b9f297ef583a2a0623840e48121c0dfa97cb95bd60e8aa8, 0x3840e481b]

private theorem check_sub_20 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x2ff69cb690d27e12a s → s.card < 12 :=
  checkRoot_sound (ws := cert_20) (by decide)

private def cert_21 : List Nat :=
  [0x34c0cc1263891b0a190a82a607c37e847981c89c35286c28582c5fab270df33, 0xa19ca260847c37e560b26064d8506a49ab423d4221c60ab534c49148ae1135, 0xaa49ab423e1947a51a9a56847a9243913836143c282e019a6af49c15c4871b, 0x870493032d431b0a0d49356847b27ac490e7089c9a0715c221cc989a6064d85, 0x326c2847ec9d1352f54211e61c2272681c578d4d2b7ea513836142bd5084798, 0xca0d850d08a307ca43b5783913836142a87a607a134adf9475120bc6ab95b0, 0x50887180d10a3806698b55ee47a926ad71b0a1d93f0c607431c607a926acd31, 0x5c8479b0a681857ec5e980cd5e13561e2227cc8d315e65e1336142ab423d487, 0x1c6c2877ea43b50d0deba64f948f72f542f326c2b8061da863039e4356e993e, 0x1cf1a86310d4af32c873c26a439b0a1508f30194433469c8370f970f42bccbc, 0xfd8be5cbccb50e6c2b806187a15018c3c1cc9d1388e992842bcc9b0ae0185]

private theorem check_sub_21 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x2f72fcb060f3cc0e8 s → s.card < 12 :=
  checkRoot_sound (ws := cert_21) (by decide)

private def cert_22 : List Nat :=
  [0x2230283423d01b20f8a98464a2224c8a0936a441be2a611926084085191043f, 0x7045a9a824c3307c4870c8605a9a824cd90066583e2a049230a307441f049b5, 0x6248a441e89f1a6a45c203699819824c3155084818464870c0b114233040da0, 0x846d1c126ad099100d1853640c35288189188fa0b27c54d90068c2bb26ada9a, 0xcca0aa3681a9424c48c4764e0aa106509008d4a2062461c126ed0b122d4a04, 0x1c20d8519109ab6a441215020c811c61185191103e764d59a1065090305428c, 0x6030a8106d4a206245493768484446220b122e09ab1e99a943204321508cc10, 0x524180c0ad4a126244a9876140c482a89a96480c1518142b5284989186860aa, 0x18161a042edc41604d599025541b20199230a3073534c4914883d59382a9920, 0x28a4985181e1314c6c2a36a5149308aa0b122e218e82a89a93055a91088c90e, 0x6a458a029111c1544d49b4cc919228e08b53460a851826138546d3324660ab5, 0x305542b3404c856245a9424c20b21c3221b5240da6606409518382bb2705538, 0x26ecc106064085191959a606541552400850b049bb70a9a916280a441ca49bb, 0x566941504e154164818916a50929]

private theorem check_sub_22 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x2c9270f4f0f3fd122 s → s.card < 12 :=
  checkRoot_sound (ws := cert_22) (by decide)

private def cert_23 : List Nat :=
  [0x62442136cc03ab42bc605031041910ac38c0a0de136c6d5416269f328888c14, 0x26a43ab34c488518bcc810b0d52b34c48b8544d49b4c1408684c1e2a82c9f29, 0x88c2bb26ae18860f09b670458c1646d3284219799021462b34f948788a10b6, 0x190c988764d59a6245c2a5e5590e0ca47a636414230a043445e558915240086, 0x648de43429913122a48410c1118576855c32af9532469913122848055e54085, 0x20880858505e2a7cc9126624558752420860f082a644c48a90f0430c0a1553e, 0x4c6c82f82c870c8c043ab4c89891524178c021833e648de2a86f9d87568de29, 0xc11d87568c2a91e98d9078a9f321d157a846c488278a9c3626edf1a561d48f, 0x7c55e0e65049ab34c621a62e11150eec99b20386410c1e1231ee08b134d89a8, 0x886df1a62450902a1d4060a89c2a3698732461464426e111b201463b0ea0305, 0x508932120ac38646f070c0b0df3c2a1d4a2704588e1815dbe34ad0c1648d406, 0x55058911cc91851910abb0e55b2b34c48a1201460682c91bc550d13122e1b06, 0x190430376848290f0d18650c4d0256848290e8d90e1816238768482956681b8, 0x761d59a62454900a314060d0590e78aa1b122a438c0a0e0b21cf154342c488e, 0xae5d9352421880ce4d2b5c4d4885011c2a7ec903122d57920a6d3030314c30, 0x20a4d0346146c4764d5ae5e54d90643829a068c28d863d1ab0699795624428d, 0x460c0c524380b934d488f2aa11830311f9b5cad89170a8da65e5590e0c4ddb9, 0x764d4900ac902f2438aa846140c434b95b21c686836a458925e4ddb91ea4aa8, 0x4c1caa846140c370d48b920540851a11c034c3d01246a040e88fdfaa70447a6, 0x5cad3030255a910a342b9764d490248d4081d110355ec871262e482926ad70f, 0xa34d03190c9921ea87a60604ab21c1468524bda9162b842846adcbb26a4845, 0x1a1593d5055d4306c9d3b70f1a9b20120ae56686c302fd93844a0a81326c805, 0x443a1bf06fddbc6ae111b201460564f5415750469a56ba23f76f1aab5c6c805, 0x5e894068aec9bd62ad70e446c8051ad430784549ba7cb8d900a35a870af0aa8, 0x70887327ac608d0a3033536403c25655eb1364028d06f09ba6439dbe5cac3b5, 0x5089c3b364022f320428c86ad938446c8027ac5fbb270433534347324614645, 0x706c8411a0d7b5783864302adc223640d0d501822f320428c764de350f11a86, 0xaf9dbc6ae111b20386051a1a08650f58c376e1eb13641e0e0a354060d097bb, 0x330c9bf0ca1e9374f072270d438682c4d3e5d0df2e783940606f49ba34c61af, 0x7cb8086508cd907838d0d761c4425efd8be5ce1128466c81a1a386075ed4301, 0x70fd8be5c6c8411a3861902221287e1a0ae0264d90761c2bc1c894238669eb1, 0x78ec9a920622120269eb17cb9e237088099364208d1c3043b7e19a8786d43bb, 0x82b94234c6dc1108d89bc54fdd9820a43af40c870c8b0572636e088354fd920, 0x4c151b822a0304784deb21cecc10521e23626c87280c8c28476608290f0d52f, 0x181a1294c8942118141a926d890786a93225085b12181424126a5faa8680c1b, 0x1c302c3404dfb2784e0ae5084907181432270d8da687057284298db624e0885, 0x4614615501890788a8d9042146150e11fb2464834344fd52644a0aa12011192, 0x361a0ae78543a94c6c8210ac9f8650f4712461464470fd51b4c410b82210732, 0x78a948776848447aa9b1546141a90eed0908639eb246f0a875289da11c30342, 0x1cf1185190c3bc54d890c0a0dd872aa10a25240da688c93226c5460506f5923, 0x248c28c8aec28c1c49b415cf100552fd51b210d43f6ca8dbd50991212105706, 0x6cd48ba702070c0aa43a036421a38205eaa82b932206a5fbb4241e2036d8a8e, 0x5e3033a54fd89186203a8106d30e180de207045abe76608297ed89075715dbe, 0x3698c0d5e303c264c870c5e8d43626c48b9206068784a9f3246f09b67240c0d, 0x22e89c47ee89bc1c317be5c8d439206d3181a21fb670458c3784db3822c5c90, 0x248d4181a19f2e564d4af6af070c886df2e7081c903698c0d0a8c90e10a1e35, 0x40c48c32639d3262491a87240c0d0af949356b97b5783864470edcb822e9931, 0x1a19aaf24c48c326b95ba548d4036245aaf40e5dbe524223e54a11b9200daaf, 0x502222f5cadf2910a178c08c903c54e9a916249b4430f952e10a11b240e4818, 0x78a9d3240d9a916249cbb7ca482e568d4088cf153a644588372edf2920b95a3, 0x4020ca32411d156cd48a94498d9088f542356a481b4011d156cd48c31cee080, 0x56fd49042f11920e822084c89a91708119208a5fab424070836146442af543c, 0x70d8da61cf1185191142174446050689c36369a1980ee88b56c9913d3030285, 0x36142bf52410ab86394be6cd48ba208470c0ae112636821a37aa1d1142401a2, 0x110899840f1a9174302837080da644f54212061f297ed89457445ab67aa1c20, 0x74a9ca24c0c6050aad7085085f297ed89447ea9ca250844197c49a914c0c605, 0x6a45c900a34342504dfab7240c8806e89b66a453221c301a1508c28d8af9a91, 0x6a45c90423430e248c28c86fd539444108832389352234287840dfaa0630712, 0x228c90e18162215cada9174a9b121c301a60a343b976fd49086a1faa4c88419, 0x10646850a8c18c1c49d156cd48b976fd4908af553f5289c8832981857455b35, 0x22e8a87888d1262084685180df120af4c23784dd150ed48c410fd72b7aa9322, 0x44e1f2e508490708f1a91744cda606302c430f973d268468e18113227240db5, 0x1a1e1116a0d31042f49921c161052a4de3e243018374543b5228481b0a36222, 0x5ce08ba26f543920846860a6d30318d5e0e241e2116ae481b4cf49831838921, 0x4234c437ac972b26a531b423428c0d08abc6ab9585180de93745544320e093e, 0x72ede355cac4190a8543d303531b0a301c474f1aba64b95935298d851819ea8, 0x78a8aa844984196a4418c0a344c25cad3221065e156a4418c0a343c27a41490, 0x1cca1a876f153d64b958832d488572ec9a94485415303531b0a301c5764d5ae, 0x4c6c8296c557996a183bd54e88b18639b3522c572b5240da606317990ee953c, 0x5241a860cbd12606321ba568d4a2785418c5e65a860cf593a22c619b5cad183, 0x1b0c4155cac4196c558915241a860cf592378a97a24c0c6447ac5e2356b8419, 0x6a1860306f5923564d09036146c444e482926f55224cc488318d430742ad185, 0xc09eb122e150e648c28c884172b7aa89a9624590e6a1831b2084685860d891, 0x6a1c39036146a1864d12e564d4a636846b50c15eaa704588e648c28c88ac9b5, 0xd144196245090561cc061a146030ef1ab636aa1b27ca992310658910630c06, 0x3019a8710bd0a8106618526f970832ac38c0611d2a7ac48a1206c28d6af1198, 0x46c48b920d438536a9c034cbc60e10650a80c606c56245c2a7cb81a6724190e, 0x22c55ae10643215018c0d8631891724108d521da860abcc881c321a354f9732, 0x103864346e48290e603356c3991162ad70d0a981895e85408330dc90521dab6, 0x4c0c33d64e88b11a8578c0b1043d6245d386cf9739206d3211aa43b50c25799, 0x1b19c367cb948706f593a22c5abc1c6031b4c0c6058a85f2920e4c066ad83ab, 0x78d43285e65c9008f593a22c573e521d5b86c6d3033038605]

private theorem check_sub_23 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x2ff67cf4f0f3ff1ea s → s.card < 13 :=
  checkRoot_sound (ws := cert_23) (by decide)

private def cert_24 : List Nat :=
  [0x44f098d0a19440229c3430eec3ab5c758bc5420caf441468751008a70d0db32, 0x106583c6a447aa8a4d5aa1e20cbc2a9d1051a1989d6a18943807572a1e20caf, 0xa09dbe5cac3ad62f538678914081d15d2f764d5ae3ac428d089caaf2419128, 0x564dead624538678914081d14eae103828d06d89ab0ec1424229c34454d878d, 0x76ac9a72a146846a4522e3ac56aa1e80906502074560f9dae3ad87851a11807, 0x7cec9b624f0aa80c816a21c20cc526d87225c744191a142bf54f5406861c8bf, 0x5b01727451572b4e656aa7eec7a00a3433c26e8eb586a093d54fd5ae3a34284, 0x6ad9fab0a342ae4e5542478807881d116a01e20c851a0dfaa7a4d5bc6a75d15, 0x26d953f62807c4510172432887081e1468554fd5937a758a00cd62157cedd1d, 0x7eb922a1efc30d0a1112732207353ac5007884df2e3ae9399783828d0ad43ab, 0x3aedf2e561dab61e8032732207228cb9f1d7490ca744d438d0a1903c1c207c3, 0x3c483428274a9eb1]

private theorem check_sub_24 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x1fc67ed95222ee1e0 s → s.card < 12 :=
  checkRoot_sound (ws := cert_24) (by decide)

private def cert_25 : List Nat :=
  [0x74391251a14b3f0c197c03690cc37a7572f32f09a51a140055100da70d0d907, 0x6a19fb13b11f137cb8eb1806d28d08e89960a01faf329c33c48a110e8af971d, 0x4a341376275a8651017272ac9faf44389243614046806d28d0a001a744a1219, 0x5a1890e881583d609468278dc2966af8aba3aba01b4e656a2509090e8cfd819, 0x4e5542436b590e24022b13abcaa51a0d9245c7c7430cc4eb55e097272aa1232, 0x4490c846a758920d0c2b53a94685360cfae48487435a5571f4a341376275aaf, 0x1a11bb13ad433d649090088b95c03690ca51af40056ec4eb50d0c73d64b958e, 0x6a582b75a8941f3311da51a15bbc3ea202d0ae99166a761a724b95c0367cca5, 0x48f9dba3ab95b52c946854ef542436f1b853e3a22d7ac9d1d5cae01b4a342bc, 0x1a11aaf6ec4eba6458280889df3b80bd1271c7d28d0ad43370a58eb17a01d44, 0xcd5e0e6459eb13ae80455cade0e04f593a3ac5aaf44a03440aa0f8e78f9da5, 0xf9dae5700d9f32946856ebd128]

private theorem check_sub_25 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x1fca7e9b4aa6c60e1 s → s.card < 12 :=
  checkRoot_sound (ws := cert_25) (by decide)

private def cert_26 : List Nat :=
  [0x62589b64a9c3065e84697810c01d63017b6260d0a7445c6881cb028088a9207, 0x10589b680bc2bf62f53868635f2c7e1813a26f589d4a34296111112c1c89c9d, 0x5c9c8b22e34c0e88a15364b00b827a4dd1d62fd7a14e1960e10582c53ae560e, 0x2621ca25e64bb26c4c2405c758914e846980c2072c0a022af32d8985000d89d, 0x44e4eba64f5f2c0afd8914e1a18d7cc8ba2727560509017bf62446a14e18c44, 0x784db251a602800f099277cc9d1d7288bbc58142af80453a17ac5f86311202f, 0x72d928e301dd132c14043783962880bdc9d62582bf6c4dd008634eb180bd42c, 0x4a3429b804589d5d10eae5e65e1362442364a3429b86a192c50f0bc05efd89d, 0x7cb8eb95e641ba22c4b136cfc00536f0b8d303a2a872896195e85e1330182b6, 0x4a5ccaf4214eae8045d3f62f4c0688fc3181c89c9732bd08580b8eb1230c985, 0xef589174021af7cb8eb95e85b1b58382b122e89967e01e980d10bbc1c89cb6, 0x88f9740368873c26d928d42b0c980ce800984c472c7cb8eb96c6c9964a34c06, 0x26b52122e34c444e21fbc1c89cbe5c75d2c324cb211a1e0114ad8dbf00f4c06, 0x48f49bc40d48ac0a11f15309092d805c6a144c1d1d7314eb57881605070183a, 0xab072272950065a846978075d132cd621d6a950370a34ba72ab49ac1c1e130, 0x6ef07128b01ca2030171d6a452a036146bd60856932e6560e2518abe2a9deb7, 0xab142d26112914e6d0171a6071288c1ca24a8160506e8eb52c4dea74234c3e, 0x32f9bbc1c49d132cd48c51a950016a75d132cf9bbc2e4872c0a34c454e75737, 0x78389453ab9f370a6d0255a842ba2659a9158a1e981d10b9d5c80d825a8942c, 0x4eb95be52d928584c42a878b8eb9449503d306c285744cb3522b50a85865f37, 0x7cedc9d52b4caf240193a22c4b455e49b25229ccad5cac2be64e8ea986e9919, 0x3aa442e3e14b447ca4eb924bd62b7a602a75c7c29b86956ae569cdb64a34c04, 0x3ae9925229cc885d017a156f58920c623057a9c8ba36d892f58acc0d0cf9db9, 0x2c61e80241a2ae76e4c0d4ada02f58ac2ba64584007c4989d53113b94405f29, 0x76e51293ae95ac327d91611008a5106e1926c6d6194a341bb42bd13964e88b1, 0x3e45eb22c200453af94a27300db22c603055e6562b42f589d74022257a606a1, 0x6c6d08d30182bd0020b3172edf2944657c0227e2b6366030258f9da15701799, 0x1a1404326a1c9d02f4c0e10011280c817a15a64bab3614b136d188be74c962b, 0x3275cb56c94697566070562582805a6d02f329e21d62d57a73664b981c15025, 0x1094685006d0063092293806db357ac4eb9568510e0ce89960a010251a60344, 0x2d10db93ac4b356c7c7251a150af445d59b4e18c2488013a1805c12f44e4eb5, 0x6275d184815b350c8129f1c20b058884eb97a606a51c7c2215e88bab6a196b1, 0x2eac3274a2029f1c6068586c5d1d6ad81317a603204a3429611111402e89cbd, 0x581469757108ad1075cbd4eacb835f016864095b352c207181a14fc580bdab6, 0x60d8c0d2e4924476e5eb03aa5212085d5ac0a3619576e4ea95e481bd3055b30, 0x2a9d0c36a754af4214fa00c11a917455b437a5ddb958adea75e8029f0ad4eba, 0x3b1889d524cf8558e953140158362abd0980c9c8a48814f9352c5024301183a, 0xc606857ac4eba544d5ac0a7e22f008193d301983624bd12c568468572ec9a9, 0x42ad6051b0c33a76e5129484832008e8eb56c550ab58146c47aedcb660c9227, 0x26ad6053e9d08d30562126cd562b24918a0303429f0c89cbb429e1bb7289482, 0x58146c43b018366a853a252758a0641962b267c2c330edcc0608949d6ac9005, 0x60c5032480d139764d4b66a1939542ad6051b15924267d00606d98224e550ab, 0x1cb18214e542b70cd4eb140946850110eb1549469758393860a003425e909c0, 0x1a14da85838c0688be02854941375ed4eb140c8b9200396051a622a7805d139, 0x240228d5495ca21a1561930542b70cd4eb1400090e651201d5cc8bb1220d525, 0x2295ca2608551b0a0031732b07328618eae546c13044a16196a19bb1228190e, 0x30543a00048bb260656284310eae2295821546cc97505432062dc2808638eae, 0x1a950283e1e11674c0ea980a01b25aa92a086149276ec429b54948b53ab9ca2, 0x648141f303433a61016aa86b159d52a0f8380c1d325b0d2bb73016ac5675498, 0x303429f8b01db96ec562b30352aa3aa541f0a004405ed5b3086c9db958acea9, 0x48acb981c0dd1d6ad9831409552d8815db958acea906d5b376259d2a4a8000e, 0x54b562b2e343a8486071f8681baf58ad8162e34228486071f5aa92a00110ea8, 0x8ac543b72b15971ab400474a92b660dd8966abd4243038fc576e5d302cd5b37, 0x6a44c0d4aa8ea91049b1b0a021b25cadda504c1b355e659171a6073a546c280, 0x74c1b25230d7922ead71d5238c0474c0cad54bda914a8220576e5baf32c172b, 0x3aa4da00ad4b2a4a4583a00b4c981a5c90e8aedcae56754aa2c5c6981cb4007, 0xae8eb52c556051a5d5c476e4ea95e80f8e085d5ac0a361b648b5db96ed972b, 0x4a3429f2314ebb725d5af400d6051a6073a3ab8f9188d9db94a817b77ac0f8e, 0x371562b5c7cb9206d48ba605902f6e14dc430dd7a0360962b2e487307a60a96, 0x40c8b9200ad71f0ab22b030edcbd60dd7ae3e11d152cd48ab2e4872c4094685, 0x3f10eb76c8949d5c6d52c32150322c1402f245d5a18844ea9546c1376245aaf, 0x5ce9522520db2540c492f42acb99881601b6c955a15458220645c90032bdb85, 0x3f11d2a2cd51296c4822c56b8f998681b255c7c1355edd89674a8da00110bc0, 0x6b8eb122919200c487440ac1bb12401d3244a57a1806c3366a595255cad619, 0x2290b8d08b15ae3e3a1a076e562b6480daa4a342ae3ad489f8649525565d795, 0xcb95ac1c7dbb122d43445c7c72c3aa521b54957950cdd8916a1a19776e4ea9, 0x5459eb122e80453aa40b1229553d649172b2f102af76e592436a8ea95e5528d, 0x5275d211a120114a80dac56b8f998848b3b725c6a56c7548458ad71f1cc921b, 0x5864ba21cddb1b401a22e44a4eba00f5b8608b95ac1c7e0173290dc44aedca2, 0x3af403a3aa513976b158e3e84687325e01148ddb1b401a23b72f403a2284684, 0xaf551b48c8b993e391370a010068b008a5767cc837aa8da064b028d42ae212, 0x48e8a836ad92a00d0c2aa36d8aac1c0db850080343225dda542348c056b1b15, 0x62b8f8e5890dbd00e8a866cd43204b0da866ec471f5c91b15400034254f552e, 0x745431b40948c058ad71f3311db96a4602e44a59203e6432156b028d86a8937, 0x8645b1574a9eb180b990e44a55a1486443522950068615db942342b77ac9129, 0x44a471f42343ae56b0ca48681db95cad90e44a56196c5508d6e1843d546d000, 0x4ad8ac41a85db96a19bb164391297a01d1510b15ae3e6619b76e5eaa7455b35, 0x76e5a866ec602e56b11294235e80109190e3e65d2a]

private theorem check_sub_26 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x1fee7ffb7abee61e1 s → s.card < 13 :=
  checkRoot_sound (ws := cert_26) (by decide)

private def cert_27 : List Nat :=
  [0x34c4e2e4e45b300ea499d4c002818ce4d29266071d02800056a71727230dba8, 0x308da913eb8e4568396336084f9340002a72290c158675ba0286070272cd7b5, 0x52d4e2430119b9683961d4c7c28188813b04204aa9268000468e59ac1c9cd24, 0x66bdb300ea499d4c002818ae5a3660c4e24307408800199af6a516433ed9813, 0x3e140088acc32028d89a42200285601caaf430c71d72d189c486070808d4a2c, 0x42c50292618f8e1001318461409588d5a114861b1306c10af2a1d6330c80a1a, 0x21a2876085a11486989c40514930c7c7080098c230a04ac466e5a3358b9230, 0x2219b3042bca980c042a388697a16c4d2114c00234725160e626842e3861185, 0x101d8362a050c35c71493484518508d9821025618e409802028b8e2926b0734, 0x260d89148b8e3660857954c7c7080061185021a33968452184615629267d32e, 0x396851629]

private theorem check_sub_27 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x2fbd3dbb53a41e3 s → s.card < 12 :=
  checkRoot_sound (ws := cert_27) (by decide)

private def cert_28 : List Nat :=
  [0x7ca49b666b939b4a980050315f2e28e539b744db3830383254c00281861d431, 0x48384290e1e10572d072c00997a1521c298461408686b9b3928d57981c0dd30, 0x301a1850ebd0810c9d19848a43857cd1c945838fa600222347251d2f429c318, 0x42384ba0011f3472517273690c068895f3470212a65e85c94744c7090e9d724, 0x12043067cd1c945c9cda4308e22f4204327466123a2615f34725164310e162f, 0x2aa5f341c2620626a448e68e532560842b55e54c0686b82b858bd0a600e898e, 0x2b9c084a9921806e59af6a510b074553a97cd07098ae04254ce4a0374c10af, 0x362473472b1c2546c10886abca980d0dc2c686c709524d30074c1aaf308c442, 0x2e59866a51d307ca49c54a8d821486d4934c002b528e5986865472926e8026, 0x4710db968d57be58e042102951a63ea4488369c318490dd2436980024a8d3a1, 0x60857953e4d4890ee5a3e585218672cd63828d4f9352242be60857954a04318, 0x58cd7a5469d08188d4a2c66e5a38100132546c109f26a44898455c0800992a3, 0x42b0a3d00e8e082c15f3472754c36c7c33968f98381001324307c9a9121da94, 0x1039a3e34908c46c75e80747121b522423e68e4a2c4a21c1d46c0b155e862af, 0xd0843a58500be686d21a7a4cb0500452881c258215e543c65e85e9404b0280, 0x8621b2f42a438258e1b091cb9f3436913254614b4572d1f2c0a8d7a16c25487, 0x98b0546bd0ae38f8d2422a438868e4a2c1d0d7a1484548746142347cb0a39, 0xaf4991128c28368f961472c10af2a1e239685161148151b042bca8684a443d, 0xabd0b00e55e932c9804468e08a54cf4983725172434c10af2a1da3e5224745, 0x704448e8859c114a8d7a1486dc94123833d265930086f92a3585171c4869489, 0x8a6921b4c951872abd0ae381963822247437a951af42a43bd0011c945c90d2c, 0x40f402d4205f3472754c56c7d2a3524d30006bd0b00e55c9a48b8a2c704448e, 0x4e8ce818620da46085489820022510e0ea38654a27466123a38584045f05614, 0x55f3470740a552260800a90da746619af42c0b4482c1f345ecd21852242a1, 0x48951ad42d4e0682c1eb358a4eb8402621b48951b042d4e291215c1d72cd643, 0x708ea101058005ad4e243011f37106da25469d0815275c2013159b968dc41b, 0x4a042be5275c2c486d3a33111c2c7cdda1b48611a56a594890f09f2c686d218, 0x40bdb884af539b48622415e856882c804847a9cda4310df1d72d1baf6059a9c, 0x68f539b486222572d1c2c6a7148908bd02510dd21b4e8cc44610562d42c0b03, 0x12a5d1c0af964172d139b48611b55edc4168add7a15ae8e352ca44857cb20b9, 0x4ac10b43690d068401821686d21a0a020930a452881c261942a75e8142b5c20, 0x6680db41c252114a20d456e1563360841a036d0709484528835109b35838491, 0x5a4c2af6e5163386c20ac1c248a57c682375e8568786f4dad42dc2827ac20ac, 0x28fc0375e8568788dca3f01049ad42a04914af8d0e302213350248a51c61f80, 0xa1a1307cd20936c248a748602b35e85807865042812452be3438c1626160ac, 0x350d7bd7cd160505057a15a4db330e804bd4e452188abd9a012453a430b49ac, 0xf15b4158b50852c384846cdc3a04af9a11486a20e12d92852cb43847cd08a4, 0x346070266bd0b00f049960a0221129040052c09a3e349c8a450b07185a857a0, 0x4e692182c4c8897e003420eb1f34349c128486070966bd0b00f049960a022be, 0x601c1a422247185a4cb0501117b75efc0201245a273490c065a85816270d7a1, 0xeccb130a908891c621807e002b768a10254e696930c908891c621b068a0d27, 0x4a802a450247186e1d9960b109ad42a1f1a30382370eccb0586454214e69f37, 0x3115cb412a43ad7cb02a374703420ea5f2c0a8c1c222f5788824d6a14e69f34, 0x89049a91245230428c2858454a2d26e8e05020df2c28e5a36601d48948453a3, 0x4311f2c6c4e0b906f408546621910ef98342290c412611b09521d9a14e8c281, 0x68e59b042d4e2012152114e54c430a4d2187a4dd1c6c2424172d1f2c4e8c281, 0x4225035388c28766b20b07b0cab968cd635388048448453a3308583e2a0623e, 0x72d1d336cd4e444ee5a3358fd48940d4e0502192114e8cc4360e5a3f524522d, 0x52b50a4222500482e5a3e5861e810a8dd336cd4e457ea44a0486028108f9641, 0x40bda2846607445ce8d39687172f401d4a62c192114e8cc3d00b508188b1b3f, 0x68f94a62c151ba3810d39684522f42b43a088f40852c99c9a74454870a85680, 0x28817a4229d1a842b400503160af521d01474713160a90d2746610ad00140c4, 0x38b99a546c10a926196382224734726921b885403e34e8e262c607290e160b9, 0x848d4237250b133039987420434222e59815090c0e12951a742062357cdca35, 0x303a2915e840a54e6dc942c4d9870ca12181c261a436e4a1626384b30e84086, 0x4e59af6e51a9a4eb8e290ec0b138aa1c9a420412f66b8a37521d81626b1423, 0x28dd48760589c44e01cb35edca35349171c521d81626951a7420630e3039281, 0x42c0b4452c10814ad0da33090d3728d4e29122213372d1a9c486128108bd9ac, 0x4660b134a043355e8580768e4d243711c2c28dd71c46612810ae5a1b4869aaf, 0x131163840bdbba38940847cb20b96851fa90eb52281238c452c9dc2c28dd71c, 0x4a0428482e4a3a26a12181c2620772d1ba66a712184a042ba601d69352fd7a0, 0xea1c200305cb47cc0a3f524d6ba66bda9c48a048e30953370a063be68fd7a6, 0x4fd7c17251d1a7cb8e254c582818afd7b822607037cb8a39349531b0a06213, 0x2260725021dd1a7cb8e432ccd7b8226070382c1f2926953160a062147044c0e, 0x5c712a036140c526a5c1130381ba34f971c4a98d8503117c172bdbbf5280db8, 0x265931b42042a37c68c0e0f088940efd4935add338226070582e59ba60d4d3e, 0x26f53255e85d1c1c243c248157a146620931c242250214b267cd0da435120af, 0x29519874717243511a3969049bd3038491709532f421dd1a7cb8e4382e5a3e, 0x70b07098afd7a102f49c172b1c164c951ba38384898491c2c824cb265e8423d, 0x6845c304290d06469531b0b0ca9482e57a1265931b08e8d3e5c71e814a8cc11, 0x529408536997c126599c542042a34a981c15eccb1352f9a0e131124126a448e, 0xac0b135ae16264aa44857a042a330e8e2e486a2345ec10a330e08837cd0709, 0x26a5d1a48b8e2c704448e7a611a50319eb026a532506e8d3e5c70c242224744, 0x38247063615198490c9b96659305466d0181c156937a050c322f931b02f9816, 0x84588c172f40a15ae10254c24706361519848e99966a7223966e10254c050b5, 0x7ea5ba60a8d6a1368171c726960e1109ebd02856bf52b071846b8e2036e4d08, 0x68384a036e8d245c722967ea5ba6368171c7268a810c8584126b56054660744, 0x888048e68e59a54cc10982a19a9a48b8e4326160b958e1fa95a8423d0295198, 0x469409540e160e13149bf52247347281c254cb50b5381d9ae82c1eba3490c15, 0x486d3377ea56a10cb070940e12817a611c474dd31b68e59b04211a9a48b8e18, 0x1ba636d1fa95a8423d6105cb358384a070d4d245c70c234a04ac672d20ae]

private theorem check_sub_28 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x2e7fbf3fbbd7a43e3 s → s.card < 13 :=
  checkRoot_sound (ws := cert_28) (by decide)

private def cert_29 : List Nat :=
  [0x26ad39164382a00edc8008635d9356686b364818194e4431820dc29e8648ea8, 0x56693910ccdb3032bdb850080a445e65b134e4590e0840c1e0a021876cc0caf, 0x3034a195e302818ac4e3626c872600140857240c0d290d3876438c1e2071d93, 0x8641a946439300064dd9820a4ca718140c466c5b13643930006e481c626971e, 0x26a590e4c0031876e4a0d329c6050311d936cc1aaf56b990e28343194e30281, 0x6cc062f66ec9a9207220e3040e2926acd2722159b660657c30a51b306abd72b, 0x24bccc472cdb3026a5a9c20602b21c497a0869c2b21c60f2b349c8990298006, 0x22c87260015d9356b8e1a7240c0d88bd920524d59a1c61a910ae481c5ccd836, 0x10d4e2e4e4619864800261c31391320429a72ecc0d3cb8e105311b3660a4f27, 0x22686b0186408576e48292639920004a22e72ccd2b26a5ba664800126030c81, 0x62461855c1dba660313916634c810aedc9a564da9c20a4f0e64800128add335, 0x34d89845e6560e18606a10219322724004564391265e65b134240c060cd1c9a, 0x27000843ae48004d0c6c05ec4f36260d31d0214039207069488393b246d08b1, 0x224160e100221d1ae5a405e5163248d89853a042804cc4f18207223248c4f36, 0x20721811cc91b13ce482c32d89810c197c022906221c2002688d898180bcca4, 0x5e644440a84f36260931d4614039207189a5f008a43315b13484530006c4d39, 0x4c0081c5851b13684578c1108d0168452324241c946c4cc060c88e313a98d40, 0x648ce8c35017991110839684520c5e5163246d8980101d89e3040e43648cc1e, 0x5e65a118675cb480bca2c4279b1310003313a9911c8691322684589e6c4c224, 0x86c91a13c88e2c28d89b422bc6180c98009846909e44716146c4cc061000340, 0x64802b53a0429e869c812804589c44999233c85b135e3000830184b96865614, 0x764c2b53435a1186b89ab6481a116a7980c0ab998d3422181764d5b41ace030, 0xa30d406064444764d59a1acd9200a784190c9913018761914c899206064605, 0x2cd6374cc902238ec9b4221981902746433c69d9356d06b34c899200a75a9e, 0x6480c1568443370a30ea6767112927119ac6e999205c714937661a116030442, 0x6e711324060ac0221e1196481b88046562b267d840229d1441a759ae5865821, 0x56d0c8886882c06088e3b0ab19b240dc406564cf91689d09e30562135684f05, 0x728949388b9cb36481a9c30554930aada114e85740606444422d592030541ae, 0x211d935289cb0804538c6e98f99111469168656374cc90301814c0d4204abb, 0x4c7cc8886ed9204c7da9c6e220010ad1cb358add935278c444eb15b240d4f15, 0x388933772cd920305432b4279493866601168ad6336a794a264800956030437, 0x66d98433a153b241008b538c06371015a3966b15a24c7c9a930790812b148b5, 0x5ecdb30864082926ac13138d4a2080bd9b661107243040e2028ac98e101602f, 0x80c1a2b26a52180b09ab06ccdcb4564d4b53890c068481a9440c5924564c240, 0x26ada0d66c50324838440021e13520d159352c4e2430e4a0580c1b335f0dcb3, 0x29800566bda941b0d88e764d5b46cc20013a99924627870810817b31a521bb, 0x307989c8a51b3026ad49e06cdcbb383602f6a740a66e510008aedcb6604d4c0, 0x698ea9267dd983cd4e3762800088acda2b6490400070183666bd31d524cfbb, 0x10dd7a0002219c60d9d9c1ad15ac649099f30783a05edc4008675a2b6492001, 0x524db3056b0fa664900080ed1cbb30361af72d192430794936cc15ac3e9a001, 0x80ad090524e2350ab15b24898fc00211ab626a4f3472ecc0d6ec5000111589e, 0x26094a25e84834726989140c87180d1573966d07224cc50324860a86606442e, 0x40bca980d11cc034908a63ac4e04568482926d98195e559b928803451cc0cb6, 0x6275490390db3026a4ea62071a11301834234be01148c989c32202306c4d5a1, 0x6480a03627532238ad090524db330c60a9a80c0c888cd08a464ac9b66060305, 0x6245819683864420d982c1cc9186029800526ecc1052d069a624622f5cd08a4, 0x58640a104d9822524da9a72d08a66ec50008a609b62a05126648cd0d0ad4320, 0x22c0cac1c313376280046648db154c001a272ec9a96834d3122c0cac1c32286, 0x5852236604d4ac28d089d02980068469798648d4936c541bb72880a16a686b4, 0x3e45a1958cd11c0ac1b1356850146e200443ad98135220003627531f22e5a2b, 0x6ccc9a958640a14471a110c99b9440021b358a49b4220d3372880043606a01a, 0x8855ac32050146e2004422c904022c4e22520508556d1c945864fa60022236, 0x42ada3138c06080015322524cfc3388949356853000908c9472cd11c524d80c, 0x2a20ca4183844320d600142ada9c6030239686563340c5b88008931f26a6281, 0x3291493568c0950acdcbb423533762800441cec9ab68359a364818c06089301, 0x48302294498f936ec500011110b246ac9a9440d9b976846a66ec50008866030, 0x8865cbb730180c48c91812a15322524cfb456b198d6ec50001115cb466b1923, 0x46ad61c1a180884c7c708010d7a3564d4b62b0088e181509e62706a66e19000, 0xd19b1360312113e9949e38343376280008643962b47100b13ca49b66045232, 0x1d62b6834a433ebd4933e99b1506c2011483190e58ad1a13cc4e0d6e20020, 0x1ad98321c200263a908941a0430762708293d0d59c62d981e52751b24804308, 0x2804307683992422c4e10527a21352798b6604523246753010c1c72c2000443, 0x6eec9b66034d2b46908854cdca2000c4e10527a2011cec9b6608cea60020d2c, 0x2a8030561008a432a4ea6004220d4279d9c1a6900008a49ab467603032908c4, 0x23519d6c559864c010140aec9a9207189e42acd3080452198aec9ab46c4f36, 0x264db3246ad630189089f4ca4f076ec5000110c9b6568d80c06c50324846190, 0x6c54c8840183b0804520c8699923804589e48656100ac061d4c89b880080344, 0x804589e6c54c8840182a4648ce8c868ce816281924230d810648d5ac20a4f31, 0x603033248695a386400ac56c4f2944d8a8448c919d1865840227d0066e20045, 0x3e68400884520c60a4f3b38119b626ad6374c7cd088881d936ccda116279014, 0x48c9d9c40002a944c061d86dd5b4568d92422c4f2926ece0c601dbb666b0a26, 0x66190140e64fa6002219c649089f4c7598640500080cc4e10527a1b08044f99, 0x66182103e644008675b15804520c32202293a98f90868201148c861d5279b15, 0x6c5520c32219860ca512600421b13ca51362a906330c20006847e01148c9b15, 0x5288e456e9913422c4f3b26d8ab30c80a0748c919d186a0303222210804589e, 0x22d03263e6840066b0a200d118335884f34228000480c0c9f348d9241875d93, 0xc200074c894933f0d923524dda16c559864c0034232c5d9c62794933a8d924, 0x34d8a84764d4a238919233a3131f322003358510068cc91bb42d8aac2890633, 0x213cd08c0]

private theorem check_sub_29 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x10affdbdff73f71e3 s → s.card < 13 :=
  checkRoot_sound (ws := cert_29) (by decide)

private def cert_30 : List Nat :=
  [0x26f51260cd14215a65b1530389447ea49ad2060aa81c482b534e5a1186c1705, 0x2a6071289049bd66848182ad088584f4c1042d088384d911a7469a9172414bf, 0x24d9a837aa110e30fd49042ae21974f59bf52753284240e3422198195a4e0b6, 0x4e44c0e0f09b2882e5b3580b512608fd4be68adea74240c2848487088b05cbe, 0x1c2231372cdfab7c487184e4429961049ad6a7549039120b97ca4ea62071699, 0x6c487353a9911c56fd4904314cb966060307cd08b53a9911c2a9d0903065212, 0x2afdb127ca62397eada9d42401be68452127a60ab6671114172cdec0220cc15, 0x24a4eb5384223456fd4914e75335381611860f58405a855b538384054e45218, 0xcf59b62a9e1904c75f121c201bd3055b337ea482157108bf569ca824845a0e, 0x80b50a77acd31d6a707080cd15bf52f8c156c492447eada3e80b4ea62490708, 0x744cb352249b301838d3976606c57eec8b526b4d0d32042926cc060e8641728, 0xad4d0d3079f30183894420706b3307871208c1f1a4e6619d26fd4b74c64083, 0x3861dbe243a241606569e30ece0e2415b3720599c33475cb36e9881c4e44c81, 0x76fd4903911ba63c6071206edfa920721b035058366e656bf569c885205998d, 0x7240c0d670d3916a794906e9890e663434276c0f185a3071232042336cdd316, 0x7eadba65a3139132042b53ca481c7cecc0e25119bf56dd3293c9c8b53848706, 0x3835f3b30389376cd4b268ab462722e8e0e24640858234c3b72d5b374c5a229, 0x44b4c83744de812ac1b121c31a116a686c520b9fab5a313917478c810b05c90, 0x4c540876a686b4230d8184698b0276e510142e8d0d684569958386456cfdda6, 0x68461937ea5ba65a6409508e89966a450bb72686c41cfd4935aecc232439637, 0x58dd32324b46057eedca252e8a966a4620d728933758640a12a611920cd4d0d, 0x4c7cd0888618374cb0c8142f4c2324d08ad181dd152cd4d3f76e512988f4099, 0x56b0e0d2a04324229d1926e98f8e1111cbf524d6a722d4e1d02159b968ad637, 0x3a540a93c1a11c5671a9e52909371011a0d66b159d469ca81887dfa93cd49ad, 0x3841624342071288753916a7921266347082a043374c75490862071248453a6, 0x26b59ac6e98a810a35a0e106939148491b5384149e8afdd935ad08a72a1198d, 0x3e60f242419bb6265844359016a424384037eedf3456d89c11ace2103a9dfbb, 0x383618e27049ad80adf9f1c492183c19b3710599bb7cd069c88ece0d69016bf, 0x56e99b66a7a2104849b8880041b968f96336a706983d11ba66a7a00106cdc90, 0x6a584447ca4f3a76e5fab80042b56cdd31686386a4250468e11000847eedf34, 0x5660f400211d336cd4e164c7c70888f9db94c7dd1e484a0010afd4be58adbb6, 0x1c21d332cd4e3f7660f298d0008168e60ac56ecc1e7470b263e384456d05cbf, 0x24d99bd02562264404ab4220cea324386432668824250008268e60ac56dd31f, 0x3c1cca4183844322d06b37c54199484870886749bf769912d32d0884467460e, 0x101dd336cd4f437eec624248c1ba66d9a9e86d00c022d1f1502359a24c491b5, 0x76fa08d66f55a33a982ba2ad9a9e5b008a4331073e76fd5a324b4624230468e, 0x4649d156cd4f2d4498e8c8b046b37b016a24c751857eada3e76e8ab66a7a224, 0x72cdba63a8d21108d4f211a71f1a8004ac4263a08d66f5fbb8044c880af9a2b, 0x7acdfa904d9ba62c5619a42f59962ad9bbf5684f0576f8d0d3901699484621d, 0x2290cad6e995a30ef8d4002561b382e59bd804521908fdb377ca5d152cd4e44, 0x2c18c8180452437ca5f3d0255d3b73016b74c6522b470468984d5fbb5279a9c, 0x5279d1a568de8108e5d9c1b0601148656a66ed8a968b05cbf6cad18d38e8f26, 0x4471a110a6119d025619a72cdba644720113a302b5343509e7c54c232510c93, 0x4204a98484919d1915f2c2a051268045a9e6e20324248ce8c86359ac6e9909e, 0x24dc42c8288e0634f9a1180ccb1530f62213b008b538893371011f3472cd61e, 0x66f4b156c49a111108d2238056c03420cab6844fbf7cb19b62514c3f6c7cca4, 0x7cb15b76c54b08884608d66f4e222c560110af9dbf6c4a19982b0cad4471dbf, 0x8acdf405a88e3b7cf599248fcf8658ada0d82ddb152c2223d6634e225a0dfbb, 0x6c3122b4611d1e3034e1f22d4b268805a9c028931f32051ab4278c2d804520c, 0x80d9f865684698470ccc172fdb0242ad1983cb60114830c9f4c584453905cbf, 0x88659c1728931f7ed9a9e7458406568469846b6011483224172893166a79d11, 0x684568c08edfa94470c1e4204ac434dd3182a8c9402211dbf5288e353c8559a, 0x38fd4a24c7d6c022906458045a2b4205a9c5a31b880cfcfa644a61986e99192, 0x8461bb682b09234c59a115a303297eecc1e8604d34568c93710540847684f35, 0x3cb0ca324d08ad1815dbf5288e366e98b1588fd4a238b0ca62cd893422b4607, 0x72d5b371059f9f4c894c56e98b0882e5fa94471b125a303a156b0c818644c21, 0x568c9456e991297eadd1546482c172ed08d86d4cc002855ba38b460482b0cb4, 0x74551924831b880cfd4a24c7e1b542dd3162b0088382e5da11a88e3a3ca5b3f, 0x1addb152c222118045a3982b1d1c464920c0c894bf3e99bb62a5844472d20ac, 0x1890923527834172d15ac6ed8a961110e3f76ad6293c8c92d18f408682e511c, 0x82b15b41b15db97a0602d44a4f3a189131f2c2044158ada0d86d9e8180b4fa6, 0xedcbd030168c48491b71019d152cd4f3f528931f]

private theorem check_sub_30 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x3eef97bdef76f7122 s → s.card < 13 :=
  checkRoot_sound (ws := cert_30) (by decide)

private def cert_31 : List Nat :=
  [0x34bcc8274c9eb122a1a0e30196a120a43c5684509030181ba64f589a86882ae, 0xe15d327ac48a868640868841d9820a4b267a0422350b073c74686b423116b9, 0x4c022285e64086508d316521c2ba00f589142edc9a1b1070c1c8933c46686bb, 0x58653165e3023a3435a1176e51290f11eb122bc6290e6408434e5d981ae9916, 0x7a603430a88d3c46b0cb422c4d2f1815db944a43981a8408674c8b260115e23, 0x1cd14435a15e234279e9458659166844e8c761c4410040c0686d08a1200a0b2, 0x7a6119d030d6a63af4a1c20a438482c87180cd14215e662415e75310380de98, 0x5085614684548708bcc813a320b22c98044310579c20f072c50593293cd0887, 0x28d08853a8de0e18ece10521e24178380c1645930076708290e7462f32062a8, 0x46b509e5e6561468440860af070c3a8deb22c9803b38414878a84f013298b3d, 0x727949148f40858235a3e585931f1c2223e76d06c15e4523a3c3843d021e110, 0x7890b087a0423b3079d1c4c754903f120af4861ea706e8ea9207218568e8e3b, 0x7478c0d38edc9d52fa21f76e5e24229cfa67a04ea92c2039c7478c0d86b20ac, 0x2c41e2450207443b057be529c8ba38a04053a98b05030cc415ef121610f4084, 0xaa123c1c221907ca5391747083982bc2a848f07088615f3b82bd3910670685, 0x86402a87ca4f3a229d3167a042bc48a040e82e5d9c1b11f3b4e45d1e8235e81, 0x3af9487567532f329c8b13838c0774ca0b9290cca74c75e0e561c23a6505891, 0x56e4a27226408882c8b26010ce3c1c60f2b0eece2f3234a27221e0b22c40043, 0x2834c8113088262c3862722e8a2b0e6408676608297d0e0be5278c0e7831787, 0x229de0e18bc3ab320439876e4a0d74c8b260111f3b783993a3cc48a718bc3ab, 0x528931f0f112318045219725148782182a33a98b057401eb139107217ca4f31, 0x18a43980c1e1197cc91bc528839f30182b968656148601185002013e5851cb4, 0x3a30280866593c46c9d0518603047cb0a3968a51263e1e23c46c9d147289305, 0x390c2c022d1c945888e0518004180c1d49d4c7c3c34471c94804548730182a6, 0x3820b2c287c3878201e980d0cec17251e980d008b47c91e1910a43887475322, 0x3e1e0807a60345788d316804548708e8e2272520807a6034433008b43291e22, 0x4450699100430676f9a2b0f0d88c20f11c022e8e2418584057cd1c9458a5126, 0x76f9a2b0f140bc469914022e8f141a6440676f9a2b0f0593d021a23c46c9d26, 0x80be0b13a987080a79d141a15dbe68ac3c44ec4f0e1009e24229d1c164e8a0d, 0x86d17a24c7601162782bb0eac694322044280bd1263ac4f05761c2c268c9232, 0x3aac3c10c11eb122e8a195e88708881602f4499e230a79d87821833d6275d14, 0x3c1a0b17a5069948f070888f9d87568de1d4c9088e1019d147ac4f435ef1226, 0x7a9c34448f9a1910ac3837ac48ba2905924301a2220af9d87568cea645008ba, 0xea4ea66271c943018340229ccaf86ca02f4c75c9474707080aada3e521e0b1, 0x46f539174522411d05c9d4c18c0e101202f329c8ba28f589c56d1f290f15a2b, 0x560d7c02290cb17a0131638edc941a9d19d021a340026523b3898b04561d49d, 0x58506c30e9202f189008606d1f2c2835db944a43993e980088a8d8be5279d07, 0x521cfc369000864e98f801011f3b72894b456b0a0d89000864e893001011a3e, 0x8af9db27450680106030532b15873f0d1405e313860261dba6451600101d322, 0x3204e8c56b1f290f1489880bc6270c05d3208ad63e521cc3b72506993e98008, 0x44e4a4672d0627800511c08e9916100149d4c7c3c45888e392808b32820042f, 0x861d5c0225069d1812119648a02f4c7c13e68ac3a92cca080106409d189dd1c, 0x19120bc4620b1d180e0807a506bb7cb1587884489f0eece8c100023456b0a0d, 0x88f9d87568de3d00e8f141a746078465f3b7a51d1e2c2021968ac39f48f119d, 0x467463d4e45d14327d316111a0be761cfbd00e8f082c15a2b58506a4788ce8c, 0x100229c1ad089f0e91e405e9c3067ac8b08010d61d767200104d1f290ead23c, 0x64f402656b1f290e71db9283629178915874e181c0227ccaf76f9a0d38f5916, 0x80bdd9c6458086089062746f1f290eada263e644008a51e235e30c880218216, 0x521d31f3220b3472ece0d8d0178c4e180ab0ea4f0568e5d9c1a98f991002232, 0x405ef403a3c04304789062746ad63e]

private theorem check_sub_31 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x37e16fbdef75371e3 s → s.card < 13 :=
  checkRoot_sound (ws := cert_31) (by decide)

private def cert_32 : List Nat :=
  [0x4e6d4894a044000ad15ac66e61b166bda2b12a4da762702a510e0e818651818, 0x12116b22c200435e75baf24016b26a7139b522433372d15ac4a21c1d0311aaf, 0x2849f344e8511c56243c2110561b4ef892b12119bc6e20b435af9a1b4eb0a2b, 0x860201b4e8511c665958982003427cf1b9b689d0a238c8b12001a12c66b20b2, 0x52261945f0591666f1ba2385090556d0da7430de332cc911c6e5022b686d3a1, 0x72d1c0800b4da74a042ba645989c56b1f291311916627139b4a044000aada3e, 0x706d3a50215d332cd4e2b68f948988e5a1b4ee8e2912940856af1b882d0d62d, 0x284a1b310e8e227100dab12118c10020b3528e59bc4e840a51915f4172f1b88, 0x2855b472254a238d5e3a649c6086305614250c0a152255b482c938c0ac4e35, 0x66e51384e840a519118c036d15895289c3c667189665040084e840a5190ca40, 0x191601b68ac4a944e0e3582c80120e9d0814a321b378d601b68ac4a974002ac, 0x1215eb31a940c36af96bc6f00db4562549200156417289c3538e99164e840a5, 0x7255e813ae20af562423a3c9469c4e8de2436cdc8f105a2b91e21c1b489d1ab, 0x66e0eb538d0da424195ac1ea44c34ab15a32490d886ef5809521929e6a706c3, 0x5ecde24250cea56e20db4484919d09046b37ac1db858ac4b5383d49e8b0583d, 0xaad60f52261af383d48956d20b0369d2120d099bd4e6da41583ce302cac486, 0x464a23382e5a1b4ef5e3748482b538e981656b07a9131139b48f1a397471816, 0x486d3a324edc8f52260ac56d06c56a21bbb12ada4160740856a707a93c90da7, 0x723ce0d8ac1eb04e6cb0868ac4bb0b0560f38357b778909443a21bba60f4083, 0x58e17b73691d1e1059e8110ece0f52261a35279b8804b1c3b12acda74649234, 0x390df333b05cb41a6d3882cf408576e162b12e8e0f52797b7789094582e5a0d, 0x44707c300dca1201059095694f0542c111c1f0cd80106d2253cac484449d08f, 0x82c921228dd11c76255b44e54425103d09e86ec4ab69018324894f3728190a7, 0x58ac4bd645840088bdd8956d129e06b0a0d383dbaf2a9c312486c4008ac2030, 0x36ec4848235a2b58c9ea72a592881e84f4524f121b6894f0d28707a70c19dbe, 0x589440f427a232789129e6e5069c64582bb7cd158982b078801113bc6e88e40, 0x1af4a0d68711213cf0ac10c19dbe58ac4c31088e4036f0abb12dc30556d0694, 0x1e711152cdc30776f9a2b13056147a022403691e152cdc33d0015dbe58ac4c3, 0x78d4f3a2b1043c6f00d881eb158976f59067454b353d0c6a22500da47894f21, 0x888601b68ac4bb78dd08f4a303353ce8a9666b20b27b11d8956d014158cdeb2, 0x130562b68353bd02946467500db472f1b887094629121a0ac66f593a2a59a9c, 0x72d069b80f1bab12a4f0676707ac709de814a32216806c0b578dc41676e47a9, 0x7a9caab583d4898895db812ada1b10de03082c8335383d49e4e312812b119c1, 0x311e4036d06c164f40ab12edc353c1d83c2a9c6431f00db473059353811e30, 0x3ca40956e203bb70b15896100da719120ac562549e702023b72d069c806d3bd, 0x3c35a9e627148976e53a3649032b6834a2c2abd986031043082e5a0d64f4e35, 0x43d62b12a53a36490d955ed43018ae47814e8d92436edc2c5624aaf6e180c5, 0x3cd4a155ecc3018aedcb46270132486d3a32abda8602ed29e52262ac76e1bb1, 0x2a061b5686d232469579572515890cc4f291e7218668ad48f04c91a73691bb1, 0x64ac483527989c1ee59af6e512a34e540c572cc7a912ada1b48c9bb10c951a7, 0x28e8a966a7a23b76e20014a781ba66f1b9438d4b081ed1f2912ae2a782d0da4, 0x1809eb378d4a1c74540a25684f291314440028948f106da2b46906067acde37, 0x562433528e9996860601b68ad0816e51eb30ae8a966a712a3789064452f9a24, 0x46f120c886da3d66e8abe6e9062546e11211eac48984d5f37788da1b383d20c, 0x562549e4a207b76271a948acd3b728f59962af9a1b80e112b121d09e74707a5, 0x5226188789148f80041b75ed4f3168ad6141ae991610022bb649200104edf34, 0x13000ba001529e62706bc6a5992488b1c941a7189e74c923c6abe0010ead63e, 0x4a7989c1aada3e52262bc48c8b313c940c05e7078656d1f29130ca3968dd7a9, 0x648da94483158908a4f313889f3b4204ac410cdbaf723e00174002357891916, 0x255b94383d20c0cc9f34568e19e806da2b46c8095523d20c0cdd89e6a521bb, 0x427948988dce4036d1f150289c046ec4e3528951b248315a11ea44c5708a01b, 0x3c95c9402182c05e3121b7ac8b0801115b858d0dc00254b3d00152a3649062b, 0x6f9a3928b1795789064410f11af18a44836490d882ce5a3e58522017855f29, 0x46f0a965e84f25191602f42792a32a594897a0033e5851cb486919234279489, 0x8d00da478ac4ba0011a947ac4b3944bd08f88f92c036a44bd000da3e5851cb2, 0xcf0a96648e1a128d0dc05ef400348c9d1578e113928b15a11ea44b76259a86, 0xc0413c2a5992376f9a2b12a5138103d7c03690646806da3e708920c5224400, 0x64f962b46bdabc4832208583dd8952798b708bdabc4831d322c20044680589e, 0x1ebc62b12e800784f95895279d0006edc8f58e1aaf6ec4b4448edc895279883, 0x11e352cc918f58ac4a988f11b22ce47af1811db858ac4c33cd4f312cf11b9, 0x1117bc46846ab12d43047ac4f3a00e478870897c036906457cedc3762bc63a, 0xc1dc3b12a5134723d08d8859eb13ca44ab46f121b683433b723d63874c8b08, 0x58ac4c3648de15723db867a002bb70b1589866cf3c46ad63d00e8f403690637, 0x44f58b71001e2364e8ab4723d08d8cc91bd00207b944f0ab41a906370c21db8, 0x2c5700da418d430470ec4a9]

private theorem check_sub_32 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x37fbfbabe7974b343 s → s.card < 13 :=
  checkRoot_sound (ws := cert_32) (by decide)

private def cert_33 : List Nat :=
  [0x66b15c060e8e818ade0805b014240275d1e523c33c6ebc90e6834a2c5710b3b, 0x5ad15813a987a92015228103893c6a51d3389054246a7948f06c96802439a0d, 0x6a794901e203b450b198d864962b20a47a6683423c1c2142480bc9315b11d40, 0x78c19af6a781b41a5162b509190e103d490009a02d62740c678c192d8004ea6, 0x68c0b353834c24241529e52740c35ae5a405a0528d30d4b2424a448784e9637, 0x4ad4b2424607a9121a13474e5a40600529e3034e055275a9626fd9242402239, 0xc79a9c1e61228123894483016bf52052b52c107b98234c2450247128901681, 0x4a78e0f56241a86834c247ec871201016932cc229d7ea4eb856d202d0295996, 0x5091c8f80042352c4d49e5ac87120111a9e723c12d80c0b13509090e1311f8d, 0x564c9000c79a9c1e621b272ccb3080a1a2b0295a9c48603ad643890086a5589, 0x5250b4060599b968052847eac9ad00a048e2491a9e303ce4572ce0300295409, 0x7cd202f70740a53c6079c561e08010914091cf21c05e052c1000d2286838c43, 0xb43ab747928d39107411a0602f7e016b4561c93e48a048e78e8e814a7a30f, 0x1a7234172b15ba38940845f0168024914341a6222982bdf298004eb850902bf, 0x21603078d57c358a403c48a04a5020dfaf80b4034561c93e5905c9d70e8f18, 0x8cd7b528e5228683994480a1a2b029589c72506980d09e396834c2464718a5, 0x585223c723d63862781a848c870960f09ab0f017b53a0628d80c00a56270698, 0x72d12180494f313a05aaf80c03c458f99405ee0e814aac38538c4f181ee5a28, 0x48a048e38c4f181ee59876a522b83a052b248d4a0480bd987607189e303e234, 0x564e20e3c6069c4a201af7ec921278c03ad271161d7cc202f70740a5564c2b2, 0x5024f050c946981e220b248f09c40ea12411a14f25207078566be0300eb4a3f, 0x564d6944a40e0f1111230783c40264fd5935abe028484a20d7cd202f7e50e10, 0x64f89148aa04ab7ef199e0a10825103ce3e610579288b58407cd17b33c1423f, 0x4a2021e6270698789193a271160768ad4092704f0508f18405ecc825103ce3f, 0x26e4840021d42478384c370207a66279e13724140980043c26435cb47ebe001, 0x8839f3470207a6784ce10800433f5f05c94509190e1310f3f5ee040f4cc4f3a, 0x82bc28108e8a3f62708254c3cc4451017bf62a12010a1132520707c17251d13, 0x3840c3928f09810a221327cd202f82c5f944a400850cf09ba649218f7cc9e13, 0x30042887451fb1390e0b17e51d135f01f347891c08021444221017b81095331, 0x5ea12261ee4840021583e5279d3f62b49ab88386c05f05cb47c4de381095324, 0x60f949e74fd8ad26ae2287241638564de3080042a812a47886279aaf2511935, 0x21de355e4924356e98315ab15b8110008578d5792490d4bc6abc9261ee4804, 0x490cf3e5841cbf62e040f4c4920678d4f3a270e03e60e8f315ae040f4ce4840, 0x7ec569374c1f2c20e5c081e983bc6abc92486fd79058e040f4cb498578c1f12, 0x48f09ab68f94898821a2b50244384a9989c021434060f19af824d4be6510c14, 0x4d1a0010a794be68ac23c1c25424209530f39120b35ec4f05030181c20160b2, 0x480428680be0b15b0c729627828104a12321c255b47ca49c060f19af4a40e0f, 0x5e4a22c6a71d3070212a602142c05f058ad68e59ac571123966d4e3a60992a8, 0x21444274e59bc6ad15b8109530582c4e3a650e039689408280c1d325ac4e35, 0x64b442868ad2a602142c172cde306271aaf25120b978d579262b442868ad2a6, 0x4c7082b13000867cd1424250cf353ce998503016bf56a12064c9481c1f0c741, 0xce99bc6a71290303d3447eadf120a041ba66f1a9c209530f311143c66e040f, 0x7ebc9443ce5a3f64e8e1e309408562b602f250d63c7cd202d24915897020085, 0x31117bf24f9a39206158902143325ac4e3a8620e10562600106a1a391e21f32, 0x26b60010a792a65090442383a02f7ead40924f9a39021433a64b589c209530f, 0x5a4dd3086487b07ca12010a0dd1e6abd9bf62b49ab72412a61f15f3066bdfab, 0x20ac4810a0dfaf6a798c05a4dd3064f9a284915a2b5025fb26a782814a40340, 0x6a798c05a4dd3064f9a284915a2b50244387ec9a9e0a043405a4dd308648825, 0x270d43968f892f6ac56b8109532430ac48858a20010b0dd2b12e0405020dfaf, 0x6a700850b0183e64b52126278c4456e59af24f98264ad4e010a78c075ac5fab, 0xabdfb2484a19e72ce0010a79c084a98c245a4c3b55efd89c86f99af70212a6, 0xe5a3f64cd6050301838109532430b49896abc931390dcb466b16937022001]

private theorem check_sub_33 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x3dfbfbb70715de3a3 s → s.card < 13 :=
  checkRoot_sound (ws := cert_33) (by decide)

private def cert_34 : List Nat :=
  [0x4831e1574c91c476edc8952b84004c11e1374c91b00ed578c686d2181b140b1, 0x48b923246a44a60011a1b10946b55e54c0688c170800991296835a860abe01b, 0x26e99235e846a518d4395301a3405e846b4728930010951b50c1dd150ea49c3, 0x248e22e105932252f11b41a157c036906430cedd405ca4488000dca24c6da3c, 0x2cd1cbc46a43ad0c1cc0d4a05ec35e98b085cf40a252d06855b00da418f1aaf, 0x5ce512d42f4c352c1c3a97e1894372896a16a5818752fc33786912ae486c426, 0x4ca44866e1da96110d2405cf11882c846a418a4386686d322730c33c6ed0dc0, 0x3699e371059ac580b9e2310581b9686d3221a61e8143103bd03016a11ad1ca2, 0x68e5dbf5225eb0248c4181a9409586b5ac05c8c92d18a44844205e981a89cb4, 0x4a8c9241911eae10dd3225204ab41a151b27a00930806d20c88edba63621724, 0x84960304235a396e212a30254329449803f869202e10dd08d52242343699139, 0x52242394498db430350812a8d93f004a2bf64d0dc05ce51304260a8024a4488, 0xcb40445ebd0a238d0d8380b8eb934f12322c4df8630f40450e9602e10dd80c, 0x38d0db70c60a8580b8eb934fd9242402213784cb325c7148908e5a1b4869e98, 0x3690d307a60a9688b58214471a1b5225e800b0171d7269e246458ac40cc10a2, 0x5efd9162af1bb04288e3436a448780b8eb93490c3d004a23c6eb8e29120dcb4, 0x5a4cb2600e5a1b106a21878c0f29484419d46c8b26686c41a1ab403d021a2bb, 0x5a180c3104448136d069a10f12322c4d83d00b43c53af180752b8e092274085, 0x38b8f343644486029800760f09a90f0d93c48c91b968444b00ea4f0d381de93, 0x2c98e812b1123b72d0da6788c88908b921a1a7181626a43bd00b43018ae4d0d, 0x34363374cf11920079484686c41a1ac0b325a32201608949e68341b71001686, 0x26a43b02cc920c8a000ae3d008bd000d822527462d648c90678dd3162ad0d88, 0x78dc3928859cb41a7169352242370ec0b088691a1b726888906b8f181a71bbc, 0x12442b9686c41a5c78c0d38c1e135a322bf52248b436e4d2d1814f2e3834c23, 0x7ea4f187ac069c12442b77854b26686c41a729171d464a2ad7ea5923241dba6, 0x6e1823f00491b272d0d8834b8f181a722b9687518d38a44847e004370d0d230, 0x52242c022d1c9a869a01112a49bc68e5fb244703923a30442106131d524c491, 0x726993f524cb44784cb324471a1b2225f800d0171d726a1877ec971c784c907, 0x4279e153a3088908fd4937ac91396834e441049e374471a1b22249000b0171d, 0x467463f521db868a5909e222412e3ae511c80686b436f593f524de374c58ac6, 0x7008b41a69eb248f09bf0021b868a75ca238b8f212225e800b00d0d686d23c, 0x2a906370c1d7083434e43648d71c72686a17855b867a003c236a509e4470a87, 0x18444950e11cb4369912e383509e7ac91bc26fc0086e1a34022d1c804cc91bc, 0x100d24]

private theorem check_sub_34 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x1beb7e27e7d6e33c3 s → s.card < 13 :=
  checkRoot_sound (ws := cert_34) (by decide)

private def cert_35 : List Nat :=
  [0x72697920af1a9174c12a62c140c47ea44a8686dc9a4a042b522e981686dcc2e, 0x34e5a3d60384844c3d4904b0cabd50a4839340de155e487432215fa912a1a1b, 0x1c2543422d4d0d7ac1d15031483d60e8d3968a04844c3d4904abdabc1c4a235, 0x4c6e1bc76e5fa9508d31b34342bc6ebc90e7ac0b1503108bb70fd7a61e0d192, 0x12389234a34d357ac03b4723d31b8655fa912a1e814a34d3a76e17920ed1c8f, 0x2c491a81239a391e98dc5522543d1ee47125edda1b0cd4d3a605a1a576e1fa9, 0x10a22bf5275310386840e24160b966f58432a442bb70dd7bf52f40846a69d30, 0x730583c4c75c084af8d355e4a2984c7559a38401c172cde307ca5faf24f4c0e, 0x2510d0082e4eba60fd4be34ad30f38412bc66bc90e8ca1fab5225a287470233, 0x38412af2410ea61e21c2b68f948988f20b07acdc1d52242104a9879c5e55e0e, 0x5e4a2083090925203848356d1f297ef584172cd7957471a9d4c3c4388d05cba, 0x7ea44a84a041c172cdd3068f9ba63711ab456444b9667408474c1e3538f94bf, 0x66e60b02cf94bf5e4929170740c568a00ba222559a66e60b078f94bf5e4a2a6, 0x830cd3d50255b83ad0d847269d1c1ef94bf5e4a23c4af1ba812acd3a38d0d85, 0x486d81606e4eba383da3e52247445efd49d702543d663ce3436389076058aaf, 0x72cce3a2a59ab41c4921b8b0583e6e707ab1211ea82a599b41c4921b8875ea8, 0x88e5db87cddfab24382261ea481b82c1d331b114357cddfab12a148f08f5841, 0x6e98da408ada0e248deb074540c452a5f3810dd31b48115891c491bd60e8a81, 0x7cd0d907acdd150315fbb1acdc081e99b903690a810eac48e248e1b01acdc08, 0x38401347cec491484979578cc6c160f629d10fddb8103d3411a115891c491b7, 0x527a0b920706bd66bca818cf122324c20ba3c11d9c20a44bd66bca8188d1fab, 0x70edca4508d59b4c15e375e4873d6058a8188354bf76ad18278c1f1248e8889, 0x205930f8649d4172cd79a560da2846487377890da676e08ba38f58162a06311, 0x1af40847cedfaf6ed073c486dc902c987c576e1e377eac4a88235a1b7a043b9, 0x5e481a62c40e0f86d208d34adea802757922c4032636d088f86ede2b46a04c1, 0x250469c1e444a87a1e11d7eacd3e5e4a08d12a1e810c98eb8223e1907a04eb8, 0x1238e0d7a0444272fa0af24f9fab70444a84c59e810e3dc9a1a721bf5669f2f, 0x311cc15efd5891c0ce0d665881b4c3c8a47aa119d0315fab46a1c11486d316, 0x1c74086823599660e1d9c1e462286ebdfab46a131b3834292484448e7ac0b15, 0x2562ab76e0e817ac11ab12382a62c40e0f684521a1b117b74c6c82f7eacd12, 0x610de813a8dd9c1a6890e0b08b116e40da424381c160f598d38edc111e5931d, 0x3a8c90e12edf817a70786486da0d350cb263640e3b7e751812a4870682359bd, 0x3404a8682359bd6099b90383e2383a8c90e12edf812a7078682359bd610cdb8, 0x383a8c93b1239a24]

private theorem check_sub_35 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x2ffb9cb787d67e322 s → s.card < 13 :=
  checkRoot_sound (ws := cert_35) (by decide)

private def cert_36 : List Nat :=
  [0x200d5b47ca43981a140868821eb1021942356b823c486da0e205840f5311dba, 0x1c0d5ae7ca43a5205828188a1a1b502412b5cf94874a98b050310c3d62f11b9, 0x46e48164c3d5ae7ca43c57ac5c8f2c141bc1cd0da456b9f290f112b91e98dbc, 0x78e4eae383e21a56b8e160a0de2436d074352f52bd62d068e12043047890d85, 0x1c603445214001727589c1ec0b13561da3e522474548f8d2b0e58283486da0e, 0x3ad0dbe34ac384725171c1ea048e301a21678c0b32627028008e4d2b5c51434, 0x601d4937910418707589a7cc9a1b0a002b928b8e0f60f09ab0ea048e301a2b8, 0x28b8e34361559a7ca43c31245a1b7c695870908e967cc95890a041b47275891, 0x57104297cc9c1112a189c686c2b0784d48772695ae2898e810a022b82225439, 0x62e4a060211eb02c9802b68342a38891e307671c940c042317ac921168342a3, 0x6245c3c1cc8b300ca1185031971c4c59c1106e5d851a69e2356d07447aedc1c, 0xf1df3470207a61c242393ac4e1060f49ab0f11205686d30004acd0d28b9d9c, 0x36908bc1c255a388e5e8050f590e12f9a116268eb8103d33928b8e1060f09ab, 0x1211dbe68ac3c310f1196206868e12ec3854c6da111f0d72e3c98b1c1a0dc08, 0x2291e0e12edf1a561e2bc4675c0e124479c1a15dbe34ac3c336751bc4870691, 0x561e18f68ad19d4c3c7080040b30627869402184c27690ea368341262c40e0f, 0x21131d7020039207069460589ab0f15f343a8d89e1a5070902188000ec0b13, 0x8834ea63ac4f111204304764de300ef9a2b46c9c941a7084510f9a313c38486, 0x3511e132cc9a1b7c68e0f601c8000f084911ea0310000df3b12399302c4d587, 0x50d07325cacd0d2898b31223e2bb7670791686d406200029626f07327cc03ab, 0x60f09ab0f1483134b8a300e18084788d916269879c200223478c030120001a3, 0xc0530008f18166438e0f72506c456e088f4cc4f060211923502471a7cb8a0d, 0x383dc941b0d9392834e3c26e08b00e1808646a048e64c4d3e5c7a226704589e, 0x601c30108707b9283589a7cb8f3c46a048e8ae088950b8f3134f09b00e18087, 0x2c4dc11]

private theorem check_sub_36 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x7f174b787d5be3e3 s → s.card < 13 :=
  checkRoot_sound (ws := cert_36) (by decide)

private def cert_37 : List Nat :=
  [0x1ad5e23241d5b47ca44c503000bd63046b456893292090607788c9066b0ddba, 0x1a6120c0b0d5c172d06987af1aa24c146065684829130c93f629060282e4818, 0x6a1c6050d08c317a19ab968f11844860685190d4be5241cbd63043357889306, 0x2085a870e8de2418161bd62f11a644e482418fc3350e1e10d7ec60b968f9126, 0x290d8ab46c92116ac4f1d4c04aa9201c69424199c360edf8682e5a3e62f5126, 0xb046947ac9e330c04aa4248ce8c8b0009578d15a3648932920906076a1998d, 0x222620d6245abc66e5a2b088c9141a618416490644520601168ad3226a79490, 0x72d180c222424126adfb23cd4e10311093246d4f3c26e4804601c92418adfb1, 0x222419c6278c1072cc3b5291193c6678c31220dc9038d4a307cc920c88ade33, 0x784d20c222429c6278c1066e60b00f11fb1304120c06f984172d21b5784d80c, 0x56fd89246f593e524e20d7240c1552241b17ec921246ada0d0b118357cd1f94, 0x5684829128c92418162b966893182ac490c0a155a120a44c364991392090603, 0xd158227c5488906f5924784dfab0e483443a35f347ec53222a6024172cde93, 0x46142b9661891486c14a644c4f3d26e482b1215f3246f0ab0804520c7ea4392, 0x22d1ca464f4a1278cc3182b148b4725120c07058bd661a1a34845a2b6270c15, 0xa09f3248f0ab37240c0688ad924562518506cdc90301a1b062ad08c0a0a0b1, 0x448483928f09950ecc30746c920c0b0df324c89c94784d9871814342309910c, 0x20cc3182a4449e0a1dfab4648a436490c152224f0508fd5a3241a1b960f9a26, 0x26adfb27cd1c942511f344c7511c784c889181433f6505c94861cc324898e9c, 0x18fd587241a2213c14611124830478543ab270d93978cd31d447088918142c1, 0x4c88e8c0a7a01138402be6491e157acc31229115a13cf8abd264448448f1185, 0x7acd322384109e7854e8c22244c27eca0937acd11c208531d78548891108292, 0xe1e08666f49c346708213c98e8c0a5438582c91bc26fc3337a522117eca093, 0x88f09c164f9a2644708213c543877e199bd290c63e689911c2084f3f2890615, 0xf9a2238410a63a5439e0a1a0b248f09bf0ccde94]

private theorem check_sub_37 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x3fe3f0a5e713f32e2 s → s.card < 13 :=
  checkRoot_sound (ws := cert_37) (by decide)

private def cert_38 : List Nat :=
  [0x5cf9a0d48a048e1915d38229140f4c0dd3282c4f3378d4a0d60f890e1915590, 0x27147261e0598d82c03b528fd89e76f9a0e131523b70fd8a61e0de350e491c1, 0x46a0491703d3313c19a941acc3c37ca11a61e09fb122d4a2e7c686b382c03bb, 0x34c0607824ddbf650c9341acd74126a04bb70987b0181d8bf648c9436b049bc, 0x70444b4501d98f4cb8f30181e093788d9317e5069a88a049170f198f4cb8f0d, 0x1811e374c59ac15cada0d88ed5a30305cbb7ec4b266e1dab47ca448e8a91d3b, 0x6259c8f4c6e08d0d0870782b8c0f04d5e374c598920ea5fc468c492350a478e, 0x56b9f2946487095105c8f303633e5cf11b12c98da812160b91e606c37cb9423, 0x82c0b260111dbe68c4f0e120dc941a707c10098b13881d2263605bbc6a598bf, 0xf098b966ad1b41c0db941a718c1605930088a55a3523d98d683823728d4f31, 0x2c4df341c255a36a783396634e0f7e51ba60111a941acdf301c25593723d300, 0x4c3c8a378d4a1288ed42376719964c6df1a0afd5876e51a911ea4f441d060b0, 0x50acd0546f1b94250d4bf56a44a6363cc047cd1423250daa93cacd332c0da1b, 0x3478c057eac392290d33436f8d3f28707911215ba62ccc3c346ccb2636e08b4, 0x62480456aadf946ef1c1112a0f181e71a1b665843e241d59a86a049170f19be, 0x88c5db8645989e06cde37283583e24386441eedc0166e47981ac1f321c31337, 0x1a13e5279c1104f9ba62cc1db92834e441cf19a60009cbb3034a307cc870c, 0x2849c1160303424cedca93ce08920011e302c99bc31a78c392834e332ce08a6, 0x2cc870c4cdca120119d9e30ece322ce08b0184800678cdc946f0d9b93c61d9c, 0x3079f1a4c00233784d487605990e1910894508da1b04d5e331a6949e62447b0, 0x368cc02845948760a119c1e980047ca4f31350d4237c68e0f521c2422c39423, 0x34cc3b018a04a60018f31383cc3c46c8b1388f19b436c4d2330c0626001a134, 0x22cc38278384a846c4f181a72226723df804c6d98d08a11981c261b57cd0dbe, 0x524ce0d0ccc3b534e61a61ce479170589b30efc00578384a846c4e0d307a238, 0x4c6e2357045a9e62dd733508df800c707b9343548760589c47ec48b83cb9423, 0x5024234723d31b78c03a927118b762cd70d30a04a926c06067ec919200d1c8f, 0x64fc01286cde332c4db875c79a1b1a6980c502443f648c900863d92330359ae, 0x34c060664589a97e99b87240171e3034e4570444a8686d3373c6149360303a3, 0x3c46a049170d0db9]

private theorem check_sub_38 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x2dfbf4b585d5ff281 s → s.card < 13 :=
  checkRoot_sound (ws := cert_38) (by decide)

private def cert_39 : List Nat :=
  [0x1a111bc6e1892432d070c88e9e375c7959a1c302411a509005275d111f11416, 0x1b0403d527460e451601a523db8607057147a01212467464468b95c036a47c1, 0x62b95c11a098b77838929206d30f88e942e3cacd403690c911e15bbc4648314, 0x326c8111e11bbc6634a410048732887572b1c3181906cde35283530f5240044, 0x1edd8916a1a20e5c98d8166b959a1a51b900049a9e523c8b082c870c8cacd30, 0x464834422c919a1ad0cbc2aa47b01819bb122d434300c0cba2a686835240026, 0x1ac06370c0d93d62491bc6a69d155240da61f15eb2343580c06a51263641bbc, 0x6ef1ac11ad0ca61e1a13a6e9959a05046b37ac9a1b80c0cbc6a45d158aa4934, 0x1e1a08d66f59304498e8c890593d6700d353cf0ab720198224c746436900d90, 0x8ac5e376a198bd46ae08d0aa481b4c3d21968386447500d906e695b53cf0a91, 0x190430452400261f0da3c46ae01b785520c08c0cb41c89a941acc3261ea4800, 0x34ac0105278e8c0d00da61e461ab34f4a402274604523d31b210e0c034f4a1d, 0x3219eb30cdca1d4c8870c888ceb30cdca321cd08854c3d490010d81a7ac8a0d, 0x1d1182921046826619a947ac2011483190e68ad1c54cc91a93d04010363c8b4, 0x68ac7224675a9e523c3bd28dc800869149d1e4521b20002330cd4a0d68ad1b2, 0x6a4601b1c302c11a51e8086a608020dd923523ce8c0af4a350cce1b48235986, 0x806c88f3a3080008dca0d661a1b2806c83746ac70c090403d66361b50ccd1ab, 0x411acc32b467460e4500d911e1de946e40043]

private theorem check_sub_39 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x334bf4b5c6e77f041 s → s.card < 13 :=
  checkRoot_sound (ws := cert_39) (by decide)

private def cert_40 : List Nat :=
  [0xd0182b46e8ab50c11bb17a013431a951ab42f403a38d07058234a370d0cb29, 0x1c0d9b982c1e9c62dca354c002a34b1603042ada0e06e8a3d62711a54c002c4, 0x1c243b77cd1587867519d7089e807479c8f1c2433f561db868634b2b42e8ab4, 0x46e110e12f40044279d1c1f05c947e19bbe68ac3c57e51e80821929e423ce22, 0x7ac5c224c3dc901c242bf561da868635fab12391384694239683508f86ddd25, 0x1e384867eac9bd010db8d82e5a3e62f51381c251850c412a61e85a867eac3c4, 0x730182270751b13cf8abd263848772400261efd5876a1a2406089c1d46d4f39, 0xd1203042792a36a71f807a4c7090f09bb07af8a823c953000add89c6a1a22b, 0xecc33528384864c95185010d0b12a1d8404279e931c242a54c002a37ec4e35, 0x40e0f88ad8406089c330cd4a261e384867cd15872a8d290001623e68e1115, 0x869878e12091a520002c36a7078e12fc0036a751a53d0dbb83a05b866a782a6, 0x384223e2a7081e0a0deb30cd4a4356992a33c14eb86619f941c243260040e0f, 0x7088e353b043337a4df34561cac50af9a3f28384950e8c28582199bd2684f35, 0x11043337a4e19c004129e7c541bd6619b947088e353b115bf28948211e38484, 0x12543854a79a9d46fca37200208666f49c57cd1c1d4694f212a1db941c25f80, 0xf9a38448478e]

private theorem check_sub_40 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x3e7bb0a6e7079e2e1 s → s.card < 13 :=
  checkRoot_sound (ws := cert_40) (by decide)

private def cert_41 : List Nat :=
  [0x6a188000ce8a87564e1a274c9c22806cc8950182b9200130f56b9f290f11e0d, 0x36386350c9800574c91a82b0d5a36a1941564393000b098297cb9923806cc89, 0x6438605885483e5d00d8274c91ab26e48004c3d81912386350e554068cb95c0, 0x28e89ab0ec0c8966ba0280c8d90e18163406089c1912ac9a61e15a945ccc323, 0x329531b0a32328423dc866a0d72b0ea5f234a98d858839d3e68e11261e0de35, 0x5c51c8f3039e130a9928c0a021875089c405c094211e60335788d58768f9489, 0x6619a944c9460501155b032c87181e0dcb378d4a2e7ca49ab4c946050115f32, 0xa022391ea49826a517330c992a30a0220e60f0abe6500db032114a21c607b9, 0x3224a870a003a364386256a517330d107b436e47982aa44846619a945c992a3, 0xa0043528b9987866da32469461912140056a517330d0caa2806da3e7089e13, 0x72cc344686cc892a1d4931c31a864c003c25c8e01b68f9923784d28c3224c06, 0x362473c26603046a51cb30e9928c0a0223e806c70c2a1d30008d1f291265a94, 0x6860ab528644a9261532518140436700d8500992950ea49856a517330d0c740, 0x28644980c1549378543a64a3028088d0dc05c60a9912a49854c94605010da9b, 0x4036d1cae]

private theorem check_sub_41 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x1573d4b6e0b39f2e1 s → s.card < 13 :=
  checkRoot_sound (ws := cert_41) (by decide)

private def cert_42 : List Nat :=
  [0xae89c172cd2a6001464430e1140366448e18115937aa11b9200130f8835f35, 0xce5128423e19b4a8e01b1838499564c2b944a108f8601fab42a1138806c499, 0x50f5fab461460e44e04990c99290423d9b9824dd4466e89c156fd1a51838499, 0x606448e190c6ae564d4b032c87046634c0f730d72b26a4133723cc0d8631400, 0x6085589330dcb35c951c036c0c8456847a9270c73246e11391ea49ab5d00d86, 0x88414335cc91b84460aa5181603032d0dab423d49388c91c03660aa92694605, 0xa6e2ba66fd48f30389044c94605370e0bf64389261e0dd335cac98d82c0605, 0xa352982a38905206d30f530d5b05cad81924381bf64e89a966e47981a9928c, 0x8441a1b0addfb266b93250b08c3246487335cd0d982a153251a15bc352e59b7, 0x471098e7ec99ae6e146a546487090ce5a1b4c3e1bf64cd70d0a8c9261e38486, 0x523d0c30b017411a151ab7ecdeba2a98787844202e6e98133723d08d4a40d85, 0x2641fa91ee60ae66f601b4cddd150ead08d4a8e1c05d05cb37a992ba2a155bf, 0x7ee113a2a8c9261e1460866360b27b0d7331ad1fb270891924c3c28c3224442, 0x5289c403615b8c4a1dd331a60ac37aca0b918141ba6634c1586995c05c644ab, 0x12a498c0a1a1324ce11391e98dc05ce8aa3246448764fd4937b0c6bd6505c8f, 0x12a5fa3241460674cde982b0d73372d0c15464828c322434226b99b96860a99, 0x3219d327a60ac352fd4c03624cb47289c0f42e8a8766ba0937b0d1ae80e5a19, 0x7a60ac36e14db47ec8625708908f305609332244c26705cb35d00d856e312b4, 0x723d4bd50352c0361612b6e39d405d05cb436c9fa27015b8c4a3d0991225d13, 0x8695f2e7e1a0b9806d4870a992a30a5a1a17ea47b982ba01b08a108d4a8e1c1, 0xd0468280a118536e48164c3d5ae7ca43c50cfd43d806c296723c2ab5cf9487, 0x806da194c58342528de23708930f823428c3224334510173e56fc3120f1083f, 0x4c58c897e19b870f05c8f42361ae8019fb844847a62cdc38684d1b8682b86a1, 0xed1f29126622678ddfa904f972b0e4a0b91e606a54c5828c8aa1f2e708a01b, 0x6f00db432f4c251814b06241d5ae82350c3530174172f4c0d421460556fc312, 0x322440f73046a1561c9067f117400cfcc3d241dbbc70887a14a302961309a3c, 0x3d00dbc267460470444a844987b920022320e35e377cb9c22806de984a30296, 0x1c302b944e088f7e01ea80d1171170b8f0932e480e18fc3067aa11bc270d32e, 0x26f40102c75ca21c322112659f80206c70c08e4eb8223e1a8788c996206cc89, 0x527981912386464cf11c036e479912fc30526f40102c75c221c3223c46fc302, 0x1eddf155019fa926f4040605881b8c388b8724013f64f54064649f1578b9593, 0x52e112e3c644911e11eb27eac9be2aa031260f119d191482b46b8f027275c11, 0x2cc06047275c111efd93e24022285cadc11806d80c08f11b22c55ea80c48044, 0x223d83c467464532255937855b8624002b944e088f610171d191193c6eb8f13, 0x9017147269a2b42c0cc40a194be6e4832e3d00d952c6448626adf807ae5138, 0x4c0023934ad71486c19238069e155c5128c0af58164c021b470452a66439e15, 0x785470c08695ae28e61a67a0131b2c55c111c302c05c51c9a868dc114a8d90e, 0x7269c1168393000d091b0704601b4a31e8008695ae28e5e0e6458ac422e1eb2, 0x350142128f4c0e25102914a98d8272cd72b3451b8500494341c60ac56e5171c, 0x34e08b43254c067ac8b2600951921c3222e72ce0b270452a65c71a1978543ab, 0x4c58aa5464870c88f601a4c58a984a3023d66f1b94648c9008311a3c6ea10b9, 0x229531b863a0804c6dc118069b9472ccb151c3044246e4d2b42e08c03611e37, 0x566a19466e60b22a60a1270442ab35014218699cb334ad0a82c54a378200340, 0x2a61c114a309000b05cb32cc959a80a10c478ccb322a61c114a320800d01421, 0x98b13606448e191109e5c71c11806df807a4cb150ec0c891c321b7728de37, 0x7e517330d11c111e7171e1239a1b7e003426ec109e5c71c11806ca877e1833d, 0x2058a8788d0c9626847950edc305704448e450c02e704448e686c1a61e70800, 0x3cd0dc03458a99123860944e088f390dbb844f4999123863f0c15a111e98db7, 0x7a522118069f347e50c891c30a870d043337a4d32270447c420fc04126f59a1, 0xd00db47c6a0932c9803f0ccde948a84f2238f8d0e1854385824cb2600fc333, 0x34d0ca51811409223d0bf0c61e806ef07120f157167088e0f4278c891c30a87, 0x447201a1018c3d01061bf28f40410c483b778e111d1894f40342610f68e1139, 0x7c6a01b32242ab0e48a3f0ca1e8082e110e187628f7e509076ef1c1d1894f21, 0x4a45c430cf1ba13cf8d1d18948c03624c87561c9147e18c3d010622278dd29e, 0x806c4990af54213c6129170746442484f3e3500dbc1c24cb928ac3bd0020e8c, 0x604201b783849906e08a518760b928fc0287a60f216ef8d2b0f19c9a56fde37, 0x28f49ab34f8a874c75c111f147282a7828228b998624fd5891cc931d70447c5, 0x1816286784e0b270447a67c682bf561c9143cb8e8c0b11440501999e0a0e0ae, 0x564e0a644e088f3cb8e8c0b1a01a7cc9e94322422644e088f564de150e7971d, 0x5c7131b564c3066e1401250247182b11cb08069e157cd0c8908f5987245193f, 0xc51fb21c4a1a66438491707479c686d714564c3a64a782808619fb2704529e, 0x1c480433ce0ea82ac87034a447983c48a370a0222b50248b85c70a98564cf05, 0x66fd91c1e452b43618a370a009281238c1588e0eb4367079112a0ab72819fb2, 0x223d0b70c60a878801f800a6d32522e07a17269e930edc3282a1e18e5ce0eae, 0x7089c9a686432812447a10e54c06249531b0a322b844e4d3432f09a51815409, 0x7c543c40c94f383b043037c6a0282afc0056e51eb30eac9c51e39fb27a4de37, 0x22e0eab2611f1a80a0ab9661db94880109e806dc940a01e930a7532522e159a, 0x4c0028c88a1ca13c14d827c6a0282b05cb37a4d5876e51f9d4c948b88c84f25, 0x8a84f382300d893260aa51819e807eac9c36efd91e30f89382211e370eac9a5, 0x5668ea6361464422f5e983c85c11806c4990af993f0c48a87564de254c0028c, 0x686e18c8069e157cd109e0a30c890cac3920cfe1a60cdd09e4471e1508f8907, 0x7854c890f00db47c695872419fc47cdde150e4833f7088e0f4278c891100d2b, 0x26f0a87883109e4471f1a06ac9bc2a1d31d18140442219b853c9508f3889c1d, 0x322424036d1f1a564de150e9929e0a022b844707a13c644a6001601b68f8d2b, 0x30f993f284a2bc27059284224c9e30fca05181e01168f8d430e9911c1e85c1d, 0x7e50c890a894211e7201168f8d440e1609378cda191814240222559a3c85415, 0x19143c126f19b83a88e34321601112acd1550847987cc9f942515e1382c9c1d, 0x64f890080695b4371079e30f09c100fca191215128423ce4036d1f1a4a45c1d, 0x240201a56d0d9e42a0a984a45c1d1919c22505609378cce8c4a784996e5043f, 0x209378cd11c6e50c890afd93e]

private theorem check_sub_42 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask 0x3f7bd4b6e7f7ff2e1 s → s.card < 14 :=
  checkRoot_sound (ws := cert_42) (by decide)

private theorem G66_no_indep14 :
    ∀ s : Finset (Fin 66), G66.IsIndepSet (s : Set (Fin 66)) → InMask allMask s → s.card < 14 :=
  branch_step 2 (by decide) (branch_step 7 (by decide) (check_sub_0) (branch_step 23 (by decide) (check_sub_1) (branch_step 9 (by decide) (check_sub_2) (branch_step 5 (by decide) (check_sub_3) (branch_step 65 (by decide) (check_sub_4) (branch_step 37 (by decide) (check_sub_5) (branch_step 58 (by decide) (check_sub_6) (check_sub_7)))))))) (branch_step 4 (by decide) (branch_step 10 (by decide) (check_sub_8) (branch_step 25 (by decide) (check_sub_9) (branch_step 16 (by decide) (check_sub_10) (branch_step 15 (by decide) (check_sub_11) (branch_step 6 (by decide) (check_sub_12) (check_sub_13)))))) (branch_step 11 (by decide) (branch_step 20 (by decide) (check_sub_14) (branch_step 22 (by decide) (check_sub_15) (branch_step 54 (by decide) (check_sub_16) (branch_step 6 (by decide) (check_sub_17) (check_sub_18))))) (branch_step 10 (by decide) (branch_step 23 (by decide) (check_sub_19) (branch_step 45 (by decide) (check_sub_20) (branch_step 37 (by decide) (check_sub_21) (branch_step 51 (by decide) (check_sub_22) (check_sub_23))))) (branch_step 3 (by decide) (branch_step 16 (by decide) (check_sub_24) (branch_step 15 (by decide) (check_sub_25) (check_sub_26))) (branch_step 23 (by decide) (branch_step 42 (by decide) (check_sub_27) (check_sub_28)) (branch_step 42 (by decide) (check_sub_29) (branch_step 32 (by decide) (check_sub_30) (branch_step 54 (by decide) (check_sub_31) (branch_step 31 (by decide) (check_sub_32) (branch_step 39 (by decide) (check_sub_33) (branch_step 44 (by decide) (check_sub_34) (branch_step 45 (by decide) (check_sub_35) (branch_step 47 (by decide) (check_sub_36) (branch_step 8 (by decide) (check_sub_37) (branch_step 1 (by decide) (check_sub_38) (branch_step 59 (by decide) (check_sub_39) (branch_step 36 (by decide) (check_sub_40) (branch_step 49 (by decide) (check_sub_41) (check_sub_42)))))))))))))))))))

private theorem H_eq_14_imp_ge_67 (n : ℕ) (hH : Erdos151.H n = 14) : 67 ≤ n := by
  classical
  by_contra hlt
  have hle : n ≤ 66 := by omega
  let f : Fin n ↪ Fin 66 := Fin.castLEEmb hle
  let Gn : SimpleGraph (Fin n) := G66.comap f
  have htf : Gn.CliqueFree 3 := by
    intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp ht
    exact G66_cliqueFree3 ({f a, f b, f c} : Finset (Fin 66))
      (SimpleGraph.is3Clique_iff.mpr ⟨f a, f b, f c, hab, hac, hbc, rfl⟩)
  have hmem : Erdos151.H n ∈ {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s} :=
    Nat.sSup_mem ⟨0, fun _ _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
      ⟨Fintype.card (Fin n), fun _ hk => let ⟨s, hs⟩ := hk Gn htf; hs.2 ▸ s.card_le_univ⟩
  obtain ⟨s, hs⟩ := hmem Gn htf
  let s' : Finset (Fin 66) := s.map f
  have hind' : G66.IsIndepSet (s' : Set (Fin 66)) := by
    intro x hx y hy hne
    simp only [s', Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hs.1 ha hb (fun eq => hne (congrArg f eq))
  have hcard : s'.card = 14 := by rw [Finset.card_map, hs.2, hH]
  have hlt14 := G66_no_indep14 s' hind' (fun x _ => all_spec x)
  omega

end Erdos151R314Lower67

theorem OMA.solution :
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1 :=
  Erdos151R314Lower67.H_eq_14_imp_ge_67
