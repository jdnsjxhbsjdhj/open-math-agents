import OMAReductions.R_Erdos340_erdos_340_variants__33_mem_sub_R2_H2_R1

open Finset

private theorem joinMask_spec (s : List ℕ) (f : ℕ → ℕ) (x : ℕ) :
    (s.foldr (fun a r => f a ||| r) 0).testBit x = true ↔ ∃ a ∈ s, (f a).testBit x = true := by
  induction s with
  | nil => simp
  | cons a s ih => simp [← ih]

private theorem singleBit_eq (k : ℕ) : (1 <<< k) = 2^k := by simp [Nat.shiftLeft_eq]

private theorem sumMask_spec (s : List ℕ) (x : ℕ) :
    (let bits : ℕ := s.foldr (fun a r => (1 <<< a) ||| r) 0
     s.foldr (fun b r => (bits <<< b) ||| r) 0).testBit x = true ↔ ∃ b ∈ s, ∃ c ∈ s, b + c = x := by
  simp only [joinMask_spec, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, singleBit_eq, Nat.testBit_two_pow]
  constructor
  · rintro ⟨b,hb,hxb,c,hc,h⟩
    exact ⟨b,hb,c,hc,by omega⟩
  · rintro ⟨b,hb,c,hc,rfl⟩
    exact ⟨b,hb,by omega,c,hc,by omega⟩

private theorem blocked_spec (s : List ℕ) (x : ℕ) :
    (let bits : ℕ := s.foldr (fun a r => (1 <<< a) ||| r) 0
     let sums : ℕ := s.foldr (fun b r => (bits <<< b) ||| r) 0
     s.foldr (fun a r => (sums >>> a) ||| r) 0).testBit x = true ↔ ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, b + c = a + x := by
  simp only [Nat.testBit_shiftRight, sumMask_spec, joinMask_spec]

private lemma covered {m t x mask : ℕ} (hmx : m+1 ≤ x) (hxt : x < t)
    (h : (mask >>> (m+1)) % (1 <<< (t-(m+1))) = (1 <<< (t-(m+1)))-1) :
    mask.testBit x = true := by
  have hx := congrArg (fun v : ℕ => v.testBit (x-(m+1))) h
  simp only [singleBit_eq, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at hx
  have hsize : x-(m+1) < t-(m+1) := by omega
  have heq : m+1+(x-(m+1)) = x := by omega
  simpa [hsize, heq] using hx

private lemma step {n m t : ℕ} {s : List ℕ} (hA : (greedySidon.aux n).1.1 = s.toFinset)
    (hm : s.toFinset.max = m) (hmt : m < t)
    (good : (let bits : ℕ := s.foldr (fun a r => (1 <<< a) ||| r) 0
     let sums : ℕ := s.foldr (fun b r => (bits <<< b) ||| r) 0
     s.foldr (fun a r => (sums >>> a) ||| r) 0).testBit t = false)
    (bad : (((let bits : ℕ := s.foldr (fun a r => (1 <<< a) ||| r) 0
             let sums : ℕ := s.foldr (fun b r => (bits <<< b) ||| r) 0
             s.foldr (fun a r => (sums >>> a) ||| r) 0) >>> (m+1)) % ((1 : ℕ) <<< (t-(m+1)))) = ((1 : ℕ) <<< (t-(m+1)))-1) :
    greedySidon (n+1) = t := by
  have hne : ((greedySidon.aux n).1.1).Nonempty := by
    rw [hA]
    by_contra! h
    simp [h] at hm
  have hmax : ((greedySidon.aux n).1.1).max' hne = m := by
    have h := Finset.coe_max' hne
    rw [← hA] at hm
    exact WithBot.coe_injective (h.trans hm)
  have search : greedySidon (n+1) = (greedySidon.go ((greedySidon.aux n).1.1) (greedySidon.aux n).1.2 (m+1)).1 := by
    change (greedySidon.go _ _ (if h : ((greedySidon.aux n).1.1).Nonempty then ((greedySidon.aux n).1.1).max' h + 1 else _)).1 = _
    rw [dif_pos hne, hmax]
  have hle {a : ℕ} (ha : a ∈ (greedySidon.aux n).1.1) : a ≤ m := hmax ▸ Finset.le_max' _ _ ha
  have hs {a : ℕ} : a ∈ (greedySidon.aux n).1.1 ↔ a ∈ s := by simp [hA]
  rw [search]
  simp only [greedySidon.go, dif_pos hne, Nat.find_eq_iff]
  constructor
  · refine ⟨hmt, fun h => (not_le_of_gt hmt) (hle h), ?_⟩
    rw [Finset.coe_union, Finset.coe_singleton, Set.IsSidon.insert (greedySidon.aux n).1.2]
    refine Or.inr fun a ha b hb => ⟨by have := hle ha; have := hle hb; omega, fun c hc => ?_⟩
    intro heq
    have := (blocked_spec s t).mpr ⟨a, hs.mp ha, b, hs.mp hb, c, hs.mp hc, by omega⟩
    exact Bool.false_ne_true (good.symm.trans this)
  · intro x hxt ⟨hmx, hnot, hsid⟩
    have hx := covered hmx hxt bad
    rw [Finset.coe_union, Finset.coe_singleton, Set.IsSidon.insert (greedySidon.aux n).1.2] at hsid
    have hs' := hsid.resolve_left hnot
    obtain ⟨a, ha, b, hb, c, hc, e⟩ := (blocked_spec s x).mp hx
    exact (hs' a (hs.mpr ha) b (hs.mpr hb)).2 c (hs.mpr hc) (by omega)

private theorem smallDiff_spec (s : List ℕ) (d : ℕ) :
    (let bits : ℕ := s.foldr (fun a r => (1 <<< a) ||| r) 0
     s.foldr (fun b r => (bits >>> b) ||| r) 0).testBit d = true ↔ ∃ b ∈ s, ∃ a ∈ s, a = b+d := by
  simp only [joinMask_spec, Nat.testBit_shiftRight,
    singleBit_eq, Nat.testBit_two_pow, decide_eq_true_eq]



private def Prefix (n m : ℕ) (s : List ℕ) : Prop :=
  (greedySidon.aux n).1.1 = s.toFinset ∧ s.toFinset.max = m

private lemma start : Prefix 0 1 [1] := ⟨rfl, by decide⟩

private lemma extend {n m t : ℕ} {s : List ℕ} (h : Prefix n m s) (hmt : m < t)
    (good : (let bits : ℕ := s.foldr (fun a r => (1 <<< a) ||| r) 0
     let sums : ℕ := s.foldr (fun b r => (bits <<< b) ||| r) 0
     s.foldr (fun a r => (sums >>> a) ||| r) 0).testBit t = false)
    (bad : (((let bits : ℕ := s.foldr (fun a r => (1 <<< a) ||| r) 0
             let sums : ℕ := s.foldr (fun b r => (bits <<< b) ||| r) 0
             s.foldr (fun a r => (sums >>> a) ||| r) 0) >>> (m+1)) % ((1 : ℕ) <<< (t-(m+1)))) = ((1 : ℕ) <<< (t-(m+1)))-1) :
    Prefix (n+1) t (t :: s) := by
  constructor
  · change (greedySidon.aux n).1.1 ∪ {greedySidon (n+1)} = _
    rw [step h.1 h.2 hmt good bad, h.1]
    ext x
    simp [or_comm]
  · rw [List.toFinset_cons, Finset.max_insert, h.2]
    exact sup_eq_left.mpr (WithBot.coe_le_coe.mpr hmt.le)

set_option maxRecDepth 4096 in
private lemma p1 : Prefix 1 2 [2, 1] :=
  extend start (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p2 : Prefix 2 4 [4, 2, 1] :=
  extend p1 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p3 : Prefix 3 8 [8, 4, 2, 1] :=
  extend p2 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p4 : Prefix 4 13 [13, 8, 4, 2, 1] :=
  extend p3 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p5 : Prefix 5 21 [21, 13, 8, 4, 2, 1] :=
  extend p4 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p6 : Prefix 6 31 [31, 21, 13, 8, 4, 2, 1] :=
  extend p5 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p7 : Prefix 7 45 [45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p6 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p8 : Prefix 8 66 [66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p7 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p9 : Prefix 9 81 [81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p8 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p10 : Prefix 10 97 [97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p9 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p11 : Prefix 11 123 [123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p10 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p12 : Prefix 12 148 [148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p11 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p13 : Prefix 13 182 [182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p12 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p14 : Prefix 14 204 [204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p13 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p15 : Prefix 15 252 [252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p14 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p16 : Prefix 16 290 [290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p15 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p17 : Prefix 17 361 [361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p16 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p18 : Prefix 18 401 [401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p17 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p19 : Prefix 19 475 [475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p18 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p20 : Prefix 20 565 [565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p19 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p21 : Prefix 21 593 [593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p20 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p22 : Prefix 22 662 [662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p21 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p23 : Prefix 23 775 [775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p22 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p24 : Prefix 24 822 [822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p23 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p25 : Prefix 25 916 [916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p24 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p26 : Prefix 26 970 [970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p25 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p27 : Prefix 27 1016 [1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p26 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p28 : Prefix 28 1159 [1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p27 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p29 : Prefix 29 1312 [1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p28 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p30 : Prefix 30 1395 [1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p29 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p31 : Prefix 31 1523 [1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p30 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p32 : Prefix 32 1572 [1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p31 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p33 : Prefix 33 1821 [1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p32 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p34 : Prefix 34 1896 [1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p33 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p35 : Prefix 35 2029 [2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p34 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p36 : Prefix 36 2254 [2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p35 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p37 : Prefix 37 2379 [2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p36 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p38 : Prefix 38 2510 [2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p37 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p39 : Prefix 39 2780 [2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p38 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p40 : Prefix 40 2925 [2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p39 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p41 : Prefix 41 3155 [3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p40 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p42 : Prefix 42 3354 [3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p41 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p43 : Prefix 43 3591 [3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p42 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p44 : Prefix 44 3797 [3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p43 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p45 : Prefix 45 3998 [3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p44 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p46 : Prefix 46 4297 [4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p45 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p47 : Prefix 47 4433 [4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p46 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p48 : Prefix 48 4779 [4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p47 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p49 : Prefix 49 4851 [4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p48 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p50 : Prefix 50 5123 [5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p49 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p51 : Prefix 51 5243 [5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p50 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p52 : Prefix 52 5298 [5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p51 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p53 : Prefix 53 5751 [5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p52 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p54 : Prefix 54 5998 [5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p53 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p55 : Prefix 55 6374 [6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p54 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p56 : Prefix 56 6801 [6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p55 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p57 : Prefix 57 6925 [6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p56 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p58 : Prefix 58 7460 [7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p57 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p59 : Prefix 59 7547 [7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p58 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p60 : Prefix 60 7789 [7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p59 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p61 : Prefix 61 8220 [8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p60 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p62 : Prefix 62 8503 [8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p61 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p63 : Prefix 63 8730 [8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p62 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p64 : Prefix 64 8942 [8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p63 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p65 : Prefix 65 9882 [9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p64 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p66 : Prefix 66 10200 [10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p65 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p67 : Prefix 67 10587 [10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p66 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p68 : Prefix 68 10898 [10898, 10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p67 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p69 : Prefix 69 11289 [11289, 10898, 10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p68 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p70 : Prefix 70 11614 [11614, 11289, 10898, 10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p69 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p71 : Prefix 71 11876 [11876, 11614, 11289, 10898, 10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p70 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p72 : Prefix 72 12034 [12034, 11876, 11614, 11289, 10898, 10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p71 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p73 : Prefix 73 12931 [12931, 12034, 11876, 11614, 11289, 10898, 10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p72 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p74 : Prefix 74 13394 [13394, 12931, 12034, 11876, 11614, 11289, 10898, 10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p73 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p75 : Prefix 75 14047 [14047, 13394, 12931, 12034, 11876, 11614, 11289, 10898, 10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p74 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p76 : Prefix 76 14534 [14534, 14047, 13394, 12931, 12034, 11876, 11614, 11289, 10898, 10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p75 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p77 : Prefix 77 14901 [14901, 14534, 14047, 13394, 12931, 12034, 11876, 11614, 11289, 10898, 10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p76 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p78 : Prefix 78 15166 [15166, 14901, 14534, 14047, 13394, 12931, 12034, 11876, 11614, 11289, 10898, 10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p77 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p79 : Prefix 79 15688 [15688, 15166, 14901, 14534, 14047, 13394, 12931, 12034, 11876, 11614, 11289, 10898, 10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p78 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p80 : Prefix 80 15972 [15972, 15688, 15166, 14901, 14534, 14047, 13394, 12931, 12034, 11876, 11614, 11289, 10898, 10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p79 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p81 : Prefix 81 16619 [16619, 15972, 15688, 15166, 14901, 14534, 14047, 13394, 12931, 12034, 11876, 11614, 11289, 10898, 10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p80 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p82 : Prefix 82 17355 [17355, 16619, 15972, 15688, 15166, 14901, 14534, 14047, 13394, 12931, 12034, 11876, 11614, 11289, 10898, 10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p81 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p83 : Prefix 83 17932 [17932, 17355, 16619, 15972, 15688, 15166, 14901, 14534, 14047, 13394, 12931, 12034, 11876, 11614, 11289, 10898, 10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p82 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p84 : Prefix 84 18845 [18845, 17932, 17355, 16619, 15972, 15688, 15166, 14901, 14534, 14047, 13394, 12931, 12034, 11876, 11614, 11289, 10898, 10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p83 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p85 : Prefix 85 19071 [19071, 18845, 17932, 17355, 16619, 15972, 15688, 15166, 14901, 14534, 14047, 13394, 12931, 12034, 11876, 11614, 11289, 10898, 10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p84 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p86 : Prefix 86 19631 [19631, 19071, 18845, 17932, 17355, 16619, 15972, 15688, 15166, 14901, 14534, 14047, 13394, 12931, 12034, 11876, 11614, 11289, 10898, 10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p85 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma p87 : Prefix 87 19670 [19670, 19631, 19071, 18845, 17932, 17355, 16619, 15972, 15688, 15166, 14901, 14534, 14047, 13394, 12931, 12034, 11876, 11614, 11289, 10898, 10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1] :=
  extend p86 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants__33_mem_sub_R2_H2_R1.H1 := by
  let s : List ℕ := [19670, 19631, 19071, 18845, 17932, 17355, 16619, 15972, 15688, 15166, 14901, 14534, 14047, 13394, 12931, 12034, 11876, 11614, 11289, 10898, 10587, 10200, 9882, 8942, 8730, 8503, 8220, 7789, 7547, 7460, 6925, 6801, 6374, 5998, 5751, 5298, 5243, 5123, 4851, 4779, 4433, 4297, 3998, 3797, 3591, 3354, 3155, 2925, 2780, 2510, 2379, 2254, 2029, 1896, 1821, 1572, 1523, 1395, 1312, 1159, 1016, 970, 916, 822, 775, 662, 593, 565, 475, 401, 361, 290, 252, 204, 182, 148, 123, 97, 81, 66, 45, 31, 21, 13, 8, 4, 2, 1]
  have check : (let bits : ℕ := s.foldr (fun a r => (1 <<< a) ||| r) 0
                s.foldr (fun b r => (bits >>> b) ||| r) 0).testBit 33 = false := by decide +kernel
  intro a ha b hb eq
  rw [p87.1] at ha hb
  exact Bool.false_ne_true (check.symm.trans ((smallDiff_spec s 33).mpr
    ⟨a, List.mem_toFinset.mp ha, b, List.mem_toFinset.mp hb, eq⟩))

