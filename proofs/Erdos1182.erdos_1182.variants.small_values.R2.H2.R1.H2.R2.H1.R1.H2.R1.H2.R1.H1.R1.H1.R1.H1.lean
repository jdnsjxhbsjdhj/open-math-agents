import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Credit: @MonMothma1ABY
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/369861
-- Related construction: https://github.com/lefttosolve2/open-math-agents/pull/373030

/-
# The two exceptional models on eighteen vertices

We prove the classification for both ten and eleven classes without using
the independent-set bounds or the extra assumption about triple fibres.

Pick a vertex of maximum degree. Maximality gives diameter at most two,
so at most six vertices lie outside its closed neighbourhood. Classify the
outside graph by adjoining one vertex at a time. Each neighbour of the
centre determines a maximal independent set on the outside. These sets
are distinct because the quotient has no twins. Sort their bit masks to
remove the order of the neighbours from the search.

Each remaining choice yields a contradiction to maximum degree, diameter
or twin-freeness, or an explicit isomorphism to a listed quotient. On the
two ten-vertex and four eleven-vertex quotients, binary questions about
the fibre sizes suffice. Each reachable leaf gives either an embedding of
the required template in the complement or a complete exceptional model.
Lifting representatives within the fibres yields an injection. In the
exceptional case it is a bijection, so both directions of adjacency pass
to the required permutation of the original eighteen vertices.

The outside graphs use width-seven rows. Quotient graphs use full rows
of their own order. Only the two final models use triangular numbering.
The finite certificates are checked by the Lean kernel below.
-/

namespace Compact

def cats : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0]
  | 2 => [0, 130]
  | 3 => [0, 33280, 49668]
  | 4 => [0, 8519680, 12715008, 2130440, 10650120, 14812168, 6342156]
  | 5 => [0, 2181038080, 3255042048, 545392640, 2726430720, 3791915008, 1623591936, 1355154448, 813828112, 2994866192, 4060350480, 1892027408, 815958552, 1894124568]
  | 6 => [0, 558345748480, 833290764288, 139620515840, 697966264320, 970730242048, 415639535616, 346919538688, 208339996672, 766685745152, 1039449722880, 484359016448, 208885389312, 484895889408, 415639535746, 764785857552, 34905131040, 593250879520, 868195895328, 174525646880, 732871395360, 450536146976, 869274094624, 106334261280, 664680009760, 381279277088, 242699735072, 801045483552, 1073809461280, 518718754848, 243245127712, 519255627808, 664682140200, 450271938096, 104434373680, 243513563184, 519524063280, 242412821560]
  | _ => []

-- An extension is the old graph followed by the extra vertex, of tag p.
private def extensionBit (k m p i j : ℕ) : Bool :=
  if i = k then (if j = k then false else p.testBit j)
  else if j = k then p.testBit i else m.testBit (i*7+j)

private def newNumber (k c : ℕ) (i : Fin (k+1)) : Fin (k+1) :=
  Fin.ofNat (k+1) (((c-64) >>> (3*i.val)) % 8)

-- Below 64 record an edge in the tag. Otherwise pack a destination and
-- the local-to-canonical permutation into one integer using three-bit digits.
private def validStep (k m p c : ℕ) : Prop :=
  if c < 64 then
    c%8 < k ∧ c/8 < k ∧ p.testBit (c%8) = true ∧ p.testBit (c/8) = true ∧
      m.testBit ((c%8)*7+c/8) = true
  else
    match (cats (k+1))[(c-64) >>> (3*(k+1))]? with
    | none => False
    | some b =>
      ∀ i j : Fin (k+1),
        (newNumber k c i = newNumber k c j → i = j) ∧
        extensionBit k m p i.val j.val =
          b.testBit ((newNumber k c i).val*7+(newNumber k c j).val)

private instance (k m p c : ℕ) : Decidable (validStep k m p c) := by
  unfold validStep
  by_cases h : c < 64
  · rw [if_pos h]
    infer_instance
  · rw [if_neg h]
    split <;> infer_instance

private def localRow (k m : ℕ) (cs : List ℕ) : Prop :=
  ∀ p : Fin (2^k), validStep k m p.val (cs[p.val]?.getD 0)

private instance (k m : ℕ) (cs : List ℕ) : Decidable (localRow k m cs) := by
  unfold localRow
  infer_instance


section
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl0_0 : localRow 0 0 [64] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem rows0 (m : ℕ) (hm : m ∈ cats 0) : ∃ cs, localRow 0 m cs := by
  simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact ⟨_, cl0_0⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl1_0 : localRow 1 0 [72,136] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem rows1 (m : ℕ) (hm : m ∈ cats 1) : ∃ cs, localRow 1 m cs := by
  simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact ⟨_, cl1_0⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl2_0 : localRow 2 0 [200,705,712,1224] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl2_1 : localRow 2 130 [593,1154,1168,1] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem rows2 (m : ℕ) (hm : m ∈ cats 2) : ∃ cs, localRow 2 m cs := by
  simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨_, cl2_0⟩
  · exact ⟨_, cl2_1⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl3_0 : localRow 3 0 [1736,5762,5776,9809,5832,9921,9928,22216] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl3_1 : localRow 3 33280 [4880,14024,9368,18064,9480,18120,10,10] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl3_2 : localRow 3 49668 [8465,17154,17168,26312,21768,2,10,2] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem rows3 (m : ℕ) (hm : m ∈ cats 3) : ∃ cs, localRow 3 m cs := by
  simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨_, cl3_0⟩
  · exact ⟨_, cl3_1⟩
  · exact ⟨_, cl3_2⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl4_0 : localRow 4 0 [18120,50307,50328,82522,50440,82690,82704,180497,50888,83586,83600,181841,83656,181953,181960,345800] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl4_1 : localRow 4 8519680 [43272,116417,116424,280264,79176,148737,148744,312584,80072,149185,149192,313032,19,19,19,19] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl4_2 : localRow 4 12715008 [71952,276610,141464,247440,141576,247496,214728,378568,178376,309378,11,11,19,19,11,11] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl4_3 : localRow 4 2130440 [100625,266516,267874,238179,268098,238403,10,10,268560,3,239768,3,239880,3,10,10] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl4_4 : localRow 4 10650120 [133393,234819,235736,411336,300866,369475,10,10,301328,3,370840,3,19,3,10,10] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl4_5 : localRow 4 14812168 [166161,305283,305304,374865,305416,374977,374984,444104,342216,3,11,3,19,3,11,3] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl4_6 : localRow 4 6342156 [198929,361628,361635,434787,362321,2,10,2,362769,3,11,3,436488,2,10,2] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem rows4 (m : ℕ) (hm : m ∈ cats 4) : ∃ cs, localRow 4 m cs := by
  simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, cl4_0⟩
  · exact ⟨_, cl4_1⟩
  · exact ⟨_, cl4_2⟩
  · exact ⟨_, cl4_3⟩
  · exact ⟨_, cl4_4⟩
  · exact ⟨_, cl4_5⟩
  · exact ⟨_, cl4_6⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_0 : localRow 5 0 [181960,439428,439456,696931,439624,697155,697176,1479002,440520,698499,698520,1480794,698632,1480962,1480976,2787601,444104,705667,705688,1491546,705800,1491714,1491728,2801937,706248,1492610,1492624,2803281,1492680,2803393,2803400,7521992] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_1 : localRow 5 2181038080 [383176,968322,968336,2278993,968392,2279105,2279112,6997704,670408,1226882,1226896,2537553,1226952,2537665,2537672,7256264,677576,1230466,1230480,2541137,1230536,2541249,2541256,7259848,28,28,28,28,28,28,28,28] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_2 : localRow 5 3255042048 [612616,2249859,2249880,6211272,1168712,2016513,2016520,6735112,1169608,2016961,2016968,6735560,1754824,3065537,3065544,7784136,1464008,2512003,2512024,6473416,20,20,20,20,28,28,28,28,20,20,20,20] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_3 : localRow 5 545392640 [842000,4376264,2169128,4626144,2179992,4633424,1942432,4891480,2181784,4634768,1944224,4892824,19,19,19,19,2185480,4638408,12,12,1955144,4900104,12,12,1956040,4900552,12,12,19,19,19,19] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_4 : localRow 5 2726430720 [1104144,4577410,1915552,5159056,1922888,5162696,3327688,8046280,2443928,4864593,2992800,5421200,19,19,19,19,2447624,4871873,12,12,3003720,5424840,12,12,28,28,12,12,19,19,19,19] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_5 : localRow 5 3791915008 [1366288,6968451,2479264,6705754,2479432,6705922,3035920,5686032,2480328,6706818,3036816,5686928,3036872,5686984,3589832,8308424,2774728,7230595,12,12,20,20,12,12,28,28,12,12,20,20,12,12] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_6 : localRow 5 1623591936 [1628432,3725584,2930024,4072232,2930080,4072344,3515296,5940056,2935568,4078280,11,11,19,19,11,11,2939152,4085448,12,12,20,20,12,12,3528904,5949128,11,11,19,19,11,11] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_7 : localRow 5 1355154448 [1857809,5028548,5035744,9094856,4736913,4004227,4015000,8566088,6605570,7948931,11,11,19,19,11,11,6609168,4,7952536,4,20,4,20,4,5626056,4,11,11,19,19,11,11] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_8 : localRow 5 813828112 [2119953,4511428,4511456,3850842,6149448,5100354,5100368,4108625,6150344,5101698,5101712,4110417,19,19,19,19,6904072,4,12,4,6673736,4,12,4,6674632,4,12,4,19,19,19,19] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_9 : localRow 5 2994866192 [2382097,4806787,4806808,4053073,6641480,8017153,8017160,9357000,6412488,5363842,5363856,5913169,19,19,19,19,7166216,4,12,4,7722312,4,12,4,28,4,12,4,19,19,19,19] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_10 : localRow 5 4060350480 [2644241,7197828,7197856,7754330,7198024,7754498,7754512,8278289,7198920,7755394,7755408,8279633,7755464,8279745,8279752,9619144,7493320,4,12,4,20,4,12,4,28,4,12,4,20,4,12,4] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_11 : localRow 5 1892027408 [2906385,3954380,5297888,8508576,5298000,8508744,5854040,8831760,5560592,9296002,11,11,19,19,11,11,7657744,4,12,4,20,4,12,4,8247496,4,11,11,19,19,11,11] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_12 : localRow 5 815958552 [3168529,7873373,7874731,9209580,7882123,9220500,10,10,7883481,3,9222754,3,19,3,10,10,7887121,4,12,4,9230146,4,10,10,9230608,3,12,3,19,3,10,10] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem cl5_13 : localRow 5 1894124568 [3430673,5785293,5785321,8706138,5785489,8706306,8706320,9881288,8145681,3,11,3,19,3,11,3,8149265,4,12,4,20,4,12,4,9558216,3,11,3,19,3,11,3] := by decide
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem rows5 (m : ℕ) (hm : m ∈ cats 5) : ∃ cs, localRow 5 m cs := by
  simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, cl5_0⟩
  · exact ⟨_, cl5_1⟩
  · exact ⟨_, cl5_2⟩
  · exact ⟨_, cl5_3⟩
  · exact ⟨_, cl5_4⟩
  · exact ⟨_, cl5_5⟩
  · exact ⟨_, cl5_6⟩
  · exact ⟨_, cl5_7⟩
  · exact ⟨_, cl5_8⟩
  · exact ⟨_, cl5_9⟩
  · exact ⟨_, cl5_10⟩
  · exact ⟨_, cl5_11⟩
  · exact ⟨_, cl5_12⟩
  · exact ⟨_, cl5_13⟩

end

private theorem smallRows (k m : ℕ) (hk : k ≤ 5) (hm : m ∈ cats k) :
    ∃ cs, localRow k m cs := by
  interval_cases k
  · exact rows0 m hm
  · exact rows1 m hm
  · exact rows2 m hm
  · exact rows3 m hm
  · exact rows4 m hm
  · exact rows5 m hm

private theorem neighborCode {k : ℕ} (p : Fin k → Bool) :
    ∃ n : Fin (2^k), ∀ i : Fin k, n.val.testBit i.val = p i := by
  induction k with
  | zero =>
    exact ⟨⟨0, by decide⟩, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨n, he⟩ := ih (fun i => p i.succ)
    let a := 2*n.val + (p 0).toNat
    have hb : (p 0).toNat ≤ 1 := by cases p 0 <;> decide
    have ha : a < 2^(k+1) := by
      unfold a
      rw [pow_succ]
      omega
    refine ⟨⟨a, ha⟩, ?_⟩
    intro i
    induction i using Fin.cases with
    | zero =>
      change a.testBit 0 = p 0
      rw [Nat.testBit_zero]
      unfold a
      cases p 0 <;> simp
    | succ i =>
      change a.testBit i.val.succ = p i.succ
      rw [Nat.testBit_succ, show a/2 = n.val by unfold a; omega]
      exact he i

private theorem checkExtension {k m p c : ℕ} (h : validStep k m p c)
    (hi : ∀ i j : Fin k, p.testBit i.val = true → p.testBit j.val = true →
        m.testBit (i.val*7+j.val) = true → False) :
    ∃ b ∈ cats (k+1), ∃ e : Fin (k+1) ≃ Fin (k+1), ∀ i j,
      extensionBit k m p i.val j.val = b.testBit ((e i).val*7+(e j).val) := by
  unfold validStep at h
  split at h
  · obtain ⟨h₁,h₂,u,v,w⟩ := h
    exact (hi ⟨_, h₁⟩ ⟨_, h₂⟩ u v w).elim
  · split at h
    · contradiction
    · next b he =>
      have inj : Function.Injective (newNumber k c) := fun i j => (h i j).1
      exact ⟨b, List.mem_of_getElem? he, Equiv.ofBijective _ inj.bijective_of_finite,
        fun i j => (h i j).2⟩

theorem classify {k : ℕ} (hk : k ≤ 6) (G : SimpleGraph (Fin k)) (hg : G.CliqueFree 3) :
    ∃ m ∈ cats k, ∃ e : Fin k ≃ Fin k, ∀ i j,
      G.Adj (e i) (e j) ↔ m.testBit (i.val * 7 + j.val) = true := by
  classical
  induction k with
  | zero => exact ⟨0, by simp [cats], Equiv.refl _, fun i => Fin.elim0 i⟩
  | succ k ih =>
    let H := G.comap (Fin.castSuccEmb : Fin k ↪ Fin (k+1))
    have ht : H.CliqueFree 3 :=
      SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap Fin.castSuccEmb G).isContained hg
    obtain ⟨m, hm, e, he⟩ := ih (by omega) H ht
    obtain ⟨cs, hc⟩ := smallRows k m (by omega) hm
    obtain ⟨p, hp⟩ := neighborCode fun i : Fin k => decide (G.Adj (Fin.last k) (e i).castSucc)
    have tag (i : Fin k) : G.Adj (Fin.last k) (e i).castSucc ↔ p.val.testBit i.val = true := by
      rw [hp, decide_eq_true_eq]
    have old (i j : Fin k) :
        G.Adj (e i).castSucc (e j).castSucc ↔ m.testBit (i.val*7+j.val) = true := he i j
    obtain ⟨b, hb, d, hd⟩ := checkExtension (hc p) (by
      intro i j hi hj ha
      have had := (old i j).mpr ha
      exact G.isIndepSet_neighborSet_of_triangleFree hg (Fin.last k)
        ((tag i).mpr hi) ((tag j).mpr hj) had.ne had)
    let w : Fin (k+1) → Fin (k+1) :=
      Fin.lastCases (Fin.last k) (fun i => (e i).castSucc)
    have inj : Function.Injective w := by
      intro i j
      have hlast (a : Fin k) : Fin.last k ≠ a.castSucc := by
        intro h
        exact a.isLt.ne (congrArg Fin.val h.symm)
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [w, hlast]
    let W := Equiv.ofBijective w inj.bijective_of_finite
    have whole (i j : Fin (k+1)) :
        G.Adj (W i) (W j) ↔ extensionBit k m p i.val j.val = true := by
      change G.Adj (w i) (w j) ↔ _
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => simp [w,extensionBit]
        | cast j => simpa [w,extensionBit,j.isLt.ne] using tag j
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa [w,extensionBit,i.isLt.ne] using ((G.adj_comm _ _).trans (tag i))
        | cast j => simpa [w,extensionBit,i.isLt.ne,j.isLt.ne] using old i j
    refine ⟨b, hb, d.symm.trans W, ?_⟩
    intro i j
    change G.Adj (W (d.symm i)) (W (d.symm j)) ↔ _
    rw [whole, hd, d.apply_symm_apply, d.apply_symm_apply]

end Compact

/-- Filtering a strictly ordered list by the image keeps exactly one occurrence
of each label. Reading the filtered list therefore permutes the labels. -/
theorem Compact.sortedTags {d : ℕ} (r : Fin d → ℕ) (h : Function.Injective r)
    (L : List ℕ) (hL : L.Pairwise (· < ·)) (hm : ∀ i, r i ∈ L) :
    ∃ a ∈ L.sublistsLen d, ∃ e : Fin d ≃ Fin d, ∀ i : Fin d, a.getD i.val 0 = r (e i) := by
  classical
  let S := Finset.univ.image r
  let a := L.filter (fun x => decide (x ∈ S))
  have nd : a.Nodup := hL.nodup.filter _
  have ha : a.toFinset = S := by
    ext x
    simp only [a, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right, fun hx => ⟨?_, hx⟩⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hm i
  have hl : a.length = d := by
    rw [← List.toFinset_card_of_nodup nd, ha, Finset.card_image_of_injective _ h,
      Finset.card_univ, Fintype.card_fin]
  let idx (i : Fin d) : Fin a.length := ⟨i.val, hl.symm ▸ i.isLt⟩
  have lookup (i : Fin d) : ∃ j : Fin d, a.get (idx i) = r j := by
    have hx : a.get (idx i) ∈ S := by
      rw [← ha, List.mem_toFinset]
      exact a.get_mem _
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx
    exact ⟨j, hj.symm⟩
  choose p hp using lookup
  have inj : Function.Injective p := by
    intro i j he
    have eq : a.get (idx i) = a.get (idx j) := by rw [hp, hp, he]
    have hv := congrArg Fin.val (nd.get_inj_iff.mp eq)
    exact Fin.ext hv
  refine ⟨a, List.mem_sublistsLen.mpr ⟨List.filter_sublist, hl⟩,
    Equiv.ofBijective p inj.bijective_of_finite, fun i => ?_⟩
  exact (List.getD_eq_get a 0 (idx i)).trans (hp i)

open Finset SimpleGraph
open scoped Classical
namespace Compact

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.lean
-- The argument for packed_maximal_common by @kumagi applies in these orders as well.
/-- Diameter two follows from maximality. -/
theorem common {d : ℕ} (Q : SimpleGraph (Fin (d+1)))
    (hm : Maximal (fun D : SimpleGraph (Fin (d+1)) => D.CliqueFree 3) Q)
    {v u : Fin (d+1)} (hne : v ≠ u) (hn : ¬ Q.Adj v u) :
    ∃ z, Q.Adj v z ∧ Q.Adj u z := by
  obtain ⟨s, hv, hu, hvf, huf⟩ := Q.exists_of_maximal_cliqueFree_not_adj (n := 2) hm hne hn
  have hs := hvf.card_eq
  rw [card_insert_of_notMem hv] at hs
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < s.card by omega)
  have link (x : Fin (d+1)) (hx : x ∉ s) (h : Q.IsNClique 2 (insert x s)) : Q.Adj x z :=
    h.isClique (mem_insert_self _ _) (mem_insert_of_mem hz) (ne_of_mem_of_not_mem hz hx).symm
  exact ⟨z, link v hv hvf, link u hu huf⟩

private theorem bound {d : ℕ} (hs : d = 9 ∨ d = 10) (Q : SimpleGraph (Fin (d+1)))
    (hm : Maximal (fun D : SimpleGraph (Fin (d+1)) => D.CliqueFree 3) Q)
    (v : Fin (d+1)) (hmax : ∀ i, (Q.neighborFinset i).card ≤ (Q.neighborFinset v).card) :
    d - (Q.neighborFinset v).card ≤ 6 := by
  by_contra! h
  let N := Q.neighborFinset v
  let T := fun i => (Q.neighborFinset i).erase v
  have hN : N.card ≤ d - 7 := by change 6 < d - N.card at h; omega
  have hT : (N.biUnion T).card ≤ N.card * (d - 8) := by
    apply card_biUnion_le_card_mul
    intro i hi
    have hv : v ∈ Q.neighborFinset i :=
      (Q.mem_neighborFinset i v).mpr ((Q.mem_neighborFinset v i).mp hi).symm
    dsimp only [T]
    rw [card_erase_of_mem hv]
    have : (Q.neighborFinset i).card ≤ N.card := hmax i
    omega
  have hcover : (univ : Finset (Fin (d+1))) ⊆ insert v (N ∪ N.biUnion T) := by
    intro u _
    by_cases hu : u = v
    · exact mem_insert.mpr (Or.inl hu)
    by_cases hadj : Q.Adj v u
    · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl ((Q.mem_neighborFinset v u).mpr hadj))))
    obtain ⟨z, hz, he⟩ := common Q hm (Ne.symm hu) hadj
    have ht : u ∈ T z := mem_erase.mpr ⟨hu, (Q.mem_neighborFinset z u).mpr he.symm⟩
    exact mem_insert.mpr (Or.inr (mem_union.mpr
      (Or.inr (mem_biUnion.mpr ⟨z, (Q.mem_neighborFinset v z).mpr hz, ht⟩))))
  have hcount := card_le_card hcover
  rw [card_univ, Fintype.card_fin] at hcount
  have hadd := card_insert_le v (N ∪ N.biUnion T)
  have htot := card_union_le N (N.biUnion T)
  rcases hs with rfl | rfl <;> omega

/-- Order the quotient with a maximum-degree vertex last and its neighbors just before it. -/
theorem ordered {d : ℕ} (hs : d = 9 ∨ d = 10) (Q : SimpleGraph (Fin (d+1)))
    (hm : Maximal (fun D : SimpleGraph (Fin (d+1)) => D.CliqueFree 3) Q) :
    ∃ k : ℕ, k ≤ 6 ∧ ∃ e : Fin (d+1) ≃ Fin (d+1),
      (∀ i : Fin (d+1), Q.Adj (e (Fin.last d)) (e i) ↔ k ≤ i.val ∧ i.val < d) ∧
      ∀ i, (Q.neighborFinset i).card ≤ d-k := by
  obtain ⟨v, _, hv⟩ := exists_max_image univ (fun i => (Q.neighborFinset i).card) univ_nonempty
  let N := Q.neighborFinset v
  have hmax (i : Fin (d+1)) : (Q.neighborFinset i).card ≤ N.card := hv i (mem_univ _)
  have hb : d - N.card ≤ 6 := bound hs Q hm v hmax
  have hvN : v ∉ N := Q.notMem_neighborFinset_self v
  have h11 : N.card ≤ d := by
    have h12 := card_le_univ (insert v N)
    rw [card_insert_of_notMem hvN, Fintype.card_fin] at h12
    omega
  let k := d - N.card
  have hk : k ≤ 6 := by omega
  let a (i : Fin (d+1)) : Fin 3 := if i = Fin.last d then 2 else if k ≤ i.val then 1 else 0
  let b (x : Fin (d+1)) : Fin 3 := if x = v then 2 else if x ∈ N then 1 else 0
  have acount (j : Fin 3) :
      ((univ : Finset (Fin (d+1))).filter (fun i => a i = j)).card =
      (if j = 0 then k else if j = 1 then d-k else 1) := by
    have count (r : ℕ) (hr : r ≤ 6) (j : Fin 3) :
        ((univ : Finset (Fin (d+1))).filter (fun i =>
          (if i = Fin.last d then (2 : Fin 3) else if r ≤ i.val then 1 else 0) = j)).card =
          (if j = 0 then r else if j = 1 then d-r else 1) := by
      rcases hs with rfl | rfl <;> interval_cases r <;> fin_cases j <;> decide
    exact count k hk j
  have bc (j : Fin 3) : ((univ : Finset (Fin (d+1))).filter (fun x => b x = j)).card =
      (if j = 0 then k else if j = 1 then d-k else 1) := by
    fin_cases j
    · have h : univ.filter (fun x => b x = 0) = univ \ (insert v N) := by
        ext x
        by_cases hx : x = v <;> by_cases hn : x ∈ N <;> simp [b, hx, hn, hvN]
      change (univ.filter (fun x => b x = 0)).card = k
      rw [h, card_sdiff_of_subset (subset_univ _), card_insert_of_notMem hvN,
        card_univ, Fintype.card_fin]
      omega
    · have h : univ.filter (fun x => b x = 1) = N := by
        ext x
        by_cases hx : x = v <;> by_cases hn : x ∈ N <;> simp [b, hx, hn, hvN]
      change (univ.filter (fun x => b x = 1)).card = d-k
      rw [h]
      omega
    · have h : univ.filter (fun x => b x = 2) = {v} := by
        ext x
        by_cases hx : x = v <;> by_cases hn : x ∈ N <;> simp [b, hx, hn, hvN]
      change (univ.filter (fun x => b x = 2)).card = 1
      rw [h, card_singleton]
  let E (j : Fin 3) : {i // a i = j} ≃ {x // b x = j} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype, acount, bc])
  let e := Equiv.ofFiberEquiv E
  have he (i : Fin (d+1)) : b (e i) = a i := Equiv.ofFiberEquiv_map E i
  have ep : e (Fin.last d) = v := by
    have h := he (Fin.last d)
    by_contra hn
    by_cases hN : e (Fin.last d) ∈ N <;> simp [b, a, hn, hN] at h
  refine ⟨k, hk, e, ?_, fun i => (hmax i).trans (by omega)⟩
  intro i
  rw [ep, ← Q.mem_neighborFinset]
  change e i ∈ N ↔ _
  by_cases hu : i = Fin.last d
  · subst i
    simp [ep, hvN]
  have hne : e i ≠ v := fun h => hu (e.injective (h.trans ep.symm))
  have hlt : i.val < d := by
    have hneval : i.val ≠ d := fun he => hu (Fin.ext he)
    omega
  have h := he i
  by_cases hN : e i ∈ N <;> by_cases hki : k ≤ i.val <;>
    simp [a, b, hu, hne, hN, hki, hlt] at *


/-- Each neighbour of the centre gives a maximal independent set on the outside. -/
def options (k m : ℕ) : List ℕ :=
  (List.range (2^k)).filter fun r => (List.range k).all fun i =>
    r.testBit i == !((List.range k).any fun j => r.testBit j && m.testBit (i*7+j))

/-- Outside vertices, neighbours in order of their masks, then the centre. -/
def matrix {D : ℕ} (k m : ℕ) (a : List ℕ) (i j : Fin (D+1)) : Bool :=
  if i.val = D then decide (k ≤ j.val ∧ j.val < D)
  else if j.val = D then decide (k ≤ i.val ∧ i.val < D)
  else if i.val < k then
    if j.val < k then m.testBit (i.val * 7 + j.val)
    else (a.getD (j.val - k) 0).testBit i.val
  else if j.val < k then (a.getD (i.val - k) 0).testBit j.val else false

def lab {D : ℕ} (c : ℕ) (i : Fin (D+1)) : Fin (D+1) :=
  Fin.ofNat (D+1) ((c >>> (4 * i.val)) % 16)

/-- Each cell either exceeds the degree bound, lacks a common neighbour,
has twins, or comes with an explicit isomorphism to a listed core. -/
def cell (D : ℕ) (cores : List ℕ) (k m : ℕ) (a : List ℕ) (c : ℕ) : Bool :=
  let G := matrix (D := D) k m a
  if c < 12 then
    decide (D-k < ((univ : Finset (Fin (D+1))).filter fun j => G (Fin.ofNat (D+1) c) j = true).card)
  else if c < 156 then
    let i := Fin.ofNat (D+1) ((c-12)/(D+1))
    let j := Fin.ofNat (D+1) (c-12)
    decide (i ≠ j ∧ G i j = false ∧ ∀ x, ¬(G i x = true ∧ G j x = true))
  else if c < 300 then
    let i := Fin.ofNat (D+1) ((c-156)/(D+1))
    let j := Fin.ofNat (D+1) (c-156)
    decide (i ≠ j ∧ ∀ x, G i x = G j x)
  else
    let p := lab (D := D) (c-300)
    let b := cores.getD ((c-300) >>> 48) 0
    decide (b ∈ cores ∧ (∀ i j, p i = p j → i = j) ∧
      ∀ i j, G (p i) (p j) = b.testBit (i.val * (D+1) + j.val))

def row (D : ℕ) (cores : List ℕ) (k m : ℕ) : List (List ℕ) → List ℕ → Bool
  | [], [] => true
  | a :: as, c :: cs => cell D cores k m a c && row D cores k m as cs
  | _, _ => false

def cores10 : List ℕ := [13642842546401237675740316544, 28524695824947432552691204992]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x0x0 : row 9 cores10 0 0 ((options 0 0).sublistsLen 9) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x1x0 : row 9 cores10 1 0 ((options 1 0).sublistsLen 8) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x2x0 : row 9 cores10 2 0 ((options 2 0).sublistsLen 7) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x2x1 : row 9 cores10 2 130 ((options 2 130).sublistsLen 7) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x3x0 : row 9 cores10 3 0 ((options 3 0).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x3x1 : row 9 cores10 3 33280 ((options 3 33280).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x3x2 : row 9 cores10 3 49668 ((options 3 49668).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x4x0 : row 9 cores10 4 0 ((options 4 0).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x4x1 : row 9 cores10 4 8519680 ((options 4 8519680).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x4x2 : row 9 cores10 4 12715008 ((options 4 12715008).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x4x3 : row 9 cores10 4 2130440 ((options 4 2130440).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x4x4 : row 9 cores10 4 10650120 ((options 4 10650120).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x4x5 : row 9 cores10 4 14812168 ((options 4 14812168).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x4x6 : row 9 cores10 4 6342156 ((options 4 6342156).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x5x0 : row 9 cores10 5 0 ((options 5 0).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x5x1 : row 9 cores10 5 2181038080 ((options 5 2181038080).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x5x2 : row 9 cores10 5 3255042048 ((options 5 3255042048).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x5x3 : row 9 cores10 5 545392640 ((options 5 545392640).sublistsLen 4) [165] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x5x4 : row 9 cores10 5 2726430720 ((options 5 2726430720).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x5x5 : row 9 cores10 5 3791915008 ((options 5 3791915008).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x5x6 : row 9 cores10 5 1623591936 ((options 5 1623591936).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x5x7 : row 9 cores10 5 1355154448 ((options 5 1355154448).sublistsLen 4) [281764239446446] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x5x8 : row 9 cores10 5 813828112 ((options 5 813828112).sublistsLen 4) [157] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x5x9 : row 9 cores10 5 2994866192 ((options 5 2994866192).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x5x10 : row 9 cores10 5 4060350480 ((options 5 4060350480).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x5x11 : row 9 cores10 5 1892027408 ((options 5 1892027408).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x5x12 : row 9 cores10 5 815958552 ((options 5 815958552).sublistsLen 4) [281789102838451,281720132752306,281651145954466,281582409770401,281513942021521] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x5x13 : row 9 cores10 5 1894124568 ((options 5 1894124568).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x0 : row 9 cores10 6 0 ((options 6 0).sublistsLen 3) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x1 : row 9 cores10 6 558345748480 ((options 6 558345748480).sublistsLen 3) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x2 : row 9 cores10 6 833290764288 ((options 6 833290764288).sublistsLen 3) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x3 : row 9 cores10 6 139620515840 ((options 6 139620515840).sublistsLen 3) [6,6,6,6] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x4 : row 9 cores10 6 697966264320 ((options 6 697966264320).sublistsLen 3) [6] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x5 : row 9 cores10 6 970730242048 ((options 6 970730242048).sublistsLen 3) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x6 : row 9 cores10 6 415639535616 ((options 6 415639535616).sublistsLen 3) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x7 : row 9 cores10 6 346919538688 ((options 6 346919538688).sublistsLen 3) [4,5,4,6] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x8 : row 9 cores10 6 208339996672 ((options 6 208339996672).sublistsLen 3) [5,5,6,6] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x9 : row 9 cores10 6 766685745152 ((options 6 766685745152).sublistsLen 3) [5] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x10 : row 9 cores10 6 1039449722880 ((options 6 1039449722880).sublistsLen 3) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x11 : row 9 cores10 6 484359016448 ((options 6 484359016448).sublistsLen 3) [4] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x12 : row 9 cores10 6 208885389312 ((options 6 208885389312).sublistsLen 3) [4,3,4,3,5,2,2,1,1,1] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x13 : row 9 cores10 6 484895889408 ((options 6 484895889408).sublistsLen 3) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x14 : row 9 cores10 6 415639535746 ((options 6 415639535746).sublistsLen 3) [4,4,2,2] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x15 : row 9 cores10 6 764785857552 ((options 6 764785857552).sublistsLen 3) [3,3,1,1] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x16 : row 9 cores10 6 34905131040 ((options 6 34905131040).sublistsLen 3) [5,5,5,5,4,3,6,6,6,6,4,6,6,6,2,6,4,4,6,6,6,3,6,6,6,1,3,6,3,6,6,6,6,6,0,6,6,6,6,2,1,6,6,6,6,6,2,6,2,0,6,6,1,1,0,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x17 : row 9 cores10 6 593250879520 ((options 6 593250879520).sublistsLen 3) [5,5,4,4,1,3,6,6,6,0,1,6,6,6,2,0,1,1,0,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x18 : row 9 cores10 6 868195895328 ((options 6 868195895328).sublistsLen 3) [4,3,5,0,5,2,0,1,0,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x19 : row 9 cores10 6 174525646880 ((options 6 174525646880).sublistsLen 3) [4,3,4,3,5,2,2,6,1,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x20 : row 9 cores10 6 732871395360 ((options 6 732871395360).sublistsLen 3) [3,2,1,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x21 : row 9 cores10 6 450536146976 ((options 6 450536146976).sublistsLen 3) [4,4,4,4] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x22 : row 9 cores10 6 869274094624 ((options 6 869274094624).sublistsLen 3) [1] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x23 : row 9 cores10 6 106334261280 ((options 6 106334261280).sublistsLen 3) [4,5,4,6] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x24 : row 9 cores10 6 664680009760 ((options 6 664680009760).sublistsLen 3) [4] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x25 : row 9 cores10 6 381279277088 ((options 6 381279277088).sublistsLen 3) [4,5,4,5] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x26 : row 9 cores10 6 242699735072 ((options 6 242699735072).sublistsLen 3) [5,5,5,5] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x27 : row 9 cores10 6 801045483552 ((options 6 801045483552).sublistsLen 3) [5] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x28 : row 9 cores10 6 1073809461280 ((options 6 1073809461280).sublistsLen 3) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x29 : row 9 cores10 6 518718754848 ((options 6 518718754848).sublistsLen 3) [4] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x30 : row 9 cores10 6 243245127712 ((options 6 243245127712).sublistsLen 3) [4,3,4,3,5,2,2,1,1,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x31 : row 9 cores10 6 519255627808 ((options 6 519255627808).sublistsLen 3) [4] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x32 : row 9 cores10 6 664682140200 ((options 6 664682140200).sublistsLen 3) [1,0,2,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x33 : row 9 cores10 6 450271938096 ((options 6 450271938096).sublistsLen 3) [0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x34 : row 9 cores10 6 104434373680 ((options 6 104434373680).sublistsLen 3) [4,3,3,362448126780,2,1,1,0,0,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x35 : row 9 cores10 6 243513563184 ((options 6 243513563184).sublistsLen 3) [4,3,4,3,4,2,2,0,0,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x36 : row 9 cores10 6 519524063280 ((options 6 519524063280).sublistsLen 3) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row10x6x37 : row 9 cores10 6 242412821560 ((options 6 242412821560).sublistsLen 3) [] = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem rows10 (k : ℕ) (hk : k ≤ 6) (m : ℕ) (hm : m ∈ cats k) :
    ∃ cs, row 9 cores10 k m ((options k m).sublistsLen (9-k)) cs = true := by
  interval_cases k
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    · exact ⟨_, row10x0x0⟩
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    · exact ⟨_, row10x1x0⟩
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨_, row10x2x0⟩
    · exact ⟨_, row10x2x1⟩
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨_, row10x3x0⟩
    · exact ⟨_, row10x3x1⟩
    · exact ⟨_, row10x3x2⟩
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, row10x4x0⟩
    · exact ⟨_, row10x4x1⟩
    · exact ⟨_, row10x4x2⟩
    · exact ⟨_, row10x4x3⟩
    · exact ⟨_, row10x4x4⟩
    · exact ⟨_, row10x4x5⟩
    · exact ⟨_, row10x4x6⟩
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, row10x5x0⟩
    · exact ⟨_, row10x5x1⟩
    · exact ⟨_, row10x5x2⟩
    · exact ⟨_, row10x5x3⟩
    · exact ⟨_, row10x5x4⟩
    · exact ⟨_, row10x5x5⟩
    · exact ⟨_, row10x5x6⟩
    · exact ⟨_, row10x5x7⟩
    · exact ⟨_, row10x5x8⟩
    · exact ⟨_, row10x5x9⟩
    · exact ⟨_, row10x5x10⟩
    · exact ⟨_, row10x5x11⟩
    · exact ⟨_, row10x5x12⟩
    · exact ⟨_, row10x5x13⟩
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, row10x6x0⟩
    · exact ⟨_, row10x6x1⟩
    · exact ⟨_, row10x6x2⟩
    · exact ⟨_, row10x6x3⟩
    · exact ⟨_, row10x6x4⟩
    · exact ⟨_, row10x6x5⟩
    · exact ⟨_, row10x6x6⟩
    · exact ⟨_, row10x6x7⟩
    · exact ⟨_, row10x6x8⟩
    · exact ⟨_, row10x6x9⟩
    · exact ⟨_, row10x6x10⟩
    · exact ⟨_, row10x6x11⟩
    · exact ⟨_, row10x6x12⟩
    · exact ⟨_, row10x6x13⟩
    · exact ⟨_, row10x6x14⟩
    · exact ⟨_, row10x6x15⟩
    · exact ⟨_, row10x6x16⟩
    · exact ⟨_, row10x6x17⟩
    · exact ⟨_, row10x6x18⟩
    · exact ⟨_, row10x6x19⟩
    · exact ⟨_, row10x6x20⟩
    · exact ⟨_, row10x6x21⟩
    · exact ⟨_, row10x6x22⟩
    · exact ⟨_, row10x6x23⟩
    · exact ⟨_, row10x6x24⟩
    · exact ⟨_, row10x6x25⟩
    · exact ⟨_, row10x6x26⟩
    · exact ⟨_, row10x6x27⟩
    · exact ⟨_, row10x6x28⟩
    · exact ⟨_, row10x6x29⟩
    · exact ⟨_, row10x6x30⟩
    · exact ⟨_, row10x6x31⟩
    · exact ⟨_, row10x6x32⟩
    · exact ⟨_, row10x6x33⟩
    · exact ⟨_, row10x6x34⟩
    · exact ⟨_, row10x6x35⟩
    · exact ⟨_, row10x6x36⟩
    · exact ⟨_, row10x6x37⟩
def cores11 : List ℕ := [19485704522121043444085448349714304, 19525040715033025642110652181251840, 40303100473299750016400483134211840, 97409472833784291732803921927243296]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x0x0 : row 10 cores11 0 0 ((options 0 0).sublistsLen 10) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x1x0 : row 10 cores11 1 0 ((options 1 0).sublistsLen 9) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x2x0 : row 10 cores11 2 0 ((options 2 0).sublistsLen 8) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x2x1 : row 10 cores11 2 130 ((options 2 130).sublistsLen 8) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x3x0 : row 10 cores11 3 0 ((options 3 0).sublistsLen 7) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x3x1 : row 10 cores11 3 33280 ((options 3 33280).sublistsLen 7) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x3x2 : row 10 cores11 3 49668 ((options 3 49668).sublistsLen 7) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x4x0 : row 10 cores11 4 0 ((options 4 0).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x4x1 : row 10 cores11 4 8519680 ((options 4 8519680).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x4x2 : row 10 cores11 4 12715008 ((options 4 12715008).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x4x3 : row 10 cores11 4 2130440 ((options 4 2130440).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x4x4 : row 10 cores11 4 10650120 ((options 4 10650120).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x4x5 : row 10 cores11 4 14812168 ((options 4 14812168).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x4x6 : row 10 cores11 4 6342156 ((options 4 6342156).sublistsLen 6) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x5x0 : row 10 cores11 5 0 ((options 5 0).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x5x1 : row 10 cores11 5 2181038080 ((options 5 2181038080).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x5x2 : row 10 cores11 5 3255042048 ((options 5 3255042048).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x5x3 : row 10 cores11 5 545392640 ((options 5 545392640).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x5x4 : row 10 cores11 5 2726430720 ((options 5 2726430720).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x5x5 : row 10 cores11 5 3791915008 ((options 5 3791915008).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x5x6 : row 10 cores11 5 1623591936 ((options 5 1623591936).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x5x7 : row 10 cores11 5 1355154448 ((options 5 1355154448).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x5x8 : row 10 cores11 5 813828112 ((options 5 813828112).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x5x9 : row 10 cores11 5 2994866192 ((options 5 2994866192).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x5x10 : row 10 cores11 5 4060350480 ((options 5 4060350480).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x5x11 : row 10 cores11 5 1892027408 ((options 5 1892027408).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x5x12 : row 10 cores11 5 815958552 ((options 5 815958552).sublistsLen 5) [573949956688017] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x5x13 : row 10 cores11 5 1894124568 ((options 5 1894124568).sublistsLen 5) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x0 : row 10 cores11 6 0 ((options 6 0).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x1 : row 10 cores11 6 558345748480 ((options 6 558345748480).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x2 : row 10 cores11 6 833290764288 ((options 6 833290764288).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x3 : row 10 cores11 6 139620515840 ((options 6 139620515840).sublistsLen 4) [6] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x4 : row 10 cores11 6 697966264320 ((options 6 697966264320).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x5 : row 10 cores11 6 970730242048 ((options 6 970730242048).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x6 : row 10 cores11 6 415639535616 ((options 6 415639535616).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x7 : row 10 cores11 6 346919538688 ((options 6 346919538688).sublistsLen 4) [6] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x8 : row 10 cores11 6 208339996672 ((options 6 208339996672).sublistsLen 4) [6] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x9 : row 10 cores11 6 766685745152 ((options 6 766685745152).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x10 : row 10 cores11 6 1039449722880 ((options 6 1039449722880).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x11 : row 10 cores11 6 484359016448 ((options 6 484359016448).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x12 : row 10 cores11 6 208885389312 ((options 6 208885389312).sublistsLen 4) [166,166,166,166,166] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x13 : row 10 cores11 6 484895889408 ((options 6 484895889408).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x14 : row 10 cores11 6 415639535746 ((options 6 415639535746).sublistsLen 4) [181] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x15 : row 10 cores11 6 764785857552 ((options 6 764785857552).sublistsLen 4) [169] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x16 : row 10 cores11 6 34905131040 ((options 6 34905131040).sublistsLen 4) [5,13,13,13,13,13,13,13,13,4,13,13,13,13,13,14,14,14,14,14,3,14,14,14,14,25,25,25,851539985183548,49,49,25,25,25,50,15,15,15,15,26,38,851539985179708,26,26,38,15,15,15,15,2,15,26,26,39,26,16,16,16,16,16,1,28,28,38,38,28,28,39,49,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x17 : row 10 cores11 6 593250879520 ((options 6 593250879520).sublistsLen 4) [13,14,49,25,50,38,15,39,26,1,38,38,39,49,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x18 : row 10 cores11 6 868195895328 ((options 6 868195895328).sublistsLen 4) [291672152385101,26,38,287464332366191,0] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x19 : row 10 cores11 6 174525646880 ((options 6 174525646880).sublistsLen 4) [25,15,16,28,61] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x20 : row 10 cores11 6 732871395360 ((options 6 732871395360).sublistsLen 4) [9231823620940] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x21 : row 10 cores11 6 450536146976 ((options 6 450536146976).sublistsLen 4) [4] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x22 : row 10 cores11 6 869274094624 ((options 6 869274094624).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x23 : row 10 cores11 6 106334261280 ((options 6 106334261280).sublistsLen 4) [6] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x24 : row 10 cores11 6 664680009760 ((options 6 664680009760).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x25 : row 10 cores11 6 381279277088 ((options 6 381279277088).sublistsLen 4) [5] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x26 : row 10 cores11 6 242699735072 ((options 6 242699735072).sublistsLen 4) [5] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x27 : row 10 cores11 6 801045483552 ((options 6 801045483552).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x28 : row 10 cores11 6 1073809461280 ((options 6 1073809461280).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x29 : row 10 cores11 6 518718754848 ((options 6 518718754848).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x30 : row 10 cores11 6 243245127712 ((options 6 243245127712).sublistsLen 4) [5,5,5,286364165767871,285329078645696] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x31 : row 10 cores11 6 519255627808 ((options 6 519255627808).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x32 : row 10 cores11 6 664682140200 ((options 6 664682140200).sublistsLen 4) [292479006251426] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x33 : row 10 cores11 6 450271938096 ((options 6 450271938096).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x34 : row 10 cores11 6 104434373680 ((options 6 104434373680).sublistsLen 4) [850213093212988,15,27,39,846695465784943] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x35 : row 10 cores11 6 243513563184 ((options 6 243513563184).sublistsLen 4) [4,4,5,4,157] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x36 : row 10 cores11 6 519524063280 ((options 6 519524063280).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem row11x6x37 : row 10 cores11 6 242412821560 ((options 6 242412821560).sublistsLen 4) [] = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem rows11 (k : ℕ) (hk : k ≤ 6) (m : ℕ) (hm : m ∈ cats k) :
    ∃ cs, row 10 cores11 k m ((options k m).sublistsLen (10-k)) cs = true := by
  interval_cases k
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    · exact ⟨_, row11x0x0⟩
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    · exact ⟨_, row11x1x0⟩
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨_, row11x2x0⟩
    · exact ⟨_, row11x2x1⟩
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨_, row11x3x0⟩
    · exact ⟨_, row11x3x1⟩
    · exact ⟨_, row11x3x2⟩
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, row11x4x0⟩
    · exact ⟨_, row11x4x1⟩
    · exact ⟨_, row11x4x2⟩
    · exact ⟨_, row11x4x3⟩
    · exact ⟨_, row11x4x4⟩
    · exact ⟨_, row11x4x5⟩
    · exact ⟨_, row11x4x6⟩
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, row11x5x0⟩
    · exact ⟨_, row11x5x1⟩
    · exact ⟨_, row11x5x2⟩
    · exact ⟨_, row11x5x3⟩
    · exact ⟨_, row11x5x4⟩
    · exact ⟨_, row11x5x5⟩
    · exact ⟨_, row11x5x6⟩
    · exact ⟨_, row11x5x7⟩
    · exact ⟨_, row11x5x8⟩
    · exact ⟨_, row11x5x9⟩
    · exact ⟨_, row11x5x10⟩
    · exact ⟨_, row11x5x11⟩
    · exact ⟨_, row11x5x12⟩
    · exact ⟨_, row11x5x13⟩
  · simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, row11x6x0⟩
    · exact ⟨_, row11x6x1⟩
    · exact ⟨_, row11x6x2⟩
    · exact ⟨_, row11x6x3⟩
    · exact ⟨_, row11x6x4⟩
    · exact ⟨_, row11x6x5⟩
    · exact ⟨_, row11x6x6⟩
    · exact ⟨_, row11x6x7⟩
    · exact ⟨_, row11x6x8⟩
    · exact ⟨_, row11x6x9⟩
    · exact ⟨_, row11x6x10⟩
    · exact ⟨_, row11x6x11⟩
    · exact ⟨_, row11x6x12⟩
    · exact ⟨_, row11x6x13⟩
    · exact ⟨_, row11x6x14⟩
    · exact ⟨_, row11x6x15⟩
    · exact ⟨_, row11x6x16⟩
    · exact ⟨_, row11x6x17⟩
    · exact ⟨_, row11x6x18⟩
    · exact ⟨_, row11x6x19⟩
    · exact ⟨_, row11x6x20⟩
    · exact ⟨_, row11x6x21⟩
    · exact ⟨_, row11x6x22⟩
    · exact ⟨_, row11x6x23⟩
    · exact ⟨_, row11x6x24⟩
    · exact ⟨_, row11x6x25⟩
    · exact ⟨_, row11x6x26⟩
    · exact ⟨_, row11x6x27⟩
    · exact ⟨_, row11x6x28⟩
    · exact ⟨_, row11x6x29⟩
    · exact ⟨_, row11x6x30⟩
    · exact ⟨_, row11x6x31⟩
    · exact ⟨_, row11x6x32⟩
    · exact ⟨_, row11x6x33⟩
    · exact ⟨_, row11x6x34⟩
    · exact ⟨_, row11x6x35⟩
    · exact ⟨_, row11x6x36⟩
    · exact ⟨_, row11x6x37⟩

open scoped Classical

theorem fromRow {D : ℕ} {cores : List ℕ} (k m : ℕ) (a : List ℕ) {as : List (List ℕ)} {cs : List ℕ}
    (h : row D cores k m as cs = true) (hmem : a ∈ as) : ∃ c, cell D cores k m a c = true := by
  induction as generalizing cs with
  | nil => simp at hmem
  | cons x xs ih =>
    cases cs with
    | nil => simp [row] at h
    | cons c cs =>
      simp only [row, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hmem with rfl | ha
      · exact ⟨c,h.1⟩
      · exact ih h.2 ha

/-- A neighbour of v is adjacent to an outside vertex precisely when
there is no outside vertex adjacent to both. Thus the tags come from a
short list depending only on the unweighted outside graph. -/
theorem options12_mem {k m : ℕ} (r : ℕ) (hr : r < 2^k)
    (h : ∀ i : Fin k, r.testBit i.val = true ↔
      ¬∃ j : Fin k, r.testBit j.val = true ∧ m.testBit (i.val * 7 + j.val) = true) :
    r ∈ options k m := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hr, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hz := h ⟨i,List.mem_range.mp hi⟩
  change r.testBit i = true ↔ ¬∃ j : Fin k, r.testBit j.val = true ∧
    m.testBit (i*7+j.val) = true at hz
  have aux : ((List.range k).any fun j => r.testBit j && m.testBit (i*7+j)) = true ↔
      ∃ j : Fin k, r.testBit j.val = true ∧ m.testBit (i*7+j.val) = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨j,hj,hb⟩
      exact ⟨⟨j,List.mem_range.mp hj⟩,Bool.and_eq_true_iff.mp hb⟩
    · rintro ⟨j,hj⟩
      exact ⟨j.val,List.mem_range.mpr j.isLt,Bool.and_eq_true_iff.mpr hj⟩
  rw [beq_iff_eq]
  rw [← aux] at hz
  exact Bool.eq_iff_iff.mpr (hz.trans (by simp))

private theorem incident {D : ℕ} {k m : ℕ}
    (Q : SimpleGraph (Fin (D+1)))
    (hm : Maximal (fun D : SimpleGraph (Fin (D+1)) => D.CliqueFree 3) Q)
    (ht : ∀ i j, (∀ x, Q.Adj i x ↔ Q.Adj j x) → i=j)
    (v : Fin (D+1)) (B : Fin k → Fin (D+1)) (A : Fin (D-k) → Fin (D+1))
    (hB : ∀ i, ¬Q.Adj v (B i)) (hA : ∀ i, Q.Adj v (A i))
    (ha : Function.Injective A)
    (hc : ∀ x, x = v ∨ (∃ i, x = B i) ∨ (∃ j, x = A j))
    (hg : ∀ i j, Q.Adj (B i) (B j) ↔ m.testBit (i.val*7+j.val) = true) :
    ∃ a ∈ (options k m).sublistsLen (D-k), ∃ t : Fin (D-k) ≃ Fin (D-k),
      ∀ i j, Q.Adj (A (t i)) (B j) ↔ (a.getD i.val 0).testBit j.val = true := by
  let r (i : Fin (D-k)) := Nat.ofBits fun j : Fin k => decide (Q.Adj (A i) (B j))
  have hr (i : Fin (D-k)) (j : Fin k) :
      Q.Adj (A i) (B j) ↔ (r i).testBit j.val = true := by
    simp [r, j.isLt]
  have sep (i j) : ¬ Q.Adj (A i) (A j) := fun h =>
    hm.1 _ (is3Clique_triple_iff.mpr ⟨hA i,hA j,h⟩)
  have hi : Function.Injective r := by
    intro i j h
    apply ha
    apply ht
    intro x
    rcases hc x with rfl | ⟨p,rfl⟩ | ⟨p,rfl⟩
    · exact iff_of_true (hA i).symm (hA j).symm
    · rw [hr,hr,h]
    · exact iff_of_false (sep i p) (sep j p)
  have mem (i) : r i ∈ options k m := by
    refine options12_mem _ (Nat.ofBits_lt_two_pow _) ?_
    intro j
    rw [← hr]
    constructor
    · rintro h ⟨l,hl,hjl⟩
      exact hm.1 _ (is3Clique_triple_iff.mpr ⟨h,(hr i l).mpr hl,(hg j l).mpr hjl⟩)
    · intro h
      by_contra hn
      have ne : A i ≠ B j := fun e => hB j (e ▸ hA i)
      obtain ⟨x,hx,hy⟩ := common Q hm ne hn
      rcases hc x with rfl | ⟨l,rfl⟩ | ⟨l,rfl⟩
      · exact hB j hy.symm
      · exact h ⟨l,(hr i l).mp hx,(hg j l).mp hy⟩
      · exact sep i l hx
  have so : (options k m).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  obtain ⟨a,ha',t,ht'⟩ := sortedTags r hi _ so mem
  exact ⟨a,ha',t,fun i j => by rw [ht',hr]⟩

/-- Put the outside first, then the neighbours sorted by their tags. -/
private theorem assemble {D : ℕ} (hD : 9 ≤ D) {k m : ℕ} (hk : k ≤ 6)
    (Q : SimpleGraph (Fin (D+1))) (hm : Maximal (fun D : SimpleGraph (Fin (D+1)) => D.CliqueFree 3) Q)
    (v : Fin (D+1)) (B : Fin k → Fin (D+1)) (A : Fin (D-k) → Fin (D+1))
    (hB : ∀ i, ¬Q.Adj v (B i)) (hA : ∀ i, Q.Adj v (A i))
    (hc : ∀ x, x = v ∨ (∃ i, x = B i) ∨ (∃ j, x = A j))
    (hg : ∀ i j, Q.Adj (B i) (B j) ↔ m.testBit (i.val*7+j.val) = true)
    (a : List ℕ) (t : Fin (D-k) ≃ Fin (D-k))
    (hr : ∀ i j, Q.Adj (A (t i)) (B j) ↔ (a.getD i.val 0).testBit j.val = true) :
    ∃ p : Fin (D+1) ≃ Fin (D+1), ∀ i j, Q.Adj (p i) (p j) ↔ matrix k m a i j = true := by
  let f (i : Fin (D+1)) : Fin (D+1) :=
    if hi : i.val = D then v
    else if hj : i.val < k then B ⟨i.val,hj⟩ else A (t ⟨i.val-k,by omega⟩)
  have fc : f (Fin.last D) = v := by simp [f]
  have fb (i : Fin (D+1)) (hi : i.val < k) : f i = B ⟨i.val,hi⟩ := by
    simp only [f, dif_neg (show i.val ≠ D by omega), dif_pos hi]
  have fa (i : Fin (D+1)) (hi : k ≤ i.val) (hj : i.val < D) :
      f i = A (t ⟨i.val-k,by omega⟩) := by
    simp only [f, dif_neg hj.ne, dif_neg (not_lt.mpr hi)]
  have fs : Function.Surjective f := by
    intro x
    rcases hc x with h | ⟨j,h⟩ | ⟨j,h⟩
    · exact ⟨Fin.last D,fc.trans h.symm⟩
    · exact ⟨⟨j.val,by omega⟩,(fb _ j.isLt).trans h.symm⟩
    · obtain ⟨l,rfl⟩ := t.surjective j
      let i : Fin (D+1) := ⟨k+l.val,by omega⟩
      have hi : k ≤ i.val := Nat.le_add_right _ _
      have hj : i.val < D := by dsimp [i]; omega
      have he : (⟨i.val-k,by omega⟩ : Fin (D-k)) = l := by
        ext; dsimp [i]; omega
      exact ⟨i, by rw [fa i hi hj, he, h]⟩
  have root (i : Fin (D+1)) : Q.Adj v (f i) ↔ k ≤ i.val ∧ i.val < D := by
    by_cases hi : i.val = D
    · rw [show i = Fin.last D by exact Fin.ext hi, fc]
      simp
    by_cases hj : i.val < k
    · rw [fb i hj]
      exact iff_of_false (hB _) (by omega)
    rw [fa i (by omega) (by omega)]
    exact iff_of_true (hA _) (by omega)
  refine ⟨Equiv.ofBijective f fs.bijective_of_finite, ?_⟩
  intro i j
  change Q.Adj (f i) (f j) ↔ _
  unfold matrix
  by_cases hi : i.val = D
  · rw [if_pos hi, show i = Fin.last D from Fin.ext hi, fc, decide_eq_true_eq, root]
  rw [if_neg hi]
  by_cases hj : j.val = D
  · rw [if_pos hj, show j = Fin.last D from Fin.ext hj, fc, decide_eq_true_eq, Q.adj_comm, root]
  rw [if_neg hj]
  by_cases hx : i.val < k
  · rw [if_pos hx, fb i hx]
    by_cases hy : j.val < k
    · rw [if_pos hy, fb j hy]
      exact hg _ _
    rw [if_neg hy, fa j (by omega) (by omega), Q.adj_comm]
    exact hr _ _
  rw [if_neg hx, fa i (by omega) (by omega)]
  by_cases hy : j.val < k
  · rw [if_pos hy, fb j hy]
    exact hr _ _
  rw [if_neg hy, fa j (by omega) (by omega)]
  exact iff_of_false (fun h => hm.1 _ (is3Clique_triple_iff.mpr ⟨hA _, hA _, h⟩))
    Bool.false_ne_true

/-- The rejection cases contradict the graph assumptions. A successful
relabeling gives a permutation since it is an injection of a finite type. -/
theorem cell_sound {D : ℕ} {cores : List ℕ} (k m : ℕ) (a : List ℕ) (c : ℕ) (Q : SimpleGraph (Fin (D+1)))
    (hm : Maximal (fun D : SimpleGraph (Fin (D+1)) => D.CliqueFree 3) Q)
    (ht : ∀ i j, (∀ x, Q.Adj i x ↔ Q.Adj j x) → i = j)
    (hd : ∀ i, (Q.neighborFinset i).card ≤ D-k) (e : Fin (D+1) ≃ Fin (D+1))
    (hg : ∀ i j, Q.Adj (e i) (e j) ↔ matrix k m a i j = true)
    (hc : cell D cores k m a c = true) :
    ∃ b ∈ cores, ∃ p : Fin (D+1) ≃ Fin (D+1), ∀ i j,
      Q.Adj (p i) (p j) ↔ b.testBit (i.val * (D+1) + j.val) = true := by
  dsimp only [cell] at hc
  split at hc
  · let i := Fin.ofNat (D+1) c
    have hle : ((univ : Finset (Fin (D+1))).filter
        (fun j => matrix k m a i j = true)).card ≤ (Q.neighborFinset (e i)).card := by
      apply card_le_card_of_injOn e _ e.injective.injOn
      intro j hj
      exact (Q.mem_neighborFinset _ _).mpr ((hg i j).mpr (mem_filter.mp hj).2)
    exact False.elim ((not_lt_of_ge (hle.trans (hd _))) (of_decide_eq_true hc))
  split at hc
  · let i := Fin.ofNat (D+1) ((c-12)/(D+1))
    let j := Fin.ofNat (D+1) (c-12)
    obtain ⟨hne, h0, hn⟩ := of_decide_eq_true hc
    have hna : ¬Q.Adj (e i) (e j) := by
      intro ha
      exact Bool.false_ne_true (h0.symm.trans ((hg i j).mp ha))
    obtain ⟨z, hz, hu⟩ := common Q hm (e.injective.ne hne) hna
    obtain ⟨x, rfl⟩ := e.surjective z
    exact False.elim (hn x ⟨(hg i x).mp hz, (hg j x).mp hu⟩)
  split at hc
  · let i := Fin.ofNat (D+1) ((c-156)/(D+1))
    let j := Fin.ofNat (D+1) (c-156)
    obtain ⟨hne, heq⟩ := of_decide_eq_true hc
    exfalso
    apply hne
    apply e.injective
    apply ht
    intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    rw [hg, hg, heq x]
  · let p := lab (D := D) (c-300)
    let b := cores.getD ((c-300) >>> 48) 0
    obtain ⟨hb, hinj, hv⟩ := of_decide_eq_true hc
    have hi : Function.Injective p := fun i j => hinj i j
    let u := Equiv.ofBijective p ⟨hi, Finite.surjective_of_injective hi⟩
    refine ⟨b, hb, u.trans e, ?_⟩
    intro i j
    change Q.Adj (e (p i)) (e (p j)) ↔ _
    rw [hg, hv i j]

/-- A maximum degree centre leaves at most six vertices outside its
closed neighbourhood. Their induced graph determines all possible rows
of the neighbours. Ordering those rows makes the remaining search finite. -/
theorem classified {D : ℕ} (hD : D = 9 ∨ D = 10) (cores : List ℕ)
    (rows : ∀ k : ℕ, k ≤ 6 → ∀ m ∈ cats k,
      ∃ cs, row D cores k m ((options k m).sublistsLen (D-k)) cs = true)
    (Q : SimpleGraph (Fin (D+1)))
    (hm : Maximal (fun D : SimpleGraph (Fin (D+1)) => D.CliqueFree 3) Q)
    (ht : ∀ i j, (∀ x, Q.Adj i x ↔ Q.Adj j x) → i=j) :
    ∃ b ∈ cores, ∃ p : Fin (D+1) ≃ Fin (D+1), ∀ i j,
      Q.Adj (p i) (p j) ↔ b.testBit (i.val * (D+1) + j.val) = true := by
  obtain ⟨k,hk,e,he,hd⟩ := ordered hD Q hm
  have hsize : 9 ≤ D := by omega
  let o : Fin k ↪ Fin (D+1) :=
    ⟨fun i => e ⟨i.val,by omega⟩, fun i j h => by
      have hv := congrArg Fin.val (e.injective h)
      exact Fin.ext hv⟩
  have cf : (Q.comap o).CliqueFree 3 :=
    SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap o Q).isContained hm.1
  obtain ⟨m,hmem,d,hg⟩ := classify hk _ cf
  let B (i : Fin k) := o (d i)
  let A (i : Fin (D-k)) := e ⟨k+i.val,by omega⟩
  have hb (i) : ¬Q.Adj (e (Fin.last D)) (B i) := by
    change ¬Q.Adj (e (Fin.last D)) (e ⟨(d i).val,by omega⟩)
    rw [he]
    exact fun h => (d i).isLt.not_ge h.1
  have ha (i) : Q.Adj (e (Fin.last D)) (A i) := (he _).mpr ⟨Nat.le_add_right _ _,by dsimp; omega⟩
  have inj : Function.Injective A := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (e.injective h)))
  have hc (x) : x = e (Fin.last D) ∨ (∃ i, x = B i) ∨ (∃ j, x = A j) := by
    obtain ⟨i,rfl⟩ := e.surjective x
    by_cases hi : i.val = D
    · exact Or.inl (congrArg e (Fin.ext hi))
    by_cases hj : i.val < k
    · refine Or.inr (Or.inl ⟨d.symm ⟨i.val,hj⟩,?_⟩)
      unfold B
      rw [d.apply_symm_apply]
      rfl
    refine Or.inr (Or.inr ⟨⟨i.val-k,by omega⟩,?_⟩)
    exact congrArg e (Fin.ext (Nat.add_sub_of_le (le_of_not_gt hj)).symm)
  obtain ⟨a,hsub,t,hr⟩ := incident (m := m) Q hm ht (e (Fin.last D)) B A hb ha inj hc hg
  obtain ⟨p,hp⟩ := assemble (m := m) (by omega) hk Q hm (e (Fin.last D)) B A hb ha hc hg a t hr
  obtain ⟨cs,hs⟩ := rows k hk m hmem
  obtain ⟨c,hw⟩ := fromRow k m a hs hsub
  exact cell_sound k m a c Q hm ht hd p hp hw

end Compact

open Finset SimpleGraph
open scoped Classical BigOperators

namespace Compact

def masks : List ℕ :=
  [0x9c7063b12664999b0db0f04209040871c1120,0xc19cc19c04c61318e4ce4db66d80000c08401e]

def tri (i j : ℕ) := max i j * (max i j - 1) / 2 + min i j

def Result (n m : ℕ) (w : Fin n → ℕ) : Prop :=
  (∃ c : Fin 10 → Fin n,
    (∀ i, ((univ : Finset (Fin 10)).filter (fun x => c x = i)).card ≤ w i) ∧
    ∀ i j, i < j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false →
      m.testBit ((c i).val * n + (c j).val) = false) ∨
  (∃ q ∈ masks, ∃ c : Fin 18 → Fin n,
    (∀ i, ((univ : Finset (Fin 18)).filter (fun x => c x = i)).card = w i) ∧
    ∀ i j, m.testBit ((c i).val * n + (c j).val) = true ↔
      i.val ≠ j.val ∧ q.testBit (tri i.val j.val) = true)

end Compact

namespace Compact

/- The low n bits encode second copies and the next n bits encode third copies.
An H leaf supplies ten images and an E leaf supplies an exact model on all 18
vertices. Digits in base n give the images in increasing order of significance.
The F leaves rule out paths whose total remaining capacity is below 18. -/
inductive CoverPlan where
  | S (bit : ℕ) (yes no : CoverPlan)
  | H (code : ℕ)
  | E (index code : ℕ)
  | F
open CoverPlan

private def dst (n c i : ℕ) : ℕ := c / n^i % n

private def need (n a i : ℕ) : ℕ :=
  if a.testBit (i+n) then 3 else if a.testBit i then 2 else 1

private def room (n b i : ℕ) : ℕ :=
  if b.testBit i then 1 else if b.testBit (i+n) then 2 else 3

private def total (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total p k + p k

private def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => every p k && p k

private def allowed (n m c : ℕ) : Bool :=
  every (fun j => every (fun i =>
    (618970019714747783169716278 : ℕ).testBit (i*10+j) ||
    !(m.testBit (dst n c i * n + dst n c j))) j) 10

private def exactModel (n m idx c : ℕ) : Bool :=
  let q := masks.getD idx 0
  decide (q ∈ masks) &&
    every (fun j => every (fun i =>
      m.testBit (dst n c i * n + dst n c j) ==
      (decide (i ≠ j) && q.testBit (tri i j))) 18) 18

private def fits (n a c t : ℕ) : Bool :=
  every (fun i => decide (total (fun x => if dst n c x = i then 1 else 0) t ≤ need n a i)) n

def checkPlan (n m : ℕ) : CoverPlan → ℕ → ℕ → Bool
  | .F, _, b => decide (total (room n b) n < 18)
  | .H c, a, _ => allowed n m c && fits n a c 10
  | .E idx c, a, _ => exactModel n m idx c && fits n a c 18
  | .S i l r, a, b =>
    checkPlan n m l (a ||| 2^i) b && checkPlan n m r a (b ||| 2^i)

private theorem total_sum (p : ℕ → ℕ) (n : ℕ) :
    total p n = ∑ i : Fin n, p i := by
  rw [Fin.sum_univ_eq_sum_range p]
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Finset.sum_range_succ]

private theorem every_true {p : ℕ → Bool} {n : ℕ} (h : every p n = true)
    (i : ℕ) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih h.1 hi
    · exact h.2

private def ask {n : ℕ} (hn : 0 < n) (w : Fin n → ℕ) (i : ℕ) : Prop :=
  (if i < n then 2 else 3) ≤ w ⟨i%n, Nat.mod_lt _ hn⟩

private theorem ask_low {n : ℕ} (hn : 0 < n) (w : Fin n → ℕ) (i : Fin n) :
    ask hn w i.val ↔ 2 ≤ w i := by
  have e : (⟨i.val%n, Nat.mod_lt _ hn⟩ : Fin n) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [ask, if_pos i.isLt, e]

private theorem ask_high {n : ℕ} (hn : 0 < n) (w : Fin n → ℕ) (i : Fin n) :
    ask hn w (i.val+n) ↔ 3 ≤ w i := by
  have e : (⟨(i.val+n)%n, Nat.mod_lt _ hn⟩ : Fin n) = i := by
    apply Fin.ext
    change (i.val+n)%n = i.val
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  simp only [ask, if_neg (by omega : ¬ i.val + n < n), e]

private theorem addBit {p : ℕ → Prop} {a i : ℕ}
    (known : ∀ j, a.testBit j = true → p j) (yes : p i) :
    ∀ j, (a ||| 2^i).testBit j = true → p j := by
  intro j h
  rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | rfl
  · exact known j h
  · exact yes

private def decode {n : ℕ} (hn : 0 < n) (c t : ℕ) (i : Fin t) : Fin n :=
  ⟨dst n c i, Nat.mod_lt _ hn⟩

private theorem fits_le {n a c t : ℕ} (hn : 0 < n) (w : Fin n → ℕ)
    (hw : ∀ i, 1 ≤ w i ∧ w i ≤ 3)
    (ha : ∀ j, a.testBit j = true → ask hn w j) (hf : fits n a c t = true) (i : Fin n) :
    ((univ : Finset (Fin t)).filter (fun x => decode hn c t x = i)).card ≤ w i := by
  have cnt := every_true hf i.val i.isLt
  rw [decide_eq_true_eq, total_sum] at cnt
  rw [Finset.card_filter]
  refine le_trans (le_trans (le_of_eq ?_) cnt) ?_
  · apply Finset.sum_congr rfl
    intro x _
    simp only [Fin.ext_iff, decode]
  · unfold need
    split
    · next hi => exact (ask_high hn w i).mp (ha _ hi)
    · split
      · next hi => exact (ask_low hn w i).mp (ha _ hi)
      · exact (hw i).1

private theorem resolvePlan (n m : ℕ) (hn : 0 < n) (w : Fin n → ℕ)
    (hw : ∀ i, 1 ≤ w i ∧ w i ≤ 3) (hs : ∑ i, w i = 18)
    (p : CoverPlan) (a b : ℕ) (h : checkPlan n m p a b = true)
    (ha : ∀ j, a.testBit j = true → ask hn w j)
    (hb : ∀ j, b.testBit j = true → ¬ ask hn w j) : Result n m w := by
  induction p generalizing a b with
  | S i l r il ir =>
    rw [checkPlan, Bool.and_eq_true] at h
    by_cases hi : ask hn w i
    · exact il _ _ h.1 (addBit ha hi) hb
    · exact ir _ _ h.2 ha (addBit hb hi)
  | F =>
    rw [checkPlan, decide_eq_true_eq, total_sum] at h
    have le : ∑ i, w i ≤ ∑ i : Fin n, room n b i := by
      apply Finset.sum_le_sum
      intro i _
      unfold room
      split
      · next hi => exact Nat.le_of_not_gt (fun top => hb _ hi ((ask_low hn w i).mpr top))
      · split
        · next hi => exact Nat.le_of_not_gt (fun top => hb _ hi ((ask_high hn w i).mpr top))
        · exact (hw i).2
    exact (not_lt_of_ge (hs ▸ le) h).elim
  | H c =>
    rw [checkPlan, Bool.and_eq_true] at h
    refine Or.inl ⟨decode hn c 10, fits_le hn w hw ha h.2, ?_⟩
    intro i j lt no
    have good := every_true (every_true h.1 j.val j.isLt) i.val lt
    change m.testBit (dst n c i * n + dst n c j) = false
    simpa only [no, Bool.false_or, Bool.not_eq_true'] using good
  | E idx c =>
    rw [checkPlan, Bool.and_eq_true, exactModel, Bool.and_eq_true] at h
    let q := masks.getD idx 0
    let u := decode hn c 18
    refine Or.inr ⟨q, of_decide_eq_true h.1.1, u, ?_, ?_⟩
    · let count (i : Fin n) := ((univ : Finset (Fin 18)).filter (fun x => u x = i)).card
      have le (i : Fin n) (_ : i ∈ univ) : count i ≤ w i := fits_le hn w hw ha h.2 i
      have sum : (∑ i, count i) = ∑ i, w i := by
        rw [hs]
        simpa [count] using (card_eq_sum_card_fiberwise (f := u)
          (s := (univ : Finset (Fin 18))) (t := (univ : Finset (Fin n))) (by simp)).symm
      exact fun i => (sum_eq_sum_iff_of_le le).mp sum i (mem_univ i)
    · intro i j
      have good := every_true (every_true h.1.2 j.val j.isLt) i.val i.isLt
      rw [beq_iff_eq] at good
      change m.testBit (dst n c i * n + dst n c j) = true ↔ _
      rw [good, Bool.and_eq_true, decide_eq_true_eq]

theorem one (n m : ℕ) (hn : 0 < n) (w : Fin n → ℕ)
    (hw : ∀ i, 1 ≤ w i ∧ w i ≤ 3) (hs : ∑ i, w i = 18)
    (p : CoverPlan) (h : checkPlan n m p 0 0 = true) : Result n m w :=
  resolvePlan n m hn w hw hs p 0 0 h (by simp) (by simp)

end Compact

namespace Compact
open CoverPlan

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def plan10x0 : CoverPlan :=
  (S 0 (S 4 (S 6 (S 3 (S 10 (H 30443261) (S 16 (H 6630864530) (S 13 (H 3340736140) (S 14 (H 4430746230) (S 8 (H 6363408408) (S 2 (H 4040632632) (S 9 (H 6464309309) (S 1 (H 3030641641) (S 7 (H 4343607607) F))))))))) (S 16 (H 6640963540) (S 14 (H 4460943260) (S 10 (H 40664532) (S 9 (S 19 (H 9949667542) (S 2 (S 12 (H 2202445701) (S 7 (H 4242970970) (S 5 (S 15 (H 5520951620) (S 8 (H 6565980980) (S 1 (H 2020514514) F))) (S 8 (S 18 (H 8865389169) (S 1 (S 11 (H 1120715320) F) F)) F)))) (S 5 (S 15 (H 5505662801) (S 8 (H 6565980980) (S 1 (S 11 (H 1150812350) (S 7 (S 17 (H 7727441391) F) F)) F))) (S 8 (S 18 (H 8865389169) (S 7 (S 17 (H 7737884914) (S 1 (S 11 (H 1121007357) F) F)) F)) (S 7 (S 17 (H 7742379149) F) F))))) (S 2 (S 12 (H 2202445701) (S 5 (S 15 (H 5520951620) (S 1 (H 2020514514) (S 7 (S 17 (H 7742379142) (S 8 (S 18 (H 8865389165) F) F)) F))) (S 1 (S 11 (H 1120715320) (S 7 (S 17 (H 7717228413) (S 8 (S 18 (H 8838116576) F) F)) F)) (S 7 (S 17 (H 7742379142) F) F)))) (S 5 (S 15 (H 5505662801) (S 1 (S 11 (H 1150812350) (S 8 (S 18 (H 8818557613) (S 7 (S 17 (H 7727441391) F) F)) F)) (S 8 (S 18 (H 8865389165) F) F))) (S 7 (S 8 (S 18 (H 8838776916) (S 17 (H 7737884914) F)) F) F)))))))) (S 2 (S 12 (H 2202445701) (S 14 (H 4404226703) (S 10 (H 20445321) (S 1 (S 5 (H 2020514514) (S 11 (H 1120715320) (S 7 (S 17 (H 7717228413) (S 9 (H 4242970970) (S 3 (S 13 (H 3303116704) (S 8 (H 3131870870) F)) F))) (S 3 (S 13 (H 3303116704) (S 8 (S 18 (H 8831687531) (S 9 (S 19 (H 9942697542) F) F)) F)) (S 9 (S 19 (H 9942697542) F) F))))) (S 7 (S 9 (H 4242970970) (S 17 (H 7742379142) (S 3 (S 13 (H 3340736140) (S 5 (S 15 (H 5520951620) (S 8 (S 18 (H 8818335675) F) F)) F)) (S 5 (S 15 (H 5520951620) F) F)))) (S 5 (S 15 (H 5520951620) (S 9 (S 19 (H 9942697542) (S 3 (S 13 (H 3340736140) (S 8 (S 18 (H 8818335675) F) F)) F)) (S 3 (S 13 (H 3340736140) F) F))) (S 9 (S 19 (H 9942697542) (S 3 (S 13 (H 3340736140) F) F)) F))))))) (S 3 (S 13 (H 3340736140) (S 14 (H 4430746230) (S 10 (H 30443261) (S 7 (S 17 (H 7737448231) (S 1 (S 11 (H 1101335702) (S 8 (H 3131870870) (S 9 (S 19 (H 9942697547) (S 5 (S 15 (H 5510852610) F) F)) F))) (S 8 (S 18 (H 8831687537) (S 9 (S 19 (H 9942697547) (S 5 (S 15 (H 5515008628) F) F)) F)) (S 9 (S 19 (H 9942697547) F) F)))) (S 1 (S 11 (H 1101335702) (S 5 (S 15 (H 5510852610) (S 8 (S 18 (H 8831687531) (S 9 (S 19 (H 9929445675) F) F)) F)) (S 8 (S 18 (H 8831687531) F) F))) (S 8 (S 9 (S 19 (H 9969884754) (S 18 (H 8868993753) F)) F) F)))))) (S 14 (S 9 (H 4424990670) (S 7 (H 4424770390) (S 10 (H 20445341) (S 1 (S 5 (S 11 (H 1150812350) (S 15 (H 5510852610) F)) F) F)))) (S 1 (S 10 (H 20114354) (S 7 (S 17 (H 7727441391) (S 11 (H 1121007357) (S 9 (S 19 (H 9942697547) (S 5 (S 15 (H 5510852610) (S 8 (S 18 (H 8818557613) F) F)) F)) (S 8 (S 18 (H 8871983571) F) F)))) (S 5 (S 15 (H 5510852610) (S 11 (H 1150812350) (S 9 (S 19 (H 9929445675) F) F))) (S 8 (S 11 (H 1131880570) F) F)))) (S 5 (S 10 (H 20554614) (S 9 (S 19 (H 9929445675) (S 15 (H 5525009619) (S 7 (S 17 (H 7742379149) F) F))) (S 8 (S 15 (H 5515008628) F) F))) (S 7 (S 9 (S 17 (H 7742379149) (S 19 (H 9942697547) F)) F) F))))))) (S 1 (S 5 (S 15 (H 5510852610) (S 11 (H 1150812350) (S 10 (H 10553621) (S 2 (S 12 (H 2210725410) (S 8 (H 5151208208) (S 3 (H 1010523523) (S 9 (H 5252109109) (S 7 (H 2121507507) F))))) (S 8 (S 18 (H 8818557613) (S 6 (S 16 (H 6606554803) (S 9 (H 6565980980) (S 3 (S 13 (H 3303116704) (S 7 (H 3131870870) F)) F))) (S 3 (S 13 (H 3303116704) (S 7 (H 3131870870) F)) (S 9 (S 19 (H 9985796285) F) F)))) (S 3 (S 13 (H 3303116704) (S 6 (S 16 (H 6630864530) (S 7 (S 17 (H 7731478231) (S 9 (S 19 (H 9965498265) F) F)) F)) (S 7 (S 17 (H 7731478231) F) F))) (S 6 (S 16 (H 6606554803) (S 9 (S 19 (H 9965498265) F) F)) F))))))) (S 3 (S 11 (H 1101335702) (S 13 (H 3303116704) (S 10 (H 10335412) (S 7 (S 8 (H 3131870870) (S 17 (H 7731478231) (S 2 (S 12 (H 2210725410) (S 6 (S 16 (H 6630864530) (S 9 (S 19 (H 9949226576) F) F)) F)) (S 6 (S 16 (H 6630864530) F) F)))) (S 6 (S 16 (H 6630864530) (S 8 (S 18 (H 8831687531) (S 9 (S 19 (H 9965498268) (S 2 (S 12 (H 2210725410) F) F)) F)) (S 2 (S 12 (H 2210725410) F) F))) (S 8 (S 18 (H 8831687531) (S 2 (S 12 (H 2210725410) F) F)) F)))))) (S 2 (S 12 (H 2210725410) (S 11 (H 1120715320) (S 10 (H 10223451) (S 7 (S 17 (H 7717228413) (S 8 (S 18 (H 8871983571) (S 9 (S 19 (H 9972894572) (S 6 (S 16 (H 6636008548) F) F)) F)) (S 9 (S 19 (H 9972894572) F) F))) (S 6 (S 9 (S 16 (H 6646009539) (S 19 (H 9949226576) F)) F) F))))) (S 11 (S 8 (H 1131880570) (S 7 (H 1121007357) (S 10 (H 30116214) F))) (S 6 (S 10 (H 30661541) (S 8 (S 18 (H 8838116576) (S 16 (H 6636008548) (S 9 (S 19 (H 9965498268) F) F))) (S 9 (S 16 (H 6646009539) F) F))) (S 7 (S 8 (S 17 (H 7781973281) (S 18 (H 8871983571) F)) F) F)))))) (S 5 (S 6 (S 16 (H 6606554803) (S 15 (H 5505662801) (S 10 (H 50662351) (S 9 (S 8 (H 6565980980) (S 19 (H 9965498265) (S 2 (S 12 (H 2250921450) (S 3 (S 13 (H 3360834160) (S 7 (S 17 (H 7717332482) F) F)) F)) (S 3 (S 13 (H 3360834160) F) F)))) (S 8 (S 18 (H 8865389165) (S 3 (S 13 (H 3360834160) (S 2 (S 12 (H 2250921450) (S 7 (S 17 (H 7717332482) F) F)) F)) (S 2 (S 12 (H 2250921450) F) F))) (S 2 (S 12 (H 2250921450) (S 3 (S 13 (H 3360834160) F) F)) F)))))) (S 2 (S 12 (H 2250921450) (S 15 (H 5520951620) (S 10 (H 20554612) (S 9 (S 19 (H 9929557624) (S 7 (S 17 (H 7792874192) (S 8 (S 18 (H 8818775935) (S 3 (S 13 (H 3313770480) F) F)) F)) (S 8 (S 18 (H 8895786195) F) F))) (S 7 (S 8 (S 18 (H 8818775935) (S 17 (H 7717882932) F)) F) F))))) (S 15 (S 8 (H 5515008628) (S 9 (H 5525009619) (S 10 (H 60554153) F))) (S 3 (S 10 (H 10553623) (S 8 (S 18 (H 8818335675) (S 13 (H 3313880670) (S 9 (S 19 (H 9985796285) F) F))) (S 7 (S 13 (H 3313770480) F) F))) (S 9 (S 8 (S 19 (H 9985796285) (S 18 (H 8895786195) F)) F) F))))) (S 6 (S 3 (S 13 (H 3360834160) (S 16 (H 6630864530) (S 10 (H 30663541) (S 8 (S 18 (H 8838667531) (S 7 (S 17 (H 7731478238) (S 9 (S 19 (H 9949776826) (S 2 (S 12 (H 2212007457) F) F)) F)) (S 9 (S 19 (H 9965498268) F) F))) (S 2 (S 9 (S 12 (H 2242990570) (S 19 (H 9949226576) F)) F) F))))) (S 16 (S 9 (H 6646009539) (S 8 (H 6636008548) (S 10 (H 50662361) F))) (S 2 (S 10 (H 40662532) (S 9 (S 19 (H 9949226576) (S 12 (H 2242990570) (S 7 (S 17 (H 7792874192) F) F))) (S 7 (S 12 (H 2212007457) F) F))) (S 8 (S 9 (S 19 (H 9965498268) (S 18 (H 8865389169) F)) F) F)))) (S 3 (S 13 (S 7 (H 3313770480) (S 8 (H 3313880670) (S 10 (H 10335432) F))) (S 2 (S 10 (H 10223453) (S 7 (S 17 (H 7717332482) (S 12 (H 2212007457) (S 8 (S 18 (H 8831687537) F) F))) (S 9 (S 12 (H 2242990570) F) F))) (S 7 (S 8 (S 17 (H 7731478238) (S 18 (H 8831687537) F)) F) F))) (S 2 (S 12 (S 9 (H 2242990570) (S 7 (H 2212007457) F)) (S 7 (S 9 (S 17 (H 7792874192) (S 19 (H 9972894572) F)) F) F)) (S 9 (S 8 (S 7 (S 19 (H 9979884572) F) F) F) F))))))) (S 8 (S 9 (S 7 (S 19 (H 9979884572) (S 18 (H 8878993571) (S 17 (H 7787993281) (S 6 (S 5 (H 9898657657) (S 16 (H 6685369089) (S 4 (S 14 (H 4434667907) (S 2 (H 9494726726) (S 3 (S 13 (H 3340736146) (S 1 (H 7373814814) F)) F))) (S 3 (S 13 (H 3343667807) (S 1 (H 8383716716) F)) (S 1 (S 11 (H 1171887532) F) F))))) (S 2 (S 4 (H 9797428428) (S 12 (H 2272997541) (S 1 (S 11 (H 1121775320) (S 3 (H 7171832832) F)) (S 5 (S 15 (H 5515228908) F) F)))) (S 3 (S 1 (H 8787319319) (S 13 (H 3371438078) (S 4 (S 14 (H 4434776230) F) F))) (S 5 (S 15 (H 5585998261) (S 1 (S 11 (H 1121557807) F) F)) F))))))) (S 6 (S 16 (H 6685369089) (S 19 (H 9965498268) (S 18 (H 8865389169) (S 5 (S 15 (H 5565886190) (S 3 (H 8686953953) (S 2 (H 9595862862) (S 4 (H 9696854854) F)))) (S 4 (S 14 (H 4464993260) (S 3 (S 13 (H 3340736146) (S 1 (S 11 (H 1131883570) (S 2 (S 12 (H 2202114754) F) F)) F)) (S 2 (S 12 (H 2242994570) F) F))) (S 3 (S 13 (H 3363884160) (S 1 (S 11 (H 1131883570) F) F)) F)))))) (S 5 (S 18 (H 8895786195) (S 15 (H 5585998261) (S 19 (H 9985796285) (S 2 (S 12 (H 2252991450) (S 1 (S 11 (H 1120715325) (S 3 (S 13 (H 3381637081) (S 4 (S 14 (H 4404332762) F) F)) F)) (S 4 (S 14 (H 4492647092) F) F))) (S 1 (S 11 (H 1151882350) (S 3 (S 13 (H 3381637081) F) F)) F))))) (S 19 (S 2 (H 9959882762) (S 4 (H 9969884754) (S 18 (H 8895789196) F))) (S 1 (S 18 (H 8858991761) (S 2 (S 11 (H 1151228708) (S 12 (H 2252119709) (S 3 (S 13 (H 3381637081) F) F))) (S 3 (S 13 (H 3381637081) F) F))) (S 3 (S 18 (H 8868993753) (S 4 (S 14 (H 4464339709) F) F)) F)))))) (S 3 (S 1 (S 13 (H 3381637081) (S 11 (H 1131883570) (S 18 (H 8831687531) (S 7 (S 17 (H 7731478231) (S 4 (H 7373814814) (S 5 (H 8181735735) (S 6 (H 8383716716) F)))) (S 6 (S 16 (H 6636884530) (S 5 (S 15 (H 5505116826) (S 4 (S 14 (H 4430746236) (S 2 (S 12 (H 2202114754) F) F)) F)) (S 4 (S 14 (H 4430746236) F) F))) (S 5 (S 15 (H 5515882610) (S 2 (S 12 (H 2210725415) F) F)) F)))))) (S 6 (S 16 (H 6636884530) (S 18 (H 8838667531) (S 13 (H 3363884160) (S 7 (S 17 (H 7731478238) (S 4 (S 14 (H 4430746236) (S 2 (S 12 (H 2242774190) (S 5 (S 15 (H 5505226916) F) F)) F)) (S 5 (S 15 (H 5565886190) F) F))) (S 4 (S 14 (H 4430746236) (S 5 (S 15 (H 5565886190) F) F)) F))))) (S 7 (S 17 (H 7731478238) (S 13 (H 3371438078) (S 18 (H 8831687537) (S 4 (S 14 (H 4434776230) (S 2 (S 12 (H 2242774190) F) F)) F)))) (S 18 (S 5 (H 8818335675) (S 13 (H 3381638087) F)) (S 4 (S 13 (H 3363448708) (S 2 (S 14 (H 4404332762) F) F)) F))))) (S 1 (S 5 (S 11 (H 1151882350) (S 18 (H 8818557613) (S 15 (H 5515882610) (S 2 (S 12 (H 2210725415) (S 7 (S 17 (H 7717228413) (S 6 (S 16 (H 6685369085) (S 4 (S 14 (H 4404662932) F) F)) F)) (S 6 (S 16 (H 6685369085) F) F))) (S 7 (S 17 (H 7781973281) (S 6 (S 16 (H 6685369085) F) F)) F))))) (S 7 (S 17 (H 7781973281) (S 11 (H 1171887532) (S 18 (H 8871983571) (S 2 (S 12 (H 2212775410) (S 4 (S 14 (H 4472349072) F) F)) F)))) (S 11 (S 2 (H 1151228708) (S 18 (H 1151882380) F)) (S 6 (S 18 (H 8838116576) (S 4 (S 16 (H 6636448908) F) F)) F)))) (S 6 (S 5 (S 15 (H 5565886190) (S 18 (H 8865389165) (S 16 (H 6685369085) (S 7 (S 2 (S 17 (H 7717882932) (S 12 (H 2212557907) F)) F) F)))) (S 7 (S 18 (H 8838776916) (S 4 (S 14 (H 4434667907) (S 17 (H 7737884914) F)) F)) (S 16 (S 4 (H 6636448908) F) F))) (S 7 (S 17 (S 2 (H 7717882932) (S 4 (H 7737884914) F)) (S 5 (S 18 (H 8818775935) (S 2 (S 12 (H 2212557907) F) F)) F)) (S 5 (S 15 (S 2 (H 5515228908) F) F) F)))))) (S 4 (S 7 (S 2 (S 14 (H 4472349072) (S 12 (H 2242774190) (S 17 (H 7742379142) (S 9 (S 19 (H 9942697542) (S 3 (H 7474923923) (S 5 (H 9292745745) (S 1 (H 7272941941) F)))) (S 3 (S 13 (H 3343776140) (S 1 (S 11 (H 1101223753) (S 5 (S 15 (H 5510852612) (S 6 (S 16 (H 6630864534) F) F)) F)) (S 6 (S 16 (H 6630864534) F) F))) (S 1 (S 11 (H 1121775320) (S 5 (S 15 (H 5510852612) F) F)) F)))))) (S 3 (S 17 (H 7737448231) (S 14 (H 4434776230) (S 13 (H 3343776140) (S 9 (S 19 (H 9942697547) (S 6 (S 16 (H 6630864534) (S 5 (S 15 (H 5565996280) (S 1 (S 11 (H 1101553823) F) F)) F)) (S 1 (S 11 (H 1131773280) F) F))) (S 1 (S 11 (H 1131773280) (S 6 (S 16 (H 6630864534) F) F)) F))))) (S 9 (S 19 (H 9942697547) (S 17 (H 7742379149) (S 14 (H 4472349079) (S 6 (S 16 (H 6646993540) (S 5 (S 15 (H 5565996280) F) F)) F)))) (S 17 (S 1 (H 7727441391) (S 14 (H 4472349077) F)) (S 6 (S 14 (H 4434667907) (S 5 (S 16 (H 6606445935) F) F)) F))))) (S 9 (S 6 (S 16 (H 6646993540) (S 19 (H 9949667542) (S 14 (H 4464993260) (S 5 (S 15 (H 5565996280) (S 2 (S 12 (H 2202554914) (S 1 (S 11 (H 1120715325) (S 3 (S 13 (H 3303441761) F) F)) F)) (S 3 (S 13 (H 3340736146) F) F))) (S 2 (S 12 (H 2242994570) (S 3 (S 13 (H 3340736146) F) F)) F))))) (S 2 (S 12 (H 2242994570) (S 19 (H 9942697542) (S 14 (H 4492647092) (S 5 (S 15 (H 5525991620) (S 1 (S 11 (H 1120715325) F) F)) F)))) (S 14 (S 3 (H 4464339709) (S 19 (H 4492649097) F)) (S 5 (S 19 (H 9929445675) (S 1 (S 15 (H 5525119809) F) F)) F)))) (S 3 (S 6 (S 16 (H 6630864534) (S 13 (H 3340736146) (S 14 (H 4430746236) (S 2 (S 5 (S 12 (H 2202554914) (S 15 (H 5505226916) F)) F) F)))) (S 1 (S 13 (H 3303441761) (S 2 (S 12 (H 2202114754) (S 11 (H 1101223753) F)) F)) (S 14 (S 2 (H 4404332762) F) F))) (S 2 (S 12 (S 5 (H 2202554914) (S 1 (H 2202114754) F)) (S 6 (S 14 (H 4404662932) (S 5 (S 15 (H 5505226916) F) F)) F)) (S 6 (S 16 (S 5 (H 6606445935) F) F) F))))) (S 2 (S 5 (S 9 (S 19 (H 9929557624) (S 15 (H 5525991620) (S 12 (H 2252991450) (S 1 (S 11 (H 1120715325) (S 7 (S 17 (H 7717228413) (S 3 (S 13 (H 3371438071) (S 6 (S 16 (H 6606335845) F) F)) F)) (S 6 (S 16 (H 6695468095) F) F))) (S 7 (S 17 (H 7792874192) (S 6 (S 16 (H 6695468095) F) F)) F))))) (S 1 (S 11 (H 1120715325) (S 12 (H 2210725415) (S 15 (H 5510852612) (S 7 (S 17 (H 7717228413) (S 3 (S 13 (H 3371438071) F) F)) F)))) (S 12 (S 7 (H 2212557907) (S 15 (H 2250925451) F)) (S 6 (S 15 (H 5505226916) (S 3 (S 16 (H 6606335845) F) F)) F)))) (S 7 (S 1 (S 17 (H 7717228413) (S 11 (H 1121775320) (S 12 (H 2212775410) (S 9 (S 19 (H 9972894572) (S 3 (S 13 (H 3371438071) F) F)) F)))) (S 9 (S 17 (H 7792874192) (S 19 (H 9972894572) (S 12 (H 2272997541) F))) (S 17 (S 3 (H 7717332482) F) F))) (S 1 (S 12 (S 9 (H 2252119709) (S 11 (H 1120715322) F)) (S 3 (S 11 (H 1101223753) (S 6 (S 13 (H 3303661841) F) F)) F)) (S 9 (S 19 (S 6 (H 9949226576) F) F) F)))) (S 7 (S 3 (S 1 (S 17 (H 7731478231) (S 11 (H 1131773280) (S 13 (H 3371438071) (S 5 (S 9 (S 15 (H 5525119809) (S 19 (H 9929775845) F)) F) F)))) (S 6 (S 13 (H 3343667807) (S 9 (S 19 (H 9949776826) (S 16 (H 6646339809) F)) F)) (S 17 (S 9 (H 7747993823) F) F))) (S 9 (S 19 (S 5 (H 9929775845) (S 6 (H 9949776826) F)) (S 1 (S 17 (H 7727991841) (S 5 (S 15 (H 5525119809) F) F)) F)) (S 1 (S 11 (S 5 (H 1121557807) F) F) F))) (S 5 (S 6 (S 9 (S 15 (H 5565996280) (S 16 (H 6695468095) (S 19 (H 9965498265) F))) (S 15 (S 1 (H 5505116826) F) F)) (S 1 (S 11 (S 3 (H 1101553823) F) F) F)) (S 6 (S 3 (S 13 (S 1 (H 3303661841) F) F) F) F)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ok10x0 : checkPlan 10 13642842546401237675740316544 plan10x0 0 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def plan10x1 : CoverPlan :=
  (S 0 (S 1 (S 4 (H 1154307204) (S 3 (H 32516413) (S 2 (H 32516412) (S 5 (H 1154307205) (S 7 (H 1154307207) (S 6 (H 32516416) (S 10 (H 10325614) F))))))) (S 3 (S 2 (H 32516432) (S 6 (H 32516436) (S 10 (H 10325634) (S 13 (H 32516433) (S 5 (S 4 (H 1050334254) (S 15 (H 5515337904) (S 7 (S 9 (S 19 (H 9959337657) (S 17 (H 7757994851) F)) F) F))) (S 4 (S 14 (H 1020443543) (S 7 (S 17 (S 9 (H 7757449819) F) (S 9 (S 8 (S 18 (H 8878449279) F) F) F)) F)) (S 8 (S 18 (S 9 (S 19 (H 9996783883) F) F) F) F))))))) (S 2 (S 6 (H 23416526) (S 10 (H 10325624) (S 12 (H 23416522) (S 4 (S 5 (H 1040225345) (S 14 (H 4414227805) (S 7 (S 8 (S 18 (H 8848227647) (S 17 (H 7747885941) F)) F) F))) (S 5 (S 15 (H 1030552452) (S 7 (S 17 (S 8 (H 7747558918) F) (S 8 (S 9 (S 19 (H 9979558378) F) F) F)) F)) (S 9 (S 19 (S 8 (S 18 (H 8886792992) F) F) F) F)))))) (S 10 (S 4 (H 20416543) (S 5 (H 30516452) (S 6 (H 2516436) (S 7 (S 17 (S 9 (S 19 (H 7775894991) F) F) F) F)))) (S 4 (S 5 (S 7 (H 4451007257) (S 14 (H 1040554342) (S 15 (H 1040554352) (S 8 (S 18 (S 9 (S 19 (H 8887694994) (S 6 (S 16 (H 6662983880) F) F)) F) (S 9 (S 6 (S 19 (S 16 (H 6663892990) F) F) F) F)) F)))) (S 14 (S 8 (H 4442508108) (S 7 (H 4414772850) F)) (S 7 (S 17 (S 9 (H 7757449819) (S 8 (H 7747885941) F)) (S 9 (S 8 (S 18 (H 8878449279) (S 6 (S 19 (H 9989667387) F) F)) F) F)) (S 9 (S 19 (S 8 (S 18 (H 8887694994) F) F) F) F)))) (S 5 (S 15 (S 9 (H 5553409109) (S 7 (H 5515773940) F)) (S 7 (S 17 (S 8 (H 7747558918) (S 9 (H 7757994851) F)) (S 9 (S 8 (S 19 (H 9979558378) (S 6 (S 18 (H 8898667297) F) F)) F) F)) (S 9 (S 19 (S 8 (S 18 (H 9997685885) F) F) F) F))) (S 9 (S 19 (S 6 (S 16 (H 6663892990) (S 7 (S 8 (H 9989667387) F) F)) F) (S 8 (S 18 (S 7 (S 6 (H 8898667297) F) F) F) F)) F))))))) (S 1 (S 4 (S 5 (H 1154307254) (S 7 (H 1145207347) (S 11 (H 1110743542) (S 14 (H 1145207344) (S 2 (S 3 (H 1120334524) (S 12 (H 2202446813) (S 6 (S 8 (S 18 (H 8828446726) (S 16 (H 6626883920) F)) F) F))) (S 3 (S 13 (H 1120334534) (S 6 (S 16 (S 8 (H 6626338908) F) (S 8 (S 9 (S 19 (H 9969338568) F) F) F)) F)) (S 8 (S 18 (S 9 (S 19 (H 8887694994) F) F) F) F))))))) (S 5 (S 7 (H 1154307257) (S 11 (H 1110743552) (S 15 (H 1154307255) (S 3 (S 2 (H 1130225435) (S 13 (H 3303556912) (S 6 (S 9 (S 19 (H 9939556736) (S 16 (H 6636992830) F)) F) F))) (S 2 (S 12 (H 1130225425) (S 6 (S 16 (S 9 (H 6636229809) F) (S 8 (S 9 (S 18 (H 8868229469) F) F) F)) F)) (S 8 (S 18 (S 9 (S 19 (H 9997685885) F) F) F) F)))))) (S 11 (S 3 (H 1151307234) (S 2 (H 1141207325) (S 7 (H 1114307527) (S 6 (S 16 (S 8 (S 18 (H 6662983880) F) F) F) F)))) (S 3 (S 2 (S 6 (H 2230116436) (S 12 (H 1120334522) (S 13 (H 1120334532) (S 8 (S 18 (S 9 (S 19 (H 8886792992) (S 7 (S 17 (H 7774985881) F) F)) F) (S 7 (S 9 (S 17 (S 19 (H 7775894991) F) F) F) F)) F)))) (S 13 (S 9 (H 3353109219) (S 6 (H 3303665921) F)) (S 6 (S 16 (S 9 (H 6636992830) (S 8 (H 6626338908) F)) (S 9 (S 8 (S 19 (H 9969338568) (S 7 (S 18 (H 8898667297) F) F)) F) F)) (S 9 (S 19 (S 8 (S 18 (H 9996783883) F) F) F) F)))) (S 2 (S 12 (S 8 (H 2242108318) (S 6 (H 2202664831) F)) (S 6 (S 16 (S 9 (H 6636229809) (S 8 (H 6626883920) F)) (S 9 (S 8 (S 18 (H 8868229469) (S 7 (S 19 (H 9989667387) F) F)) F) F)) (S 7 (S 17 (S 8 (S 18 (H 7774985881) F) F) F) F))) (S 8 (S 18 (S 7 (S 17 (H 7774985881) (S 9 (S 6 (H 8898667297) F) F)) F) (S 9 (S 19 (S 6 (S 7 (H 9989667387) F) F) F) F)) F)))))) (S 4 (S 2 (S 12 (H 2202446813) (S 14 (H 4414227805) (S 3 (S 13 (H 2210334634) (S 5 (S 15 (H 5515337904) (S 7 (S 17 (H 7754974851) (S 9 (S 19 (H 9959337657) (S 6 (S 16 (H 6632962830) (S 8 (E 1 667799880143345522) F)) (S 8 (S 18 (H 8848227647) F) F))) (S 6 (S 16 (H 6632962830) (S 8 (S 18 (H 8828446726) F) F)) F))) (S 6 (S 16 (H 6632962830) (S 8 (S 18 (H 8828446726) (S 9 (S 19 (H 9939556736) F) F)) F)) (S 8 (S 9 (S 18 (S 19 (H 8886792992) F) F) F) F)))) (S 6 (S 16 (H 6632962830) (S 8 (S 18 (H 8828446726) (S 9 (S 19 (H 9969338568) (S 7 (S 17 (H 7747885941) F) F)) F)) (S 7 (S 9 (S 17 (H 7757449819) F) F) F))) (S 7 (S 8 (S 18 (H 8848227647) (S 17 (H 7747885941) F)) F) F)))) (S 5 (S 15 (H 4140752552) (S 7 (S 17 (H 7754974851) (S 8 (S 18 (H 8848227647) (S 6 (S 16 (H 6626883920) (S 9 (S 19 (H 9979558378) F) F)) F)) (S 6 (S 9 (S 16 (H 6636229809) F) F) F))) (S 6 (S 8 (S 18 (H 8828446726) (S 16 (H 6626883920) F)) F) F))) (S 8 (S 18 (S 6 (H 8828446726) (S 7 (H 8848227647) F)) (S 7 (S 17 (H 7747885941) (S 6 (S 16 (H 6626883920) F) F)) F)) (S 9 (S 7 (S 17 (H 7757449819) F) F) F)))))) (S 7 (S 14 (H 4414772850) (S 17 (S 5 (H 7754974851) (S 9 (H 7757449819) (S 8 (H 7747885941) F))) (S 5 (S 15 (H 5515773940) (S 3 (S 13 (H 3303556912) (S 9 (S 19 (H 9959337657) (S 6 (S 16 (H 6636992830) (S 8 (S 18 (H 8878449279) F) F)) F)) (S 6 (S 8 (S 16 (H 6626338908) F) F) F))) (S 8 (S 9 (S 18 (H 8878449279) (S 19 (H 9979558378) F)) F) F))) (S 9 (S 8 (S 18 (H 8878449279) (S 6 (S 19 (H 9989667387) (S 3 (S 16 (H 6626338908) F) F)) F)) (S 3 (S 6 (S 16 (H 6636992830) F) F) F)) (S 6 (S 3 (S 13 (H 3303665921) F) F) F))))) (S 5 (S 3 (S 15 (H 5515337904) (S 13 (H 3303556912) (S 14 (H 5150743443) (S 6 (S 9 (S 19 (H 9939556736) (S 16 (H 6636992830) F)) F) F)))) (S 14 (S 8 (H 4474518058) (S 15 (H 4140754552) F)) (S 9 (S 15 (H 5575419049) (S 19 (S 8 (S 18 (H 8887694994) F) F) F)) F))) (S 6 (S 3 (S 13 (H 3303665921) (S 16 (S 8 (H 6626338908) F) (S 8 (S 9 (S 19 (H 9969338568) F) F) F))) (S 8 (S 18 (S 16 (H 6662983880) F) F) F)) (S 8 (S 18 (S 14 (H 4442781880) F) F) F))))) (S 3 (S 5 (S 13 (H 3303556912) (S 15 (H 5515337904) (S 2 (S 12 (H 3310225625) (S 6 (S 16 (H 6632962830) (S 9 (S 19 (H 9939556736) (S 8 (S 18 (H 8868229469) (S 7 (S 17 (H 7747558918) F) F)) F)) (S 8 (S 7 (S 17 (H 7747558918) F) F) F))) (S 7 (S 9 (S 19 (H 9959337657) (S 17 (H 7757994851) F)) F) F))) (S 9 (S 19 (S 7 (H 9959337657) (S 6 (H 9939556736) F)) (S 7 (S 17 (H 7757994851) (S 6 (S 16 (H 6636992830) F) F)) F)) (S 8 (S 7 (S 17 (H 7747558918) F) F) F))))) (S 6 (S 13 (H 3303665921) (S 16 (S 2 (H 6632962830) (S 9 (H 6636992830) F)) (S 2 (S 12 (H 2202664831) (S 8 (S 9 (S 18 (H 8868229469) (S 19 (H 9969338568) F)) F) F)) (S 8 (S 9 (S 19 (H 9969338568) F) F) F)))) (S 2 (S 13 (S 9 (H 3363209129) (S 12 (H 2210334632) F)) (S 8 (S 12 (H 2262308138) (S 18 (S 9 (S 19 (H 8886792992) F) F) F)) F)) (S 9 (S 19 (S 13 (H 3353991690) F) F) F)))) (S 7 (S 5 (S 15 (H 5515773940) (S 17 (S 8 (H 7747558918) (S 9 (H 7757994851) F)) (S 8 (S 9 (S 19 (H 9979558378) (S 6 (S 18 (H 8898667297) (S 2 (S 16 (H 6626883920) F) F)) F)) (S 6 (S 2 (S 12 (H 2202664831) F) F) F)) (S 6 (S 2 (S 12 (H 2202664831) F) F) F)))) (S 8 (S 18 (S 17 (H 7774985881) (S 6 (S 9 (H 8898667297) F) F)) (S 6 (S 2 (S 16 (H 6626883920) (S 12 (H 2202664831) F)) F) F)) (S 6 (S 2 (S 12 (H 2202664831) F) F) F))) (S 6 (S 2 (S 12 (H 2202664831) (S 16 (S 9 (H 6636229809) F) (S 9 (S 8 (S 18 (H 8868229469) F) F) F))) (S 16 (S 9 (S 19 (H 6663892990) F) F) F)) (S 9 (S 19 (S 5 (S 15 (H 5553791990) F) F) F) F)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ok10x1 : checkPlan 10 28524695824947432552691204992 plan10x1 0 0 = true := by decide +kernel

theorem cover10 (m : ℕ) (hm : m ∈ cores10) (w : Fin 10 → ℕ)
    (hw : ∀ i, 1 ≤ w i ∧ w i ≤ 3) (hs : ∑ i, w i = 18) : Result 10 m w := by
  simp only [cores10, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact one 10 _ (by decide) w hw hs _ ok10x0
  · exact one 10 _ (by decide) w hw hs _ ok10x1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def plan11x0 : CoverPlan :=
  (S 10 (S 8 (S 19 (H 20746245082) (S 21 (H 25934623907) (S 6 (S 4 (H 15130862538) (S 17 (H 15559419249) (S 9 (H 20318010462) (S 2 (H 20275314655) (S 7 (H 25485613215) (S 1 (S 3 (S 12 (H 2592970987) (S 14 (H 7742925894) (S 5 (S 16 (H 13007311986) (S 0 (H 2378290004) F)) (S 0 (S 11 (H 20168052) F) F)))) (S 5 (S 12 (H 2592971009) (S 16 (H 13007311986) (S 0 (S 11 (H 20168052) F) F))) (S 0 (S 12 (H 2574933484) F) F))) (S 3 (S 0 (S 14 (H 7819843533) (S 11 (H 39480764) (S 5 (S 16 (H 12930406698) F) F))) (S 5 (S 16 (H 12930406698) F) F)) (S 0 (S 5 (S 16 (S 11 (H 2358802855) F) F) F) F)))))))) (S 9 (S 20 (H 23339636004) (S 7 (H 22911562446) (S 5 (H 25697583697) (S 4 (H 25462140455) (S 1 (S 0 (S 11 (H 20168052) (S 12 (H 2574933484) (S 2 (S 13 (H 5149186098) (S 3 (H 2377793421) F)) (S 3 (S 14 (H 7819843533) F) F)))) (S 2 (S 12 (H 2632871576) (S 13 (H 5226277029) (S 3 (S 14 (H 7742925894) F) F))) (S 3 (S 14 (H 7742925894) F) F))) (S 0 (S 3 (S 11 (H 39480764) (S 14 (H 7819843533) (S 2 (S 13 (H 5149186098) F) F))) (S 2 (S 11 (H 20168063) F) F)) (S 3 (S 2 (S 14 (S 13 (H 5184093666) F) F) F) F))))))) (S 4 (S 2 (H 15168470074) (S 15 (H 10372418837) (S 7 (S 5 (H 22930203612) (S 18 (H 18152839497) (S 0 (S 11 (H 20168085) (S 3 (S 1 (H 2377967893) (S 14 (H 7819843533) F)) (S 1 (S 12 (H 2574933484) F) F))) (S 3 (S 14 (H 7778679040) (S 1 (S 12 (H 2592970987) F) F)) F)))) (S 0 (S 11 (H 20168085) (S 1 (S 3 (H 2377967893) (S 12 (H 2574933484) (S 5 (S 16 (H 13007311986) F) F))) (S 3 (S 14 (H 7819843533) (S 5 (S 16 (H 12930406698) F) F)) F))) (S 3 (S 1 (S 12 (H 2592970987) (S 14 (H 7742925894) (S 5 (S 16 (H 13007311986) F) F))) (S 5 (S 14 (H 7778679018) F) F)) (S 1 (S 5 (S 16 (H 13007311986) F) F) F)))))) (S 7 (S 5 (H 22930203612) (S 18 (H 18152839497) (S 3 (S 14 (H 7778679040) (S 1 (S 0 (H 7348444979) (S 12 (H 2592970987) (S 2 (S 13 (H 5226277029) F) F))) (S 0 (S 11 (H 39480764) (S 2 (S 13 (H 5149186098) F) F)) F))) (S 0 (S 2 (S 11 (H 20168063) (S 13 (H 5149186098) (S 1 (S 12 (H 2574933484) F) F))) (S 1 (S 11 (H 20168052) F) F)) (S 1 (S 2 (S 12 (H 2632871576) F) F) F))))) (S 1 (S 12 (S 0 (H 2574933484) (S 3 (H 2592970987) (S 2 (H 2632871576) F))) (S 3 (S 14 (H 7742925894) (S 0 (S 11 (H 20168052) (S 5 (H 2378290004) (S 2 (H 2377793421) F))) (S 5 (S 16 (H 13007311986) (S 2 (H 7308863729) F)) F))) (S 0 (S 11 (H 20168052) (S 2 (S 13 (H 5149186098) (S 5 (H 2377793423) F)) F)) (S 5 (S 16 (H 13007311986) F) F)))) (S 3 (S 0 (S 14 (H 7819843533) (S 11 (H 39480764) (S 2 (S 5 (H 2416767765) F) F))) (S 5 (S 14 (H 7778679018) (S 16 (H 12930406698) F)) F)) (S 0 (S 2 (S 11 (H 20168063) (S 13 (H 5149186098) F)) F) F))))))))) (S 7 (S 18 (H 18152839497) (S 21 (H 25933026816) (S 9 (S 20 (H 23304848493) (S 5 (H 17724443826) (S 3 (H 22868734881) (S 6 (H 25699180887) (S 0 (S 2 (S 13 (H 5149186098) (S 11 (H 20168063) (S 4 (S 15 (H 10413571099) (S 1 (H 2378115512) F)) (S 1 (S 12 (H 2574933484) F) F)))) (S 1 (S 11 (H 20168052) (S 12 (H 2574933484) (S 4 (S 15 (H 10413571099) F) F))) (S 4 (S 11 (H 20168085) F) F))) (S 2 (S 1 (S 13 (H 5226277029) (S 12 (H 2632871576) (S 4 (S 15 (H 10336665691) F) F))) (S 4 (S 15 (H 10336665691) F) F)) (S 4 (S 1 (S 12 (S 15 (H 2592474415) F) F) F) F))))))) (S 3 (S 5 (H 17723237740) (S 14 (H 7778679040) (S 0 (S 1 (H 7348444979) (S 11 (H 39480764) (S 4 (S 2 (H 4736060805) (S 15 (H 10413571099) (S 6 (S 17 (H 15524148915) F) F))) (S 6 (S 17 (H 15559419271) (S 2 (S 13 (H 5149186098) F) F)) F)))) (S 6 (S 17 (H 15559419271) (S 2 (S 4 (H 15129496612) (S 13 (H 5184939244) (S 1 (S 12 (H 2632871576) F) F))) (S 1 (S 12 (H 2592970987) (S 4 (S 15 (H 10372418815) F) F)) F))) (S 1 (S 12 (H 2592970987) (S 2 (S 4 (H 2611813945) F) F)) (S 2 (S 4 (S 13 (H 5184939222) F) F) F)))))) (S 6 (S 17 (H 15559419271) (S 2 (S 4 (H 15129496612) (S 13 (H 5184939244) (S 1 (S 0 (H 4755053925) (S 12 (H 2632871576) (S 5 (S 16 (H 13007311986) F) F))) (S 5 (S 16 (H 12965998892) (S 0 (S 11 (H 20168063) F) F)) F)))) (S 4 (S 15 (H 10372418815) (S 0 (S 1 (H 4794028157) (S 11 (H 20168085) (S 5 (S 16 (H 12965998892) F) F))) (S 5 (S 16 (H 12965998892) (S 1 (S 12 (H 2592971009) F) F)) F))) (S 5 (S 16 (H 12965998892) (S 1 (S 0 (H 7387418991) F) F)) (S 1 (S 0 (S 12 (H 2574933484) F) F) F))))) (S 5 (S 16 (H 12965998892) (S 1 (S 0 (H 7387418991) (S 12 (H 2592971009) (S 2 (S 13 (H 5226277029) (S 4 (S 15 (H 10336665691) F) F)) F))) (S 0 (S 2 (S 11 (H 20168063) (S 13 (H 5149186098) (S 4 (S 15 (H 10413571099) F) F))) (S 4 (S 11 (H 20168085) F) F)) (S 2 (S 4 (S 13 (H 5184939222) F) F) F)))) (S 2 (S 0 (S 13 (H 5149186098) (S 11 (H 20168063) (S 4 (S 15 (H 10413571099) (S 1 (H 2378115512) F)) F))) (S 4 (S 13 (H 5184939222) (S 15 (H 10336665691) F)) F)) (S 0 (S 4 (S 11 (H 20168085) (S 15 (H 10413571099) F)) F) F)))))))) (S 6 (S 17 (H 15559419271) (S 21 (H 25934623885) (S 4 (S 2 (H 15129496612) (S 9 (H 20355950998) (S 15 (H 10372418815) (S 0 (S 1 (H 4794028157) (S 11 (H 20168085) (S 3 (S 14 (H 7819843533) (S 5 (S 16 (H 12930406698) F) F)) F))) (S 1 (S 3 (S 14 (H 7742925894) (S 12 (H 2592970987) (S 5 (S 16 (H 13007311986) F) F))) (S 5 (S 16 (H 13007311986) F) F)) (S 3 (S 5 (S 14 (H 7778679018) F) F) F)))))) (S 2 (S 13 (H 5184939244) (S 1 (S 0 (H 4755053925) (S 12 (H 2632871576) (S 5 (S 3 (H 7308863729) (S 16 (H 13007311986) (S 9 (S 20 (H 23362786541) F) F))) (S 3 (S 14 (H 7742925894) (S 9 (S 20 (H 23339636026) F) F)) F)))) (S 0 (S 11 (H 20168063) (S 3 (S 5 (H 2416767765) (S 14 (H 7819843533) (S 9 (S 20 (H 23339636026) F) F))) (S 9 (S 20 (H 23339636026) (S 5 (S 16 (H 12965998914) F) F)) F))) (S 9 (S 20 (H 23339636026) (S 5 (S 3 (H 17762211202) F) F)) (S 5 (S 3 (S 14 (H 7778679018) F) F) F))))) (S 9 (S 20 (H 23339636026) (S 5 (S 3 (H 17762211202) (S 16 (H 12965998914) (S 1 (S 12 (H 2592971009) (S 0 (S 11 (H 20168052) F) F)) F))) (S 0 (S 1 (S 11 (H 20168052) (S 12 (H 2574933484) (S 3 (S 14 (H 7819843533) F) F))) (S 3 (S 11 (H 39480764) F) F)) (S 3 (S 1 (S 12 (H 2592970987) F) F) F)))) (S 1 (S 3 (S 14 (H 7742925894) (S 12 (H 2592970987) (S 5 (S 16 (H 13007311986) (S 0 (H 2378290004) F)) F))) (S 0 (S 12 (H 2574933484) (S 11 (H 20168052) F)) F)) (S 3 (S 0 (S 14 (H 7819843533) (S 11 (H 39480764) F)) F) F))))))) (S 9 (S 20 (H 23339636026) (S 21 (H 25933026838) (S 5 (S 3 (H 17762211202) (S 16 (H 12965998914) (S 1 (S 12 (H 2592971009) (S 0 (S 2 (H 2377793423) (S 11 (H 20168052) (S 4 (S 15 (H 10413571099) F) F))) (S 2 (S 13 (H 5226277029) (S 4 (S 15 (H 10336665691) F) F)) F))) (S 4 (S 2 (S 15 (H 10336665691) (S 13 (H 5184939222) (S 0 (S 11 (H 20168063) F) F))) (S 0 (S 15 (H 10413571099) F) F)) (S 0 (S 2 (S 11 (H 20168063) F) F) F))))) (S 0 (S 11 (S 1 (H 20168052) (S 2 (H 20168063) (S 4 (H 20168085) F))) (S 2 (S 13 (H 5149186098) (S 1 (S 12 (H 2574933484) (S 3 (H 2377793421) (S 4 (H 2378115512) F))) (S 4 (S 15 (H 10413571099) (S 3 (H 4736060805) F)) F))) (S 1 (S 12 (H 2574933484) (S 3 (S 14 (H 7819843533) (S 4 (H 2377967893) F)) F)) (S 3 (S 14 (H 7819843533) F) F)))) (S 1 (S 2 (S 12 (H 2632871576) (S 13 (H 5226277029) (S 4 (S 3 (H 2611813945) F) F))) (S 3 (S 12 (H 2592970987) (S 14 (H 7742925894) F)) F)) (S 2 (S 4 (S 13 (H 5184939222) (S 15 (H 10336665691) F)) F) F)))))) (S 0 (S 1 (S 11 (H 20168052) (S 12 (H 2574933484) (S 3 (S 14 (H 7819843533) (S 2 (H 2377793421) (S 5 (H 2378290004) (S 4 (H 2377967893) F)))) (S 2 (S 13 (H 5149186098) (S 4 (H 2378115512) (S 5 (H 2377793423) F))) (S 4 (S 15 (H 10413571099) (S 5 (S 16 (H 13007311986) F) F)) F))))) (S 11 (S 3 (H 39480764) (S 4 (H 20168085) (S 2 (H 20168063) F))) (S 3 (S 14 (H 7819843533) (S 2 (S 4 (H 4736060805) (S 5 (H 2416767765) F)) (S 4 (S 15 (H 10413571099) (S 5 (S 16 (H 12930406698) F) F)) F))) (S 4 (S 15 (H 10413571099) (S 2 (S 13 (H 5149186098) (S 5 (S 16 (S 21 (H 17685469495) F) F) F)) F)) (S 2 (S 13 (H 5149186098) F) F))))) (S 1 (S 12 (S 3 (H 2592970987) (S 2 (H 2632871576) (S 5 (H 2592971009) F))) (S 2 (S 13 (H 5226277029) (S 3 (S 5 (H 7308863729) (S 4 (H 2611813945) F)) (S 5 (S 16 (H 13007311986) (S 4 (S 15 (H 10336665691) F) F)) F))) (S 5 (S 16 (H 13007311986) (S 3 (S 14 (H 7742925894) (S 4 (S 21 (S 15 (H 15091888218) F) F) F)) F)) (S 3 (S 14 (H 7742925894) F) F)))) (S 4 (S 2 (S 15 (H 10336665691) (S 13 (H 5184939222) (S 5 (S 3 (S 16 (H 12930406698) (S 14 (H 7778679018) F)) F) F))) (S 21 (S 15 (H 15091888218) (S 5 (S 16 (H 17685469495) F) F)) (S 3 (S 5 (S 16 (H 12930406698) F) F) F))) (S 5 (S 3 (S 16 (H 12930406698) (S 14 (H 7778679018) F)) F) F)))))))) (S 1 (S 0 (S 11 (H 20168052) (S 12 (H 2574933484) (S 2 (S 4 (H 2378115512) (S 13 (H 5149186098) (S 3 (H 2377793421) (S 5 (H 2377793423) (S 6 (H 4755053925) (S 9 (S 8 (S 20 (H 23339636004) (S 19 (H 20746245071) (S 7 (S 18 (H 18152839486) F) F))) (S 7 (S 18 (H 18152839486) F) F)) (S 7 (S 8 (S 19 (S 18 (H 22872266002) F) F) F) F))))))) (S 3 (S 14 (H 7819843533) (S 5 (H 2378290004) (S 4 (H 2377967893) (S 7 (H 7348444979) (S 8 (S 6 (S 19 (H 20711296608) (S 17 (H 15559419249) (S 9 (S 20 (H 23339636004) F) F))) (S 9 (S 19 (H 20746245071) F) F)) (S 9 (S 6 (S 17 (S 20 (H 20278875069) F) F) F) F)))))) (S 4 (S 6 (H 4794028157) (S 15 (H 10413571099) (S 5 (S 7 (H 7387418991) (S 16 (H 13007311986) (S 9 (S 20 (H 23362786541) (S 8 (S 19 (H 20788533916) F) F)) F))) (S 8 (S 19 (H 20788533916) (S 9 (S 20 (H 23339636004) (S 7 (S 18 (H 18152839486) F) F)) F)) (S 7 (S 9 (S 18 (H 18152839486) F) F) F))))) (S 5 (S 7 (H 7387418991) (S 16 (H 13007311986) (S 9 (S 20 (H 23362786541) (S 8 (S 19 (H 20746245071) (S 6 (S 17 (H 15559419249) F) F)) F)) (S 8 (S 6 (S 19 (H 20711296608) F) F) F)))) (S 9 (S 8 (S 20 (H 23339636004) (S 19 (H 20746245071) (S 6 (S 7 (H 25484969044) F) F))) (S 7 (S 20 (H 23304848493) (S 18 (H 18152839486) F)) F)) (S 8 (S 6 (S 19 (H 20711296608) (S 17 (H 15559419249) F)) F) F)))))))) (S 5 (S 16 (H 13007311986) (S 12 (H 2592971009) (S 3 (S 14 (H 7742925894) (S 7 (H 7349639154) (S 2 (H 7308863729) (S 9 (H 12535754163) (S 8 (S 6 (S 17 (H 15559419249) (S 19 (H 20711296608) (S 4 (S 15 (H 10372418815) F) F))) (S 4 (S 15 (H 10372418837) F) F)) (S 4 (S 6 (S 17 (H 15524148915) F) F) F)))))) (S 9 (S 7 (H 17681894297) (S 20 (H 23362786541) (S 2 (S 13 (H 5226277029) (S 4 (S 6 (H 9900831964) (S 15 (H 10336665691) (S 8 (S 19 (H 20788533916) F) F))) (S 8 (S 19 (H 20746245071) (S 6 (S 17 (H 15601052993) F) F)) F))) (S 8 (S 19 (H 20746245071) (S 6 (S 4 (H 20316977536) F) F)) (S 6 (S 4 (S 15 (H 10372418815) F) F) F))))) (S 2 (S 13 (H 5226277029) (S 4 (S 6 (H 9900831964) (S 15 (H 10336665691) (S 8 (S 19 (H 20788533916) (S 7 (S 18 (H 18117730082) F) F)) F))) (S 6 (S 17 (H 15601052993) (S 8 (S 19 (H 20711296608) (S 7 (S 18 (H 18117730082) F) F)) F)) (S 7 (S 18 (H 18117730082) F) F)))) (S 7 (S 18 (H 18117730082) (S 8 (S 4 (S 15 (H 10372418837) (S 19 (H 20788533916) (S 6 (S 17 (H 15524148915) F) F))) (S 6 (S 17 (H 15559419249) F) F)) (S 4 (S 6 (S 17 (H 15524148915) F) F) F))) (S 6 (S 4 (S 17 (H 15524148915) (S 15 (H 10372418815) F)) F) F))))))) (S 2 (S 13 (H 5226277029) (S 12 (H 2632871576) (S 4 (S 6 (H 9900831964) (S 3 (H 2611813945) (S 15 (H 10336665691) (S 8 (S 19 (H 20788533916) (S 9 (S 20 (H 23339636004) (S 7 (S 18 (H 18152839486) F) F)) F)) (S 9 (S 7 (S 18 (H 18152839486) F) F) F))))) (S 3 (S 14 (H 7742925894) (S 7 (S 9 (H 12574727735) (S 18 (H 18194794120) (S 6 (S 17 (H 15601052993) (S 8 (S 19 (H 20711296608) F) F)) F))) (S 6 (S 17 (H 15601052993) (S 8 (S 19 (H 20711296608) (S 9 (S 20 (H 23339636004) F) F)) F)) (S 8 (S 9 (S 20 (H 23339636004) F) F) F)))) (S 6 (S 17 (H 15601052993) (S 8 (S 19 (H 20711296608) (S 9 (S 7 (H 25484969044) F) F)) (S 7 (S 9 (S 18 (H 18152839486) F) F) F))) (S 9 (S 7 (S 20 (H 23304848493) (S 18 (H 18152839486) F)) F) F)))))) (S 3 (S 14 (H 7742925894) (S 12 (H 2592970987) (S 7 (S 9 (H 12574727735) (S 18 (H 18194794120) (S 6 (S 4 (S 15 (H 10372418815) (S 17 (H 15524148915) (S 8 (S 19 (H 20788533916) F) F))) (S 8 (S 17 (H 15559419249) F) F)) (S 4 (S 8 (S 15 (H 10372418837) F) F) F)))) (S 8 (S 19 (S 6 (H 20711296608) (S 4 (H 20788533916) F)) (S 6 (S 17 (H 15559419249) (S 4 (S 15 (H 10372418815) (S 9 (H 20316977536) F)) F)) (S 4 (S 15 (H 10372418837) F) F))) (S 6 (S 4 (S 17 (H 15524148915) (S 15 (H 10372418815) F)) F) F))))) (S 8 (S 19 (S 6 (H 20711296608) (S 9 (H 20746245071) (S 4 (H 20788533916) F))) (S 9 (S 20 (H 23339636004) (S 6 (S 4 (H 20316977536) (S 7 (H 25484969044) F)) (S 7 (S 18 (H 18152839486) (S 4 (S 15 (H 10372418837) F) F)) F))) (S 4 (S 15 (H 10372418837) (S 6 (S 17 (H 15524148915) (S 7 (S 18 (S 12 (H 7310664834) F) F) F)) F)) (S 6 (S 17 (H 15559419249) F) F)))) (S 4 (S 6 (S 15 (H 10372418815) (S 17 (H 15524148915) (S 7 (S 9 (S 18 (H 18152839486) (S 20 (H 23304848493) F)) F) F))) (S 12 (S 15 (H 2592474415) (S 7 (S 18 (H 7310664834) F) F)) (S 7 (S 9 (S 20 (H 23304848493) F) F) F))) (S 7 (S 9 (S 18 (H 18152839486) (S 20 (H 23304848493) F)) F) F))))))) (S 4 (S 8 (S 15 (H 10372418837) (S 19 (H 20788533916) (S 6 (S 17 (H 15524148915) (S 2 (H 9943378951) (S 9 (H 20316977536) (S 0 (H 15088312888) (S 5 (S 7 (S 18 (H 18117730082) (S 16 (H 12965998892) (S 3 (S 14 (H 7778679018) F) F))) (S 3 (S 16 (H 12930406698) F) F)) (S 7 (S 3 (S 14 (H 7778679040) F) F) F)))))) (S 0 (S 2 (H 9942011725) (S 11 (H 20168085) (S 9 (S 20 (H 23339636004) (S 5 (S 7 (H 22910717211) (S 16 (H 12965998914) (S 3 (S 14 (H 7819843533) F) F))) (S 3 (S 14 (H 7819843533) (S 7 (S 18 (H 18194794120) F) F)) F))) (S 3 (S 14 (H 7819843533) (S 5 (S 7 (H 12494571760) F) F)) (S 5 (S 7 (S 18 (H 18117730082) F) F) F))))) (S 9 (S 20 (H 23339636004) (S 5 (S 7 (H 22910717211) (S 16 (H 12965998914) (S 3 (S 14 (H 7778679018) (S 2 (S 13 (H 5184939222) F) F)) F))) (S 7 (S 18 (H 18152839486) (S 3 (S 14 (H 7778679040) (S 2 (S 13 (H 5184939222) F) F)) F)) (S 2 (S 13 (H 5184939222) F) F)))) (S 2 (S 13 (H 5184939222) (S 3 (S 7 (S 14 (H 7778679040) (S 18 (H 18194794120) (S 5 (S 16 (H 12930406698) F) F))) (S 5 (S 16 (H 12930406698) F) F)) (S 7 (S 5 (S 16 (H 12965998892) F) F) F))) (S 5 (S 3 (S 14 (H 7778679018) (S 16 (H 12930406698) F)) F) F))))))) (S 0 (S 11 (H 20168085) (S 15 (H 10413571099) (S 2 (S 13 (H 5149186098) (S 3 (H 4736060805) (S 6 (H 4755899358) (S 7 (S 9 (S 18 (H 18152839486) (S 20 (H 23304848493) (S 5 (S 16 (H 12965998892) F) F))) (S 5 (S 16 (H 12965998892) F) F)) (S 9 (S 5 (S 16 (H 12965998914) F) F) F))))) (S 3 (S 14 (H 7819843533) (S 7 (S 5 (H 12494571760) (S 18 (H 18194794120) (S 6 (S 17 (H 15524148915) (S 9 (S 20 (H 23304848493) F) F)) F))) (S 5 (S 16 (H 12930406698) (S 9 (S 20 (H 23362786541) (S 6 (S 17 (H 15524148915) F) F)) F)) (S 6 (S 17 (H 15524148915) F) F)))) (S 6 (S 17 (H 15524148915) (S 7 (S 9 (S 20 (H 23304848493) (S 18 (H 18152839486) (S 5 (S 16 (H 12965998892) F) F))) (S 5 (S 18 (H 18117730082) F) F)) (S 9 (S 5 (S 16 (H 12965998914) F) F) F))) (S 5 (S 9 (S 20 (H 23362786541) (S 16 (H 12965998914) F)) F) F)))))) (S 2 (S 13 (H 5184939222) (S 15 (H 10336665691) (S 6 (S 17 (H 15601052993) (S 7 (S 5 (S 16 (H 12965998892) (S 18 (H 18117730082) (S 3 (S 14 (H 7778679018) (S 9 (H 12537120079) F)) (S 9 (S 20 (H 23362786541) F) F)))) (S 3 (S 18 (H 18194794120) (S 14 (H 7778679040) (S 9 (S 20 (H 23304848493) F) F))) (S 9 (S 20 (H 23304848493) F) F))) (S 5 (S 9 (S 16 (H 12965998914) (S 20 (H 23362786541) (S 3 (S 14 (H 7778679018) F) F))) (S 3 (S 14 (H 7778679018) F) F)) (S 9 (S 3 (S 20 (S 14 (H 12498145759) F) F) F) F)))) (S 5 (S 7 (S 16 (H 12965998892) (S 18 (H 18117730082) (S 9 (S 20 (H 23362786541) (S 3 (H 12537120079) F)) F))) (S 3 (S 16 (H 12930406698) (S 14 (H 7778679018) F)) F)) (S 7 (S 3 (S 18 (H 18194794120) (S 14 (H 7778679040) F)) F) F))))) (S 6 (S 17 (H 15524148915) (S 15 (H 10372418815) (S 5 (S 7 (S 18 (H 18117730082) (S 16 (H 12965998892) (S 9 (S 20 (H 23362786541) (S 3 (H 12537120079) F)) F))) (S 9 (S 16 (H 12965998914) (S 20 (H 23362786541) F)) F)) (S 7 (S 9 (S 18 (H 18152839486) (S 20 (H 23304848493) F)) F) F)))) (S 7 (S 5 (S 16 (H 12965998892) (S 18 (H 18117730082) (S 3 (S 14 (H 7778679018) (S 9 (H 12537120079) F)) F))) (S 9 (S 18 (H 18152839486) (S 20 (H 23304848493) F)) F)) (S 5 (S 3 (S 16 (H 12930406698) (S 14 (H 7778679018) F)) F) F)))))) (S 7 (S 9 (S 20 (H 23304848493) (S 18 (H 18152839486) (S 5 (S 16 (H 12965998892) (S 3 (H 12537120079) (S 8 (H 22910717211) (S 2 (S 0 (S 13 (H 5149186098) (S 11 (H 20168063) (S 6 (S 17 (H 15601052993) F) F))) (S 6 (S 13 (H 5184939244) F) F)) (S 6 (S 0 (S 11 (S 17 (H 4716925038) F) F) F) F))))) (S 8 (S 6 (H 25484969044) (S 19 (H 20746245071) (S 3 (S 14 (H 7778679040) (S 0 (S 11 (H 39480764) (S 2 (S 13 (H 5149186098) F) F)) F)) (S 2 (S 0 (S 11 (H 20168063) F) F) F)))) (S 3 (S 14 (H 7778679040) (S 0 (S 11 (H 39480764) (S 2 (S 13 (H 5149186098) (S 6 (S 17 (H 15601052993) F) F)) F)) (S 2 (S 6 (S 13 (H 5184939244) F) F) F))) (S 2 (S 6 (S 13 (H 5184939244) (S 17 (H 15601052993) F)) F) F)))))) (S 3 (S 14 (H 7778679040) (S 18 (H 18194794120) (S 5 (S 16 (H 12930406698) (S 0 (H 12494571760) (S 6 (S 8 (S 17 (H 15559419249) (S 19 (H 20711296608) (S 2 (S 13 (H 5184939244) F) F))) (S 2 (S 13 (H 5184939244) F) F)) (S 2 (S 8 (S 13 (S 19 (H 9904404631) F) F) F) F)))) (S 0 (S 11 (H 39480764) (S 2 (S 13 (H 5149186098) (S 6 (S 8 (H 9980985517) F) F)) (S 8 (S 6 (S 17 (H 15559419249) F) F) F))) (S 6 (S 8 (S 17 (H 15559419249) (S 19 (H 20711296608) F)) F) F))))) (S 5 (S 18 (H 18117730082) (S 16 (H 12965998892) (S 2 (S 6 (S 17 (H 15601052993) (S 13 (H 5184939244) (S 0 (S 8 (H 9980985517) F) F))) (S 0 (S 13 (H 5149186098) (S 11 (H 20168063) F)) F)) (S 6 (S 8 (S 17 (H 15559419249) (S 19 (H 20711296608) F)) F) F)))) (S 6 (S 2 (S 17 (H 15601052993) (S 13 (H 5184939244) (S 8 (S 0 (H 9980985517) F) F))) (S 8 (S 19 (H 20711296608) (S 17 (H 15559419249) F)) F)) (S 2 (S 0 (S 13 (H 5149186098) (S 11 (H 20168063) F)) F) F))))) (S 0 (S 2 (S 11 (H 20168063) (S 13 (H 5149186098) (S 6 (S 8 (H 9980985517) (S 17 (H 15601052993) (S 3 (S 5 (H 2416767765) (S 14 (H 7819843533) F)) (S 5 (S 9 (S 16 (H 12965998914) F) F) F)))) (S 3 (S 5 (H 2416767765) (S 14 (H 7819843533) (S 8 (S 9 (S 19 (H 20746245071) F) F) F))) (S 9 (S 5 (S 20 (H 23362786541) (S 16 (H 12965998914) F)) F) F))))) (S 3 (S 14 (H 7819843533) (S 11 (H 39480764) (S 5 (S 16 (H 12930406698) (S 9 (S 20 (H 23362786541) (S 8 (S 19 (H 20746245071) (S 6 (S 17 (H 15559419249) F) F)) F)) (S 6 (S 8 (S 17 (H 15559419249) F) F) F))) (S 8 (S 6 (S 19 (H 20711296608) (S 17 (H 15559419249) F)) F) F)))) (S 9 (S 8 (S 20 (H 23339636004) (S 19 (H 20746245071) (S 6 (S 17 (H 15559419249) (S 5 (S 16 (H 12965998914) F) F)) F))) (S 5 (S 16 (H 12965998914) (S 20 (H 23362786541) F)) F)) (S 6 (S 8 (S 17 (H 15559419249) (S 19 (H 20711296608) F)) F) F)))) (S 9 (S 8 (S 20 (H 23339636004) (S 19 (H 20746245071) (S 6 (S 17 (H 15559419249) (S 5 (S 16 (H 12965998914) (S 3 (S 14 (H 7778679018) (S 2 (S 13 (H 5184939244) F) F)) F)) (S 2 (S 13 (H 5184939244) F) F))) (S 5 (S 16 (H 12965998914) (S 3 (S 14 (H 7778679018) F) F)) F)))) (S 5 (S 16 (H 12965998914) (S 20 (H 23362786541) (S 3 (S 14 (H 7778679018) (S 6 (S 2 (S 17 (H 15601052993) F) F) F)) F))) (S 6 (S 2 (S 17 (H 15601052993) (S 13 (H 5184939244) F)) F) F))) (S 6 (S 2 (S 17 (H 15601052993) (S 13 (H 5184939244) (S 8 (S 19 (H 20711296608) (S 5 (S 3 (S 16 (H 12930406698) F) F) F)) F))) (S 8 (S 19 (H 20711296608) (S 17 (H 15559419249) F)) F)) (S 3 (S 5 (S 14 (H 7778679018) (S 16 (H 12930406698) F)) F) F))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ok11x0 : checkPlan 11 19485704522121043444085448349714304 plan11x0 0 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def plan11x1 : CoverPlan :=
  (S 2 (S 4 (S 0 (H 5165452050) (S 1 (H 5165452051) (S 6 (H 10455956693) (S 8 (H 10455956695) (S 3 (H 5165452053) (S 10 (H 10455956697) (S 15 (H 10336665691) (S 13 (H 5165452052) (S 5 (S 9 (S 7 (H 13049536716) F) F) F))))))))) (S 3 (S 0 (H 5147414539) (S 5 (H 7737933117) (S 1 (H 5165452020) (S 13 (H 5165422771) (S 14 (H 7737903835) (S 7 (S 9 (S 10 (H 18190928843) (S 18 (H 12576130721) (S 20 (H 12576130743) (S 6 (S 17 (H 15552089978) (S 8 (S 19 (H 9982388405) F) F)) F)))) (S 6 (S 17 (H 15552089978) (S 18 (H 18144058213) (S 8 (S 10 (H 15597187836) F) F))) (S 10 (S 18 (H 18117744524) (S 8 (S 19 (H 20672334486) F) F)) F))) (S 8 (S 6 (S 10 (H 15597187836) (S 19 (H 9982388405) (S 17 (H 9982388383) F))) (S 9 (S 19 (H 20737129587) (S 20 (H 23329097822) F)) F)) (S 10 (S 6 (S 17 (H 15524177999) (S 9 (S 21 (H 25878781770) F) F)) F) F)))))))) (S 1 (S 0 (H 5165452017) (S 12 (H 2593118597) (S 13 (H 5165422769) (S 6 (S 8 (H 10020132788) (S 17 (H 9900861246) (S 9 (S 20 (H 23264329062) (S 5 (S 16 (H 13046286326) (S 7 (H 13049536716) (S 10 (H 13049536719) F))) (S 7 (S 18 (H 22475738099) (S 10 (S 21 (H 25858945523) F) F)) F))) (S 5 (S 16 (H 13046286326) (S 7 (S 10 (H 13013944547) F) F)) (S 10 (S 7 (S 18 (H 18117744524) F) F) F))))) (S 9 (S 20 (H 23264329062) (S 5 (S 16 (H 13046286326) (S 7 (H 13049536716) (S 10 (H 13049536719) F))) (S 8 (S 19 (H 20670763867) (S 10 (S 21 (H 25898268609) (S 7 (S 18 (H 18117744524) F) F)) F)) (S 7 (S 18 (H 22475738099) F) F)))) (S 5 (S 16 (H 13046286326) (S 7 (S 10 (H 13013944547) (S 18 (H 13013944544) F)) (S 8 (S 19 (H 20670763867) F) F))) (S 8 (S 19 (H 20670763867) (S 7 (S 10 (S 18 (H 18117744524) F) F) F)) F))))))) (S 0 (S 11 (H 20168063) (S 13 (H 5165422768) (S 6 (S 8 (H 9980985517) (S 17 (H 15522431669) (S 7 (S 18 (H 18115996864) (S 5 (S 16 (H 13007297455) (S 9 (H 13049536716) (S 10 (H 13013944547) F))) (S 9 (S 20 (H 17720896589) (S 10 (S 21 (H 25858945523) F) F)) F))) (S 5 (S 16 (H 13007297455) (S 9 (S 10 (H 13049536719) F) F)) (S 9 (S 10 (S 21 (H 25878781770) F) F) F))))) (S 5 (S 16 (H 13007297455) (S 7 (S 18 (H 18115996864) (S 9 (H 13049536716) (S 10 (H 13013944547) F))) (S 9 (S 10 (H 13049536719) (S 20 (H 13049536718) F)) (S 8 (S 19 (H 9902338919) F) F)))) (S 7 (S 18 (H 18115996864) (S 9 (S 20 (H 17720896589) (S 8 (S 19 (H 9902338919) (S 10 (S 21 (H 25859120349) F) F)) F)) (S 8 (S 19 (H 9902338919) F) F))) (S 8 (S 19 (H 9902338919) (S 9 (S 10 (S 21 (H 25898268609) F) F) F)) F)))))) (S 6 (S 13 (H 5184939244) (S 8 (S 10 (H 15597187836) (S 19 (H 9982388405) (S 17 (H 9982388383) (S 9 (S 7 (S 5 (H 13049536716) (S 20 (H 23362786565) F)) (S 5 (S 20 (H 13049536718) F) F)) (S 5 (S 7 (S 16 (H 12965998892) F) F) F))))) (S 7 (S 17 (H 15552089978) (S 5 (S 9 (H 13049536716) (S 10 (H 13013944547) F)) (S 10 (S 21 (H 25858945523) (S 18 (H 18117744524) F)) F))) (S 10 (S 17 (H 15524177999) (S 9 (S 5 (H 13049536719) F) F)) (S 9 (S 5 (S 20 (H 13049536718) F) F) F))))) (S 8 (S 13 (H 5186388966) (S 9 (S 19 (H 20737129587) (S 5 (S 7 (H 13049536716) (S 10 (H 13049536719) F)) (S 10 (S 21 (H 25898268609) (S 20 (H 23265901011) F)) F))) (S 10 (S 19 (H 20672334486) (S 7 (S 5 (H 13013944547) F) F)) (S 7 (S 5 (S 16 (H 12965998892) F) F) F)))) (S 5 (S 7 (S 9 (H 13049536716) (S 10 (H 13013944547) F)) (S 9 (S 10 (H 13049536719) F) F)) (S 10 (S 7 (S 18 (H 18117744524) (S 9 (S 21 (H 25912296151) F) F)) F) F)))))))) (S 5 (S 3 (S 7 (H 13049536650) (S 1 (H 7737933116) (S 0 (H 7737933115) (S 9 (H 13049536652) (S 10 (H 13049536653) (S 14 (H 7737934448) (S 16 (H 12930406698) (S 4 (S 6 (S 8 (H 10455956759) F) F) F)))))))) (S 9 (S 7 (H 13049536716) (S 10 (H 13049536719) (S 16 (H 12965998914) (S 20 (H 13049536718) (S 1 (S 12 (H 2593293111) (S 0 (H 7387421655) (S 8 (S 19 (H 20670763867) (S 4 (S 15 (H 10452559970) (S 6 (H 10455956759) F)) F)) (S 4 (S 15 (H 10452559970) F) F)))) (S 0 (S 11 (H 20342577) (S 6 (S 17 (H 15522431669) (S 8 (S 19 (H 15127316512) (S 4 (H 10455956759) F)) F)) (S 4 (S 15 (H 10413571099) F) F))) (S 4 (S 6 (S 8 (H 10455956759) F) F) F))))))) (S 7 (S 10 (H 13013944547) (S 16 (H 12965998892) (S 18 (H 13013944544) (S 0 (S 11 (H 20342577) (S 1 (H 7171464241) (S 6 (S 17 (H 15522431669) (S 4 (S 15 (H 10413571099) (S 8 (H 10455956759) F)) F)) (S 4 (S 15 (H 10413571099) F) F)))) (S 1 (S 12 (H 2593293111) (S 8 (S 19 (H 20670763867) (S 4 (S 15 (H 10452559970) (S 6 (H 10455956759) F)) F)) (S 4 (S 15 (H 10452559970) F) F))) (S 4 (S 8 (S 6 (H 10455956759) F) F) F)))))) (S 0 (S 11 (H 20342577) (S 16 (H 13007297455) (S 4 (S 15 (H 10413571099) (S 6 (S 17 (H 15522431669) (S 8 (H 10455956759) (S 1 (H 4794028157) F))) (S 1 (S 12 (H 2574759245) (S 8 (H 5009985571) F)) (S 8 (S 10 (H 10455956763) F) F)))) (S 1 (S 12 (H 2574759245) (S 6 (S 17 (H 15522431669) (S 8 (S 19 (H 20670763867) (S 10 (S 21 (H 25891197248) F) F)) F)) (S 8 (S 19 (H 20670763867) F) F))) (S 6 (S 17 (H 15522431669) (S 8 (S 19 (H 15127316512) F) F)) F))))) (S 1 (S 12 (H 2593293111) (S 16 (H 13046286326) (S 4 (S 15 (H 10452559970) (S 8 (S 19 (H 20670763867) (S 6 (H 10455956759) F)) (S 6 (S 10 (H 10420364591) F) F))) (S 8 (S 19 (H 20670763867) (S 6 (S 17 (H 19882158022) F) F)) F)))) (S 10 (S 16 (H 12971589025) (S 4 (S 6 (H 10420364591) (S 8 (H 10455956763) F)) (S 6 (S 17 (H 15524177999) F) F))) (S 4 (S 8 (S 6 (H 10455956759) F) F) F))))))) (S 1 (S 0 (S 3 (H 7737933071) (S 11 (H 20168052) (S 12 (H 2574759245) (S 4 (S 15 (H 10413571099) (S 8 (H 5009985571) (S 6 (H 4794028157) (S 7 (S 18 (H 18115996864) (S 9 (S 20 (H 23264329062) (S 10 (S 21 (H 25912296151) F) F)) F)) (S 9 (S 20 (H 23264329062) F) F))))) (S 8 (S 19 (H 20670763867) (S 6 (S 17 (H 15522431669) (S 9 (S 20 (H 23264329062) (S 10 (S 21 (H 25891197248) (S 7 (E 0 1612799511213859066) F)) (S 7 (S 18 (H 18115996864) F) F))) (S 7 (S 18 (H 18115996864) (S 10 (S 21 (H 25858945523) F) F)) F))) (S 9 (S 20 (H 23264329062) (S 7 (S 18 (H 18115996864) (S 10 (S 21 (H 25859120349) F) F)) F)) (S 7 (S 18 (H 18115996864) F) F)))) (S 7 (S 18 (H 18115996864) (S 9 (S 20 (H 23264329062) (S 10 (S 21 (H 25912296151) (S 6 (S 17 (H 15522431669) F) F)) F)) (S 6 (S 17 (H 15522431669) F) F))) (S 6 (S 17 (H 15522431669) (S 9 (S 20 (H 23264329062) F) F)) F))))))) (S 8 (S 12 (H 2614463137) (S 19 (H 20670763867) (S 4 (S 15 (H 10452559970) (S 6 (H 10455956759) (S 10 (H 10455956763) (S 9 (S 20 (H 23264329062) (S 3 (S 14 (H 7737903834) (S 7 (H 12613699435) F)) F)) (S 3 (S 14 (H 7737903834) F) F))))) (S 9 (S 20 (H 23264329062) (S 7 (S 3 (H 12613699435) (S 18 (H 22475738099) (S 10 (S 21 (H 25859120349) (S 6 (S 17 (H 15524177999) F) F)) F))) (S 3 (S 14 (H 7737903834) (S 6 (S 17 (H 19882158022) (S 10 (S 21 (H 25891197248) F) F)) F)) (S 6 (S 17 (H 19882158022) F) F)))) (S 6 (S 17 (H 19882158022) (S 10 (S 21 (H 25891197248) (S 3 (S 14 (H 7737903834) (S 7 (S 18 (H 18117744524) F) F)) F)) (S 3 (S 14 (H 7737903834) F) F))) (S 3 (S 14 (H 7737903834) (S 7 (S 18 (H 12492830813) F) F)) F)))))) (S 9 (S 12 (H 2634124559) (S 20 (H 23264329062) (S 3 (S 14 (H 7737903834) (S 7 (H 12613699435) (S 4 (S 15 (H 10452559970) (S 6 (S 10 (H 10420364591) F) F)) (S 6 (S 10 (S 17 (H 15524177999) F) F) F)))) (S 4 (S 15 (H 10452559970) (S 6 (S 10 (H 10420364591) (S 17 (H 10420364587) F)) (S 7 (S 18 (H 22475738099) F) F))) (S 7 (S 18 (H 22475738099) (S 10 (S 21 (H 25912296151) F) F)) F))))) (S 4 (S 15 (H 10452559970) (S 12 (H 2593118619) (S 6 (S 10 (H 10420364591) (S 17 (H 10420364587) (S 3 (S 14 (H 7737903834) F) F))) (S 3 (S 14 (H 7737903834) (S 7 (S 18 (H 12492830813) F) F)) F)))) (S 3 (S 14 (H 7737903834) (S 12 (H 2593293089) (S 7 (S 18 (H 12492830813) (S 6 (S 10 (S 21 (H 25858945523) F) F) F)) F))) (S 10 (S 7 (S 18 (H 18117744524) (S 6 (S 21 (H 25858945523) F) F)) F) F)))))) (S 4 (S 6 (S 8 (H 10455956759) (S 10 (H 10420364591) (S 17 (H 10420364587) (S 15 (H 10372418815) (S 0 (S 11 (H 20168085) (S 7 (S 18 (H 18115996864) (S 3 (S 14 (H 7737903833) (S 9 (H 12574552164) F)) F)) (S 3 (S 14 (H 7737903833) F) F))) (S 7 (S 3 (S 18 (H 18144058213) (S 14 (H 7776907480) F)) F) F)))))) (S 8 (S 10 (H 10455956763) (S 15 (H 10372418837) (S 19 (H 10455956761) (S 0 (S 11 (H 20168085) (S 3 (S 14 (H 7737903833) (S 9 (S 20 (H 12494308486) (S 7 (H 12574552164) F)) F)) (S 7 (S 18 (H 18115996864) F) F))) (S 9 (S 3 (S 20 (H 23329097822) (S 14 (H 7778357202) F)) F) F))))) (S 0 (S 11 (H 20168085) (S 15 (H 10413571099) (S 7 (S 18 (H 18115996864) (S 3 (S 14 (H 7737903833) (S 9 (H 12574552164) F)) (S 9 (S 20 (H 17720896589) F) F))) (S 3 (S 14 (H 7737903833) (S 9 (S 20 (H 12494308486) F) F)) F)))) (S 10 (S 15 (H 10378008959) (S 9 (S 20 (H 23265901011) (S 7 (S 3 (H 18190928843) F) F)) (S 7 (S 18 (H 18117744524) F) F))) (S 3 (S 14 (S 7 (H 7776907480) F) (S 7 (S 9 (S 18 (H 12576130721) F) F) F)) F))))) (S 7 (S 0 (S 11 (H 59694801) (S 18 (H 18115996864) (S 3 (S 14 (H 7737903833) (S 9 (H 12574552164) (S 6 (S 17 (H 15522431669) (S 10 (S 21 (H 25858945523) (S 8 (S 19 (H 20672334486) F) F)) F)) (S 10 (S 8 (S 19 (H 20672334486) F) F) F)))) (S 6 (S 17 (H 15522431669) (S 10 (S 21 (H 25858945523) (S 8 (S 19 (H 20672334486) (S 9 (S 20 (H 23265901011) F) F)) F)) (S 9 (S 20 (H 17720896589) F) F))) (S 9 (S 20 (H 17720896589) (S 10 (S 21 (H 25912296151) F) F)) F))))) (S 10 (S 18 (H 18117744524) (S 9 (S 3 (H 18190928843) (S 21 (H 25912296151) (S 20 (H 23265901011) (S 6 (S 17 (H 15524177999) F) F)))) (S 8 (S 21 (H 25859120349) (S 19 (H 20672334486) (S 6 (S 17 (H 15524177999) F) F))) (S 6 (S 17 (H 15524177999) F) F)))) (S 3 (S 14 (H 7776907480) (S 9 (S 18 (H 12576130721) (S 20 (H 12576130743) (S 8 (S 6 (S 19 (H 20788533940) F) F) F))) (S 6 (S 18 (H 18144058213) F) F))) (S 9 (S 20 (S 8 (H 23362786565) F) (S 6 (S 18 (H 18214949759) F) F)) F)))) (S 0 (S 6 (S 17 (H 15522431669) (S 11 (H 40033379) (S 8 (S 19 (H 15127316512) (S 3 (S 14 (H 7737903833) (S 9 (S 20 (H 12494308486) (S 10 (S 21 (H 25891197248) F) F)) F)) (S 10 (S 21 (H 25891197248) F) F))) (S 3 (S 14 (H 7737903833) (S 9 (S 20 (H 12494308486) F) F)) F)))) (S 3 (S 14 (H 7737903833) (S 11 (H 20342555) (S 9 (S 20 (H 12494308486) (S 10 (S 8 (S 19 (H 20672334486) F) F) F)) F))) (S 10 (S 8 (S 19 (H 20672334486) (S 9 (S 21 (H 25898268609) F) F)) F) F))) (S 10 (S 9 (S 20 (H 23265901011) (S 8 (S 21 (H 25898268609) (S 19 (H 20672334486) (S 6 (S 17 (H 15524177999) F) F))) (S 6 (S 21 (H 25878781770) F) F))) (S 8 (S 19 (H 20672334486) (S 6 (S 17 (H 15524177999) F) F)) F)) (S 9 (S 3 (S 14 (H 7778357202) (S 8 (S 20 (H 23329097822) F) F)) F) F))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ok11x1 : checkPlan 11 19525040715033025642110652181251840 plan11x1 0 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def plan11x2 : CoverPlan :=
  (S 0 (S 2 (S 1 (H 2377955794) (S 4 (H 4736092858) (S 3 (H 2397456536) (S 5 (H 4736063579) (S 7 (H 4756104211) (S 6 (H 2416769229) (S 9 (H 9922526007) (S 11 (H 20169528) (S 13 (H 5185103045) F))))))))) (S 1 (S 3 (H 2377955805) (S 4 (H 2378116856) (S 5 (H 2378319397) (S 6 (H 2378494978) (S 7 (H 4794029720) (S 8 (H 7367933603) (S 11 (H 20169528) (S 12 (H 2593133501) F)))))))) (S 11 (H 20169528) (S 4 (S 3 (H 7367486401) (S 7 (H 4795078553) (S 5 (H 4736092861) (S 9 (H 10351243769) (S 15 (H 10372060842) (S 6 (S 17 (H 2417469353) (S 8 (S 19 (H 10156157957) F) F)) F)))))) (S 3 (S 6 (H 2417469320) (S 5 (H 2397456539) (S 8 (H 7796651365) (S 14 (H 7778669789) (S 7 (S 18 (H 4795078586) (S 9 (S 20 (H 10138294738) F) F)) F))))) (S 5 (S 7 (H 101969666) (S 6 (H 100372586) (S 16 (H 4736267242) (S 9 (S 8 (S 20 (H 23246067979) (S 19 (H 20652677046) F)) F) F)))) (S 6 (S 17 (H 2417469353) (S 8 (S 19 (H 20652153933) (S 9 (S 20 (H 23246067979) (S 7 (S 18 (H 4795078586) (S 10 (S 21 (H 25897745531) F) F)) F)) (S 7 (S 18 (H 4795078586) F) F))) (S 7 (S 18 (H 4795078586) (S 9 (S 20 (H 23245893608) F) F)) F))) (S 7 (S 18 (H 4795078586) (S 9 (S 20 (H 23245893608) (S 8 (S 19 (H 20652677046) F) F)) F)) (S 9 (S 8 (S 19 (H 20652677046) F) F) F))))))))) (S 3 (S 4 (S 2 (H 7367486403) (S 1 (H 7309027552) (S 9 (H 10138221533) (S 8 (H 10136612222) (S 7 (H 10293306910) (S 6 (H 7719403027) (S 14 (H 7778669789) (S 15 (H 10372060842) F)))))))) (S 14 (H 7778669789) (S 1 (S 2 (H 7309024890) (S 6 (H 7309027574) (S 8 (H 7349843996) (S 9 (H 10119345080) (S 5 (H 2611815420) (S 12 (H 2593133501) F)))))) (S 2 (S 9 (H 9924096600) (S 8 (H 10100032390) (S 7 (H 9864589148) (S 13 (H 5185103045) (S 5 (S 16 (H 5164985004) (S 6 (S 17 (H 7348045839) F) F)) F))))) (S 8 (S 6 (H 7876104990) (S 9 (H 7880896351) (S 19 (H 10136670786) (S 5 (S 7 (S 16 (H 12871629728) (S 18 (H 18058412926) F)) F) F)))) (S 6 (S 17 (H 7348045839) (S 5 (S 16 (H 12871455357) (S 7 (S 18 (H 18058412926) (S 9 (S 20 (H 10138294738) (S 10 (S 21 (H 25839281684) F) F)) F)) (S 9 (S 20 (H 10138294738) F) F))) (S 9 (S 20 (H 10138294738) (S 7 (S 18 (H 18059110410) F) F)) F))) (S 9 (S 20 (H 10138294738) (S 7 (S 18 (H 18059110410) (S 5 (S 16 (H 12871629728) F) F)) F)) (S 5 (S 7 (S 16 (H 12871629728) F) F) F)))))))) (S 2 (S 13 (H 5185103045) (S 4 (S 1 (H 2651591021) (S 7 (H 9900995809) (S 9 (H 9923170211) (S 8 (H 10314391271) (S 5 (H 5164810623) (S 15 (H 10372060842) F)))))) (S 1 (S 5 (H 2612165449) (S 6 (H 2631128110) (S 7 (H 5222747482) (S 12 (H 2593133501) (S 8 (S 19 (H 7369331211) (S 9 (S 20 (H 9924096666) F) F)) F))))) (S 7 (S 9 (H 5288927026) (S 5 (H 5282538464) (S 18 (H 9901039732) (S 8 (S 6 (S 19 (H 20652153933) (S 17 (H 15465369403) F)) F) F)))) (S 9 (S 20 (H 9924096666) (S 8 (S 19 (H 20652677046) (S 6 (S 17 (H 15465369403) (S 5 (S 16 (H 5164985004) (S 10 (S 21 (H 25858594385) F) F)) F)) (S 5 (S 16 (H 5164985004) F) F))) (S 5 (S 16 (H 5164985004) (S 6 (S 17 (H 15464846290) F) F)) F))) (S 5 (S 16 (H 5164985004) (S 6 (S 17 (H 15464846290) (S 8 (S 19 (H 20652153933) F) F)) F)) (S 8 (S 6 (S 19 (H 20652153933) F) F) F))))))) (S 1 (S 12 (H 2593133501) (S 4 (S 8 (H 7369331167) (S 9 (H 10333703961) (S 6 (H 7290685265) (S 15 (H 10372060842) (S 7 (S 18 (H 9940014074) (S 5 (S 16 (H 2612165482) F) F)) F))))) (S 6 (S 8 (H 2695360500) (S 5 (H 2690569139) (S 17 (H 7309071497) (S 7 (S 9 (S 20 (H 23245893608) (S 18 (H 18059110410) F)) F) F)))) (S 8 (S 19 (H 7369331211) (S 9 (S 20 (H 23246067979) (S 7 (S 18 (H 18059110410) (S 5 (S 16 (H 2612165482) (S 10 (S 21 (H 25878082778) F) F)) F)) (S 5 (S 16 (H 2612165482) F) F))) (S 5 (S 16 (H 2612165482) (S 7 (S 18 (H 18058412926) F) F)) F))) (S 5 (S 16 (H 2612165482) (S 7 (S 18 (H 18058412926) (S 9 (S 20 (H 23245893608) F) F)) F)) (S 7 (S 9 (S 20 (H 23245893608) F) F) F)))))) (S 4 (S 15 (H 10372060842) (S 9 (S 8 (H 10471092904) (S 7 (H 10469495824) (S 20 (H 10157781909) (S 6 (S 5 (S 17 (H 15464846290) (S 16 (H 12871455357) F)) F) F)))) (S 8 (S 19 (H 10156157957) (S 6 (S 17 (H 15465369403) (S 5 (S 16 (H 12871455357) (S 7 (S 18 (H 9940014074) (S 10 (S 21 (H 25839281684) F) F)) F)) (S 7 (S 18 (H 9940014074) F) F))) (S 7 (S 18 (H 9940014074) (S 5 (S 16 (H 12871629728) F) F)) F))) (S 7 (S 18 (H 9940014074) (S 5 (S 16 (H 12871629728) (S 6 (S 17 (H 15464846290) F) F)) F)) (S 6 (S 5 (S 16 (H 12871455357) F) F) F))))) (S 5 (S 6 (S 16 (H 12871455357) (S 17 (H 15464846290) (S 7 (S 18 (H 18058412926) (S 9 (S 20 (H 23245893608) (S 8 (S 19 (H 20652153933) (S 10 (S 21 (H 25839281684) F) F)) F)) (S 10 (S 21 (H 25839281684) F) F))) (S 8 (S 19 (H 20652153933) (S 10 (S 21 (H 25858594385) F) F)) F)))) (S 7 (S 18 (H 18058412926) (S 16 (H 12871629728) (S 9 (S 20 (H 23245893608) (S 8 (S 19 (H 20652677046) F) F)) F))) (S 9 (S 8 (S 19 (H 20652677046) (S 20 (H 23246067979) F)) F) F))) (S 9 (S 8 (S 19 (H 20652677046) (S 20 (H 23246067979) (S 6 (S 17 (H 15465369403) (S 7 (S 18 (H 18059110410) F) F)) F))) (S 7 (S 20 (H 23245893608) (S 18 (H 18059110410) F)) F)) (S 6 (S 8 (S 19 (H 20652153933) (S 17 (H 15465369403) F)) F) F))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ok11x2 : checkPlan 11 40303100473299750016400483134211840 plan11x2 0 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def plan11x3 : CoverPlan :=
  (S 6 (S 3 (S 0 (H 9705512520) (S 1 (H 15454165631) (S 5 (H 7816871232) (S 4 (H 7795772340) (S 2 (H 9763911952) (S 9 (H 7816871236) (S 8 (H 7795772344) (S 17 (H 9705512526) (S 14 (H 9705512523) F))))))))) (S 4 (S 5 (H 10390789645) (S 1 (H 7620309822) (S 0 (H 7581410771) (S 2 (H 15473639383) (S 10 (H 10390789650) (S 8 (H 10348591866) (S 17 (H 7581410777) (S 15 (H 7581410775) F)))))))) (S 1 (S 0 (H 2612183761) (S 2 (H 2612183763) (S 5 (H 7602508343) (S 7 (H 2612183768) (S 9 (H 2675479112) (S 12 (H 2592653032) (S 17 (H 7522949594) F))))))) (S 2 (S 5 (H 15475236584) (S 0 (H 9686025459) (S 7 (H 5165003290) (S 10 (H 5249397526) (S 13 (H 9686025461) (S 17 (H 9686025465) F)))))) (S 5 (S 0 (H 7621907012) (S 9 (H 12922510280) (S 10 (H 12943609172) (S 16 (H 7602508347) (S 17 (H 7602508348) F))))) (S 0 (S 8 (H 83684158) (S 7 (H 41487706) (S 17 (H 9686025503) (S 11 (H 20507269) F)))) (S 8 (S 10 (S 9 (S 20 (H 23319685894) (S 21 (H 25892166947) (S 19 (H 20766851742) (S 7 (S 18 (H 18176036406) F) F)))) (S 7 (S 21 (H 25892166945) (S 18 (H 18176212208) F)) F)) (S 9 (S 7 (S 18 (H 18176036406) (S 20 (H 23319685891) F)) F) F)) (S 10 (S 9 (S 7 (S 18 (H 18195700700) (S 20 (H 23358979695) F)) F) F) F)))))))) (S 3 (S 4 (S 1 (H 11859010629) (S 0 (H 7795772314) (S 2 (H 11878672050) (S 8 (H 7795772322) (S 14 (H 7776285477) (S 15 (H 7795772318) (S 5 (S 16 (H 7816871221) (S 10 (H 10390789639) (S 9 (H 7816871225) F))) (S 9 (S 10 (S 20 (H 23264680427) (S 21 (H 25838932931) F)) F) F)))))))) (S 5 (S 2 (H 9754570301) (S 1 (H 7816871217) (S 0 (H 9715247459) (S 9 (H 7816871225) (S 16 (H 7816871221) (S 14 (H 7777897429) (S 8 (S 10 (S 19 (H 20671115233) (S 21 (H 25819620241) F)) F) F))))))) (S 0 (S 2 (H 9657134996) (S 8 (H 65807585) (S 14 (H 9705508527) (S 11 (H 20507236) (S 1 (S 12 (H 2592696546) (S 7 (H 23611111) (S 9 (H 2639725999) F))) (S 9 (S 7 (S 18 (H 18038047080) (S 20 (H 23186727791) F)) F) F)))))) (S 1 (S 2 (H 11820210867) (S 9 (H 2639725999) (S 14 (H 7776212514) (S 12 (H 2592652999) (S 8 (S 7 (S 18 (H 18018734390) (S 19 (H 20593162597) F)) F) F))))) (S 2 (S 13 (H 9763911468) (S 14 (H 9763924909) (S 7 (S 8 (S 19 (H 20593162597) (S 18 (H 18018910192) (S 9 (S 20 (H 23186727791) (S 10 (H 25288832142) F)) F))) (S 10 (S 21 (H 25780993165) (S 18 (H 18059280514) F)) F)) (S 9 (S 8 (S 19 (H 20652674009) (S 20 (H 23226577782) F)) F) F)))) (S 9 (S 14 (H 7777897433) (S 8 (S 20 (H 23226577782) (S 19 (H 20652674009) (S 7 (S 10 (H 23127675574) F) F))) (S 20 (S 7 (H 23186727791) F) F))) (S 8 (S 14 (H 7776285481) (S 19 (S 10 (H 20671115233) F) F)) F))))))) (S 5 (S 4 (S 1 (H 7610807131) (S 2 (H 10390789631) (S 0 (H 7591145710) (S 10 (H 10390789639) (S 15 (H 10371303013) (S 16 (H 10390789634) (S 8 (S 9 (S 19 (H 20651802543) (S 20 (H 23226055047) F)) F) F))))))) (S 1 (S 0 (H 7532684527) (S 9 (H 2675479101) (S 16 (H 7602507012) (S 12 (H 2614101721) (S 2 (S 13 (H 2612183719) (S 10 (H 5249397515) (S 7 (H 2612183724) F))) (S 7 (S 10 (S 21 (H 25780644589) (S 18 (H 18057711374) F)) F) F)))))) (S 2 (S 0 (H 9695760398) (S 10 (H 5249397515) (S 13 (H 5186086554) (S 16 (H 12961426492) (S 7 (S 9 (S 20 (H 23187079395) (S 18 (H 18038398684) F)) F) F))))) (S 0 (S 16 (H 7621973491) (S 11 (H 7621906286) (S 10 (S 9 (S 20 (H 23265900868) (S 21 (H 25839804641) (S 7 (S 18 (H 18038047080) (S 8 (H 20534135578) F)) F))) (S 7 (S 18 (H 18057535572) (S 21 (H 25780644589) F)) F)) (S 8 (S 7 (S 19 (H 20593861324) (S 18 (H 18019956219) F)) F) F)))) (S 10 (S 16 (H 12943594531) (S 9 (S 20 (H 23265900868) (S 21 (H 25839804641) (S 8 (S 7 (H 25720921198) F) F))) (S 21 (S 7 (H 25780644589) F) F))) (S 9 (S 16 (H 12922495639) (S 20 (S 8 (H 23226055047) F) F)) F)))))) (S 1 (S 0 (S 2 (H 2612183717) (S 4 (H 7513371826) (S 7 (H 23611111) (S 12 (H 2592696546) (S 11 (H 20507214) (S 8 (S 9 (S 20 (H 23225351960) (S 19 (H 20651099456) F)) F) F)))))) (S 2 (S 4 (H 11839523568) (S 7 (H 2612183724) (S 12 (H 2592696548) (S 13 (H 2612183719) (S 10 (S 9 (S 20 (H 23264328944) (S 21 (H 25838581448) F)) F) F))))) (S 4 (S 12 (H 7620309217) (S 15 (H 7620349540) (S 10 (S 8 (S 21 (H 25820143098) (S 19 (H 20672335552) (S 7 (S 18 (H 18018734390) (S 9 (H 22911557120) F)) F))) (S 7 (S 18 (H 18057711374) (S 21 (H 25780468787) F)) F)) (S 9 (S 8 (S 20 (H 23225351960) (S 19 (H 20651802543) F)) F) F)))) (S 9 (S 12 (H 2634129762) (S 7 (S 20 (H 23187427849) (S 18 (H 18039618971) (S 8 (S 10 (H 22911557120) F) F))) (S 20 (S 10 (H 23264328944) F) F))) (S 7 (S 12 (H 2592696553) (S 18 (S 10 (H 18057711374) F) F)) F))))) (S 2 (S 0 (S 7 (H 41487662) (S 11 (H 19847105) (S 13 (H 9686020135) (S 4 (S 15 (H 7581408109) (S 10 (H 5231520964) (S 8 (H 83684136) F))) (S 10 (S 8 (S 19 (H 20670587948) (S 21 (H 25819092956) F)) F) F))))) (S 10 (S 4 (H 5231520964) (S 13 (H 5227870758) (S 7 (S 21 (H 25780993165) (S 18 (H 18059280514) (S 9 (S 8 (H 25288832142) F) F))) (S 21 (S 8 (H 25819092956) F) F)))) (S 4 (S 13 (H 5184461393) (S 15 (H 10368020908) (S 7 (S 8 (S 19 (H 20593338399) (S 18 (H 18018910192) F)) F) F))) (S 7 (S 13 (H 5164944726) (S 18 (S 8 (H 18018910192) F) F)) F)))) (S 8 (S 4 (S 0 (H 83684136) (S 15 (H 10348562584) (S 10 (S 21 (H 25820143098) (S 19 (H 20672335552) (S 7 (S 9 (H 25504950596) F) F))) (S 19 (S 7 (H 20593338399) F) F)))) (S 7 (S 9 (S 18 (H 18176036406) (S 19 (H 20766851739) (S 20 (H 23319685891) (S 10 (S 21 (H 25892166945) F) F)))) (S 0 (S 11 (H 20725994) (S 19 (H 20593861324) F)) F)) (S 0 (S 11 (H 59875927) (S 19 (S 10 (H 20670587948) F) F)) F))) (S 0 (S 4 (S 11 (H 40008937) (S 15 (H 7581408109) (S 10 (S 7 (S 21 (H 25780468787) (S 18 (H 18057535572) F)) F) F))) (S 7 (S 11 (H 20725994) (S 18 (S 10 (H 18057535572) F) F)) F)) (S 10 (S 4 (S 15 (H 10371303018) (S 21 (S 7 (H 25780468787) F) F)) F) F))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ok11x3 : checkPlan 11 97409472833784291732803921927243296 plan11x3 0 0 = true := by decide +kernel

theorem cover11 (m : ℕ) (hm : m ∈ cores11) (w : Fin 11 → ℕ)
    (hw : ∀ i, 1 ≤ w i ∧ w i ≤ 3) (hs : ∑ i, w i = 18) : Result 11 m w := by
  simp only [cores11, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact one 11 _ (by decide) w hw hs _ ok11x0
  · exact one 11 _ (by decide) w hw hs _ ok11x1
  · exact one 11 _ (by decide) w hw hs _ ok11x2
  · exact one 11 _ (by decide) w hw hs _ ok11x3

end Compact

open Finset SimpleGraph
open scoped Classical BigOperators

namespace Compact

/-- For each label, choose enough different vertices in its fiber.
The disjoint union of these choices is an embedding over the labeling. -/
theorem liftFibres {n k : ℕ} (f : Fin 18 → Fin n) (c : Fin k → Fin n)
    (hc : ∀ i, ((univ : Finset (Fin k)).filter (fun x => c x = i)).card ≤
      ((univ : Finset (Fin 18)).filter (fun x => f x = i)).card) :
    ∃ e : Fin k ↪ Fin 18, ∀ i, f (e i) = c i := by
  have h (i : Fin n) : Nonempty ({x // c x = i} ↪ {x // f x = i}) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact hc i
  let E (i : Fin n) := Classical.choice (h i)
  let F : (Σ i, {x // c x = i}) ↪ (Σ i, {x // f x = i}) :=
    Function.Embedding.sigmaMap (Function.Embedding.refl _) E
  refine ⟨(Equiv.sigmaFiberEquiv c).symm.toEmbedding.trans
    (F.trans (Equiv.sigmaFiberEquiv f).toEmbedding), ?_⟩
  intro i
  exact (E (c i) ⟨i, rfl⟩).property

/-- Transfer either kind of certificate from the canonical quotient.
An eighteen-vertex embedding is bijective, and its inverse sends
the original vertices to the exceptional graph's numbering. -/
theorem bridge {n : ℕ} [NeZero n] (cores : List ℕ)
    (hclass : ∀ Q : SimpleGraph (Fin n),
      Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) Q →
      (∀ i j, (∀ k, Q.Adj i k ↔ Q.Adj j k) → i = j) →
      ∃ m ∈ cores, ∃ e : Fin n ≃ Fin n, ∀ i j,
        Q.Adj (e i) (e j) ↔ m.testBit (i.val * n + j.val) = true)
    (hcover : ∀ m ∈ cores, ∀ w : Fin n → ℕ,
      (∀ i, 1 ≤ w i ∧ w i ≤ 3) → (∑ i, w i) = 18 → Result n m w)
    (Q : SimpleGraph (Fin n))
    (hm : Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) Q)
    (htwin : ∀ i j, (∀ k, Q.Adj i k ↔ Q.Adj j k) → i = j)
    (f : Fin 18 → Fin n) (hsurj : Function.Surjective f)
    (hfib : ∀ z, ((univ : Finset (Fin 18)).filter (fun x => f x = z)).card ≤ 3)
    (hno : ¬ ∃ e : Fin 10 ↪ Fin 18, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false →
      ¬(Q.comap f).Adj (e i) (e j)) :
    ∃ q ∈ masks, ∃ e : Fin 18 ≃ Fin 18, ∀ i j,
      (Q.comap f).Adj i j ↔ (e i).val ≠ (e j).val ∧
        q.testBit (tri (e i).val (e j).val) = true := by
  obtain ⟨m, hm', p, hp⟩ := hclass Q hm htwin
  let g := fun x => p.symm (f x)
  let w := fun i => ((univ : Finset (Fin 18)).filter (fun x => g x = i)).card
  have hw (i : Fin n) : 1 ≤ w i ∧ w i ≤ 3 := by
    have he : w i = ((univ : Finset (Fin 18)).filter (fun x => f x = p i)).card := by
      simp only [w, g, Equiv.symm_apply_eq]
    rw [he]
    obtain ⟨x, hx⟩ := hsurj (p i)
    exact ⟨card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩, hfib _⟩
  have hs : (∑ i, w i) = 18 := by
    simpa [w] using (card_eq_sum_card_fiberwise (f := g) (s := (univ : Finset (Fin 18)))
      (t := (univ : Finset (Fin n))) (by simp)).symm
  rcases hcover m hm' w hw hs with ⟨c, hc, hmask⟩ | ⟨q, hq, c, hc, hmask⟩
  · obtain ⟨e, he⟩ := liftFibres g c hc
    have hmap (i : Fin 10) : f (e i) = p (c i) := (p.symm_apply_eq).mp (he i)
    apply False.elim
    apply hno
    refine ⟨e, ?_⟩
    intro i j hij hbit ha
    change Q.Adj (f (e i)) (f (e j)) at ha
    rw [hmap, hmap, hp] at ha
    exact Bool.false_ne_true ((hmask i j hij hbit).symm.trans ha)
  · obtain ⟨e, he⟩ := liftFibres g c (fun i => (hc i).le)
    let E := Equiv.ofBijective e e.injective.bijective_of_finite
    have hmap (i : Fin 18) : f (E i) = p (c i) := (p.symm_apply_eq).mp (he i)
    refine ⟨q, hq, E.symm, ?_⟩
    intro i j
    obtain ⟨x, rfl⟩ := E.surjective i
    obtain ⟨y, rfl⟩ := E.surjective j
    rw [E.symm_apply_apply, E.symm_apply_apply]
    change Q.Adj (f (E x)) (f (E y)) ↔ _
    rw [hmap, hmap, hp, hmask]

end Compact

open Compact in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n hlo hhi Q hm htwin f hs hfib _ _ P _ hno _ _ _
  interval_cases n
  · exact bridge cores10 (classified (D := 9) (Or.inl rfl) cores10 rows10) cover10
      Q hm htwin f hs hfib hno
  · exact bridge cores11 (classified (D := 10) (Or.inr rfl) cores11 rows11) cover11
      Q hm htwin f hs hfib hno
