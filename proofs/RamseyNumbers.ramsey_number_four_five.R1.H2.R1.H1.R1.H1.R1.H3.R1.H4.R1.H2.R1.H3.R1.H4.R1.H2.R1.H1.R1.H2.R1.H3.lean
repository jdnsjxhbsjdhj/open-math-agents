import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1

/-! Step H3: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv
private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hkp : 1 ≤ k := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']
private def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none
private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym
private inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
private def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
private def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
private def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
private def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
private lemma BTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (BTree.mkD a d).All P
  | 0 => ha
  | d + 1 => ⟨BTree.all_mkD ha d, BTree.all_mkD ha d⟩
private lemma BTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold BTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _
private lemma BTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold BTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩
private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)
private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []
private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h
private def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs
private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (BTree.mkD c0 depth) 0 cs)
private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (BTree.mkD c0 depth) 0
      (BTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs
private inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)
private def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)
private def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) (fuel : Nat) : Option ((Nat × Nat) × BitStream) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (tok, st1) =>
      match tok with
      | 0 => some (acc, st1)
      | sl + 1 =>
        match resStep acc (t.get sl) with
        | none => none
        | some acc' => runChain bits mask perChunkM1 t st1 acc' f
private lemma runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel st acc res st', validCl a acc →
      runChain bits mask perChunkM1 t st acc fuel = some (res, st') → validCl a res
  | 0, _, _, _, _, _, h => by simp [runChain] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.next bits mask perChunkM1 with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨tok, st1⟩
      rw [hnext] at h
      cases tok with
      | zero =>
        simp only at h
        injection h with hEq
        have : acc = res := congrArg Prod.fst hEq
        exact this ▸ hacc
      | succ sl =>
        dsimp only at h
        cases hres : resStep acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
          exact runChain_sound ht f st1 acc' res st' hacc' h
private def runSteps (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => false
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => false
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => false
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => false
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => runSteps bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (validCl a) →
      runSteps bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, st, cf, ht, h => by
    unfold runSteps at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a (p, n) := runChain_sound ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv

private def checkAll (depth bits mask perChunkM1 steps fuel m : Nat) (L C : List (Nat × Nat))
    (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask m (L ++ C)) with
  | none => false
  | some t => runSteps bits mask perChunkM1 t (.mk 0 0 chunks) steps fuel

theorem refute (depth bits mask perChunkM1 steps fuel m : Nat) (L C : List (Nat × Nat)) (chunks : List Nat)
    (h : checkAll depth bits mask perChunkM1 steps fuel m L C chunks = true) (a : Nat → Bool)
    (hL : ∀ cl ∈ L, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (hC : ∀ cl ∈ C, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) :
    False := by
  have hAll : ∀ cl ∈ filterMask m (L ++ C), validCl a cl := by
    intro cl hcl
    rcases List.mem_append.mp (mem_filterMask hcl) with h1 | h2
    · exact hL cl h1
    · exact hC cl h2
  unfold checkAll at h
  cases hload : loadTree depth (filterMask m (L ++ C)) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact runSteps_sound steps t _ fuel (loadTree_all hAll hload) h
set_option maxRecDepth 100000 in
private def cert0 : List Nat := [
  0x4d0038bc6e27074da84ca6d3b7a4c8034fa6d5ea001c6e2e9f55a70071b8ba9d38034dc1d469801c5e269b4fa60071789a6d30036db8db80393c8db6df6c00e4f236db6007247fca,
  0x478038bc6e27074da8472492d7c4700395b74ca691a9048a5001c388a4401a8482452000d370789c6e2a51317e488038bc6e27074da846a452b7a468038bc6e27074da84d2713d7e,
  0x5df0012cade6f93000e3e634adf4b8012a96007178dc4e0e9b50a052aaaf895007178dc4e0e9b509f522a6f493006db91b9dd0b45fbbdebfb7fc0490038bc6e27074da847a4d2f7d,
  0x818d373badd91d389d668c55e248106892529eac5ae4e0e5853c00db6e373badda70609d00725244023c1138000181930d34d8036dc9e470f85b8496e7744221c0e782e0181810b5,
  0x9ba7c01c8e16db868edc6012c934ba627e349e8b925032a5081235c11819b041c0c61d0c5896042d7ab54c386ab016001c8e1f0b93b6476e3009649a5d3641a102530069f8b92440,
  0xe4f2387c2d46091db8dceeb0092499812c9703261373f20107762e1a0d6850304a79981a9e950b048898c568244f885b05b9ca894021006a34dc155a9942a7565fd4000ab54cd47c,
  0x49a5c13b9dd6ec82404c01924969ccdd3c9d4fb30349e006db71804aa486c30822d0b624c0a7c01c9e470c5c418f5a866478eb34cc24a6a7801c9e190083104b00350a25016001b6,
  0x2010d3d89cb34d3c00e490c80030334d3c00db72791c2e188705b8dceeb0092499812a9703261373f20107762ea140cb17637a78a513198c63d77912713ecc0d26c01c9db6e30095,
  0xe1d094b82a0b1c58105b8b6ec7b9c12e1536171adc809a9c88e61000723866f36dda442f4fc652e6954803842b11b1d4a00e47085a9fc4e956ea400723842f1680c0c085aa7c01c9,
  0xe17238fc9cbe674b9b62376839ccf13b3ad955003869e4da411e8d10aa82099d2c413e100070b87c9a126d1e2152a411b82086953f10bb1ee449339cb884549b578d6aa0070b91c7,
  0xa11e8c441234a55e000d061a4b40072787c20300f047b5790684095886abcd235892b2c7258b30eaf0039dd46b3d4c96200e4f0b91823db4d96422586856e75e1ac5d32ba9e95e00,
  0x5500d3e09882649acbaf11cf8af98b94c8a90070b87424da3c42a54f2411b825484154034fc42ec99269ed972223a4d5e100070f85c94ce011e06c12be831429ad1ceb135826652f,
  0x4c8430458a123d4a908f9e0ef2198bbc480fa0adcb630872a401c3e10430458a126d1e2152a913c8d549bcda4d2680387108fa649a77af13401c2e18430458a126d1e2152a79208d,
  0x12154c74163aded62c1861ef25b05803929921152575e35aa401c9e1f0b904d10a91368d4f4413210c1162848f52aa4da7397108a90a95d785c68939b401c2e193442a44da353d10,
  0x618b84b152d32496aa399ea975f2c02c0174ba9ed5400269b40003c493401c22c97e28100070f842152279369047a37054252840b1104c934da6f3dd6b2e0b04aa6b87a3e3bebce6,
  0x689ec552261160f81eaf2bc01c8e4f0f8446208fc162d17cfa0d8921811a0bb10a6c0014108000b960a00393c2e470f04214da351e904f290163f20918206d6ab2856145287978c7,
  0x2d16568703218992cd060341ef40780391c3e157e652c151acd0c293e605c055dad001c92d1647e733d2bc86b1994b0d4af0070d208d3016244b100727867348234b459230ff08d0,
  0x17080186f7fac1e8f21919a50700024d6262007178dc4e0e9b50a3542b6fa21007247f800783c01c9e470f84af48234b4461fd70420f2192da2aa150b9760f007247e46ae0848329,
  0x231047e0bc11681e21499812a583125e78983832964041755176fe809bc62308bac23a660883ac9632f1c001c9e170f909b05e081e934aa5cc4982c084b446208fc280964cfd9b54,
  0x550816631184755000583d0621859aa801a504851e6f20d86160b318aa001c8e170f00583008679a5652c8082eaa2ecde137b0616631182c23b170719ac7642f28c01c9e470b869b,
  0xaf61cf87b901c0006a334bca76cb71a4a600e170f91c90a02576c21707a2b5e21d64d468b82a801c9e17238670a0e9483074d9187e0bc160130934a961461404cfea82e37dc15066,
  0x7f1bd476254199543c598301af451803868e584741a3859aa801c8e18b91d198b8e470b0598355000e1727869b230fc1782385074aa846a3d20620845154d0ae10cbc7329d642413,
  0x20301a7a633d064668e2b401b6e472785b8496080e08594f05c5121da6e46b550036dc9e46e1244422942073c820b80606182b95000e4f23868ec024d2a979e10cb0ca590105d54,
  0x59b3018a3006db92a8556e0a24021c0060ad0181992ae006db91c3e16e20b009ea4966ad172c812050387840c57c3cc662535b62f057568036dc2e4f0f709259c2a7646028499562,
  0x51964b4b1652c8082eaa404de381ec787e00e170d1d820a0267f541a0d4df058f0e16200e4f0b8670470ff00934aa5d360b9e10f0458300848c4151850133f64d50683537c7870ae,
  0xc126d4600e49107cd04d803924221b413400e1a66229a4c8036dc9e1f0b903fa102f7180494f1269521a5e1409172c8e000e172791c305e087e412326ce08ec04f126604a9608697,
  0xa9aa401c9e170ce182312411e8d470fe85a51189008a92035595582e9522911b696ebe645880385c3d28fe84041208ce1823123417846834547105491ca8d55480387c2c2514de09,
  0x239c0000b1f80391c2e182c7f42382391a904caa41389cc6956ec11682c01c3e17207e0b4d429522f5480391c3e1724169a1fc285c70c1189208ea13234aa958810807369bb4267b,
  0x2109801c9e3f0c0e1d130531397d29c086673b09dbce13724dc98014a3586900e800ec929e1d801c8472356cc1169d801c7d2e6532e24b99cec937419c00953c9a5d099003259acc,
  0x33f1b89c5c7ebb6b90c96444e0033f074db43380351a633eccce00d4704cfb233800cfc4e2ec4ce00e3714cfb0338038dc4d799c01a8d309f5a27006a34da7d609c01c9cb62594c9,
  0x10a54c52631003902d5a00385065880392465480392414c80385c3851b801c8170bd64c84719c01c9ca8984f8049a552e260072393c7c4e2b308e46e516d93c589f198dc709c0027,
  0x60da646666280126602c1bdf0f60ab0401c8e4f0f843f0e89810674d4288c41650120c2d682391a8f4830616152f3030e30315716c7934da634735b003854e3d9fe4cb6007091e8e,
  0x30283031e1eab801b6e4f2387c2dc2492621542a8c0a0574f0060604275924281b285c095daa001c8e4f0f84b6c0254423f0e89810674d4288c41650120c2da7604b50118ac01cfd,
  0x22cf5541230283031e568f46a00db72393c2e1a6370929d8b95cc90181278b2289140f3dc118141488f05c6b811a80391b6e4f0b87b84c4ec5c92201048e9c9e40d9a082235b0424,
  0x568036dc8e1727863527ee09d059eaa13092108140c129e2c88045170f1550a582808d178eb28cc0e7eaa801b6dcee89c4f828c37700540036dc9e1a637092498855035034f0a240,
  0x4e2767903668c410448135b0452048914137a6c74cc49006db91c94c6e125b9dd0d49c4f544f60aaa9db345cad206ee79031882056448135c9235006db8698dc32600040683062be,
  0x30280a4364e308661b5800c01a8e1e9b826050a99572253ab2fe9c007236dc3dc4ec5c925947a9033062c23acd0d93de7703314801c8db72785c3dc262762e496e77493201048fbb,
  0x4e45e906b0605966d2188f49eb089044af650b00393b6e16e1253c201160c37182ce020c27e06de2530281ec33006db91c2e4f0d31b84924e762e1a1259203024f1644503b5b0446,
  0x1e00c01c8e4edb85c3dc24a7845c1055642eb4c288c406541980f51e99967019d034aec6b28c83f49190036dc2dc24a4c325848c22667a92401c9db70f85b84930a784528a4cc0a0,
  0x33da4d8b6c0256144620b28090616c05665a0ccd19c617b00d4416006db91c9e170f709210a606a030281a78b2289008a2e1d42a0c466501184330b5a7046c358549232088a18cb3,
  0x7c8caaa0d0b00391c9e1f087e1d130213467b4b156d804a8861441830b5644665010d616188c96066073f42c00e470b862d1c0f462c09285474c21900391c9e1f0b503f0e898109a,
  0xe470c5b3b5984462c61900391c9e170c7e1d13020ce9a8511882ca024185ab6c0058b0c1aa05801c8e4f0b86c55b6012a3f0e89810674d428830616ac88cca025a42cfcaa1a8cc7d,
  0xc05711a9039c887800e472787c20b0fc501d13020ce9a8511882ca024185a3537b40b180ae2391a8f482bcf4733e42c205e9514ccb1a8c0c07000e1d50b15c771e86a00e1b086600,
  0xaf4a83e463e995dd57308c29216002d07041189857ae90891801c3aa10401c2e1c907000e15a46a00e472787c20b0fc501d13020ce9a8511882ca024186462168d4707b1e0b401c3,
  0xe2f1b897b338038ba32b8038ba2290038da0d092401c6d011801c2e1dc46400e40bc5c00e40b85a001f8744c084d19cdc9954ac594b4020585032472351e6219842b815168d4d466,
  0x470413290469d470573f1d0ce9c3ca7401c39127001c29319c00460b696553a30925d252cd15c01c8ce14801c9ce92400462491801c7cf67c920023124a45733a708c00e26913800,
  0x4caa420caae0113a150ba86bc744e803874b5080064a9ae05b4a3f04343008f47041329daf969405e509accc571c2740016d28fc109ac0242b235098b688a10070a28a0000cb008f,
  0x170543217a98cc441302565ca6b323bc44001f85b01a546a3d20084d274f63c4e2a4e66e508b409537284cc6cd64d48ac401133c4400e49008000e1e154200c023d1a8e0b6947e32,
  0x887062b82d83658eb3329801c2838c401c3a3070008d19a411e31180f13a110e2997e2d0880386b95300386c04e80386c61e0012816d282c101d4d601208dae3b5526f3d9b9d42d,
  0xac85c4666ad2a25e512b003874554003008f4705b4a3f04075341209bbebca7080b4dca7002411e8e3e9e2a7283fa9c00940b69416080ea68dc2e16e01208d47575dd21200645024,
  0x530012822399eb009046aa54c7b2b270ac004a088f8a90b69416080ea68dc2e3d601208f471bcf6560c8a0495ac3aa0a25e992809e5600250f8a90b69416080ea68dc2eafa9dde56,
  0x2088801c38caa80094c023d1c100b69416080ea69208daf4c8245aaca80bc53298012816d282c101d6810194044d601208f46a38dca1168b8f8330ab38a35e990483e4facd0cbc53,
  0xc02411a8e4e1eebaa626a91941d55003872053001281d2b0234a264d80392454d95801c92294c01c9221100094c02411a0b0b0774a08111e8e6566810194045314cf86a4e2a8f62e,
  0x7098eaf0071dc0ae00250e67a116011c99551f156ac169b4281d568a4122a572b001c771ab801c2e1aed5a004a110acca369b400532245610b45600128592d4c956004a088a644,
  0x47a351caa36850ec2f04a7d5aa8260b49b15ac32496650e4261a2c182beae255500387104f80391c3e10bd3e5604815762f00251208f46a3b1398d2ab8ecaf150b166760070d86b3,
  0x46a382876178253ead54284982d269f22a20afbbdd0480d198e12f251c00094509f029804823d1c2012abc582b0e3b09666ac88000940c095981c258940094561ccf422299130090,
  0x4f9319d970d019421857ad858b83e579cc5532ae663212e0c176700070e1cbb002411e6f3ddaf0e302e5e572004823538b73dae001c3bb2dc01c25bad800ef741a942004a14c8980,
  0x2214d3670ae4c0286f3dcb8a04c5534454ad168ba2a9f0783c00944823d1a8e26a913e9687b24b24b65dd4562d3d2a801c25e1e80094561ccf42229913009047a351caa381589aa4,
  0x1f0bc01c25a8f800942b050a6449826f008d4714098d1152b45a2e8aa7d2c332cca730610281401c94b0f88a5668d000a1eaf32cd60c7381400941108801c9ca8880094c02351c22,
  0x282c3a9aae2a4dc2e078c9da16d2e011e8d471012c0754150c62333d78ee070070c0e0872d1408070025045802214d373002cb8c3294c8bd47a513814009b170bc5e005a0bf1396,
  0x1f857008f46a382da50407534cd665649e473591540787787eae6395140aa1f0025a544e28c3ca000e15bc8a003e1c5d43e002534a230232c4e004a2a74a9f541504604658880094,
  0x143340a00e15cc3e004a01c0a0b0ea6ab8a9370b81e32768584e110cba87c61950640016d28fc101d08bb9da7d08803008d0b6947e08198551c1d4d0f94ecd6607c8e4f088c42200,
  0xe98cc227520c65c2b2632e1e4e1f00385511880385821380392431100392420c8032c0603801280fc02411e8d4701416160ed7134ed549b85a2e03888325d2a07d40913f96ea613,
  0xae4c03a6b3609d544c97330c21a7886400941f1000a072683f009047a351c19ae4c03a2752258992e309c5e2f0159b0f42d8add49619002500a072683f008f46a3ab0c90c88ab930,
  0x130008c940426c0b804823d1a8ecc6674b9b0c8995e5216125675b151c8eaae0c80384c40c801280b0b0234a08000140a004a01432440585811a50280128190281eb23e201341f80,
  0x331a5f587cd1707c7d328fe623030dac7e003e996f23f002508cb71c184a52d248f801c2a60a800940c8205e9b299100e0507e011c09568985a7d3e455435e5593840200070b874f,
  0x38141f804823d1caf160ac402a35564842d8ad10962a00250109bc023d1caf15880da2f46a589899161356c0f15064a6440381520f1af1547f59211285b15150038547210012853,
  0x8ad61e0ab4b19898cc1292abf2f24060009415064102f4d94c8807268141f804823d1a8e101b532962633830a13e9d56e2c78be87d9a0c000fa743f270ce7916001280817a6ca644,
  0x5a0b9621e00250301a170bc161d68269526e0d00128180ce011aa819aa43cd00d0012829119582c19002500a0fc02411e8d471340e082214d362f15060342b529e8622616a00fa65,
  0x1114c2c12ac844d41100119281a0f14c2c12115640a660bb30a24064e94301907cbc9220cd034a4111c04400940d078a6160908ab2053305d985120060320f1e3acae200014c4440,
  0xc02411e8e058583a9a0bd782032371f45cef1409038a82f1003e65ac4cc1a6676034009405874309a0b0141f804823d1a7c351d065591aaa4262d1734288a62f1f83e17002500a1a,
  0x140a004a6011c8d47a401e050c034a69b2b574207c3a0b04c76048140094068bc3056c023420144d94c88110283d1d5e7d19ab242250b62a10006643609198400094088600a0f,
  0x298924b216a5526974c4ec2c123747c8a3a2ccf41e004a024100b0e814c492590b52a934ba60dca99e10194049d85826c1209601a004a014c49549a5d30922214e073c1681e7609,
  0x650127616098486a6a359041e0ea50559c519e8dd3a3d80c84b4649a040009404820161d0298924b216a5526974c1b9533c2032a76160908474399eac0ba0eb1838009404820161d,
  0x9d282ace28cd422641bc853a3d07803857208801280d08024100b0e814c492590b52a934ba606a3a1c83822660700385250880128090402c3a0531249642d4aa4d2e98372a67840,
  0x49260120b0b0203ab29e0b4806e9daa426ca020346a10070cc1e1536338a33530bd806110180350a20880128090402c3a0531249642d4aa4d2e98372a6784065010820d078427616,
  0x81404034723d20af598281200018201000e2f1b89c1d36a1068745df410000181004020000c0a05007178dc4e0e9b508142a26f4050000c080100800078802001280549a54c497,
  0x703c1200e2f1b897c07803828a070034c8606803508204800020501250120a4902c66a903a781b031681c01c35d03401c2e1d0816004a0140401299101292818cc5a07568280008,
  0x6838000202a4cb0f806800060d0700c01a6e0f138dc544232fc0e006a1080d000100494040044e44298291a92818b474ad068500c125436cb36810a55f60a0070aa00d0000c120d,
  0x1d0ecca646460d7eab39b50195781e19ee3d2f1ef0e0c00010040302a500c8d49040281154828827b06be2d0731d59c1a000402552592fb70220007840000200aa01653078000660,
  0x1d1a0c0001c140a00250040104820140e468315a2d06da0200b2c97db40a00251244429c0c200004820023b1a2bc1a000202528080280d1a92050500c104caa4220d2c5a25436,
  0x5482c00020683c0c00050080209351a0d6fc020000214008000204030080005008095a010000c5a050025018010500c0a0d010404e0b072a607674f1ccf8f8209ec060006251240d,
  0x1028f803000100a020180801c2e1c6c06000682c0202048180a040603d28030383acc22c236cde5a8b41460020001c1e940600e00070001932070000c0e3a018000c010883c0006,
  0xc08020082012fd00800040a400080002051dc0800]

private def cert : List Nat := cert0

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3.refute 9 9 511 63 372 48 0x1ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007795200000000000000000000000000000000000000000000000000000000000000052524000000000000014e4000000190000000010001b6a5c000000010000000040000000102a496a5400000001cf820010000000000ced6f30558200520043020040100ff00cf770198200000017110080208620000000000000000000000000000000000000000000008880a52f7e000edf9be0000800065bd60b2e97000eacd0a42ffe67de9006062edf00075bbea96fc1000000000000000f80000000000000f80000000000000f80000000000001080000000000001080000000000001080000000000001980000000000001980000000000001980000000000001980000000000001980000000000001980000000000000000000000000000000000000000000fbedbcfff52000e4ff7bc60e01ff008723870e00347ffffbd76f11ff _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3.cert (by decide +kernel) a hF hC
