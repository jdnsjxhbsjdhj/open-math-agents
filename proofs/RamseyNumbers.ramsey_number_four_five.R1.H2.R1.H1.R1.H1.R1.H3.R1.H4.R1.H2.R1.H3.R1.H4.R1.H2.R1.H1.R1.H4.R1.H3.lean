import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1

/-! Step H3: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3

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
  0x4026000301591a2400a66984a4ee0cc34a441f081b6a2000a5e93a48ad2b4004a4eea1e8aa1c004a4eea1e89a1c00a6698a1e88a1c00a6698a1e8700298a5e923b8ee00299a5e924a529002990da9a,
  0x6298301c1e0002008000a4c04a3400a601fa2c002b4ee4a5b08d68a002996c1293b8350d9b68c4006be98079b000287a2c206bc00a64ee4a698a1cad8c68da42886bc1f081b00dc35a2420000ee2b693,
  0x2b4ee9d67500183a202060c00a5e983c28800293a5cae60c00a6a31a2a8ba34200cc002b4ee4a41e8c8200028807820078006be87a3e8c08000a64eea61292b694a4c20078330d2356d8010100607c21,
  0x60690002990d0316258a002982b5296c29362403a218a07e8f624004a4ee2b699a5232088370d5baa3c00a4e983b8ad010030842260022002933b8ad00c046028800297a485f17c00a5e921785e00129,
  0xa74006be97a60ef3bc006c1293b8ada623562a90a6c1fa7000079296bdb03b8ada2235a458a6cd8b08c086069b00299079b0a618a0d837a3e8907e9100293079296bdb03b8ad8c803a3c01635b102023,
  0x5d67b00296a567a9ee7a00296a567a9e800a4c1e4a6756c0ee2b694a22328d58a00a42129a5a74080241a5f984099a5002999d6936c0eea501e4a4ad8d58a00a4212836a2688a4431631a611051175d7,
  0x9ed7a5eea09ec00599658b6a00005e3be8199a675ea9f000ef1785f7a1f45929e0027a9d45f17a7c57d6f5c1609bd70002751785f5815f7d1665967b5e97b9c69d0005f3bc5e7d16559a6f5f1729c606,
  0x3b8ad07a94a22323c001600052bc5b1204c8d4360c52b15452604245f813029a66485911dc776a7b6980017c5e9ed6b5aa9d9c57c5e9748467b000ef179755ed7181a9d0027aa75709fa80a7965a7d64,
  0x2b675a501f0058005405a229c0084813023091a55f859025a6631c90f0280c25b8dc4a04238a80009d5af4a5b03b8ad16c48602888d6916298108c246cd7e0f4136999f69800a6675a4e98a5d296bdb0,
  0x900a5faa300275a6693a61296c0ee2b41f628016029c0f63605405a2002a44361204c605b80241a0f17e64c2610a6098aa11559ea88006c1293b8ada72350f69198262172a100293a61af6c0ee07929,
  0xa629716635628095f808130020d92ba2180a26322bc373c026980529eda1a9800a658a0daa4a9400a501ea61b0a241f085baa9000a6529a4e94079af6c0ee2b40160005a22350d802612790204760592,
  0x3b8ad9d6948d58a0257e09008130020d859142a63c41f0842c8ca8f6c9ba614032b844685a268c160341b8da4b8dc4a0ae3868400a6697a4c5962809020024ac529eda1684009d5b0079293b8ada4e99,
  0x1685c75642710590b1c25f8230258116800a4dafa52756c01e4a4ee2b6998d58a0257e09048130020d9a1909a31282ca22898c83709a609e452069a968400a52427345168c00a65afa601e6c297a4d29,
  0xa65293b8ada4e350d834a218091c05a9800a4e993b81e4a4ad6c29416a888d431a45d9628026980862c3d768551719d9085975400a4e994a69807a946bdb03b8ad8d431a45d9628020d81fa403d76855,
  0x8c8030880c6ee4b11c5c1765e7184c6844316800a65293b8ada4db007a758d691628020d8317645aa2180a240575653148557684610d927580a129aa10c00a65293b8ada62350d834a981f0865394c00,
  0x88c8432e2580c8a2e60a75400719c6000ad3b9b0a4e997183662a7700405601c6000ad6c1293ba93a66356d8060d67771800a65af6c1293b8ada4c1e9d69c8d43d6e03c8d84a13581628095f825a4436,
  0xa4d296c0ee2b6989d41e1785f5a95f5c04807d800563562802614af0da89a20f00257ea712b5e8e83a57c8457445246868f4756727ed4b4e6a600295a593940e1d4e400511d58b9d500295a58ef17944,
  0x3b8ada62756bcef08c5a07d80a72350f6360558a009850a5c657d709fa80131810257e09aa111e911342597d6a6e0420f0050d9932bea6a9cfa99e81a9800a66979d52b57d6a9c62a52ea700299a5e94,
  0xc8066440762237074459e6a80001e1545c76ea700299a6293078ad6bdb04a4ee8d4048c81f8c401624320199101d8b5f43808db75f400a4e98a66974a4ee2b4af3c52a8d12a00297a667aa52934a5b0,
  0x3c0c52c048130230a5b760841065c009426aa24434018aa59387e6d114eb3b0f22cde1861704722a8756057cfe7d0c5001af3be924a91046609184f37e2a900299a601e4a4ee2b6930123207e3100589,
  0x6c1293b8ad8d4048c81f8c40162432019915f4126f644075920e9c0091b7608450641864cd000297a669807a934a4ee2b5b0a51af4aa95a5a751785f8d4048c81f6d97d04a3610001624326fa3101991,
  0x6dde0770241656b149665fdc7a7818670c500275a6697a62936c0ee4a4ad07a948d4048c81f6d97d04a36100f0005890c848130d0099b45fc39631e0770181656b5999c9529eaa000a6698a4c1ea51af,
  0x6c0ee2b40100a421297e740090bd81aa0009d6933b8ad6c294008011318116808909a4166a700275a4e99a62976c129079af3b8ada505b1204c8d57d00404049898ca360c81f3c1b6102a7316a80e18c,
  0xaa8009d699a5e934a41e6bdb03b8ada5232a20ae62801a703d0083116c48131b2770241497e0240a9200f612aa1656b599c7aae9e945da11e48002751384d692ab001af6c2a80902c736aa00275a5293,
  0xa5232a218a0069c0f6360085b12248ab0240b181169cd02238165cd002934a4ee2b6756c29462801a703c0f636030021204c5f9b502442606aa9267603c4a90a38166ac001af6c0ee2b4240bd7e9e40b,
  0x9d5b0a52a562801a703d8d802a445b1204c8c803032a708c245f9b50240a7343f654449444d909a71640f8e1cd002754a4ee2b5af0798aa9c2408e3216c48736ac155dc734009d693079296bcee2b5b0,
  0x8d93b00a914ac48131cd07cf0601a605409615a75f97009025099b8a86a30f04750dc1aa6489b62a559593c92e5815f861f4470fe874f2001b04a4ee2b695a5a9c8d5434ee1f9200007a936bcad4a4ee,
  0x46000a6697a4c5f17a759e92aa56966bd435c18a0069ca952b9bd607567ea013ba7e1d3edcd0005f1796c5aa6f50c005aaa63c92e00299a4e98a5e946c0ad6bd293b92a9d45e17e95a58c562801a703d,
  0x298a5c5e17e753c2033fd017d22a581d500292184f3854f30012a3ca7173400a5e94a61b0a4cee2b6991785fa458a0daa0005810257e07d8005402614f0a712b5e8e83a57c84514868f47351852e17,
  0xa5e9317c5e9d67aa56966bd702bc1f62836a24f08557a3a0e95f21150e6f455145116088e7ea00cba7e213ece800299a629717dafa569617a923bcf06292b3cdd55b1f43fdeb2fcfa87a022286282e15,
  0x2511c4ee1d46000a5c1e6be989d5b0a65293b8ada4d8a0069c0f636a4436a81810257e09aa2132796e04207d800143c64c4705402121a71342597ea3461c1a21924adcd3c94b558e83c80007a996c298,
  0xa4c5e17d8a0069c0f636a4436a81810257e09aa2132796e04207d800143c64c47095c105402121a71365fa2192a8d853c0f25b1f43f9ff3d11852d56920e846000a6697a4c5fa569662801a712b85e72,
  0xa884c9e5b81081f600050f19311c25704150084869c4d97e8864aa3a952b5e92e3c918338cd5114b55a483a11800295a592a3bc5e55e232b0e48961c2fcb97b54400297a501e6be989d5b0a65293b8ad,
  0xa81810257e09aa2132796e04207d800143c64c47095c105402121a71365fa2192a8ea54ad7c4b8f2338cd5114b55a483a0e800297079afa62756c2994a4ee2b69362801a703d8da910daa0604095f826,
  0x616a0606a2025a75f84d09426a8e7911e5f460e884543450f286aa61e12e3d1749194485d494e61d3f8fb79ce80029362801a714b55a4851000a5c1e6be989d5b0a65293b8ada4d8a0069c0f636a4436,
  0xa952b1204c1344a168245f9b50240a6b85b3c843aaa768f8449eddc9443f4600011c42944f2002994a693a6297a51b03b8ad9d45e0785fa56966bcef62801a703d8d802a44364ac481301f3c28860015,
  0x6c0ee2b41ea5048130366280100a9c0f6363a23208a88462421652e02d7e090250b1816edc411da110ce8002751204c69da403d2e00299a5e939d5af2b5293b9b04a81e3a23262801a703d8d80c2b803,
  0x461396d039631b70641808e44950280c03b8dd44001af3b8ad0902660a440613900299a601ea4daf6c1293b8ad8d4048c81f8c406005890c9916d97d0497f091b7608411141964d1800275a66934a5af,
  0xc99101db65f4128d8403c0b01204c0e43a63192064180519891851780569ee448f428524009d699a6293078ad6c1293b9afa50e88d4048c81f6d97d04a36102310180162432644481326176de116456,
  0x57e2a314009d699a601ea4d296c2946bcee2b5443a2350123207e310180162432644075f4121314970024099396085c0624106000a5e99a62936c0ee9d5292b41e4a944128e88d4048c81f8c40600589,
  0x884f43f8fb40de73ac00a5e98a669407a936bdb04a4ee2b52a9d4183a17d8d4125fc246dc01624380123209832461bd132790758207e310199106544128251363f01e405c0b0316713acdc3ce0375501,
  0xa5e949d699a601ea4db04a4ee2b45e17e95a59af3bc183a17d8d4125fc24608048c81f8c406005890c991065b76d84164d180984c9e41d5104a0944d8fc0790236101be3c140504c55e97c845144561a,
  0x5e97c88a112350100297a669807a936c1293b8ad6bcef17a759e8eb060e84617d8d4125fc048c82613279074255104d07e31018016243264407901706d8f08d8fe3ede857d6a9fa8031681552273cc00,
  0x3d11c88a215441800298a5daf3bcf0451114720547000a5e99a61af9d41ea4db04a4ee2b695a585e17cf33ac183a1185f6350497f012320984c9e41d095441341f8c406005890c99101e406d8f08d954,
  0x299a629707a93a52756bdb04a4ee2b45e17e95a584c3a2355f40101006049898ca360c81f3c2316d991100076f9441344a0617f46024094269e5b76081d104199023f64ceb3cd013156a5b1f47fcff,
  0xf4090558e3cc3c959c10fceb001af0942498e580fcf3001afa50ad6c1293b81ea4e31a2025a95be8d57d6d8400f80604994644073ac196223a050eb001af094249163b050eb00275130e800275120c5,
  0x13cbb00275a504a12dca40400a6697a56964a85f4ae214fd3a8754b8712d7e5f01c4f3001afa6275a641ea4ceea51b04a4ad0981809c1f094241204c7384d129d316ceb0c837625b68d00100a9c60585,
  0x4d071621939d81d0504a405989844f1c400a5e93a56964a85f2c221310ca874dc870b27e5f01c471001afa641e4a6933b8ad9d5b0a5025090320dd896d9b300402a8d812ec1a3cdc19d8471290110e42,
  0xa4cee4a4ada62998c80400e3463c210c4366e68e22c006be983bc5f2b5293b81ea4e756c29407e31a20260611609c25090481302a47a0583c8b288a8840bba92a5626355f5b76d8060e041645bd01c45,
  0x5f80960423051b16143d0b65e8d85515854031ad05000a66876bdb0a4c1e4a4ee2b6987181f8c8045fa8f22e8c624096042302c0363c369dc020500eaacbb05000a4e949d42200e386884a149cf2ec00,
  0x22c00a6287a6693a51af6c0ad079293ba757181f8ca8f22c030128c63d890d8029ddba05024605b20201b1125a1284b6901400299a4e87a61af07a946c1293b8ad7181fa3c8ba318900a3200c0463c36,
  0x258b0f48b2ec4d74c5c14a4c6a015069856102922c00a6529a4cee2b5b0a5180016350d831909aa15852761d3140bb00299a4e983b81e4a4ad9d6946c02262e350f421600050d84a152389302905585,
  0x624380d43208a3209825951bd1344574de2148bb002982b5b04a4eea4e99078140882122d8a626356d832018356448b002986bceea6693079292b6756c294050228c82609424084018d5806043601408,
  0xa4406f88b00299a60ad079af4a4eea4e946c08b0098a091b7624380502262c070858004a340d4060c8bb0a5be1024c15456748bb0029907a982b5af6c1293ba93a527522c02628246dc07050218d041,
  0xe43a0f991631b7649be01c1908c300741c406768f452155c77424c134570ee449542e07000a61af3ba93a641e4a4ad9d5b0a5014088210908b0080762989602346dc32018350e18b048bb128549524c,
  0x9d48b050220841c0c837625b68d001008055f80904c0a6058c6159208c30110471190196e761485571dd09304d15c108e6620b81c002982b5293b81ea4dafa51b09d48b0502208689629898d5b46d806,
  0x909d0128350029907929a4cee2b6946c1c660005a2232a72350f58a008360c45615dd89304f05414614280a5c90700005014000ee4a5b0a669805021070350d9b605000a6299a4cee4a4ad079afa51b0,
  0x108280298c406a36a01a1180007929a4db03b8ad9d580016888ca356280294c5215435604095f9aa0984a9e5a80683500293079293b8ad6be946c27571a53a6e350f6888c8436280209030988270504f,
  0x8d691628361344a22c4764a5f028255f88b00298a5c1e4a4ee2b6756c04ca22323c235a44439829d0a1d222c00a66936c0ee079292b45715980016888ca9c8d43d628360c41c760351484f11de405192,
  0xa8c441081a64c8b00299a4e98a5d29a50ef0785e9d6926c0ee2b5afa22323c18001635a458a008360c44c22e42a757b5d5d981847229928480a5717e97c2522c00a6529a4e75079af6c0ee2b58001688,
  0x5557b3d21e9bdfb1d4bf002759e9605b1649fa80a06262ec00a6693a629707929a51b03b8ad9d5af15c56a22323c1800163562836a269c0f4020c44622c59a745b699da0200911e385f84d0902509a63,
  0x3bc5e17e95a59702ecf04acbf3295fa7a6f4017b7b6723d5424ee172514f878ca00297a4e7a3bc5e17e7ea00afa06675a8cd9bded89d7b3d51e85cca00299a5dafa56961785f6292b3ecbf58e728054b,
  0x275a56969e970515605921e8967ea029f1e47900298a5c1ea5293a65b04a4ee2b4ef1783fa72350f5a6628090d9800159405402616888c8f081916828ba5f8afa26143292d5420833400a6698a5e75,
  0x8fc3c5ed71779dc8183f5551624d9482815614f5334e95f1431e4614b6161e40007a99a5e936c1293b8ad178ef9d45fa56965c1a68d58a0257e600af0da89a712b1e4bf9bdec57d6b4ea277ee1e1f079,
  0xa4d293b8ad6c29494e888d58a009a6020799099d1647900299a4e98a5daf4a4ee2b675078ef17a946c29217e5369a35628095fa888c8269e41a0945b120433c1800169c0f4020d84d1285c988279da3e,
  0x7929a4cee2b5b013425129d316d5f9f024130320dd896d9b3006a36041a9da3e1116b98e2b11d4b22c791e400a4c1e4a6756c0ee2b443a223260235a458a00a5312079980265f80904d9f678511e400,
  0x3ac2a1c4603d0f58007c7296987578846122b071001af9ea752b5293ba9307a946c05e57e7c8c688094241344a74c5b1e6a4a95898d5b701838645bd11676970195ae458acea5ee121f0009e9af9d699,
  0xa4d296c0ee2b69907a940604813024094718ca8f00c0408a8863e9c6042d0d83d6ec4710da11f1c41447100129a61b03b8ad07e3562981714090b17e1f0009d698a4a94a569617c5e0604c07c2745826,
  0x3d1585c95099e66824ce1852d82e143b09488e05458af002934a4ee2b6946c2758d58a00a4272c4a24c00a66934a4ee2b6750784a136320129c00e8f63c3d0d8226ec47aaa4e8fc5c0325022c009d5af,
  0x4a693a62973b8ad6bc5f07a946c05ea4a95a58ef5c0432ec5c1284d16c488d58a00836a2180a269b69a322bc050f409684f05fa9e094263fa79989ff068274023f9da3e7b43c779dc0fd94054ba614ca,
  0xfc590fc00a6697a4e98079afa49293b8ada51b0a56963bc1f8d58aa403d8c8ae084366e8f10083c541de771b2825580fc230910e1852d6d63370e0b0b4093e4a76164f852232d094366050fc00a6675,
  0x2d27285d424ec9453e1e0fc009d697a4c1e4a6983bc5e17daf6c0ee2b4af07e322b843a7a3562a900f4f15c0bb1704a1345b1217299e66594721b9ed7fc7c092aa5f80b0fe500303f002756c0489da3e,
  0x3f1633f625805122d2050fc006c1293b8ada4e759e97002c038d6919383f57d6a9fa8089a810fc00a6697a61b04a4ee2b6931785fa56965c00b00e35a464e10cbba201f62a902b92ba783f3026f7fd7b,
  0x7bc7f1c800a6697a52756c2934a4ee2b52a07a95a585f6bcef8c8030128f63d8a0258102c0a1308b061285c04a13402a202d6169c0f6a54ad2612043aaa4e144bb24c5c9ee50948e0030d99d8449443f,
  0x4a4ee2b675a512aa5696a49af178ef8c8041c57e00e8f63d8a0258108c0202c0a0d92ba201849a9c0884c1348b4a03f11e4d16cf29443c6fd950bd2161221428c43061d2654d87225184f73e0fd9cde8,
  0x8c688109b48cd8aa444702a34648051c8009d41ea66933b9b0a51292b4710604813232a3c0301022a218fa717e0b4366283d0240b009811c9cc739c41642f1592e642500f0426fc0400297a65b0a4c1e,
  0xe9c76f9db648520b81d66dc81402e0001e4a4ada65b0a5288630130de91105c004c009d41e4a4ee2b693a51b0a218c1c818131b68d18a01c0161a426984304c59141857202e04c006c1293b8ad07a93,
  0x4c004a693a51b03b8ad6da3462807005866040905c0004c13001b0a52932b4ee4a4130b9b68d18a01c170058604c009d6992b5293ba936c29407a31a20181204c0de91a92788d6616d18901c061643e,
  0x275a65b03ba974a4ada4c1e4a8131284d8c6881204c0de91a92355f5b4624b0018121043e0e9916319201c190763d16c5c779e06727b0b8009d5afa66946c1293b8181201308c2a05c37a46576d03e,
  0x4d8612809631a60f25b01c00a4c011c400a4c07130002b4ee4a6340f8003b9296c1b605c00a62756be93a51b03b81e4a4ad060710101f09e8804c4a0b9b68d0176280708c01619b30258c6983c96c04,
  0x328009d44a2fc009d44d134009d56f2e8009d55f2bc0017a002b800178ef81899000ad3b9b060493001af44472001af0941f001af0901300293a60eea51b09d41e4a4ad07db662801a723401e8806027,
  0x624f1002990dc370028b060e805c3e6284c1c40704c1f1c8263ac932642a47008a8cf43d41a2b8cd338d9164e0002948e0d9002946c242338002bcba06027a2c4d2fdd33297a5a97b5ae2d334006c23e,
  0xde910baa404c1f1c8263acf13cc990a91c0e0ba3d0f5438ae114af4784d2fdd34d17a5a97b5ae2d4e4006c25c4d0003a1114605947800a51b0985180029472911002946f50e000ee4a5b06dcf30001e,
  0x4ed3a5003da693f0602d088c53a01307c935104710da11f1491447c00294711490001e6ed44001b0a518550c00a4c02504002b52963d40001b0a213f0029300d3b0001ea3d3a000040628b09d168c4e0,
  0x24c2302c0a4fc180b543a6926a70223a04d0fc8b11d289345b3ca510f1bf0bd2155d582c4f883a135343f000ef4aa0956000a518455c006bc2308c00a4860180003be05558006c2946194400020a369c,
  0x18314e8011390813a4ee8d0893f5029c0b69a6283d505431f1440240b350d7374935583f3394d524590bc564ba506183c109bf010002b529641860029490d4d000601f020a353b4e9406294151009,
  0x12a7dd4d001af3f4fd000ef4aa67524000813ba353a5018a1f139024935069c0f69a02d3f0602d088c53a0ce535491642f1592e941860f0426fd2e00297a652b510002b4ee6c17e4e400a5a958883f,
  0x3514324c99374ba558b44b8bf22cfdaa843939895e8bb6218b5acdd0005f8058b001b072d890004d1802362941a68479345b5e8f29443c6fc2f55cb13f56a5b1883f40017c5e7fd88001492f0fd534fd,
  0x8aa5d9d946184c4641460012a811900029218461000ef4aa0b63c00a5a958918b00296a56233f4003be680b80006027a2c2e01c0700018314e80813a1f13ba34224fd395029c0b40b35d44629410240a,
  0x300003be64518009ea7e47000178ef7a0e0000180103f3768b09e3101c1307d141c8263ace02642a47037a44603d0f5a917d3cc2e2b8f14dc383f50e564981158b5191e010002bc4d2fd7074d7a5a98f,
  0x1cfe3acfb3810357caf5bd1ca00f5a042e51916010003bde75bc003bd5f57c009ea7517a7c9f67fa056f57e6657c006bcfb3ec0060c204e87c4b93ba357050139628bd300e02bd1ca0281a0d46a1686,
  0x3f800a5a958755f00183010184002e01cfb3ac2a09813a2e3109cbf1e6a5a928a3ccf12c038438454d17b5ae6e40c00a4e972c0b00005e86cfe0018357ce02bd1ca0281a0d46a16860b80060c18010c0,
  0x724795917c5d2a5a919b6597d3699d0005f8599b000ef83198000ef81d94000611899064c00a486218800a5a95885780005f7c903001830611601d14011000b8fb3ac2a098e83d0f53f903445695e15f,
  0x3ac2a09a8b8c53f09cc51e5645f2a5a919666d7d36996002929d55b56c009ea7c67800a4a755715c001833f8073ac1801106401031f484205934502e3ed782402a09a8b8c53f09cc53a190191f15a511,
  0x60044190040c7d2108164d140b8fb5e0902bd9e0a82607c27a2ce856c6474d74659115a55f67c7f8acdca454b68569000ee4a5b368400a297d370dc0012a7e19f001830107d2108164c184002e01cfb,
  0x9cc53f903204841f5782419363d946619d570675a5fa1e96b57d965f417368375391e684bf5d1d319c0007a466840060c04061000b8073eceb0a82609e8b62aa51c5411e4ce6580060d9d570fe01ceb,
  0xa2e314fc273a28a5f4173cc71018120dcf14591e0e0bf5b564439d36704516c1d9da45064370001e6451600293018060005e7d4fe0005f179f43680060c1845807450044002e3eceb4182a0981fa2d3f,
  0x3f97864c605709063d940dd4e62a91a9471a8c3e24ce937c1a5a5a516511725015905b5d2766444453e630f800079d464400a5a9589569002990c54e0018301018400da210fe5702e01ceb0a82607c13,
  0xa82607c1309e8b3a071506a324cbe06867335113385919c0060c1a06c99368812107d3f993181562711d63d873b4ec5a46700183010184002e01cfb3ac2a0981f04c27a2cc53a11419cda204841b07d,
  0x4dd488a46700183010184002e01ceb0a82607c1309e8b0f8992e867628f15f4f30dc320e1372bd1e43a29134bf115592949874e5d9d98f8a16a4e1933103e002990c832001830f899010184002e01ceb,
  0x981f04c27a2ce819c79368372106c628fe1c6a31809306e6a068d54756961cd619c0017a6b1e40060c3e01c72010184002e3eceb0a82604e8b8c4273a0af19c71a928a1e5964445919c006798a3c4f3,
  0x10184002e0f867a1a84a08072bd9e4728001c0060c3e010184002e01ceb0a82607c1309e8b3a0da0dc841b18a3f871506a3570930201a3556935a3f8e4bf164ce01c0060c3e010184002e01ceb4182a,
  0x1c204fc180b68da713b4e940300dd4b9702fc04315091dd8957d6b52e2b0f80001c20a347c4e53b4e9406280924d2e02c0a3a08b0600443c2a0ba815a4370a8006bcfc0dc006bd120b8006bd130a800,
  0x8d414fc180b5430280ba703da969a300dd088043a1579e40f11d8611042655bf361095e00f0018301c204fe8d1f1394ed3a5018a0249349d2e02c0a3a08b0600443d0d300dd64d7863ca41640060caf,
  0x2c0a3a08b0600443d694a0af5c11ca002a4fd0d0b69c300dd2fc4d3162903c2f6256b8ad7b5554b19e4d57cf916c777d990945784ccd86540f0005e3be0a19c0060c070828d1f1394ed3a5018a02493,
  0x1f1394ed3a5018a0249302c0a3a08b0600443e9c0f6a55113f434c0374bf135694a00f308731c1868ad931dc442ad5552d8f660647997c66c0f0012a80c770018301c20a347c4e53b4e9406280924d2e,
  0x3a24e934471c00060c0f0107d1c0da0f80001c20a347c4e53b4e9406280924d2e02c0a3a08b0600443d3f435702bd1ca002a0f9931640f200371e40f000ef4a9ee1e40060caf01d2e5c11ca002a0828d,
  0x1f1394ed3a5018a0249308d414fc180b5430280ba703da969a510c03744d088043a188368b43087361a501f44411cf21d9956fd5f0bcdb55c230005f7ec7d000070828d1f1394ed3a5018a0280b4b84d,
  0x266295e87363e2b29804001831c0074b9704728003c204fc040610d2ae8d1f1394ed3a5018a024930b4c0374bf314e811d55aa8438ad8958c430012aa7cab0027558080001831c0074b85c16c0f0828d,
  0x24c3e0102e164040018301cc03752e5c17808c8047004a002a0100060c07300dd5e020a347c4e53b4e9406280924d2e02c0a3a08b0600443d3f435931c05b03ea55c04d472802ac375a44394444654d8,
  0x4a4ee2b693a51b0006350d8029de5e0382d6142a0029808421000040cc0715a8a62941a703d7180f118180a64c50c1508c00a4c05060002b4ee6c18003c006c25301c0001c204e87c4ee8d5013962809,
  0x7604f1401408e8b086779782a0b42b365432fc3724c3e0241b111397941f11e399401608c003b929079b20f8000103308c2101c56a728a0f65e539d813c140ad8a0aa8b0814104c2f4e55702c3700299,
  0x294a4e994a5b03b8ad6be758d4348c8220da77628026140e00e8f6343d94d8168c0906c501585713d7e6925e0944a6edd111c2b9423905803002929d55d0dc0001033a298a5069c0f6a55380715c56,
  0x1d8777cc651f0002209f2818f1c80016c700002e16c71628f13cd4816c000ba8a24d8a3545b000b05128a164001c92047d8f10c000cc0460c229dd0b3069e3190306d640d0003bdea06c00a4a7556816,
  0x2ca4a549513cd980b89f000ad3b9298d87c000881bc791bc0060c84205931c8e03f86c1807c2206c000fb22071628f122d36220003b9296c1b422c003ee8a4e58a2f4880005960d782909728d5f66c7a,
  0x56c6f5e0a425ca366c6427e8aa7007a683d4b5672825e1f02103c18928e43959824c2e0b8000128a62a9a2910008022969214899824cd52800001097290a366c6456c71a3406628205f68b400128c47c,
  0x380bd1b82e000ba1bcaf2f400185932c06d2e8003bd2a7b0b0001831c0720fd782888f290ab63ca52bc0017c5e844ab000611886c27c6d2800017a0227c00178ef7ac6c0005901081211931c86c1cc77,
  0x7a47310000109029c7030a8aa700753a9a6283d5d941338567604f050f73e25e310215641c0d4c2000ee4a5b831000178ef820c2000ef9a4c1000ef7bcc00019e472802f8000b82e001830b8a02bc88,
  0x1bc0060c2e1c0af220c12f479525461a49167a272bc0060c04220701ec7e1b96f51860a1a85a0cbe2006a1a5f6300c118df130871a3406628f10817d0ca8b45c1246231718c440976159116684f30400,
  0x5cd3f07020245152a4006c1d224400234910fc72001831642e1c0722bc811bc885e0a425ca363d5f66ca51e8ab1dc91190671bc0060c721c0b01e5491a4a52a4be2ae832468519e861906f5e0a425d9b,
  0x1fdfe199f62bc71a3406628f108032a2d154523105c8b31116105735944c2f63d394af000ad4a41e630bd00004a2807a4573594a9a2c204ecc3360d793a4b4e4471141307caf2bc00079bc2bc0001007,
  0x802607e8b8c4061c4f10c916130c46297d0dc62185fa7f8162c4663d1f63163c5944d076402c400a51ce314001fc78308c300296a561f3080017e0d30400165830107e0dc62184701c9582908f0fd8b,
  0x6bdb03b8ad60005a2235a458a0d99297c0a0957e334000128a62941a703d058374e4092d0b824d43925244c5c62c42d2c4003b9296d4b1000041c68d2c58a3c42022e8b0e5c63cd240e4000105960e8d,
  0xef994a7000ef7a4a50005960c041bcba2042e1f87b0dc62184701b4882bc9929c982955828cc130dfa7f816199f60e68aa7007a692c594b104cf63d093316593984d11e773342126000a6529a4c1e,
  0x28c97058810dc70359392d0b869c8067a2723c99304b14b0b1001830128aa6a9c28c97058810dc7004cf63d0933144d2016c67a2723c99304e64b2779642111ccd3580060d46a188fa158ba0c692f8d5,
  0x58a425ca330cd51b9fe2c471a3406628f108032a2e3171817311165944c2bc99305240e4f33484122c1f3d8f4900c51342e000981bc611c0a7290ba2042e3546e2bc8f1a99e89caf00183a298a5069c,
  0x39e4e1880001071a3406628f10817d0ca8b048b38c5c605cbd311164951d10565132411b8e21006f1bc002b5296386f002946c1be1b800a5a958803900059011831c02e1bc610dcba1ec7e20498294a7,
  0x3bded18c0060c822042e3f4a2258c1518991ec392149d279691a86263ca68b87f06cc018c620018316404184620de13199fe1e0c357c6fa2807a698aa454259566504ce134bf335e5a2c2154c209dd3b,
  0x2b0a85a60e63c6a1815c218a655a2e20c1b198660000419871a358a3c4200ca8b718174753c1b86600004a2807a698a50965504cd085059dd433786600183208810b8fd258a2304621b063190620005e,
  0x4a31718173111a4f06e3d47c551325318f77d25158573406600004058075946c415c603c1c468c76946c00004a298a5069c0f69a538070595b50cb51f0f7051895e44f7606c0018351899208813f4c1,
  0x550569306f0018316578258c157c651ae731980060c99208810b8fd188a71846618cc01ec7f1a4396789d8b98f29862001830115b1854626482204fd19066255560e4161b071a3406628f10817d0ca8b,
  0x550271f07e00004058075987e7180f468c76947e0028a629414151f50d392d07e0019e8b870000041be8aa7007a698a0f565504ce07056085269781c000041c68d0198a3c4205f432a2c124623105cc4,
  0x70000101656c71a3406628f10817d0ca8b04a3105cc44f1661b9df3d5321f08500183010601b4825a4813f49e0e47b3f8aa2858f070805916c1c06b1d0c21f871a340662999081975f410a2d6605c91,
  0x2248c2289e0e46c1807b27c660700060d783f4963046618c641980017e0f1b0001b46aa04be1880060c822042e3f4991886d5a4aa278ac558391807b3f8a027d5b198a11f98f2b81c19080304701b085,
  0x7a57c7e204000107ea2a9c53a9a6294a505d6339631f800010710198a3c57d0c8db4619958c7e000590b881208fd0707223c925e07b2386163c6222569070004aa1c1ec0060c822042e3f41c18969,
  0x5a4890fc8a2308e200be1c2821ce84a188e000590115b23c3f240819cc6566c82214710198a3c57d0c94736d182199913c8e00294950860000420a8aa714ea698a5294134dd6338d913c85001af44082,
  0xa195fa1082a08be200815cd7701c95a3406a2cc48c48100294708950005923c625a4890fc902288c56c8ea04be2008566d5f1947a9cc8e00004208851c406628f15f43251cdb460866644f2140023c62,
  0xb8625a4892308a5e0811b15b208c157c659b2731d06b1e462000625a48a224962143f2019e1c2291cc820005960cab2c0776406b1815f1b0941b000164041882e5a4895e01c2e88f0fc8e2c0771cc7a,
  0x4a280762975504ce1e0000104d5f06ca2a9aa9555541e51b0000128d018ea081a0a2d155d4911b00060c6c270391d8fd18c7228864304630005e3be661b00060c6b1e079380741ac0060c59070ba,
  0x3f4a22a866198001647863ca6204004aa711e0006bcfa1a40060d5f1ad5b1e54918c751a439678702749c8b09919c84240645a59b1b0630006c1e06c000041e071a3406628f108032a2d188c57531078,
  0x117856c62070ba0b95f1ac631b4695a46623c9063d981919b1b07020075a294ea698aa95412f150365d658863000041a471018f10c9351d48638d6266475002949e075001831ad7826481270391d875,
  0x6283d52941758ce13c5605119118d90842a0a80060c041a49656d9e1c07a1ce29241981919f1fce01f96da786ca2a9c53a9a529d61a40001071018cf6686c000661a400370661980052d8aa707119800,
  0x190003f5981d864534630014963c6d285691180056c62070ba0b97818c960fc692002a0fc000102a1c68d0198a3c4205f432a2cdb462316664a1184f52814219190a800079dd118000128aa700753a9a,
  0x128a62941a703da694e01c661c19e0a8ce598568a5d8235638bc680018316404198801a9692849b63c396508d1a060264fe18c6fa2a9c01d4ea698a0f5413396615a737604f050f824c083651b46a5e,
  0x2e82e1188d56c661919e1c06b8a4741e59f1a0691c4065918a6657d2c8640000456c710198a3c57d0c8b24619958c69000042e82e1188d1919e8a4661c0741ad9f1e55ba2a9c53a9a1a1644b5d61a000,
  0x5d23d18c0060d9455890118002849b6503f001831881c2e82e0fc462349a55860190391b4841a8793f4832a070304aa196130e40060c592349a558600e569284632a0aa66c659b2731d06b3083900004,
  0x5782e00183a78c63301c40c2a0005960c04070ba0b8620e4b01dc6d1ad69640600fd7857c46250992418f18e8aa700753a9a529737582a5901c000041c68d0198a3c4205f432a2d1536e31458c413173,
  0x338074250d0a9681cc791dd641f4760b99e5e03957e2b21c2e0000416583184071f4461d95f198948c078264390fc9d19c390000456e8aa70a9a6aa50f4215425a978f70fc001785f5f1748443900275,
  0x1e40300033010280813f08e8a6280714ea80b02f0faa51114e504ce2fdd600c160dc93025a950c3410c229dc5a0a9785a12148d8b59c2e00c000cc0416437058270813fa298a025390b14150c229dc23,
  0xf4074ec220225e1f055031ad020000cc0408a774fc0301c53a298a50423338bf0ac2d0054324c0e04d574e40b02000a4e940080102009611a9068010000401c530de8a628230a2a80813f00c8842107]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0xef2991d81c2a002999d41e4a5af6c0ee2b44894c49a229c8d43d628360c5d8758551603c7218c094095f81a00275a4d29a51b03b8ad8d58a00a42128090057e0980b000040ce8a6294108cce2fe9c,
  0xa6356280290a888c8f00da89a703da44314add23342809c016058c091121117e6d5d7351728461a249304bc2c9be705142c00295a5904431fc7ce231cc2c00298a5cef178f00aa062491582a082e42a,
  0xa4e946bd296c0ee2b675a485f8d58a00a42128487182906a535684960005a2232a703d15458749c80a027095c98d97e57453029ac0a82c5c8a64761909400a6698a5e93a501e6bdb02b5293b85f1788a,
  0x5da195b8bb9be744107f7ec2c00294a4c1ea65293b8ad6c275a485f8d58a02836a21800159211c096044871830124029084a6b025a703d9302906a5356a32a45d29815d14c2a0b1722991d8642e0001e,
  0x56849a22320240a605926b02411c2e0d452575d00a9720b0a64761900800a6698a5c1ea4d293b8ada51b0a4a751785f94c578d58a00a4214c4e12d5d71a888c8f0a703d0d8314ad5a0b0557617284574,
  0xc4565c5d801400079299d5af6c0ee2b4487182994c49a22328d6910097e090266040b148533366011c0200294a6529a4cee2b41e6be75a49b017c2560005a72350f4361224c628029084a7182906a53,
  0x282c000d4384e263c2a0005960c055c8252ad1d0940017e170940060c995591d01400a6297079293b8ad9d6926c05e3be888c8f01215a94dc600975016068151d00800a65293b8ad6c253a72350f436,
  0x3c156294150dc60a423694ce2fc1a008160951501c5302cbda94440624a0400355c9304d390dc2a0b1781c8ff4287ba78f8411f3008000128a6294108cce2fc4da703da2c274540f1f178060cb6b1a8,
  0xa8447794cd110522f40b00c0001033a298a50423338bfa703da94070dc5300c080828b09dc603c7c0601550c2902c932f413111399281055c02320c922079008000cc04165830202009e9ca283d1f28b,
  0x71a8b082770628a6294108cce2fe9c0f4079787c1540c6b408000040ce8a6294108cce2fe9c0f40700dc69de8b0b4180825e1f055031ad00c000103300a8a6294108cce2fc4da9407084220a4200a027,
  0x6294108cce1700714a9c0f5e40202b71a8b0827700d43038020300d941571082f0f808000040cc080adc6a2c209dc03a298a505430381800823338bf136a5a45ad035579382f11c3e7944402c0001033,
  0x54130994324c2900401001b0740030028a62941a703d00d43008210880f0801509c7c008000103300a8a6294108cce2fc4da703d01dc6a2c2002c5c1485d790086a409028933caaa008000103302e8a,
  0x240001d7d020000098a01c0000471008000cc04a2a9c08d8aa943d504ce134bf008ca005c6969d1a2c4407c204e40c02586004000103300a8a6294108cce2fe9c0f4070842203c91080181705293003,
  0x6bdb04a4ee7425c090456dc170000f030541585524415000100c812000023c4100000602833010c403c00018040ce77038000300705c0d0000ba2c0c0000a0800b00001a340a00001018060000800412,
  0x302c2807c000600e0a41a00017048071b818000150344005c00050091f0150000302c2705000008040cc090180d0380c03c070480b0501566a4c13c404606e2fc294d0910ec5205c034382600c00,
  0xa068351a85a1821002755841e0000d2213e4f479034000341001c1f0481a1043878d0e114100000a0cc04018100800702414079ac0e81922c2104c19000ad3b982084000799207800048060cc0a45820,
  0x600e03c0b00c1e0dc1b4129e3fd882dcb601576454225e08d5c98f0140017e74088000381860c050945b22a130140006c225901b0005f7f4220000f60c1803859079682fa9e0847f411641f41e00183,
  0x6680e15c50910190740e000020041403c0905c0a02007010330181507c12068180398300c0b0819a4604d14419076440dc536ac103cde02f4130581122e4a0ed0e0341e06d04a78ff0141c3440e00183,
  0x201301d0000e03c550380006401074010001e08819064000380f150220001b1341e00018048074601b0000e03c560600002406008040681f01c126680e2fd014604f03800018020100f0501f02401,
  0x440003c0722c100000f04c0f0000c01cf303c000381a0481f4380e0000e0543b03800020060cc0408a4a0380002808044080000c028bd028000301808810030000040f14c0c000010381f0301d90401,
  0x7004000010800a344040000d0100a018010641b008050040003c1402406018002b4ee5fc0600004058040000401c1805c0c780040000206c510100002004018220099900800038100440d0340000437,
  0x100102c033fc010000500421004000041b0096400400014be014000041b200050000403401]

private def cert : List Nat := cert0 ++ cert1

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3.refute 10 10 1023 63 623 83 0x1bf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f91200000000000000000000000000000000000000000000000000000000000000000000000000000000000000001df7900000000000000000000000000000000000000000000000000000000000089821cd02004b7d0000c72f07583000000e32306003000000d70e06580000000000100000007b00100000207deed74ceefffb000000fefeffff000000abd0b9f3000000e3ff9e000000009128e002fdb000efdf5bdb00000089006000b5b000b0282000fc000000130002d718680041300009e1b6800000000000019805b20f0a760220009b203921606600040006e046000031206ce95af9e60002064e978c9e6000200068486000017c36c797969e60001ae4393159e600060002e4c6000035fffffbfffd2200df229dffe1620020080380009403190104bbb1fe0060ed73000e01fc048321c70e00f464cf73c70e01fc _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3.cert (by decide +kernel) a hF hC
