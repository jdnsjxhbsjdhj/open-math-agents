import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1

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
  0xa4825094005f29209024002660541204e675f17c00291a301505400998139ae6600291a301304c0099c1299a6a9980099c1299a6999800998129a26700291a301204800a4a9199a6799800a4a9199a66,
  0x966a9ac4e14a19a4c009a66800a6b002699a0019a8009a2409a40099a6704c140541280e4101c0357668000250902390404014075a4070017ba44140500008c1204e679997b5ec005f29208c230017c,
  0x96a8da3a6496800a3e8e96a6396800a3e8d98a5a0028fa3a5996a590028fa3a5996400a101299e89a1000a101299e88a1000a128da3e87a1000a128da3e86a1000a4a91a1285a1000a4a91a128400024,
  0x990005ee670481504d7c08e66880330c0170617d63d8e0a84166e630025998a5b9f6620026204a679f2620026204a679ee6200262a3a8f9ea6200262a3a8f9e66200292a46629e26200292a467798800,
  0x97e609944163c1d0696102c9b21a1d8b0b89dcc122d2e8bd0c439b48c05c4707c7685c0025996e616da77000145f0250926699c1304815a3a8f01e4100d5d004040a42a5b57d270870741a5849b219aa,
  0x9800790403574010116926c868b2772e0c222dac8bd0e63c0096a590942408c1499c12998130557ba368fa397c8803389a638902d6344e0c18b8e24100c075995d004045a40f96e62a0281a0a839725d,
  0x8e66090258e007904035740101220671958659f0d02686d790b0095a9a00002499a6704c12a3014055a05f4421041e0fd95654000942408c1405412998139657ba368fa3a5b98a80a0682a0e5c9765f,
  0x88d9d9e4265f41d069610740008d7c0926699c130482505015880338e2410100700d5d0056d0a4306782c88d9b9e03485047835780f6790001405407904038fa150704782e0d0f678002670501504813,
  0x1d66574010116903c09880330c25b98a80a0682a0d8b6362413a6466d9e1043d1702d0599411d8f07571030348761f0b82c5fc5c0017c094240526699c13048158e2410100700d5d0056d0a62068030,
  0x96a8da3a8f99458358d950a2d7a9b030ced4b5d7160009668fa368e96daa15c5830dba73d113e4ed7a0580001404815090079040357401586060659d00259094240541308e665ec1499c1298e3890403,
  0x574090cd7111e3c8702f83446114305d4015a40f96e62a0281a0a839725d97e6066e230f59d5e0220700c270875f6128462e0a0212d0bb60c585f9184b4c222e336c10e160009665a9965b986354b400,
  0x905c880318e2410126300c075995d024338703096e62a0281a0a8300571118478f02f1602a9917d631930882181846002590941405423a30249981399c125ee8da3a8f8e2410105c8803198c0301d66,
  0x165d16a91642d096b2363092e638460026604e59a3a8f96e62a0281a0a839725d97e609de41010031645a16d2c6adac5e0671d92f6f0590028ea3c8626c9c21daa16000964150957c99a67048130528c,
  0x6344e86088275b51180096a5999c12050250902399a8d5f28ea3d7b0541398e389040301d6657409880330c25b98a80a0682a0e5c9765f98265004045a45c0c61c1189b21a2c9dcb822e2f1616d0a59b,
  0x2599685996e6594e549563416c00a3a8d1665116400a3a8d940590026704a6696414094245f0130568ea3e5b98a80a0682a0e3801e4100d5d00404880300ce63598091188927808035755b4310a42b,
  0x1504d7b6358e0607600059998131725996a6596e729ce749d67694e5495a577ca5819c001701299e71170001701299e70170001728da3a6f170001728da3a6e17000a4a911726d17000a4a919b05c,
  0x541204d7c99a8ea368f118678e00790403574010116998d662809f16c876c08b8b8b4032200cc7613a2403e6596e729ce749d6760c041501f32047d7606217d006aa1d0a8ff4719e6c5d51b51b7ec5f,
  0x568d08d7c99a6704c125ee8ea3e8c8803098d8b118678e007904035740101169598a016e6596e729ce749d67621c9f8b9b02d08b17d9b0a97d351f46c4f03d861325e017c001725996a670942408c14,
  0x5ec141186798e389040301d66574010116903c099965b9ca739d2759da200cc301d98b1385f5b4290ad9b0f441501f31841a351f44721d02d62059948204717c005ee128301618400172599682509014,
  0x901504d7c0a6200c19b17c3f88c318e2410126300c075995d024338702c0ad750204619c015a40f9965b9ca739d2759da066740b81c216384e5021d7cd1c2200099c5c9665a048130942408e665f015,
  0xa3e389040401c03574015b4298803066c5f0fe230ac3198d66024338704619d6903e6596e729ce749d6767d0880881c5f61259461354210f5808351d5063740d046d0880005c9665a0502599c1208e66,
  0x126300c075995d024338704619c015a40f9965b9ca739d2759d8305b4290ad9b0fc883506b1aa12185f3058d54f9165962e7e4213f9808cd1e2200017259968235f0250928c998135ee67048140568e,
  0x2057f6a9d80a06d4cd7e7aa11364570026604c5c9665aa3a8f6c26596e729ce749d6767d1b1179d76a87b7ec6c28dfc5c55617800172599681504c25090239997b5f01499c12a368fa385f880318e241,
  0xc03398c465985b0240f19ca017c315d4880308727db08b88b2d0bb178d415d7d0fc2a66c460005c9665a998135ed7c0528f99c12a368e8b86716e6596e729ce749d6763506b1a97d849ba7cc1615d16,
  0x57401012195a43d17d7603c6a0003d1457717c0008e6704a6604c25090140563801e4100d5d00404866200c59c8347610c5e00025090140568da3e8e5ee6704c125f02399a3801e4100d5d004045a620,
  0x84c2106d6220467500d4170460026604c5c5f2729ce749d6767cdf44705c002831608100212844211ec0099c140541299813094248e007904035740101220865790d06b0002305015048250900790403,
  0x2622f20c880028da3e8e4894a4da2f2040099c129665a04c239982509014a30155ee3801e4100d5d004045a62096e6598a80a068211a25671958645e0d031144521a80c0340e1ae1b03c2e8f0431ec22,
  0xa368e2709b2c4b27989d000595ee539505c955407d1f23a0890028ea3c9825dad2200099c1299813164140563801e4100d5d8828b94881220895986b98c810028da3e8e210992be3222400a368fa38ae,
  0x5ac462086b20c888f0435a40f0380c148518947b08a1306c2158a2667c81a28892705826c9d4b0a043933464e8739f52dd2c0028ea368f7b5f02ed1b739330028fa368e8bdb02d519229ed770bb4b000,
  0x300d0386b86c0f20c2e8f16b10c821ec2284c2106d622212c3510c8bdad2d4b81b5f514800a128c5f02399c140541299813094245ee8da3e3801e4100d5d00404866200c59c1786a0343486d950b82a,
  0x26200c0335d43162c015a40f5b4610a42b06a1802d6205994820471780099c12a101308d7c9982405025a30155ee8da3a8f11881a2a3801e4100d5d004045a6208959c656191782a0d0311445267c6a,
  0xcc30011750c6241780c1a82a67a180b45e002670942408c12050159981314a638e24100c075995d004045a40f026200ce1d8782d1a80008e6704a6604c250917c0557b052389040414a6300c075995d,
  0x9981314a638e24100c075995d004045a40f026200cc6b8761e0b46b0026704c125f266a368f8804649456148330c02a4659e0b51b87dd54146b0026704814054135f26614a638e24100c075995d02620,
  0x3c09880330c008209ad1d1b24b00c5b4610a4dc88d2c0002508c14056670482499a8c04e201192514a638e24100c075995d004045a40f024330c06b60c7b088dc84d8c0852c002670942408c1205015,
  0x2085298d6620c882068a94e540222048c0101169064dc5862d2ecb73bdf58b1f72d486271dd9559c0010c1a9950026708c1205015a368ea3c250917c9981314a638e24100c075995d118838bc0101169,
  0x99c1405412998135f28da3e3801e4100d5d1188214a63598832222048c81a280101169739152ecb77e1d17dd4821c8a271be67c000942408e67166840501299813a3015a368fa38228e0079040357446,
  0x8755343df81b800a126709423054120926604c148e00790403574010116914a63598a01b846208832204e03c09880330c081a280c6562460c311ed9c88d8c0859311d7167cb52e1f5654000942408e84,
  0x2906d6b52c0028499c230481409424a326604e8da3e8e0557c14a638e24100c075995d11883004045a40f026200cc302068a1383d1045e020824b0881b8a06556d184290ac2288cdc06a2d584b702df5,
  0x99a67048130568da3c5298d8d880318e2410100301d66574090c0335d44620a0d11d7020cb72e1ce670000526699c1204c15a3a8f14a63636200c6389040400c075995d024300cd7511882834475c083,
  0x6f8e20026708c140541299813a397ba10250928da3c462068a7d4e97a23801e4100d5d004045a45298d662d4838bd0e60ce288123681515b5d17dc8a271be544005ee8da39f5544e97dde842da000014,
  0x8a070fc000942408e8e5ec1499a670481305684a368f670462068a14a63636200c6389040400c075995d024300cd7520883221f5638e97a0015a4b58be1c4398338a2c834475c08648cb4745f72289c,
  0x5267048155ee8fa368e99813094245f28c6705298d8d880318e2410100301d66574090c0335d446208832220d11d7002c088703f638015a40f2068a8b1f5218b53a62f7a10e60c21544e25b4610ac2c,
  0x839b24946e0002509023a101499a67048130557ba368fa385298d8d880318e2410100301d66574090c0335d446208832220d11d7063881a28015a62f6b4b52e06d1d1f56c9e7354563ea3354400a1023,
  0x48239986e14a200c19b0a97d350298e2410100700d5d0056d4b0e24b0000942408e6704814998130568ea3c5298e389040301d665744620c09880330c001011691b98d0c575020824b03f281ad54474,
  0x4c125f291a4a90a368fa382a5f648372498b64a93a4b9359c00025090140557c99c1208e6604d2c1484e1ba200c19b0a6389040401c03574015b40c0aa630c4518906a5440009424050155ed7c99c13,
  0x81a3e0859314d951d1ad1b80009015a317c08e66a3a8f04d7b0941499c121b8528803066c2a5f4220a6389040401c03574015b40d98d6611883024331d0dc6c98b631250c4168fa1c5fc2f1d00099a67,
  0x14a63598a0026200ce0d38847291701d000054235f266a302504d7b99c1209014a3a8f14a638e24100c075995d11883026200cc30004041b99b0a42a5b57d034224b04e5461c5d6472099c630165fc2f,
  0x4a6604c1408c2514a200c2230a6389040401c03574015b66362c3111882598836b5692822d220090cc81a284e64c4768571450a47d59f2d4e2002670942408c1299813050158e007904035740101169,
  0x4824050258e00790403574462085298d6620dad004045a4a08b48802009880330c081a2a2362d8c0a4310596d8717f0be0608474138e264c3d11da65c514291f567cb51d000a128da3a8f090155f267,
  0xc24a98d6620dad004045a4a02200891c6e48c332068a088749201a3c2495863066d9e290b7304ce0fe2c7d5c3219536f5f81a14879dc61f8567b5af2710b5b46800284a34230568ea3e6604d7c5ee67,
  0xf441186120307b84583439af158d16b86f1d0b73a87a585f03c51b74c560028da397b7d5e83a4740028499e900501204e91a481508e665ee8ca368ea3c250923801e4100d5d118828b64e9364b14a20,
  0x11696b4a01a17d0a99b15a0d0fc472917015800a1025050235f26704824998130568ea368f1a17d0a852880300cd9e88d9b8e007904035744620a63598836b401011692822d220081b80f02481a284e,
  0x88cd65841c1a04e0f4411840c1ed8309a3911d426506800014998130545298e389040301d662918d825421a00009424a3a8f99c130497c08e66050158e00790403574462085298d6620c09880330c001,
  0x99c1404a66a301504e3801e4100d5d0205298d66026200cc30010a41a0225841a62c31509711a000096670497c08c150926604c1414a638e24100c07598a41595d020010116903c09880330c17d0a99b,
  0x942408e900568fa3813a46929981499c125ec569323801e4100d5d1188292c52880309280891e63598010116903c090cd705c44e0d0311458b8901d9200c9246a678268e6150682f0b2125fc1607400,
  0x99813a368f0745211e3801e4100e0d8f0481a15d004045a663598a015a4c1188292e200c24a20c88022471b80f024332068a9224966d9e0f4410bd9d0897d84861030a71ed83439331d1191e9ce1b800,
  0x11881a295d004045a4b52e1f51bc0005667048145f0250926604c5298e200cc308e00790403574010101d11c481ba2362d8c64c290a8450856d60c0c1a86e00284a428e0941405691a4823a326704824,
  0x2085298d6620c88022200cc302068a004045a4a01a06e02c6f738b77d4e266d9e0fc4e54df81c5e62d07e5b5d30ac2c4961f0fc005f107455f8388000942408c12a10140566604c5298e389040301d66,
  0x54135ee8da382509052880300cd9e66c5628c3f98e389040301d665744620e2f208881bcb80040450069639e6354bb7a16d460680028499c140541204c2399a8e09424a368f5f0568e0079040357446,
  0x23a10140566704c12998250928fa368e14a200c03367a23158a30fe638e24100c075995d118838bc822206f2e0082068a004045a4687e07d7dc9f1c96d6c9e70b1253c63e1a0000528f08e6704a66,
  0x20010116903c092068a5b42c459f73493e1ca0b6c842494618f8221c4000942408c120501599813a3e8da383f14a638e24100c075995d118838bcb8158a38b086004045a4b5208a76c1e6228b27706e,
  0x1bcb8880330c081a28010119b678681b96d1c5f850069639e6355187a068002840568d08e6704c12998250917c5ec14a3a8fa3052880300cd9e66c5628c3f98e389040301d665744620e2f208881bcb8,
  0xa368fa397c094240fc5298e389040301d665744620e2f1588222081a2801010a32e0680a4e25b46e1a000a126704814a3c23998250901504d7ba368e158a30fc5298e389040301d665744620e2f20888,
  0x306b1ed830740099e9005412a3e8e5f2920969105024998131a01d1484811c569323801e4100d5d1188292e200c24a91e630cc01010290aa495b6480318b63193114211a98311400a10120501599813,
  0x1445e0f59b0a42a5b46a0301d0026709412a341405423a328ea3c249981314a638e24100c075995d11883004045a40f026200cc30020560fe2f1a01d11c488f20d1159b88d9e0f4410bd9d088dd185b2,
  0x9aa6b86452000150504611e0d120001166901847000459a405118009aa6b08c2409569114000743b0fc0099c120501504c239997c0942488238904030100757401148300ce6359809075750c4768904e,
  0x4e679997d1d8009ac470956b1c8005f0291c40004a678846f0017b0586e002930fc481a85213c6b0001511a0f1a8009ad751a4009a0081a0009a00a17800074370dc00074380e0000743a1580009025,
  0x559052000a301e4f800a30224b00011970454000966b871140006817a931203f1484f1a4301ac6e0e06f1c4721d87d1f8d238800204d2000411084820400074230e8360b8286887e0001261c7d00012,
  0x67400a3e8e6c99c0028ea3e8d8bd9b0017b3519500268210840026820d8e000156598d000470516358c0007447050159a04683436024115c18c000139998162c0004e668118700047118150516654400,
  0x63515451953619f6810e51dbe1d0ed7d9c67ccd1811f30028ea3e8d8ce040017b3a5f30028ea3e8d8c5c600059949be00268261a0000846399b6719d678b8265f567c009a09926400114b5678009a0ae,
  0x3892ca4c48158375201a1a05e0fc5213c690c06b1b8381bc714f98b5458c58d8d450f946e0766d4782400a3a8d7be07000e24b293120560dd48068681783f1484f1a4301ac6e0e06f1c53e62d5163163,
  0x28da3dcc758c68940068223291be7d62400045282230017b3a221000e24b293120560dd48068681783f1484f1a4301ac6e0e06f1c53e62d51631636351482620438e566e07566090028ea35f088000,
  0x634003892ca4c48158375201a1a05e0fc5213c690c06b1b8381bc714f98b5458c58d87635154518e211f3826213b22466d9c6755946c9e266252cdf289a34810d9345c62cc00a3a8d7a2340017b35626,
  0x1a52c4f86e0c1485446f0687161d8b2cd8d7ce0963e369508619e55899957d2213b1d73063891c690028fa39b491c005ecc28e0005ecc130400166538d8009665b9725d16e5e8240096a657cc009665b,
  0x1bc4d13c3214a4b1304c0001262a4b000465bd6f0001d0da4a000465ea49000471194892000050150760d8383a520005ec1838800a301f2cc005ec171bc00a4c480fc5213c560e037178683886b45115,
  0x2c3098e2906664000139aa660920598c0004a6788a610017c0aa5e0026a0916e944000926a86e500001299c146024e0017c0ae4d002689024c0002509240004025b6400004503991000156444d000b3,
  0x28c99a6704c2508c14054120900201c0357401011695f41e5980f1284b868050028c99c130482508c24998140557d07a03004025a5680140603d66008009a0859b000095a769c001bc76978b38f661,
  0x74159ae6a09424900295f42207806834360e9906581a0c63a864305a0005f268a326699c1304a690966b08c151197b050470757d07966024029002b0a4058ea170683b692180f40b5881682e080d806,
  0xa02e0ae0d0d83a688435903085c3b0c618631665e81802a0f590005f26b0966a0901d9a0151197b050478343a0da400ae198ee1b0ec0a83d7005818085648f411590005f26899a6704c12a304711814,
  0x35dbe8120846df583cb74d800a3e8d73a0f000452da080019b5e94a5491b3ad9628e047d60352800114a280c009a09765800a3e8e6b57a00268209680017c08c259ac1d050475ee68118155a2400a56b,
  0x40d02175e383de53308052a079b4bf7f9632dc5d0028c3e26d0028fa35d3528005f10240800a3e8e6b1360028c380e000048130e21aa6c6464c934b39386f1d87e9284d591225a13648800529364fd0e,
  0x9c00066d525651b466042026e4460340d026fa36951f67293c9be557d1030017c43e6f0001d4f13c0026826a6e0028fa35d520000071919324d2ce4e1bc763813f51d0e430d7812474d91e8211846cff,
  0x9d400a3a8d7b2730017c472080028da3cc4405cd800009b1919320491d3647a084611b9bd101b60080a729ccdf1fc549d1e29b47f0028ea35ee9d000a3e8e6be730028ea35e99c800a30cd9c4005ecc0,
  0xe07e2044d9b1221f45d40e709c4ff3107f80c54150009b1919324d2ce4e9b91142dbe1511e461f9150001bc763fe719c200200eb8211d1ea7380a729d4f31cc549d1c5390540028c390e40028fa35d0,
  0x40c001148c4a0000754f488008245d7cd8d6464c934b39386f1d87e9c1013106480d4181237479030025996c676ddb6190640001d4a87f0001d4a05d0003f1204c3886a6464c934b39386f1d828929a7,
  0x9264a5bc4c1a84d6464c9364e1f82e94251990546360940c5d1fd3f51dbc19d22134000753a488008245d7cd8d6464c934b39386f1d87e0a04c9283f1fda740d9b5495946ddb761c6489284f1f281203,
  0x2dcb883d520019b5e8b828d4f54800a3a8fa362c53c009ac255a9470026b0956c4fc000926604e111ee12081830800004a675f92a0001299c145fd280004503d030026802454001511bc762cce212248,
  0x354970026811459a368fa39b08b898280a4434b4949f58c4ed8200011668a3a8f27c9c29c67209ad435ae80c003190054968246091606788d59719000028fa39b0718001149f5640054952001522914f,
  0x80e08244ad8bdad2e0a325cad0028da3e8e2910d25e313b4ad000140544611e8c1168da3a8f9a01f598977989f29c9c19e2d6b8832b4e52207425c001168f9a059a368e5ecb42ee2d73c973e6527d5e8,
  0x848769787b8442087e630b53f51d002b47b000ad6390d9908e635f3824648da5421c5888d59956739b0bb28dfb2b400a3e8e6aa6c000459a249990002e0b52b88322c8e75e490004522d0d0028da3a8f,
  0x1104868c519d8000942368da30002368a750023e4b07640e4c646121b9280a12a1ec370e03f6987b00025699a6001036463e4b2129407b03011632638544a0841992a6e1ec00051939b80040d918f92c,
  0xa368e26c9d799dc3b89d0029312056134541ace29212c1d8379d47e09a4e9d8219d40004e66091839d8008f92c1da5e940549d87b0a1281b86a12a791ec002045168e790023e9407b4b076978d29d64a,
  0x9023050150480793c0357401011690a97d079662b8b52e24927498280a47d49d000250902305015a326699c130497ca3a8f01e4f00c2a5f41e598b857401011692d5b26c0fb21c8a275c07053427400,
  0x16283a0a8170662924ee20dce2c4001668da3a527b5f91f249001c19fa7f704009665ba01c100059a368e949f87d5e61e0780028ea3cdc368c931db14d0005ee8da38e82d1ed3a000a326699c135f025,
  0xa97d0880d5842f0a57f93c0357401011690796641d08368dc36c9d3a1342c62f7b1ee22cee3c921785d018862000250902305015048590766604e8da3c0793c035740101169260a0292521e0b17c93a,
  0x3d8e1751c933c9d0017ba3a8da3e8c274e3350ee3bcf08b8c7228cb70dae338e1752013dcb10028fa368e2762d3b8f07b49d0028ea3cc931db1274000942408c140568c99a6704c125f28ea368f06c07,
  0x7d4620028da3cc931dd22c4000926604d7c0526704a8da328ea3c2f0a57f3782d0a97d079838b5ea320fb31cf73c9203d5e47accf1d5b51d4005ee8ea368fa309d350e32c62d320c931e2e2d0f27fdea,
  0x998135ec15a3a8da3c5993c2a5f41e0882901c0c034030115d59801025695d40f0ec3c5d20e8fa131461e86a1d0bc2d5fd830581b829611889d27c9c3786720c753b8f02c5ae6b4cb260a4746522d4b8,
  0x28c99a6704c125f02a5f42293c0201c0c0340352005188751384f5d0620002305015a326699c13048250924f00803034075f4225215d004045a41e5980f8661a144750028c5f02508c1d0526704824,
  0x470757c9a0450966b08e6699c1304a69a32170f03b5ae3a5d2180d82b9000e5b02f0b41e688285f4020880d8f81e0001d11668a301599e40038360f03b10843080220781a6422a89c3d0c4286641e,
  0x3d660615f05d7d7be3128510258906b09a949f67e9540800011c1d0966b9a4151197ba3013116685f02399c1285c3c0ed6b8e81e02c110095e0b8170601f5800a03a3e9001c0ada4889641443d8301e,
  0xa02e07c182e6170f03b8e80b2ea0557c190280e86e400ada4888310cd720da28080ac1d5ac23c9075020002681165a2150423096995db761541d40099a670497b050470541311a8d1168ea3e681640b,
  0x4c470757c08e68114120966b85c3c0ed6b03d6605c1f5f42e0a0205d2180d82b68a401080e6296c0c42d858200028c0966b5ec149981504c461166a092685f02399c1211c1da3a8da3c0f598175f56b,
  0x9aa665ec1504c46a36681168ea3d7c02c115781857c0e901670081e5ac208b08f240752fde82690b288ac1e1b343c200028da3a8f5f1d41d63147119474ac6d10f431108087500014054465ee8c99a67,
  0x3a400ad800b80a5b8a61d48f329cc3c5ea2fdeb7350e4450b404fe411c823c00a3a8da3e68115ae259af7349a288b02d8bf7d88f0028ea3c8f241b31e000a368e298a52e4ba7bc750002511e6b9a424,
  0x294a61d47823cdd215cd2c11b4611e2d8bf72def7c4fc470f876524778c04bde5080009a045964854108c25a5b6f1b750485000249a97c1168c99a6704c125ec140544611e68a3a8da3c09598175f41f,
  0x5f6220b8280c6155c8360280008c259ae699981504c4699c129a82411c1d9a045a3e8da397ca317b85c3b861a40f16b8e81e02c1100a05579670b8280641807d5f88a2b0280e0c61b901720cc368a020,
  0xa368ea317b1e0fe6bd0e42dad7b0c0334c43d0e7778780028da3e8e8b9cb42cc47451b465f0748ab256321e000a368e3a8f1374d679c7500268050151197ba326604e67048470743c0ec090296605c1f,
  0xa368e214c33122d738d646de87410e4450b3f904720850028ea368f8b0d7359e946deb801cd4450b3f904720850028da3cf13a8751e0ca30dcc1e0001e0780028ea368f1e118801ad35d0e7a0780028f,
  0x85c3b0ad6b0ba2b062188e8360a1a25b15f02d629e078214eb230ca30c8f7a4d7439eb6b118479013f90478c0b0028ea3cdd359ab23c00a3e8da3a2d738d6311016b1d04390b461ec23000214850028f,
  0x74259ac145ee8c998130544699c12090479a8205ae170296c0bc3b8603c8e96605c1807d7d57d6288a2b030190c41c8ed728596502c0b000235ec475f2680768c0966b04c1511a8da3a8f07c3a90029,
  0xa38ee3c9ea21400a3a8f31ccb6b8780028ea368f368d66aa2c31ccb3a8ed73c3a0017b0481405818619940c4360001d11a690d84210d700f4178e42800806030060002499a6a04c1a064618140c05c00,
  0x30cc61e085231ae364de7983a0028da38da359e623000a368f3b8f273c850028da3cea3b5cf1e0000e83a0003a1e03a0028ea3e8d1e0d937a2c6a8ea31e2d1e000a3e8da3878215cb3a8ed7a8780028d,
  0x555f0ec0087e3d0342198c200005602c481484a05c000743c02c000966b0742311413054469a847050128ea175ac3b692180800a02c0f01a0d1443d0d95f5880c05c5f82c336243a02800a3a8da3c3a,
  0x25400292236818e4348e6d890000624fc0a1c82f05c3ca4c370e03f1ac481486e0c0852323e4b0761f47e3483c000680346261e630648c0001504985214001880a05d3f1c82f0821f0ec0d0f00011813,
  0x46ca38d1f5898a500268220a60018d8249d21c5d565416e8a5001a088c902689d28568288002dcb883ca10020919c58274006fa3695223290967d49c9625595a57268006fa23291f57dc9525800114b4,
  0x2c4c63462c734d9358f93e9af7c4e62c400092669a813a3a8f0660525cd9359ae2c4005f0230ac29a4c3d125a42c00008da52b000681be292232587442cab000e298e76288a56396866ca62857a6759e,
  0x11698c9ee168a06a9b62712e5b5b9424010026896a8da3a8f5ec82328c39948f7a8e5365eb6b0e9308d1760b6000b12c4005ee8fa344596a682c4823289130e65731cb3e8b4735d7308b10028fa368e,
  0x6901c0f44161a0b0cc0e0321087c1f0d16660e1c03e122c4ea3b4b61e22d318d129cdd3588f741aa4945a46cfa0045b0040008c1405412998139668da3a8f094245f25b98a80a0682a0c079040357401,
  0x28da3a8f8c9d3398ff6b1af6d06d08800010070001d4952b824040028c0926a84a3f0882f818030026899e6a08c12a30140544611c24998139ac251168da3a8f8f20d02808068195f63b8142e13a06,
  0x7d6603c09815838f0080583661a0b8700c0be1f8760601c220d1013463173ce52dc7a5c5f05550c8bc070028da3a8f742331e90e399d56c8ff0d0000926604e8ca368f07c1b60d1b3e9d6344c608822,
  0x28da3e8e8bdd3438fa8cc5b002689ac092e1555c434000140544611e8c9697b1168da3e6507d66404c2345d82d4b4744220026604e681168c118155ec1205047094249aa6ba368fa38ed06e3b8344e,
  0x1141da368fa381f5980f0241b8f00800c368702f8181682e050323b8344e8761f60ced01c822465b996094ac220d05b22cff1e8e93ea358c8d527d3d6d22e15cbb01c00a3a8da3e33754e54451d7e87a,
  0x952558bcb5465f27c09f1b5b06b49116c00a3a8f438e66c8570002208800a3e8ea34223e5cd8ccc6394e66d4220028da3e8e894fa73633318e58c4220026604c249aa6b094140544611e8c9a2599697b,
  0xd98682e1c0302f87e1d8180701022404d115c6d46cfa74c03000140544611c2499813a328da3a8f074591140407c1b60d667a0d96d53d4de5294e549565695c5b281f29606d00059a3445a3a8f94a53,
  0x50479ad7b054469aa0da4e400a42b2c20b5e016145625dc4a004038a4070028c05446998139a04508d7b0481411e6b094249aa8da3c018f20d0280807c1b5998364a3b8140903c4e6903d1044000c16,
  0x20e5b250a02a9b710400051940a400941031505013e1f2b0112043e01c1f07c008f92c9404f0cc1f1f4b30a41f0023e4b076979911b81c0ed8b0880c0b61f0a40004e6660822000120518907c009a17c,
  0x2a94d2d0bd7d86d00268114be2d4ae260a02a9f614000050475ec1504c469a25aa368e1140c0395f061662508322d30106651909f139ec2d0bd7604e0025a9a04520e6522c942d4be7604e002599a045,
  0x2a43d7d8366525b86440129752208223c009a01411d7b0541311a8ea3c451b40c0395f061662f8b52b8046c9b04dc9f2a5f61e800050475ec1504c46a3a8da3e68114040300e57c1859a2f74dd1260a0,
  0x9ae6704a6604e3c140110240c24c028155f23c2a0a0160ad6a5f82d065810a8009a57b11c120544699813a3a8f08c45052599a8250926b9a00c8140957c21836936241600a3c0b8be2d4ae1e9b06949f,
  0x3748f0002499a6a050475ec1504c4611668a3e8da384e0300e57c1859a058bc98280aa50a316dcbd48c827442b739c4168ef29ddd798771dc00a3a8f6d5c43742b0026811c149a4249a8151197b5f025,
  0x5d5930205a0656102000092669a81411d7b0541311845a368fa3a681380c0395f06166814772d4be556312a8a9168ae168009a28ea3c1d6c1d848c82221ad7848f36cbb169f77013816800a3a8f6c9ad,
  0x2f81103c098363ca4c070302a00a0557e310a021058a96c08a020492c1935f819024009a57b11c12998131166a090259ac149a0151181103c0901c0c8155f0860da4d89058028f0280d994866140c84a,
  0x1d85487cac0458c0303d98c3b1b8e20864e0a215928291380966da088caa03c160a89302008000452282a0028fa35d1058006f8952f5f603c009a0479a42499a6a0541311a8d5ee8ea3c450526704850,
  0x928561b8094fc0a1c82c080380fc520c085232484b0761f47e34809000541a8480464d88da0025140fe3d086632689d28568024001a056936236802c2ac0828568824671fc5d4893c6f0090001f8f92c,
  0x258d8247f1740f19d224f1bc024008245d7cd8d56626505ba8dcfe47a0403c00a4c481584d1503f1484f4506b0dd6f639680259b298a15e99d678a728dc67ddf53f91889a04024000464d1c4541206a,
  0x120521584f1a44d920091512c9346b1d87b1b82e4a009002931203f1484f1584d920544b06b450761b8090b02e4a0090029312056134540fc5213d141ae484b18c40c375bc381ee75204610f0a50864e,
  0xa069000099305403c360440c0f6630ee5e0b8281b8e24a84e51c500642d16808184000245605e6e1680062e76064500024c6440d2303b4a86e138009a4020f40005047840360001411e3c03c00a4c3f,
  0x5e9681fc0066cb86799d718870a891824a65e92428de07dcbb1fc00a30f41f4000247697903152110d88113c7e4a06e1a84a9e47b000091d83d4b00c84c77000569407b13c6b0024c1a00d138620f472,
  0x370e03f6983700292910ab00290914a90028f918a50029190c9a002699088c0008263a642398d7ce09276369508716159222556e0bb28dfb20800a3a8fa362e2200066c7d1fc820007f5649c29c67,
  0x9300c0dc361584e84d2c1da5e92a3d58d9140e11204380fc7e0c4514a16f1b86a0884f0b58b2c4b420838001a088c902756849952218a12589c29d466fcb4000246a4b10002508da10fc0099c2365c38,
  0x7ce091923695058566559b088358bb7ec580001b98cb39d90080e082a4000643f87c5612001128010026a0920614c000926a8ec3f000091d9038f6110da4d14c8192a4c1f8a9035282ae130e01c0e000,
  0x40c4e0dc19068760b853004580da111f842004002cc199d9910b53f51d0016087246091e18e80ca62599b5e91a1d4a916000a3e8d73ca90001b98cb39d9002a58e4348e1606488c580018e436642398d,
  0x2476979031521f2b06820618848301284f0dc3a0001205414620370005605c0300c002cc50824540ec11930010882d0f168288a62857a66dbe29ca3679c67dc2a2ecb2770010003a00528004009300c,
  0x88520b45162d6f28882214010e18e99042004008258d27487564886e0bb28e7210800289525a091275c6564380008c2688e294111da5e1503b218382cc1b1403f09801934030e82c0ba3f03c4f00400,
  0xf52c0323e01c560f4000264d938710b02e4fc761a12c9204e0141a8a405002690140500046055611380093061158691ac779782e00401000091a46115a4a93103150724a24e1b83b032134b01c8447b,
  0x6e9381c05c008009ac258504e0001d0e4390012c8f84e1681a068008f84e1681906400026630fe5e40c548f66193811030300b82801c5802a29158689e0610002369058000090064d8f4111500540c76,
  0x41e88f2445c0001411c1504c465ee681140c0395f06166309043f8021b47a2b8b52f898280aa7d80200269050475ec1504c469a25996845a3a8f0740c0395f061660089420d3096e651909f501aa,
  0x800050475ec1504c469a0450300e57c185985c260a00ac2b0001411d7b05413118450100c0395f061661649124c8f228aa0ac2b0001411d7b0541311859116520300e57c185986d1e8b52f8aa7d859,
  0x44540141906a4e0a1479847140c560e40b05c5a0d44801c4e1600a9e41c00a120a4e200800050470541311a6896845a3d7ba368e0300e57c18598020ac9420c8b4c041994643549f8cce9461d87b0be]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x2503150011c64d8f66193811014021a00a05c302b0520c40e0303b61c6e388060a448124010005259008038009a85f02000024019363d044540164e40c3d0a0020221501e4a008000243d0064d1863d,
  0x64004f951466213b19b529a0290187d418002682bc18000e2546238999566d1b4662004c001f8e25458d7ce0963e369505d19e55505958ddf44740e00267668060026a5940500001152630ec2100800,
  0x4310e6f81988122479187e4653e5fa03800024010843f1a64d1a071028301283705c544fc2c2b04311115204060087240c6e034052ce760398e04c84214186719b67c9e2659d36019068007d23695255,
  0x282c05cac2040d03813148080606a0f80e0026a5dc1800030128371a84304c000240203469934681c40a05c544fc2c2b0811c8012cd031b8210fe7601430128440dc06214434540e6388404c18069a0,
  0x21823549c63290a6702b0001d49c230012c1d82e97872682232901a5a08d4c4676e023068000753908c004b0760ba5e1c8a18919e83d573c416528fd0680099c23660130000900903150681a4719353f,
  0x414300028ea3e8d8c02b0028fa39ab08c004b0760ba5e1c81a63a642389008d0a512749c8f10680082423636736e15728e7208c004b0760ba5e1c81a0ae095a17a23d443f5c6068004b0760ba5e1c802,
  0x79c3d0012c1d82e9787223d9c23532448350ad1f0dc00a3e8d730350012c1d82e9787263a64238907cc304490a376739c835560b70add9408300017c458350012c1d82e978729d11f3c67228d4508c2b,
  0xc037682232903e104a15a08d32867528234886645d129241a0012c1d82e9787253c8d83d583c54a0f5054482b10400678b88903e0012c1d82e9787266cb80dcca4157a28cdd5143d0ad1f0dc00a3a8d,
  0x150489206a928564b04f10d6f07c76148139782e16072068a2088381fd9b2188d0c14c678b82997a29ca3719f70a8bb7701a0001d54030000022898e9908e108220012c1d82e9787240e4c0b02206818,
  0x24110380240c5202c5187e1d0ba5e1c85807c080200006802005031504b1244a0603f0301b0f01507c18000a20883866c862359d678b82997a29ca3719f70a8bb2c9dc07c0011815588150000903802,
  0x51e3f1b805288300e18e990420c00006e632888e3188d2857a25ca30c000008540440807c3c0200002418068080440e40c54930712c27908a1d87c2e0b00f8fc4f020001580b088220026b11d7808800,
  0x40e4c01c201584f4b23f8f82c01c000264d1da5e40c5406c030fe630c0ac080810440c01c0513c6e84820000090fd030e86e080050800006c3f1d82c0b83003c4f0c0002cc76978500981b98d031513f,
  0x384499c41905200380002b8810544d9c0e0009ad710dc00090300000a1c462090240026a9ac240956d090000240801c02030540540106cb39d83f40d478fc260ce1d04cd208000150150041b0fc0e,
  0x6566f430678d522679535520206000824877cd8d6ec892703e000020e9a088d0e431be2249c0f84147d4a4190591c3a000416f82b4ccc15a23510400114e8104004310e4651b8803e0019b4651b0e03a,
  0x4b31501506e7609c2d51c080000903802004540201506c07030200621f14c034b25e1d80700009020070080c06030150150041b2ce760fc1a40c2f03e4a13c371461d84a5e1603a6390d3fd8d7cc3e,
  0x78009665c06c0011c1482c1a00011020021501f0f01800007004212ce761b8021524d09c2d9312a51c084fc62020002b500020000380240c5401e4d9300807c624fc720782f05c6b940481280700007,
  0xf49b28c675e96808000a3e8d74820000090610301c010846e0152c03a480fc4a930719e4110221d160b39d8026390d3fc1e6541f19c9b078006390d2398d6d81f0018d06e5d825f30ac898865f4b660,
  0x53c2707c00318c509c2b3b4306543a361fe09c00a30e30e800a30f70c000a3e8d75027000090781840c07004211b8054b00e9203f12a4c1c67904408874532ce76009954490c6719b414fd2e11908117,
  0xc15253d683b18d0adb6304300001f0610301c010846e014c6234c50c0a6284e56f8740c000a3e8e6cc30000090610301c010846e0152c03a480fc4a930719e4110221d2ce76654d84301f66d9e2e119,
  0x1d4a4300000907c1840c07004211b8054b00e9203f12a4c1c67904408874b39d83088e2666d9e2e11909e2053cf90e827000d9362070e800008302909b28c675e9680c00007c1840c07004211b805,
  0x874b39da214662466c3a0001d4ec300001261027000090610301c010846e0152c03a48930b00683f13c4a1c67904408874b39d826929a71513f07c276390d238ff8242b0c2210e8ec7781f0028c3d83a,
  0x2252226c300e82b30502181c70fa23891c554c737e01e000096f81e0610301c010846e0152c03a480fc4a930710205866dca679407d43e000090781840c07004211b8054b00e9203f12a4c1c67904408,
  0x801e635f38241b224861765d4889b97e3753e601f2770acc10440002418930711513f0801f01c6e40c01084054b00e920b006a4a09c3f13c4a9e4110221d2ce76099a7078580096848d2429952285be,
  0x240700421038531b818920080fc542045104d140cc130002c0bd280600001c010846e039030624c0152c14c110b011000090610301c010846e0152c03a480fc4a930719e4110221d2c01a160021513f,
  0x812348e0fe0d01666d4a254bb682235363583d6800c000768ea3c04509386c85b4dc140028da3d1b3e9d304c000481461812000090440801c01084b39d83f1b80e40c5414c1851c2604c068783301800,
  0x45474046e0600e40c050080c0221f158390a40b139300480408d3639804000090192c1d807004212ce7609854045471b81803903014020300887c39158120102902c17979a3100034a84e0f01315c14,
  0x48000240401c010843f0192c1d8b39d8261501151c6e0600e40c050080c0221f02c4e50c12158390a54205e5e68c400d013559fc010000754e04c000753804800024030192c1d807004212ce7609854,
  0x8a41c8301a0424a854050000238804000022cc0300001544020000915103004b30080e01c6e08676020110192c1d8050980c51c1887c560e40b0a44e00d8e435307ce0921c0475c12254010028fa35cb,
  0xee3f0302d8f417000256a0140026b11d7304c0003a5e04400020760380001c040ec0a000021bc080005e6440601c0000402014481345601800a4c6f1da5e2ce4c934b0938280b8229423e2b04a2040a,
  0x73413000020299b9c2730495929c9121dbd0480093006934680900f0001101008014521a8371280f9e410848050026b0961703c00044020240114a4a1104803c130502f1a005644170140054651388b3,
  0x4c6c0480000c0202011024010280401c0e66c6a1280f034170b8720145184810054c48fc180300b84e4b7f14b569fd9bc139d03537d053301404c00a3e8e6c4140000e47d21064136345504c00a3e8d,
  0x1a84a03c0d05c2e1c80514612040158fc180300b84d9b9c0c40489c9cc952ecf377e729d106414a844e4704800008080440e02401010070299b1a84a03c0d05c2e1c80514612040153114f048bb2ca72,
  0x92e3f4889c068c47182a244875ea0965923491be789e056cbb7e41a0000e008180683547cf3484880e02a9c5de068000081a331de71a7006800a30d0068005ece704c0000c08044090040401c020280e,
  0x5a01b00003020040440e024070040a034170b8720146a1461292c2a244875ea092a196491be065e02f01b0000302011038090040401c02028121f4131a84a03c0d05c2e1c80514612040150300b84c36,
  0x3a6d1f43d5291237d053301406c005ecd30680002011038090040a010070086a1280f034170b87201451848100541204c7d0681b9c271311de048000440e024070040a034170b87206dc6564a719d7a,
  0x440e02401010070080a1a84a03c0d05c2e1c80514612040158fc180300b84c12068d73814f3101b7f813254160702a21ca70760904800024030200401c051a85192d68491c307400a3a8d7981c00002,
  0xc0a0080c0da6c220c42ee0f5a18d82467175226e816000080440e0240101007028023801a0486a1280f034170b8720145184810054eb29c9c19d68074139c02a2ec1604c00a3a8fa362d04c0000c08,
  0x1f01905000028b22ec9524487770160000302011038090040401c0a008121a84a03c0d05c2e1c80514612040153ac0c0da4b068d7380130582a24487825234901d715c22a196524c49260f2ec1300009,
  0x6f4870380000c08044090040a010070080e04c121a84a03c0d05c2e1c80514612040153ad9b312719c23f0600c02e130da4b9cc952ecf39ca742a196391be05a6c0506c40892725e04d523571ba76863,
  0x380f1a40d2c010010009a976040009a97903c00020010240303811010070080a0146a1461292c0b8fc4a03c0d0301784c180b87204015048eb04d9b9c2710515929cdf272729d0672ec799b56848de4,
  0xc0f0040000c5600c000140a03404000030100213002000030104f01800018030243600c000140a030060000900c040064c01a4d1a261590330c8b0040050000401c0900c08028011a80502c5192c31,
  0x180200404]

private def cert : List Nat := cert0 ++ cert1

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1.refute 10 10 1023 63 711 82 0x7f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a924480000000000000000064f24912192492448000019520000000000000000000000000000000000000000000000000000000000000000032400000000000053964000196590000000000000000040006c8920000062480000000000000000400000001e5340000000000033ff8008023004e8900f07003580000000eb80a40600000008040000000a010046000a344fffff46003e11658fff46207a3b5f8fff01899e5f918000c25601acfe00000000001c4a7000b9fe000000000024a820500000004a4601a020000000134048c79af0000034848c7fe9000003404847fdf00e2a0ed202000000a2a0eda00000000a2a0ed800000000dc0416de7900000d40c16de79800005c0016de79000004000424e71c79806000424e79e79806000424e71e79800005f1c08200000092f3d8df000000a013a10f92003fa1af7ffffa006095330000015084e248c700012a000002830e947f _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1.cert (by decide +kernel) a hF hC
