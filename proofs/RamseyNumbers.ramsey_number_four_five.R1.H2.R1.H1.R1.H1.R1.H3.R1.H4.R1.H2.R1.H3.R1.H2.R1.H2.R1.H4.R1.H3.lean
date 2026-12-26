import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1

/-! Step H3: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3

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
  0x81cd09000898100440e08c240753508c0042625040100010a8900200800006218880f039094240042a24004010010a8900300c0003a218880f0450a428008962004411002258800f03c00896200380e,
  0x828008ae09834008260d83e090020882a0e8240089a25822098200089a25822080022a03a108ac008a40e044108a1358a80089e260862900227898228a00008c03004020911689c008980f03a228841e,
  0x44028a01003c0e88a21090070211b42c2b070194f02c455e30a42a799378391105df083df313443748345ae2b00228041f07cc3983c000900302c054620e0020b836088320d0020d82a0b0020882a0b,
  0x3609b61e2f0002400e2803e278a4114241003a228802300a2146c2b8ad3c43c2c055380481b4350c7c4060711583c2a8b80088109894c130cac2b8ad309a48b400836244289c8b000428038822708e29,
  0x5d8a128400826300002400d0a0060d88229046280400e89c0f8840208d0988e2b4ac0946c2b8392a4862d8b8130501a4e1367c1f1508150a8350b031441fd471741362f2c0b36457f26e2e0022360185,
  0x8b9fe73d110a8130501a4e1f07c5420d44d0b0318091c778a13157b5f06a1ce31228ac331a167c9b2cd911cc00426238bcb02cd915fc9b8c4000080100e2642a248200e8423082a0c2701d0791608577,
  0x4627424230081003e2103a228ad214ac380251b0ae0e1cc29451cf4d82c048144550d43c060550c64400090030040f886200441003a2708c028aa288a60d42a244262589a2c8ad2b0251b0ae0e4a921,
  0x90030251b0ad3c04c1a509f10c42e469de02e320020d89509306310020d8822530e2e002280410903a22886290440f89c0108c2400803428280bd3c04c1442d360202b4ad1b0262b000014282400e29,
  0x6462b8c82c8cd210e1367c8337f92c8b6346018535cd5264fd6adb16c07f1fc00380fd8d4fd0000e03c118a94f56cdd8d40088c9224d868d0004262004c1a7c6330022708c0242a298a010045098800e,
  0x4ad918ae320b1f142e330251b1fc1206d0d7f9cf3f5532a554594f31fc008a6280441003a2a4f16454cdd54c0003a22886274282400e290440f08c020060d88e0b0f0454a8311212b02c0946c2b4690b,
  0xb1f18cc1206d0c73cfd54ca95516537476404fc56cf8590d235d93258b42fdbb6e800881098962a899642b8ac32dba628b45900082e346c1640002442a270040342410888230080f8840e1203c1152a,
  0x440fd06153430a905554594dd1d9013f15e3e164348d764c962d0606ec7f0002400e28040014262208c028840e8a80f046274287f0f0481152b0151d484357fd0b030384b00b0251b0ad1a4a9918ae32,
  0x88223349a42f9816205d55000836238b4bb2d9812d80008c2400e280400200629046218880e8a80f89d0a1203c1152a4ad918ae320b1f142e330251b0ad210e00b0151a0947f474357fc0c8052c6e936,
  0x4a8484ad918ae320b2330251b0ad210e10b7c47f4450f30a2d05c1b2d9360a8fd551646c0dd388e554951410a8061c66c6012089971188318be69c7f002278ba318822334da42f86261964002278ba31,
  0x6205f2d80089c2400d0a8962a89a0d08c0203e214241003a220251b0acac32e2d629fe73d110cc2a02de780a0103012434b6000230900100e2200a218960d8a40f8aa270440e42a0b8c6238822e0f045,
  0x4d964691a73f5b02c4ea374e2395b1549ab20c87341c470da01c47100225882232f4be2b98664c0089e2a0922800e290440f08c028850903a2246c2b0942a739194d915058060490c6280088cb660586,
  0x1098962a898ac32ccc6d4d00020b89a236c0e587dab878d58758020c0088423090024280100e258362903d098aa270381182e318b87f121930f0454a92b6462b8c82c8cc0946c2b484c28b41706cbb,
  0x121930f0454a92b6462b8c82c8cc0946c2b484961c5cf444fd86c0b24e1c468832b0cb331a01b4ea7e1043e15b1c4008362c8ba3167d9c1b469685a41946d001098962a89e2e8c4ac374e2341f73e1a0,
  0x690710000103a220422e8c62c4750c058b4529a23b4e967d9f002208a628040118aa270080f8862e8c53c2f85a338d324da2625112ecee69189002270050a08c028862409003426258aa268b80f0447f,
  0x30a2d2edab5500500001090038810a89c1003a2208c0203e21836258ba311203c115918ad214ad2a0e00946c2b8c82c8cc7f070b62598a7ce0164c71348552e50d0340c78de70cc4d6259f01511308bb,
  0x798b62591501d1b0aa0f64e0178c2b43553035e70cc4d6256e0150c05d1186e1c1fc832b0cc67c05000230900200e200380f88a2142a270210b0640746cd21559f1fc000080f886258360b014a223911,
  0x410f853d54002278a628040118800e8880203e218960d88e2e8c50942c194f02c79c0b2691130a2d2ed87690b11fc000900308e278a4118810a0422803a220080f88624426258980842c190713c0b22b,
  0x1b4000900308c028a628040118800e03e228850a8aa278ba3182c710210b0653c0b1e3134480f0456462b5b8330711501d1b0aa0f798382d9893f4052e5936c0dd388e57ddab550d5649540000f03811,
  0x900308c0289e298a010046200380f88a2142a260e0710210b0653c0b11501d1b0a81c8040d0ade778c331203c115918ae0f798b6624fd014b925993550cc1b4960020d8aa268922e274cb22c6d6a0ea,
  0x8800f8850a00622895098aa2782e318b80e044381c40842c194f02c4540746cfd1203c115910141c8ade62d82a83cb9805e30ac0d79c336251d258ac2c5b06c4dd388e521dc36acee2d1c64055221c00,
  0xc2300a278a4118800e03e228850a8a0104262582c710210b0653c0b11501d1b3f42a78c480f0456462b7981c0ac3883cb664c052e47f0cc4d625ff258872b08e6c1ab394050002400c2300a298a010,
  0x4f02c7991578cfd015d20cd2702d117622d0c56f21d81618d7354b76ace537ce4560050002389e298a0118340e8880203e21882230400b42c194462d4f02c78c9a60987354bd2dd7f1fd4b10c8700024,
  0x1d1b0ad6f85a170210b06581868d78661850d44108124a10d54c8c289ab1c4000040313c470fd2a11c0042803882298a0100462708c0e888028860d0922382c0f1203c115918ac7101c0846d0b0ac19,
  0x900303c0e88a21426258362608c028a010749e20cc0746c2b7940842c194f02c4542a070712b22d3318e7400d23dff654511c40088224896274282408c02886238980f4240100c1003a2282dd278833,
  0x108124a10d54c8c289ab2d8008a41189d0a0900f03a2288620426258362608c028a01000403749e20cc0746c2b7940842c194f02c4542a070ae2b22d3318e7400d7fc444a19023096002290462089d0a,
  0x4540746c290ade27483379471258b66089a18064801b0600be401926c4b11c40088224896274282408c02886238980f4240100c1003a2282c96749e20cc0746c2b5be1685c0842c19868d78661850d44,
  0x88c0842c194f02c4540746c2a0720123d285f88c390008a628040118810989e0b88c194f1812f9922c4d234db16c180400b60002300a278a628040114280f03a228842400e238820b4240842c194f02c,
  0x78954002240900308c0289e29046200380f88a2142a238a01089a251c40842c1c0653c0b11501d1b0a82983e032da07818e40d4425b94a81604400000902300a278a628040118800e03e228850a00403,
  0x8a02400c0511c0842c194f02c4540746cfd13c480f0451c438400ac2b9920a81c8048f6562d444cc228290adff5b80d35de51b55424c6d00221428018882408c0200c0746c08454291203c479e60cc4f,
  0x300625426208840208e27044108a2298880f03824428450f0480144f11c070211b42c194f02c454fd1c438400ae2b1921b4354a190230050022489a0d4262508c0289e29046200380f88a2142810,
  0x10892237fd730e08b2609761c980019965cd523c000080100e260741e459685ac2b1b400898200a0295a04800225880230080f8860d042288922d73c292b9ff5b83822c4500198668d70e00001405,
  0x2b0ae551a24b9e11c02b6918e2b5114f40442d900010904413051ef7c83f6380000cd56595435de16240065d9624554002200440f88402070194f511740fd0bc0b7982c4f40042803021300100a4b8fd,
  0x4262589a108260a830691ac044b8c1270c3021302b88a2b0cc32d9c67954358d5171a3664c719cbf245aa694a01b99d19c0088109820100462600403894020380f88a2145821089358420982a0c304c3,
  0x740120e4c0501d763c6731da46a85239d9e6706a14800892080390a88e108260a8309c1ac6919c6e17095678cd609812fc67002231b85c5fd7d180d76045c0022361d84618601b80000e0803a2042a24,
  0x46c120240a51de80e42d0010a8922588222822260040304011009090380f8842d45821089358420982a0c8b5300953d42dcf330ae624c12b0c368c2e4a990270cb2282b6393c0bcd64440b3f5f17c9e8,
  0x3e2288424084224d41d8420982a0c8b42d42d3d094275bc2d002258810a00c242b80877c8f2602d0b400006260401103a088840200d094280f0b82d4c116084224d6100960982a0c8b5cf4f4524e848,
  0x135e50b43d0022a08c0283627426200380f88a218a0104280100e2d73c481b42d0f4130690b7c0081012a0b40088109896298a22a09010044ac2b86d4f0265bd896483f1003d5343d00010046268200e,
  0x319e9310275dc6b0001003a220080f88620805dc0710b0180443911068670010a8a80901de07a025148008342300a280910a00e2d7f83d46d7301c35135300b43d0002300a0d89c2400e2d7f82b11435,
  0x42c1c0653b0982c79d3b0010a090038aa298a010045090380f88a21024074651a098274f06704c0c42ca00000f8850a08c0200e0d8922e8a0248aa2c8a51b0240773c0a1482819c25465fd2757a5e49f,
  0x390b439572a54d0010a882280400f8862a08c0202407070167a9da4402505c0a740a00010a03a22882298a0100440203e218a8092802519d3b0310e0693c44426011dd19c000380f88a21880238aa27,
  0x540000080342a290460d8910908c010380f88a21880108ba280922a1e4e046c07024a4554783dd527b5ff5cdeb2743a0ec4f0497a5c8464aca042d4d7c80c0683e5281831a015e4251e40003e2104222,
  0x35d8f0022042a29046258342300a2804001090038c60b88ca80201c2911b1f5ed7fc0c805d00ecc28b5e213046405f04a9df7003f3b19371c38218976cd846186055000046228840f0390a53d0b540a8,
  0x40110741e45822084260ad3c645ed5cc3c644004240f050131003951d910001003a2200c0f886234c00c028fd4352e43c8d5f4602d5816400042a2303e21898030249a6045f161885f4397f02077de1,
  0x1184c782000fde60f06e4c0437a1170e421089fc75d35082106456b8260a830c33049106cc27c9932c4b76918119420002208980203e2100e230841a4453d011f24b8bf245815f4d5244000080100e26,
  0x7682b805ec0601f0000f8840188a26040110384c119e0080257351307c214d41f0022000626040110384c8001a0fde60f06e10c4664117080210881d4d420000030040f884100462603a088822542623,
  0xb41f0800088c2e10c4607d7f608d507c0000c4c0f03f1b8464c04363c1f07c0003c0e8880100e260401100a214262010c4c1183c0fc1f121fc734390741e4591577c21088251b42f4f11404c1a638fd,
  0x2b0d234d83244008810a8a4110922800c1003a224262e8c41c1f4a4021540e4357ba0103119434120803a13d040f1f364df7120008950988cac2bcb16103c0002408c02004038a9e2130461352a8086d,
  0x8b41b718883f5816c8b717d596d086218008960d8822e8c50989e238b4c22ecbe690b1348d36e58460c541097d3f40008c240080388229046228ba314262589e230711b0e83b7cdee13d0464d207dc31,
  0x6d46915055701a25f4e915400426258aa263f4ac32db63f4008822688e0b0661f87a1d221866c9053f4008801088d81064b717d4a620392200008c240080342a25836318ba2303e0b2911b2107d204c2,
  0x23090034280e044028840f892258822689e2353c7d341500641c2911b0a8292104c1190183c864455a86e1c3f4be87e1e87453348d360c530022a88cd0154ce60d80344536e0530020d8ba3188df4,
  0x10a8802408c0200c0f1f4a4070191209178855130464060f56886120008a0108a4117b5ee0e4550022703c0e42a2009023008038a0108a4110b07953ca41f51b0a42a5401c12091788537b5ee0e453,
  0x4280e88a2100c2300a0d896318b80f42ca81e5327f83a410c283dc606c76578790010a8840f836258b80100e310400e8890b2a008130464060f570c206dc6701041dd2a71c3f3b1f2804331340c75479,
  0x3a228860d896318b80100e2003c1042ca8020792444c11901570c2719044a83f7c41a06d587c8181343e530790010a03a228840308c02836258c62e03d0b2a1327f83a13d04309f17181b1d95e24400,
  0x889098a41103e20040533742c290811f48446c290a84842ca81e5ed15439245e40310d048187bd5e561080696212000886288a4114241003c0e889ed42c4d7bc12051d4435583cc065710c054910010a,
  0xc280a51b024a543918018a5000240080308de20e84f5c9f10a4910010a8a40e0442300801888100922800e2a021ed7bc353d44d420414f9fe4741501962464dc1e40089e2a090038850a8a0230080e,
  0x4814215eb3dca5002298a10a0401103a2a4f15329166554dd2140089e2a4262003a228841103d0a0040314cdd0b04856c130501a42d5d020851e49113046295f113c3f4a848000230090a0400e88824,
  0x3a2283624044038a62c0422e8a0248a91b0241a4389d0180c5e836800284e11827d77315cb730f71c9737ad790ecc9096010d800090230080100e290e836789281398e0d80008c2400803426280411b,
  0xd0a0b053374481e8e046ca42943612000046200d81c065670d8004280200c0e03e2288629044248a00108c1042d1b02436599673dded7fd737ac0c0e83b13c184b5727c83e1194a0d8004282300a20,
  0x2b86b139ff7ac9d22c125e910060c6699792d425631d00cc0c4ec4e0022508c0203e218350a882298a0100462a424090ee2d73dfe2b84d19c288001a4f026121a080812215634084e002278a82309002,
  0x8ba28091ff275ea5e4c61c800836240410903e218ba280922a08c02049ff275fe44018319a65e4b50958c740330313b14c00896208990a00c10836244240f8862e8a0248a8230091b01c3d0ee2d7f8cb,
  0x8ba280922a08c02880108b4cb2b91b01c09138357fdeb2748b5e85302872095d00607a768320694a0f800006220f84b0c91e0c800426208a628040118aa270481c061da0693c0982c7c87a0020d89010,
  0x77c202940008c0203dfe3dd025687a0022a8982383628042248800203e214262d7f8cb7fdf022c1a4444b1381214e020cc530018c634b914c000400e5313f0c44e0000d02de812c008962600d0a83624,
  0x4262d7f846130050f44f0f9cf0a8290ac3b14c4d2b93c4442c121a01e96629553048b50010a0400e88801016027c80b12e007a1e6028084352b3e4a5294008ba3108c020900311c3c64df7411e211843,
  0x14c4d2d4130501a8cd0b80a0050a0f0b0080240b0c632471de1cd382840c3150d5ed7c1a8c96706c68cd7338d17d43d0022e381f83e0d10022e8c5043e5f7338008962008e0d8a6280080f8862704011,
  0x3a2e8c6277f95d53c751d95b04c1a8cd5c7c14238c4d3d06e7dcd40f80089225899098800f8862742823008118a81003a228a2298362e8c62c014ae228ac32e2d7f9cf130463303d13c3b0f82b0a42a,
  0x4f1113884b1a81c0610b440081a8000401159d661ec6a0010908e2788e29040110080f886248a22573c290ac127f8d20f184350568cdf260d3c4444d0ca1b8396e8708314c0008c02045098800f8a010,
  0x7f83b0ac290a83e380f814df71a835134f71ba021b01306a3342e005082c0200b0c632471de4e22f264b35f83e002298a010046274f1663886c001098a6280401100a278800e8880f8850a049ff7c01a,
  0x428230900200e2046c0973dfe0d44d3dc6b19c6c0a01a8003c0010989e2303a208aa298a010044120f0af610d4159830c432509f2068264f0320022e8c5098800f88a2103a274282300a2904623049cf,
  0x22e8c43b3e0367dc36000230080f88509836248b8248a628040118aa27049cf0f1ff2757a1c82514d3c1b0260b0e21ec360d8008a1098800e03e228841008c027fc130690b52c0c061d014c0003e21,
  0x255407f83373e00438280a49d25d1b7adf90d43619c3c0000e88a2103d0b2a8a93dd5e0d80008c2400803428114262003e210400e8883b0483e46c07024320d95d53c7556c130690b7690e0600c76c32,
  0x138261223554cf70c8004262003e21428230900200c0e88a27836248a0108b1cf7f8130501a42d400cc6e2543c0251b4342b0a49d25e027c1f90d83c0000f8850a03a228362408c24008038a0108b10b,
  0x3d4aa808670020d896298a0104240e046318b8c24f2353e03c3dc78138120f952580761f9c614c000401505d4b0f8008a628038100462a4f155598dd0f00008c0203e218a628040118a83b73c320f13c,
  0x49d030067e92925c411b86a002258a20d890100440e8ba2308e270c4c27fc3e7c09d19d553d1fa25d841b9860ccd95c1720b0670000f038118c62e19c782015d53c7e3d1c619c00038118a952580de,
  0x440f04d0b0201a50814554f41a90e464093711b0ad361ac291ce331046e170d86f05c00228885098a41103e2708c240080342a200400e8881a4380946c2b0513604d0b021190a02e8cc6b0020d8922e,
  0x6145d1740088e20038bd18868621852f8315085c0020d89509882228840f038118c62e0ec323085304c140690b508670d45c3dd5d53c761f8f47183200220885090400e88a2842a2a08c240080389e29,
  0x2e44e750410251e19c008880e882298a010044230900300a274294275941070190244d4f11b4cc2c3640862a0f14c0088c1003a2008c020ec32171841b9862f86317431509410644d14dfe0c80088d80,
  0x889094280113c5001540750b101c093392b1a80088e2203a208a6280401108c2400c0289d0a0ec5c6106e618be509d65041c064091353c46d330b0d90218a83c68002238800e42801889841b98614c1a,
  0x2c46800023009e37900c1d80089c0f8aa280422088e290440e8881a4f0264d82c5f4b44e1d30a08e235e61d4000400e42a2288dd6504090d51f5f48e1cc000400e88c602e54114c356097f1606c0000e,
  0x1a80088c3b13c500f40519c686058817c68002208a4118a01082c0f8aa278ba314244f1403d014671a0321a8124103b1b0730693c0982c4d8487e0750d5ff1c8251d9016f4bb16dab3d95a374e2541f7,
  0x89c6c0b0d85b06c0022804023008017fc6c78d2c0306c0022e8c629040118a10989c56161a20ccee6906c36d3c5c4130502b7c86c00228040020380f88a217c2332ed4a444b72490b1b00088d816205f,
  0x1b18016856190ce68da2608700cda47f92c2ec720d57d5f89026533158000380f88a218a62804011881ff7c00c36d0b4f0191c80088c3b1403d1a84f170680c4050c85f161855f8560d4ce1b06c00228,
  0x13c051e1e44b0da339eb2bc7800002030904cc78002230090a0045d168351057e4b0904c53324c084ac5a0000208dfe1c00088d861b00088d84190008ba3108c0188c021a03113c500f4050c83b1706a,
  0x208de3168008862203c0e42c560003b13c500f4050c8680c4561906e1b05d0cc631c05a1e07e33994200bb1c832000010092c200001f8801387e001092c080001092bc7e00023008018a010425ff,
  0x36493000235c890000030911a238008a827234008a82520c00009341f8000082379078000108a1ff1c8008960d308680010a0206300056168190b05d16800044108a2294f05d002270b02c0022006419,
  0x464910004f1403d014670c46c190321185a18c3b1c80c1e07e20c8d2380b24caa2bcb02ce00244290b0b41f8008a1712d00003c118a5362cc008801a2c000424142bc00424132a8001744e0b0b924200,
  0x98000c84613c5a18c701a03b1403d014641b86c19c311f8412000c2448324c2c240b5364c22f8bb33867002318b9a433800880be2f8007cdf1070c2002200701c00227348b5000235d093000038a024,
  0x38c008b19e368008b9a63600042412048008920d274d40022103dce34c008a8cf33c004289525400168631c0682d4ce344d2264da1e0d100223620d2000d92ee007c4c21f98a34400428091f8008a826,
  0x308722ec355907533c3117000048af06c4e1cc350c46633c591cc0088d8333c0088d7d19800254631c05f198991e0830a8cf244b334cd40181206c15360da38ce61f8ec17c008880e758ec002220390c,
  0xc020902346c670000300823091e20ec000f4051404f0ec32118671705d2a8af2c05f0c47324c760a8b30c80089c2b1d80008d701cc000394217c000ec5c168701a0260b0903445f348732cc290a876,
  0x108a1f044c000916f430001906e1b03313453410b914c00038104fd04000320ec460f40519cd134c35134d83d0f907cfd000245a0f900003091df3d00000c014a8d80010a01cd3000248a17334400,
  0x1742c0bcdb4546d33c950d4720f8d425d17460ed4691e328c2000248b978478008a62c5d91a0022c6a518000118a53745c008840208d15454008840f0082373d140008344cc20d42e1b4c20022a1b46d,
  0x761c8db41038048972cc564800701c0042a280402300a29045ed01c47025e678c2811938280070022248120000248a16d36c000ecc20cc4d364c20000e04141364001a87643083308d90a5142ccaf,
  0x308be180334307520c201c898034568041c080000922826098000321d43b1190c2c05d0b0be130050d46d23c2f268bf7982018c2000003091e51d4002c05d0b0be1d83b01c351346d4308f180bf1d460,
  0x334f63f0fb708380020b6accd002318b9a230800350bd1885633c97460da39c60000b01742c36c720ec53180071a8bd2fc566349701c008a8cd2fc00880bd2f40088d811a8001d8320ec461303d0146a,
  0x1b5172549825c62460ed4691e328070001053038000db1d83b2c05d0b0070cc750e0be261151fc2979807000070ec331d8752c05d0b0db1c8531a858178bf35c6618038260571591530888120ee3a4ed,
  0x35c5315c4216066230070000300528160000414a15c0089a1814c00896170f80088e190e00089216080000c83b1303d0145311876080391c8db3508301d13364290cd142cc750f8122bc381742c0bd15,
  0x1080088d820f8000645d8d41c1c913034860e03d0000208dd00e000886220380f748320022103dfc080000143d0c83b130463f47601c3f11c6308056070191742c454290a84883d002d839868db0e03e,
  0x1b856798bd21c3e1a83e000246243e0003b01c320cc46130200143f11cd318c961c467158e01d8290a81c0647517635415010f444144e4805f31a83e26cbe1944264854121b90f400424b11200088d7e,
  0xf510480003e0ec4613005114070c8330f46e0802944c721d87543095260be1a8bf35c6011c001d83b01c320cc751190c080290f44c014430b46d0f8631101f0f80088401484440006d4302e1d42d,
  0x14901cc2c0b40001c320143b130460cc3d19cd134c43110f40f8f90b41f07c0000d300f8000f43b01c320cc4613020014760a42a1d43e1c84544c0d1b8b01742c11c567981c2f47f0e06a06cb71203d,
  0x1202427cc614cc4151e92bc43174900b024000118a538150008a62c5dc53000248a22e5e824000248a22e5e4480007880443071dc1580411c008852411400885230f8008840f75c3d0001f01c320c44f,
  0x221009260b40007c070c8310d04f140200146734c2d11833090452d03e028260b012149f22802815024000108a1eb0f80019cd307c070c8310d04f14020014440f43e10445028520a04720c8d244d4,
  0xc452090200a8290d050014721384b04857138008840f764570000f50c530022103dd81480007c4f01c4511c63114008852711c00090070802a07c320d04f0cc2d0f8781040c1c83300221004024883e,
  0x7c4f01c160b05d2a8af0a4160000f51c2900045090070802a0a47607c320c43413c508cc5d148531380b12de802857048187c8a50583c8d45437c7b178160001157c5e0022203810434570000707c32,
  0x581f2bc240000f0454607c000440f514160000501c0700011042298a1ed01c00014070803207c5013c340c4240a833058461c02d0a4781146e2489913805002236144e0020d8b44500221009250a400,
  0xe8350e4702bc1b1743e0982c070467c42f13c008a56a118000454e0f80001c05168630903b0e8350e4700a4173b05f1f81c0642d1758a0b033000118a5ee0b4000440e4f829000070143b0c83e0c441,
  0x603514c520bc3a0702c7c47006c5e1ac5402c601145c1906c2e45c000014ac600022103d101780004112150008a56914c008a5751480001c050903913c500988d24c4f000118a5ef1400001c050903b,
  0x1680c18c9120c3514c520bc3a1541c0b1f11c0451b06a2e46d0020b6c46a0010a2a0660022a3dd08541c1370650022e69c6400005254922659b18800014070cc3b0c44f104240e4801680c18c9120c55,
  0x13c41090392005a03063244830d4531482f0e8550702c7c47006c6b11468060541780b1805c1886c2f8bb2e5641904e3a8ef3c49b1943c1986d1b8fe1700082db31b800014070cc3b0c44f104240e480,
  0x8880e0410e1040001c050cc3b124240e41c0643e06400014070903b0e8350e470168630cc3113c412000c244831545214c1c0b02f1adf106c5c15c853dd088d460198330000f578600000501c330ec31,
  0x22e728650001058464000070cc40090392003b124701149426c4e1380001cf74206017000888014745a0000501c33090351c05734c7e2444120cb006c171548513c1c418f74206005c000454913c00,
  0x1387913800039571380001c0505c120cc40090392003b124351c0451a05d0f826070181405618c54178041880b0285a104671703c1386e29cf519150208813e0651a8c9320b52e4ba1ac04002316946b,
  0x4833100240e4800ec490d470114042a8b01584118c7e2446720c76154532cc181784e180df1506e170952645966c040020b6b45c000070cc40090392003b0e8701149a26cd2150000147e19c76158ab,
  0x3783b00007014040cd0605c120ec49090350e4701149120c55148530701809856178b31983c138592c0df180411505c188d50d40082daf188008a8dc1800003811041551640003c115744e0000701417,
  0x82347024002288a62c5ec190000401c4306000010071341700007090390cc400100400080064560100c0100001c050645618c33090170480441866244350f05920cb00ec7915441060ab178040022a,
  0x4d0b0201a1702e4640c471e402c4c800280b800770a1170008908b1640089a2a32c5400225424ac14c008910a2284e00220894ae1340088e141240089a1310c00896120ec00892110d400005290cc00,
  0x8423082a0c270c30741e458210893c04d0b0201a051ef4da020fd477c82e0942a4651b2748b025795e99e27ce65e16f0a03a80008002204280e88a2142410006260440f00c020741e458210893c05136,
  0x3e2132cac228ae8423082a0c3049c30c1d07916084224f01342c1a020270ad1b0250e0309d22de47717b6786939da45d4ad131cf7a0280040088a2142410006258820803a260440f008038910a32c8a,
  0xccc50d4400ec43126151344e14c541640162cda17c080e8f23380916c367ec1305089004008b1f9050008b9fa04c0000d2f0240083469020008a8010040004401822204262600d0a0400e88a2489402,
  0x202c07400064080bc1a0000905c050604606400048571047e0500004c12048000240505c5004c0002026024000045d0200001417060072a8af2c05607c4f140390988d1d85219c7e104d40300606424,
  0x45165084e0084000040401c130741215c7e214414081b4501e59421380220000f57021000080100704c1d048011983c8d5022a4f715c201f84106c02078a63816307c0008d3a078008840f0091100800,
  0x850254c3c214e008c81540f3090321682519039100377a04b238268d0272e0d51081e0020b6b8270000506019138531502662db73542600226330260022247c250022a3742400227384230001d0481e,
  0x31c2c002317142e002317202c0022e8c5c60ac008c5c00a0008880e74c2600008004128d4810842538c150840003d5809400428a40840007412010080040706809064180701f0880603063450020782a,
  0x60120101a0140101c1c540240855340a3506c6809415098e30c07e8002c058443e8280ac772242f31c6f0b9c93c8250023171c2f000040040806007071500902540a350e4333e8280aceb1dc890b02e,
  0x358d509c250000700412060f70dc3a2140300c0000d2e00c0004c08004180480401c1a0241706c68071500902154d02094601d0281201531c2638c2f0c07e3e9e0430440e821000108a1390a00004c08,
  0xe4340c82c0022103d0f03c0006805064090041201007020170601306c451a01c8000308032058df0c0310f4444301538c854087b3e82b1f14d090600942609cc00800082dac09c0088d7f0980002019,
  0x79140082a02c67780853c1021e8fa3fc2b07c0004c1a06c150a01e0001152016000130480905c1801c1a07405004630701f088d4030060781b084201f8e30540f02c750b033101f100c4a0580300007,
  0x780c01830450020cc320a82019c21214221e8f73e8280921f3402e0022387828002268742200225870210022486c200000502418068120100101c0318c2c0f82d05831128830c891238d40300612033,
  0x181c0300000c560180001c040241704c1a0486300c1f0b8390c8300f50c20c0c0e01b055d11f85738c0600c00024170481f1d40c02857030000140905c040601201c010201f00c630f82d058832450c,
  0x409070bce80403527819002316f835002316fc100000e04156038000440e548340000e54433002273882e001092c81f00007024040140c0641706006154320c02d0b10c1441c23cbd0700088d8707000,
  0x400004567044000240503012004170600404c550c8300b42c4301b1146854c3c08c8121025038263ccbc07c330d0008c5f60cc0004c050300806412010071f8e3154320b41b1a0240b8e50cc342100e,
  0x942609cbc07c610cccd1f4100010a28c2b000090481a00c05010070300105c1804c2d1445511c0d06dd10647e38c320c02c430451a1023e9072882b0442f224e804060094262f01f0cc10000100d49e,
  0xb858044a20ac2509827334610440004c682f01f0cc1900007011023cd030380e000090680301412010070300105c1804c2d1445511c0d06dd11f8670c8300b10c1146838c190d10241ca2040113602b,
  0xa42c0c10c02c0000c1701c05018130301a004121141c07c682f0ce2f42d1445511c3206c0d7447e02c670401503c9a1b00e06423045530180002404014070200c004170602d41c550c8300b10c08cfa,
  0x45403000040c804000040241702c05030010c10c0b0310f8040000a20c0b000050180c01c0305c550b438144470280a000120340a15c0a0001306c14018060000620c0b0180005c09010050600c07816,
  0x4020080001001030050f8040000401c390100002c0903403340030000a0202e034000100901cf702400028080900b0000400407018091e80a0000904801214090000919c090000a00c2a0240000c1d,
  0xc0102a1f00400008010a0010000400822008000080808402000020800200006]

private def cert : List Nat := cert0

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3.refute 10 10 1023 63 577 77 0x7f00000000000000000000000000000000000000000000000000000000000000001892000000000000000000000000000000000000000000000000000000000000000000000000062480000000000000000000000000000000000000018920000000000000000000000000000000000000000000000000000000000000000000000000000000001fd200000000000000000000000000000018920000000000000000000000000000000000e5240c8040006100200eb80a0820000000f0704370000000080000200046ad008040000000a0100c500fa1a01800004250043011eefd420aae030100090a9de054d8fffd02e0000000000bbff0000000000cb5601fcfe6000c25601acdc0000e84600802000002d89df5f13800024a8a0500100000010001c4a700003b73900c61b60000004818c06698000000000698718000004648698698380000688600004ccc0c06dc598004c42a0a9210000000800028040000030e2e0ec862000030183da520bd7400400040c00c1485e4fb5b920602803fe5b53eff7a00000002c30e94ff846048c700012a60953300000150 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3.cert (by decide +kernel) a hF hC
