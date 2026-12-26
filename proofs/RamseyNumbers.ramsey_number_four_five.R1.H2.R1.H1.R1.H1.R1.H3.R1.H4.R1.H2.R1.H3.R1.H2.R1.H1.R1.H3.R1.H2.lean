import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1

/-! Step H2: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2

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
  0x10105a9f0026c0429e0026c0369d00297a640e04cfaa70004069404c130000ea5696a5c0f405010026ca500f03c009b2940380e0026ba526c9b0009aa989ae6b0029800e9b0026a0069a002989aa6a,
  0x2be6e0001f9364a2fa6d0001f180815d0820000ea5e64170321e00003c0ea5e9607c209921b0cc6120d7617000a5697a645c1e082484200026b9b81f07c00a5a970380f0801f8181f0026ca526b9b66b,
  0x4282e034025d6621f2a10001f0805b2007a5a9755cc29a80009ac1f03c1303a97a62969aa95080210c42d9bc5c18081209761507c1bc330c271819181260700c0b4c12f1e80246a6d9b85c002989aa72,
  0x9961b4d48100974108325ca031b41b4b50001aa10026b07e97a566a0500e9b26f9c1750b8330c17346290a2e8fa314952811a880040694050140000fa5a9503a99a5e6c9a81f08022992061801e421f6,
  0x8184a00299a5e951805ca802e0cd080b2a114854a8ea50029703a6aa8c02a9203a8c009b00f0401154ea4002969b26a03a979892a0440180ea30026b9a81f4069503c0ea5e96082a19be70a88761f080,
  0x17206a857612848a81751d87c4d40280d0a06c26401475c4060e45744d220284c00299a5e950a82e422a10001f0c8335d85c0001f1702018081a82a55d5761f04a0caa3a845213000a5a970380f1284c,
  0x5ed0a0d41e51c398e6a21517b0026a03e96004023f2a50026aa650103c0ea5e96a560612042128761f0804d40280d0a06ea407900148065992d1b4780026a4040fa5e9604c0e07e99a54201e0602044c,
  0x935a980003c0ea5e969b0148182b07810045548e46814aa15a2a70026b03c0ea5e9607e0607a6f0ac541f270a8975a86a60000fa5a6c40699a5c13038148184c12842120788e9800401106c6d1eea5,
  0x4a97613870476ab0000ea66979b014868f94bc0d0486d572aa0029503e969a80ea669705076201354b61d0086d3e63704aa9002961b47a4c2a80000f0500ea5e6aa5a958182b5ec4ca9aa78ea031d880,
  0x4066c9aa97a640ea99087d82d0b80d42aa50081005a3b1d87c20135a980003e96a541303a97a626a5ee061301e0a02ba982d1251881c0302ea859854a9ea9aa80100aaba9800a581fa65665fc5213ea1,
  0xa380302e923fe0aaa470ab0cc2ca4cab0004069407e93aadb834cc5936ac002936daab0026aa62a92beaaaa400a62942d4d26c6aa0026a07e4c2c8c3a9da063c8caa4006e1b1362a7002a6a9800a5696,
  0x5ee06131354cc80186ac078280ad665ce681384981c0347c704da6d2bcb52d18cab000a56990510104c0ea5e9803e969b2949a81f4ce8b4d606421f60b42e0350a5cd6aa955c85c4313816a301781e8d,
  0x3e96a641f0529504c0ea5e6aa62065d1225ac1d0a02b5ce680b449462079b4af2d4b4632af0000f03a96a669707e06429730a2ae0001f10c495cead0000fa581f0501303a97a66959aa98a987e1ec77,
  0x9b4b52d18c5ec0003a9703e9686d268385d1baaf856b0002949aa6c330b1335c7abc0003e969a81303a98a5e99a56ac00aa61f87b1dd7b8184c20061ab60700eae0842d420280ad6613aaf47c70ab800,
  0xab0001a069172a60004f9c17d0000fa6413039019b29705296a566aa604c8197ba98771ec7e1a6ac00aaea92033e4210b44903675422075515c0a02b00c0c05a7405d664617d9a12d9cc4fa8470ac20a,
  0x9d017abe73ab209ab8701d126558088a47786ab093a4a31cd894eac00101a529834cb3606b000295406940c822170778a66d34d8861cbeab800a6296a5501a5003031263fa69828701de299b4d334981,
  0x1a154abeb093a4a308d571e610000f9aa969957b0884c0ad6614854ab0010092aab00003a99a5c0f9b26a04e960529507e650ad7b0884c598545c8265c03814aa48de681242d9d4330c8f90341255215,
  0x1f2488a63ca3261cfab0009ac1f0b57b08a6f0cc32132ac984541bc7e5a2711a26e93a4a2488a63ca3261cf98400a601303a99a5e959b00fa581407d095c83841803020fa98629034121de155da69,
  0x22d8f366b22da0e4a81630a693640007dd073c8c2ad8fac80003e962e530840c236615364009ac1fa666f1507c1bc7e5a271580689b83893aac72eae30c9e2a1c81589373d202e6b10001f6798f22eae,
  0x62988286ac000149b26a07e99a540f03a97a59014d402a90f903554abd0999449ab1740f438418072e500604db28585ab000a56961c12dab0072e528ac87424dcbab00007c0fa59015da4e1c068ab1ca,
  0x8f90355c550179d2af9ceac682b301cb94a183ad038354938e1cb1d0d9001830e2381c1d073cabad000a5a99a541f499061c0385d2b30000f0526c03a99a5e6aa5a954d402a90f903554abe65126ac,
  0x9ba7114aa4ab00d3e8f900c01accd900299a56989ac1f9aa969b0149ba6f9c452a90af4255c550179d273ace7a01eb04a0389f2389ec701d156ab000a540ea66970526c9a81fa5909ac4d91dc694d6a4,
  0x774001dc7b1f9db76c0007e4d2e583309ca71c92acc009a80ea66979b014006733e67403554ab00007c7c1f975984009ac1f03e96a566c04c0ea6697a626a9957b08a759bc330c84c0b6610a109ac4d9,
  0xad00003d019aa96a641f3657b08a750cc32132b1a92ac8392a05802816637752641c700e1747740003e9607d01a52981daa408a75132ac8392aabc330c8074a074171740e2b334cb360cc276dde774a3,
  0x5c94b9a016abc260e17051074ad64d928c53618236400a5298348b560ab5000d95ec33984229d432131dda92b4ab1dd0000f9a80ea66979b014a5696838104a8023e6630347657017998701d12d4a006,
  0x560c79ee7a498019ccb74827474056545c635eb40026b07c149b26f9c66e93a4b8e4ce381dd9a4e0000149a243910c77740003e960510107e655ec229d4330c84c36661a9aa4776ac0a02b83ab44a973,
  0xfa58149b26aa660e540012da7baca7a25d2071856ac8009ac1f404149b26aa5a9903e6f9c66e939609f2683807cad016839500067b9e930480c72dc5674151718d75440007e969aa999b00f93a69,
  0x132715826e0e24e546a492eac8392a058c29a5510000fa5a6b07e99a55010526c9a97b088339bd7d3647b1b5600e2a69d44c546650ae719ba4e0caae9f07c9842d426b2040169d156ad2739ed279e951,
  0x5ec229bd7da9a750cc32132653646d1ed7654454a92ac8392a4981600aaf00e7a01a69561004a27b064749f2630b449ac209938c271c90621812e4d90026b07c0fa59015ec229bd7d3647b1b6a69d433,
  0xadd7298919036ad0a13cae000406949aa982bcd30f4381158123497616b70001fa566c9a9755cc77a3533a328bad800052999b1548300dad0009b01404011551510026b406989a80f03a97a5a6c04c1f,
  0x2bcd3202a69d432132acae00298c2d622b75d0705591d9eab09ee7cac0000526b07d7b08a6f5f6a69d44cab26e9c4d913ab42007a578170ceb6ae2b800101a526aa601fa5a959b0132bcd30c8220b588,
  0x5d410ab15e559ca29c8b30ab74ac4e31d60a9c3833a62adc00a601303a99a5c1f9b11d00cfa036456f1bd988263349d11585adc00729c7355ca00101a52989ac1f052999aa6c9b97b08a6f5f6713644e,
  0x440dab15e3e8f900c023e1330601a02d0082809ae0009ac1f0526c04c0f03a97a5a99a54229bd7da9a750cc325d9759a4700b6b7551500440d062ac3e8f94020c030091391a58038adc0007c149b24e,
  0x9d4330cab80415e05e0882a284cc02abe058642d8a42888c4e901651c156a9ca2315a0900009ae6a9b01fa54229bd7d0ca8b0228ca35725ce6d0e02d1c2288a0009b01404e989aa99a540f03a97a5954,
  0xa99ca05e75ab0330c802abcc23e663865a00342dae6388e470ae8c527d0961827ae800052999aa6c57956a9c4e4767a2e27b60e7cae8000f4386198325eb90026c9ac0fa5a6aa66950501f08a6f5f6a6,
  0x422070a1664607a1ec0b4c2400026b052959aa6c04c1f3647a2017b08a6f5f6a69d4330c84cadc77ae01057817902ba4ce8b02e28a3209a35725cc458a0009ae6a03a9707e6c05299a5410578229bd7d,
  0x5013a626a03c0ea5e99a5a953647a2017b08a6f5f6a69d4330c84c546ac57ab08a01604954ad0fa3e44e00c023eeb60601a0b500025f79991a1c038116404482b00c0003e9904c0ea5e95a595f0e206,
  0x52999a81f5580d57aa5865204bcc715aa73e8b167885741c625df700091215cb21400a540f03a97a58c7468fc028b7401d0718d73e8009b29903c0ea5e969aa95034183e500008094680d0026b07d01,
  0x58100441b542a54027b9e9204b92f158c7029633e909030c209d9e599dd2143774209368030001f051019aa6c9395e55a7b9e9f705a749a67349cc7a9e28334160029907dd047456718972599e8a000,
  0x5cc00a56974d1340001f5cd500001f5d4fa00296a5c0e03e1b36400a5c0e990850026b4041403c0ea5e969b26aa669507c131317b088320ce6f9d57da98d92007a00c541bc7e986715802d9b8389f24e,
  0x10106e280029703a1886000a5d384e000a5e9948d23000d91e861202615edf786c005755c045f70026c04411000145715c0000e5755d000d91e861200fa54077a35345cd755ec009aa8b5d4009b28c,
  0x902647de8d5ce8b00172590381dd609900007d725c80036480861598a109400070292e90000a5a970380f4010000295a6509424003648048c4e1e9385d6188a07e1595958d7309e8d599590000e56559,
  0x485f71397badc2dae0003647a1848021664a35735d5344e077ad1600e2620440dadc009a802ad000a5697a65214840007e6b9beb0000d91e880575f7a78111bea5a2e8c000d9201231387a4e17518485,
  0x5ce085d4c74debc0026a2cabb000d91e861202184e123045751395957173a357292abb37cc0821590029603e08820000982b5856615ebb0001f92a4a0001f63d8f000033647a200850cc320884c1dc7e,
  0x230032143263c330884c566b4288d91e861201f7adabc0b44e6220d2cabc002949b26a330cb2c9bd2c800a5c0ea660d83400230032143263c330884c566b4288d91e861202b60b588aedcb37e64a3428,
  0x48cb2ad1882858aab445466bd000d91e88558038ab959ad1190a02b59959000033647a18480214330c822130a2230aa63d59ad2bc1fa610b588aedc313856581630e027465660a2bc00295a591946400,
  0x9b0cf33c0007e4c990003647a201f718485566641de8d4d1735d559000033647a2004c7dc61214330c82283523a74b2ad262ad8450b58a620a1af80000cd91e861200850cc320884c1fa610b55913a0d,
  0x697b0b6b713a0d48d21a74b204ab41de1798a690f44531ebc72dd62617b0009e30d85824c6af00004e09824000521785c0000cd91e861200850cc320884caf2bd7debe13aa75642d990cfaee1856400,
  0x56400add5da7811a96b70001a6f6b7002b4add1a024c372c8a2f9bd4c4566f400a5d314c400a551a468000f4455c456834b204a69af1cb6f4d1adc0007d715c400564033647a18480214330c822131f7,
  0x34a71605881383848eb47051a30d59001d7759c1231c100294348d2002989a8af2bc00a510134cd3002b800cd9184850cd595ed590001f9397b000033647a18480214330c822131595ec7e9842d902b7,
  0x5d8003647a900774d1645d68d5ce8b0016858c6b9000000c850cc221321b0b4d9200325668b55a9aad29e0458156400a580f3f18100014559560000321422ac0d9184800cc32132b83e82d5666e34caf,
  0x4d4e538001427056400a5c0e04e1c1300000c030004c00c85364220c833200611ea1b0b68c5646fa2c3d5d1721ae8d5cd754e131ad009468030001f5d174000d91868b139211dd765c46ba2c0007d76,
  0x1385a9c6699b97b928dfadc005d573a354e2ca8c34d8861cbea300092a453468c0001f916450000e04d5a568002143200c4c171741694e5ac1209e70126084640ca2c0004c148fa700001f5ad6b0000e,
  0x3208af0001b06b5897012437ae2bc00295a5912ae00007d705c00021422a0c3200e8b1aeb756a81a0a8b0026ca0a820026aa06810015a8a2b0130d91b07f4c6185d40bad1734651aa36ad5ca700ae8c,
  0x8508ab03655900c4ca6c32a2ebc1385553923a76b4a96624491a05c6a124098f2b7a2c0004e3c8f00003a979a80fa56968180100a000e1124302d44800ac0d95644ca6e40af17459c5a1254e46412,
  0x58abe002b036559af44c53921a741219155a7abead00c816be002621a96210d175c175a4173a3ebe0029545d170001404d55554003644e1554e5a923a76b4a9519a782baf2bd000148eabc0001f5a96a,
  0x32dbca0c009b0cb32c009b0cdb04000526890e41316c00006a1ad74afc00ac0d9566bd13240af919ad00c8229f049553e4648a1655686baf800a5e99038f93e400ac0d9566bd902be1605a5c97410c6b,
  0x365595c55a5c2281647919abc50d4e5545506a7199a6eb02c132dbca2c000514350c00a5699419060008508ab0365590c803a2ebd9c66eafa83afd5aa0a81adc5c5d165168645396b5542705e66b02c1,
  0xac0d9564031329b0c86a1aebf172b70e1f741ab8198280ad519c14b1268b0001452d4b0008508ab03655900c4ca6c32a0c3841ab8098280ae701268b1a86b172b7af2ad54466a0c0015471596b7002b0,
  0x5746c0008508ab0365590c803172bdaf4001329b216bd0e106ae02baf40013174169215ac640ad554669f03208af4009c2b752c430deb8adc009c04911519ae2b40dcf95269dadc00051495240021422,
  0x192be0008508ab03655900c4ca6c32a0c5caf668ade9e8a1554006402a2ba2c00a562b8ac00052689a000364791fdf757a9e04628a955a48c56a0c000515e5780000c4ca6cd9a0e8b56a28adebd1b07f,
  0xa651d474009b274b1000862bcad04911519b0c00364791fe18af2ad559121140db080000e709a08508ab0365591329ba78118a155a950002abe1e47fab523ae04e0dd66af80021422ac0d9564321722b,
  0x365595edbdab9bd00056169319a40bb0c005651d1385a9c4169bac2000134f13c00106ae02baf80021422ac0d95667500c4ca6c329c2beb085cb0c5557d650e0645d15516ac4476c5594009aa73b1400,
  0x1329b0c86ca2d65afabd0e0791fec6a78118a2a55693848d75159735ca8d1b000a6ebe9f0850e2b03655986156a6ab40680d4651a606620aead0269f4f2c2b0d215a8b2191bd34cd2621c130ec6002b0,
  0x5569ea7ebc0f24c5396aa742ba2e4c0029603e00a2c00ad2b0564fa1385a9c5654de6e9924b3109d6ee4266cc7ab6089300007d9b66c0007e4b92c009b29407ccc9324b219650008508ab0365599d403,
  0x522c60006c0b48508ab0365590c8031324c171741694e4869d19155a7ebda2e080324c0029eac1595ac2b0a2bc52c5505e7199a6eb02c132dbcaf400ac0d95644c1e47fa0cfa5428d5cd754d138192b4,
  0xaf6c606666822b05644cb1c5548cb2b20d22d183b25c56fdc4252c70008c341d476495b2400a60b42d0009924d30ec8001559c66e936493409f25c9e6f1a8b04c66eec70001f926490001f9364d0000f,
  0x8f2c71a8714ad232cac834cd22d0b560dd424895710d0610eb38ce2325e13ac009a8c9324009b0e238800a526c38ce3000f53ace97a0eb001013aceb001ea7acf53d400a60b52d4005569fa7944538d9,
  0x25dbb6e183290f5002b0365599c66e935671319b8fcf55426d1c5343d400a755c04a8d10d7382175030c64ddbb314f5000850e2b0365591329b539215ac6409955a7a9fb12bd512c5822c60651d03266,
  0xa755c04ab0365599c66e9369e05e663d6c132d8e7ad341923f718713d400862c88fc005d66d5ce8d7ac001309f25c9e6a1a74dc2b8200b31934750646380007d8e4dc00ac0d9566719ba4db003c3d49f,
  0x9b8f5af46455551a7cf9b1e0802e1405e668fc091c5313ac00a5c0e8521400043ab5661c43c586c70029b4d00b4518ead0434da6daf400a55364d800a5915638001329ba74f5556a5191144d00b3d400,
  0x35cbb3418370cc6254aa7506c0004c618c6749d9255d200155a7eb4a6ab0564fa1385a9c52b9ba6472abb3109d6ee4266ead31e083d400930850e06c0b422ac0d9566750c8031305c3ac581385a9c567,
  0x620c54780027c9c6211e00296498eb0011d2aa9b2ec00a651e2a80000c853644c08a9bac1591b02d930383ac791fe833e950a35735d5344e064a6955a7a9f512bc0f0f55396a474b20ac6b822c64c5d2,
  0x2ec4eac17d9c66e1fc79a795e05d5649c32a7cf50b51eb06bb72cd8741262f49f2250063c1844aad0ae70224005569e57a9f9259b158c772a0833aad98a700e2be498009b0ce33800a9d1e618c728a0a,
  0xb14703ac7fa79561e55e2ec4e49eb05f432ad089036bc0f027426a90340008a751b06800d55b12c51c0eb1fe9e558bb13879ac0320b43d036621f6c25827c03400ad29b08a751b06800d55b12c51c0eb,
  0x88089000229d46c1a003556c4b14702eeb00ca9ea6ceb1e47f1395e034f998e9d0b4893d4389f262b080d002be57cf5002b05f6719ba9fa780c86a081f6ad72aaf908c122400a6c229d46c1a003556c4,
  0x1f6bb72aa7274c74998630c3c09d096800007da049800034033d4229d46c1a155b12c51c0bbac17d0ca9fa782d1244547a08464791fc4e9c66eae87d580169f0160029603e654780004e673d40004c14,
  0xac17da7c681c1a0478eb70e201f4598fead018744a24c002964a1280029603e158fc00581589f1d2880009b27b7480003d58560009aa7a70c00ac17d9c66ea7e9e1a0701e47f57956ab63b98ebc99208,
  0x58bb138eb4aa9bad20780c4993000a5c0e80e03002970381381e07002964a92a00296a5c0e03e06058001b06800d55a7870088329d6c4b14bb0369c224f5a74169305413a3f3aeb401a634a07403400,
  0x31d2666d9f27a830001f67d9f000c54998f2327b002bb32d379e8002beaa99c000381351d470029703a997d9f60001600c2d125089c02b99400a5697a65084200000d55a78549329aab2039d42193000,
  0xa9cc72f5b5b080099c161282b421f60f27aa9e7b828c74999b67c9eae8000394a528001a0705587f4a9581f6a900155a7a03a6816a7e703d44a0ae9b421f63ad270f0791fd4757956066679eaa79ee0a,
  0xa0a7a2f5b1360d766a84a1e8939258a28e4000e3390ed7c1e6390003a8e97c1f00026c390e40001f6699a000bd31db52f40003d5b56c0052a03ad29a058681c267aeabc5987f1d01e4a9287d87d9ea69,
  0x8f66905c0b409e6000144090200297a650a3b4001b0031c0685569e034169326580e9a2ee8310ce44b127a6c0d0029e80eb4a6a9faa54a05c161a07099ec2164588ee693ac74a6dc34a15ba7220a041e,
  0x741c635dc6002be5d045ac2719b82b10ec741eb44cd369b5f0002954cd330029941d070000d1b0039a08912a9b798229d5681f469546ac49d2700268128032240d1b0169942b7d8eda76b4a9617a7c7d,
  0x5f6711f4699b974546ac554bb934381169f1654471a9ca755c05dca998c5a9ec1741d4269c60029f545741154457eb09c66e9369baf83c7c208b180c02c180653384e66728c5a9ec1219c69907171800,
  0x2e463281de8d000a662288800314c76ea4c0020705843a729d1f4695455580d4aa7e9aad0172aa62858590e40a5112999ebaaf1661c41e9eaa7315b76e4a22819f84c0049c0d1b00308832ac27559d68,
  0x4e1e87800ac1685817d0d4fa58c73a1c00a729d81c168d01e0ad60a10398d00005239a100081c1610e9ca74eda6ab4a963f98a9ea7c3952a3b9a63405e678f6169e84a932a76edb11609a362222a9af,
  0x8ee69b11bb6e49f931b41cc714dac5000c62d0c467ec400016a7207a744384e34a1c1e3b69aa969ea7d4a8ee6905c738f61e1280a4a4639ea4c6edb1265af30ca06de13002c29ea7a002949b0ccb0800,
  0xa7e03a6ab42ec59b25f69ea9d9895c05e16b2a700e54499ea7315b93119f4dc8c49c0080c4aaea3c51039b28000782b0a166b240084c16b141e0aeb0582879c17d0e4e0b1c007d8eda76b4a967aa7a9f,
  0xaf2d4b46ee130001353d4f00270058435454a80d55a7ec95c9f69e839511c6348b56edb869cd5295d371800a7417ad2169e9ca928d13619330ca56e5c60000d1b00349dc605a6584ec71f46955551,
  0x9e96b0f29d1655c05e668f00a10ead459709b47134db76d8beb3400a5d164580054603ad29a554169c04352817718592a94fa761684ecbb32c132dbcb34006edb9316cc000c467d9d292cb0001f6759d,
  0x9329d98839512d05eca4285af6dcc3b440034cd26dda730ed00029aa969d0629c3ee9bb3c00a580f3ecfb00295a59354d400ad29a5d84a555c64aa9f162692aac4b3800058695555180ecd1282b421f6,
  0x26c4041306c1018c711d95206c00b44faad13618c71b39b46edb927ece0017612a70058423e80ab31008a20352ab4b38634d6cfa7ed19a458931336e0a42f9bab4400ad00a402285d84aa7c179a54f,
  0x458e0098cf002c29c0cfa6ab4aed3667463228927192a6f05833c00b0a0346c118a01b33e844013667439018c0450cf0029746d1b0017612a703e816b46ce80ced0462806c1ea11004d9dd0e406452ce,
  0x9983cb01c6000c76eca4319b82a8596f0005569fabec14adc7210864ddbc67c5929ec97520831ce0001271b06e1740d00c16995e6b34fa5d84a10aceb097b33c0a4022880ebbb3d9da7c8a9a5373001e,
  0x2b09c66e5d167114e093555a7d51511c610dc76f114b466605d4b0adf05ac5971800b30c32919db4400ac2719ba4d5569f5457459c455118367cda24e6671ecc295c700155a7e08ae1bc60c9736986,
  0x9a0897984aa6c225d2750e2acaf92b0b6b40311449c0033c6c148545444a0cabc80c55ad12a0c8000346c00d271746e9f8cf08832a985c9d5675d155546ac0e045a7e7d511d270dc62252bad00c450cf,
  0x38ce2325e12b4003c5ec2b4ae78def3b8ad001e87a4f23c400554e83c8f179ce8001013a0e80015181608ad12a138555aebc0adc7001510e03905a039c2b40ad2a5ac4e7180033c6c148545444f03403,
  0x1551e4aaaf030f52a8431655c2b9ca928c2361832b400348b560cc277cae248ae000691f5d32b8005569f5454471eb44a84e154aa5aebca6ec409abe0aec6066668f14fb20b234cd22d583750923a0ad,
  0xe0459c0f5afa9b0340033c6c1485454432a6aac80e7508832000cf1b04f1500d0c9743a0320012733c6c148545444f03403718ad0881d80d6bad04e4a8e8000525569f13c5471d76545442b4f998e9d,
  0xb8330c2a14202d214169941e0b1751b054b2690a3d73529490440d0002d5d5080581e5fe840460352abcad1730ca8f18e90a8c551b000a562a0c800a56974602d000031b00d33c5413c320c42d99574,
  0xb01607aa1080031506ea88731b20352a9a5ce8fa416418cbb16ccf3ad2805e9b01e1e3a000a580f838cf0001106d4959173a428f1b000034201b0d9188831705c0000d080602045c1b0000340d0000d,
  0x61c3534c9c6682e00295a65223c80004d523c40080d4aa6ab498a9d3b94f05cee00299830ee000e80cc85034600c2a15c82e0b5754202c0581e082a2a406ca3d4a5cc6c000332140d2042e0c02d5d508,
  0x9a46c02c3300013050fd1b00004d4c0cc002145215055a8c300000d00c2e0cc30a85080b4850581e0b175180813a0825c86c14aa316c55594eea78118a2a598949400f1019731ca8f3ca9102a9344d89,
  0xd72a403318c9c80d4aad262a74e84d45b0cc003c809402cf53c173a00005a9e046a5524ed46c1e5d68f5cc9c00085034810b860081760bc4a3e803a8c5b3ba9e0462806c33a9549400f20491b02804,
  0xd5430bd4905eb43ba7a00cf116cfda6e1e932d05ed18344a44ddb930cf1001af6b49d295b446000a56964b4fd00176128f2932d05ee452288b6b4f100014808ee00085034600b8203e830205760bc4a,
  0x6e49727c9e69cf1002b4a6852150554a83300085034810b860081760bc4a3e81600c300cc6e1ce87079f63b69da6aa5524173c4632ec5b3ad28a6c09878300029da969f0b80d08269a78811817612971,
  0x6548c488006e9b72892d000c3281b7280005d84ab417b290a16bdb730d27001b46e49730c9f69d220029da969e2140d2042e180205d82f52817a7e69ad030128fa00e168786e1cec4a1d71074349e9b4,
  0x6bda73443991c9b001ae654d149c009ea9da969f9a69e5297612ac4282070e54349d2d2a5ae654d1280000269f0b80d08269a7a9a0c085204605d82f128fa00d710d14348ac44a46349ca04b49f2a5b5,
  0x394628000a76a5a7c2e034209a69e21481181760bd4a0c0163c40926c1e09ab045a715d66e5cd7ba3cc0a424a26c003c69da969e2140d2042e180205d82f52830128039e92215c72281b930d272a49b,
  0x124210c57659ea11508200c000b80d08085180813e97612830072033b62806c26401475c43915cf20280744c1c000302140d2042e180205d82f3e81600c3326df60782658c571c8e853d4a2801c07000,
  0xa580f874300001f5b82f0001404d420b80005825ac0855f44981e9b1205b5ac280a8821506e9c5670366e2007a1c81c586b40ed1746a6d08400a652007000a569947c0d0000303420170850581c18081,
  0x99a49458bc08400a59303c400a580f840c00000305825ac0855f4485d82112607421f65ac3b1069d15d470b82fa7c520c27159c0c9ba3f936491f0d0278317345c26c0081cc6255961700007d8d0c400,
  0xac0855f4485d84981e9b0a02a0b1749a02e1b8f102c2d26c3b05d169980a26c00a5c0e7fc9b0000305825ac0855f4485d84981e9b0849b0a02a0b0820b8541ba9f9c4fd300f19b87202e4d56c2d0643b,
  0x7d96b0ec411385851e700ba718a0809b95e05e66b00cbb043147c0000c2105825ac0855f4485d84981c9b421f65ac3b1069d9c02ea7c300323f1506e1587c9c66e9364925c9f279d626c0000c2105825,
  0x9c5087da6e0ee9d475470be281595e47cd5b05ca72ca527585480000515447c0007e48474004741ca689b00016096b02157d120495d82126d1f0a82c5d2701507ab24210000305825ac0855f44812508,
  0x3e42100003ac0855f52205a714c26e0b91d0acb742244105420026b9aa6c07e6f9c6739d2769dd229e2729e6484c0009b2949a81f330b09212200003214681c08105825ac17d12607a6c791fc9b13ac9,
  0x26c7706019a6922166705563f5195c0ae9f031081060a530d22d4b47418a2d920000034891d728b63058a53000052195180007d6f508000584981e9b09485084811c068480f13ac0ca69421523f5469d,
  0x631520000351d85628d06459625161000c12d1ca5500081e9b05a3c9c1550642ba7cff7d80ca763f54800a580f3fcff00003084851f416096b05f4695083d0bc4951c2054607a6c481c1201d0fd300eb,
  0x4ce6d2bcb42d58c5840051d51ac0855f607a6c16ad00c3e69d47e9fabcfe0663c2007a579546158a5849f0ad8c3f80051c851f46908151ac17d81c16548771ed35ad0f9a751f572af551856296127c2b,
  0x5a5520000398a270469da68f94fc0000e9e8a0fe4800004d3f3f80000c85058490944881eb05f4210807d1a5420f520548fe585f65ae9d138599c5675726e1dd364cdeb08400080280ae689c07a1dd36,
  0x7f17d0029603e000f44652148000201d5765bc0000eb05669b432264a86b5d9615b800a590c43000ac169565690017d564d95640000c2f509520e05741151a68f9a763f47c4e4c16900299411040001f,
  0x571546158a25c9f6082b4114c5300000eaf530b46158a340b66454c000034829b0853f08c460e2b05a5590bd6ea68f9a763f5bd1fa7d301544e8601c1c176585486397d02c198f07a1dd335a400a580f,
  0x1ac748981c4c04e164fd5707705d5482a51628b653000082b05654c4016e1ec599c16b0ad4c002b0566afad1203e69d57017552666158a2f16e00003ac159abc20a7e9b030ffad1203e69d066668f07b,
  0x480215a6b43e69d5302e5515347c4b1856f0bd4c0000f54d53000138c554000035a40c0869f53142566b00951e820611884b9c14c00003a7d69ad1203e69d0329b0842311838ac269821590802fabd4c,
  0x20c68578175ce015d40a4c5780016b1385b99e4d924972789f75978001694f05b05d5e5b800a665f5a400a6eb40312f4bc0017c613f45f00003a6d4c26c2f5e06f17c613f54c000731586a26c9b00003,
  0xe680b95e5581aa6c1c4bd6e888b20e2016358a2d0c4736ae6b800314c3759e02618d0029d0614d4006802666608000394d5340000d20085715c04612c290b96ea7e9d55d785e0005c28b3b825a3578,
  0x700d1c9565781a60aa5449c7a7c250ac4b5ba229a4b20e20174d8a62cc65e00030dc13489872dd30029b0352f531781c81c48021448256b828b2452834b2719856298c27dc7000b4311cd928a471800,
  0x30ec17059825dd40001f66198000031be9b17c7e5c42112c2ea7c7c481571194c478d93c55b094541a00c06019ac2663ba719ba4d924c5279cd3198c696c1608001f06f1f92fa6c5f531200847a5e056,
  0x49129a4250ae220e20174d8a62cc65740000eb4a68230951060800a59104400000d4ca6c211f86f1f05f5e11e364fd30182094541a07215ab09c5760726e12e4d0b9d4998d6369987049e5e00000ec0,
  0x8f1d40655d0017860ab05655d134565895d00003a6c0d53064ad29a48021574725c5d411acf4429f095575881914a3c364835740004e3575000a6c0d53064ad120085569c04b5d8681955d5381aa74b2,
  0x751628f02309582064f9a768b5000ca7cff5740003d40500005e14c4829b0855d1b86a3661856982b3eb0589591352153864a75714484612e7020e3c5ac170a149574005e14c4829b576180720f1a056,
  0x149d4ac168564465d1e000023095744786175000480f9a755d53178860681a45259c23989744bc5d5e00000d5d5302119c5159c23096625d11e5000c18a9f8228412d780000353120a6d785747314c67,
  0x71c00a65f578c0000d5d531e03657860ab4a6821584831e880ac159a6d0c4102b0a2c95c04e1ad2183477a75c771c0000eb05669b5d0460e17643104585610015d531205e1e03661820178000211a069,
  0x5315d5e29aad18271d6153000584d91a05259d6100003a6d6120c671967079838431040ad610000398910a742b78d6e7980000d7860ab0566b4a695d53120085e0364801e9c70e26244172a742878d6e,
  0x9c4f19b80c02d1a45c285e1300b84b5d97b1a0b74757800003ac1595747da6c6e3c40c152719b8fd3ac685a06312e4d444c55ac56584c6735c927978000030b98c696c15840000d425d0685740008520,
  0xac159574549c66e1f46e20c681fc799a1564752f578d4b051a622a7315c700101350d4000035655d152719b87d12c2b5d97b1a07f1e6ae4749124dcb6300000d4c0ec3da6c2147825ac159574541b87d,
  0xac159574541b87d71d194bc7c1fd6771c0000eb05655d152719b87d1ba9b6302e4c1c759e4d1f07a4bd1a444c5585e616c1c5adc60a1c70000359c7a0ba9eac1599c66eb26c05bac132c317980000e9e,
  0x550005e14c0ec3d085c70951903182550807506e1f52f5500000de7080699c15412e9f821540000379c629c04b09e69a7d404ea9d79c0004d3a4e80000e3c5d84b0ba70a781716cf95ae9d0a54979c00,
  0x50832191d4000031f85a9c1210ac645b16c002b056538861235d4111695c5c973a35c700003095828629e045405e00000d4c0ec3d0857871c25609190315420c681fc791c12f1f5515e4f95784b04a08,
  0x2b0564270a2c99c2687184d1bcb26358a7a400364791fc835356e13ac95b800ad12f8606f1aa285686a00003ac159365727de8d5cd754e29aad110988280469d78d6e7a00000eb0565c7a6ab44416c,
  0x5d68d5cdae0029d5303b0f51a02500b3e28550d91fc7920d5e05d787a1d4ac159084b27b28d5cd754c6bf559d36b98a12cb46f5ae0011a02500b3e9f8a15e7a1d4ac159a6d1771a8c02d8a1be1274dec,
  0x6b800550d95303b0f4831fc795e1d47a06a465384e00000d54364791fd4c0ec3d469ae4e218a78117e0044e0005303b0f51a550d91fd781e4837a1d40840940228b3d5ea7d6e7a5ae13ac31584b4c566,
  0x1ea0d5ad238f29d09c28a954905c6a002b0565746bab41a82071c6a00003ac1595d0d9469ae0805b5d9215ad2312c720a29a025114c5c69b5612d5ae00003ac1593656c5d84b0b9e6a784d8620d5ade9,
  0x7ccc33000a526a9b0cc2c4cd664cc000030854c0f43b550d94e06a466b4031ae0ba9e8608079e700806a0000312c278229f4e940a75ae00138550d95303b0f4210946a2005559c6a002b0564d91a858,
  0xa7d1ea2c0c4e270a10801fa1a4e00000c2e3300ca6a9f4829b0805b18883868cd4840d3c86e4e14c2d95468d380000325c9f689540000fa5a1d8687f200556e54c000c12d24b4e00000c631c42f33400,
  0xa68f9a753808c46ac208b19590300b0653013855072181b87014a160bd226ba701c9bd476512d06a000b6350b770986341bd00003ac1594887a4cc771ca68ad57b474b76b80000e9b4329a480f9a742e,
  0x2d4c77389f661bd00003695a26909a6b80000d1e20c5b0829f0842311930b19455c4521c9223c9bdad51d5f40003d4551400a5c0e40d03000130520b4e00000c21a6c6a128480f83a0b91e4810c5f69f,
  0x52398e8237080000c054829a40c484786a3d4808607a1844a4e02e0843aa729d0805b20d7da2ccc6f4d4354b73b0726d854149425f40000c2f5c570149303b25b3da593b00038ce23b1e13b00000dae,
  0x3d47a20061129380b8210e920a729da6805861035f5864c02370a8b1b87d331565dea7aa86831dbd718d55f400739cb24dc6000030169a40e18a7c5414a847092211945ad51d728d52ddcb6189d61800]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x861212c877ad5715ee8631e88a2561660a7290a172e4a24ce538ce2325e138800a29ea394ea3d1e27b4f739df139400a510139ce70006f858701ad215c4776f40057e7e61800a590e4380000c484786a,
  0x3d461129380843aa729d5f50e4300a01a8b118e20805b20d713c8723880000d7d0843a1210c438061aa9ca768b1184a0ba9f515c3748239f54806681a0a854e00a478f51e8801852057986139bd5dc52,
  0x3d480482b4860615747d8686e55ccc4e0541e95eaa817a9e0931e4c315b21a0e20bc9b2e0e50001f678e2000034806aa729d3d421128480b91ea7c8038a0811a8bad218868201f6841200000c484786a,
  0x150e55d97120c685195e55a6726d1d0497b01a1a2dd0f3940000cf520120ad2181855d1507d1b87a12c2e4e29f3321a3945b20d6b070290197043c723ca4c39cc22dda4394006e9b22e4e7000030ba9f,
  0xc481aa9ca74213951e36425ac1595746e1f4543a8685d84b0ba9f4c0f443c284e158029499981a39400a65053d00000eb05642f26c560195243c2b4c02e3a80000eb4480f5a70612007a8615d1b87d,
  0x150811a1560bc9b159c3549d20ae7c57ce500003480f5366181e883a695e5590f06809824f700003ac1593d47c1bc7e4817612c2ea7d573aa9a4c218150ea000034e29ca74f443c28029499981a3a800,
  0x448083a80000d5c47d1d350d5b05b65200000ce508eb0564481aa9ca74f50807b1f877b24f4415300111f4d1e042c00a650b41400901603a80000c484806aa729d3d4213968b988251bc7cac1593a8f7,
  0x5e09481565dc121deb0565520342b020078213343eb4abd462b91d2d8b762d12000d94844e42c0039423ac15908438118484806aa729d3d6719b8ea0807b1f87742d5c478122014506a09521e086134,
  0x5f40000eb05669ca74f50807b1f8775710b1a0700bd1f5dc7405e094484e47a3f3f42babcf45c0d32cdd593c8e2d98a44800a60b32cc0000eb05651d728b662d8f22d7000003080f51fa9ca751f1ed5c,
  0x355db44ab92d8a743d852f1120018b628a74480000eb056520a729d449715bc741ad563dc541a11f5de9f9a57db059e825050642bb18f70019e6f59e000b62dd8b6f40000d0f898076780000d1d93cd2,
  0x2b9461200000d38948b56400000d836408c2288b77d8b000af23585628976140000cf443c070290c9a02b43c0000cea394210e04608c481a8f7ac1595d8f51dd0b1a4201fa9ca751f1ed5c05e09352c1,
  0xf43e1a8f52007c478d957425566b03a80056461ac11e094e5000031aa9ca74f508520120e508c460e2b0564ea3dd760807b1f8775710b0486947c1782512474af43e9a011336158b6402b47a0851480,
  0xf43e3d4a231c309a61a1847a0a6b460a4a45d1a620be664001f06f1f9d7704c7134309a61a1e829609666400029ca575d8500003759a5295120001f6650f000030ba9e558b5349d6695a4294f700048,
  0xa74f5665266282909549478d81847a9298a000c536a096780000c4809c6aa729d0f6843d47c1bd383dd0f1f82ea7e9e0ec3e4498564086665b2151788618aad0c54691200003120270ba9fa786a4e03b,
  0x5798a000d2120271a9380ec3d0f99e629ac2691200003120271aa9ca743da10f51f06f0ba9e5587e4e03e3dd0f4489a6959e628cc21a8b09428ac149564d84764d72c653dc00120271a9380f99e0f69c,
  0x7598a24d886280000cf7120270bac13506aa729d0f6843d47c1be9e5587e0ec3e3491262ab05858890d5926493151cb3647a4480000cf7120270bac11aa9ca743da10f51f06fa795609578478541eaa7,
  0x151b262800519398a06d4012e01d12000031203b0f43e1aa9ca74f509c2e4e284a7a9f1f86f1f0f7352c14498a2d590664936c988151783dc0000d123dc4809c2eb04d41aa9ca743da10f51f06f0ec3e,
  0x33dc6a3d0480ec3e42404a68f544a9c2d4c563ca232ca2000033dc6a3d29a1203d0fa9ca74f50858a34ca24984b0ba84a787e1be186c854288001203b0f43e1a8f565188230255e11e1855d1f86f,
  0x4480a40228860a20f55d7805d74199000033dc6a3d0480ec3e42404a68f54480a40228861032883da729d0858a640d36518834425478611e95d6e05464000ab92612e841f86f151b264000b08cb63d8a,
  0xa2c7a331c8a9c56931521a190000033dc6a3d0480ec3e42404a683d3d69c4480a402282890386012640b66647e1bc546795775a672190f288001bc546c59e00003640f71a8f41203b0f9092d804a68f5,
  0x34d8861cbe0ec0000c6a3d4e53a8480ec3d0fa9ca74213dcf44269a011122880a4022840e180495d1f86f1521a55e6735cd864025ac1300b84b631765ed60ac465aba7cac8a2000031506f99c7e47940,
  0x6b5a435425000034e02e5da9ca76b04c2713d26e0a64d52417824c5584f7615ad69091448002609a6b4f7000a20806a3d4e53a8480ec3d0fa9ca7421365781e88316d765ad2312c29ad0b25251a45deb,
  0x12000a580f7e43d0026a2c43b00025094001a8f51203e0f4e50ed5d09425000031a8f51bca2080e53a8480f43ea729d084811517612c2e4e29ea7d120958247a8b8685b3316b07029524178264c39cc2,
  0x6adaa23c446e17620cb100003a7e9e094491143f466b4868cc47a4a111761a083579462c0b00001f9224e354c76e0b000003094491169e045402880000c25124450fd19b08cc0ec3d43c481a8009a8b0,
  0x578d82c40000c25124450fd194be9ca7540a7e9ead21a330912610f6c8c23a800094491143f464d3349b2309ac6aca33940000c251251e200450fd194be9ca7540a7e9ead21a55ccc1e8b034cd26c8c2,
  0x2f10039400404db36c0000c25124450fd19ad11e4be9ca7540a7a9f33157868e53a8e2934c21e4836c95e360d800003094491143f466b4478801e92fa729d5029ea7ccc55e1a2c4e53a8e2934c220db2,
  0x124450fd19478d81fc73396c20ee4d43c9136000360251251e1fce534d126c9ba260e50007f248a4229b96d09827db06ec6316dbf4480000cd8094494787f0fc45934912611d43db218ca78adb06d0db,
  0x51800094494787f5d844394450fd1992a4d07c584e08b29db425cba400dc998906fcdb18db024000241b018cbb2d890001b26d4974e000094491143f466c20ec1f3940007d9c07c0000c6e1f4542c425,
  0x4651e34cd26c8c26a9ab1108e23d766ec83518003606e1f4542c4251251e0fc451fc735d8443949034daa519ba6e4a724000094494787f1143f4653822ca76d09727cba6c1bb4006316cdc6fcbb998b6,
  0x251c42c400094491143f466b447a9b0184c400808a2182c00000c25124450fd19ad11e1507d1b8b1360904be9ca7540a7a9f3321a55d462c0791617607125110e707cc224000a652549400094491143f,
  0x2c0250fc49ae03711519ad11e2c4d36a9875e0801547f1cc4c568c18a1b96d0f927cd06ec5b485c418c946fcb10000324025124450fd19ad11e9281f1e8791604c9360d48d21304551cc63569b4474d0,
  0x161216fc632400000ca2094491143f466b43e69d5029f24218478801300c8202112cb0ae037524b1354ff1cd5a0647f99a4d474be18cd84845836000a562936000240b00943f126b80dcb1394b100090,
  0xd0f388912c40028825124450fd19ad11e2415d5d2181fc900000328825124450fd19ad0f9a7540a7c6a47821240b0ae0372c618200551fc731315a030ff8201912e66524d5344d82d1b96d0be2f131,
  0x2340000c251251e18861288450fd19ad0f9a7540a7c219a08912c0c820d800003240251251e14062184a21143f466b43e69d5029f1a8212c218132b81fc0c0de0812d499a01784e66b30c107cb12f000,
  0x2405d1251e14062184a20fd19ad0f9a7540a7c6a0852312e08030c222526260c56c52f000251251e1fcbc2405d14062184a21143f466b43e69d1aa849a0731f6cc29dba4e1230008d2d4e5001bb6c48d,
  0xa75495dc374c40000c251251e1fcbc2405d188a21143f466b43e69d500b14be2b4266618c17371495dc374bc0000ca2094491143f466b43e69d5029f0844b09e08b18c24999b370dc00003094452c4bc,
  0x2411e184622240a400bc174501a81706503514040dd0e07c2726a7b6c53100003094494787f288450fd19ad0f9a75408ad099986305d313710f388d63700000cbc2405d0944947862288450fd19ad0f9,
  0xa7540a7d2f37131a11231f41f43ce2110d68f4dc000032f090094494785018861288450fd19ad0f9a7540a7c6a0844b8200c226cc4c6388f47d4c40000c2112ca2094491143f466b43e69d5029f8200c,
  0x6c956314ea4e0da15a66070682e17707c373a80000c90360bc174251251e140621846a394a21143f466b43e69d5029f0844b820c7498c527d0966c2748c0000c251251e1fcbc24062288450fd19ad0f9,
  0x174251251e140621846a394dc288450fd19ad0f9a7540a7d23a107d868c76c8ea389ba268b8258686d09b26c0000d2328825124450fd19ad0f9a749047862a10bc1f540a7cd8174501846a394dc868c7,
  0xa746a47a841b8545dc506c468064982e5b88787a24000052331400000ca2094491143f466b43e69d5006a4789018462140bc174d8394dc26dbb6c499269b843ce21e4583581c998b90700000c90360bc,
  0xf90ea6c4a28ab43e69d5029f478900806220c9968893358b687e1e2dc8073490000251251e16c831881c0843a0feb80f8972e6493c8722640000c1c0843a0943f126b811519019002c29b128a2ad0f9,
  0x15177141b11a0d76e998248b766a081105000003070210e8250fc49ae04546406400b00f8a2ad0f9a75401a91e0806220c5b739be22cd092d0f92454350726dc9900003070210e8250fc49ae04546406,
  0x151771a1ba4b4c718e1a1400000c50070210e8250fc49ae03e28845466b43e69d5009f2ad98351ab698b82400000c1c0843a0943f126b8115190183e439002c04a28ab43e69d5029f1a890266841f46e,
  0x2ddba150525088e00050070210e8250fc49ae0b334da623cb0128a211519ad0f9a768494c6e240000704a24099142681400000c50070210e8250fc49ae0b0128a211519ad0f9a7540a7c6a266841f46e,
  0xae29b018b04385034cb36988f688900806220c5b238a3358b687d253c8b72007a1c8ec0700000c50070210e8250fc49ae0b334da623c4a6888e115190183e438b028ab43e69d5029f1a91e0806220d4c,
  0xf82c11a621f04c3d47d110300fc7f05c4111400a729d87a161f0410001c52c3f0004b1042c4202c0001c8143e0001c80c250001c98c210000308425114490fd1e466b41a8a23e69d5029f0704a0f83a,
  0x26400a729d1a88e9a4201f91f1a44c214900906a0001c86c900007d1687e1407e0001c1182a3b48e0029ca744b9882c9a47d1687e1406a00297a65241400000c4912c000514112400a729da7a9f08425,
  0x16c6346523000033b119000148c8ec0004a5d82c3a80008069554dc002b05644c35c9036000072a035c0026eb05648e1f8a22c04c3d4531b839580bc0001c8b8b00001c984a2000240749926c00070ed,
  0x14c6e0e56028800070fa1a800a729d1146a12e621282c1fa2f2c0bc19c7c5544500083204d92f0001146aa7012a749bac1592f23f48cd71e95c1a8002f29ca763f26c8e362b056445370b01fd254d8ea,
  0x2389bac15928a3f4bcd72007a4c15c1e800072b64c000a689b238a2a729d8fcd8ac1594906a1547f48d254d8ea16c634652f002b05669a080693715148c2115524000034c123002b05647e2886a130f5,
  0x1506eac14c881591fc6a5440007287530000711b52400a729d9887ea2c214bc4a0ad0510dfd518124140008531516281605656d460001c5154500299891450001c8b13100003a78111252f0029ca769a,
  0x5e02e4f44910c4436a9d47a6153c5b5e0000513d4f4000709325c541b88118020a7a9fb04d650cd29907c1cd386d1570c26987c5b0a4b988978000032dcc63d61e10cb94315700003071a269c9355800,
  0x2ccd2300f70001c00c541b881180205589825d786b9a4269826bc86625876d138a826122d1e1001e418312cd7800072158f2034b961c0007043110fa984736d03b33a8b6080000c1c558982046024daf,
  0x7b8ca32800a50e63980038cc9979e53bcca7d18200003071781506e20460081873dc360dd760b829a7a9f5ac5b560d236a668f07c98ec83dc000700325c98081ad3ddaf21893625b44e2a022d1e07831,
  0x991d7244a422a6e691a59c4a6102b045c1e2f9954243a22800070033dd781506e20460080360dd760b829a7a9f5ac5b158305615b066668f13c1f263a6ab430e7a3d11175cc66949160a573a4ef399e4,
  0x45ccc6c8c2290306d11236cef00014810e60000327893690a5219b4270000712f22a632280000c1c542903ea9aad1102289330da4295a510117469750e89c4214a07973a3c8a00003072b4a69103e9af,
  0xb08844dd1d07863a1c4045d645d6905ce8f37c0000c731f0541b881180206c9b437d1234cdb4750056c630245b3c8df001b04486373d120001c00d2f52ce63e603a74120e8495d81799a3c02840400be,
  0x338ee124c531e9f3c83016ca30001c00c541b881180205e0f73288a1f073271af244a3690efa68df291d86c85bb08842edc918cf27000936d002280000c1cad29a441a46bd2f52c541b88118020694df,
  0x37eb4398c531d2563a9b3b80000e8b4429da68f937c000712f2d0b5a70e6a76b43b8ca00003070731f08a27d2f1506e080a34e1b429d0f2d0b5a70e6a76b43b8a30000327c8118020b091d7250f18c3b,
  0x32046008042110295ad9116c56231da1580012048000a312093120000700328c913bac2b04486742e0f44312000070a3244731f08a27d2f1506e20460081386d08c32937674280a51e0597616c3a,
  0x3989e24db531cc26908a00295a66231580000c1c1506e204600812f2289f2ac483ea63a6ab4441112d664aec9343ca51594b5429028c8c31c3107a8f5cd7545c400ba42a7ea00c048000206c93861ca3,
  0x6d4573bc0000e9aad0f498a9ba75047d83a2280000c1c20460080ea121421495d4bd080e906a6e9ca744998a9fad0cc98ce618c5616c57478301088a3b89f31db515800071566bc983b80007003ad12f,
  0x1c4bcf980e9d0ea6241d562ccb892d12002624d69d16d693dc0000c1c20460080ea121421495d4bc2ea7c8a3e603a743a41e9b988f5332a047830108ef3b9ae24c8a0001c27c2098ce618cc531cf2,
  0x260293b98924c1e6bab8100ef0001c98c6339820314ef3c83016c8a0001c00c81180203a848508525752f1588a100fa18cf7ad0e63e512468b524d7b0c48c158000702027cb5315373c8cb230576d51a,
  0x4d8631c8fa991b5100a531e42aa04800003072b462491261a20d43a66116278099913618cf70001c00c5620460080ea121421495d4bcf980e9d0e84998943a7ccc2295634a4b2e0ef9a57b3088a00156,
  0x5a8b20a41e52c17159893bc3a8063c2f84045c560001c27ca92d5d9990c41580000c1c08060204ea4bc48575421485622a9aad26244111a744207a9c5c94bac29ba4271a3e6e5ce4b5d4ce45cf727cc5,
  0x3fc290654b87cc5460913451d6fcb41200000c1c0a01eac2719b91d244936748a00003071213669aad1101585518d520a01eac2719b91d244936745600003072b43aa9a445108369d12450a6d2f214fa,
  0x3b50716c460929b018d93e9004a08106c76488ea39943066b58791d2d860000491580018860364490001c00c20120d91888316ea03a850835214be9ba74721255aa7c5698ce6154635488a37c0c33269,
  0x12020478d9204ea3bc571ccf254aa40982839a033143855943260973499a3dc0007003ad02f098343b50711824019004a0628a12239943ad51d5ecb73bc00a59321880007003ad048080720bc260d152,
  0x1c0e03980d203b400072b4238ed0e02441d6070c069f9009f6287494320c00072b41208e080603e8600001c00c60120f720c5ba80553c9522281d05ab00e2719b91d2d8aa4329b1800000c1c182b4,
  0x43110000bc3dc000700315848082b4238fa18067144633a97620c2607571ac0579c4f29b8ed3dc972e510660422d90c1800026097669100001cad16055a7e3167d44cf73dc00071c3019d2401438a0f7,
  0x448004110700003071074129a4100000c4611c8e81e9aa6d04440000700318056120200982a075713eab01d4721cd6f4d536156719b9105589f31598244b66690d108074390d0000325cb944198108b6,
  0x399008a1320001c3dd0d12110158205d907a6e9ca74fa182a5a7943205564484130d936a08c4680007003558aba78173594b6844244800a6c601589825cb92ccda449c810479204d9204001d4721cd36,
  0x2ac000705612020435103e9072ac810548100003071434f41505400404150540000c1c468f743448440560817641e9b3e860558ab4c8414493d0696924ce16854b108ab0001c64da8231690001c31407,
  0x28d6b5a8363354b3c8c302527458a92f9af0d800070033dc56080ea204480e1f6a74343b67a0e42ea7e0751c851805b8fc301346e28cc62ac9f341a5170a3000033dc56080ea204480d0390e1a968c94,
  0xda680a0c50290045a282fa036bcc31200000c2012056180f73a8810e0390d0160ba073b69f0d82a0a0759a40902d160d80007056080fa5c4cd1d4734d8750001c3dc56080ea204480d0ed0e5200e1f6,
  0x80d1ba7a285d4ec280525cec9a3e90120000701607ab0564280ac85ad060af075334335d4f24dac90b4591cc7c58d62100810001c058280782b216bc52c335cec9a3e901d400a7811a94600001c0582b,
  0xb4684648aa7881094330b4000581eac1590a02b21436120264bc810943f1d433ad17522ac90b46918ca0576844d478a74583a02d0006e1f14c9c04028000072bc2040007003058280782b2143612081,
  0x24cd62a666108ab0001c674a90002d265f612036180812143390e682d4c5ac159a76a5ad0681c0741d4780bcd60d035804a3000030bc2f000035dc7800003474750001c9e84800016214360ac1eac159,
  0x523908c240760642843004028f8fc854800423a004009a0851b87c28e70100ab0001cb1ca3000360b49918081214339a2b47d848422b090d59314b528cab1d46918ca04d8a00002d7da9d266a505891,
  0x420c530c23245b83a059004ab00800071af3a00000e5208c0000c1004000a662104000280360b49918081214339a2b47da9d4206918caba10018fd36200c530e703b8390080003a99a5e6a04c0fa5a6c,
  0xda6820433008681fc108fc7c9c04010c2300800070e408c00280360b49918081214337da9da96b44200208c7d2ac02000018582305c230001c52823000020b499a68102803618081214339a1f6a7448,
  0xa969f182b4a68851a070aa410280c3168598fe175704e05ce428000072ba390000723b30c00214701a2a5ad29a058331fe3f3ac7ca6ca02244308ca00001ca0ca00002d7da9d266a5182b4a690805885,
  0x174a3180000b04aa7c85570173ba3d174e43b800072ca3b8000082d0d8a00b1f6a7499a969f182b4a6848214c31f4698fe170404e1615c05e163158d6e05d2f8e44cc773b000072cd390000b1f6a7499,
  0xb23d9a4170300b4082d000362142d421f62669da969f0084a0b03c280ec0cc601f4731b87c8f63628c19224f7a6c0200014844f700085264332802c129f6a76a5182b4a6a628fe17200ee160105ac69,
  0x5cd60fcfa10ccc37cfc0029f9a4360b44a8f4d63de9c3eac232c313302ba2cf700003330cc000364e0e531cec6eca73e8000da13030eca2c2b0c48422d383dc0000c310c40000d0f3b000a7e682244a,
  0x59843434000d938394fc3e8ec87ca7b310a0009124ca93f0001f4360b46ea7c0253269090f73f23d0e81599d074e0fa31c9124db16ece855cf7002c1330eca2c862101e409070001c4dd02000369c29e,
  0x3a0000da133f0ec009060ea66316cc270e8304be45c9c0029b0d906552b8b25b407a903068f45d735d5060029fa78020d87d1b82d3dc2c11a70100440fc1742ac233107a2d1743575a4173a3cf700270,
  0xdf8200c43c00b04d9330eca2c8621c844290229ec97105821c000719f428001f04ca6c730e024412b0099595c4cd16921418000da13a6e9e0082c11a7010044adc17270cc41e8b45d0d5d6905ce8f,
  0x7c1ccf71329ba7e9e0083684ce84188743d164103a4691b5b6cc0dd1d3f03e3b0c62950a3a000072cb47400a662546c003669f168589a63d02c178511a000d90d81eb2428ac0583f1594847518d16,
  0x3b0db000d336cec6cc3b36c0000df84580000d403dc001f07300836a7a9f3dd5a1329b3a2680b44a0b05a419218350f18c2b5b0104111b0de9a2d8040f916030d045d200f0e800003941200000391916,
  0x46d0a4088c32db82300034caf6d91b0000378d060001409022504be000e81f036554631cc023655a1312141a9b1685812cf74d04a0ac0b4122f2f804458fb0663c0dcdb250fc770d32500036db6b083b,
  0x2bd206c098408003b0312108b4e116000f72449340a2f480a9428432dd274580c4080000d2749c0004dfa49c0034caf46db0160b33f52000093244362d906230583f69b2e4893d4c510db13f0af40800,
  0xd82c11a689c213100443f2b73b0ce27017068e827000a64f83a000008e82502c1184b250003a07c0d95518c73008941f46e530242f8f71282b408f20356da6cb910c89315b1b08fc4589400102458d3,
  0xa7d025694e0611a4c83a25000071444c800a7eb4a6c020d87d1b94c9a4243e0df079040ea3d359162bc8d6d09f40800072c43e000a6acf0f5065681e1f46e530e8000030f43d0029d044f9a6a9ca6c02,
  0x18d020029da78f9ad29aa729ba7c9400836409324110c0602b0790057c0917536228632280000d0c43000a6c380e89c574631a45d3f40d9a45802d334080000e2727000008731f0940469da70f9270e8,
  0x46800478020d8fd1b55cb2417410380ea384080025002228d940880228003669da78f9ad29ca6e9f53902160714d13602c093fd00061020029da78f9ad29aa729ba7cd95694e160184c8ff0e00b27133,
  0x3090a278a566ecc09c3c424270008aa7c9400836200763663f409c3019004687b1b558880190913340800a7e9e00836570174693274933092b09f5599c5869b8ea5206946800a123812933000380ea38,
  0x4dc0000824ac1599c66e0e03661a7d749c34110c0a0263f1125511a0000366112002b0566719ba9fa79320d817358da57075198ea5a11235800a7e9e0da62a10cc4ceb4128d60f974030891305d394ec,
  0x9c66e128ea19869241671308a22800072bd22800250020da9ea7c8a408270e0244cab05667148e6e3591a128ea99a3c4dce01d4933f10a10d0c8229b6f08909c00070e038000ac15918c661a55c4d1eb,
  0x2bd1a6c0982cd20035340005d1784c468004089e428b7308ec4500066d122dd02000020d838092b0566719b88a0558646a7d749c341090098053597b2dd5444815000661a534358000711424000ac159,
  0xd91fa9415a104a5f83c5d0f70ad33989349a62f01137a6d1b4e8584840d17534000d93f45d4e800a943657012378f94e91b384432a51b000034e93a0029c4681240e28400070285f225370000c450d3,
  0x25e9b0313a9a45846c0d0003649d1a10c9125c9e27db1b083b2a4b125c002e4912611234caf6c09100120668b900036484f21740da6c08018b949c6c40043316284ddb137ac20ec1f03400071fe4dc00,
  0x5e4970009409c0d0469d3e69aad2cf0550018c094d80d00003980150002725036a951f18c1598a844ccf70ac0d198695711b3641a2004ca6c0c3fc0d0003647ea5056841297e0f1743dc2b4ce624d00d,
  0x3d46e10dfd524125441e518325601a8061e1283a2f0681e0320004ca729d988541b87e1fd251040d16c172244b12a5662aae39432000020d8940342c118974be8418e9d3e6b40c935100809c00d00003,
  0x2500000d221e800a6c4ca689bac159238a20c9008a0250e02170c7f155243a96048c459f9d29f445000034f4450029ba729da6807018450147a989051f0f50c840111170c800a6e9ca76621fa8b70c4c,
  0x28a3f4784cac1590c9008a0250e02170c201a4dc2247aa7d230f932748199f49427878ad67f1d6802dd83278001a6b05647a0804a0adbd26075164ae2780000d52260001321e1c0741e02f1282b0f109,
  0x4c9d20667d250b12e4c51447aad4755ecb7114005827e31400070e62e400ac159128ea1a0701e97d6f4b10004c878bc1a0942500026eb05648e40228084620f874048ea0fc9f00045a6e9ca769a26c8e,
  0x4c9d29f49e1282b379bd5c18b2cce60004a0ad099983c1d02f37800a689bac1591e8250e08e2e478ad67f1d6802dd8327800a689bac1590c9008a0250e08e0869ba71c3130f51151e10c9e27c0540c12,
  0xa68250e09b238c50845147ab0564de3bc9e1d0573c89e0011e26eb05648e402280846227c741097627c001143240228a6821200d94789bac15923a9b288250e29ca75c3080691ec7a47d5ca7d2305c3e,
  0x478430ac9f3f1143b03c2e1097427b2c40049aae27c0000d42278000c9008a29a09421a6e9ca75c32389b0e2b02895911476200d98fce627c0540c124c9d20667d314511e89e2c4b9ad4755ecb711400,
  0x5c21128ea574bc1fc681c0532251e1e8de3942b1d49f2d8ef0005114c9e3980012cea2f068554dc0029b3d44c1143240228a6821a729d0807e1a4dc22662a109ea7ccc1285d13c3e3940540c174cc7f,
  0x18c276ddba6e4a109c003bc3240228a68b92c69b13045a729d3729f0f80540c170847f1561e09d233ca4c6e9b92dca7415070000369105002c241cf2000b1a6c4c1169ca74dca7c3240228a683e01503,
  0x782739c9e878941b8bc0e95899c9f1d4fc39c0041d1e078b1a6c4c1169ca74dc3c8ef0c9008a29a2e69f0f825084272786e560e72f07899c3a1d49f2d8e70003240228a68255d8e70e8b75f4e700067,
  0xa7cf20f8e56e9b92dca73b1070029d12cf71282b27d8a394ef000b1a6c4c1143240228a6821a729d370e639d2339c001143240228a68213990747a9b3d4433bcb92c44ca729d3729f0f80540c17094f2,
  0x2c4001143240228a68250869ba729d130f52c4e7564491744fac08941c7f1a0744795518843078f2394fa27c4a0e878188003e8fc3e80039c49a6c89566b01304f174b11143240228a6821a729d034ef,
  0x34d07000620c9008a29a08480364761f045a6e9ca74b11268412959ac11e0784f17662a7ccc0f958066381d0e734cb36c1070009f4e1162dce700262084e62795d19c4a0344ba7ccc0f9b76e8d330a4b,
  0x1f29ba729d0815c200d91a51f05c45a104a8e074a7c3e2784f4782b9887627d140f1092d83136cd12d8001883240228a6821200d9478761f045a6e9ca74b15644913eb0a101e1290754c670349f629b7,
  0xc0fa0e81e014e2ab9172e1b22e000035b96e8a129ca46a8b60005339a8415856000450c9008a29a0869ba729d1887c1d880988d941c201a49e47c5d13ccc2d8d32cdb01880041c621ec3240228a6821,
  0x2e07c2e0001882c1169ba729d12e9f0c9008a29a085233c8b81f07620262a10302f0366e9b7308d392cdb000620b045a6e9ca744b3ca9f0c9008a29a2e4250844c3d440110b62f07f1a0701d0783951e,
  0x15800a68ea0352f12cb9a7cf20f9b96e8a72dcc74145600055398d913c4500011a74f904400a6a9ba729d0c9008a021114620b0562e0201fa840c8001882c1143240228a6821a6e9ca74db56449ac284,
  0x6e5ba29cc62dcc7468ec23462000321587c1d8803f51e3646d575721085600056158001592312cdc3a8d91fc5600032a68562f07f19c74478d9279551e81e1ba9f265043c5580e8e73488d6c88f2ddcf,
  0x1885e1580017c5e1780015959ac0490ca9a1887f19c74478d95541e1769f3c899410f15603a39c8d3488f6c9cf2dc62000561240d1884b3dd551282b18c9f34caf6dc6200159ac049a6a9ea7cf20b43e,
  0x45a68111582c12d233c92f2e4321fc0d6e5ba284a7291b718c71188290049816c130001403e9604c0ea5c011f0638f83710c444560609022801770306e870010005f07cb5188000711817c000c856,
  0x4c7c1d880a10fd478d92086d1097204c001169a044560b04b48cf2a7d2f3e4252e43204d1e3643007805411030e817574731b95b3f4222f001394faab98f724d004c001140d6e63c6e8a129c406b022,
  0x86284029e4c5390dc0a089090f037000033f8220029a04432114560b12f12cb9094f9a7c135644917ab0a12703c873100442d87f478d90c15b0785d410e53e83aab98f6d4d004c001169a044560b032,
  0x43e4d0783a4108d0007f19cd92787d20800a68110c8130869e8a12f3dd001282c0acb01a904514051245e55437160653645d3012e02a661584f99c9f04c001a849384da159d631c560001c954560004a,
  0x4cc7e2d0c6498b6000130829a044324bc4b2e6840969f1f90f84c1e4109f0e88f000132088d1f080278d91a48d0004504c0d2344a5d24d1f8af2d1b92340004c20a68110c92f12cb9a1025a7d231fa13,
  0x1747d06e9f26504302620f83a030f52244399c9f3f0ec0c4c22210a744a806c0023559ac0321784504c20a68110348f128b63dd550786427cd32bdb723c0023c4a04c20a6811a7a9f3c83e6e40540c17,
  0xa10251f87c1f45a84e7036521100441fc63adc0d05c88566b03c9b92343a38a663040445c1b00104ae01e234000c923934980e81eae0880004504c20a68110c88d5645eac08f1fc671d11e3653a5541e,
  0xab45e1315a2346b4ba1327cfc244ec2e8040001ba6821a78113dd2f0ad4504c5a220691910b164200c9040dc055702c12933068ff46c9f34caf6dc8d000038c088000130829a044321141b0b12f12cb9,
  0x2397b48c323a80d04c394109006c262dd0231d6308873259cc06c0000da2088000711306c0000c2e04c00a68110c8130801b0869e8a12f3dd001282c0ad045145a1666222037190690110b4243c08843,
  0x19090358050b8000129a26eb05648e0443206c5114c551eaa454d1e0969f0e03e4c9040142b0a022ad57b1d4b706c000711c088000129a26eb05641148c1b2f0675551f1f01b00004a689bac1599c66e,
  0x1eaa454d1e36425a7c380f932410050ac260a02240eb51e0cd1d5021c0d5350fc2a5de274050001b08004a689bac1590467148e6e0b84a0dc7f19cd947c7d0f0000364d0dc0008004a688e0c81346439,
  0x478d9108056e47c1d8b103c0029ca407c050003201005098344100400005a6821a78042389bac1591a82e8a0323b40f4102b0140000c0f03c0003d3e03c000129a26eb05648e0443206c200f05114c55,
  0x29ca432a8b6b44206c00a729d3c845035ba5d80fad262a2c7c109b90140f0029ca74f25d8ea4bc450943a03c800884c06e841e06e03c000129ca744535c5b06caa088003c82706c001140d6e9763a92f,
  0xd4a7290ca431ad1080f000f21140d6ea9f9a40f088c61f1b903c00a7e691169b70e9ca741bac2719b97b0887c5444c06c0098a4b3082200004a6e9ca75761140d3a8f26e80f34db718c711d9296e406,
  0x9b97b06e9f9a576034221cc7c5c435431601086e014d96e6c121c7516c634841b0001ba7d763a92f03e9da710f0780e4103a03c000700e038000393b038000101b5d845034ea3c9ba03cd36dc76335b9,
  0x3d69b06c00010ea1140f0544b06c63a7411ad2cf4000a4d8731f0e803c0000c1b06c00051fb06c001140da7e6903eb09c66e06e9d0469cad0f8089b91f0762013503c00b04ce3b0220000403eb011671,
  0xfc170c83c364fd1b82e0005b161660f000a6cf587840021170c800a7c0f1140d3a9ba06c7c1d880989b74b430308d44142e00045035b9284a46dc713341b2d0ca3d45f1101b000450dc050d42911104,
  0x797559173a428f03c0006c1b0002e046b406c7c1d8804d41b0002ea769c1140d06caf2d1b906c000b80f1140d3a9ce0881b06c0003cea4bc450342eb0ac1330f2738371d4ec98a8b18c8429c7c109c5,
  0xf20845034d32bdb96dcb418c7e2781b0000f03c000100f1fc671d11e364cf4a09e0bc70a7c7c3ad5856e9b0180706019252010d40f00004114ea4bc0f06c3d0544b04c63a74111004441ab445c3f,
  0x6c0003c820802e1f2845d04a0b800a780f208450342006c370b84a9c2841107d1683f835be344cb07ca96e4a50b800a7e9e03c821140d0803712a841f87d1690f21e0d6f8426e43f014d14281f2942e,
  0x34441b000041140f0808206c3d0546419869b25214185aa76845d04a03c0006c1b0002e046b406c7c1d8804d41b0002e046b4a78dfa769c03c821140d0801b0dc22128426e670474c4100a945cbf,
  0x2d189714d10a40003c351a829739be3448b07c3c0001c5a835000043a80f20436086b406c6a0c8d32bdb76e9b91c8b429ca43d46211032000ea03c810d821ad0df0b9ce936bb109b9014320001c9902e,
  0xad0df0b9ce936bb1083f07c8b275be0f0570f000936490f04496a583c03c002989a8c8110009264d9765c3c03c000ec07cd507c00010ea03c810d821ad01b1a8df0c84d150351414d0a41e2c83f0f0b5,
  0x3406238cc9794f63cdf27ccac06c0095e583a4620018522d976504014000a7821ad0df1083f111056b4d5110000118522ca61104013596a6c3a41044000033d04d001086483a110003aa9e03c810d821,
  0xf000071500a400a780f086b437c1b0805a204350ac1b00004a780f086b437e9f1a8ea2041b0d8291bcd7560d90c0540f26e34caf2d4d29c5b76eab01c81e56c1911050415ac24895101ad1353c31997,
  0x683253c4e148d90c80003e9e086b437c1b2f0811282c0ac6a0d45a16662576ada756e06c00a780f086b437e9f06e624fd74a744a108810a43f080170f03253c4e148d906c00080d71b535560720615b]

set_option maxRecDepth 100000 in
private def cert2 : List Nat := [
  0x192a50f15c7a0d6085755ce8ea4aaba4c402300f00101374400001c5943c0000406c150f40f0c82019869ab4295b0425d0320000406c150f40f1a8ea4bc4b04c21a7443ab440ad29c0fd17a6c0b3eea8,
  0x100f566b01241b0f41e41a9da958112c210b2282c100030064686c3ec5e0284c8784f158ef0a400a7a9f204c30b01b0000f03c000100f06c3d054322f068194d9ab42904c420a02c418351aa9d1684e,
  0xa4000100f566b0124290203d0541e1986941832365f7a74614cc4c06a9b3ec080002903d59ac049a7a9f08481ad04a37c1e0c93f8b66219009a74d64029c02c08060ff020000107d16921040640c800,
  0x4015a0686b8292e028080000803c29566b01269ea7c21206b41282c37c1e0c93f9886419a9d3595ea7017a6c0b828ff024184000b00004566b01241b0f41507868418853669d2f861a95810b04c2c00c,
  0x6e405328a417c1a00004020450340f124d36dc631d9b92d11a4b0e50480003d59ac2c23c82202c000100f566b0124080a40b0f415078661a5060c885365f7a74be18412a95811282c13021a6c0c8a0fb,
  0x284a76dce218c4a0e8011e29b468010000b048081140d6e80f566b00781aab84a0680003d59ac01e02c081140d6e8490689718db74b4d3352540c48b068000200f124731f270068430680002045035ba,
  0x5603056e9b01807060191353f804431f04a0fd2c394bd07db16ec9a00400010081140f566b0034010f41e41a9d12c4a0b09f6281200400020450340f566b01269e02dba0481a4781637c80ad1b904405,
  0x2ed5c164070000401416a6cc1430e20e8070000f566b0078051282c27c050000f566b0078010c80812497198695fcd910c809c005000040204503d59ac0490047f19c74478d933d280785da7a9f02ceb,
  0x1cd00140000da301c0000d91014000100f020010147f19c74365281747d3ac9c018010000402045034070f4052bc1201400010081140d0040f1269e02c120151e37c80ad1b9044074687e131331a417,
  0x7d869a752a0412b164ee18477935b734c08000010103809104ac29b5644d0d6ad16407000040069e0869f06cc3124361182a11d10215f60d44d0d04815c5b0bd470c0526e8c601495171a93400500005,
  0xac29d26ea503800004470e46a02d59176b02142402c000717c02c000129e086b4014202042b0c807214021a4084a810138020000112ab4a7808b08489340e56424ac008000040043212820a7a4109085,
  0x70ad03c0001001008160e10c70c3da7e9e11932748249f69b478d8014690808112ab0566719fa6e5f64d0b8930380000802000040081503820190661a50bb248501c02000040040202c133a82b56506,
  0x85cf52a80b138050001c6800b00005008bc0ac0728007000022f01b0a40b1a8130b0050000200800004040091e0583d0e0460929e0150cac0210829b566b42069c1f8d812a9d85c0e03c7b4c15e00800,
  0x36940700001a7e9e0e04609132410c570e7d7480500004008bc0143d054071941302c43008000718002c0000404014022f29e08481ad04a0b007478161e4380915e432b0a6d59a707e3629d4c069,
  0xa7883014997da9d120079a40b5d9b9108f80fc0905c0700002010410240e8fc8016c272a80900004008731f12909c0e000021f0808fc0b00001008057d899120366e84911d100d0cd4b5b7350a101c07,
  0x723403c00072c503800072ce02400010020069fa78490d80714453154d90c12a0ceaf0948e26cb90e132ad57b730c201c00004020d84901c1e0a826ac1639c47315e6e6f97b7308b01c00004361269f,
  0xad57b1d4c724989014000080101e68a7c0d0141e0a826ac26958d599c5dd1ce6eb057b7311231c8629c96584090e4050001c69c09000020066820c0521499421f62ae9d1200b9c0470240e03c5d01400,
  0x151e058550e04609132430c570e7d748050000501400008010142c3a82b56449ac02426c85181f60cc5d1f29d0b4a301400010020069fa78079a00514453154d90c12a0cc4fabc252389b5d83810932,
  0x9ab0581631cc0956671b266e1b57b7308b29dbe6e4580ed3501c00008040040501c2604c47054510f41e58c73ac00d1267115e6e6f97b7308b0240000801010151450620e9d604070000200404a7a9f,
  0x5e80e0000101e9fa7838091324118670e7d74809000011182a238477dab49c29d02c07000050140000404008050f415144071282c0ad684189ba76a501400010010080505451034630f41311c3901c1e,
  0x47816028800e13243019a6e1e00c0000d0e00c00004020100909805080070341eb26b01ec66566710bccd9b8731d4e0351b702c0000405080079a03202485265f61a6b4a740b038e40e45d1e00900003,
  0x355842a49d01c0001075080101345910c07928d501c000523701c00004020340312807076b090559b083700c000080100c4a0369e014083e49b62a4101c00008010129fa78050826801c090980bb1803,
  0x44252389b0e03e4c80c01c4a0ac10410595701737ab334cb32b98362c89248c276c03000040040200c553643323a9fa783e14c514a80c094384c89b13eaf4780508268ad47535007098283343f3f1de,
  0x14eb0200000c0219c090000700c7002000014d901c0000c021fc0500004004020142000c3d05463144661a6c9214d90c838118242008a43403000010100201420a7a9f00c5114c55478d94a83313eaf,
  0x240e020044b00f000032f00e0000c01801020a20340002c0111c0c0000a020f502c000229b02000018021f00a00006010050252a018000200a018060000a01409011280280000c021d00a0000802404,
  0x340200424004000300f040040080301c05038230080002c0510c05000054780500006008530080002808024042a804000050240433c100000a]

private def cert : List Nat := cert0 ++ cert1 ++ cert2

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2.refute 10 10 1023 63 1365 66 0xfc00001fd20000000000000ddd2000005d4800001b52000006d6c00000000ff8a00000000000000000000004022009b424000119ff83f6e3680631a000000422298022805e00fff5003c4002200fff70009e0062000000000000000000000000000000830000440009db00008288842000afcfdffff77fffed47d7fff7ffffa906d5ff8177fe00000000000000e0defc00e10000e0defc00a10000ef9ffe00ff8000cf1f7e00bf8000702ca2006080000000000000000000000000000000000001ee4040008500000000860861070028a14ae98619f000000000000000800000000000012e06ce0f2986201e0000000000000000000300000080efbfdbff62b6d1fffffffff7fffffffdffff80ffff000121c38c105d048301c6020050 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2.cert (by decide +kernel) a hF hC
