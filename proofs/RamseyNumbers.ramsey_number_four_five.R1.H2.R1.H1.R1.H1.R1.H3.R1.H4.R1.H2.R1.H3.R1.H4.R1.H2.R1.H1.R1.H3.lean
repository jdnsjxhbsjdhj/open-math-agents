import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1

/-! Step H3: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3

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
  0x9f1ee0b42e354e12ae46004022e971130f63fc4a6f1f42410035a01708e539400984ab918ab0026b9b66f9c6729d26c9da779f0009ae6d9be719c9709b0009ee7a9ae6c9ac009ee7a9ae6b0027898661,
  0x354bf2ba01708c09fc00918019f8009ae7a9ee6d9f26f9c42d9c9717b84c1204a91801009449c8009ae7b9b66f9c6727b97192c049f44c1204a4794401dee0024b00e7d0026b9ee619ea783cc812026d,
  0x546290a0324c126002619e27a9ee799c8df34c2a0a44c3d8ff1204a6f1414027e4de7f9565a97e6096d4016c595f1880e4385ed2648c4e0865c7da5d08a5e90d4f1a86c5304e0027a9ee619e100240e1,
  0x2799ee7a7d6720a64696a6091d3796d4092044136497d24a085260886c53e5e9765c48d240cc4d0027997e551ac6c5306c0025f91926561561b1260027a9e65f96a559182a1b86a5314d5506c1d071,
  0x48d7d0cd230027a9ec297d125110335f4521513c50855494009867b9e0072f8af025f46f0f53f8bf70a01405240027a9867b9e04e7d4e13567237cd30a84d01cbe2bc09505bc12cf53f8bf70a014044d,
  0x94a4894e544942153d559786692952925234998c508330e57d5f0521593c134007d453151395f424098384d1260027a9867b9e0497d42a3d4fe7090148d4214d3909026805230027b9e8559753c97052,
  0x135f348848124f43f5f54901b0865f9806c96d2153e5c97a5d508545f5430cc224ca435204117e02804740915106c00986789ea799ee7237cd30a829354e1139f513449492469565a97e60946471b25b,
  0x34ce4360d738dbc1580001407488520027b984f52b9f4138009ec4c1204a6044d0027a986789ecdf34c2a0a4f38fc812002d0b81b940057d44c3d8ff129bc7d27f10400986789ea7b9e67237cd30a829,
  0x2004e1484a7d4d738dbc24100158ad361f3128009867b9e0f43f5c2360009e0662f1c22b400984ad940660027b9e10130201158009ea7b0ac2e0c27c0a8567d44c1204a6044a002619ea780b82b9f0df,
  0x25001852002619ea799ecf38fce50a42a1044d12a469425a9806c7cd2296d2112677972769d04e4e02153d3e97a5d5085317d3951c24128009ae6e9c04e002619ea7b9e0e51042a0a44d37cd33cc81,
  0x1227748a769f8089d0221393806c009e84a14a460882d0b8417b822002619ea799ee5a96cf38fc6c9804a14a7c7cd210a65c488220854f97a5d50943150220027b9867a128523ce3f204800b42e06c1b,
  0xa5374e84611c4f7e1814ec25156424f57f1cc710c950530269652896257128009ec44115811100008a649966699e689a66a6e041002619e02298c22002619e262088009867a9ecf31285206e7c7cc29,
  0x34cab9f05306c009e82d0b91e14c009ea6106c4e0b8d59c84134c4e000229867b9ea7806e7c0a42a34cdf135221066599a7e208f499df3111b9118e31280801d3d138009e67b9ea5595a5f92e469002a,
  0x80252a204009ce75200009867a9e27b06ce03502c0ac66940bc014521047e34cf22adbf7c45338846135381b0009e27a38056002619e8d4150009e82b1380006c1b002619e81b138669400514841,
  0x9ea789ec6c06ce03502c0ae6d200ab91801008ba1052a208f40bdb97e0ff11d775044b200009ae7b9b46c06def120499dc80200009ae7a9b66f9c42b0b1777c42f9f4804e081955190d51a094214a880,
  0x9926599a67104838c232444d80027b9e27a984800c86c34c1b35041208e037db938cf40b0291104d128814dc462f82b7fc084ac2690a401cc474ec4f5f8350f2102b4009e82a0a4010092a204009ae61,
  0x1717e8bc35464009e82a0a4340c8376659c1e4340027b11c6113db13cc00689a4140e50027808a613604120a649966699db923c8e244838e63c2749b29511455e225897719ba21dcc74c8a3900098422,
  0x170b65fdbb3b0967ac6b002789ee619e82a0a4441280800d220ad2a2c4814dc472fc4b900711cce51b8754446a8f1123cda50d12b09c284657f46983145b015d8c0cd968443c464000d43664d1a00055,
  0x144270a1a36c05c15d7f6303365a110f10d002619e27a9ec4b0a829110ff38c4a204be4f40800d220ad3711d2a2fe42900711cc9137cd34650d44c7a1f06b6f59c8ad1a0dc754452b3cc284ed8355e13,
  0x44c9c44c0008a789ee7a984d3104f43542a0a444208df9966699db93fce31984a0212a2c4bf2fa42244838f118769cf225130027b9e82a0a4441280800d220ac814dc474a84b900711cd1a3cc3460d2b,
  0xa829110ff38c4a204be4f4084a8b19088e246401d46a43513295157889625dc66e887731cf2291874c6b000229e27b9ea6134c413d0d50a8291108237e6599a676e4ff38c66128084a8b12fc9120e3c,
  0x9e27a9867b12cd3104f43542a0a444208df9966699db93fce31984a204be4f40800d220ad3711e42900711ae2b3946f1ac009ec229e27a984d31048237e6599a676e4663d0d520c6b3d48f8d49b2744b,
  0x208df9966699db93fce31984a204be4f40800d2290a401c434469373cd83144476c0555fcec8912b4a8280acbf3d47323c8e20e3543d075b60a0f1960cd8c6790b701cd72d03450db799bb3182800022,
  0x6ec2800096261eb250009e0229ee7a9844121cd5198f49007120a6599a676e49120c8b221ba25dc57adea36c9a25193710d922c00751da36c8b671d94588b000229e27a9867b12cd3104f43542a0a444,
  0x19c294e84f8b1b40d4361952e66833348009ee7a0ac4b0d8378b12b18427800c60027a0ad9b67837268009e27a9ee613d4d335041208e037db920c290b06e1a8d81d4e42789c3b06b440d20a11122c94,
  0x2fcf590a401c47323c9120e2b1a46f440678e49d26d0f268333b4c662a07674500f53b5f81e154d25fdb4431c57b0dc6e8ea78d062da00414b60023c8e4a5718b66f4c37a0b60027b9e82a11c460ae2b,
  0x27c734ee2c6d0ef0d8654318a6699d715060ccdc801ba3a9c0224de8f633414c37a0c3000229e27a9867b1ac4b34c413d0d50a8291108237e6599a676e4ff38c66128812f93d020034882b4a8b14dc47,
  0x11d7f0c8462f82b7fc084ac277e0b12fd8190a402b4282da2b6923030d12318009ee7a9e0229844120a649966699db938cff908f435466900713482a11d7f0a5813d48f2463920e322a4460ae2b19e30,
  0x9ee619e81b0b08034cd4104f4208e037db938c291106c1344a2053711d7f7e0b1118be0adff2fd8190a403193b1bc288acc6002789ee619e81b0b08034cd4104f4208e037db938c291106c1344a20537,
  0xae2b19c6920e328c09f3fd3d38e4219a401c57f0c92b09cd230c6113c508017e88c333b99e1a07945a15724d971496305e830c009ec475fd811cc71118441844f1417e0f20a1e6151a075688de00278,
  0x1344a2053711df82c4462f82b7fcbf0218190a401cc715fc324ac2609cc6184de069575b47a1e4682b5b50a0b68c0c3448c30027808a619ea7b11c290a841354f4604f520a649966699db923c918e446,
  0x7fc183d5f82c4bf022429007323c9120c320f20a9107a170ad60c28140b68ad8a8c2324489f3ba392a509459c92ccd96f5d6260878c4280027b9e27a9848034c1b35041208e037db938cf40b0291106c,
  0x628374ac27800332b46a36075390f3685100a0009e82c0ad8a0de2b6886f1c0676619e194ad0027b9e27a984c3200d306cd410482380df6e4e33d02c0a4441b04d128814dc47604555f8354e8462f82b,
  0x3d0475f8350a5813d4711a8d81d4e41ad100d1b060c51184009ee789ea610a0c3200d306cd410482380df6e4e33d02c0a4441b04d128814dc47604555f8353d5f82c4462f82b7fcbf022429007118450,
  0x1f0e58b0670d55b5f879155b4184009ee789ea61200d306cd410482380df6e4e33d02c0a4441b04d128814dc477e0b1118be0adff2fd8190a4030c555f8350a0618ae2c1bc280027b9867a0b0d335041,
  0x208e037db938cf40b0291106c1344a20537118be0adff90a401cc2609d5e1ac009ee789ea61200d306cd410482380df6e4e33d02c0a4441b04d128814ed3711df807c28118be0adff0218190a401c62b,
  0x9ea610a08034c1b35041208e037db938cf40b0291106c1344a20537118be0adff02047605f890a401cc714ec1f184751ad2b0c8375fc554e97e0615e07a084c43d154009ee789ea610a08034c1b35041,
  0x2789e8e11ac009867a354610027a0b455002619ea789ec6c06ce03502c0ac800a4d337c4d104823d1b91124038c4a204be4de42118471cdff020281544f1413a628180dd5c54d2b1a06b0a0009ee78,
  0x2ac801586b6fc6c2d8bf7c4164e84f4ed780843546c160027b120bf0027b9e0fe130484de4b010bd510b60027a9867b0a0d506cd4104ab3c86c118494dcb3002619ecf22c4009867a34cad002611f880,
  0x5695e968721cc745759f024397f1fd11c4c179a8378009e82c348009e27a388c6002789ecfe30c009ea619ec283541b350412acf234c2d1b02b11c4c4dd7712421000b306c4e0a061150412c4ad15577,
  0x385bf388fe7fa412acf234e3e1942d1b02c0ac721cc7467c397f4641885c7f1b35ddb21f44815e0b4e80995472002789ea619ec283541b350411f8e0385bf388fe904ab3c8d38f8681942d0b02b09827,
  0x3541b350412acf234e3e1a0651b0090965a982515454e9487719e531f537094009ae7a9ec460ba6d0b577121f111dee0b13b13c504ea1f5d4180d438481990f07d002789ea619ec283541b350411f8e0,
  0x2789ee7a984283541b3504134cf22ac2d7c07e380e16fc6c2d8463f8e20b1fc9063e1a0650ae2b1d87d07c77394009ae7a9ec471182e0b66d13c506c5b05d4601c4385260c07877002619e67a9ec28,
  0x3007a8481f079495286017185618ed441188da3a2809f778926f884365d2094009e27a986552c0283541b350411f8e0385bf2407f8f237340f03a9c7744e8365be3b400984411f9bf36dbe248e87a0ea,
  0x904ab3c8d38f8681c95e0944719214094009e67a9ee619e0720a0d506cd41047e380e16fce23f9fe952412349023cab3c8d38f82d1b02c0adfc095f03d8482d846145750d8385e04f3953a1a65582cb0,
  0x3f8de09037514515d424002789ea619ec210a0d506cd41047e380e16fcfe3882c7f0ab3c8d30b46c0ac25060247c11b120b60d53a1197813c24002789ea619ecde0a0d506cd41047e380e16fce23f9fe,
  0x318c3904ab2c4ad8f8655665a084d27f0091a0b3138555dcb62fdf114051165456b8271e95d1c8009e0c017000984b0094009e27b9867a2cc1b0ac28354d4104f234c2d5dcab1f8e0385bf1b0b6121f1,
  0x1e0780007206c4e0a061150412c4ad2cd750d978155772ac801586b6fc6c2d84f2fd3a7c418090c630e418f8655665a084d27f0091a0270695e5754a1ec5b6b41a000241b0281841b15041200561adbf,
  0x2cc1b1382818454104b12b4555dcbf084d26b22b1d8d40007206c4e0a061150412c4ad2cd750d978155772ac801586b6fc6c2d84f2fd3a7c418090c630e418f8655665a084d27f0091a15e5747b6b22b,
  0x6fc6c2d84f318c3904d48f8692fd3a7c4180e021349fc378e53c8f31e96307c1e5294916c60619853b510462368e8a027dde249be210d97481e0027823cf300278240f200278234e5002619ecf637800,
  0x6c4e0a061150412c4ad155772ac801586b6fc6c2d9f1084c331a3e34a41195fc0915996825170091c9750d8375e04f068783506907a0b0680006c4e0a061150412c4ad2cd750d978155772ac801586b,
  0x13d755e036090009ae7a9e67b93e4e0b82d7ba4d11a6d7c67d9300811d7712144026418f8651a02c8ac6e1a87d07c775e0350d91a87d965d4710e851165947ed456184015df2098210027993c1e000b3,
  0x8f0f0421d736dbe248e87a0570027a0b8639162e080390f1354c2210745a85c6d0022a8a463170009f64b010691b96e15c001b4718a62a18c250026b9ea7b118481302e0b5ee0b26d8ac211a9ad6b059,
  0xb930585107423c3c10875cdb6f8923a1e81b4009867a9ee780e00e1610192ce1354411f9bf2f4e23fa4143c651a27d010f72407f0b82d09457170731e86d8bc5f62c398ba441741c525300820f441d0,
  0x10493f944404e29050f194689f4f72407f0b8571b41c529fd0e43c66467441d08f0a3290f0421d765c704446a73960369c174ce7254863f08c7964570cc915c009ea789ee613dce1354411f9bf2407f,
  0x454250027d92c04835641a877002619ea789ec58124e1354411f9bf3f944404e29050f1942e1b41c529fd0e5fb17c7257e0d1a86d0006f1c1af6b85a1c8009ee619ea780e00e1624b384d51047e6fcbd,
  0x1b4009f64b0120d80c6a15c009ee6b9e27a984d5104ab0b82d7b8e03847e6fe6d2d9771253a4de4b2f4043f944404e29063e43c689f4f77c0900b07f47c0e470370e0574bc201b4251dc674416b7423c,
  0x9400589611bc770027b9ae789ea61354412ac2e0b5ee380e11f9bf9b4b65dc494de4b2f4043f944404e29063e43c659f4f77c0900b07f094350d92d0380f064571bc701b563094001bd105a5d08f115,
  0x9ae7a9867b9e0d5104ab0b82d7b8e03847e6fcfe388900b26d8f87f2d9777c0f71253792c049f4bd905441a06543d010940d4ed1f17c350d9744cc58065301dc6d8346e1a9964683a1c5fb65015101fd,
  0x964f938d5104ab0b82d7ba4d11a6d7c67d9300811d77120e03847e6fcfe510c038a418f90f194b02407f0846f441d08f115165750d8f05e19875c4f36d3a6f8d0248e87a0210027b11850165b416400,
  0x9300811d77120fe510c02c23c290a338a418f8651a02c0d8383c17875c4f1413a060d03a9866605b4454a7386d249be228b474e062dc6d002611047f8e1e97a08a31dbe818c41b4009e26b9867a9e67b,
  0x9ec210964f938d5104ab0b82d7ba4d11a6d7c67d93008380e11f9bf388fe9063e43c655dc481bd101b57514072084009ae799ee789ea61354411f87f740ab0b82d7b8e0385bf2424f93a4d11a6d7c67d,
  0x7b8e01f9bf3882c3f9fc30237240b08f26d2d846122418f8651bc67165750d8383c06d5e1172944f6613a3a81871dd13a1be36585182266c83916dfd060009ec6f120501647245459002789ae619ea79,
  0x7c04c3d8482d9fc118241c067084184484f8d2362a8a209d75140511653b515e077c1f098c58251d0e4180027a0b4370e20b8302709c00449188d84f0026b9ee619ea78384d51047f130082ac520b82d,
  0x9ee4e060009ae789ea619ecd5104ab1482e0b5ee380e11f9bf3f8e20b27d9b408060097f047131415dc49024009ae789ea619ec08354412ac520b82d7b8e03847e6fce23fa419b63e194682349023c2c,
  0x6c009e82a07c009e830078009e82e06c000241a06800984ac92c1a0000905804060000264b0580006c4e150561b028154611ac41200ad2c4ab6fcb37c5772d8160681e024189301f024009ea4d07c00,
  0x8400084210001a0602109c1f2b52a10461084009e82909c000781a060219c9f1348ab80441090615dd2a098210027a0bc260027b130240026b9b421000099f41e000180684e06c1e9f01f2b52a10466,
  0x1745f915fb108110021a86c63164009e27b404560027a0c454002782f052002619ecf7144009e27b400500027b124480027b12c2e00009058280a0009e0bb0a000084210001e06821198412b4b12adf1,
  0x4063733c903de3c1600e47c65234110fd308786c2950f459de16c92745be3e411002789ee613dc661047e940bc6fc901fdd08f0cf421d716c6c002611047e6fcb46f892311e816c009ae6d7f57604472,
  0x3c1047c355c85913e3c8dccf04471421155a59b16c4271dd14bcc42c9be044009ae7b9ea78984661047e940bc6fce22f4fe2ac0514e6d7c4496044c11938011330400f1c2418f8681651e35c8f13c7f,
  0x149bf3184d9f0350d91c0440f0420d1b86a1659364071044009ee7a9e2619ac66104ab9b63e19c701bc7e940bc381bf3f8e20b00514c2b7c4496044c11938010bd904651a1013dd1e35c9023c7f4cc0e,
  0x18009ee6b9ea50014064782f9b5f112e418f8680c45312581130464e0049b0360dc3e5cd1f609914c05f0340e18a03591671c412595fb0743d7f406000280581a0241807866104ab014ad14d1e15080,
  0x59a18048120023c8dc4c130009ea7c0ad1f0391c0dc3e649984544c002611fc31002619e8d70bc00024160a01a0601e19841200526fcc60842e904ab2c4ad8f8680451f0391c19405478548346e1a806,
  0x120501446614805104802b4b12adbf47a3e14cc6151819045619468044065cc1217c06000160780906828198412acad47c0e470054783e0345315080149bf3184d0bcf32c63e0c46f1c0676604c1a84f,
  0x124464de4b0120d1a86e14c079063e194685102d0380f0653b47d454c07717c354686215d961c43a651fb100157f4400026b9ea7b9866d354f47bc45002619ecf8048009ec4504400058280681e0842e,
  0x1bc7019c4f13133038194ed1f5a45f0d46a895950e82d0027b9ae7a0ae6d7c4491193792c5301e418f8680102c8346e1a840470361311f0356457c7115c009e82d0dc381704c0027b9ae7a0ac2c9b5f1,
  0x6fc901fe3c8dca428c8d23cea71dd73a1166fa3677884280ce2563b7849924e3d720850e8009e27b9ae7a984d5104ab0ae6d7c4491193792c5301c7e384e06fce23fa418f8651a004510af2d88f0b42c,
  0x1f8e1381bf2d8fe388570b47f1253792c5301c04511018dc903de3c8f8671c06f904651a0af0942c0d837130f047c0d0393a161080e99807115070004c01c529fd1c83917e2062c5a070009e2611047e,
  0x10000984820b4009e0ba09400060090681e01a72084480b9440445604850144457be3e1046b07053201c2470193180e03c409046f1c02d195635a63c8dd15070009e27b9ae7a984d5104ab0ae6d7c446,
  0x2945702ccb10d348596d0d8155cd271743b801464c198431c57b0b53a5ba718c83ede36f4ee411e815c009ec4b119410380f8394510c63800430016b5bc0f15c009867a3584f002782f849002789e8e3,
  0x2d546801ba321c0224b98f6333a5047a0300027b9e0229867a9ae6d7be460082c0acab104829926599a676e4ff38d7712c460054100e0d19df83e12a359002fa42900711cc8f24483442398f09d26d0f,
  0x8a7a98441198d54a8d620a649966699db923c913d1f83e2390c0e39b4ff5dd0020e322a63012c47504cd8346727d7090a401c4737be0e5ccce0340e49d6b4d03b02c373b9306600a1950c7e96d71463,
  0x7bcab104829926599a676e4ff38d7712c4691801504030b0027e0f84a8d6400be9088f244838346f1c06715e308c91227e390c0350d9274d00f3304302d6f1e5165a1c92c9c5258c1774300026b9ee78,
  0x5d193160ee874dc3c5d81c8009e82c46a4600c010092a0ac6d4d1640dcdb0352c4c00a1b4009e82c468572d0374a5930ec6d0000e03d2c15c0006841186400c0d8391100c0009ee7808a619ae7a0ae6d,
  0x104829926599a676e4ff9b4e35dd003606a0b246004024a8d62fa421c47323c8e24483258987146d1ca3526c9479d151c8009ae7b9e2619e86a0b246004024a8d60acff9b4e35dd004449426cca4a43b,
  0x46973428727186d714976e8881dd111e1d426c6d0027808a619e82c918010092a358ab104829926599a676e48f244837186d714976e888751da298a87b4780023572c9b1dc009ae7b9e0229867a0acab,
  0x38d77400be9088f900d83909c1b512462357349d225cf1b4009e0229ee619ae7a9b02c9b5ef918027e0f80052a3582b2ac4120a649966699db93fce35dd00900e43609c1a84b119412fa421c48f24483,
  0x5143718c6264e190ed300516702d365bc3d42e2e701cb3acb4791bb258010001a104619c86f0c06d6398f0d8300027808a7b9866b9ea6c0b26d7be46009f83e0014a8d60acab104829926599a676e4ff,
  0xac8f2449b43c945b1c603c5751437189936dc3b3ed30754b4008009ee7a9e022984ab104829926599a676e6462f8e33fe42900710b11a12c460054100c024a8d64002b1cc8f20e352749b43d6c03c57,
  0x4850146723481c2ac251042d185b94aa401004913e421c4730c20d1b86a3606d1d4e44689c5cc0142911008782510e32a055a83b0312764c0d0dd2c004009e2619ee7a0b11a12c46505f83e12a35900,
  0x608374700e0411f59e0f5a83546814109721c4586a93f1805d61c060001b084020046218dab00c009ec4600800004010001a060060042707cad4a84118401000280581e0681802406084480b94409011,
  0x149bf3181b0842e904ab2c4ad8f865014539f11e1520d1d806641910d43e47d1c03806000280581a0241e0601b198412acad0151e1520d200526fcc60842e904762c63e1a06514c4d9f048008011d003,
  0x45dde25492309dc6f9c828cb4375d805000078160a01a01866104ab2c4ad8f867200526fcc606c210ba411a0054785414c4d121819f002004360dd736085f00da81ec0c000160a01a0601e0246610480,
  0x14c4847854604561367c0bc3100850144014700e03c1047c590d47b1e97200e1c1605f6ad4b1758961c3f10930810148f06c45c14000090a01a104806fce53ccab2c4ad8f850145104610a8da3a27ccc,
  0x249be210b274805000160a01a19841200526fce53ccab2c4ad8f831140518f2371b10833d0f459de16dd1248f96f81c00016024180781a0a06610480149bf3181b0842e90476018ab2c4ad8f8691a005,
  0xb84800850144011985201441200ad2c4ab6fe3e478533cce5318540be7c6064113456194680186919c0c470140380f0411f164351ec7a5c803871691605f6ada6175871092f07110462368e8a027dde,
  0x17c0d19d2769c3b195980180005828068180241e06c05084480b9f7099440900209c115c4d2835ef2ac410b4256e4499087c900711cd346380f10c6919d4502d6f00c680180005809078180a01a06c21,
  0x1042d6e449908730187500d450280f4a5340ec365d1275cc5817dab1754a5241501800058280681e024180141b084480b9f709d44045ef2ac410b4256e44909026908025c4d20060d1f0060d9738398f,
  0x708c69047a2b6720d8ab47c0d0453a1600e0e0378f86834802006034bc7b1a42000dab5262f1740b000181d07b57c0a0001a0a0160241e0600506c211202e5102404402005f79002609d717bcd22ac25,
  0x76014002612bc10000180241e0682801861104ad06c059c8362ad1f034211202e510114e8801586b049c231a41140518f237421173c0ea75c0c000090781a06006184412000506c211202e510561ac12,
  0x5809078180a01a030060e461104800141b084480b9441586b049c2318ad9c8362ad1f034114e8587f4389063e1a05547810348e53cc501442083d10462368e89f3b91777895248e6771be720a336cb8,
  0xdc550918d0e40b8b40b000090681807806184412b41b016720d8ab47c0d200211202e510561ac12708c690476028118f86800c550dc246340b514020053a161ab038d21754a5241d4c00c0510a02c00,
  0x3437200211202e510561ac12708c6904760463e1a07a0280302c5f8bc6957d641c40a000180241e06806184412b41b016720d8ab47c0d200211202e510561ac12708c690476028118f86800c7a4e858,
  0x2000506c211202e510561ac12708c6904762ac112b63e1a0659c8d215424008010d8370e11f0340e4e858029aa6545c1a567664200f17917c5d5240a000090781a06006184412b41b016720d8ab47c0e,
  0x462368e8a027dde249be210d97480b0001a0780906006184412000506c211202e510561ac12708c6904ab044ad8f8681945547824008010291c03c195146300daa1d07b5840a0001a078090600618441,
  0x58090601e0a01a0281b01861104ad0167234a0d1ec80084480b9441586b049c231a412ac118f86800d4503d1c0d91f0353a16002005ab1a47a0de2f1745f524200e12f195981551e040e53cc5014510,
  0x4714503c01000160601e068280240a06c06184412b4059c8d283480084480b9441586b049c231a412ac118f8681945547810140511e87b00d4503d1c0d91f6600d4e80b8f237420f03a83a75d0f00c00,
  0x18000067e014000041600c03002612b8030000105802008009e0bd0080006c01004000241e0601a08401008480b8055101215811090061846b104802b4ab70a728f8c634a411a00a8346900daa13063,
  0x7c10000060140c1140f000061980c0000602c0b000050682801c2d184661142707cad0284d6e6421000b002789e8df028000041601c07000020a01a00c16014416fcad2c46b018527bc06002789ecfd,
  0x1b0b8200001d1581f0001003014044187e01d000060701c0026120c1c0001901c16078054f41b0001005015134190001004414054440580003c2705400018610500001811044009867b3d0110000f,
  0x270a00a0b41a6e430000060b42d0002e1382f0000f0280a0002505420044145e82e0002102c710b00003cad09c00074120480006c500980007425094009ec47094000840b1cc24000140301190021,
  0xd8378398208c638003a0027a9867b9e0443fd3d401813e0918f08f8e4a511d7a0ad377dce390a401c40e3320e4ec350d927888131756980184431ec31dc67a0fb411bd0e40056156038380003010031,
  0x99db93fce31984a2fa4223a40731cf74d14229e26e8970ec00986789ee7a0a42a60447110ff38c4a20537011f70217a0ae0d1bcbe90a401c43819c704f4ae3e08f244df34d128e49d26d0f268330e534,
  0x3c120182e0c00b0981c028270bc18078100a2398f0a52a432608631890f3b19e89da90cc3d3920049c3a08c130ee0e5a4870d90c6ed34790c70e80008a789ee7a984d3104f43542a0a444208df99666,
  0x19c699923227df83e029900712443e4e9270d60e039340dcee6085a6d916724f971496409e80f8009e8290a92a04c174a5690c8658a1b61683e0001b07c02054240942100c190c40705011030200041a,
  0x678681e51685598724d13e8d975a3321c986ec230013b0353a49c580d5808b43c034009e82a0ae0d1a5f8900711cc3e1785f4ec0d039274d0350de2f8b45a0f1b7660790f8009e27b984229e82a0ae0d,
  0xd4363bd9e89dc54d033371840e4a73c5c9728fa0180008a619ea7b9e0ff4f44b400e3908663d0d520c820f82a90073036648c8a90ae0d19c6927df83e0294a93a49c35838ce038234d0376086380033,
  0x26ca5445150ede221c966ec070000206828018010580906c0b0b82407c260482f03c190c4150400a070140440c0c00501c20078030602d09c3a8c2398f0a52a43260863188230f81305c0d5a60e1950c,
  0x37e6599a676e4ff38c6612808204be4f5002b8072709e1aa401d4049087120d11285124683415d6404d293b08b251bb034009ec229e27a984d31048237e6599a676e48f23891354663d24020e398f09d,
  0x3d2401d42a0a444208df9966699db93fce312808204be4f5000ac474dc0490871238834683415d345901305d297e50a065bb25894789150100021cdb73019000229e27b9ea6134c413d0d50a82911082,
  0x40083012308c9110100008a789ee7a9846a34c413d0d50a8291108237e6599a676e4ff38c6612808204be4f50011d372b8f89088f01c9c036352749b01118735cf22404000229e27b9ea6134c4135466,
  0x19108c1126a5ab1a0060001b050110540200c1c07c120981a03c010b81d0802409432608628e63c0180445da90180008a789ee7a984d3104f43542a0a444208df9966699db93fce31984a020812f93d,
  0xbc1807810024064a41349c354e8581f1108c232448a127da919468661ab4546376ddc609040dd3b4d00e01c000c00701c009e08e01c0002c0f050110541b0281a09c2808024094671a47c0c98218863,
  0x981200c270542c0b87c1a4670192904d3a49c5801e398f00889da90f4e4268020002e00414060100302f4a41349c3519517660080000b0041a0a02609c1c090250841b01c0a080140542e0141603011,
  0x2c7c00805008000742e0040f0681600c25090090782c0143868004014000741b08015014160440f004140601003064161824e83204d2900c0002c010141604410050180301b0081c07c200902506821,
  0x100815044140818200400018020b82c02c0f0d0020000106c6300400018250042400dab004000141d0b80103c1a010010000508475018000082f0401e0620d01400]

private def cert : List Nat := cert0

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3.refute 10 10 1023 63 353 81 0x1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077dd200000000000000000000000000000000000000000000000000000000000000000000000000000000659530000000000000000100000000400000295000000a5400000295000000a5400000295970e15900008419a900ef6674481004000832294000204000ff229528800000006f10001e59730008d9150dcf80006cdb20ec8400005428a21368700009f99bf4da40006fdf8a00480000fd2cfad2fdb0003edf9fd959ca9b8964600fe3f000772dee3ffd800000130000063868000400020000000000000000010000008000011800400000000804600007c00000a04200007f0000004000a41800000a80a400007f0000604a200003f0800001100ac18080002e0c600007f00006a4c200007f1201a430b16a0000952b400001d10008408700943f99009c3aff6e00e4eb71c70e15ff048b21c70e95ffffcbfdc70e95ff _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3.cert (by decide +kernel) a hF hC
