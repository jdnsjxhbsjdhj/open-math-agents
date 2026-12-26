import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

/-! Step H2: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2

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
  0x99ac5b440099aafb400099a7db3c00b3acfb42d1b4ad3956ce002cda369b95655002cdb2ad3002cdad2d2002cda0ad100266b26d000266acecf00266a06ce0028db369b99a66002cda6e9b002cda368d,
  0xb3653b1ac501671ab5229caae1a985b480099a9bb3681b2682b2996b440099a9ba36cda0eb5b2e84adacc95ad0002cfb42d1b4ad3b52d5b3c00b368da6e53b5400b36c6b5000b36b0b4c00b367eb4800,
  0xa12831484f5b2820ca818693d01ed40029b99a8db342994ec6b1684a0c375b836b48029b61b4466e1906e1a80a5e9430c8055b13113ed30029ba3666b3653b1ac5b492013d215b281a0ad20029ba3666,
  0x1e1a4406a0361b5341053400a6e8d99acd94ec6b16c01c875afed6b245019120616719cac90029ba36cd99ad67186371121b2ac9b2400a6e8d10c4671ad60029ba36cd99ad30dc295b84410e53b1ac5,
  0xa6e8d99acd662570a4360de8494d995ba83b1ac5b4c43aa846112a9b514d5053101e7150e721a98553400b3666a6e8d5bac9536b418ab37248f2654a5240e53400a6e8db366694ec6b156ca0832a053d,
  0x2cd99a9ba36b4acc030200e5112b528491e5c9b2800b26c9002cda369b99ac99f6af9fab094ec900266a6e8db36b2ac5475188f019bfa105695ec90003d0c512a100099a8db3681ace82ad172a0c00,
  0x99d2205c095b9150640f64c835695b1f2d700266022ca506ca0028da6e66b356facab15d256b32cbad05caced7a12d86601c40aabb06acb0981728381018072800449170bad800266019204c440b2ad7,
  0x6601c0f85f40aabab2d9605720e1ca4598014c071012572800a369bb3656666572485f661810cad900266a369bb356f5d2561fc72b32cba0ec9b1ac5acab124803018085110206c1e5c85c72aca13c40,
  0xa36cd9997495accb2e835beb2ac5ca15855b26574f684021ca0029ba36cd99ab2ac574958921fc72b32cb1585595e8401acab2400a6e8db36665bd749587f1caccb2e83b26c6b16b2ac492b5e84b6257,
  0x3ead70029bb359964485b5c00b366610eaa11aa972a120029ba3666b3574958921caccb2e8372a800482e0c67f89d7295d9823dc9126c96fec6b14fa06612676c1b09ca002661585b4e52900ec90029b,
  0x5b8761a069742db002cd998059b8119b5024800c13d21030000ac29412da00266b366fb0670b099db640099a9ba36cda0e53b1ac583ed24841618d74b4800a6e66a36cda0e56aa84684aa95d2d705c34,
  0xb3653b1ac55359895e56a0eccb2ed7b480100a6dafe6eb02d90301a0750eb4800a6e8d99acd662da410380e9056656e024058480c83edcafec003000a6e8db36576757ab6c6a14933b7000a6e8db3653,
  0x95ed210eb6ad40c83e1b480160743c0156d4151d18c0b4840b0029ba3666b3653b1ac514064481859c67286c00a6e8d99acdadab595c6494ec6b154d6600100a6dafe1b9bac0076d90300c0029ba3666,
  0x4580845c3e5d05d1b16f4e6809fc0b0029ba3666b340b5b9980cd6cad2b30ea53b1ac553657192b6032b53e91605c070216d45c4a09615616c30743cb110597ac1b080c0029b99a8db3653b1ac553598,
  0xb2e830ac1914853032da45aab0caac605420026601c085080c0029ba36cd9994d6625702c501485395a83b4acc5bacb0cc3a458070214202c00a6e8db36665359895c0b5b8330e96cad2b303256b32cb,
  0x266a369bb3656b32cba0e575be809fd391b17472ad86643e60400a369bb366602d4d6625750a56b32cba0e7e9f42b066da45804aaec10cc32ab2c2665811fc6a979309ca7150800a6e8d99acd95acc,
  0x30cc2311f330c0011063486b4002cda6e8d6225922a8370dc21a6b3002660040717c4048a83002cd999875f83cab105aad7e00266a369bb354d95e56a0eccb2d4202001606b2182b15d1cab61990f942,
  0xb36666603350ab6ad408535170943e65a571400b9fa7d0aeb31b0600040719019ad1c070ec820c8922ac7695ab4e876b1004946c349d0219c4a30c9f2b5f17c1ec278c40028d779e02789f39dee27c00,
  0x2660200745d1c0ca6100266004081d48f265497b80099acda6e8d0040801d42adab595c641400b9fa7d6602b0654d0cd9645c3e0957ea0cc41f48f6ae611cc94ad14b53089035c24dc6731000a6e8d,
  0x9a4aba4291a4a0419dc24ecc30349f4a84a27c0099801020074893703693049ab1cc94532040028599a872acad2b0a4294a8810ab0029ba3685a1a850029ba3685a1400a36cda3a8fa3800a36cda3a8e,
  0x965bf7246619d714d937a00120b80d9fcfd658101f5351265e1d94c588722256a27c0099acda3a9ba340b9fa7d95e83311990040801d42adab5190506602b0654d1b2b45c6809fd3a011050c9961f48f,
  0xb3666664010200750ab6ad6571905002e7e9f5980ac19535304800410d055c432a01969fc7d9064020c896947652d6a1c8c30028d99a9bb340b9fa7d95e83311997b8010200750ab6ad464141980649f,
  0xa36cd0040750ab6ad6571905002e7e9f5980ac19534c4665ee27d7e9ca714c0c3012b218105ac6594c43240812040fd27c00a369bb366650ab6ad54d662613100b9fa7d95e8327cc39ca7127c00a369b,
  0xa6e8d27ec3b12adab806014c31ec78755651906e1e9c630c0054d5224cc30008621c775489f0028da6e66b36d195d9802e7e0667d50850192b6ad49fb6804aaec14c2acb0a71b0e72b125e02c0099a9b,
  0xb369ba36d09980bb465727cc394e7e9f4c42348e1e1c054c09509304d44f50800b429ba3666b34641b9c622950706b1ac942002d0b369ba340bb45be6596425599700330803413c631898931000b3666,
  0x8101a074196598594c8d1906a21a4d81000a6e8db357eb6a53218871dd528100099a9ba36cdb06c2aaeac5366f9c004959d20886a5f9307480099acdb0ec4ab6aeaaec1ab2c29797e00050149d253400,
  0x140bb4657812865f89f30c9224599754641b86a4b2441308d5dd960d0c300266a369bb36c3b12adab80502ed195e709bc9f30c91754641b86a4b2441308d5dd9606e8600266a6e8db36adab80502e57,
  0xb340bb465750804aaec1ab2c231087b1964b148d2394d665d2191309c4c39c8c40028da6e66b42cd50ac1b0aabab00402e5794cc49f88d23a7d6654d748644c27130e723100099a8da6ecdb0ec4ab6ae,
  0xb426602c8694e7e9f49270091b46571b9d211a454840281000a6e8db366618c4a5345d70ec8b1d294e40374800a6e8d1b06d7214d0029ba36cd99a539fa7d19043915d500ac4482c350800a369b99ad0,
  0x3d55ad000b428db36660a414a3d3d85c620e5775e434aaaa93f0fd03ab3000441a579a3c00b42660942008a2045dd200d310380f556860029ba3666b42cd3100b21a539fa7d9c4c39c8c30029ba36cd,
  0x24886701992465750a0430c786f996188330d17730c0099acda6e8d3100b248867009195d42812539fa7d30d31666d1a1ab3ad0c3002d099acda36b45d0030f83445eb40028db36d04c5740f83445c0e,
  0x6fdbe7b862664330d17781000b429ba36cd99a4d21a539127e9f5ce002d01405214c0c31000a6e8db4266b340bb465731092219c094e7e9f4c31405213dbe4f48d1112173abfb00c30029ba36cd3100b,
  0x2dce2359624c0c95c6c00408b4486b1877959c6b15ee4dd99034330d0143fd6d0602a695ce002d099a9ba36cd30c0702dce23596032571b2d181086719c47b862664330d177a1800a6e8db359630ed1,
  0x620ff0fa0400266a6e8db36d094e7e9f5d2aceb50029ba352170046acc00a6e8db36d0998087b8926fdc11b2c84e6c7a1800b36d0a6e8d30ed195c0c1b286739bf701ee73800b4266a6e8db368630c07,
  0x30e57310010200bb45ce17d8181086706c8b1d391b1c67b88a665967103308834185896040099a9ba36cd73a5717cc302001604c401c0bb46539f8299f686665c008814a3eb56fe042288d9515e0980d,
  0x200717e834dd88034150e4ffa3c00b4266b36c6b14772188d22953812ab17eac489d410e860029ba36d099acd70e5410e804827f9c5509ca6f5fa708100099801020170f8343f1ce00266b42cda6e8d,
  0x1ec822870b1d96080340cd6d6246694814055a3061124702d6240099a8da6ecdb428e664330800b1dc8660657190c33100102007676d999c1854e933f8ff25c2d03616948aba4291a4a520026631001,
  0xcc040040801d704ec2d035550411d43c143dcfe060f700266a6e8db359930ed173ac6b140b1dc86606573100101e59a1996080335dc66a3e046258900266a6e8db36d06640b1dc872198130e5731008,
  0x302968360b35cb000266b36c8b1c084e8ab2bce3395f27acc02bc00a3a8da4291a4a93a5295780be2bcb0a59ec301eb3a264330cd814af002cd99ac3b10a4294a87fa8600067185db9480099a8db36d0,
  0xcc20b22c70213a010861dc0754c97b1ac521c01489370350d9c6a3ae6c32ae73a96bbb1290a4674a9abc75e60a4a75a9ebda4e94052958aa869dabeaa0af124b0781de318af0028d38ce5399e37c8be,
  0xb3433082c8b1c084e8042187701d5325c8d73ac6b1487006524dc0d2bd97050ff3e439b0dabb10af002d099acdb22c70213a010861dc0754c972348794965738011c0af528102bc0099acda3a9bb428d,
  0x266a6e8db34872180102007738200cd976ac140e4fe0b586950af2bc00a3666b429bb36c6b140b1dc8660657190c33100102007b4599739891806c812c8b1d3a01153235963dc662bcb0002d0a6e66,
  0x99a571b0b002c8eb44c30208659482659ee1dc8760464310072bd6e5c6800b42e09a7f6ada54ea72060049c62454e3e25c4a948be300ad7c5f07b09e27800a35e0778ea3acc57ccc0000c2394e67ccbe,
  0x2780099ad0a6e8db34b002c8eb44c30208659482659eeb1ac51dc87606573100101c9e965d80d02e06d7169443198685c1260ac32035102780099acdb1ac5604c3006d12784318d2127800a6e8db36d0,
  0x756711ec979c95397a6f9c00b00266b369ba36539fa7d702b318cbe00266b369ba36539fa7d310017b9c0508431d2392c000a6e8db3666b40c395cc40200bb448621ec6b14b07b88e5948227860a0dd8,
  0x24b02287051cc000266b369ba340600d900710303d5d55c891fdc42c00099a9ba36cd9fec7a02c89509e0029ba36d099acdb465702cc301c08004c46046427a539fa7d2c1bf2f88e249be5944a20a40,
  0x266b400800c1ab68c30028d99a9bb340bac2af95c57b448a1c1967114700a6d5726e1f09167598068c2002d0a369bb366602e571589e15ec91286e1205b4e6b0abed15be545c0290dc366661e62802,
  0x3daa930c0099a9bb36d002006640264311b088c60026600c0e03d5531400b428da6ecd9980b95c5627857b244a308c016d3902006ac2afb45967102e6402630d98248916655c08002431470386f59cc3,
  0x30d9831990330c2002d0b681933000b42660b812880290d8fa8840231800a369bb42cd998c32240b95c5627857b244a308c01b85b4e40600eb0abed123878664c557409318340483e882215ec2207aaa,
  0xac2af5c8c60b4208460e148c00029ba36cd9980800e82a04120451b4100e03c1a5565857c78025675789331800b40330de2030c0099ad0a369bb34c002e571589e15ec91286e16d3902003ac2afb44c2,
  0x95c562785b15d3901803b2448ac2afb446e128c2709c124891665c392446008c3300140897d3e0f6060c000266a6e8db36d03080b95c5615dc127ac9121c22446e924090089270c46664c01285b4e406,
  0x122b0abc5bb44c20dd770f8145f6aaaa4224e4063e1700980800cf60782e460096588d1e0c55044470c8a574c60028db42cd9989e4e4085d16f0b8120f9160e8265f4faaaaa930800b42cda6e8d9980b,
  0x22c9122b0abed1300c6335c27248a1c09951dd0aa6aa30000b40922548e590cd00266b428da6ecd3000b95c5627857b2448ac2af16ed1664c20dcc6660c600266b36d0a6e8d664c002e571589e15ec9,
  0x53cd70029bb428db36663000b95c562785b15d390200327ec9121c220d9833006ac2afb45c9228702659659167740330c87f0394f5047c111665c4090b90f31800b429ba3666b340b95c562785b15d39,
  0x1ab0abed13186e128c335ce51f55b0380f8d9070e01a07510884093180099a9ba36cdb40c602e571589e15ec91286e3005b4e40800c9f121c220c06b44d7591671fc0e56ce5002d022899591dc1fc7c,
  0x278c231800b36b23080099ab130000b42cda6e66a3657b440b15eb01585babc9eb253912003020c027d983199930c37748c202c00a6e8db36d0998c002e571589e16c574e40800c9fb244870883660cc,
  0x15d1712142002d0b2517002cda356d45800b368d5dd0d000f7394fe0e4e5002d0458fe002cf0a035050fa438023dc00998020080009020088e53a800b4117394003182809c2c35cd7002d0448d7000c0,
  0x72400b369b651a5002cda356f67400b368d5d1980028da6dc965800b409f27c00b369b64591002cda369b96989000370e8333f98600266019810026600c03000501456d5dc00a369b7216d000c643516,
  0xa6dbf6fc00b368da6e5678000b368d5c170002cda369b961de0018100c0b331866259113c6227d967242185456279c2858832283159e18039c90028da6dc2708006040b66031675a5158832293159c0e,
  0x7cc0099abf7c800998097c000b412c4b000b412b4ac006600b0fc3e0d1e06040327c91701bf13eb41e07a6c1eb0028da6dc070000624627790d27c316457069428159e06fc912287057147009e30028d,
  0x48043701894dc9f61861778c00018100c0b725e3300210a035051083e002300007240302de36059805c3e0c43f674c21585f301eb77862125c04ad2c101f04282363853ad11e1d9f2689f330000b36c0,
  0x3086720e4a9ac8a055c3a4c31858c12b5c978e9230400a3a9178c00a3a9072400998ad2b400724e37d1ed304c1001f17b0c172400b368da6e5970c00a369b70cc20018100cc014057191314c00f009f0,
  0x7c4287b400b3c0b300c130400305ec7b5f40d11666028304005b1f10a1f4002d0881f1002cda356c5b0001585a435700c5ed002d04f5ec002cf6040314057191314d40f009f0484437013727c5f7789e,
  0xc15b5eb7b45a189ec7ac00b3c0302dc74349f0c570155410380f3164f1ec9357d5e7c1ed002d050541002cf3056d00c0b7b46271c9f7aed50a1eb0028da6dc771c007b1ed1a5ed001de4349f0d2d5,
  0x83400b366e8140099a6d810005b40b1446671c7831579050170551b7ac00b411b46c005e57d091790028da6dc571400b3d8100cc15b5eb14443199c74349f05c3e5f4684a13411c0f315201ec0257cc1,
  0x5c09f0c427641093147b1e07a77211002cda6d9064000080227c5f1002d0749d2002cf3054d6040302d6d18c46715eb7b06971c9f1e20d314555c03109d09080227c5eb002cf11863aced58102c8157d,
  0x15d274c84a008be4849f10cc2860240818d9543f2299a30400b369b6699a002cf27a158582786000b3deb3046e1814d6040b749ec7c611168671a5f44d4347c13703d090a02767611002cf6040302dde,
  0x431096d614578a8005352318d6d15e1b86c001045d48e210026601004000601b89e4e93a00046199eb5e61187a20002cda8a1e00266a861100063119237ac00b3c0b00d813054d7ac601b89e84450,
  0x4e539002cf5dcc102ce50d14d8816d180574e89e309c0011f08a8839b21d1d8270c15443c1027800b3c3902c2c534c13a802011f08861b0edeb5b4c215ed58689f20dde9ac678a80086c438a96d1421b,
  0x73942534604e9eb3093915e1b855c00d43b394834751c550100e5ab228705289e002cdb1154002d04711c002d04751d00266b0ce500266004010026601c07000c602cd7394345094d278604e49e002d0,
  0x4840286c002789e002ce2791d3049e002ce3058630400998084740002cd73a89e6183701c017391d4599815c9e000c602cd7534604e9390121b0743b4151d002d041505000c6b3c0b3a8d727807004c4,
  0x65a2a484567088a1c23a8a800b3acf474c02798986dec110691a0033319127d8102c027c9f3740763162a15a36084354222a00198674318d800b3acf7d1164c6d30c83d1498e8a800b3acf15c6410d35,
  0x4f86d5d02e0f51244800b38c68a89e6246386d1d7b0691186e1814d00ccc6449f6040b00a047c932815f3149d01d8c58f97c5ec325ec00b3c3d091098f800b3ece00d1d3309e6449f624c086dec1a444,
  0xa1687a268b51400b3acf4740327d8102e677423a44876224210d545421f04f40099a9ba36cd5ca82a0656b32cb4f5121696f960110690444800a6e66a36cd5ca82a0656b32cb156b21593dac5c895c08,
  0x78400789e1320c80028d789e2000e438de139000a35e178400a397ca1690a6a88a29c80029bb357ca657c0029ba357ca617c0028db36975f0000c43d62974002d04a529001455be8a5bc00a16885bc00,
  0x3e00f44835421f0440380c101858a028000084831c0351b8605d1ab11a8c7206386ce4320e039dea784c92fce2280ee3620a2800011a8c720d63b1b637ca06f0a0002cd6d9b60020c82cd635800a35e4,
  0x27c60708891194d4f46e6040b1c4a02fcc90d43b4158e7c0524c8a0000bf636630c876698c90001a0758d2fc00b3acf31a2a2798918e1b475ec1a4033319127c60708465353da316f4a58102c3d09109,
  0x2ceb3cc68a89e6246386d1d7b06900ccc6449f181c21194d4f47020d8102c89281e02fcc9084351d80f421dd7c052442160c070002d05a4c9002d0548bf002ce31a2a2798918e1b475ec1a40333191,
  0x15c5645c487797027c2764471002ceb3c9e6262a18c465ed211c070002ceb3e2a2798918e1b475ec1a4033319127c60708831186e5340b4f470281679a8710381a0ca4c7c10543c355d070002d0590a0,
  0x2ce3187721c8627ca001071234c0698230c03b5f90a37c00b36703000099a6f1c400b3acf2798902c03474701c4d67789f6442769570180c06fcd8228700028da6dbe36000b3866188697b0d6000c6,
  0x39d0d0c43f0f570451131585f035365541039000b387027989535eb39c007787002cd72799137c7721c8662404380e2391700c5425353a39000b3c0101c5617e83489d110ce4002cdab0e200266aace0,
  0x110e51a95486a5f0e13d002d0a1112000c615c5616d393b800b38c61c00b35c9e624e419862358ec1b05b509f40c43f0f41b451130340440ce4002d04f8ec000c6b3c7002cd7279917787737c07004e4,
  0xc512694830853e0fc70002cfb52d385585110051aa6b868384f800998050140031870279895346018d3986d3d000c61c0ee3900b35c9e64589004e7458310fd126942120d3d39c00b3cc401ed385585,
  0xa36745a400b36bb59000b36a554c00b36735480099ab94f80099aa34f40099a713dc00b415339c001c16d02cd637dc737c00b38705b54d7ace4002ce0d0f7278003180b279891c0d7644e43b8e74f516,
  0x725695bd746a97b6f1be0e276afaa83ed1086a770345c9e13b9e468721d89ede2320e838ddf32000a35df77c0010e7c78800b427a72000a6ea76f800a6ebd6f000a6e755ec00a36a65d000a36bc5bc00,
  0x2c3d0c43f44df0448d7b54705b437694c8189c55b0890683269a371d8c8002cf3180b4483735ed537c31694830f43f44df001002084705b5c72187739c8925dc513e153dd3d4f8e52ae865495359154,
  0x10ce3002ce02cd71c16db54c84594d18ce43b0015de20618df320003180b35c310fc3d449130089e390c838d143200031aceb3df00100b0c6d51c16d37c0d40c1b8646271d701dc5c55536040e3000c6,
  0x714212298869438044fb5480021c7774d23002cf3180b35d9137c0101c705b4e3189c73a1100353b4985c10c0c3a000b400c03000b3acf6447721c860c8380f030439a50108a39daf25ce8002ce3b123,
  0x5b46811d235540031ace5480b0f4310fd13011a535d9120d12084df01cc81c16d198621a4484b1c53b1d31ac891507661e370e153002cf02cd7644df004e401cc81c16d70ce81506811d2371c6618998,
  0x1a1260348754d5e23487002cda6d8f54c003188621c77549a3228c05447121c00b369b65552000c63200b35c705b59137c07005520c43f0f5a544c0454dc72187739c89715553a21db585c494e800070,
  0x71407004350508a3e0fb394305514d6a1231d2261d000b369b64d4d000c64489e3a000b38871c16d02d4d18cec5de2039000b38c6b3c0b35c705b4e83a837618330e91201c013919870d7719843621c7,
  0x2c8b20017ca68dd000db5bd74374de3cdbd36c00b35b25d000b35b45bc003bcdb5a4db002cd6d569002cf70d9822821695880c0113ed64002ceb3ce421cc802cd71c16d3a8e8435c3198621a4d612198,
  0x30431d000b38c61d00b35d9137c0101ce421cc81c16d198621a5c53b054590310fc3d69513450040350306cdb724dd2c8b32b4ac294de994ac002662a0de00266294a5002662b0ac002662ccb300266,
  0x18c4d634ad00074474c137d9102c27694708f64f1bcad002ce1d11d304df6440b09c03330705b4d65c0557b1ed748ac002d040887000705b40b35cc821ce41d19137c07004ac71d0d5543138d7017125,
  0x474c137d9102c2700ccc1c16d35970695c7604552b1772b52843463135c5501332348a039f0574ac000c61d11d304df6440b0a02700c8706c3f330705b4d65c0550b1815dc434a0475e605810ad03934,
  0x780705b4d671c912b0276940321c2c331817b1d213d34435bf3143f06c8a1e9b01e800b3cc62b074474c137d9102c2c09c03330705b4d66057710d2000a048157d1b4684d10d03c3f454ad002ceb3c74,
  0x2c705b47400d81474c1358df64428330270b0875c0ac2b5e01e86817a0d6390d0ec1b020fe02000a6e8db3666022ccb2c230e10a96009219430400f5788d24d670200031ace2b474474c137d9102c28,
  0x6680f0fd1524400b3acf021ca4845d22800b3c027c12221800b368d5c47a002ce474033318602474002ce474083358100dc7778cc618091a044b4de01fc72742db2514f1c000b368d5b809002cf31ace,
  0x5e8230ed082b000b39f27ce04814911c0691d11d020cd6040302c280b1e06887f2509967d4f7c476175bf2b000b38c61c0691d067474083358102c090a0270b1e01e87f1c8402188a81205688942655b,
  0x2448a101291244c7d1f14d4347c19a4dc7523c0f2b10c1fc1567c700028da6dc42b00031aceb3c7019c032188a4a4491313522800b3acf2440b2b1212285d0a09e4588a002cf1c0672198102e04814ac,
  0x68a058114720e4e8fc7c24400b3e50918832440047581140644cc8a002ceb3d1d020cd00c0b1c1ec4ac49129de50596331860380f1d48f4594a0fc0244470000c6b3acf474083358100c0b1c06919c74,
  0xc0b229c7198491d12d038912b4b20b1a21c8731d4c9228000b23e0b00047581208942655b2c800050170551b2b400b3acf1c08a47408335c7124034b40e198741940b024270b07a5345d2447523c99,
  0x534c1002ce020cd35a1b71cb3002cf1c181228027c0b31d04f10d2022800b3acf1c11d020cd6040302dde198491851f4b80f2c82c4d841245a22b4091e8272cc001c8731d4c924400b38704740833581,
  0x3140f4dc5f860c809c7a534209547d9024220c8a002cf8716c080c8002ce22870474b31d0c1140083358102cb20b0914d1a2180ad1e80909cc5002ceb3d1d020cd6040b501c50388f1f59a55d5b0c483,
  0x3358102c7477867194b303cb20b09168a052b604024271e94d10086482394845020c4972cc156d5a1f02c002ce1fc7d280c1002cf4dd387c0b3002ceb3c70474083358102c8a2cc74778654d5f030450,
  0x20894264b253c0f1d9116403f22800b3acf47408335de61803331c70b05702c72245e003c35444860005a160484ac70002ceb3d1d020cd604702282c35844145c748064009300b000b3acf2287047408,
  0x71dde15c5616ccc6187a0c0c5420f80d41d044c807400b41043200031824086366386e1493231400b3acf0b11d020cd6040302cd671dde16ccc228867421208435420c1002ceb3d1d61803331810200b,
  0x1c008335c715d17605ec1288a5047d0394a22800b42ca22800b3c310c10f4400f21800b382c474031c008335c716dde2181d229d0304c507400b36b83140099ab730400b3acf3042c474083358100c0b,
  0xb07071dde15c56331867081d009f02187a67421859002285213c1a954893063b1c81d002d0934c1002ce075f00b11d00c70020cd779863300b219c71587a118446588a1d48a000c6b381d0082c47403,
  0x740802c661a4d618807005ee3b06d1508a70c7f0c43d760945254b8c88931400b381d020721d42c19862228ec1b42c0028da6dc622800b39f37c8081d41d71d961b1eb0b000b38c60200b00d81474cd,
  0x20920748e31482335eeb580101c9502c4f18dd870c680c43d4961d170c9002d0594c5000c60742c315c7324601b0634e61b0b000b38c671c1d3b80b35c086591623c990c43f0f54944c0232400b38c6,
  0x1d9d336c002bc082382c0740b35c095b0333a19a32400b382c0740b35c089a9c53bad5024333a19a458cd248601b06e310c52bc822bc00b3acf074080b0cd2488e005eeb58c9485c53b82c002ce3182c,
  0x7b0071200b35d9a641c330cdb37ce43cd2c1ad024400d531621c889410df002d05a904000320e03c6310200266b04f3002cdb08e4000c6b3c070b01d02cd7021d31cd4c72c0d1061f4403037c0002094,
  0x35cfb47c9436dd38ad2d2ad2e31dd861ce9384414cd242c4ae7bde92f4ae0028d79d33001e14ccc731c00a35e54cc00b36ae4b80099aad4b40031a328dc8947c00b3acf318c9074ee2bc08239c716858,
  0x1c481f42c02cdf0c43f0f51244c210112c1acae409a9450890352f040b15747236d4b22400b416b2c40031acfb38df02c3d0c41d0fd13010c93b8af0208e71c5a161ec01c484b06b448210b1ce1e87d,
  0x3147f7b8cd02cea6199f2f400b36aa2bc0099aa92b800b382c0740b35c082248f265c592cee1b009458e822400b381d020af238c93b9c7168587b08900489002ce31acf3241d3b8af0208e71c5a161ec,
  0x8c3b5f9082f400b3acf074ee2242c02cd7020cd71c481c061010713018308c3b5f90826400b382c0740b35c087b87523c9933549008ae5a0af1f0bd024ee71dcb1207c002ce0209923c1d1d54981205,
  0x35cc73ecc936cdf084c70007c2242c70dab174111e8df002cda6d9736c003181d02c310f5130fcc9000c61f0890b01d02c300ec7a44c5d0f5c331c00b3c9901c890b01d02cd7160481852c0107130183,
  0xb38c62f41d3b9c702092238c5208950b00b35cc90c43f4487a0845574d231eda732400b38c62f41d3b9c702092238c5208952640101cc70107c2242c02cd7641c348c5d1652a4ec0d32400b3c7c0740b,
  0x4b92d8b22b4007606ce725daa0e0a2328a537a027f8ce1d800a1687328001f1c302c3171c2c074d7021c937ceb39933328e15bd74824a2288003bcf25a4e1000df384ca37c00a35e638400a35e837c00,
  0x3a07c70c89174ea3b8d7021c7334922548e01c01314db20837051ab5c0fb0bc82002ceb3cc6074ee1f0890b00b35c0826407004bd71c922548e3148231c043244a11dc30c43f0f5121e82117055891d8,
  0x1d81d02cd70b0093a1162245d3aad51f0080dd860e8db01c7f869ab0c0832087f002cda369b95082000c61f0890740b35cee1d8e8641c31744a2085a161234a59a1c4370e8c060076002ceb3c760740b,
  0x2ceb3c7f2244e1d81d02cd70b0093a1163a87c020cd2480136c350518583c4502000b3acf1d81d02cd70b0093a1163a87c0207f668cd24807004db4883505045614f825d3e1fc00b36ba25c00b3acf,
  0x7b833002ce020c60cd864741d54d90230987b879269625840d011510b000020c6214882100b07400b416002c00b3acf02c1d35c2c2247c1dad5024ea3a1161747f13861854e555008779c20e8836ac08,
  0x29c00b35b329c00a6df929400224992f0a20029b7dc990029b7d8890007f37a0180cd120c00998a71fc00b3c3a0751043c0f1f000b41501d800022cfb39916407523c9a51d5c0083a002ce4741d64590,
  0x8cd11085bb046936ea672d0b4002ce8d5520d8bb000c6b38082682c0e81d00c84214761e4880cdf01f0380c8fe9a85d458561562303a2221883374a2344a52f0bb29cd93c5b682207284a20016f29cf5,
  0x2f1b13223e0440ea4e5d1705e17d4004400b42312f000b35b82d000b3808318dd29c3a07403210851d8ed1e433280f03c4ca78e92268bb06875604f52d1e02f0dc3680928000b35b72f00031acf0d908,
  0x560802ec321f0111787f7ec9b28203804d132e3a04400998a328000998a61780031808b3c9a0e81d00c84214761e4bb06832605582007522033328dd78e9229cf1280b404436085080440031ace60403,
  0x1e5812203326df01f0860e0324666a0385c1745e2809b002d050ca0000c602181709635600f2005e2b05c175dd5046826c00144437406d1a1341780031808b389a0b03a07403210851d879604881d4a2,
  0x210851d981708880cc7926811625a526df37c8a20380f58df01f0860e03246411002cf2885110d204785511d3418c4d770a2000ac17516504552880031808b39de0b03a211c2045a56249a0740321476,
  0xcc3a214882101d708036041170cdb1744118036219090849b288321b47c741f07cdf2484557b13f1444d47811002cda357628800b368d5cc9b002ceb3c0e03d244440221800020c6b39de0b03a07403,
  0x2ec00318591564829c00b367229800b3c7c8ac780815328c00b3808b3c2c00d814749f335902309a1f07854d5c081f04262b03c8057886000c6020765387e1f0000cc3a0749f00c2c00008b3ece7782c,
  0xb1c30a5de2ec7b1b13a011f039c86000082409a36c2c0001104400b3c08318110b086076d5640ee230982680b5847e008047c0a33dd2d2992e69ca72f62f3ec930565f044000f03b2ecbd002cda3575,
  0x3b8d751a698ba291cc6f13c4e308551758270c472607994493564b92a8de264d12dcc8138002e4d1339fd2e400322032e4b90029b999ff7d4a832000b426131c00b3c045f95628c000201135c902589a,
  0x3300710800b38c6b3c083b81135cbb0ac190a41d28ccc41487004c70f0326a89b1392d4ba602a859155394ec42034a72609470d5e18c8b308420005929e3c1bca7001826204d2a800b3c08319aa074a3,
  0xc9aa1389b1a0c4192600f000b368d5c86800008b38c6004070744e230987b9c02f84f62068112484945c13800b38c60041d70cdb2f85d18c4a1cc922512a5300d138000741135cee2ec290642c28c42,
  0x82047e434110a8265c0602ec2836dad2304e000c60201135c861087e2008102d04231f070cdb0a4bb1b13a10800318420741135c3c434bb1806c1b9397545010800074d70a4190aca3330074143c,
  0xb41824d8e9895e190987c09042d3c04ed65f46800008b3cc6b384200c11474cc778cd27d0d6047e200811390c4040e03c18578647c02c1ed0b0a0bf1d8132ed191bc60685700b44e002cf57d5e7c064,
  0x31811108036051d331de27c4e1a1574308c09a2c10800b38c60204e108030451d331de3349f435810380f1a0bb0a0270b22c1908b1a000b3acf020c69a4cc778cd27c601b06e140525c0270991941a2d,
  0x180cd27ca63dd4e904c21ec7814063119564e5ec766550080f51864a3093514de1a0ba2d9fd1a000808c83406800008318a63dc8c2609a53879138272ec601b06e7684e001706945d0825513800b3c08,
  0x180bb084d70b00e559240084e002cfb3808044cc778cd43442138a63dc9f55c272ec6c1a08b29c2c2187b0880e03d4f625071bc46061445f61187868002cfb39561900203cbe3b8a7000c6b3acf1b86c,
  0xc8aa70d98231ee539891e45110e55906404785c11d251380029c9b288632a8004741d1b8c43b9d529c00474860741135d0d2ec6e310ee75468002cfb3842298f7044cc7790d27ccd139571a17017441,
  0x330bb1b13a2180031ace0204e2047e1081100c0435c0b3148c1f5c336c220a5892ec6d4e868002cf108a63dc4e00c04074865584e00008b38c6b3c42298f70444e01d1d004d7074861a029064c741425,
  0xb380804442298f71387e200811a086474cc7790d27ccd090bb180aa009f02f8e715c784a4ac12811000c61806c1b93214052774aa00023084246c424000c602068138812007e044d702d04231f001dc3,
  0xb35b92240022499350860007f37a03804ba1a00031ace021f04111d010111c0d600954394601b06e1085049c49138cd1f59a7709a13800b38082f8c22104e000c6b39293044919dec1080004411000c6,
  0x2ce31acf021c37c00439c792688c4111d04470458d60084230882140cd1d42649d3152049042554182007c1868468374862e8b72d4a57e8d32a4892d0f43c60610800020dd3d489818a13c60722400,
  0x1240a194504c00a000c6b3c111c0d6509c34a5984addd0884014d89479311d60402a05851a20600a002ceb3cac4d4651a800b3acf1846a4d468002cf550e5044047c104474d61c04e1085f4d93703c42,
  0xb3d364dc0f1a000022cfb38c602954394aa70d422309a584034747c1e55c27d4d0990c4050b0380f0611958c2d1d5b16841310800020c6b3acf550e5044422a9c32309a584034747c1c0795709f1a06a,
  0x10800020c6044422a9c32309a56042002cf020c6008047c1046051d3587010a40480849044117c6810800140523044200008045543940a108047c04e411c35091d230d61c06819c5f1488285c2602800,
  0x831acf240851f95800804518721391d310ee90052000d61c1c013800020c60440a2008b2580b00d8147558358707c0421a0601b06e7680a000c617c52904420000a0280002842028001080560504]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x4744e3345f000c60206e1b0603b9394e866140047c1c0754922587b39c5f00008b38110287e214901488c70d9a29ccd3584e700033b80a00008318902147e148056052d3b9614b804754651ac4c4b052,
  0x358a2009f021a272242d20228218006899f09489002cf7c11d358a200c702b4150400f8893719c8600008b3acf474030444e3359a2687523d5c51c0217c0002011028882608170d9a17c0a002ce17c03,
  0x30839038a1125245004009400b3acf2b439099093e8200e4004311b08839000c60205f2148400c764749f6687953488044d6028a21c1812186a124a12b5a20943943025000030380f4bca1002ce0211d,
  0x1a800b424710000020c6b381d044392309826961008041387523d490e400b3808044d670d9a3344e700f316858120e47b061175d43088b0e400022ce0281100d81474d62885f2109f5359a095f31d5f2,
  0x6681d64039004076ac260a8154522c99c0da315e514962355ca18a5000083187e2040b21800b38c6020250e41d028117b99070d9a248952380b2046a174ac360581a800318db0448210026199ab28822,
  0x94390046a074be044481619a6400702841176214909b1b4a2080a524d5d57810034a91e0ad5612d4ba5e060ff450140b51c29400020900b0e7050715e0c02b400b3ece020ac570902a40031808b3ece,
  0x8060333c9d8009c00008b38c62689858486074be1045d8844826c6d288202d4795268c514de2d89c2d20180e2c2e8b4001fc7f4cf2d800012381f28c514de2d1fc7f4cf2d400998a42d000b3acf319c3,
  0x1ac012d19816886075465387976c9c276a005033695890982d608188dc932e4992e8d50b400a6df82e80033cba2e4b90029b7d4b90017c2769aa7a9f27400a6ecd2769d27400a6ecda709d000de2d89c,
  0x101370066188ec151d51ac4c4b013000c602001044b426898584042180707458121984b06b0b4f74b4ab2992e725e39829204e9399ea02d49d1e49c04c00022cf3181112058268985840401d2c1849b,
  0x542a3fc40002cf2488e0b458362441842d000c12b0610b400020c6094111a88604cc21982d1013970c9015098585d60104c4a413000c6309391b42d0000831ace094861a83901c1d028112949826961,
  0xb3808b3c11028250743901c0104c8c22d9070d9a5215d1bc2d2f8401685812041176214906d040a22a478751d12b46b1f95675d3e25c0a002cfb38c6004070755e2f80d16858121394a46d1c4a230182,
  0xb3cc61845d86a497c0390002d2b05d0b400a369b7042d0000831acfb38130281135c1d0e486b55900e807004ee160482609a3a96169c040ec354a50f660411741049025000080288c2119017cd704c00,
  0x34747009400020c604ed5458850742d00c791d8200000a0445819ad51d01d04c00022cf0440a04c2500d814745f1c07c358852209f6694d2687909c30458090b4650e6557702012c6c424a102800,
  0xb400b380a044130a4190ac2009ccc474017b82d075c01981300008b39e0660852f82d000083189a260030116109c00168581218008000020c6b389a2600a04413080480941d5843a011f030d2c18413,
  0x28132308470d900a4190ac2c36c201f82d558022f9461c80a0000a044130c0290dd900cc1d358251d0130000831aceb3c1370c0a0442c36c7e215900642b0802d560022f9461c8300000a604f70f0a6,
  0xd814744e04c8706c191f8901c9565180206400b3ece474d600c4e605e0548651f5579000e03c504bcb312467500190000ab382e098fe04c00020c602ace21484074bc4742e098fe04400022ceb3c11,
  0x1b13a0415d2009629c2c000c602aceb3c08045bf064d70ac3e0b0070042d288301b02e0493a3f41057480258a7064002887a18030002ce1b5eb0b400358132887a1802c002d0b602b000c602808b3c11,
  0xdc00b38116fc190b11d0cc137797033460700bb1b60d0640000d1d33033002ce028c635c2b0f81c0b0870c004380461b42d3893a811788142c000c602aceb3c080ac3e35c110b81204c070042d3f4a2,
  0x3180800c870781b5c11d604393f8157818b1f84f172696382305400b380a31808b3dde474cd6045110d345e40f0543a4548b7c15e05400a6ecd048176503a002ce1746d7b18d1444d4a0390012b4a051,
  0x190de22c8d24cb6908ce808c82e0150000a3188706cbc5486f1e0bf0dc00022cf3187e200810915e429f009000b3c08319571f880204b1091f042823000255c0562ec554758100c370544705400b380a,
  0x4ed780341645424002ce020cc04cfe334f30c9a53908b69823000c602aceb3c080641100d81474250cc137797021ccd1585506c18078bb3f8156241708c0e03ca1500475f4af2b82451aa02743724156,
  0x6582301c010902e0489b0cce211ce0414bd0e43b5780d4ed26170430300c000082588d24daf0ec00b388e248370e400b42340dc006097811033002ce028c60ac1c0803e3b8a221c04380e26085915444,
  0x6825d074610956c08000b38087799661819680887406d1b0a206400020c62008b259cd560974f81900008b38152588d24d66054006819c1dc15002ce02acf318110641535cee0ac2c0f82a070a2080bb,
  0x31a2667802299583dc23002cda6d9208000020c6214842f019002ceb3c0a020c6030310b8123e801008ae7c8fe438af7cc2f07815064202008b25958015813dd05074a628c15002ceb3cfa7c9f32b8af,
  0x5432069a421ce43cc1a0000ab3acf8160405d91521471f405518230000802acf0540c2008b2582021423814160ea046a072518244f420002cda902400008b3acf0288508df31c9f2694fa0d023002cf,
  0x820682d57805815dde2f41a4382c002ceb3c0a08c150640cb55f37c8fa0d1911c9e0068587782a000c6b3c0ab38150640cb54200581708d911c9e0161de0690e011f021e2f0703831cfe08c0031820,
  0x780150640cb54571601b068872ec034481a0000802ace31acf08c150640c1f8902499105c340f8fa0ac026055609000022cf05419030230aa260082c1f890679560913d08c00b3acf0a8230541903226,
  0x309a230120583a065ac23c1600008028c60308c09c1b0b887054000300c002cfb380a0301506423068396442005d0e3e802030000281a054190315308c78091e0b545716020078bd690200000a31824,
  0x99a9bb343a01a800b8310667f3f1610f89866406002662a0a47f1fd2dc19000083180a054160308c09c9a260870601e6b818002cf31808b380c2302726898058fa009616047c560791f837058000200a,
  0x8b38c60280c2309826827054160441804813474010ad612181c068791f225066a02740c00008b380ab3cc60601505813031ee739894748c2189a2616100412045479aaa013c9d01a409049c06800,
  0x2705c1753601800318c29044f058000747747483778c235815002ce028130482e89ea0274756040607406000c6022ce028270482e23c791d87c1f885604f7018fc2989d0719ba8013002ce3f51900411,
  0x1d6a0274065507e218e51d91d0595c8d477079de404d608989018000300ab387f0ba6a0a4de0548380603308b734a0005800032ce028c6b3c130482e89ea0274759a8283f4270a4061f1587c01005416,
  0x73caa14d3104c00028c60200cb3acf0982e0a02909c06004022b9f246561460af7cd810381e1f158404791f88008a6a57077778d609461289cf2a8534c4060000831acfb380a03027098120b82904e27,
  0x24477625de35816000781f5de624d605800b380a31808030260b8280a401008ae7c919585182bdf300d810381e1f1584047e2002204c781f5de624d604c00032ceb3d810a0299a95c1ddde35825184a2,
  0xa809d061810547c00c15000c6b3d814740e561572441505400b380a030c6b3c130a0120b8fd018260a416075610401955c18000080280cb3ece5507e20086394034740e1f0b17c118079010881689d5c,
  0x561f0624a21cc4299c68114601b1da08c00b38c6028120b8fc02c3e1489b2886208000b38c6028130482e068fc584180700427625a8018000036047c068000280cb38130a0120b8fd018260a4169aa27,
  0xb95855c02040fd0540031acfb39814755855d19040130000c02ace318260482e0a029018133f416054181e1de081814740e0955856cd67c023224913082426c61174680180060442180680900031981,
  0x4b4a64b8163f03e070a3062a0274195702077823288ee6fe451b8060002d189bf26cee08c00030280a47823a686242d6fcee120bb08000b3acf5214767c8d060002b9f22bdf3970160000a31acfb3812,
  0x188422c8c098120b828044299a4056055d520fc0406f0f81c5725f28c207785a19e4405800b3d5655c1005400022cf2108b231f00415d04c000300802aceb3c260482e0a029018882608104c15014f7,
  0x1884f18cbb4808a15c1600008b39543947e3e418b5a108384f06000b3ece029543955c1f55f6240d0f9183f01e00cf6060000300a020062108c098120b828044153dd2d2992e058160000c0200ab3acf,
  0x4b9cc0180002154394811f8aa6fc8a15c190000c02ace05801018260482e0a01104d18078ae2bc2926cbb5e0490600002808032ceb3c06098120b828044132115c23029059541f8e51f41808989b5a10,
  0x18462289ce0f91807978608af168ae910fc0140e55c050001505400055813b9bf1b13a05400b3d57038ee901bf14d3a054000300a020260482e0a0110188c22c8404c162b9f22bdf306019055814b4ee,
  0xa0110a405220840741a00d814740e1ecb1779f03591807901088a22aa4322850014000300a022cf0189a258260482e0a011015f00415d014000300802aceb3c0626896098120b828044290549b2ec49,
  0xf918079015e0032bcfc2b80500008b380a032cf01554394810189a25890098120b828044292101d068034740e1ecb1779f0094d64601e40422288aa4c48a1401500008b380a0300626896240260482e,
  0xc0a0290b4236fcbb3b8110000c014281e830288566fc060000c02808b3c280b812098110189626815015f00415d014000200c02ace05405550e50189a258260482e0a0290649b2ec49188a273822,
  0xb38290154d0a006694cd2491d0b5bf228ee160bb05000032cf028c67c004008050a029574100441b0d1030180f0b5bf3b8bb84c4804400032cfb39f057410008280a4fd050060451d03cd6579de33411,
  0xa411230985348202d1d054cd0d1a502c000200ab3ece26898230024741a334790e9479aaa020c9d054003180a02e322483e6940b000080300a31ace008050448022c1405c340883e8b0fc604110000c,
  0x7c9f34681e088050a44e400cd3959f550180000c3180a0540b0440500d81474d6018224010a078160000c02c11014280a5702ec56181bf05400020c6b3ece23098269615701a1e4110000c022ce02805,
  0x2c110541606007005ce018140b4621a46622ce3229481507e1bdd801800b380a0581502c113580605c340f91a3f01e2b9f22bdf3060e03cce23925b060000300a31ace054d602c110183e05c160d0fc,
  0x2101d068777791d619c20258915875245960385d1052402c000200a016ceb3c840741a1dd1d2202535874024170d03e3e9a27c9f301800030080a405018840754d00d1d27c050000601800022cf02ace,
  0x60488174418ea677407d0486d8b0300840e00008b38062101d068777091d215f37c80b0507524596b580e18c604900b00008016ceb3c0a018840741a1ddde475860e9a53e82e0500002005b39f37c806,
  0x18840741a1ddde4758670809288560240003008028062101d0687777836220310f5ae0540003008028840741a1e49a01877778362201b071b005000022ce028c60301402c062101d068777791d619c2,
  0x2b90e420af0b821740140246d018000380e002cfb38050280e0502e048fa03800b380c020c62101d06877019960509a054091e40b77836475867098100c882163340df003c5e2b0a017014002ce02005,
  0x6442e004023340b8c03f0d830778d602c000280601409022ce7c9f38120500434644cd240966803207dde67c252047d3140b00006016d502400022ce016cf0280c220840741a60477019de0d80b03802,
  0x2982107cf70c22f0b4804740f518910500002acf0180531a300102e06da740154394130000a0240cb3acf0180502c340b81b094483b82d5fd84174410d4214923069c132180e002ceb3c050180a03034,
  0xb4461b4034742540ccd03cb2245d003c00018050280c026ce02c346442e0fc360c02d47425335de050000280c0242e038140fc362ed701580e0000a3180c0140801acf02c346442e06e30011f040c13,
  0x1f62b69d81240963b82d2c47a0405d1052402c000200c02809b38c606c2e0d00b038902589a0500f0c07a0843d1585d1052400d137c0102c403000c600d8140003000060140a024c6b380b0d1910b81b,
  0xb3cc60180500c0b3b8561b06e15d170948212970230c30d9914398a7c0b002c00b3805b3c0a02c0326c4a18c3005cfa008ae438af0797802c000300ab3c0601408026ce00d530d4212790e644027c08f,
  0x618fa2ec022b848438af5e01e02c00b3805b3c0a0240302c31048fa008ae438af0780e094483b97800c00032cfb38060140a02c1200cfa0090e0d8ae2bc010c4bb7786c3357d6443e0380002408032ce,
  0x1409b380a00ecf018081600b644a2188d626c07005ee0b88a248725354822c0e0000c028c6026ce00c0801805160ee02d910d4210c43d44c041c1ee2287e241a70100003009b3805b3c0a7389e05c34,
  0x7b99623892255533148a0c881145107600d154594ec0400006b3acf0447523c0251c0200006026ceb3c05020033b80b6445a160042880e188d626cec01c017b8321508a4407e24872035d85309400400,
  0x2d91004026588e2489554cc50b881011702ec55085d88ac974f801002ce00c0903006016cf020ee02d91008016588e54ccd01c36010a20c8218bc132580400006b3808b3c0500c09318013b80b64407,
  0x10075f40300002012ce618040000202817020000080a0f806000030245b00c000080b00c00008050199100800b380400c07008cd65802000010242501c000051d01000b380a0200903003016cf018ee,
  0x3004af00400004ae0040002001016cf008f8004000080c0880200001604010000301808]

private def cert : List Nat := cert0 ++ cert1

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2.refute 10 10 1023 63 882 69 0x10000000280000000a0000000280000000a0000000280000000a00000002800000000000000000000000000000000000000192a0000000000000000a0000000280000000a0000000280000000a0000000280000000a00000002800000000000000000000000000000000000000192a0000000000000000a00000649000000001000000c90000539650000077900000000a0000000280000000a0000000280a92592a0000000280000000a054f0010000000002000480000160113ff10f271dd3897d0000a049cc7851d0000e04daf3e41e0000000000019082000000000002820000600000000014292a0028007900e93a01081eff54216af065dfff00404040004d3754317af065ffff5620f3fa6d4fffffff7f7ffeb000efff6fff7eb000ffffef7f7fb000a000000ea0820804200088d6104080c2008004682200040006808a080a802080680d301920000006009a08008000000000000104804080000180004c09000000000007d001800000020000008000100000000000001000022ffff7bff7ffe00fffffffffffe00fffffffffffe00e40020000881ff _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2.cert (by decide +kernel) a hF hC
