import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1

/-! Step H3: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3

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
  0x6968b42f0d4a07550e5aa621c00b8d2ac967b2002e34ab259ac800b1eaec965b2002c7abb25900163d5eb28b45006aec76300527574aa500361afa4d240171d5dcae200d86bee371,
  0x5880357b0c260ead5558c61788c58802c9acb8d2ac7abb2da02c1371bc9b61021b51c600d858f578bd0e3344d1b2802e34ad86af5963d755aab5004d3dc2401710964b76b8ec2216,
  0x7900361abd658d783ed535f52110b349e1a2d0af00164b8d2b5963d86ae1d685885f30dccb8f610d2c5e317800b26b36171a558f57689ad9502e36e0f5a30aad56562391b36da81c,
  0x9aaf2a17ea7df56eb54426222e3005c694e36e2f001add75169571d7ec357acb22f0340a0c5a1623ebe6a9b97bd486c2c9f78005520443aba8cf22b15e48b100592e34a068b6d0dc,
  0xb44e27000d76c35771a558ac2b5a7d421cdc08b6adb1800592d16ab643801acd758f5745a52c47e2f20cd6ca81718f5a30a0a925cb416a024b85d2b03dcee30058f59abd86bb5f71,
  0x4970ba560e39ecc001f8bc8318210f582e3002c4822f1fb8e30421eb056200d76c357afb1eb28b62cc5872eb5840069f8bd0b06a151c668f4c879c54b49a5aa4c6a6c1005929571,
  0x5905d68b50b80171a502414e1b50035963d5dc694b1208bc7ee39aa06cc3db3c39b56db300357b0d76bee350bf53efab75aa611111b380359aeb1eae8b4ab2b46141524b9682d4,
  0x6d5b74600b8d2accb1b910ad50e6d5b6e400b8d2ac7abb32c6e43c68859b8d7055c801abb1eb2e34a9ab96cede875b6e4000d029cae50058f5771a559962170c35dbc42b6daa1d6c,
  0xd0faf9aab3372f7a90d858269f780069f8bd09ed5351c6e89f990a963aa98fa9cc66200d658c7c3f86d9801b0d5eb2c6b1b30bad9721f6ab53a30535c2cd27868b42b1005c6950e,
  0x819406600a55c68bafd76af5963588b8822f1fb8e6b6572bc42b23a0a20ad46170035963d5ac66e2e0c4c6cae51e0b801acb18f083091e002e34ad76c35763d65145cb19b82b4618,
  0x2d1a9951f469a801acd588438f1818035763d66bb5f45b8d2a6b23a0a20ad4658802c9add86ae9571a2eb2c62ec3616b157180ced1055f0272396c964dc194196560d2e3f958af07,
  0xb9b28d5403249532b600d3d8f501d370d400d66bac7b0d5d966a98352b5a979bd1a801abb1eb35f71a54d5106aa31a801acb1eaf6145d76b66b97cce6b399b2b95ab903adccd986b,
  0x7b91c881d6a9cc014a429b9f673006c357add758e95713506814e52736c422a6a2b2f579350035963a2eb75db0d5dc695659a8bb0d85788542cf639ac49c50839b68d128a158af74,
  0xcc65ec5610be8db8db0903d0a4783234fead85de6f4ad006af61acb1dc45d86c2c193a6e64451328d006b2c7b0d5c21c98bc621401b0d658f56f61761b0b7e04df6347b843c4e706,
  0x6c2e34ad66af4612cc65c30177b2174446d0b6d5af10f0780163b8d2b59abd81ab31970c05dec2ec36149c50839cf46db568483c8578e8b4273005c695aed658f61ab1761b0b07,
  0x6b75fb0d652ac7ab1761b0b07ac55d808a0b861ec833a471f23709360d400a2d8f5dabd66c0d562cc5872e738c2d69f500f12616c2c8e591606c964e8ec6ca160b2532ae56081e,
  0xd75c75a2ec3616b1570f5f3544d265ef5307602280b462b15e852a27450d4731bc49728e0f0035963d86aee34a1761b0b140abc0f7119b5f4537e6d9cc01aeb8d282a16573701c15,
  0x28117e024d328b45b31c0a0344659802466d1ca012089382001acb1eaf61ae198785d86c2924a04d829c0fb91c9352c5988c5872eb5614680c4663304a606006af61acb1ebe9545,
  0x341e0c6ea315cac330f2066b62b09fa0a480432004ca2da182e829ed20c81904ab676500058f59aba55c75fb0d75175b462b8bb0d85198780d073f416f5792b33091140c05eb157,
  0xd76b2c7ab198785d86c281a0e819ad8ac2180b9fa0b7abc922b157831ba8d142b15d98086400934ca5d168c70280980c450668e8c936942340400d6ebac7acd5ec29571a28bb0d85,
  0x6b2c7add7eaee3b01761b0a330f01a0e7e829210358abcd42f62b08088908c5e3010d32a84981a345542294f5b2cd2802005c695acb1eaf60dc9b5f8f77d8d020014ab8ec35b45,
  0x10035faca2eb76171a558f5608ba5cc0437260bb0d850341eb1576022a8c57a10cc3c9e0285c30dc6c03824a5280035f63d66af61adb88bb0d850341eb15701131808a5cc491c08,
  0xd66c2c7abd700af9aabdea42af0d0e89a41a792b81000b8d2804170c3880c00d658f57b0d7dc69545d68bb0d85ac55c661e0341d027e82920057c265ed808a02d18af42040dca073,
  0xd0295da36e27c402bc204c02f05560db6af43c486a0782aaf2392038035963d5dc69545d76b4048136cde8c1a2b15e481e006b2c7abb8d2804089ad9503099b829ca2a22b6c2a00,
  0xb1eaee34ad76c26b7cbd8ac340a6e27c361600aa40200d658f61ab0135c2cf069687442b006b2c7b0d58082a1e03b5c2cf0696874415006b695afb8eb2c7aed86ae6b7cbd8bb0d85,
  0x8035fabb1eb02b35158040808038040163d66c3562ec36142b07016a7541ab559c9e150005746bc0d0035fb0d5eb2c771a50082a0400ea5021ed54deca0a728aa12db2285401ac,
  0x8085d86c2d62af68055a8643a8337aad84aae0d75124480c0164d658f57add80085d86c2d62ae0600da0120ab54ddae2b192002da940b660cd2d541c5b78b28eeeefd5500d36ba,
  0xaae0c0e391bb6e6a0f40b520e360300357b0d6dc75facb18045d86c2d62aeb9891551306038035963a56bf5771d8004042ec3614a63a8337913848960c0c00b26b2c74ad5ec2e3af,
  0xa56af61ad008085d58abcdc0c086f55aaaba5c9540c00d85c695acb1eac0601010bb0d851c8dc7535b520746db8383c6cd4040036171a56af5963014dc06011761b0a06b568ead84,
  0xd5ec002371c81b3197010626e03381f63408006c2e34ad5eb2c603008bb0d850302b46071c8ddb735108a83cd4838d80c00d5ec35b84c1d5aaa0117562aeb9039557407006b2c771,
  0x981f4fc61361ae3c03005c6c602a6008014ad5d269602005c694020306002de0380401b0b8d2ac7acd5818301701804042ec361472371d5a9c3a36d8641e0882bd06cad00802c7ac,
  0xd858f57aed68bc83a0cf9087ac19a81acad140d703b0aadb5892c32a81c0163d66af60d476ea34e06006c28a01d6eb2c7aba55c6fd7dd067eed7576e474f93d46525d95cb2981b37,
  0x4802c7acb8eaf614ad7cd40c817788846107737ae99eb9e7542f84482001b0d5eb2c7a0cf9045e078c4d40d6540d7324efade4446d604110930a038035963d730a18c44c02001ac,
  0x690984aef541f914eda302c4257b436e84510380359ab04024142676bbcfc0a006af61acb1d92e34acc65f25918582c43686e36c22356d0280163d6dc695b0d5b5c48115037ae774,
  0xd75175aa84551a70562b9c9945b9e4993815005b6df6e0500359abb25c69409133bcfced05da21cdc08b6ada08006c2c7afd66ae8b64b8d2b5ba0cfddaea07046632e0a1ec23178c,
  0xd658e8b76bae833e071f0fc11aad4dc3240b1088b236887371de820536aac14aa8545aee431ba72fea34e080842b15efb41594a6437fc1168c780c08582c001409dd216006bee34a,
  0x99158ae6c6605400703ebf02e00d86aec74ab880a8baed6eb2ed75d067c0e3e1f82355a9be5ec2cf3381fb23a777e4f5028ca2af2d9597158af4d925381b380b002c971a56c35dab,
  0x5bc6dfc9d4ca9c1000b26c35963d5d2ae345d76b40e3e1f859af76bae833e08d56a6e16887029bd56c204c2955c1b8480b2a7d46a41779d70215b77a082b1916d5118d9a9d0ca92c,
  0x6b2e3abd852b5e150b01c7fa0cfddaea0c77021bd74cf5cf3aa17c2241000d858ee34ad66af5c071f8582a0c6ce833eeebf5f6a14f1f35eed75046ab52130a041c2ef191010486,
  0x535834f5bd4576bd5f704b88056a085c01acb1eaf5baf77b4d50382a2283018005c627163a86001acb1eaf5bafb8cdc4c2577b4d50382a22a27163a85c01abb1eb002030402e6e03,
  0xd6ec2c74ab8d175dacd582c1af3536474f96c9ea328d5ca8825cee2b1fe82ef1406001add66c35763a55c68baed0e8b178cd067eed751f0ff55669bea4f90f7705de418110a058f3,
  0x9bc342e111e0603400d8592e3aed66ae95aad4df2f6f00c5a1b81f1036ddc190d3113aae580a132ef7d1b83000d86b357aad4df2f75bae3cce2967e2c12a1a006b2c64821c243200,
  0x28da1b620006c2c963d66af5a3cd067eed75cc65e103d8c0bed1371309416ef543b54c970f002c601d66ac0d35081b5de1b006c2c971a56af596300e833f76ba8f87e03b4055b9a3,
  0x19045ee39a86d11a35ad429e03006af61aca280ac801a75343407d067eed7501da3461b0f0800600b1ebe8baed6eb35764b8d2a6e2612bbd508aa3158af24a109df47a3dbb62e0b,
  0x533bd50970d00357b000e833f76ba81c341e718800e00d851403aca55c6c7abd76b40e03a315cada0cf81a6b6505830793a6b4a85e55b38680002a2eb2c7afd76af61a0cfd3a9a1a,
  0x1f3b74fa86a9f426fa0b802e3b0d6d2b59abd7b7ae99eb9e7540f8073b942890b80357b0008680e3ed067eed750b05ecc3c0c05801b0d66ac03ad038fc7da0cfddaea09058344ced,
  0xd8006e34ab86833e0303da21c15d182aad84aae0e263f718200d656dc0c0600d76b4a44e5e820014ab880406071f85a74170401c0171d66c2c7ab00d2aed75d067c0e3f0b05c073a,
  0x9a9e0ef56c255706086f82a1a4e24309a95bae04c01aed694472465ec749c0a006b2c7b0d584c1ef46769f50080000f5763d60066807006c3560101dc69555b9d5ae8dd03002c9ab,
  0x58f6171a56b357aed6cd26a773c59426ddba5cc2adf0b3d84e2a5204c01aed6eb356290fa91e2270b0035963d86af3d9dba5ceca0a1ac31a991c90540171a56b35d63d86aecb34,
  0x6c35761bdd8af8150b8035963d580668139ad9520773c0542a00d6d8f594ab8ec35615ae64ab79181b7c330c5f1442a00d86b75771a56b2c6cebd6a2f3a7533d052df2410e1215,
  0x258e5bb56aaae5768f0d0035dad261209cc30b002c7acd5cd010210e1d9e208005c695acb1eaf61ad9a021ba37ba4dae6290f85940a2478200163d66af60ce79ea34e190000c2e18,
  0x2891814b95da3c1400d8592c771a56bb59ab09eab5219ae56e68086f85a6e0b115a1a01a848e1e0452310dba1d86b7188f53c8513afe582641000d658ee34ad5ec35b34d09db450d,
  0x9c53a9b2d301e3460f67066f412bcb4034499806c01640c5c6940101ec35963d5da3460809045a0dc0537c1ecebd126f3370d02801aed68944eac0d00357b001eb40f84c1d5aaa39,
  0xd5ec00e02a2877594ab880407ad0db7c146f9c53a9b2dc4e2ad1a3ab55472515c878001db180f101d000775601c38740007d86143a00d65140407b26c00203b1eae9571b4028df47,
  0xc65cf19804020001ed85f43c00056aefc1e0006f614f0d80015aba806c0164b40281400d6eba8b4ab880b5807d86af4756aa828df38a3d38b059a686c3cdc0a39cb45c650280164,
  0xd7eb759ab00b4355a90808d420544b01ea4c108840171a558f57b0d684844de6bdd04973500840163d6eaf600b06b394d7abc88001b00080ec7abadde6b97a6707c01b003eac0203,
  0x3e481810c8b3da04a2a4322a79110000203d658f574ab881e5a149b4bcec793499ccd200a0028a1dd6060140101d8f5771a54b7138a10518221409864420c26b3dc2540a0036163,
  0x5d72b6cc07b746e38ba5cd94a15018c0a2995b5c9827006aec7ac038283e01018466c12684f9d8eb490341f221283401acb1eae6849254dd9e6f074e04a00056c00203d5eb2c771,
  0x6785a164a220c5a0b308011baa1ba5cc2c00b8d2b6163d5eb4175cad89dbe16145582011aab41ae3825ae42c00b8d2ac7abd86b5ba37ba35ee624500a00171a56c35dafd6d8f560c,
  0x110641a11c4e281a00050600203b1eac401207825a0ce2484401ada55c761abb205ad10e13d581e11aab7db8511cae41e00b8d29bb6d138035963d7dc695abd864b2398cbd40194f,
  0x670d86a09c56265a562bb29985a31c081200a55c43fad0500ec7ab00ebc360d6eb386cd013298120e1833d4244028116809006b28a1d0400c03add707c04142b15e9aca66538b463,
  0x32ba240670880357b00507407710107f5daca2d280fafd6804180b6ee7b3b8ac4cb4ac57a6b29994e2d18df2935281408cb5197c38ea02002c7abd6074034ab887f5dada280c1add,
  0x6b7412130c8e0180410b3deaa102b0069115c0440a004927542110002b5bacb1eac0e0300d1695710c06f5c0d0482c093e500926c763c8441e572ccbd9267048028b4a04174ac68,
  0x7a3a0ec79324801200d80280a060ed280203b1eac0545d607f5b71038319e532ae4b238a02624212d68534954e62c552204000180a050001c021bb887b5a03d7eaf5808b1828314a,
  0x900340145010075963d86bf5615cc65e9d4d9f1941392c8c2c6cd011b3c8908c5a1f193f048028bb0b1dc403add66ae953e329a0bb98cbcd19d7ad40d86b79d3b41bea60909852e6,
  0x95a2d227b582401b0d65c40363d58573197c964616361ab41fe2318b3c1e00d75176001d6eb2c7aba55c73197ba5cc2f3e9a3281e5a2db3af435bcb7e00a61d0a66d2f3b1e4c866,
  0x580009abb180c02ce048001401d58183fad0280c11acb187ae2180d8319e552381172be1c8dc6209842ce20b64a01001ac01516c7abb8d90034ea6854120d2c9781ece1b0d5a0ff,
  0x203003ab0382359630181b5a05530901cf4679d8aa47842e46e070003361a70600013abd403000180402ae34a028040606d6ec2c7ab098646e4b05831bacf0811da0bb26d65a55a,
  0x18e46d0202800180631818000ad6eb83e0c660300006a29681a00056b75c06063280c0004514ac0c000228a57050000f71a5004072d040000f450ee240e0003eb314070007c160a,
  0x894020002eaec60300b400a00016b29c02000228a02a680800060f82c081a020000a01068180eeb030000a010381814ec050000a0b090140005a55c406016e8140005048340e06,
  0x1404010240a03]

private def cert : List Nat := cert0

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3.refute 9 9 511 63 234 61 0xfc0000000a0000000280000152a0000000280000000a000000000000000000000054a80000152a0000054a80000152a0000000280000152a0000000000000000a0000000280000000a0000000280000000a0000000000000000a000000000000000000053de4940000000a0000054a80000000a0000000280000000a0000054a80000152a0407a9b000000000000000000040000000000004200000000000000000000000a13900020000042cd000000000000000001010000020000002c300000000000000018000000000000000000000000000000000000000410108000000000001263cdeeff1404008020200040200020458bff000e0080a100000000001ccdffff0000000000000024802010000000fd1d3f7f000000ed3bbe1000000000000000000000000000000000000063602d277125980000000000000007cdf339a2e9000000c39c30e05ffffffffffff0000fdffffdfef000020002000088434 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3.cert (by decide +kernel) a hF hC
