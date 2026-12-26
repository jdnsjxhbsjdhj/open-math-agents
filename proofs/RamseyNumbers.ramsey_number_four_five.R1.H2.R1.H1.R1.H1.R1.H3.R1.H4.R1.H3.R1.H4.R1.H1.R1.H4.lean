import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1

/-! Step H4: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4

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
  0xa9cde6800a9cd23a008e44a3d3c8e002a7128900237539dc7001539ac6c011b70b8401539b46a3ce170802371d8d8026d1e8dc7236008d54e371b0054e351a0054e3d1e0054e6d36,
  0x54e4b140054e55130046e3d0d8a4340112a9c4e1a008ec7a190d86002175386430011ea9c0669350047aa71c9a44a171b8eb9e7d3a9ece5c934004d2171e9c4d0015385c2c011d,
  0xa8b80011ea9c4a171b8ec4e29379cc9670e47009444fd7f164b8ce670026f1e9d53a740092d4e9b3a004e63d449c8027153a1ce40153a14e0012a8f51e6e0092d4e8d2a0054e8b25,
  0x8848220008f54e3f10004321d0f878021ae07ec561e008644e293792ce6713a8942e371d87bf60d173b4020f4f88d42211675bf4011b8944e29379cc96713a674120d523b4029f50,
  0x8f8021603022862e0085c763d1a9b54dd8e81eba0010b8ec7a251ba9badce3d73802271e8449e10008a54e4d0800442231b89422432d3f1f8011ea9c4659110047aa72b888023d53,
  0x1f8f9cee82612d3ea10581504a24e9e814213e47c011a9b47aa7128dc76163f1f45cf6e774130960176a713d1f05814a4823d08440c50f860f27f06314010b73ba0984b4e2793a0b,
  0x43235368f54e251b8ec2c7e3e81c384a2273ba0984b8b9ed8a814fa863e100f82c0a79411e80e2110409de7c6204c50290c2a14a7f1a8c81494190023b0b8946e35368f54c8441,
  0x4a0006494219113ed0140a59094000c8542b6427c00d97c1148c2814b212800192506400a9c787b019a250011d859fa191c844de27258a4e9cf031943a1f3e94cf650ce7fd429e32,
  0x22134a29f6c378d6727942a129941805148126802250b8ec6a6d1ea98ca367e720100a7b0807de4a6850b859094522801108d4da3d53909c8d67b39000650f1288a6a407b968b694,
  0x6c3921e5b2d09444ce822854c280a055aabe3293dbc140046d48a553055420089c526f3992ce1ff003b26400322c971ee510046c65123f46a6d1d85b91290f2f1744a22824d48043,
  0x85c7465103f46e3d537243cbc5d6c16a0922390441f236f2b14c4827b70e86d3eaa0011a9b47aa675921f0dea60042e371d89440fce412c0a4884178b8292291850011285c763632,
  0x369f4e800193ca14a80046e3b0b191fa2480720944412103c9eb0a15c25068a0044a371ea9c6a6d1d859f8644d722521e5e2e8944535200100a8a3d9e902010a42550f2850500112,
  0x3d1b0002814b3c9e00894423d533f46a6d1d85c6c644d722521e5e2e89445049a901b05a0a20114833d42404a8911c823236f1ec8e482780d020e3a2b45e2e65050011ea9a99b874,
  0x722521e5e2e8944535201460e99670508acb140a49e6350aa05d0941a100a14000ca1e5b2d4d48a72363585877649588edb7d98ccc6731800cefa6f9a0ce008844a371ea9c84e66c,
  0x6b0b05a3c50c86446c91a981039829318ec62915992670044235368ec2e251b8f54dc5216a2b41e1236a0008053da482008409e4021d3e820002a15b3ccc009cce2171b8ec48fc4d,
  0x994ccb45b6e9d4f8f65f8bc268441034a6009cce2250b8dc74644d722521e5e2e8944535201460e9967410282a159993e5a2d99cc6456ea84a64a170b19a140046e25109b46a0865,
  0x83820ec397fc169e4ca80f98ec6291599208000f47c3f6d0f801108d4da3b0b909c0d2813400221128dc761721389a900630046e227e8f54c65128d4da3b0b7243de4a8974265f31,
  0x2f1744ace2d16ce4dd3229a0408561bd9612149e8760578820002d69358763b001c9c05e2e8a856086b020011b894e6713789c9629368d4e8782d160ac546c319a19d0412888b85d,
  0x46e2524750f000324a43cbc5d114d48066278519614001148cd80a002171d8dc4a6a4072410442587a50ba5e268508c522714c106627b2c100085c7621128dc7aa67e9148dc90f,
  0x320f172e9851d6127c7b2a494134ba081a3c0044235368f54e43223648c78a6378fc9a30699b92c043d84022b01e002211a9b47aa7215724c20033d9340136170b1ae3857ab8203f,
  0x3d00c0481073b480c123921944d0043cbc5d1e32c50366b0f4013a9bc4e4b149cce21b1b8f54e251a9b47617157e96cb45c839d9ff4f7f54233188b3ac803d2e8944437148d1aa65,
  0x1b00064dd6513492397c934013a9bc9627149cce219108946e3d538d4da171d90c8a46a687088c0616797e0e768316cb4ffa7bfaa03e32b58582582b8cde4d1b410ce4b56044247b,
  0x9b469290f2f17444089a90028721b1188a9f6f0f08ec8648a0702e828f4280065b30ae3d004e67014361ca1e5b2d08a6a4028c1d285e2e8207a2a15b58582d3b8d89a48253f1f278,
  0x7049662c0042e3a7e8946e3d5346b980a0f3d0b001103f4de73259c0ca4523044d4802287a50a25d2f3f828432227db03c2d16ce46c643785047648b0703f68a98c4d51d8500032,
  0xa002207e8d4da3b0b044d4812291851ca30188b0561045a300d0292048011a9b47aa7128dc76167e00809027a08048f68002040002c160023b538f46e250b9b468fc2c00809027a,
  0x45b98288d02014167b3d209181a100dc527c5b0603e7f3cadc120c1d22412008ec2cfd1a8f54c65367282060129a900482a158e5e4a846425dc143e035e04a2a2f428008e85c2cb5,
  0xb46687430107a003f0100800194c876009c4e60e3a004e24b399bbf872003f4246e003f4465c36000ba922e004de3d2aa40b8003279050007e8d4da3b0b8946e3d53043946031,
  0x9bc4e4b149d44a171d8dc38453d8abf4b85a2dbfa0e767fd069f40a84fc7ceb202e41a170b2a81a00190347e0088c7aa71b8946a6d1d85bacf90a96c25eca7250c52ea90684d040d,
  0x488a1e994a05150512e9785c361b8e4754a979da634c1dd2e6616150ac1a2d19a1dac3c04800fc6b1e00044141b2a06f2f988ee670f2d968783d1f834ea286a858010c8e4367338,
  0xa58589449198543e3b1e0f414452181146150054e3d368d1ec7a008d8c9763c0042e3b1b891fc76008d8c97833004492e16001f804020042e3b368d2041a003f0040200090226a40,
  0x9b469043a000085c010688426331c828303b1c8023ab11c802a71e9b468f8330054e3d1b891e85c008ecda171a728580009008340412044d4810f11264a214540b8723a1bd28ed4c,
  0x20f43e38058a48a3e0042d1c4500059563f1c061543800475643f000541202170042535200ec403e1f918889a1f00064f51f80056291e0f8010b480f0010b8ec6e24801d802171d,
  0x200481201068542c311c8dd5023121147807020f87a1f02002a71e8dc48f23e000542c08188c012019a90204391d0f84624228f01639004d481020a858103118024723a00834243e,
  0x10b87415108286615000244602050b866210d0fc120085a3c460011890240101114782e058e82a21050cc3e0085a442a0003824240b09002168d09002168b04802168c038001135,
  0x138983f35200483c150389016181d88c581b090023ab4160023b0b7309000020a81816244da68ae150046930240009086444f878002c090085c15058ec40231c07824008ead44600,
  0x8d3b00e007081008009a9001004128984e16180c43f300484806011e81c0c0b1d844392f0a8d8361e260100136192e83c008d8c9721b000c9e615001f806030003408250b0206230,
  0x401c961e00025c2250d800101270cfaa01667048011c9e85800127085824009d53c2c0004b8532120001012090042e3b03048000808040023b1b85c49d608000100e07004766d0b,
  0x2811884cb0a801c2120f01036220f8a054231d8908c25032204c86018c07a27088706a150a802348513802248313002169d12802169e12002169c118000e08260880009708883e00,
  0x290300a3b1207040462c03c0a008f2e01e003f0140a001107c12031e8b81e1a160c03a2d178f92a0c0600064f61800064bf160023b0b7689c00227087808080906c462a140541625,
  0x70600aaa06058ab3e1210416141284c2e521600c011b52814001e0201c3e081108c4e031e814163b1204438550603c32521600c00326403c00327a03000080f01044031e89c7425,
  0x4800060100800130f03000061002801c21b0f0100e1f1108c2a03158144a060589848342a8380600193181c0070820241b148aca0462132c0a007081c361f0f01010221189c060d,
  0x888081e0286c3e0c0703c3034038241a130680236a4068023ac2048023ac303800020d008000e12020140c010db843e552090c12a8080dcba5e7793c0c00193dc20002c968b6da,
  0x2820081e008240e180080064c00480010120d830125023109960800025c22a0480012e11403000050f8180208090883c0406034305023038120f0e0f412003f45c1e008eb101c00,
  0x280c020b00800023b008000202100040003020200c070180216a2038000604110180a050042d400500014060a018000a33028000202108140002170080003010080006]

private def cert : List Nat := cert0

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H4 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4.refute 9 9 511 63 247 64 0x1000005a900000a4ad0000000000000000d000000000000000000000000000000a6a4000000000000002a4000000000000000000000000000000000100000000000000001000000000000000010001963900000000000000000000000000000000000000000000000000000000000000000000000000001000000000000002a5000000000000014e5000000000000000000000001940000000000002d294000000000000053940000000b0009003d00000000080000100000000080000100000000000000000000000000000044100000000000000200000008010000000000000b9002000000004c0000000000003810203000000003830003000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000003421001008000079600010080800000000703e0000100038080f78809002b813df68001003f839800000c057f87ec000000000078000081f000000000000000000000000000000000000000000000000000000000000000000000280004000000000000000000000000000000000000000000000000000000045e00000000000000000000000000000000000000000000000000000000065e00000000000000000000000000000040000500000000000020b0c4003f401cbf7f0003ff04b81bff0003ffffc00000f9f0009280000079f000 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4.cert (by decide +kernel) a hF hC
