import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1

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
  0x446d804411002a00100100aa1445110029fb5c0401000a8002a96a00029fb5c0200800a8401a82a4a8000a8401a82a3a8000006a0a8aa10029fb62a0a86a00029fb62a0a8000a7ed700401002d8a7e9f,
  0xa92691e5a09ace6a9000070ea38e6b9c879a9000a840198ea2a5692a52a3002a0a840200c0400410049e607c2046a10086a200110a7c0300c0004001a8402a811044000446d80481200111b601004000,
  0x6a104012a326e59561951ada91f06ac7e6b85d4b4741b95658cec3a5bb6ac000101044411a8002a8401b5c1200d61a326d088214681d079651485658da1058173a551449c50d00f2d0c76221d94426,
  0xa3a6d6ac21088671a86b469630781d05817619514482603c0c4a0355082e829c5ac6b0abeaeab5381a254268c7251ce9587e72e8f1f800b5e8c70251320b495a54002d7715bb321c500011a800200c04,
  0x8a331a138afaceafecfb0632b0ac31f800a7ed7b6003010a39a4d38ac9a6ac43121276ac00a7c03b5cbb82a34321ab00003010010841e4689a000104441200aa100404046a0b629f00ed79b965a328d,
  0x8cc684e2beb3abfb3ec18cac2b0e54001af73a340001004963584d47380000c04004521b92d72c000441004911a8002a8401b5c03a7ed89b9651f8a3959ad2ec671a86b58daf05ecdb1112030c76ac37,
  0xba0a714b5ac5a36a2b073868abd38abaada3800a7ed79b822a34a3a326da34000441004a6e08837595cb1fa568d254a34000441004911a8002a8401b5c03a7ed82ee6d5946758daf05ecdb1112030c7,
  0xb628d595cb58c174480cb347e9ba8e959af8d0bb31dab206d49b651b4c9a1a1864e2d0b3a8e00002a85110400400412046a0b5c03b629f595cb58c174480c058a32d28c9b42126927469860d41d54542,
  0xa35651a9611d47e58dce0581795551448e90d00f2d1c46e61d620c709a511e5b89acfb7100004410048030129fb5c7e9b96572e8da386b1d23481ca30868c9b68d002a000aa1005110441004a9fb5c03,
  0x954000441004a9fb5c03a82a100801012d8a35651a961b14751fa6e28e8cb2a6db24210891a710521b9f04a85db1ac860d840adc4000030129f04111046a000aa100412b5ca3a326d9b8210891a0749a,
  0xa82a1008010129fb61659b87ea34751a961b15c495a342ec521ba637c12a17678b1a799548fb327eb2e7db267c70e7b085840ad831f8009eac870c00a7ed72edc36e08f23c00b2a6db2421b21836102b,
  0xb5ea0a840200404b6161b147e2e56523e6d28dad8d0521b9cb98df04a82b176c65d2c770c00040110480444510a8002b5c03a8401a88280a41e520340e02154527060064480d0551523c000441004ad7,
  0x1e5c993daa219c70029f00c04440b981d364dc792f5c19ec006f1b93a66e00001010521b92a958000441004a9fb5d10b600470d61b147e2e5659b5758d4a3b1cbd6b6c68d1371b9c4000114401004a9f,
  0x4a9fb5d65959635847e2e66e24c9105d122f00f712a207a10088219ec740581d545c3621850e5420b9c728cb4939c9739a46c08824400a8002a84014469fb5c17448e96ecec87a6a3227371ca32d0b5,
  0x1f8b9595c4a881e8418508491a9ac6a9ec8aa2c9aa5c7ab234b2aab1b9b9824bd24400a7ed7b2a3428e3400110a7ed71f8b96b4a393aaa71c000441004965958916b63424400a8002a84014451004410,
  0x1003b60270782a4a047122335dc68b3d38b39ad0001144012042a100c01a7ed71f8b959561244561d8755592e72dc36b4a32d64e948ec2440004012584d7739b070c000441004a9fb6004441c3586c5,
  0x4ad700e9fb60915946758c174487e2f00cb346b1a8b9841c36be73321c01a1389fe807126d951ab0ddab00022619aba0683a09c40029fb5c03b600c28cb42d66d68ed494422b4c6861938b42ce70c00,
  0x2440004511a7ea000aa1b5d1004012006d800c04a8d651f8b9244671a86b58c17b351203c0c2f1ad841ab4b93915809b39af0882161a0a49c260ed201f800b3d78618386bc00442a000aa10051104410,
  0x5d120307e2868c9b6a307a100882149c3507542059510ba071d20a294912f0c771673308b54e1a81a068002a000aa10051100ed7a7ed805d12032cda326d08986945c31a2734e0c8ab5bbabab1abeb0,
  0xc04a8002a84014441104012b5c685856572d6305d120307e2868c9b6a307a100882149c3507542059510ba071d20a9a6738f4b53a9a3939ce24400a7c04a8002a84014441104012442d700d6572d63,
  0x6a0fa73879881a1680e6244004429f44402a840101011a800304012b5c7e2868c9b6a307a10084220756572e6981d631d01605d514480c49c355082e8286858491321bb948e92d64e8acd51a0004429f,
  0x8366a1e4e56a491002d7618b59cd86002d703e8c31cc8944799adc23ed8600002a8401446a04429f0441004868594751f8a1a326da8c1e1a96123d88614390756305d42059510b912294269ba1d9d5a3,
  0x1d6a3079858402158d8805c260e51203ca52447482608298798bc79002d700aa100511a8110a7c11040121a1651d47e2868c9b6a30786a5848f621850e41d58c17508165442e448a503c269ba1d24586,
  0x17df01e4000441004a9fa82a100801012d844165a8c7e2868c9b41e840211a0751a961b148f1e4521ba567c209b185d29a55684680029f0441004911a8002a8401b5c04440685946a5847e2868c9b48f,
  0x8d6100003010010882146961002a0a8402004681f85423de6a54202447e00292a5091000270782a5ec8f0000200410a8411a806898df009c1e0a8591797e5d155558310f4145047e002a0a840200453,
  0x1268824bd31a70718a932d3661800a7d10a800200410a84a11a0a520112358e4555a71508000010a869fb628c1a8521ba5668555956c5b1963002a0a840200c04004110401298de6a549107d6146948,
  0x5600f2a86c4d8840001004811a326d07548089a7238e464a1b098356348e0006f1c9860a02b639ab00110a7c1204410a80682868c9b65307548085635995b165a1201a91bc72618280ad8e2000004510,
  0x6d9b45c0da6ac0004111a8002006a1b5c0455556358184495803caa1b136358006c5b220c8e0001104810446a000801a86d70115b1a05e59a8c9b6536841d520216ada9204822108e15155558d606112,
  0x6ac000462f86c296ac0000c040d4360dd2763c0004410049480958f518d83580004410a8002a8401b5c0456c5e598823911203caa4d877359ab15082002a000aa1006d70129f0451203c0c4ed3d2886c,
  0xa7c04b5c110498f6b668210a29c1661a06f1c93d03daf53426634289dd86318339b151064c6000020e0225d6770b0c647daf000120a41d095755343c6b400a8002a8401b5c044480f0318f6ac6f1c93d,
  0x3908e00010a829f442d700ea10051104412210a356c681796623882359ab05c1b6b66828a702e8c601c0d45418544349de6c270fb708820029f44411040686ad6606c176b668210a263cc689cc600010,
  0x28cd2209b36b8771b0d65b829074256457d64c3e3614d53c1c200000469f442a000aa1006682888e63c063191206d6e00110b5c03a8401444120440601c0d4552f060545456e0d01a9b0c60001189e1b,
  0x3c16148544f4771b17021000a80020069fa841004412446d81a0801a8521ba567c1559e05e9e556060825215158c330d0d28a88000029075759e88200011042a0a7ed7446d8048801a16656c5917884,
  0x47a6c0bc2e398e58c16e0001104911b5ea000801042a1b629f00c04586d21a1480a41d09546b4417b3512b380f030847c05920975556790f278489360e8775f563002d7a8002a840144404044174480c,
  0x46a0b5c0458d61200687c05917955558185b92a9e279209510cc348240501d1463c154494203c2f82082002a0042a1005114401104804009f01a05e558185846e1dc6c599587c81706c056b5510cc34,
  0x6c48e6ac00a8002a8401045615b91206dad9a1910a02b635930011100ea100586060194566c0399100003a84010441244004451510143382586002d70100f0313d5b80004111a7ed80491000c02a8401,
  0x5995b1645e64c771b0c60701b449700301863e1e87e1b1188000010a80110480400ad756c6817966585ad31a6863d8b0cc345f422534266ad1e9b20c0b8e603e308a20d2c8c600010045109a166298b3,
  0x4440503914454186ac00a8002a84010451286d6e1bd93000120ac2653d4d071630001258491a5a97a60820ac260c14f5341c318005ed7e5d03b20800042a000aa1006d74441158468201632085215084,
  0xa84013901b9a0a22ca8c948c58e8f970d142c0c4725c40028c368ef725c300011b5e681e4771b18b0b9b303e0b6bce423a2e2c9b6000119a20d6bce423a2e2c9b3000119a2308a0b26bc0044003a8401,
  0x331cf2488d226496d0967487f281004050775c8d001e197d0f28000446d834a4b27c92755bd1f0cd785e097ca024800444fe4010a764cd002d74429f288a3338cc335dc33000398fb92dc500011a7c03,
  0x7149200111398e43d0f5931c23ec92001118c2293808e0001104012b5ea000803a84014429f585631e58d5203564c1b9a1ab0a1af390b671270238ba31675708f9325c545cae30c0b450da3bdc3658a1,
  0x36184bc7223400040120440444403a8401a8002b5e9f179611e455210c6075489a02208563634280d59306dab479b6821830ec8d454184500b45c8e2d892a30bb2e8a29185500004b5e082d8928ecc9,
  0x64c7223400040110491100ea100404a800206151520340ce682582e0bca01e41706db66ad1423a0802c9245ca0002d7a7e8c2ecba28ca2918a000011a8004009424781b6ac9600110b5c110058f0d406,
  0x3c095f1361bcba002a1006d7046a0008794480c460ae2e86f1c96e2e800a8002a8401011125617c1b03d4a8b92e8008ce31300b9002d74429fa30bb2e4ba28ca1289d02b80004012044795208d2821b,
  0x359b115400a8002a8401446d7040124492f05c0d5198f33000a8002a8401445611e46f1c8825b8494496305c6f0011104803a840144002b5c0458425074291e4ba05c1b535140f0055d0304791f47044,
  0x1008c25839760d4240000101003074230911a08c0004410a806a1655b1bc00042a144411a8002b5d10a7c681e47e584801d56656c591785555556050182341d094ba1bccc0318f460ae9b4a3284a2,
  0xa8002006a1042637c1550945e602228383d352211e400b5c040300f11c421292812800a8401a8111040110491001002154681ec771c87e5b961448175685e59018091485458f0d4360d0076391e0bc24,
  0x46a004810a84551a00f0318f1296152029094795e20e1d47a56c5e6003d51014558544ecae8ca313a479002d74429f046a0009182ba6d288a128c91154681e457152951f9fd0a425359786c4751e400,
  0xa81110401104910b5c0400801154681e51205d5a1785d5907e0607a5215163c360d0070351e4bc2f150821e400446a000aa10041104079448171555a1747e58468178290957833075150c65987a002d7,
  0xd4360d0070351e4bc2f0b8548358d1d66c06a19850398087a200bf6e5b83ec7a00110b5e6f6fcb1290a8325c56b88000111b62d74429fa30bb39ca32847a2fd9e9bdc52a1ae1e8008d99c3ec7a002a1,
  0x1d009069678781c0b82d54e010c0790006f09079090001e479000791e8231e4001e87a0001204011b5c7a0304a63d481e800a86a04441004412442d701002004551a11205d5a1785d5907e061485458f,
  0x460ae2008d909bf2548d000ed3edbc234006e5b83ec800011104811a8017059610ad7d08d515082f1e80004511a8401b5ea000810048241bc551a2647c15a56c571501605c751f9125800f0316e4c1f6,
  0x4803046a0009120300f0608d584829ae0608c285454287c2e0701a465182b880290fb705bc308a8002426fc9529000446a1006d704811a80025841605d1203c0c1e8829ae0608c285454287c2e8781a,
  0x450052fc00048102a0791747e1a05e0906f1548d5842b0997d8382258d4d588152e800a8002a8401b5c101e45d1f868178241bc55235645851203c0c2a02b0997d87e0e068227f5632a000446d7a8401,
  0x2cba001110401200ea100510012d7046a0008791747e1a05e0906f1548d590182a0ba2082352151084342fc1b450058311e9b00c0b81a460ae200a43e4fb704a800010b5c03a84014426b5880f0560c,
  0x460ae33400335b96e0fb334003acec700cd00111a841004811a80a81a0541e45e558181bd551747e584241542b0987a5f60e08c225454d0bc15508bf00111b5ea000803a840103d124bc170540d45914,
  0x20000446a1006d7a8002010110401206014584cd4480f031182b8ce2021f0a0295412852033200003b1c06ec943380044403a840104012442d7046a0008180516105c156b51452151014348326c030cd,
  0x481144403a8401a8002b5cba521519a21b0cc34258170542e04d146cc0b03d1682c0d2e80008d7c5d03d2e8004441005818590a800010a85111e45d1f868178241bc552a05455556050182e8bf2026b,
  0x350ae8ca338c4942e800b5c11a8002042a10300f4613b05054558d40011104003a84014400400811048801d479175661f868178241bcba584260ac5505c1558e0e45030088055f11e0cc44544bf00010,
  0x2e40004111a8002a8401046d71e468178552a0ba1bd55150801d45d0916405d1286e1e03c0c08c3d4ee652b8b92fc00042a000aa100411200751e45d5987e58468178241bc552e8262fd1286c235f03d,
  0x46d7a80020906f154681e45e1747e584801d5662a0ba554542fcb905c1b3191408c05521519a02208434259630b9b303c0b82d170341a45879002a000aa100411b5d1286c0f030234ed7c2b83d2e665,
  0xc0b90011100ea1004100491001011a80021e4681dc721ed6e448171555a179642a07e584241bd55588c606c234514854405088210d20947d63820750b80b9a08e45cae248800011100ea10051004012,
  0x238230a425209772e844238004451000ea10041004412012a0008ae4500505d48544330d0ba47a080b80b239172488e00004008126ad1e0bc3054cba00111a82a1004020491205d6108c290948247d4d,
  0x15c5f1545f0000100aa1a81f015400446a000ea1005100401200804044681546f090791ec771c87e5b91205d5a178a85908005514014b9521510cc3447a090bc758726823824002a000aa10056e44961,
  0x9068054139a5f315c545a9fc72c0601c0d599151d44308c450f11f0c17e20844add21adab510c00044012821823c4346c430001104004b629f0dc3e1260f6057f08c45112b7486b6ad4750005f1bc00,
  0x30241a2697cc45152957f16e23c250507753d640646c5c045002d7a8002a8401040114480c83e1b63c7900003010771c93c1c800b5c0c1d400006a100aa04485700110b5c1104003a840100804b629f,
  0x1166d1298f28ca128961359b11140004410a840301001a8012598430906808c450707b98d2d0a4251dd4353d7c0c4450001208c911529523c290954f1ec00b5ea000aa10040304810044232456610d12,
  0x9b4a3284a2032335f0bc31cc20f446741bb66c9c11800b5c100480c1298f585460940c00002a80114608200002a811620000041641f800a8002a840104410b5d10a7c434480c090681c966350ae1e423,
  0xb5cb52d400b5cb42d0002e4a3288ba9c8f7908c52fe4631800b5cc82fc00b60d32e800a7ca228800b5e9f28ca3000039a4b900011548a0002a00454224800b5c0f03c00701bb3088e0029f442d72b823,
  0x98c450004315c75090681c84572c7e05080208ae338462b44a63cc610c000481004548318002b8571d4241a072238a803c922802f0ba6b5f98183420088c6314bf322462c8ad68cad000b42d62e32000,
  0x56112000020111e43c0004811545070000f128270a81e3bd7c120fe000044a0ef002a1041553b000b5c0d03400006a100df33ac004441806000a8410558d60000100d2e34c000040400d2d11800006a1,
  0x2ea7247000b60e83a000444e0380008b230388e2000125311b00002a80117a11a000119a1180002434c0e35818034461a0773ac6f3190763c330d10f0be6b06c1c449161b0ad45c0000aa045d16002a1,
  0x388af3741b318340680d63c7787cc872c8e3d4bf310f2749c81fc83284ba91a72270f76fd1e33d004210a761e44187f0011033ccf0025f9750b47800a7d10284a1001113d4f500001a851344c00a30e8,
  0x110014050001a3181841c3446c2c4702f03c6f9ac2e388dd3800d63c77321cb025132bc8e1fc973d490254bf31246731c822c7c2864b9c89f24ca4478cf40108965e342c7c0001841c2f03c6f9ac2e,
  0x37c93002d8444d2240000401159883000d60602434c0d118681dc6f10cec3ac4503cfe3190745c34209184681a0bc2e46e6b0b01b448e23811c1f116014b744cab1fdc08f9c22787f000c13d4ca74c7f,
  0x1a077358a43ac1b1bc8372c1834c0d116662002606a6b349160140e37d1a0fc340b97e089003d4ca920a62dcb86c8df00110298a60011c7023e3d900000117acdf00010844d200090380936a0a400111,
  0x60d3034461a0771be6b3480b63d13029250b9005f8224a0000982a429170001253d0a00002a81e9418000a02b650d20d08700024118681dc6f1f4a168da86a8871f4006c1b26b07d1f4001fc5709046,
  0x5f897000b7395062fc8b220892d418034461bd07316464291b0fc2f208970b26b3c92702d2a44cab4ad0c43508778970025b981034ac00004034ad2a0000400d2749c00314bf918c500057090eb06cd6,
  0x63d2a44c0a304ab2092574cf23743326c9c916434ad0c43508794880007f15c243ac1b1a06f20dcb1f4df11877358a434c4510ce52dc892208b21d0645d283d49721c0034cb7394451bd0625c2a07831,
  0x21c8822e6b4a00b469130287d000180342b0982a45c8941c1a0cc2f2090f0388b0001204146224002d4452fc8822488000890ac890002a45e4b3e889000bf3d457090eb06c681bc830600d11a6b3480b,
  0x681bc241144634cd61dc7d08c29094885f97c0a80c3300c0000d0f44421c82068884283122000a8140220000280e1fc87000044847f000d606024118681dcd33ac451bc431fc5706c8372ca437c7d,
  0xa60a400002a826426c001a06f0908825c1c220000416725c0000dfe2200008c91032951a0541bc8f09489a5a970a424034721f58f5f17d220561f88b1b2985e82e1f800a80100455b22c00010034f07d,
  0x3c9ba6fcc320c0000d3837c00034180681c200827f40b02913220000100381c7e0000c1a0541bc43090231ec91a569623e971f888060a43317e348301ec0000e0a348000f42e330cc0001252ccc0009b,
  0x1bc243188325e6a0347263e1e5f01b07cb920c001ecc6030681506f10c24061070cc340bd7e07cb93487e0347763c8820c1b1e61f15883000243480d2e51c1a0541bc839adcb1580f37e0c87c0e40082,
  0x4688820d8f49c920a03b06d0f46c970141a0608044c08418001ec0c0903220c88468a4a5e9624422084d20340e49d0f0a032002a0040114fc880000100aa1a81e620c001a06f20c320817e0c8001ec68,
  0x681bc2410c0c1507b0c9060c42d0b96141c182a09772c1946c280ad8d030000c87b030681506f10c2420c882908fa5e9624422084b94180601c5743c1b0d09741c18418004400701c004400601800,
  0x59070bc2e1a06f5f81f090b905c5703e6b070c60d07563c7287c7915912878331b20d72cad208143b07c1ec00012081b00005c571d4720586f72c840c8461b043000115c03200111058160011105c17,
  0x77e583b4ba9d9e2360ff77497001113f4a8002d8444fc27800374e02bc9725c0005c5703c6f9acf52fcf2311c8478a12e8cf4110875a603dd0b9d9db36097000c52c884000b9471c070a3e2787c0000c,
  0x15c75090681c80f0586f41c79318330d02e0bdcb63cef5fa0d9ac6c8781f320b9470e261c1c87c564487b37c7c210820509746c79000bf3d4e005c5703c6f9ac16374f225d13304ab4ac9e434a897103,
  0xc0906810c1715c751c8fe1e42508d77058cc1103d0a57803c971bc56150d437cae0209e9b6322a2d128cbab5830b4d92b54ad00004480a8002d8b389e0029fb3497000d335887050821ec0003017,
  0xf444248d33587b21d1b2081a03000a5e962480015c753189263c790006f1bc001bc4558695080911bc00030241a04305c571d4720586f3f87908c29095775e03d110cc1ec54158ad37cd46ac091fc6f,
  0x3000048100456512c000481112c4ca4291a4e950741e8681d0000c030001a00c178781cc8b0907601c6f03000008044d06f000040093209000090680301715c751c8431bc83290fe1e4230a42524577,
  0xa02b5ec4f0004c0a02b6384e0006f08c1e07cc60847e1305d0a02b6384d000048244c0000c1806116c6f12c00a7e89114000744520d61a5420244200000c0744f14046074000301d1544d1384612c51,
  0x78c6088211f8680001d030071bc4d2445011892a669aa6c510a0340e18a144000301d1184d244921be99a6a9b131750cc2c6318a09c510000c074071bc0615c171945d23c4e13e0c10036224500001d,
  0x5a0d4002d8a14cf002d89e4cc0008931400080893182522400a7e842c8000052c2b400a7e7822c00b62bc1ec00a7ebb1c8000113714400074071bc51290681745023c4e08c21318500001d1189224423,
  0x538c500011540c50000c07420142bd1c87b2446201c5122c6f0185705e9ba6a99248ad2c8c509c2a359741b04c9e80b0a4cc458d83501922c0004554360000801d0a8475d17a9ea86330cf350d600012,
  0x2c2762c000b5cc9324000185705c0d358dd1480b2b4ec0000348cdd00012854d60001285ccc0000c080501880615c7201ebd1ec8b3144c8303622c000801d05c280ac290d0385d0d85e8c50b41b0e418,
  0xe6042c0a32d8b1661a02a4a900002a81e73b00003020140620185705c0722c1e07c890844c0a02b0d1831b0cc0b4ec0e6042c0b62c59a36493898cc00111364d9002d72c4b1002d72d8b600273894c9,
  0x5e8a90000c08050188071440615c171c8cc2a6bd1ecb02c50f100362d840002a00413e2d8000091f2c400080280a4b02c000a8011504b0000200740615c1701c2307888468210210f3b0280ac3460c6c,
  0xf4000414a3fc0004011524fd00010514fc00001a8403454f7000120456f3b400080230786b33000048118686b00020030071d86b1d06f16c50188401746829299a6a9b2a47e1303814000074210d833,
  0x3307201c634109a8303739ce700106a30e73a0902ea4739c00b611139ce70001d9b635240ba3e0f091dbe3d106001113d0f4000200a02b0a4383606b2687baf49a000125a504000202242a3f0fd3fc3d,
  0x830cf0bc662c92a161085ed0ba2d06002d8a290b000115c9080001d0600d3dc0615c1501c370d5790d28643ccf0bcb25ecad174583a104418000751c9b6352e8f89c8e80000c3b418034f70185706c15,
  0x4345842e8b5e57b0bd060001d3b418034f70185706c1505c3d3304501d0639c9b1550c4345842e8b5e57b0bce7000024d50d002a00455e430000301d3b418034f70185706ccc1140739d065e834a190f,
  0x11828a2c2742c6b420251c0585e03d0000c0801d140cc0185705c45034073b4183dc1506c3d4186519062118681f915160a40c1085ed0ba2d060004c1f83845400074503304501c0639c5a1a49b1550c,
  0x178000800c0740601c4515c1712c3d17c5e1e07323c9b1bc89198764310b1407e0c0225ee8b0f400074210ce8b5e4500000c0801d01c4b0185705c4503450330ed418183dc1506c3d2a4331946418979,
  0x13873014282b57d1d8cc148d609878419087ed1e2e0db8a5a624c700022a8bc9347800378dc8bd080001d695a7688864180028c908b6292e07800012874760000481473000044f4700003d178781cc24,
  0x49e671e0570b0135d4fc1681b2850d6ac5a000024cca1000040091d1e0000801d3b4cc0a02b0a579460342b8fd9b4a3284a26d590368730000c0801d1783d0907d16c661945d23c705b85705c8963ca9,
  0x1c4001c0f08f070001113b870000d936e2a168000301d1783d1c07119074330ed0587316866284b233e865e97963c4222442000034e8a10000c0801d1c0741c45e3b416330640f57d63c8909c2a12847,
  0x24000b5cc731c007bcda038ee000117b4da00001a8403450d900001a85f22ec000302007427108631a45e6143a1897d08cc6084cc1d076168701c4a3242739c473275be1c400b5e9f2ec730001da3250,
  0x2ec520899f69a5035cd52064f2663c3e8f8928810000c0801d1c4421a45e3502718d850e8625f423318213307413005364151e5070bc5703c76070da2b83b3b82228c902ea738b67131ce53d5c1928f8,
  0x1c400380e58a8d50000c074421a463354e3684990001d9c63c380853e8f86924a38c850000c0801d2407110869178d409c636143a1897d08cc6084cc1d04c014d90547941c2f15c0f1d81c368ae0ecee,
  0x1a45e6143a1897d08cc6084cc1d23f8f241274810000c0801d09c4218c69179850e8625f4233182133074130050883b1d87141cd42ecd905452070571e40f0bcda3b8ae24081214f5264d5928f83a9b9,
  0x2a81f526000440bd240000740c08027108631a45e6143a1897d08cc6084cc1d04c014220ec760f418068d5364822b885928f53ea3c214000301d1086918c623e1b970498214000740c0802710863,
  0x887e0ec760f41c3b80f15c1747815260a62e0cb9d89944c5a1c2442765e4390596899001014265a2740002082378f32649d438d09850240cbd28ddd768a726400a31ca2f400b5cd12740096a6240899,
  0x108631a45e6143a1897d330526202608cc608474130050ec760f4996acd920819168703ccee7500f420571c000074200308520427108631a45e6143a1897d08cc6084cc1d04c2407116c551498809805,
  0x2664d2dc850001d030202047116c5509c4218c69179850e8625f4cc1498809823318211d04c014220ec76214703e09f36499064ca3b80f15d1e2e0b793470000037b8990001d03020214811c45b15427,
  0xc074201086918c6217827614760e83b5f423330c61d0220844c0147116c5514988098811c085228d938e2a8be2d2307000018064ee2280003063130900146203ccb15d1e298e32e08a365d10609c,
  0x74421a4631883d1c03c0797d5d4470f9270f00003020074711c0421a4631783d61489318230943c5e2c01d0812143c0029faf885002d8afc8100003488740000c07470108631883d63d7d0842249c71,
  0x2148c000037b0850001051c100000c0801d0f028108620f57a1c44b0148100003490710000c0801d0f0280f5270a42b108691881605c570f8a003c3f498742b8088ce5630a321c0000461b0f80003020,
  0x11c481c0810d03f3f41026418232c7241045d01414c6d2151206c700000c0803c0a4281086918c621783d23090410990509d2165606c3e26400b62c627400a7ec5264000496d240000803c0a03d0701a,
  0x250000301d080700f0380a4880b02b10869079740c4fd18c5b12c6d0148c040990601c3649d002a0574990000c18c6205817364850708c002a0580850000c0801d0783c0a42b0a0421a4631885e0f527,
  0x3020074700f0380a4880b01e0ac28108691885e0f494058173b4d415d1203c52498ae8c6323a4940000c0801d1c03c0e0292202c0c41e0a0421a4621783d040183b4d4050827a8ae022338c65625232,
  0x1783d5ce860fcef03c5705c1b2501933c902c8532b4140000f15c17108691783d350d904c0b20094000201c03c0e029220310acfd0a0421a45e0f49d25047128ef15c1706c10060d43641402dea05000,
  0xf0000803d0f0280a4143198f0d03820527084140000c0801d0f0290ac421a463078700e0fd2202c5d01416c4b1b405230990641c364140000c0801d050700f0380a4880b02b10869079743f42818c62,
  0x496300b85b0001d0517e469180b5741a8675b04b000200a0340e07110800080290950a0fc000306117c6d2403d0000c08061180050f06f9b1160f45c0ac2902eba1b01e084c60f000b62b90f400a7eb8,
  0x643c0fc3f000200fc2b45c3f00020074140f4f70343f09c1e5f831120780fc00030f703461180890fc421d99117c4b16c3f0000c080140358f1846008c210887e1b1271940f0a0578311e644b82dd1a,
  0x511a180611300d16d7d078da03c574951e0b8b78827517cbf32a3f1c0000494d1a4000301da2061180052c84c33c210ce8717800030651887d16c00080280ac293f4420d0382c92733c21a1c4b00018,
  0x94312d83f0000c0801d06288184603dc0d0fc4b16c7108c255f58f2d88904031040000803f1c4c63f42a1c4000301d080183dc0d1805b0fe8812c6163c5e5f41e084221a44c6ac7009871000200740c,
  0x3204b0006a164cc15424150810000c074141857d08c608783e0ec6a6107d0000c1c410184600641b0f0571d45b63c4287c3c0001d0502003010060890fc1906c3d15c8f1d4fe18871000202242a3f4ff,
  0x40151c4364544e16454af6120783935810000118705e00001a85f4168000301d080140f07104018a20611805b12d8f1797d08c1e08422131271f87d478816103b9a80e2dd1a1c22e45c2f3845a49597,
  0xc0502012c07180611bc5c0f018035ff9a85a1c8061c4280ac29104383605e1ec527e80b04125020511a87e086bd13c1000014030200ac4b01c601846f1703c0a45e03418168520a0d81c87b01857,
  0x741404061180651885b1a007034a41bc4d1708f138890cd07110d25f8300c000050200740c184600607112c0601c0d1be6a0404c0f0210d8652c4680b6995d69ea6a9da70100000c184601320c0d83c,
  0x1d8f138000808912c31220b60944b0000c0501d080890782a0c0101857c5f84a1706d15d0d5dc05094d93f41b12c000801d050362241e120475f0410001d05020084330d97d5f029121070d80003020,
  0x801d0504e12c30040611046013c0601c6f0f05c0ac345f9071c43c0001d0801409c1e0c4912907824806034511c4000052f144000742063d7d0a03849c4f0000c0801d12c30040611046008c291317d,
  0x404e41c4b0d030184411804c01c221f8811c40f0106c024260bcec010000113601000030200503c078101390712c340c06110460130070887e2058449c3b63c5782d1e038b74682f1b2302e0710000c,
  0x3bc100000c0801418460040301044b1383c0782241c7e0d04c6180501d8f49c816103b0105f1706d0f4d62601c0987182c0e2087006804000140740503c09368ee44cae3388e6e4fa1c400030200f01e,
  0x16cfe03c61040301706c1e98f124c61f92708c590e9750c0000740c080141540405c571d4600905416c11148612149b3f816620253190763c2e878d59d4fa3d63c0c000a801157c11000201d40f0a02b,
  0x74a9224c60581708c44448325dc520c000030200501d180610101605c9715c7516cfe0c036318230a425111785f6d21b6d15f89e124740e97519c11164432e4763a004000140800c0740405c571d460,
  0x29299a68210002003004074140c065190682903603462a6e9c08433a75790f03b0b0d2084000101d5ce9e0f0000306416c36000300c0000501d080300784811d7c0c000010202a430318250c00001014,
  0x3bcd902c3d000200101d5e427ad0890cc350f57a0d8330029fac83d002d8acc33002a0570300000c074200103019464188361180601c4515c170846f158584308f42c891402100020030210c06519068,
  0x23845001089ac443ecf395ce439a2f110009de41398f99d84400014030d29a8660689910c000500c01c0d34a6a1981a9b0410001d05020084330bc2e5dd7e0945f1609006a6a0343613c893f4270641c,
  0xc0550f41e2241f08c2f0b8341043663c4312066158582e4111781b12400050980c099068458300511c5f88019070d912000050479d4bf32a3f11c002d4b78b4470001d0501a8780f3204417e731ccbf,
  0x12c000104e8106a026001400000e03138000850d12c1012c000850d1fc0912c0003021010661587e6318a1dc3562c48000140840408107060890c05510e16034260d92763d8b0a048158430002003098,
  0x430890cc2f0b8345f82307ccc1798d10435091936d83000004030210cc2307d890d58b194641f83300020154302603d08c1e07c89124430b44812c30000210304b194641f84b0000412c0501d8f62c50,
  0x957809000084140801d154300581715c750403609033044fe1586e21443068090e90708c255e01100021050571d43603c2f0b8a83be1e0e83a000024c04300002a81f60cc000801d050550c0531488f,
  0xbc2e63c4f87a1f07c1a208ae0c05f174d237cc823a732fc300002101020074140901715c750d8fe3198f05832448560421f1480f2366b1641c2e43000021010200741715c750d8160c9121485604023,
  0x2e51c3480d11cdf8308e320bf9cc3a0001463c3501c0d1066c34a6a3605d0ce773ecfa9083300014398e58c0330000c084651907e0c800080040841d050110581715c75040360c8fe448561482441cc6,
  0x3e4450001403e0c82c449dccb32a4211000050b72e230110002403a1744103e6b070431d4441143a00003464450001d0500f83445320829ccae2fc8e110000501a1121e10c000520c82c471040007414,
  0x124000c8890cc3a10c000e83a000140e85f1120d9ac431243a0004903449000140101d208802b80e9b20c07019238b9364c4165b76f495124000520d9ac4387e6c114ca9dcb78ba30390430001490a40,
  0x16c00030140101d0c0890d02e0bc1108c1f0c843198b9470d20358f284df02c4917c5812d002fcc48f5be3d84b000140121e4481812c000101d050d2034a12e51c0c87c9acc43881b6f4b52121e3c882]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x1603d240d80703d000125ac5b0000315800050df00c0d00c0000d3900c000501d0800c0b82f0c0112243412c915f97717c5d0946b16c5624843a642ca6985a729ea744b0000c07414118d31900d5f18f,
  0x6cc3e0f800074140c97e08dcb1f0b93485e460e22d484158000105f1745372d2a3b4cc2ca8633c4b0001d08014010210bc1112c270788f174560f4d34a80d02cef0f4000801d0445d1583017c5b5d825,
  0x1421387df904c3a0001d0100c0801f0c82323c30224330f4521b96e2b5cb014661343e000046258b0d43d0002007414030210c0110bc2e0f44b23d7e2242307c340c856198331106c9ac6e0f83300014,
  0x8482b099178503d3ccf08e43a002378e0be0f400074200503e07c3208c8f0c0890cc3d41c1863c3a09a169982d1403a0000c0101d0808f0c08963c1f0c8338100f10811164660f8230f5070ea6b0b419,
  0x49c288326c1fc8703c1c024da9982612c000842006032224f71a40d0998f49c288326c03c199ac3d0001d0301408004044591983e08c3323d070601f0c8302243a0180d15e049a8f77e8350b41b05665,
  0xc8499ac2d06c4b10c4802c00a855910c000740c050210803e08c3323d070601f0c0111983a0143d1342d9aa160342649c430a03a00014080210148912dfa02dff58c1b2a0570244d00021080320358f,
  0x80140103a07c336288f0c0890d44e014b90f80308d070603202c268582d12c4810c4988e242b00300014074042e8e16a2262bc490001d080040503a0f8030cc1f1380b6288f0c0890d4052e42341c18,
  0x407420030330c01123c8900d790d57a1946402c680f299a769aa70030002003014194641a0a40d80d0ec2c3480b0001d080040508f0c0890cc2307d070603e0e84e2e403348d30b448134030001d,
  0xb0000801d0502a0c57e0900002c11000893182402c0000c030002007404044300cc031740b5e42c09c8900c00080040740c085790a0355e8640d84601c581302c00020010030445d17c330781f6300b,
  0x6300d150d30b00003020074210501100c631881e0c57c13c37034d204800030040501d0800318c620442a078310917c17c4a15c2c3b41272c1b5dcfd09411000125c4120001717c180fc1906c903ac53,
  0xc010140481100c631885f0c01f630b90b834348471d80d63e0c3222b8b4e30c00003021050200745f18c62af44f0180d1c85734c7b05c533585b0982506cd80a0355f4300002008404050280d127,
  0x440307c2c0718f034d3348540b98c0700003020074040501f2e4230c0120440318c620c8544a8059b20c0700f9ac260bc7a62dcb61c2d34c4b07000030042e4300480318c62630760bc2e070449ac32,
  0x700003014084040740b0440318c62af44f018070347215d0d1447b1645d1508b39cc51b97d5d5880e4120000c0740318c6204412070300e0375f411000210306218c4f01cb90b0e89b0300001401012,
  0x3020084040501c0481f08c0b0440318c620a0100d12715e0441d8b01c0d05c184345182cf7174520b44d0c000030140840402c1100c631898f01807034574345105c591745439c401b8d60e58261434,
  0x168590611241c330bccd9ac02002a155c3300021030200501d0c003188630720c1d40f9b04c048113306a1b9856202d09a6a834180685d0c882008ae238ce3e9b9008000093100800010cc3506a0c800,
  0xcd8b0246e9981f00001a85f10cc0003004050550445d164020c003188630720c1d40f04823449070cc2f0b8139acc8208452122e8c0e40b80003004074140c003188630720c03c1208c110085f15055,
  0x9d4e58be2d2d01a0000c0501d0c01c0481100c6318a0c0081f150cc1a9850b4c89cc7331cbf700020002103014080040c003188630720c03e6c1301207c23044551645d0b816060190f4439ac150982f,
  0x3014188c818e75900b72ac1f31cc08bdcd0b82e001102942e001102f01f000014a4010000c0801d0500201c300701208c1100c6318854330761a852615880b4261044703e6a2281a0c8822b8ce6e4fa,
  0xc01014084200440318c6204823070300080501c1a154ad2ec591740f058180044316809028804601307c2d6111b1b81999a6b098010000c05063188c80b8bf304ca9de41298b707dcd8b8aa07c00,
  0x1e0910180d2480a0080003014144d31940a0000126c090000c00820194641a00300001290020000c0501d0800318863044010a81e0c4245f05f1744a154574345305c0501c905dd8f094fd0641b36401,
  0x1c8542698214839358160000202c01080210a078034340a507060f71e4382c0f43c4f6674120000202c01080210a078034340a507060f71e4382c0dc24ce1664110000202c0b000210041d0800209c1e,
  0xa078034291e4170d107061fa3dc1b0ae6b468ae0e0a22e995648869d8c930e466f09c068000082002c0400c1d044340a507699a936c19000210042002c04008281e00d0d02941c183dc7906c1002817,
  0x400a0d0380a41612013028000080b0802100404024140750f0a078034340a507060f71e41b0400a468ae05cb004c380ad8a6245d14a6b849fa0e4087e01928c1a6edc230c130000b08401080140081d,
  0x290912480c0180d144060001d0818f1e17d0a00c0000c01c0501063198a10100002805014000280701c0008401080030240b0080443c280e034044129d00a1642c6280a00020084010080b43c281e00d,
  0x5c0d000830340e49d0f0a0070000702c05108050000702d8f0580004c120541500010029ab04c0003001008790480001c01084780440003001468100000608c0c000040042102c03018060001d08014,
  0x9aa2e03e0d064e5028000802b45c19000170542101404080100361299584098081ba660600004001058210140c25817000010841001012058030501104c02054059d0f68bc0734a720ece346c0e00012,
  0x20034010541704004008056166517c08848ec098080000108403058090501505c200400734a0b1740f835f7098083740c00001084040140a0400c02411058030500d01e2f2ce2703859174180ee0b,
  0x40602c22004000042104009050110480205403010160141301c0a38408164d29c83b3d91b904f80040002008000110303b02008]

private def cert : List Nat := cert0 ++ cert1

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1.refute 10 10 1023 63 743 60 0x300002ef480000b8d200000000000000000000000000000000000000000000000a9520000000000000000000000000000000000000000148000000520000000000000005200000000000000000000000000000000520000000000000189200002e24800000000000000000000000000000000000000000000000000000001953000000000014d34f700000019400000052000000d480000189200002a5480000000000000000000000000ff89e5b6000e680d40000080008000058000b7de9220040000000ff400c3000000b3ff60e0801800000f07943717000000eb8aa0320000000880c0a70006ad008844104004a0100040400200001c804202a8300000052056e200081c000204a00008fff2504de00018fffc0040000000004fda84800000000bbef9400000fff3df9ff5f9380003de9ff5b000000e25601ecfe0000ea5601a8a000000010001c4a700005111d088400000000000084184000010001200000010e3e0ed872000030e3e0ed87200003010000080008004cdc0c02c6780004cdc0c169ef90004c002000000000006c0a3ea5024000ce8a7982024404ff67ef7ffffe7fbf693fbbfffeff60953300000150846048c700012a _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1.cert (by decide +kernel) a hF hC
