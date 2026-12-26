import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1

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
  0x3bbef3bdf0bc3f1000ee0711da4af0c00ee06ff0800eefbcef7beeffc08dbc1003b914bc0003b9137bf003b912fbe003a209bbd003a20a3bc003a20b7bb003b9e87a2e8800e83b8e87a1003b8e83a0,
  0x3a7d0003bbef3bd74dd2f3bcf003a0017ce003b8e80e8f3400e8bb80b02a09c701ce54f3000e80020100974fcb003c6f17c7f23c98e7ca003b9147c9003b913fc8003b9133c7003a20b3c6003a20abc5,
  0xe97a1003a2ee7a1e93a1003a2ee7a1e8fa1003d5f5af3f5fd800289bbd8ff5c00e8954f5800e8955f5400e83b83a3adeb400ee072f5000e8003f4c00ee3a03abd2003a2ee02809a499506ef4400ee3a0,
  0x168f58e339f7bdf003b912bde003a001fdd003b9603aa003a8eaba800379ded4bf7000eb7c2f63a5f67dade7db003a24d7da003a24d3d9003a3e93a7eafa9e9400eebace9000eeba1e9ba3003a1ee3a0,
  0xf9400ee44f13b76de4bbf9000cf3e2f8c00d4f523d7e2003a0483e1003c2a2461ef3cdf17cff43c6f47d4eef4c15c62eb7ddf7c489647df63a53f3d9ddbe0003a03f0fc003d2f53c6f17bbef63ed55e5,
  0xf5c61d33aa15fd2f4fbdf2c7e95a9110c44523e0f7c5a759fa087e1f8c0e0360bb8dd8592e5333e552f782ef0e5e7e66699f8656400313c557bf98005e5a2c5579000ae2c30ec3800f9376b28ae2c30e,
  0x13c4e01c087e9d8003b9e804f13805019fa75000f1bc5ef25804fd05e400e882d0a02674dd47481304c00f33bcf2bc2a2462f1bdbf37c5f3fd0f447df53bb964488f459f73daeb7a4e97a3ea3d6f56ef,
  0xee747d344afa000ef3bdf143cf47d2749d67540df9c00ee7a0ee1d47604f13bdf773e5f98e98dc3c963e6003a0773df00dd57ec0df9800e882d0af0ef9400e882509b0ef7c00e81e477004c3800ee7a0,
  0xfa7ea00e1003fd11c8ea92a57cd86e3a07ecc25814c3c831e8053e9003a2e83b80b428099d3004e8772493abea003a2e83b80a82d0a0261c4e974ddf004e8770ea047e8d1de01d0530f24ea2480fa400,
  0xdd37cdf54b267762c3ebfb16920eedbec00e89555a169bed69001675af8fbfd86fb00063589b8b8f59feb003b91284d1305814e10d420ca24f1d4000e8bb9e83b80a82d0a026f2c52138508e63d13058,
  0xf47e795bd4f487f749d5964efbec41f75ed7940f7b400e83b8ee7a21204511be90a82d0a026f2c41fabd100c7292b4c95c6e1bce81304d1f87f7ea581283cd42488fe3dd545b1585e1de89f71355314d,
  0x8f459f73dae97d5f5aef59179f99edf9feafb3ed5345d63774df6ed52c995aeff59000ee57ffb400ee7a2ee06ef302c0a84f1bd49de7e453072977ec003bb1243c8ffea0003c10c49f33c6f17bbef3bd,
  0x3cdf17cff43c6f47d4f0bccef3caeefbda246118b4c15d64f785ccc579f9bea1fa56a4444f8164003a2e80260b730cc4055e400f33bcf2bc2a2461f37c5f3fd0f1bd1f53bbd3057f6c7d9644818bad,
  0x50918000f6eef55ef7bcf2d4e52377dd5182c3e072b138b17a46000c671bc50ddf8000bfd4adfb77463db003c8deaffbfc00ee44f13b79dd8bcbfc00e812148400ef3caf67dade6190019a6899f865ed,
  0x122591fe56113bdf49d6035d511fcbf752181739b93db0695e463e42b517e2d18003cdf17cff43c6f47d4eef55123bc9647f95844ef7d27580d7574ceb7c2f33cae8fa5e93aaf5521ea2e457918de78c,
  0xf4bd4f0bccef3caef7bbf2c6118b4cd545712047966581fc8195a91a18441705d75a380380d151d57b518cf4213da05bfd4252ac8dd77e2e118003c2f3219eb7a5ef3cdf17cff43c6f47d4eef4ceab55,
  0xe83b8148508f283098eacc3ec003b9143e4003b913bdb003c5f3fd0f1bd1f4bd4f33bcf2bbbef74c15c58d544811e599607f204f295a91a1844179d68e3de15339d0821e2c0059077f37c5f3fd0f1bd1,
  0x95a9011054179d6d082146000f17c6f47d4f37cceefbc127e7d4efb1e659fc000ee7a2138509eb4b0ac25fbbeffb800e8ba00b02b01c08005d9fbc00ee3b9e80ea1cb4c1484e142057f404fb800ee7a2,
  0xee04b12b380a02d92b343a742003a2e802d09807005d3a4000f1bc5eefbcef7d192bd459000f37c5f3fd0f1bd1f4bd3f0bbcf2bbdeefcb590774620ce2fdbf93ecfbb36163dd05353fc203122581f8f2,
  0xeefbd8db4815fd4fc277927e8cc7d01eb8bfc64c7703c7801177bf211238d2000ee44e16a12fc800e8006021dcfc400ee3a03b3f0003a00078b003a2ee3a00b42809bcbcd6363b007d0b42003b9e8ba0,
  0x1282c0a8273a4718e734138073af35d442dfd400e83a7fd11ffd000ee3b9e9db3659985fd80ca7f4003a0ee3a20a8283a5dc0142d099d33a0ea1ec7c9365e11047779e0047f3003c1463ccef3caf1bc5,
  0x14e8f8420ca24f1fe000e8bb9e87b8e83baebfa612c4a0b0271c470d44743af3800bcbeb953eb3a9eaff7003b9e897f54d54b7553003a2ee7a0ee04b1282c0a8e91c46e3a35104ff6003b9e83b8e884b,
  0xf7de0ce1162f0ea04612778540bf592437a158579068f0e87c97c2e96e4320053a1916003a2ee7b8e80013a44a09c2ccd04c0a9dc3a80512ff11c7f28fa811205e78611033f9003b8ee44c12c711c058,
  0x771de78338fe33a844ea040440b448538548424dbe87b5996abcf91588d032c8f942f1fe8881875632c00ee0711c20ca24f2fe800e8bb9e83b81304b1c470de44a0a82c3a427fc426d463c1d0eb13b76,
  0xa8e9fc4711c0010080b031dc779e0ce3f8cea113a8101102d55448152109347b23ef3d6ffa1858fd5aef223a9003a1ee7bae83b8e8baf1304b1c470de7a61282a0b0e909ff1ea7abeb3ae0040202c0c,
  0xdd8f52ecbc9437d51eb9b3c9a37718c59b868a1e114007117a5ef19c6e2c374dd003b9e8ba0ee04a09c2c8e84b0a8e91c47032d54e47a9748130175174c7454ccb003b9e83b8e8954128270b23a1304b,
  0x1ee4ca3c57fe44558d5eb9eeb3158bbb68324013003a2e83b9ee3f612c4a0a82c3a427fc4711c23a13379458cbfdc2d04fcb007f8771e0014ea045e1778451224dcea3d1ec0af884ea3e0c1d090d5459,
  0x9307a9344531400ee0711c379de94d11400ee7a2e83b812c4a0b0273a47104c2645b51cd0eb04c00e8ba0ee3b9fd84b1282a0b0e909ff11c470fdc2d04fcb005dccd1e03a811133f877b79111489347a,
  0xe83b8fd44c12c711c3791282c0a82704c3c317518f0741b8eb13b76fdfdf2f0ea9687a202bb96ecc4d813003a2ee7a0ee03c11ff51304b1282a0b0e909ff10982df2ff88f44e8fc56a41dc014ea74ce8,
  0x3c815f6209c998f63586b6415003a0ee0103a0ea3910242ab439000e882d0a026f2f12c44e43817d8bce4001636315eb9cdd003b8e83a23a42d0982874ce8004060473b7782a1124c9347a32c00e8bb9,
  0xee7a213c4e0ac2c0963736c001e883958cb00348f0518ef3bbef7c3f321904fd0e2fc6f15dcf4be8f3bf1fcfdef2bcb10c447824d044cb1ea12fc94237752f8ffa1214a784e4030105d9778c22e36e2a,
  0xcd73b00d7b003b9e884f138290aa374582651c00ee3a045b3e3b757d507645800e83b83b809d5f3b3b516003b9e8ba036dd47604e393e61342879004025f439000ee7a2ee04ff98270a3579747339000,
  0xc432a035a248780d26a39000e8bb9e83b89e0e81bc6e391471344f0a8291397b8dc2636dd87d1f5024ec06b541c0ed7edeb0702e7e1ee16431a035a248780d26a5f400ee3a05ececd534c1c17b003a0,
  0x1e2808b800e83b90040801c50145fa8b000e8bb8ee636d317b094741474b75000e81f47cc055f400ee7a2e83b89e0e81bc6e1384f760db390290a9478dc4d0997b5f403010e97e9fb3b00ed51f87b859,
  0x136374582675000e8ba0ee02a0a4e49e0e81b97d3a67e7522c8b9d4003a28b8288b800e8bb9e83b80a829392783a06e00c043a67e145fa7ecec0140d03b547d9f87b873170310ca79d68770d2859a866,
  0x3a8078bb36c39e414427013577d04d5e400ee7a0ee0088b1fa1317d9f8e98b800e800901de401c00ee7a2ee3a0392783a06f1b8290a9d414850d4683098283abcb81407021d975000ee7a20a8297504c,
  0x3a0e45e42b0b025fbdd48b8098bdf300ce9cca7e14403003b91304d8de051422f003b8e83b9e89d4cc5d9148ed00df374c4c0a3578b800e8005019d975000ee3a2e83b9392783a06f1b9d4fb17997473,
  0x3aa36a0c711da4a9f8281333e8e800e8bb80942c0ac741d6518d800e8bb9e83b8097ef0b02b12c4a752053b804027cb7f5d90a04c3b7578bc00e88255e400e882b3900000c03003b9ee3a0e8a781b86f,
  0xf3732fc33b3b7d394846111e177c0be4400ee3a03b4ed0025192b26cc800ee070c9800e83b9e884f138060142b0b33bc6400ee7a213c4e0ac2c45a78003a0ee3a2ee425fbc2c0ac4b12a2f008e881406,
  0xf23dbe47bc5e7c6393a9fc3543b7abc9b32f2f19fbfacf7846cff5a0700d1260e75c580cf55754770de5375400ee44b12bcb8144e13d7beb000ee073eac0010c44d6843001d974fd3ea400ef179f18e4,
  0xf1fe7753a994fddf6e05c6400ef7bc92bcdea754eacedf45da0cc1c75e53003b81ba3a00003ef8e4f19798ebdbf2278c67bce47a9fc354ccb263b44395c78964467573f7481c0cdd77540000e3aefa78,
  0x346d8344005558dc36f8f570a003a2c2af655555003b8e88711c1344d7794d400ee071cfc0010fbcef5d500fbef7b5ac6726f4290cd3c7d63c5773cef49d3937cdc6400ef3bdf2e4a95e3af34789fa59,
  0xb82b14df370d278bf345675aede4752561afabdcaf2fc00e811d47400f3555c298e624afc0b035956831af3ba4ce2fedebe9252fc00f36b940497c28d159d6bb62defb70d002fabe4d0b600061d8c,
  0xfd3d202fcdcff26f7b742b0b82fd00422b927af06e1c13191d495cc31800eeb9f73000e0384e08c631800f41d0731cf8c5c1003d072db87061f6e000345556258dc0d655a2efbc00059d6bbc2de618d1,
  0xcfcaa40101491ccf5bd5bbedb32add2a800e6b9972dcc003cdc98d1537c7ef935cfeb92cc9ebc0aa7311d61924be0af2a80047524be9240033fc9b84e09655a0ccbbdcc00054df54d1f00af1fbe4d7a3,
  0xc9bbdf2fcd02f32f1535773f1e8fce047f8785e01214b5243cfa63dcea48d577c93a3ffd00a1507c8377da3cc6200d12a925492fc59568336ef2a800cff26f5bd5bbedb63d24003cdc98d11f3c7ef935,
  0x3a0ecdcf003b8e8bb273000ee3a2ec531003a24c524003a0ec0cd0014c5377c31800ef3bdf2dd500fbef7b26f4290cd3c72a9d3f39d2817c5f6f542a800f43bc00fdea41d5cd3c7efb191144377b3f,
  0xc0fd1eafd2de5d22e7d3def50152462a800ef3bdf2fbef7bc5753a9f7605f6f5491fab1537bc093e547d5e2303003a254551003a5334fc493da4c778b15cc265cfed9d08c702003baed631003baed1d0,
  0xe88fe4d3794d000ee3a03af84003b81d782003a002780003a001358003a000b50003a0ee351ce0ebc6400e8827c340075403efbdeef7bc10fcbc64aa92a578ebc2f37adedc78d4a7e96449f1c4131b73,
  0xc67cbf7f58fc79ff4b82e01e1049deec35a7803a0925a2028996c530bb3cec000e0bbe45b0d11c3c96880a2453cf355eb3b0001e1d64f7eb000c37cbe0358f78541561207c12781e111c2f91b9f003a0,
  0xe9fb359561e6936bbdcbae52ee64af4b800bf2f8587b3003b8e83b9e88ea47d235fd54ba2f3b74ca48c00e8b5709e8f167ac59d59b76deb6cceec800f7359ec400754aa00fdeefb51e123cf23db45b0d,
  0xe8fd2e7fb00bc487781f081e00f25a2028996c53cf3554b912472ff52d49df48cec923e9f99e692e0017c5c5cb86f1838b99003c8efa8914fdb45848d5780cf134e8f0df2f58de7b152d49233b248efc,
  0xee04b128083af3ed44eeed000ee7a2e80260944b1280100b38ecc00e8008ec400e83b8e88713bb380982d92bb0003b8e80eee640000fdeef9d52aa3cf23db45b0dc6751d4358e03cbe0a3ae13f14d3df,
  0xe6af85f17163e1a86f9737967003aa567e1b9ae5c1cd334c00ee5815640059d59b7add33cd4c3cd4003b9e83a2ee27813c4ace3193afb41d8270aa541cfb5d4949f9800ee44f13b76de8b3ed400ee7a0,
  0xcfe54f483ce65e2053b1830539205495c7f8ff5378c16f33ddecf4cdf77851149f98bb29f7aabcb8350d359d2fae087afede3e4ef77cd3003a03e4f9002bffac9de3ade003a24bd2f003a359fa759c00,
  0x6599785196002afc96deb9998c72af003b966198003b965ee6003b965ade001a067d9cc7aaf0017c5c61a86f1d37a1a003b9e897f5538359c004bbc200fdeef9d52aa3cf23db45b0df0c2fec384d4847,
  0x78814ec60c14c478ff5378c16f33ddf0fb3d302f95e481fcd352d39debb5dd967ae0ba2dcbc21eaddd0d4510a7fae1aabc9d558f9bd18a63ee221c00ecd9677f253bd9fe072755956003a0ee3b93a9b4,
  0xf4319cd78034c002a9d500fbef7a3cf6fc845b0d4bbc2cff99ec3ddec784d4a5411c3cf49e20520c14f53cf0879647d3de8ed005921c004bbc200fbef79d52aa3cf23db45b0dec384cfe54f4b520f399,
  0x916672328518a7990c800ba604b8002a887f1403ef916f1dd5f78d3f2326cffd0c6751e023ae12517f601353d207dff7c8540bc34d675a0c031916672328518a8290c800ba604b800e800635000d333f,
  0xd280d68300c64599c612327990c800ba6055800ee4521433851000f7b84ed27ef1d3900087f14aa75403efbde45bc7f20d34ba7ee0a3ae1251ce399d63807f601353d207dff7c8540bc34a035a0c031,
  0x80651353d207dff7c8540bc34d675a0c031916671848ca0a432002e981560012e21fc52a9d500d3951380559560012ef6c87f14aa75403efbdee6758d47828eb84d5e51f1dfd804d4f481f7fdf21502f,
  0xee0762a80075403efbde2a887f152e559974e5446d358f1f3421c00ee7a0ee050510eed47571d5b400326cffd0d5f51f1f84cd1970012ef6c87f14aa75403efbde55b26cffd0d5f19d47c7e023ae11fd,
  0x3454d2b2f0c289e25eb9278009525e1f21a000874bbd400fde2abbea0fc8f6dd5d4b5112443ef3bdfc3c5ea647cef8bf34543b7d377a5202cc678773de4332e64fdec8623289d4c5355800ee0744b800,
  0x97b26f428fa43f1cd1d377c59161dccefcd04b3c9203c31535935e102a4c8fd4b527a3318418337bdf374fd2642fc9e2adb8705bc7157ea02ad74443003bacbead003bacba80003d0c49b66f21f6f000,
  0xc6751c37f54d23ae13a3773f4f4bf727b5a7804007c24915de0ea5a2005896f3a0b8bf00087eec3f0f25b9688027800e882921c0075403efbde21caaf512efc351d4a83ef7bc10c49f6fc8f2d569521a,
  0x31b51d4a54f08aae643f0f3d2ec1db7881431800c34bf10c87eedd500fbef792e8eb84ec1dcce334f489e9275a7804007c24915de1603acea5a0b88096cc60004321c03f7bbe757bb8f3c8c9b3ff4357,
  0x9224c178cb10e4d20841990150000310c0000fdeef9d510fbb21e3cf20bfed338e6751d5f8200c002fc4321fbb75403efbdec34c6d6338e13529503f0f3d278de2050bf0030d2fc4321fbb75403efbde,
  0xf33bcf2bc6f07bbef7c35928ff43f3a40bf003c6f17c1ef3bd46164f4290f3ddcf4be8f6f42054150038b16057d23c1463bceefbdf0fcc867a3f1bc5f43f3773cef4be8fd01577811049e0784490f3ea,
  0x773d2f3bf1f0f82f2bc1f2e8f8407c1ec10935e111048fa4bfd0b55fe0c6003b81d0759d8bf003bcf2bc6f17c1ef7bbf2fcc054bff0bcda3fcff4fd0843d10380ff53d21f5d696448bede5f741500015,
  0x49e0784490f3e9930bf2108031689f614b524d1bf1655a3d7bccc5000c60552eef3bb8ebbd92bd0e13c6f15dcf4bcee087c1ee4d111de045e0127e9d0b5516118000154bbbceee3aef64af4384f1bc5,
  0xf4a4d2124e0f1e00449031bcef2bc14d7a3f3ff1f0f822ff4284bde15c581523eceb55fe756f73f43d41352f7dde0bb04c00460c60552eef3bb8ebbd92bd0e13c6f15dcf4bcef2bc14d7c3e084477811,
  0xd585404c0004cc50563aef7c54bbbceee4af4384f19dcf4a4d2124e0f1e0460c6fc7caf07cbf6c641863bfe83e940c6000c6f1bc5ef013f6fe48e63d16013000c50563aef7c54bbbceee4af4384f19dc,
  0xf2d9d5d97a890d1000c6f5559ba4c6003a2548c600013eefbdf93c9f7a373140004fbbef3bd4ba3acc815003bbef3bdf17c6f28154ba3ae124af43f1773cef48c5934842424e0f1e004413120c62fe12,
  0xef013eefa902e130ef91cecd48dfdef07cb824d146373de53254ba33dba7559ae6c232d10e734400eeb9e55800f053546ba3ded48e9f9854800e80fd4d400e89324c800f6948e8f98e9d18003bdef3bb,
  0xf4335f1e37cefde353f1a0f912287aa3e4f93057160590f8420eddb7840a02e1377c5a374c634417d04f639d4151bda522fa0ec00dcf79decb951800f054e51b73b1d41504005896abaef257ce7003bd,
  0xf13c1f6fc80ef35cecd4fc7912287aa3e4c16037cf1db0283b00013f07bbef3bd0ee3af0bcdeb7cfea7d0fc34cf1e37d53deeae83f44c6e9532f6b730ec0012413f07bbef3bdf0f32f512efc249ea726,
  0xe95244cbdab1442000c5057c404fc1ef7bceefcb0efcdeb5d4f3fa9f43f0f7605f6fc8d53abf44c6e9532f6b730ec00057c404fc1eefbcef732f503ba0f47f783b003bbef013ef732f5249f4326fc3a9,
  0x3761003c18cea0c14cdd003abc983b31415f13c1eefbc16059d4c92964dd37400def884f8dd003bdef013eefa9fc03b057c496435c0cd1003a0478cd003a5334944c7b67323173dd0250000ec15f10c6,
  0x638e7003cdef7bc04fbbea7f0d53abf75d4317c1f2e05eb4423b726ede375ec3b057c4dcc9433551f5521344dd2487812656b92581108576ae70395e83b4f1618ea48dd000edf77f0317c1ef7bceefcb,
  0xd5326eafdd750c5f07cb817ad1081596085f10ddf6ba50ed51f56e7336e0320c72454e303a4e8fa8484ed5ec5716286dd7772ecbc2c37ec33e02e4ab39c8f9643394dd75f818c57128319f30000b9292,
  0xcf539649230000f74c5f07bdef3bbf2c0f0633a8305332000f37bdef013eefa9fc354eafdd750c5f07cb817ad108edc983b0544930210039da112479585a1e2459643330000127cdef7bc04fbbea7f0,
  0xede370ec15f1353ce892244779670234658a2c350ce53547d5ea94c91dd7536e0b7c5a3cf7c63cc732eeb24800f37bdef013eefa9fc354eafdd750c5f07cb817ad108edc9a375ec3b054c03220e75c58,
  0x2448506a86320351125976878071d70f9dd3d8cbdcc94547d5486e7ea8e70680053b77df8bc32c00ef1e005658959de3d0c8003cdef7bc04fbbea7dd750c5f07cb814595ec5815ff0d53abeb4423b726,
  0xf13c1ef3cbf37ad753a9fc3ddd5205c9bab3b4423001aa36100601c831da14c4432049d4f3a3cc1a000c0f37bdef013eefa9fc354eafdd750c5f07cb817ad108edc9bb75ec3b057c415c5824849961e0,
  0x467732acb925155634c063aee10400e80c948afc300005ad5c5b2ea250005354edf8920001aeefbc04fbdccbf0cecedea78b8dcc5057c4f07cba3e0e2188aa279114f3cd4cf310800eec13ef63731415,
  0x944ec74ddf0040b7844610735cd05010400ee3a2ee7a0098700b6513b0e91102877dd302de11064f1f086118011d0721c44c13749a244a14e83d4c4e12647cede01505a05c0682b52770563d045248fd,
  0xf1015317c1a0e375ec3bf2c4215c581673c08823029e1834350ce4793c5a2188a00f9194b53780412325651882f694d532885a4456198db5eed57042002f1ba15c11400e8bb8e83b9110e91c02d0a026,
  0xf556a58efa300006258d63ae1250000ec46ef7bceefcb675a05ea2424800e83b9e884f13806014290ab3b11800eefbc04fbdccbf0ea78b2287c948c8110450001aeefbc04fbdccbf0cefd33b7a9e2fd4,
  0x9488ffc3d3787a902f8b1602231611f53c4057c1a0fda53948e8cc032587632d5ba7aa62ba7bcf183492c72dc9ca0c900148f68edf10c94618f32ef332400e812232c00b86efea8c2be8c90014853bda,
  0x34800eefbc04fbdcc8883b64f0ec33fc3d3787a902f8b160223161105fd4f1015f0683248449483e9548f250c9dcf792e4ab4d5554992db6d8a63d8bb7cd1003bbef013ef732220ed93c3b0cc3e95444,
  0xf4ced117bd04e4f0ec33eefbcccbf0787a902f8b161e0088c5845de05fd4f1015f0683248449485dd48883447a348c03758d63aef460cb39c000efc4b9eeb56cdd0003b31415f13c1dcf792aec1b1d3c,
  0xea40b77c4422bd4f1015317c1a0c59124ed05f413c0f634b5b3008837528bcfd739c00ef013eed7b160571084906bbdccbf0cefd33b7a9e2e370ede0088178244593c330f9e102dde110e79084500049,
  0xf4de1ea40b77c440f85790849f50c93487a92cd132400eefbc04fbdcc88a3b64f0ec33fc3d3787a902f8b160233161177c49f53c4057c1a0d1861d8c63ad71ea4b324c90003b0cff0eefd3ef1e1ef413,
  0x3bbef013ef732228ed93c3b0cff0f4de1ea40be2c5808cc5847d4f1015f0683169df1103e16457124c9d04f63475b61d8c63888b5e551e8c9003c146152de4d1003bbef013ef732228ed93c3b0cff0,
  0x1688a3b64f0ec33fc3d3787a902ddf3475b61d8c63888b5e551e8c9003bc04fbb5ec5815c4206bbdccbf0cefd33b7a9e2fd4f1015317c1a0e370ec45e44c622a4f0cde108c0b77e11168e78249232445,
  0xbb98f34400ef7bc1264beec13cc88893fd4f1015317c1a0c3b61d8c58ee8b54d163ef3308f0e23904f0c20003b3141553948dd78abd53c2aecf3c000493dae20d1003bbef013ef732f53c4054c5f0683,
  0x8c0b77e11168e7824923248f3447a348c0460dd638c6003bd04ced93c3b0cfbbef332fc3d3787a902ddf1103e15e42e2c5808cc5847d4f1015f06833184992c88250c246373de532468abbd9264b6db,
  0x344c01e8c246373de535468abbd9264b6dbbb98f30000348dd300c00018e251181e8d2344001141aeefbc04fbdccbd4f1015317c1a0c595ec5815c42127f0cefd33b7a9e2e370ef913188a93c330f9e1,
  0xfc3a9e2de005c22160edf53c4054c5f06830ec35111e19480b22a1116892d48883011d32fd5b6fd724800113bd3b41394bbbef33222a4f0f8579083b0d7f0f4de1f53c4054c5f068316458127a93248f,
  0xef41accbf0ea73be2cedf4c421243ba3c8ae4652110413201a000421241aeefbc04fbdccbf0cefd33b7a9e2e375ec3b16045319e0088178249277cc802de10ce4f22a521043b003d3127bbef013ef732,
  0x5e5970680004fc9f20873923c05400f07c4054c506bdb04e8304c00f93db04fc1ef7bceefcbf53d2cca05f37ddea413000c5057c4f07bdef3bbf2c1af1fc8a0fd4f4b4c817d0a401a003c404fc1eefbc,
  0xe83b90080114850ce03b003c9f23c706887392390680004fc0f27c70683bfba3a8db34ce3580680004fcaf27c8f1f26f41977f5790add4f343b003a20ac2c9442b00013f2bc0f27c7f77b1e138b767ee,
  0x30800e9ede12492fb4c05472912400e895030000e896f24800e896e12400e80fa11400f23c7d8f69da8a11100004fc9ce358f1fc87f7d2e6751e0a62a082e14f3a10800f03c8f1c6018e819e48010400,
  0x2028117c03224f2a145390dfe0ba6011045429094f7a3a84494e8c2314c899ec7325735e0a128be0c561e388410013650d3fad8c9000c5319c0685a08a8c800312c41c331800c5b105d8c50009f28ec8,
  0x3a253cdd00013c37c9f206c3473a1ec3299cd2000541a67134400f03c818063a0682200cb00013f27c0ce358f1fc87f41ac34150edd4f48d4e67518eb82e023c9b4418041f091f27fc351535924042,
  0x14e67b1e43325735e0a128be0c561e388c800013f2738d63c78041f7ffc87f7d2e67518e8d1e0015351f28f0350924117c039c44220089982850b85390cfd000dd39cf0b74f0003b960cf0003b9610e7,
  0x753d28eb823228120262a086118e44aa2015e11b284a2092ae10a979c497f83136a51800013f2738d63c7f21fd1163c4f4c50d799d4490f48d48eb82c345f180039c6011501f0910910880224f2a14c8,
  0x3530d7c83b7523ae0918428a94745f192a8ab8a1266bb4600004fc9ce358f1e0107dfff21fdf4b99d463a3442400e71108893ca857f8534740004fc9f0338d63c7f21fd1163c4f4c5e67512430d0543b,
  0xce358f1fc87f7d2e675132e0107f80054d406b0d7ca3c4f445e8c3b7523ae08f0e9c41240fd4e9184ec9f28e4499c641f00330ad42091800013f27c0ce399d4490d63c7f21fdf48cb8050907dffe0015,
  0x2876aad45fa048098ac44d841003c9f1ea1a7cb9264baaed1d00013f27c0ce358f1fc87f7d2e675132e0107dff090418eb82068d2e00153530d7ca3c0d75924109462a1a7ca9264baaed1800013f27c0,
  0x42d3ad950b003c0f206018e038101446000e10cb3ef6532c00e89303ec00e80fb32c0004fc8f27c08f03b06b0d057c7ce399d6380d45fde0a3a353d27504132e0107c247c9ff0d4d2d64904636946d1d,
  0x6b0deae698f0359f07df4b994627e24fb1f743b767c23c0cbe8fa717c641a6039064442c140c9eb8135314e722051ed975d25d37af8640005f4ef6fa5aa825c98268a1b50c52ed78f83136a51e00384,
  0xd479949800479248f351f6fc8f08aae65229db38ed124003c9f79229df57f09240011eeaced9773ee65220023a47be4f27de2fd1e00384e0a3cce3c8e67574780004c41e13c9f0351cffc8f1e7a1fc15,
  0x4b0008931185cd5354005d8ba2e800ec7dd6f9a1c5e30694ba003a7b7892fb551e6cb70036c4b0b42e8b7b38b4002abdb29c2852c0038bec7c8f1df37dc0e085f0d00310c86cd7128001166d3b1e133e,
  0xadace2813d2dd2d450bac4311698ba003d24b5ba6ef1a4b400e8d3f4d821f4babe2f8450cc9dbeceae13d280b74b1144b5746eb174b0004b4d56f8d9c5f1ac80e04b40089e1866d2d0038b2eb1035574,
  0x8434d04ba0b9eb98cf22e800e6738e133f4908749bc8f1e7aeacaa10c8d9a7b1e2fdd7642ff4b4b24d289f054d00210d3c2d4c5390e040501b3ca037a27b1f4b44390f4d93fd94fbe8d2c915f0436b8,
  0x4908749bc8f1e7aeacaa10c8d9a7b1e2fdd7642ff4b4b24d289f0540d0ba0c031915f0186438102e051e8064ba00399ce384cfd2421d26f23c79ebab2a84323669ec78bf75d90bfd2d2c934a27c15340,
  0xa6932000300c5e77a0194c40004f84f2751cffc8f1e7af4b99ec7dd055d9058147ddeb8102e14f534b00004f84f27c0d473ff23c79ebd2e65189f8930ec6191032d4c6c14f407dc214a000e6738e133f,
  0x80fabae2b6dbece2813da94b72d92d45141c5f106f8b7001a6c6f1137976686305040004c3590d32e13c8f27c79e87f1f7ab32d0e456abd90a12893aa913db3cc52a178f83157293e003c8f1d434ed3c,
  0x4c151b03590c2e7a3d2f21f7d02041ffc94dd3da94a12d6a42dd0d4b40004c15f746c0d643ec70d7642e7a34008784f23c9f1e7af49f78107f1f4cb4c93ed96ce4e9374f4b7a94b545000e8c7df4bc8,
  0xd041b3c914911f04af65d910e4ac0004c15f746c1ff0deae690d643ec5d90b9e8d0021f23d281203e8fa7e113a27d0e456ab284a2a913db50bb28fe0315ca5079a4aed84ac001fc7d4b6d2b389f27c00,
  0xec7dd0541ac343b767c23c23c1fe699f035190ba4a12bd4c2e0ca437c0547cdf70386400013e13c9d4799f233ff1e7af4a049f893c352c1fc15eae698f0340d4cbe8fa7f0bb1f75d91b34090c210b931,
  0x4f84f2751cffc79fbc89e87e9f093f4b99ec7dd0570d766040520317d2dd4d311b3409ec213cb414c80004f0df23c70b83290df0151f37dc0e4b40004c41e13c9f0351cffc8f1e7af4b994627e24fab,
  0xf0b3fe64cb9eba3eafd23c3a74627e24c641fa699f0350d132185289105f1a43280f40907530510b14deb4f915d9eaa4eca128a964dd36b50c52ed78f83136a43b003c9f1f654ee96aa13728ad24f800,
  0xda43b003a03f83b003c9f23c0068aaf512ea0c1a003c00541ac343b5e7ef107d2753cd1863606800f27c8f1e7aa0f3f18400f27c8f1e057f7581040004c1ac37c0057c9f23c70ee3c107ddec78476751,
  0x80460e6681203c5e0a622123fda51cac2a3ac8b84fec43f800e653d44b693c00004c61e13c98ea36ce350f223cf1415105d4e0358e67c70692e34f820b83298a4420065a060217c1280064003991143b,
  0x183c8e66812023cf1782988848fe67d41f44b8d31064880012808653c0fe1153ce8f70ab049472b22c0a72f2ccf80b92adac317155e1120001318784f263a8db38e001ad63c780015923c88f0f0cf024,
  0x4b8d3e0a02049f20d759242851f0f799f3a0c918000131863a8dbc8f263cf1784ce380d6399e092e0541af1c64cf3551f2670cd121a602d64f74480004c6418784f263a8db38e001a0573c09358f1e01,
  0x3c7069f4471284c8c55ce15858de6aa1b4a000f27c74e8aca7532003c9f1ecc4a0c54e8aba7528001735e215c50de4a0005c19ac4d1c00013448618ea36f23c98f3c5e104135338e0358e6415f1c1a,
  0xf223cf1415105d4f1f8006b587d0d4e652e34f8214d12460548001f082011828121080a16621f02e99e483fa3f3c0454f3a3125284d93fae0c52a4a8ae4824c9a7c4b1a6f8450036edc53c50cb3b1132,
  0x240fd00c893c10a426a14e8c23204500013117c818784f263a8db38e66822028118358f1e0107f80054413523cf15f20d42406a00e092e34cd2d649017f69da91b2851d3c00004c61e13c98ea36ce350,
  0x425f2800420d4542035980a812410a17cfd00d1d2253a308c83080004c61e1041f263a8db38f203be8f50f1f8006b587d0154b8d38f049f15d435399e0845a0880a04608041f091f2800d20d45f80b59,
  0xac2b22e112000b22c6b23f40004fc598ba3f1c1a7d04999d3c4a136ae2b92a0f00001af1e7f808f73200004c61e1041f263a8db38f203be8f50f1f8006b587d0154b8d38f049f15d435399e0a0107c24,
  0xefa3d43c7e001ad61f40552e34e3c127c5750d4e6782308601ae812108098a821082e093558fc38320549f6009208208012420f03cdef4f1284d8fdaf112acd3f28510316a85cd7869e1f0ec0006bc9,
  0xd6380f15f4750450ef63da4a1288649fe0224012112c68005f32281108800ec0004c3bf2061e13c98ea36ce399da445f1f63288a1d438006b587d054154fea9c641900004c4518784107c98ea36ce3c8,
  0xec4440b8327adf00501980e0717c440003bf4841e13dd0541af2753cf0f71100004c3bf4841e2fddf501506bc9f23c75f731d63d05e7199bbc21080004c1506bc9f23c71852e8eb848db381063ce6750,
  0x80c6000cba24c8d9ba7dd5668150530bc349ff401f4214c7413c81b2d1e84390f4d93fd94fb2dd3b435f018400f93c945845000130efd2104211ff84f2751cffd406bc79f7c88f3c5057abf0a51e64d3,
  0x152464f4b1314b42df2319000ee5992dc00ee1b52d0005cd7468a1c2c4001927aaa6a32c0b1b407d9fc5491ab04f4af000ae2bea9190004908749b38c67c7f23ddec784e2c14f0b3f2a9d99eb4b0bbd2,
  0x8621403df05e313898e12c400eadf2922693bc541fe872bc0021c45ce3b1e2fdd7642ec67c249bc72ab3f9bb84f227af4a0414e3fd4c93cf34b4d93f190af2cabcaceb9285063eca01f4f3a8aa89fdf0,
  0x3ccaf003662cca3a9ea2268beaccb10008711526f2338e1319cffc79ebd280c1681053ec78bf75d90bb5324f4b32fc22c5374f6a22d8b5af01600038f4ba3124c5470b15d1b9998b1002182c4d62c400,
  0x9ea83cfc610012421c4549b38c6461f1fc8e133f9ebd2810af18cba184004908711738e1319cfd26f23c79ebd218604ec78bf75d90bb4b2abc29b853d4f3c24c031763f80c38190af42c162c53b999f0,
  0x234f2d4e911605516a10d03410741d003a0ee3b912c4ace0083af511c74b9584c2373e960360f1e20d800cffc6c3453d4c9300e581743c8fc630006118400184e45e7ef9e045814d4f49d4cfbcdf1e36,
  0xf2384e2dd8f0b3f2abccd2c1d54c3f0f65891093163530bbafebba518fd9dd81d003a24cc6300061f1b19cff38e13c5c3654f4b4bf30aaf0b8b8f1d8ec7c8f6fc30b8638328a051e20d83c0e82f96093,
  0x2bc0004c3bf4841e2fc88bf84f2751cffd4f1c1a9fc7f0563cf17ab9a435e64d380e400510b812a314c610001d07400187c5f181df93c9f7a2c793ce351faf34bf9dfcc07400187c6f170d8f338c67db,
  0x4c611803bf4841e2fc88bf84f2751cfe3cf153924fd4f1c1a9fc7f9f45f4b015eae690d7ddcf4210d0d332fa31247df0a51e67b1a9c5381243a912d4c50e077414ac1b3c8dd544e7f8514b6f0891191,
  0xf4841e2fc88bf84f2751cfe3cf153924fd4f1c1a9fc7f9f45f4b015eae690d7ddcf4210d0d332fa31247df0a51e67b114e0490d2d075314af41374c0544e7f841b3cadbb8d1463a4464705e48ac2c400,
  0x39edd305510b93108434d041b7a0612bd3a28b04184000efd210784f501af27c8f1f66d969a2c0af000130efd21078bf222fe13c9d473f8f3c5f501a184604e4932bcb1a9b772e061000132bc611803b,
  0x305e824d3a27d1543aabe3ca1288a8e37e0721ca6ff2d1240004c3bf4841e2fc88bf84f2751cffd4f1c1a9fc7f0563cf17ab9a435f773d11053e6604052039f45f90c1d1acd34acc0f86e363bc2944dd,
  0xf4841e2fc88bf84f2751cffd4f1c1a9fc7f0563cf17ab9a435f773d11053e6604052039f45f90c1d1acd34acc0f86e363bc2944dd1f4e7b6c2e4c4210d3414e4f206ccbe8c49453b17c12991191b74ca,
  0xe13d406bc9f1f66d94b81240004c3bf4841e2f84f77abf501506bc9f23c78be3cd44d3f17c2cff999467f1fe699f4350d33d084441ac534e60490c140ba034c45fd04f212766d97642c044000131843b]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x2aa6e0580004c1af27c8f1c150efd4eafd2107ddec784e2c428bc448f35134c54157c5f0b3fe667d9448e1fa7e18203051eb1902e07648cf23f1950b910164ed3cd9849a8ea22ec9aaf0150003bf4841,
  0x12400e9c4211092374c05472911000e896d11000ee1b310800e83a23e0fa4c29310400e83b8ee7a23a4713a0013a805cd050147352fc2d0a65d0b400057be06bc8f1e6d9bbd40ec00057be06bc7f0b3f,
  0x2ec641ad2756efabdd25642dc10800e811f1ac0005815e278865064003e06b315c69a318400e9c42248c05479c108004dd3dd78500001a057bef23c75f78bf25fdf3bd2d3487cf3c535201047e27c834,
  0x99432f3887cf068196009228c044508069ba769e180b89c0821093c29f5f4049918464000151a03bf401aefbc8f1d7de2fc97f7ce8001180460f4a701ea9ea74b8a6c3221c6ccf041e8f5e4049910861,
  0xc51ac1240004d790586cf243bf401a057bef23c75f78b7f7d2a107c9942d0c849182701ea7119f4d21e481429da78b019064000135e43bf401a057bef23c75f78bf25fd0b441e8fd2d34440586ca107c,
  0x18201044f57cb4a0d049000131b3c90efd006815efbc8f1d7de2dfdf4a841f0d4f3b5005979d342d99487f14410cba3cf00a031eb1104919c60922708fc501ea71194644e93ba58c5405365cd7844a1f,
  0x6815efbc8f1d7de2fc97f7d2c9a51d1c871ac00e8bb8ee46e0b02a09c4b134522fc4f146391900004c3bf401a057bef23c75f78bf25fdf48d4f3b261b016a107c1274721fc5cd6670c43294b3c1ea70,
  0x17400e87bae83b8ee7a20ab4e1382c974751b84f1d276128ebce134e9ba70102f09f0e018059683c5d9e004612153592409fe6137502b4adca329af4adaf6230cf310d0ba8af00157632d727c000efd0,
  0x128ebce00409f34201cea265bd0c530b9adce824780390fe3f2bc00ee3a2ee7a00bc2c0aa5d3ac27c38051b8751d34e1384f9d84ace0042bc80a265b14c2ece824780390fde1d563f040f71760fd5859,
  0xab4e1382c974751b84f1d276128ebce134e9ba701027c38060179de54af96ad7b683c5014230de0e62f9ddb24044a32b8b384ac4de99db65c06a71f2c400e83b8ee7a20ab4e1382c974751b84f1d276,
  0x13009003b8ee7a2e83a1ee8eb1b8751d02f0974e1384f2ff571282717738f7c040253401ba6e9f9de54af9683c5014278379dd824044bc8485427f59240b1aec9abe9586233a01000e87a0ee3b9e8bba,
  0x212629c42e1a23d8006c02e0201000e8ba0ee3b912c6e148bf13ceb14425cd8051d04d9b8e91d409008068e4640be5a9cc300e460ce411800689c4901ee670ca3e1b356d6c3d96deb3c839003b97d276,
  0x1c4641d426008ea01880212629c42e1a20002c1180a011b060cea3f02809e75ced17466c825001bd6d975888da6ae2b02400e8bb9ee3a03ac6e1d4740940412c4d148642fe6e13c513a736014090e480,
  0xee80a1ec6014601047a6e9c4f1d4e801805e77956c5b04e9404fe358cce5399af8d29a41d09ae69f404ab2b2cff81b7719c48805d003a2e87b8e83b9ee84b13405149f43a0bf1473413c41e9ba71d26e,
  0x4fd43ad804003a0ee7b8e882f0984b13405149f43a0023a8741d4642fe6e13c511c734010410a4340967318201046001a2712407bd5a6199c6c0cb3ad540c028f57b05d5c9765d61e01000e83b8e87b9,
  0x801044ea0166d3a42d0a0045127180a001a401003a0ee3a2ee4ea3a26d1ea701ece91c470030380dc02004110180509c281043099d440c83d80a00cedf21b05e17c518f638ce3e20115e57450bdd36,
  0x107a311087f48d4f3b50c986c05a01045f280035140d1348842407b02a70986677ac010c8c9374c05440239f55b5ef33d55d63a75c2f006489c4ecc55cd7869f2b00400ee58500800e83b8e880c0dce8,
  0x80011d40d402648140849c46504a360b441e8c440129ea74b84c882a6c424f0a7b335f2e501184050000a4e93ba58c5405735e31187ce00100004c498d83bf401a057bef23c75f78bf25fd0b4644b86b,
  0x467182009c0110488420271988650bb55cf2488fc7c02850026670129da78052c0010001300460057bef203bf401af1d7de2fc97f7d29c04920064c98169892e1ac2e1b087d547c99e3ff3b3c02867,
  0x4c6c05815ef81af27c8f1c3bc9bd05f78bd41fd353d21252e192360b46b0063d0b83296deb7ba673c40100013124151912e1ae360efd006bbef23c75f78bf25fd0b441e8fd2353ced43261b01621c44,
  0x7cd06815efbc8f1d7df423af267af4babd63d31b01699df003e06f762ecf02e7ae623c40500013007cd06815efbc8f1d7df423af267af4babd63d31b016cc179d2e3dc342e0c9eb98a657c0f101000,
  0x5f7d08ebc99ebd4d30321b3551dfc5eac1698879eb766d94952c3a5afcdd300e72e499e16935813cbf8090000501087007cd06815efbc8f1d7df423af267af534c0cbd21b206cf3dd0180004c04f1487,
  0x1827e1f8f59a67d7e4254f7ddf8421b8de9639934eaedb94c5331735d1a7cb0d56f82500004f1487007cd06815efbc8f1d7df423af267aeafd49fb391f8349a425000130140421c01f341a057bef23c7,
  0xaa7094dd3629ca1ac0c5f80995e1acc54090000901087007cd06815efbc8f1d7df423af267af534c3efade9402eac16014321b3551dce7bbfa4e8fa83013b019065e40f1e433f17d2d61f7035057daa7,
  0x1827e1f8f59a7330d001000130180501087007cd06815efbc8f1d7df423af267af534c0c86cd5477f17ab05a62f4bad024fb4193be8fa5e900239fa8bbd60094681967d9207e9f8607da3f40d5da5aa3,
  0x9f7abf487d1a33021fc5d326999c340c63801400057be06bc9f23c7c9bd05f78bf35fd0ac6b0b70d01000057be06bc9f23c71b0018ebcd5f7d3f427af53abf480421fc5d30050c432d5406025da035f6,
  0x57be06bc9f23c7013d44bbf09ebd05f602e2f50f340b7f747800d404087f14671a1f27c3350d0318e00400001057be06bc70126e9fc051e0679f4040001300416057be06bc9f23c79ba7f8ebcd1e27a,
  0xd4888c9bcd142ca043507c0160153cda2c32e6a0a84bb018004bbd4f23c9f1e7af4001fc01a80815ef97d02e001a3cd9c47a22b8b7f4d401179d3487f15f21406705ace2e4aba82a1b1cbb0140004c01,
  0x1e88acd441e8c4414010d41f0326ca0193b4eaceb1cc52e4a15e009c5025003a0ee0e96ddc78857638b120240004d2ef53c8f27c79ebd006815ef97de2dfd353f001179d34870060202fc57c83480067,
  0x21c018080bf15f20d20019f522232605a621a3cd9c48a043507c0064d943ae0050140004d2ef53c8f27c79ebd006815ef97de2dfd353f001179d34870060202fc57c83480067d4888c981698868f3671,
  0x98868f36711ea70043507c3350ca01f8c8a107a3110504eeceb3cb92aca0b1eb628536019c76ddca8871268028003e0c6f14425a4a9006000134bbd4f23c9f1e7af401a057be5f78b7f4d4fc0045e74d,
  0x9ebd0007f006a02057be5f40b80068f36711eb8b7f4d401179d3487f15f20d41609405984280140004d2ef53c8f27c79ebd006815ef97de2dfd353f001179d34870060202fc57c83480067d4888c9816,
  0xf1e7af4001fc01a80815ef97d02e001a3cd9c48fe2dfd350045e74d21fc57c8350587a9848a0d067d4888c9a62043507c0c9cd432807e3107a31113b4eac7ad8a128902018090240004d2ef53c8f27c7,
  0x4090ad780500013024054bbd4f23c9f1e7af4001fc01a80815ef97d02e001a3cd9c48fe2dfd350045e74d21fc57c8350587a9848a0d067d4888c9a62043507c0c9a82a1b34bb0140004c054bbd4f23c9,
  0xf1c09f34255f478f427f02400f1fc8057bea4c0506bc98ebcd5f7d09f67a1a3d27de954142500015ef81af27c8f1c3bd7bd0f497d7f78b0240000415ef81af27c8f1fd44bbf09ebd05f602e2fcd7f405,
  0x5f67ff40290000500415ef81af27c8f1c255f7d09ba7f8e8789ea7deafd21f4687dc28a4e9541425000a42a4a6b3c2800001057be06bc9f23c7e2fcd0efd07f7cef4a02d790a0940001401057be06bc8,
  0x5f78b7f7cef4a0202e0019c68a8671a647b1e89dad82d000090940500415ef81af27c8f1c290ef60f40a728d7de2dfdf3bd28080b800671a2a1d8a71a64821ec9dad82b0000500415ef81af23c7f3478,
  0x1415ef81af27c8f1c090ac2d8ebcd5f7d09ebab094a529ca8b4c090002df341a057bef23c75f7d00ac059f4688ebc99ebd27dc6709401a869941425000090940500415ef81af27c8f1c3bd83d029ca3,
  0xf1e6e8ebc8f267a0067f1f416011799974b0c8790a668025379f468f37d27dc0d7d867eb52fe93a5e8fa8eac28096a14153bb3acf2ac97283e00acdfc5712c68d809400c5b106802b000a72a2d309400,
  0x940004c25f401a057be017c79ba3af23c99e8019fc7d058045e665d2c321e4299a0094de7d1a3cdf49f7035f6eb52fe93a5e8fa84153b270a0b382b2e497a93e037f15c499f0940004fd006815ef805,
  0x4bfa539c02eaed3e50bb0a00004fd006815ef805f1e6e8ebc8f267a0067f1f416011799974b0c8790a668025379f467eac25b3d3bd96a126425003d006815ef805f1e6e0a67d19e3a007c909765a84b9,
  0x39c671a265bce7e7dc32036687d937094282b4bdb52d22c0bb0b53bb1c8198aef5800d00386af98e2078c0b40004c25f401a057be017c79ba3af23c99e8019fc7d058045e665d2c321e4299a0094dfad,
  0x40b264bfa3014162b4bdb06c22eea0de13b2849023eced34970d044d482b0188937e62c55780180004c090112f0157900416057be06bc9f23c7f426e9fe3af37ad0a4799eb4be967deafd21f70d30002,
  0xe8c3bcd044043503530d7c0320333a409cac55785d5a48a22938c25000130341a057bef23c75f78bf25fdf38018080b80067805091a3cdf4a710ec7a9c010d40d401179cd30d7c032031f1025371ef3a,
  0x40b264bfa301416b3ed35153b2b8b32ef56a72cab04901890cd368e7a0443c9eb097145e175692288a5a83722d0940004c0d06815efbc8f1d7de2fc97f7ce0060202e001a3cdf4a71240045e74d0252f,
  0x80068f37d29c43b1ec0940b26014160182523f78d58bb516d10180004c060341a057bef23c75f78bf25fdf38018080b800678050904350350045e734c35f00c80c7c4094dc2f1a3cdf4a710ec7a1ef3a,
  0x341a057bef23c75f78bf25fdf38018080b80068f37d29c43b1e810d40d401179cd30d7c032031f105a5d0e425000130341a057bef23c75f78bf25fdf380180810d40d401179cd30d7c0320300b7c42f,
  0x4c2521c1a0140d057bef23c75f78bf25fdf380180810d40d401179cd30d7c0320300b7c42fd5a001a3cdf4a7123c3b1ef26025370186740aa14eecf2712fe8c441ea700ad7337cdec4a216802800013,
  0x4fc7f23c906815ef816004045e4050252fe8c0d5f78bd43cd7f7340efce353d2c37268080b0301040a007c0671a0329c5f11ec7a0bd3701aa14ec2521c44d589023ecfb389c28097b1c28287e000400,
  0x5400007d3efbbf7d3cdec4d408c0a8086516677025fd7f07a1727003400f03bfefa6d9bbd402400e9c44374c001406003b9ee0051ca6eb598301400ee66db558101400004044d76101000e80f801000,
  0x22a741986280b6ba711a05800007bfefa77b10682f0b6a78160000104d16efd7b0c831efa375e7544bbd42aa5d0cff0cefd37d3cdd426221a740573c08c0a7b01500001efbbf7d06618a029080b1a200,
  0x1374f540ad0230000104c33f4ff0efbbf7d3cdd40aa4f13b059432ba62a50863fe747b06640aa006800007d3fc3beefdf4f341621a741986280a9c4091ad841600001f4ff0efbbf7d3cdf50aab0c16,
  0x5ec32cf0668080b800689dfb18dd797c52e974340686d054310cc16985e83d817d041600013007d3fc3beefdf4f367419a0202fb1f500d0c9797c462013a34b8aa97406324233153a05a9c408a9d8416,
  0xe8c060587a014250a397058005695b582df0a000007be9b823fc009218889d26f1646780a0002c25003a0ee3b91c8ec9b5f413823000dd300050140000413d53f0cefd345bbeefdf4f3674f500d2aa67,
  0xb30682f2b1024001646280b3c0302b003260a66efc0290000104cbfc98edf326ececaa21e5d0a40004c01d53f0cefd345bbeefdf4f3674f500d2aa675ec32cf0668080b800689de375e52e9741a05404,
  0x9be773db4105d190b710c5dbe030005d1a6896276fc2d0001300516efa6efc33bf4fd48dd790a4252aa62d84094d8090001300516efa6ef52375e429d87f0cefd308caa02662b2f6b0b8980ae7422a77,
  0x9dc62013a3018d4024250327b46b153d9ca89c09000130066ef526d36cbf2aa5df1637fc33bf4c2951c2598936d74092702e4d7a35ec0608fb111a7499c590ac3150e029eeb602c0c801f1cf05a1a034,
  0x9dc165d17369a1d0247a030f6d6e61324232200900001daf6d46823000d4d062705cd98940c0001300416d53f0cefd345bbeefdf4f3674f500d2aa675ec32cf1a6055788dd794ba5d5d0668080b80068,
  0x353d35e42202a011b7531f0f3015ef0a00ce5d3c4ed43af405001745cd788700c0000104f54fc33bf4d16efbbf7d3cd8dd794bbd42aa5dec4d45ee7499c0d0cc310c815cf06d198628080b801f11a034,
  0xf3404e8c060248622a629dc2e1a2478003402e021946a0173c1b645d4a01068173d1e802b72ab00d46497a5c0400001fc372ab0ab315c25d1735e223c4ce05da250340044d00a5c0a0002ee8fbf01bb1,
  0xcfb0df17c6d3a3cf0b3ff93de2fe540240004c01cdc87f173e117b1814090000104dfae2fcdc38bf9dbd2974aa0180004fc6f17ce01c050001300516d53beefcaaf512efc2375ef3b5e7d3353b1975f4,
  0x7c6f170d7eb8bf370e2ffd28680b0000104c0ae6750d600bf93de8b1fa3b4d4d5f0df17c67700a0000104f9902e3cd3bc6eaf5702c0004c01d439921fc5499798be2e02c000240a0000104c09353d2,
  0x14e57ec20c2378405019961e80f00b0000104c041230dcd7bff17c6fc40bf7853037d277384e2f5174f990be0c0d81402c0000413123c6f170d8692e8eb84ec338a27cb2002f969df0f01f7800d00013,
  0xd4cf70580001005f17c6c37f101bde02c0d0540004f0dcd7bf02848f1b84e2f51d4dd3cfcaa24c2f9624695c3c1688e8fc431580d0000101048c3735effc5f1bf11600ba3fc2cfcaae67c39d2100bfde,
  0x5dd9f096cac8896501bfe5b81618220017767f22c85c809400eeb9d08c00e11374e2cadd50e08800f170d6bdad9ae6c7341f0001a52938ed6b806800ddf7edd4b806800f1bc579b533dc1700005f1b3c,
  0x96341050933c81b825e22501a07c22f654252b77dd4b92c0b808cddf5959b76db328cec18a8f81cac571267c17002f5bd958598d0b6c230000111f3ff1b84c365824e562abc2f7b7608967ae0232ccae,
  0xe1005cd7bffc406f7b512ab3f966541fe5678799e2dd30582e76c147883a05c5615e098201e0940000413f1b0df15dce13bf017f101bded473f9507f2aa910285a16c211f78b65b99f08170b84776e43,
  0xe665da3f59a248b2308097e5a0e81000013004040170dcd7bf02bc5f1bf101bde77384e2f5174f3f2ab9995015965e11fc21a465616c251605384243830190b814799e80e81500013013c6c37c577015,
  0xc3b38f4b994d3cb0925da3c2f7812e8e85777e460f35516a5a21080ec803bfe5c48c825254bbf165586efbb92a02c0000413057d201005f17c6c37f101bdecd7bf1600b15453911e190c120403e77e10,
  0xf1bf101bdece12e8ebb04d3a30579ff2f50043d202b3cd5424eb1e00bc3c77e4696a3f0805a2108015803bfc8252e571f3f402fb248f9a5f9715f21b02c0004c0102c041233cc3735efc0af1bc5f780d,
  0x90de004890203f277e5a0368615803bfcf25094addf7eb08bc2cd0ab1c2031ba7fd02500c00ee3a0ee4ea47d7f602d5094005d99c67e1e08000007bf23089a3c4315c0d000130078401005c3735effc5,
  0x14e44842438303e03c14799e80e80b0001301005f1bc5c37f1cd406effde057d200f519533f00c000041304015f48040170dcd7bf02bc5f1bf101bde4ba3ae13b0ce134f2f9fe8c0b1202e11de1d5a5b,
  0xd002116a56f4b4bf0bc3204120bb53980580ea107980f0540004c81efb40f7bc6ce021c64aaf15e390c143c85378a860f03a15b4104800f1b0dd2e58a3847163530400004c01d63bed03dece021f4c58,
  0xf43d3017c6f170d01bdeefb58ce3849507fc64aaa474b2502ef49e3051e21f7c20292ff64f9ae2ba088a3b7ae66631c0940004c0100fd301005f1bc5c3406f7bbed63192abd096738e12541fe910285b,
  0x24c6f5fd8055120b777fb6f874dcca25ec0e14b82040802000e83b8ee7a2454271282c3af4b0204b5fd80552d6dfed9328cec33012acd04a78d841381635302000e9edeb9998374cd567290a00000413,
  0x1f410d0021d2fc2e2c57d041a06e0907c94097a30a0225094addf752e4b02e023020266899f7b7104102700315c51ca09800ee3b9e8ba03ac2a0b0279507e1cc261284b8f04ed447613291150ee0bf40,
  0x51e209e1003e091581f2501a097a30a0225094addf752e4b02e0230980867d9a41217c4b1035c080000104c2ef4c05f1bc5c3406f7bbed6338e13d0953d278c147887f9583ac64aaa440a16e4311c5a,
  0xd6338e13d0953d2d2f192a80a9647fa465616c5ad000b0580811c93d48080001300403f4c04017c6f170d01bdeefb58c64aaf4259ce3849507fa440a1687d0401516f4095bd2d2fc2f0f8b0582e78e43,
  0x3b73bfc3263ecfcd98040000300c0004c010130df17c601403f4f58f4006f7bbece319e13c2f0f4b953d2020480be560d88e23414961e38303c074538fc5600c000041300fd301005f1bc5c3406f7bbe,
  0x45bbfc9bbe3b73bfc26ef357be024716c68d59fb1e0790726a7c03202c0004c0100f82f3116efa375e4edcefce01fbfc9bf09bbcde00350ce477c068039fb02000ee582018000041300f82f3116efd7b,
  0xfc26eeb7a54857bd9b934e8a0b269826c15000130040400f82f3116eff26ef8edceff09bbade97ab9e95902d210097b303cdf0b807c1f80c859d58781e67d16a7e21660b9ee4578100000104c03e0bcc,
  0x5e7ce01fcdf0bdde03ab9e80b0d1590400f038187edeb1a02e9f33a1e06d9fee59fb391959524485916ec9855d5781545d11a5d364df004e8c55d1735e32a0200004c0101003e0bcc45bbfc9bbe3b73b,
  0xbf53702000063cee0111dbf902c0b82eec4c5d3d679ab03e2403c005d9725d7138709203c00effbee08913d3537d46d02c00004130200400f82f3116eff26ef8edceff09bbade9521e93a3ea17b30237,
  0x45bbfc9bbe3b73bfc26eeb7a500bc2eae375e7ce01d51ba4060227a487a4e8fa8377cd5efdde00789fc5916df891dff060357ac2e02e7e1b753ce8773cc1eba265580c7032eb3bc837a80fd993a4ecc5,
  0x13007c2008e48e887977d201fcd7e9f4f4c03000020080004c0100f26eaf823b7ccced16e03f0f3bbeefe379b979f0bcdeb407013a500951ba4060227d1a1fb071f004033008000041301003e0bcc,
  0xf970d0100004c01008e421c03010bf01a5df53ab9d8030000201003cfcaa9b8060001339087f7bbe0138447b38c3758cd0040000104fbef7b51cff99d2f38c37b40100004c023923af0803f7bbed4403,
  0xe13e5f4804f7b38e649ed61e0093824d12e8e953e9750ebbaf0f42e9133a160060000401000004048e8bf0100004c0100fbf008e421c04f08aa9dbcc488040000104c03efc023908797751eafd28b357,
  0xe678221d1ec37e5f489ed61e004405fc612151de4d23a54fa5d43aeebc2fd64908f2fffc843093a3e9e5b90c803c853969ddcea865094a08377dfac22f0b342ac7318070000104c03efc023908747b0d,
  0x758060000104c04f7803efc02390878f12ee0a3ae111ece30d01553e6750d6134f97f1e97d2eb89eebde0047f2849de1502fd649001a5b90c800345301e86158050000104d2ee100239004f7803eff38,
  0x78c147883c9607e2abcca44540d83ae2fb11605384243064480bde67480e01c000041301403efc04f780239351e6738ed30d21f3f953d2e2fb1f745615e448403d101e3050190da091545382e430842f,
  0x2abc254f8bf763c78c14788360f03a9607e24e911505a01f531234090c120865575b411f41706c1a8241f25025e8fa70894252b7508d15018000041301403efc04f780239351e6738ed30d21f3f953d2,
  0xf000100001f6c02000130040239003efc04f7805d47c2cfcaae6738e2fb4c37cc54c060f43f9125816093d4c2eebfaee9463f677600400004130180500fbf013de008e4d4799ce3b4c3487cfe54f4bcc,
  0xc01e0001000020040900400008010280300001]

private def cert : List Nat := cert0 ++ cert1

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1.refute 10 10 1023 63 754 85 0xb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003244920000000000d9bc49b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000490000000000102cf054440bdc0e7700fff65e80e5b7b00fff0100461872000000000000000000030000080800007ff00000618720000000000000900000000000000000008010900142d10605004081fff18d9778c4c076f14fbabbf7fb000fbf7be2dffc000fd8bf7fdb33000fdeeebfbfff00000000009000000fd6afafb7df000eccef042a020004110020800000053b38eff63f000fcafeafb79f0007dafeafb79f000000040000000000800000809040000e844c98eb8e204604000001610200044805dc969028a788008c4861869ff520098096087107df809448f0859ff1f801d49f1879ff12809801010197f16f8b1da99e79ffe000244c400007f0040204000000050deb8810440001a9f784d9001c0bfeffe3fffeb41e4ff7bc70e95ffe4fd73c70e95ffe4fd7bd70e15ffe47f78cf0e95ff _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1.cert (by decide +kernel) a hF hC
