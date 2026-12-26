import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1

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
  0x4522b2389cda2d25973b9dc0091c4e452d9180257369648c01229b45649150048a6d238a80257228a456280089cda2914004da4522004da4d26004da572b004da150a004da2713,
  0x821cc6835590f6065076ba48645471309adf39801dd26148a856af57802272b8ac5a15267138dc838720022b16914da272b934282a16349880605319a0311d004da6316004da3b15,
  0x7241564670e2ea08592d1412c96003ba57229b44c5861039d468355e90484715c0f574009342a2b16914d9dc64348b012113a8d06a83190c174b2003ba2b1695c4e1526914d9c82c,
  0x9b44e57158b49a14ee5919c3864720b12c1a35028ea341aaf56a324b001dd26854562d2b914da2664579a5c82c04844e6610da58703f38ac801229b4ae4d0a8b456266534038d41e,
  0x2c35c7c008ac5a4d0a89cae45368e864d0040298c2e69038a03a6a3383822653086c0e0089cae2b169342a45365799164670e1852c3e398280e6a328680e00898e07c3f400f80122,
  0x4562d268544e57229b3b8d4620a19cc6e41618420081f1cc8231402f0683e003ba5641188c962b51c2000113381d0707300455dd1695c4c5904390c166351ec0ce05028909ec57,
  0x1b20c750328145dae97f914948d210024d0a8abba2d2b89c8a6c6331390581e0e9a8283e0d994200640410e42f182cc68351ea12064228145fee925179323e003b8e641189017280,
  0x18f8c81435068ca1030870ce09401c85e3021212063a1e20d7836038022d157742a4d229b390588082140a2ed749151a5f2eb6908008b455dd2b89c2a4d229b0c05ee41620208b9,
  0x76250a0960012888c94280245158b4d9d05028a1508008549a453695c4dd6e7219158689251080126910fa183e0042a6d0b1f0022d229b49a1515774ae271d720b00e62029a03063,
  0x160b45c1e5826801269126620990042a6d0f4c802272b9342a2b16914d8d00784c1c361a11984d4630a00c20640e90908992595caa9a2b8022c854b10d94c96297932008ac5a4d0a,
  0x5892c88c963878b664764118c144014c9e2d173d600f9198cc01158b49a144258bb12850588022c42219158e8d2a144a6c5630796200854562cee93108944646964a6ec8210d00c6,
  0x7748a152f983a1c45028c457f122fa5128008ac5a4d0a914d80610349943e5b0048e2b169b44e57264cbba450a214bc673074388a05188afe245f4a0cc01229b42a4d158b3b8849a,
  0x46178965c4d844d21f720a458f87a0f066004a26896444ba50010a9345a2a977624ca097004548ab24725ca097001309acb590022c96219151a5029b19340091c562d3689cae4c99,
  0x219458a3300108a84b2017001168a9092d0e2191562f846bccb2408210001158b48a6ce8749407800914da57138ac5a4d0a7701e1307198703a6132050b69475b9e064322ac98889,
  0x214bd2d292bcc254e2200022c424b10c8ac962a34b2570010215229410001269b49c800089cae4d0a8ac8a6c3e77458d00784c1cae33139a828640e88484e4868a4583c2e2152c40,
  0x97900aa579812c8e9a4788406e431c34522c119707c008549a571377388522c4f1c062570048e45158b4da270a95a65dd26214bc8085983a1c45d88b5a24400048c80ee89c2a5726,
  0x1c91564794884080007745a265522100522c7d0c8e873509c0765700154aa0089c9a570a4d3ad12452a802264b23a6912400049a151395c8e2b16914d87cee19988d02703c260e42,
  0x42140a20e431a8b01a600f801268544e57158b4da440784c1cd0331f0703a612039dd0842814420634308cb0c019802453689cae2b1693428c2623409c805522314be577138e0438,
  0x592389c008ac5a4d0a0e870d41a139391c98239380113854ae4c4e7590d644e00498a0512c15990d9219103ed427002152695c4dd64322b11144e20002272b9b4562d2685489cee8,
  0x4817cc0dc6589c866a4a838b8008aa2d18562b8022b0a8b4988a4623bb1ac510d354aa0089cae45368545a4d15310703a3e20139d84322ac9184e004283a3e0e140a24e072488645,
  0x728e4ba0089cae45368549a2b162719cc6552e044c21b13175d88c219618c5c00140a28e2c159b25d0048a6d158b49a1463349704c5c0044e57229b4562d2685188ae5028a38b056,
  0x35038ca1b1198480112a95ca08e7695898906c17c2200914da57138ac5a4d0a77138c4632e3ae064021914362661a28944827b6d8c272c9a81c5d148b1f6f11d92001158b42a4ce3,
  0x5486c00ee148d06aa251890360091c4e1526774ae5e3c98059c4291627022000381c013695c4e440784c1c66040298822e71e0f84207004562d1395c8a6d0a93138ce62319205021,
  0xd80245368ac59dd1395c9a14213206dc4e3810e072453c838d47a138c85c3054c043e093386c01229b4562d1395c9a14ee10990c629162713a381c86cea0a049a90467138c8601f,
  0x2014c6620886e3a170c3915e2c123b60a4322b40664b2529062326f01401161d0e14c330045615268b140a4ec671144800774ae2b0a8b498221b720a4589c4e8e20a507610c8af7,
  0xcb90782916044a0537641086456786c98a81a0d5be11004ac703f5286c00ee85499c82c148f1da4322b44b04c08aa868356f84400ee148dc6cdf088022b1689c8a6d0a934addc07,
  0x229e4f6c2158c46450289e9ba06252340a0091cae2b1693429dd2f148b1389d980e4701b76258a0512592888926ea4c62063a0f0004322bdc360089caddd0a934562c053401e3a18,
  0x6f01800ee8ac5a4d0a89cae453602badce450390d831d720b1d503198e8703b0b98c0604409a014093519c445b12984060091c4e571593459dd0a03cbc0a111e389c702980e47043,
  0x934280e0575b9c864560c75c8291600c0c090c3314e4b250c464de01801dd16160a59ea82693068356f82401229b44e152695bb9c82c14badce4521b060a5a2cb3432cc5392c6232,
  0x99024010a9348a2b368b3b1d04322b080e008ac5a453689cae4d0a01808c4013485c3263340100c0089cae4d0a8ac5a453601808c4013487c4267320300a000180c00ee95cda2722,
  0x33040e5034010c603009a44c6102820582d172b456de04002272b9342a02fc0407cce080002645139b4522b0a8b499dd2b03cd1cf189ac5dc62916270120004c564533048022d36,
  0x44e4d0a95c59dc06038141045233ae0451148b1389d1c8e1baa718820012b770180e0560941a04b250201429163dc100089cae2b0a8b499c4e31c02801158b48a6d13854ae4cee,
  0x219158207003ba4d0a030240a1b14c0814457e06c0113914da571693018120801808c4270286d389d698e08efc0d801dd26160b814ac08802270a95c980c0702820864475b50a008,
  0x84c1c060104940a4ec4591436009342a2b16914d80c0784c1c060134808801c13108c604048022d220447c10008acda3c080048a6d138549a56050300c04620382410270886ca0eb,
  0x20a7ce0260218c3e009b450112289c2a57268abba2c1b0301e13070280c02e77446242518bc817ce239068523050020001b0d8026d168ac8a57130db9dd0500d8021516934540c07,
  0x3b1dce4041b0fc3e631c899fab61187c00ee8b0a4101b0301e13070280c04015007c70fe2492c8ef247b807a04209e0420093429dd2b89c562d229b0a40c0784c1c060134808e236,
  0x8381406023107c341e13b48d04322811905827a44360089cae2b16933ba140501804d41f7138c14ac1c8c8607c3f0383e0093429dd158b48a6c1b0301e13070280c0269010846430,
  0x3ba272b8ac2a2d260281c022c08b89c60a0d0e556010048a6d158b44e5726850180f098380c046200820121b2a145d84322b14ae27021a00200914da272b9342810090d8180f09,
  0x1c8285c2d13888c4ab57080c80d0a1e80e00034ac040189c24cc0600008030803002572202c680a0089cda32050044e152b933ac06040048a57360100626e7219150e03000060c02,
  0x8981cd02c054085c2d099e8fe0d05990d21e330542ead318ac1e0873ba88a0800015dd1689c2a57260145402e2718e637028e10c8a887814410007744e57268ac5a4536850b1c4e3,
  0x35045601610188c81403801dd2689cae2b16914da142c050b85a0734020c428320241c7a3f8300e008ac5a272b933ba142c7138c720a169e4fa0c048021401934562cee914d8052b,
  0x8d80e384322a20a00780bbde22a15820c40d320783a6a3384c1676018000aee89cae14020081a4c078100dc51b8e10c8aef158282c195682000ee854980d1395c562d229b0b45c07,
  0x880019268b42a2aec07000140803808024521bbc180002016380a00025dc058d8140007898040408358240003770b0100001bb852070001402ee914da2b1689cae4d0a0138a040a,
  0xe8000607108046835379b42023000203f1395c9a14a80e99c461e0e8022b16934283eee04008d4133a2d060760588c00090d8e442000486c701f0001e2a0101020d81b000380850,
  0x8507c431395c8a6c620e904626306851c26a0d39972100e1842000914d810028ac5a4d0a1087cc61d3203428e13a1a81e1a7307401229b0203e028ac5a4d0a31874460d0a384d41e,
  0x1098820180b9a0d213350043c1a32035cc0f3a8d47ab800800101f013b80e0153b846232059b8020089caddd158b48a6c080f988c61d19040c8235a2a03c10003b83608014562d26,
  0x9b44e572685020041b8091c8a010a814c4930a04cc868100890005000163824028000d158b48a6d1395c9a14010a9a4c40d05990ce20058000d1395c9a15158b48a6c080107c0609,
  0x320500600934280d158b020051395c8a6cee1087c06010a9a4c41e0d1901a093a848c21c078bc60b9418d806000308406010aadd7037078000609108d47ab8048000c04054562d22,
  0x22014001193008020c6a00c0001030640200008182c020044e572685020041f033ba2b16914d8c4010580cd41409990d0741006062325d98c46010044e57158b48a6c0b310143c03,
  0x280c04010f8214e010000c081a0180008110107c42fd0200007260880818d301800060a2580c0005770c40a00028100e21033740a0001828940600038085102000060a]

private def cert : List Nat := cert0

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1.refute 9 9 511 63 199 42 0x4000002a400000000400000000000000b9400000000000000a940000000000000019400000000000000a94000002a4000000b94000002a4000000a940000000f007c00000000000000000000000000000000000000000000000000000000000000000000000000002021800004b9000000000000000000008100003c090100000000381000700000800784000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042a0000000000000000009d42b80ffff990fff7b85de5f800000000000000003164787fc0183080d7f87fec18000000078000081f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffdff0003fd0411caff0023ffffc00000f9f000ffc00000f9f000 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1.cert (by decide +kernel) a hF hC
