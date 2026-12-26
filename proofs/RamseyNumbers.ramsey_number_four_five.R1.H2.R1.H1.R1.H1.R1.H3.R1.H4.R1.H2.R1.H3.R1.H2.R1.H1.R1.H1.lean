import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1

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
  0x1510277c00345cbf4700151d1b47d1800d177ad1b460037ad174500151cfb40dec00cf77acfb3e0037acf73d00354db36bd4f7ad576d545510036bdeb6cdb000deb6bdac00d4f7ad53540037ad4f53,
  0x7af830038159002e0800d156459000d1566e0400d17636699a0036bd8daee0000deb6bd8d84dfc00d1763a777e00363d176165f730037adcf6300151d8b63d8800d877ad8b620037ad87610015102b7d,
  0x1043f11373dfb7fe00130b99ae080401b8369788e2400e143fe1b870af880037ad4f6b5fb870036bcf75363b860019fe1036e1400d4f3dd318ce1000d335367d9f0037ad334c00353dada56940011845,
  0xce33b0b44c663900000201d7be3c00d8d7b5ec00cf593e3800e305ae3400d9db9e2c84e3000deb61d8db8e2c00deb616e5b900345d8d6358c00d17635896200345a82a000373dfb6404c2e7b38a0037c,
  0xab92e4c00d8745d8d9865f9200b9200361cf5aa64c54e4800e2762e28407b41358ea00137c588017ac12df747d9365e0c310bf8de1b3813054e3b8f01b90ad86a09ecde4400daecdb3400d874501006,
  0x373df77bd076660b8d1545462b38010550033dd158a62800d17616639600345d315fe54005440de5000e2762df37dd1f8a101eba81ed04d6258c0101391e4f6660b8d15338e4400deb61609820002f,
  0x1e869e6b9b00398e6457e6800daf3dd4dc6e6400deb53dadb5e6000cfb3f0240a0a82bc0f97000040218a69832e4c00d4da669800e277cd1f73e5840008037aea01542f0b82ae4d92010550033d64992,
  0x6318e0f98f0156d0103f8186e8db9f1e0698463104c39cf19301fa000345cf43eceadb0e4771ed8b8fc40e7c00df37de7a058386fe7800e6c6421f9ce7800df42be5f0ae6c6421f9ce7400cf5cbe7000,
  0xd8b640b82f08b9404b7cdf6058386e1aba08db0519d08484a849ce139a854651c46a28e8400544d149c00c6f19c68a82a000cfb3f0240a4752149e2748400cfb3f0240a411084161f42000daf4cd4f3d,
  0xe537ce5762157640b82fe0f6508b89df747e4ea01037e6681300782e3780e778ee7b0ae879be8ae3183a3e900015c646e5ba00fa30037ad85ba6e800cf753b8ee30039b19c75787a200361785e10004f,
  0xa1d3586e1d31cc700285a251ce9c00d16a1a8400cf75363fa60037d0bb89e942fdf395d1ea01037e6681307c01e0b8de039de7ac5b346e1a636e7f9e0034cb16c50034cdaf5359d6e060197cba500391,
  0x31c550035369cc7003a4e4794df395d8855e0f64d9422e7b7d0bb89e942f04b47e36c5b37381b86f1a82b8db86e9867130a8ced272e0e101b8ee8854c177e4212104c1f7b6a1e9c9e31ccd44a2127800,
  0x104cdd34040216fe4400d4d6f5bc0059d6ea5c19d3dec0bb4d0015169f4ea5c00d337ad35a700353dad6e5b800d335359d670033dd158b33400cf745a5c9e00362df389e4794e5455d93830b89e00403,
  0xd174c657a70034ccf745625890015103ba400363d17615839e003456759d00345a7e9f00345a7a9e0009e04b62df42407791dcf7ed901a04c2e59d687b0080fccde1846e4400d33535a1680009edf440,
  0x73b000345d874c5a55e014155abaf00353cf74c557ae00151033ad0034ccf745549520033daeaba0037ddf1eeeb000eab9403deeeac005440f03c0054411ea800d4f3dd31c4ea400d174c65ba800361,
  0xed35111bb50ca300b038acbb601bb70034c693b600005007b468845ed400d31a268800d3361683b40034cd4d9eecc00cf74570fb20034ccf745705c10033dcbb2e003abeb2ba54bad7bbb0ec400ebbaf,
  0x13bcec869ef400cf5ccef000eafb1e91fdaeb99ea5fb1bc5c1cc1c083b8ee40700bba6886b013b2eec00deb536dbba003615cd74017b90037ad4db7ee0001e7b7edc00e92971ec67707b217004d4bb3,
  0xeafb1e91fdaeb2ea5fb7e67a97efbb1bc5c1cfb8d4b72d47bd688025644af0370128005476cdbbc000159ecfbe6c44aed41d0dfbf7ac1612800cf55cefc00dadb16c400d8573ef800cf76b5655900005,
  0x72d7a00361d302e1404b681a1014500036b5e972003b1e9297eaeba7f44a0305919c6be63a97efba1bc691cf52ee3bdd4407ecfb4ed7bf6e41fd9c11d976212800d87635c811001510300a045fa03000,
  0x140470c7073c7d7ec0d088265abbb00151d874c0240a1baad681fb034225a7bb00151d3361d170602c0e57b2f0483ac1dfb00361d146f1f57a7400268000d8763d173d1f46a73c7070c04ce2ad21001,
  0x67c1cbda005f0757c00cf761d146a1a70772c1205c02587c100151cf761d3345170090286f1bbbb1a86916b38c24050100b039cb7315e57dee00870048220ff3c84c1357c00cf745d8d51d874c1bbbb,
  0x2133bf0bc30d048cf2b49964d360d9964bf2e27857c009324d91492934002ccb69966e35a6500345d8eeaf0c00d8ed1f0800db34cd8551d142b1402a0240a1bb6edc3721715f0b02f659957b8010c80d,
  0x311c40c030000d8f61deb64dd9819e000d85745d00054665dd66500363deb7499400e67a91bc4adf37dec7a4eaf38ecda2ed172efab2ed4460676208c3782764d95890755f0c9eb0578c1705ae717a,
  0x8d82e7b9950382ccdd9e0036bd4d51d3361cf763d142b0ab31711c61b9c71bef28d42e141ee679f50380501019cddcb0b06965995cbdc3138151c3b9b46ea07434ad4c0358dcc32632d8b79624c3619e,
  0x5d16457e715f1e9cb00399ea46f12b7cdf7b1e93ab57c05013bd1c073f0b37e726506c1a1a60907d74d8a780b189e9fc367846122b457c00daf3dd4f4cd17615442b0a9c47186e71c6f5e99e0c836,
  0xb9ec066f25df7ddf16ee3c04676d10001ae781dd8b7ee5163d1fa4627a7ea034d9401e36d1066f25df7d00b3867404b4400daf635dd770036bcf75355ef2003a800747a840272f676e4882187a826d1,
  0x7155269eff001a75474e0340ef11a70002fd435216c5cc1bc40033dd31c571400d9db96e888f0800b4774dd4007adeddf01c066f2dd000a5c1ae7b62b474fd93a7b440006b9e07425dfb9458fa4b4441,
  0x7b1675b819bfc00e7b62d902ed9747e6f7e104400c833dd552df77c049eba78240756758c05bff4ed9db9bfc001745915f077206ad3800cf76b721c80002e10440d1c0100b8d677c201057bff382237d,
  0x19c68e8b9cd02ff0033ecff40d0797d0858d134000353cc73100363d85a96ac48d380015791def410b824a7c2adf29e00762d1f65bff8de5eff0037e10440e7b62d902ebfc9e3358adf77c011eb0901d,
  0xdf37ddef47d885509391d042a0bc2e0ae9ea7c01bfc410fc36dcf7ee01f5d941300b8de5fc21745915e3df045500055e477bd042e0929f0ab7ca78010bc1dd8b7dd1f8ad35ec1000404d9d00affd3b31,
  0xa5f4f2782b0a82e0bf9454f9e0681bbff4d7b0041043fdd78000b890036b6bf7500345d8561d3400cf745552ff0033dd155354c001545500055a7b9ea5f9406813d3f890b9ec15400d8745d315ea7800,
  0xb82ae278a7b01b0677ebc8400701d7ac5500389d885554a97d3c2e69c9e0ac2a0bf9454f471043fdcf7e66780d941a0078dbfc0401af41a8697738a0034c771dc0036bbd2f400345d8d996640015552,
  0xa7c002781a06fa4e53a86274713846a7c01a7362d34025d01fcc4671d6c9a7000d86c9b240000764d942becc04bff81dec02d09cbd9f446e4861e95fa7000d174ca709e00055154001549e54a97e534f,
  0x7b3b30640456977df41200bc217459c1e101aa9c0033ddad5a5680027ba4e51890cba8d1c1b06a9c7aea07b77c54c010129fd881cd9365bc82be3423ce028efc06edb3b1446abd1eb0034d00974ef828,
  0xa80001549ee5153e9d8906c19e7b7ebc8330701de0effecc04a7000625ebdfa9c0cdeb003a76243227babe7a9cb44250744e119f1a7000e7b62e9f64d9747ead63ea001e377e6243427ba40cb7413846,
  0xa1ed073bfbc80608fb6cec511aa3b7b000a705527b9454fa762431ea0017ac32d1f9edfb620d033d93657b2a1e344e141edb24257b00006b948ce3b1b86f1aa13c2870a80b6c7b203a6c90024dc5cda,
  0x15400d1c55627a7278320c7a4ea1eb7b37bdf340d07971b46cc14120539ed341a00803e0d74e701f19f3115400157a7624317afa827ba4e5032d1d530069c7b01abfc04a7f62d93650af8decf3811b83,
  0xe70081cdbea8400cf175ee0340229f1d63ea84001dc786fa9f0037a6f9be000711bdeda7000deb6bd8dbb7b400de9c070000eb49eef975009ec003615d5750037bd0742d034415deb0015102c9e00055,
  0xcf5c47186e1a8697307084a77354dc975cc003159dcba9dc00d8ef8be00019399ea46fdf8001d460e6774003446e69c1d47eb27b857c02b4400cf75371ec9003ad2785a1b46cd11b9701c5a72a100bbe,
  0xd0aa1e5f9b731c5be06073000d3361766f80037bd0742a8797e6c2beb738eaf7c7b89eb445d16457e720b1d774b277e8246aef404c28151c034ceaf8145cc7d783730002ccb79624c363830036bd3353,
  0xd15d374c00d1fad27b89f0c751dbb2bac581845310189e9ee80c834d00311385cc0fab8c70784bb01bc1706ace14c00daeceb3800d16ebbac00d8f45d85cfe2400cf745709c200345d32e8ba000def41,
  0x14fbcdfa091c015baeeb0034727ba800589eaf8984bc306c34cf00257fbf18340bac00d1c531dfb2bac5718dd375402e2b406244310b8e64231144530033ddad906400027bbf56416e2800d15d575400,
  0x13802c115f1dbc1000881eb3c57c02e8800d1763749d2003a762431ea032155ccba37bd042beb77c7bb42e5f38bac882187ac2a0de6834183c370870ef791002e8e9d890c7abea055b445d15c5c70804,
  0xd85d0740001be9ce645bf0453013c50005b169c2f0400e47a762431ea032155ccdef410af7c22884e25d2f0c34e8b40183a2002e8e9d890c7a8157ade8bc11bc74a739972053008045d7a2003abc233c,
  0x74373d1c4e1199a0078a695d51fc768d5a500004019a5694000d3c3dcc350db47eb49e704701c630ec9d01384666801011a501b8a5cbbedef7c05f62d0705d947dd9dc8173880019fe203f695a500345,
  0x69400d1fad278340d835f0f88d006218dd0185a58c0701fc76ba1de7583f110010137f0ac2ec0df6ec16659800db363daf45cf76d03818065ad6b9f80081a5995d059660034cd4dd675800d4dde77800,
  0x235867fa20035aee38800151d5356d5800d4d705c000e9d890c7a8155ec7af7bd042beb77c7b832d089e732e8e47a2bafc56b8025d39c058737d630ec84b11b93bb000e9d890c7a8599a56b800d16ec,
  0x7af7bd042be9c31eafa80cb7c1549e7b2ec004035c356057a2b2bc6e6c87dfa0c1d6ca0037bd07971686da7234f18000c6d8cf2ca1fc341f99ac104eb2800d86cab2800e9d890cae87087216fb2a7388,
  0x11b7d82e5c36312c4cbc9a800f1e6a970d4970002d4bd933c70034ccc3300033ddadc972400daf33ccc00cf76bb92e4003a762432d6aece2f58ddc7767d9a0204ece6ec00363d877ad9f796e2ec00189,
  0x268b49c7130023d99733f01840bc2cea2f4360d9c4a732f0b49665900363daf7adbf7661184003455956500363b42d00036bd8ef3bcc00b9032bd0058ef9a1e5c81eb74ccc771c5c9cc006e53a467eba,
  0xdf0137b9650681705b0b249ef002f3b90347b665ccfc06102be647b1db891a05a8f63bbd02c0bc5de9fa8cdaba0c80213b7c04d9d7bd650181667c48cea59f1e4ec4c9223cbc92245980a524800c4a4c,
  0x970d93624802339674770d277c565626ca42ea7192000d32f092000bd0058ef9a1e5c800ae48f47add333eaf36aeb7bdf77cd05ee0b3a4e9e0b0ca6a13823bced07bc92121c967c067bc00ccebab437d,
  0xac55eb77c7b81a995ebeac3227aec1745acdad61384b7bdc5ce8711bef324848ef19f020920037e1d487221897afa70c7a8def410adef1aa481bdef00055eb77ce9d890c77bd042b7d5ee069ebea032,
  0xacdef003a762431def410ac55eb77c7b81ab29ebeac325c35605492f1ae87085ba70920037e1d492ba3891c4920037e6277bd042b157ad24b38ecc5ad635a24800df87521c88d8ba76277bd076504831,
  0xa52793fcee001513b8ee00329cab2c2aa6a0012d4ae8f980005391e4728ea212b970004090942a8496400544cf95800c27a4921ee938005441092000625ebe9c31ea37bd042b0c855eb797f1ae859bc5,
  0x35cdf936472d0a69c4f9000460c99f2200171471df875e2762d978d21c9eeb46f84016ce82bce004ef03193b9c2dcb3e0e4c36656360959ccba25a5a948d636e5997260a1e8a475194ed509a8f63e4ee,
  0x223a762431ea0017adc51c77e1d789d8b7bd0765e342b157adce00421c9e1be10f085de7012eaf7c7b8326744e119f1c1d9f3b8f93fcb42ea4d9409635a473b80097e73354ff003a762431ea032154d8,
  0xe67741e9d06e85a17738842d801016007bcceaf81c051bccf90007e175ba3b800e9d890c77bd042b157addf1ee06acad8b657afa827892005ef22087df9c51d4711bf89e361005b3a3b834146f324800,
  0xce02a1bc06009b75405c16b3b681b7003610c8366b1500039b169c5ce070ef51d0005de9d890c7a8005ebdef410afab157addf1ee0cbc31686a72f38cef07141f5e0e77354d997e4d2d0ff0033ceb49e,
  0x62434e9c31def410ac55eb77c7b81ab2b62d94127afabea0eeb6001f085e3e4ff3e400625ebe9c31ea37bd042bdf055eb401f085d3fd1dba1d01c075ec95f6dcff0036bd333dd4f7a711c61b9c70102b,
  0x2187a7095f47400e305d17bc1e715f1e91d001897af7bd042be9c310cb7c157ade5f05e378cba3c1170f93fc005e9c83e400e9d890c77bd042b157addf1ee06aca04832248f9e5daec146d2480024b3c,
  0xc77bd042b157addf1eeea032d089e008030476204b657dd1d0d38de751d001897afa70c77bd042b157addf1eeea34206acad8812d9492008033fd1de6f9c716d117092003a762431157adba11dce2eb,
  0x57fb2cf2473b8830d240474001946d740751f79991c0072eb10d1cb00363aa9cb000310c855eb49e7dc34acf3c57c015eab10204e6757d003635f57a0037e1d487221c56e4711761257c00249897afa7,
  0x3995e806724761df897b6d01685d8edcc003635f17c0011d24ba762431ea032df0557bf3c6b834731f70497d00092625ebdef410afa70c7abea032df055eb49e4757d05c127d5ec12dcb0040473391,
  0xc148d1b7b28c00411bb33fc00d159c24800e9d890c7a8def411549e2491d2080200c11d8812d94ff2080047492625ebdef410afa70c7abea032df055eb49e5f4015f1cb12df505df7c15cc0d082cf082,
  0xdf37b157ad27989e9f410c8310afa87bbab7ac8204c14065f75ddf50d00212c92004ff57da53bb0791c6b1aa102080020ba762431def410ac55eb77c7b8197d44b0503204df70d09e5dfa8008927af97,
  0xf0c416700020b7c157ad2796bac80201bb220fc3100416759c0002e0bfad278ff705a74748dec80459d6bac815004065b57d0034c5b56d0034c5ad6b001c1eb49ece30901073ec91d0006b1b7093fc00,
  0x730000adeb2082fdf055eb49e5f73b6739b7305e16b0967000eb49e72eadac801009c56e69c1d7b87300001005ef1c56e473a7075cdfb801dcb0002b7ac820b82f155c1475a767004017b2f148322631,
  0x72fba01c4c641cb003ad27b3b72c07efb075c82272c007bb9b62855eb62e8b47e175b900405666ad151ef0033dd16e17b8002082e0bf7c1549e7ac326719a1049273079cdc0700aae67000e6ba9b246e,
  0x1eb37e8f8f66665ddd99000642082edf055eb79a9486921a319480018057e2c620bba36e4057596b69e52000410fd996400293400d8f61de857183796e1ef0018a155eee6def1ac8717879e6ba9ee06e,
  0x85dced6c6e46d69c05672520033db9a4d000820b82fdf0552785718252e2c791e862cdfa36e4070156c671a772c00d33617619c0034c5b16c000820b82fdf0552799c629cb19057181ef6ea4d94879,
  0x1178613252965990025919057181ba96400e198a157ad7bae3e6c791d64d8b45d3b9b9e2c71004051dd9c9586df033bdc006dc9c996400dad7895800e18820fc2e6282fdf1cb7bae3e6c791d64d8b407,
  0x9498a012593344366400d9362d3e97157ad5a49eebc045a0cd10046dff310fc796033701e590037ad4d8060000d9362d3e97157ad5a44212ccde1c08d5d68d5a520034cd85695a40020b7c0bc2e66431,
  0x5af9469fa91e475cdf06e3c5d9978bddf7972c00007929640020840df37b157ad27b4fd0776a5ccd9978f04577f00225f97cd580459d7c0036bd4f7ad5f6f5f97e00082dec55eb599d3f64d0697d8969,
  0x6f5bd00345d86e98dc00e5855278040159b00b37d38871e6378da5c8d80017f981b87cea78b18a5c0034566d9b002ad6a80296800d85aa6a8006677320841e597c0b82f1037c157ad278cd6280472e59,
  0x8dd6205e5f0036bd8d768dc00d8db26c8001e79aea5ccef4738d800eb6567b1cb00082df055eb49e6677310041e597c0bc2e72deb0a82b96a36730791d737c263701f8f1b45a6f665de77766400deb63,
  0x2083f0bc9e049f40c9eb0b8148db37c266024b3c010052219def04020c8d22640980000ac820bc55eb49e664127d0320a9ebdf007009b297c409959bddc04730791d7099805d169c298000e2f7998000,
  0xfe6acc4791d47a82db91745a14c530001772c050bbadebd7869f3c190887166a00354d8f6bd540b05c15ee4025e0045d979079780019905012df055eb42a0ae60ab5ec980000ac55eb77c0a99905df5,
  0x996375dc02cf37e1bc759a8530034cd86c39a800d3e97157ad27804ebccd10043dcf7f13c460fd7f6033101c79cde600037ad4d7f5fc00664140485505f7c72c82eb49e0ba6062804014cd1037311b86,
  0xd3e9715746d2853df3ad278420fb7fe1f3310776d5e65d5a375dc02e5b3c1346f6666a81476982309a800d2c5a98000d3353b099900082df37b1549e664170481472c53d3f41a5e606283edff3310776,
  0xbc2ee39901463118fc310054336b2012710037c155cb14c82eb49ed3e979a98a013af3344010f73dfc4f1183f5fd80cc407cde7119dee9a800df37b6274fd0e97d10588145ccded910c043367100082,
  0xe4b6530000f0c63cf062d1fad1745b9e5ce8147c1847fe501ab39f205c16ceedb1e0c0358dcc32462da8e984952d8009d66435e8e00345d31ce738001b87c9e68700361d174c73679001ee62747eb49e,
  0x1264491c8792600363795e50036bb32aa0034cb1294000cd20840dcc46e183f13c2e6282fdf37b157ad27811cdc677ba71a1cb63027100189d11ede634318878a7c2f6e404e39901fb67b4fbe14762,
  0x7c9f3e500201e94aa86f1ba311a8677940d8b46203400cfb63d3345d84400b59715b3f034090282f0fc3e5a95e0980b8386e1be31900671a33701c02c0b3549921420a81c2d4346ae03400398e5a26ae,
  0x62b7c72c0433440dcc46e183f0142f14fad2780dcf15e057afe51a77e1e507876b6e0f2040d00345d874c735d91a1e500353a995e0005505e6a2082e62b7c72c050127133440dcc46e183f0bc53eb578,
  0x5e19a2484000c02a87378c1c11cc0d0005501005a87b270489f16315e00015417df1cb14c82eb66a0b98a0100533440dcc4f11b860fc0db8f31ebd7869f3c19a359720e2047cbe00d0005505e6a2082e,
  0x22575727bda50000b867e67a969c735a7bd9c40014c82df37b157ad27b417ac2a0ac2f0bb977d032c14ff5f48d66a30101780005320b7cdec55eb49e05dcb03741d09eb0a82b0bc2ee5f357d1f50c83f,
  0x6e206166a137314c54baa9800c40ba2fb1499cd9a84001a2db1d87279694000820b80d5e18a0bc53df055eb49e7ba718b69482c7f1f1c9011ecb4e710006c1b45aa51c0b5401a5000eb49ecde2d01c06,
  0x100733440dcc45e183fcf15e18faf8479465ea10034ccf761d8f45daf53de98c6383e63c050781f0fd8b101971333bc1c07cf063baa94a9adb1a5b516c5981aa137314c54ba65c00d8f61deb3b1fc72,
  0x1cc4081b73e504fc1ea6002712082e035786282f14f7c157ad27b37c260b186a17b002010cd10056dcf05117860ff3c57863ebe11e5197a84001549eeb60b9c4612082fcdc2e0357862853df335b4ed5,
  0xe183fcf23100a87044c02d9ec002d3738041cdd3aa800035786285320b7c157ad19c591af981a6a6b4c04014cd6e4401f37313c468d6a600067167981a46b035786285320b7c155ec004046e5be3347c,
  0xdbf56dfd68100083340d0000d5e082157ad2782e62a717b058188657b5bde2c7ca84cd01006ef9ec00040dce4013ea1002712082e0357862853df37b157ad27aa1a9aaa7b001010cd10373f0c4f11863,
  0xd8f61de85818b676e271003535c571003ad27ab2e38549a8000b82feb49eb4d6b959a7f01ce1b45ab5406cdd9019f70e63727b00004b6220b64dcc415f3965f00020855eb40d5e1ecd3e6aa5fc05a57e,
  0x185e2b10007b9c51a2c30038d9c5eeb08000357c2082e6282f04b6214f7c157ad10041334047b001967659a80600ab35c73c150150773a5b6b6205a7132e4e1a711159c777041daa600353daddd77400,
  0x62c407e29d02e9d0036300405b4ecf18acc0002e62801dcc2f157ad27ac300b80cdd7213016ced6d1ada77ba79186c3003730b855eb5710556d69eda75ac3b133b7704cb2ac300081216f3b2800d8466,
  0x9d66435cb80015164d930033dd87450bc3f0facca74047aacfb47381519301802b102d6633b131930006219611b4400d8ed3b3c62b3c007e1f902c3a7a9ea0033d0fa9d0e8397e5941029d0033dd8f45,
  0xe2b7c83a0505c16a5f94d3c2f0b9906299306849336db10078f0c4900190e385162b4705f8adf3ad278042e2b2e485413305127a5660d63724612400d3353cf76b6398c0fc3e9465090890660002e0b3,
  0xd8a0b83e10b87dfe3010445e584900347eb6e89e5c1185ce124022e00677078f0c4010630e5845137a6e198064f9083817124009200fdf3847a02f64c00335d510063f0cb800347eb6e89e5c1185ce,
  0x5cbc0dc0497b85919f72e60490000d5f0820b98a0101214f7c155ec006a6dcf62d96c2b0c06eb49e5cbc00bf80dc0221303fcdf7b1247417308dc8c012400671d61847619c49c1c7c12400ba1ce12401,
  0xb8c68a539f7a800a9b73037625f365b084933446e18820fc4f0b82f14f7c157ad279eef0c638c687838227e0b6a7f9813400a9b73037625f3652082e6282f04853df055eb49e011ec006c2b0c06e0337,
  0x30000a9b73037625f365b084933446e18820fc4f0b98a0bc53df37b157ad27ba5b4c15075ea777c318eda8c402a1e50300b62d800d8eab94000e182e0be42775d61a86e8d5dd002941a39f90800e19ee,
  0x16737c259719856cf0560036bd4f54d3361d173dd540b184666318e0f98f0fcc0815d8734041a86b62e0ecdc4015a46c45982ecb79da6736056000d6370db918b79c2722ee4600361d3061195e576005,
  0x13400eb49e1ab078d7940882419e052db371bc02cf0bb0036b5e4b60004d158691b87cbe0560004d2daa6dcc0dd897cd96c2124cd11b862083f0b82f04853df055eb49e83816089f87c81d7aa42e605b,
  0x5f0820bb6214f7c157ad62aa6dcf65124cd11b860fc4d01401e96d307671b51eeb8c7620c5ae2c4900049336a6dcc46e18820fc4f037625f3650b82f04853df055eb49eb084d158bb83822c2306c1c8c,
  0x2797dc1432e580296b37d38047cc1dce4731efa965c000040366892104bb000490357c0ac2a7ac820b81214f7c15773668325f705158001240d5f02b0a9eb2082e04853df0551043666b055f44d0000d,
  0x14f7c1549e6299a0a9781073524802abd77088490005320b7c1549e0357c0bc2e125eb0ab35134561019724802cdeaf093041cc7bea40d0005620840134490357c0ab7c14f350b8bb0adeb0bc12157ad,
  0x5997003ad058155b9780004ddf053cd4820b8bb1242f034131549e940409a8cd010560037c14f352082e2ec490bc0d05013157ad7ac2be5d7dc16110d83221083e5a5aef004134002082e0bc0d05013,
  0x7dc4d000560341404f7ce3c4d14f352082e2ec490bc5527804019785b79469df865ed1b11d6846dd1e1970000d05053df0557b99713386b90481a5d865c00cf6e776000eb49ec14ff1ac6d1a854842b6,
  0x6a000d8f3465c001342a124820b82f0341404c53df05510041334047b2595e0bb1166ae1b8f0184c13eb615056003536a04f0000d0501320b7c15b8f13773e5841134001340d0501320b7c65ccd1004f,
  0xd8824d95eab0863839a51aba069400d33615a96a00361d30270896a7b00015b73134450ab861300d04c146a055278820be500183fdf38f0b9f8e5197eb5695af62090bbd95eab0863775a577400d8eac,
  0xd1ab8d1003860fc24e85ee00321c74ba7b0001c1d56fc5a173097a800de9bf6fc0081a05195dd00056dcc4d1142ae184c03413051a81549e2082f940060ff7ce3c2e7e39465c4914fad774057b16a,
  0xeb49e0bc2e1244d0a856dcdf865e5011794e3f860fc4c6a006335a5058155e3310169f1e077ef2d118ddd2e20e1b9ea1706a2a10849ce67b1217b926346894689ca1449001194711a8a11a00151344d1,
  0xcf74c5584d0000d15416056f2124001549edf08203413050495f011e3c4ddcf961040d000495f00d04c55278110537ce3c82d3e97eb569def419498a010cd10046dfd800fc4d0000d0501314c82df055,
  0x803e28b80000d157ad27b4fa5faed58155fb57137c0e1d590f83f2ed8001d7f13373103769963703c1cec33614c7f1f07e15882188638422c8c85914c00daf6378c820033ddaeb915800d873214c00,
  0xb2552eb415ebc4d07001016ad49800dcc41e580d154b8100530b82feb49e03de80a82b66df4073ae422f269c04059aace0074691c704671a1fe48400cf753ae11c00062160656f51a0033dd4d5842000,
  0xe580d154b8100530bbadce0cd0ab35190608e9210018a334043340014c2f1240d1549e0ac547a45400121dcc41e580d154b814c2f127ad27b2e4982a0af3596a361e9fe558000ac2a0bb99ea51c1b9a7,
  0x19c687f9210005414c2e034554686216065021ede2c7c182a13342a0c99b8f8b81059d3340014c2e0bc0d157ad27b7310796558547d12146862160077b78be2959ac87c01422cd854003731515648441,
  0xb8552782f035e869d26705216940014c2e1240d157ad5604d5acbb5f000df152ebbad0716956000150530b849034cdcb926485c169fae13556d5805ecbc1e4f5ad60cd000771db89558001240d1549e,
  0x39414c2e1549e0bc0d7a02a1259b669f80141a78dee0033d575e30000d154401059b674b866c00150530b82f03455eb49e336b25f3947a0326951a188581940601dede2c7ca86406744133400e5053,
  0x158a6682a0c8401059b0208bbec7917bba15000157ad278ff22c8c8c88b000cd157adce05414c2e0bc0d27b9469da57bb930100866908cd841d5892d60b87cf5ae63baa1cff6940016057c25ce165f3,
  0x78f57d67940798065c51ce8851e084e208b1705b82dfd8d4612ec00d3353bb48b0037ad8d86150001240d1549e14c2f0b8540ade862b941357c014530005414c2e0bc4903455eb49e33738c25a5134bb,
  0x627a70c4490351a1297c229860033daf17c00053627a70c7a80040d1578a2ecb80c8346740401bb3ed8483340014d89e9c31ea00d154b80c849eb49e0ac33d937f15362dbc4bf019a566f200406d5baf,
  0x841d51a88b0029fee20b000bb14d89e9c317ba9fe607c201b97cc0016c5d8cdee00049034622117c6940014d89e9c31ea00103449134bb0c855eb586ce00478c1a629a805d9b0036bd8ea8628002ec53,
  0x34552e032127ad27bb90048b0d1801184861fb60188b0037a61d8700053627a70c7a80045527849eb764d8bb92ec0d2e032dfc54dbc06f015abc81ed5997d5f5960051ce8851e084e208b7b85c1c235,
  0xc263317879ee187000bb14d89e9c31eafa80c80d1549ed936222c4e12f7fe1d85ddb5712265d581142006007b622c00deb6b6158500053627a70c7a8034552e08b668920d08b00053e9f64d89890c7a8,
  0x1341a6281905cb8674bbeafad2792949226918b1944008aa2b3264600053e9d89502459140042514a32450024f924d890800546328c80033cce342458c800e93947e1a865c2e019ea61c62211c58b000,
  0x27a25a2525898c82c2462c00014fa7138cd12d9b62431ea00103455e2806125e31341a628170c9f78c8192e19d2efabeb49ea152949226918b19480014fa7138cd12d9b62431ea00103455e2806125e3,
  0x7ccbb128632e20b15e331c032a819d59a3b1a85922d8a05fad8b3837de32067ab27a09074dd8326d9b8be2808e29a429165189507948b02749d00053627a70c7a80040d1578a0184978c4d068bbeafad,
  0x12d9b03455e280678c4d069977ccbb128632e20b15e331c032a808b62817eb62ce0c19677ab27a5189525898c89193d4ca91a348e2c00012453627a70c7a80073a138cd12d9b03455e280678c4d06997,
  0x27853e9c4e3344b66d890c7a80040de2806125e31341a65df32ec4a18cb882c57675661660c276331c032a808b62817eb62ce0fab2c11b4253c85a8d4948ea448e0009d12453627a70c7a80073a138cd,
  0xe9c31ea001ce84e3344b66c0d1578a019e31341a65df32ec4a18cb882c578cc700caa0675661648b62817eb62c7dc9e8308e3749925cb09465289507238002ec53627a70c7ab0351b4253c854b000055,
  0x22c53624490345527a9285ca64090ba1a23000b42eb188880014fa7138cd12d9b62431ea00103455e2806125e31341a6281905d972e19d2efabeb49e4a52425e464f4b00022288cc825c002744914d89,
  0x82c578cc70a80e0675668ec6a8888beb62c8ca234950791686298b000053e9c4e3344b66d890c7a80040d1578a0184978c4d0698a05c327de32065972e19d22cbbeafad2792541c97a153d4924691400,
  0x62431ea00103455e2806125e31341a628170c9f765cbbeac9e2748e070b046d0991a154f48e0008e14fa7138cd12d9b62431ea00103455e2806125e31341a628170c9f70709dce8b065df32ec4a18cb8,
  0xe9c4b138bb62431ea04903455eb401e284d3359b019e306997697382388e00053e9c4e3344b66d890c7a80040d1578a0184978c4d069972e19d2edf31286382c5759a3b238692380014fa7138cd12d9b,
  0x53627a70c7a81240d1549e2747a1e4757fba32740014fa71389d484cd1889d0008e2ec53627a70c7ab03455278b013ba82e0321686d6f63e01834674cd0033d56cb000053627a70c5568c09d00053,
  0x134bb14d89e9c31eac55278b0ea0b805c195e8067cc4ab606356c00238bb14d89e9c31eac0d1549e2c04eea0b80c8346740667fb6120cd0008e2ec53627a70c7a8034552e09d9704a77862df8cd7489d,
  0x1c7a2ea52156c002380d2ec53627a70c7ab423561549e2c04b22c321244d3355b06c1a78c0667f5859863b297c334002ec53627a70c7abea00d154b8b63887b966000cd23853e9c4b56d8a56c0003449,
  0x2ec53627a70c7a8034552e1ee3b9ba8ec7c88c002ec53627a70c7a8034552e3b8779ee66c00034bb14d89e9c31ead08d588bea0552e04ae89ee487b859800034bb14d89e9c31ead08d588bea0552e063,
  0x14d89e9c31eac0d1549e858b246cb2000bb14d89e9c31eac4903455eb49e89225858b22c8002ec53627a70c7a82d4bdc5a300000d2ec53627a70c7ab423561549e2c08bea0b80cb886ff580199f8b000,
  0x490ae0012541e83a28ae2b80022c53e9d8912455eb49e4090942e8aa0cae8922532d0b0015134245000bb14d89e9c320c716c63172a63200345751d400053e9d8912455eb49e2c9098922532cb2000bb,
  0x27a468593d32507a091b0008e2ec53627a70c7ab03455278b022c4941924a2e253250b000bb14d89e9c31eac0d1549e46d094f291859254240014fa71388b2ed890c7ab1240d1549ec831f42cae85e16,
  0x22c3249507a0d3d45d3c67e4993e863249426a88268001dc78238bb14d89e9c31eac0d1549e2c10812c4eea0b80c8bc29ca967739c84340798a05d7a4250b9191b4c8a70008b2ec53627a70c7ab03455,
  0x48475e8ca70008e034bb14d89e9c31ead0812c4eea0552e049eb49e3355b5999b1e07788ed88b057c0e3b072302c9d41646a8324e8ca45390dd2b8a7c789a26800238bb14d89e9c31eac0d1549e2c04b,
  0x12c4e22fa82e032268a70d19d0199fd60a9d69ee128ae748571aa3b22c00d8de72b80023853e9c4b2ed890c59bdfa338ec6f2a40023853e9c4b624320c7c3bcc691aa3e29f7e66ca700053627a70c7a8,
  0xce3abea0490349e00404ec1e306a127b86e1c89d29c00deb6b6f09d0005c1cc746fc9a0008b14d89e9c31ea00d154b8668920d08e000bb157ad2773822c8b0008e034bb14d89e9c31ead08d5855278b0,
  0x6b8ae0d1f905e10628691473a22c0014d89e9c312ee3323855eb738013a8034b8268a71c5ae005f3c0c491348beac3227b3c066101ab072a71ec6cb72b800390ecc60a900053627a70c4bb8cc55eb703,
  0x125e31341aeacb8278ee12a1215e0b2b80022c8e2ec55eb73801053627a70c7a80040d125e31341aeac9e1915f29c00238bb157adce00414d89e9c31ea0010344978c4d0688beacb80c89e8cc9a29c71,
  0x6180d1578a0184978c4d069a52efab2e09e29e1217c7ee2cae0005e21c79ee0a7000bb14d89e9c31ea00d154b822ca73b8ae128b21808b001d06e8592c80022c8e2ec55eb73801053627a70c7a80040d,
  0xdd2049000552780d12453627a70c432ea0b82efab23801e284d22d866940678c1a2b85f12a121949a8d00d0008e14d89e9c31ea00122d8603455e280617c8a225be17c0023853627a70c7a80048b]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x1bdfb0b02f65995cbe310043202c3414707ba9a4048141c20970c1501bb902c00238bb00040106b52b800717a97046823800d184914c5517c9e9834bc245922c0003748d245f0000d0b0550000d0b453,
  0xc2660ec88d1c08955b06e640b0b86fe0f3c0d0369dcd53725d14400daf4cd4d51d8763d173d0ac2a0240a711c61b9c702c7d681cfab470011c302c00daf53d8551d8f4cd173d0adc47186e71c500a80a,
  0x4b40d0f9e0b02d05df60e507424403b000cf59442400cf74c63507000cde7aff094ec0000dd1bad05f48bc82c0b4157db3a0e4cd000115dc232ec0006794d184914c5517c9edf404008017ac2a2ec9a,
  0x4940005c23e792100345d8dd146c000378b7b47d6f5973b06c2050bd1bad05f48d25770b02d01c9a45cec002607067916062197b86f4767540801ab245c00d1763af90b0000d6f87371460d10ecdef7d,
  0xbc93d0700697dc0005320033daed3d0000d484bbe7b46eb7480b02dd25f67d26012dc2707b2010065a5c069fb5ecd320000d7b78bb407d6f6132ec07018a73b00197d1bdf260486f25681de7b46d2349,
  0x39ebcb7d0496e56c05e516357c00d32a456c000352520c84189214c86b709c1033b2d48045b95be7969d1815a5f48d402decc38ed73a4c800048254f5ff0555b0033dd16b74f400484bb4c812096ba,
  0xe10380dd86e53a4421537a41561800cf74ca6186001890e1070dc2d0f757d2054d5b46dda65e7b62d936657c2208d6fced5b01401e901958b7ccb8669c461671661705b84a398247857c00deb61b7966,
  0x115a20098d7d84b132b0048145d5890038457fb4115a26243841fb561b7d27837ac80211b3805746d237c064175d762077659c58d6533bb5c4c1bae4634001b48d70b04c2c8665000cf74cb898d00189,
  0x80d71d1b480b02dd42b265bb4008456897100353a959600004231775b8066341d0738f29cb283c7d650000379e5a74605697d23500b7b4ecd890c838ed6b66340027989e103841d5fed586df437ed2b2,
  0xd20c62e7811d1badd2349981c2707b21c752010065c58d634001ac8c709c1033b2d4804653c05c5960458d019940000d1afb20108cd581d0717e0b02dacb8f29f8880b585f7b36580003567a5c19,
  0x70196002f28237d19d6e70bb20118d001324948318994213c06357e82067709c1033b21c752011715f800037560717e0b02d65867e63a9b2772ef471dc3b86c78f5f8007080cec804ac8067017b00596,
  0x5c98d6581f07a567ff7c4c800495250000d49462210834c9945f9776359adf01c0832eae8565f39eef401d1bad5a7480b02dd242a7d9f4981a212dc169d2500237e3d9619fa9ee0716680070bb200406,
  0x3265f01716101f0782c0b5ffacb7c04c0680d7ded17eecd890c838ed6b65c400d32a35f800035c11cfb270804d4a9c032654cbc05c58407c1e0b02d7feb2df19601ad5ee8794c80070473ec9c20100c,
  0x5cb62f0278dc02c0b5b10300003525995c27040c1cfb201132211ede2f671f5bd01bbed8a78d942c0b5aa0300070473ec9c201352a700c4c9715c96e07c1e7ff7c9580229cb283c7d4c800037b270804,
  0x54d59007c05c5845f42c5b800cf69b5f4005c76fdc5710036bdc02a0adaf5c40003678d942c0b5aa5b80001807bff8104d320000d496650306c1b46782398eeba9b241f07b721bc737ffb8ef77d01fbe,
  0x613705745514db10118d00345cf5545741657400def40d0d74155890000d1967146a65980678201f0785fd19325b808bff7bdf34004d64e04035d3430b16e0000d64039e39740000d5bb625d3beeb77d,
  0x181eddcb444956e7491b0051a66b46124531545feb4650180726917205be1ee0807c1ece9e366da0d03866900003438680000343966c006340601d322681a6519a00345d32bd650009958956552f001a,
  0x7d84b5d4009956e6377bdf412d0343ef855015a46433612d6e00361a9da4001592c3c001584dc05514db1634006278a2c18d5b8004940c1891ad11ede2f721816e7491b0059a69189e280c0000c18b8b,
  0x426401016e0000d0e9a40000763746eb4cd1245f2045514d1764000549320698d0011a01c06189756340146e6017f4654932069750010854c1e05d5a63400def7d04814d03435d74d15453014177d336,
  0xd1bad05c4917ef2154530aa6007c1e7d84a7055a141a7011581356b00575001fa6346d19fba5d400031251891a197447b78bdc8605b80601c9a5d590def7d04814d0343d345514c177d9f466da412d07,
  0x809af00398ea6c9ef4735d4005b80c5d412051a56bf4d21c7901e03ee86d21c00df012051a5d3407009ae1b467ee9af00345afdae0001404b7cd181717dcb981c2704041cfb2694005b80c4972eae975,
  0x659bd211250000ceaa601b46717fbaea575d1a9c21fb85c80749400e5022a78870000c03000496650316e21daf5672ef0017611fa14c2a19c4a4980c000875b80c4977ddf012697bea7a360697519c7b,
  0xe2c60d10654680c03f94ea9d246c013b18954b8a3b00046c017b40601c9a80206d18ec6404917c121545345faf205996f87b3b0000300fe53aa495c27069c1cfb2011695ac24089720180229cb283c7d,
  0xe2c608456e04cecee12519d6e00345b05250009ee9248e555201c03624ec0000c030000339403d251891a197447b78b180ec9806717f4654a9ee54240496e847b84c8036240c000661be065b80049462,
  0x1ac7d42db92100c0000c5b89ee929ed8a48e57a9b2575a7001ee38c01d9615453d95aa66400d9366658001e5906400027ba454b7d920671edc280bb20102159d900009ee929e548129206246865d11ed,
  0x5a3560760283f46054221256dd600100d7a04f3ce142eac3a60d9900009ee924854a9e80812085685b800d8f6bdeb796ec7d0000c030000309ee924854a9ee577d0496e64398b25756640159d6dee81f,
  0xe519f6ba020696301001e3196d9453d43b464000e5297d184914f506656f01178ecda0ed73a67c0014c55e53560775883fb3e119fe14190102a0cb3c5eb3500a656677766400d87636a59900012df16c,
  0x6a56856f56ebc2ed61a66a4000a853a5f9406b505ebb76a4000325c19e877b462707521e75a2248a6432e4f456d1bad08816125ff14c2a077ae42297edf5067c00d89ed189c1d4a9c1f49ddf01264297,
  0x155f4df1ae0a8326d3356bd6addc3405815995775a0020533c5dc00df02a0cb35699af00f580d356cf168051b4003636d1af002e4e999b11a2f6b8001e4675bb2e4f456d1bad05c16125ff154537d032,
  0x68045ed5d8edd9f0037cdf45514df46f1aeabc2a0cb356beb0008340533c6b8000c04b139bc6f0008f077559ed169bc001b46ec00d474f6d000df69e5a7460104914d770b830eb1770029ed184914f7d,
  0x20066a57227ba49216780821030005cbc06edbcdbd720037adaedf6f00015453ac9bb003addf53d6a4000325c19e877b46270752a707d2249d1e75a2296e67da9df577a5f946ec5514f506b9f4013b3,
  0x27952df648814ec268ec003a427a9ed896614d7254b7dce2488d99681467e61751b97500236e909e65073ec8085b9960036465966d9d660009ee9248e559f0000c5c8000325c224671e6877b49d1899f,
  0xb0175002026fc1a18d0b5b8005c89ee919f54a9edf7625985514f385d5eb3b1941cd9629c9a5b8083b000008035d19600175d13a427a9ed896614d7254b7dce19f19c6be63ba1a4083b060e8cec003a4,
  0xce1eb154ec1ec7fe63b8cd881015c3048177d1f6115a48d5c3001bcc1c156933ae19a070c00d1761d319a735d91a5bc000611f208668000209a9e794d10ec5b87b1ff98ee175dc863016016696e00345,
  0xdf7030c338d100826a05e516e19c6bd2f98ee05f18f46e2c7ccd805625c3049bc8441d4c86b0039ed341370c00df57214f380209adf205e53039e56e70dbf2748118e876f9d20056e000610c37d5c853,
  0x714047186618dc771000d8ed271c00ee1bf1edc60017ae9b9477568a7356e23587140070c12df17214f7dc0c30ce1eb04d6e01165e9b9477568a7356e23587100004f7cdf49ae06050696e0037c5c853,
  0xc9cb003ad14c55c0e0e0a830059e9e99a07100014c553b172df77c7af38c0c301adc4d185fd2dc5e21c6013a675045d62877d356838125bc221ac00198636f5c50037c5c853df7030c3387adc3049c4,
  0x7b40801b726c559dc3c0700001ac533b172ee0b219c617000801b38567ad54925065c000388ee1bd1e1c0005d4a1dcd700007355254f947340014c55eb5c403d08d581cd61f472c3012e3b734007a1a6,
  0xce8051ac007b78b1f37214c553b172f037073dd154aff21dd9068bb84dcf000876352184dd9001ede2c7cd18170585f81f4be51d284c050695d74400ce1d66c7ad19d8d42dcf0006b14c553b1c018dc5,
  0x1f06184dc60006618dede2e131f1c5001666136299411700001ac6b0006b12566d1b62a7b9ed341b1ac003b172154531adc0269c619863715ede2c811f1cfbc95a0741ee7b46eb41517f387db4b66dd2,
  0xf01537005514d960a9ab06828bff38010260034462559f01c014c55efc27098112ef62715c666b988ec7866db96af67d95ab003616adab000531578a54f72dc1b1012ffa7c1d66a096e480668007b78b,
  0xd18490b81d15402358dc1acdb18f3cb703f1ff86c1c4594cb42ea61258ec3f4fbc9a7c304db0000d3ecfb0000d3f4fd00323c89003b000358dc988b42ce5b1ac00d10ec5c86b008036278aefd5256426,
  0x69e790048e1841907415e50550100236cec364d83ec633f59b6933ac54812fa6c36c00e1aca6833a3f40006404cf2dc0fc7f3ecfb000ec364d895cba25a6d9bcb73ec009a2672f8ec002790048e18460,
  0x22f461242e69e790048e180510481514c55df0261630336c7b756db3f48169095354d93ee8e9aca136c002d0b390cfb00004009d50048e18e7918460d1849157152f8ba96cb3a3a6b25495003461242e,
  0x41936d0041deb2391dec88d1c08984cdb0038441da041c00d18491549e0b8ae7e10000001144dbe1107680db00394df48bd184914c55278010b9a7238dbc270618858a1ded36c000641d010022bb7d,
  0xc1f3c2007f18c951acd5365983ecb79ac6b00015e537d22f46124531549e010020041236df666da41433a4009ac2706228db0037cdf48e9e4601870722880839000001d04b94df48bd184914c5501002,
  0x20000d18490b9a70048e7ac19f001514c5517c9edf4040081a2b86b45c62160fd7b772dc06b0001a06404008aed18490b9a7df48b9e40123861181eb05cdb1549e14df405794df3031178666da40ff3a,
  0x401eb1806105109cf04018c819020e2286b00394df48bd184914c550100105c6b41deb1448e477b223470226131440005f94d18491549e010010b9a7239eb1adf82004036c6b0033ddad9136c005469d,
  0x298e6303f0fba563c04025f204c14819f10383a7e18b1010000394df48bd184914c552780400801054517d99b1433a1ad077ac8e4749a22b0614400df49ed1849154537d9a466f9422f7c69c3f23a79,
  0x18858205ed25400d18490b9a70048e7ac55df48b9e460e5051185006800442440279f806816ce8170645300b095c8fd205a4c1c7f254d5364fba3a6b284950020ab707b5c800d336bcfb53d173da673f,
  0x7ac601850042446101f47e01206b07a1c7fb38a100051e537d22f46124531540400417255077ad1dec88d22556820950001614794df48bd184914c5517c9e008010b9a723a797ac60185006833a25517,
  0x37d2849ac270618858a1ded36400df37d9e5dd180a1000530b830eb0950037d22f46124531549e0100200794144957d850285077ac8eec89a5580b14400df49ed1849154537d9a466f9422da723a79,
  0x5354451e27400005aab4090fb001510240a411304b61f02800df5eb42440364a126b0918858196407b68736400df412051f4ebd5e118d9000165a82205f7d22f46124531549e3648e477b226889c1822,
  0x14df66919b22f7c0fcd92391dec89a2347022556e27068ff991006fee33c2a013051278440a3ece67b1005009c50d30344d100285272894e94c8789c00127090e14c2855000050543502284c000df37d,
  0x1545326b0951e12530d9001ea1c54c0008e22872ef14700297d3d400b9eb69c8e51000a5f4f0b855e93947e080100db500000693236400010020074612453144d141fac0a851003461249508b7d27855,
  0x5b1ca9c6fd8b0037cdf4a177460e6fa3110000ec44108420000d108420002c0dd7f60007108000343b0ec000b83e109850f80014c3cd91825c8000343c0f00070c12df77be53a43654441debd048e,
  0x314f83fb29caa802a89100324c98c531400544d2348008821f330cc001224589763c004110341618410000350340c0026b7c639d0495d5180131c201638001986f7ee3d638002694cc27061606e7b58c,
  0x70c121137d6302104d8e269ebdf38636e3d118401bc6a8e23fcf20ac1c601c3034118f3311244d3825d344f091c64d239cb42e8aac9b2540491000c13e327ca9012a8002dcb3c70d239cbaa4cdfa3c91,
  0x1137d6309a7af7c638912038636e3d68046100691be3865f3a1807009f03b733c0858f331134e497864aa244000350c2a800144870b80270c12df413245a40ff07c2866244001453221c2e01002004d9,
  0xcf080001c304b7cdf404ccc10e18db1a46f68040ce98a07c13cf18f331134e09789caa3221c31400545f57d810040001440400801365c30484462fc02476fdfd85100910005121c2e01002004d970c12,
  0xee1bf1d8910005101002004d970c121103e24480200000118b269eb365c3200244c8c566da40fd091019718c70756ce1a46ace9ec2a0e62000036d8a100c50000462deb70c12638c56903f2030704c66,
  0x4c6a84c5e0037cdf42b0bc2ee5f7ec281317814e3c2b0037ec28dbee05d17b1bc67093a05e00338c2bb815c5d17ac9c24b7c7b1c3a0db000421440270f6200572010d904844200912000018858e2e9c,
  0x84c1308cc2a91136e2986537084003c8f43d67d36c000103e691f1331104e93ba589736caaa54aa0000d3f0db001484f89730800304c29ea7f3e8c1000040f8428b77bd077def46f1c23f0d02bc2956,
  0xfc2be5c75c25c304b7c178cc04d3207cdbcf0c22a85e0036bd8ecb3300020001238040089a145c3d8972df442c258b0fa2ddef41e5cd904b7c21c5ee6b748f5c95587a66da40fc70ceb078fc27e073c,
  0x1685e0008420fbc0ac0020001238040098b0f89a10a2ddef410a85170f625c8d9df7970841066da40fc2b1ebbcce87055a3f3045e091323306f1a8a87b0e6084001c00462c3e268428b77bd042adf410,
  0x5c82141facd042a084001440270f620057204b7c0103e108802389a62e2d0842b8fc341005ec073c2341342e1116bb86e87508400df4711bded16c5e1605ae678942c7604dc9acc04178001c46f749ed,
  0x9ccd836c00380e237e7530800544c13040033cd034e6b304004092e2a8ab0036cdaf4ccf75355557db40e0621485a152acaa00051e93942389a62dfd2000054bae1341514400010020077b145c3d88d9,
  0x18dc56821342e112ac59c24c13a07f8e1e5be0326f0e788b1c2f8e9c60e036e89a168b2bcdb003a4c24c106424c00681a63d309a488b1c2f8e9c60db39e89a2e852bce80014f4d94a870e700099288ec,
  0x2a71ec6cb73b0002048533085003947a307690367d8195773c0686384cec001513a0e8000cf340ce984e8003b0814e7000420f802636ff54b9e0901da5fa4096f2d3fc47a1f80642a0d040cf15e19066,
  0x1218064c2f0e5f408000121800c4320be347d8400e59d0e400d3345d842a0b02f656340c82f001024bd2e858f2003ad27b090109a29ce7e503e7a3461242ac0c8b9e4613b0cd05d5a0401a6903f2170a,
  0x70c27c439120f425d150be84a18a30bc004cd4b85cf40014f5289791915120000e50a454978554b53d42a48390002f91a85528390013150a168acc90bc00df2f20801c92005011e3068855f33a18d97,
  0x25cc928000a0e25898c932282918be2410ac5a8d2cc900011545246898c828c0053d4a9190a454b185a263251925ca000283a068228097003ad22cdd37a8e120007c4483d0974551491a26320390007f,
  0x655d05c16c001a0bdf40e448280a33d0ad2c4904c51985c973242f0013f4f2252c400c430f2f8ad0014f52a46428ad2c616898c94649728c006906118c0229e3e0109a084e7e50a03d0a32413146617,
  0x24117e5081774cd0bc009200fc2706160891f09d24000636ff7679ebc81d0e400108040f8210080136f4627bad22c49c24a7268269e46139f947a02ac0ce83b0f2a1c7f8edd566da40fc6388a3e08040,
  0x2bcaf00151320c8000cf340d3930c8000b14a524870b30000d438b100102418aa2b40028300138a30034cd85a128000d4ec824000108040f821008010bc62160652440ce2ded1807c0e74627bad17f06,
  0xe40041d8de7aff076f214419d8972097a4e50022698b2461218c7082f3c80c9015c340d8351a1f97dca366da0dfcad2cc99154900024e3223d1aa22c70be3a718380af2889995e4a360990028ba2685,
  0x186338d06216117691ed7d881744210009a24709240000858de7b6200572010020bd07240390d03565c6218e0b8cc570d40041d8de7aff076f214419d897209794cf15e19863715a00e50b28031169ee,
  0x29769f4f0d40070f625c812df51a7ad071082fe9144c24350bc005b8a70d40041dc3049685b41d07f8109cc566da4425a81002f000040080108451e90800d746eb48b1245f154530bd070a8909e460,
  0x6618dc70bc00def7d70f625c82f2389a62c2741f411542aeb3ab93ba40ae1204c1ae04270002f2398b269c3d897204b7ddec3e108358b5685b7410741f0ab8109c106933b6a040ce47042ccc1a827,
  0x469eb2430941e7929c3e18605289dc1ec6b1e1d506417059c7cec1a690ae3f46b0034cd4dd72880009c270002714480bfc1ae7825076f20642fcf09941c340d9a809c00e503e50066264000d0367e466,
  0x1ac8eec91d2698b5308d55b991bc22e53068482e1401341df6cf0170db3b088001afad22fb255b992386fd1849154534748d2794c62c9a254228b63f7d8346933ccec1408800df34612453157ad22c9e,
  0x40408427d189eeb48b1245514c221448046890c267929c61289dc1edd52042041e330a820000a227b461245514fadc247b0108b754a7e503e7a02ac0e3b6903fcec2005c200034612453157ad22c9e,
  0xd8972e93940f842264357e33c13c4018dc56810b161d6670681db0013c0001802def7d70cd9d881259d72077385f9320f8420848e51c2b26a2d65d0bd0434e346bd946b003616b06b000442442100002,
  0xeb48b278067ac901885841e79031ed0f8d11f394c186b000060086b14480636ffe539e07762096f25c81913fb341c39ed1a019834d936565e7118c7b494811a07628c4f00361788810035377c7b0039e,
  0x27bad22d781245514f381ac51201e3e50901885806a79031ed8487c1ac00d184914fadce0555e09e0186b239470ac9a1ef94c1a120b81aecfb46804ead06b0034612453eb4063457e1ec00d184914c55,
  0x70f625cb7dce11a23812df37b59d7e5b41d07c7b26550d073b6a02a234341030417a4717800205d82640066da0e1881000841b10b1ec0014c3c0f47b0f000de9881ec000343d0f400080020040613f46,
  0xce150cec2928c35ecfb6680a30011ab105e1459c759dc180681d8788090b06f4d08c1cbc8a300051e9394a5d0710b4f7a02e10800df5c3d8972ce11a2385e0d7b341da0543b617800a5c35d3c2e0d400,
  0x4688e2b8511097c0d42a2284a08000eb43cce11a239782b9502bc35ecfb6680ae001695b4122bc004688ed184915507264350b88a5b5a58b4ae0003c178511095028c8e0d7b3ed9a028c0046ac417851,
  0xc14a8e31304000a49ce63868528c0023bbce707322000dec040f34114c557ac8edf7978db9c7239b223bd1c10b10c130d30a1ac00d8ef710c005d107204434243c00001008201ac3c28f46eb57812738,
  0xd3b872200015437dbf871ac00034370dc000103cdef7ddf1ebd048e1542a1ad470ac881b3b2e247355b37720436786f0d1a0d383228fa410c001ec131b20321c8d14c55df29e257acd881210365090fb,
  0x304cd30a850f8003a8e3c58cd0014a51a1a8ae2a2b0ac0036bbd4c9001424c4aa2a80019c59e61bc2cc0018dc542c592bc00147a4567c01af3704762064bbe50731d05c599c62759a28c001ac2a0c76f,
  0x19c4300051e9159f003c2206bbfc1a94034cdc11d8972074192efbfe50a32bcb342e039e687180611fcaa18a33c283e0f80027434d8972bfc1d1441906ba4e52970fb4f101f20a8f2325a069300c14ac,
  0x204550d582a7b64d88aa0037ddedeb5d107154a3d0f38d105828c0014d721274fd8b46a5e9e28c000103c10f4627bade288b125ebec85523b371cc430000410c51bffa406959047c00746bcdc3e4f51c,
  0x2ab41154530a9bb6c7386aba469050a79675fb620481d0ff65e338d16c5ce71c83e4841ec6feef07c178904e042a00a4c36849ce1da4b33d8c23267a1ec00544f132400544f030800dab292cc005d107,
  0x2fc3e0034cbbcc9000200047b147a4567c01af3706794e287417026180c2e8c6e1a6031a40017079e60c20008e4f45c19f72e64b3003beacb625c88400043df47bd189e125bb1ec0010ca323b7cdf77b,
  0x6c7640cb65dc0b31a6710f99ccec6104400080011ec51e9159f006b10c84efc28941740cdb166daa04762d936512c320d0bb2233706794e283e1a4af9c7083259c75840180611fc67c150b33478c871f,
  0x21c5bbf8410fd8a09c002050709d0962c40cd86921c2418d32bf8c50fc2700363bd869001325a16d07c3e0016359413080000441100001080431ec51e2ba4efd59f006b5d33721028044bb943620cdaa,
  0x70afe1a871330270018bce6fe1c06f3307b0008e41c81264690b86b1c86e21a0f1a400cf6e51ac00008110839470c12d89eb1108109c6909c00d91821a40041c350bba609c085a16dd581fd617a0bf88,
  0xdf37d286050491a7d0061190913c002400846b0929c5c0983e0000209c4f17827000020442070c24e50120f887d8972df37ddec2723869d04550a895043ab6903f31df71007b021b75a33bd5b58d685b,
  0x1acd28858d684c00008ceca2d68a92bc582a400c7b202f0af0033da68a1003a4e50b0abf7c0c30322000d31db210000b83061c6900394cda877ac8141d09511d51001318ef3ac43f178009e4607ac81,
  0x255910d4248002e4bc9531237c5600346d242ceb517ce008c24b2184a219c047507c1806961f038ec3a0ff3b6984c05c3a0033cdf2f2d5b58072485640fbf8922842c0a9f67d04c1187c1fc56c04a9,
  0x69013054fdac4410e0000342c0b000d1b490b3ade9117c24b2184601a738e5008010a2210881d8677507c0e82ae99e811438df1f4838230673b5eb3c14856a38b4248a6290b599a43280d73544195c2c,
  0x16c721b98ba73b87b47d020eee207826797641776bb940e00009f46124531577d22c9e008117ad070bba60f84fe503805017ac5f60fc38003947ad07d18490bb36df48b9e47f18453178080b33b5e96f,
  0x14c55e93940443ac273829c3ec0e798cc610bb36a1e3b66c3fceab131c1b0648513038000020477d09f4622c4914c38ce0ae0183a7094709c0018858749eda1c3a00027d1849df48b2780204438239c2,
  0x2070c2421f7c0e838750721b8ee83c4f0037cdf4641be0e0e0000081109c5110b94e915342346eb48b05449154530a838238807097c0d4061b88a2184f73427003ad27b097bb88d688c1d0a213c00,
  0x4c38bf9de1a080eb0458e0611db3911d8a6915b7c1ec2f4e6c731a2e880000c50fc80001ebdf37d59b649e05815c5217a65838411ab848475711c70d5b395a0061a400deb6160c5e0037ad876360452,
  0x4d62825d22230000350f264008761b488910037cdf528460ca8853889c974888c0012c40d05860860012734b1921400df37d32cc689e1f4e08400020e50957afa614c55205c30908704b7c2449ae098b,
  0x2318a11f0b290bdc70b9298ca244eba29224812a8a438000914d0994d62825d22244002992245a832589fa42814e0a60037cdf62787d3829800c7f1d2e4a40006804c1fc2c8c23000df35c230914d099,
  0x70c2421f9404b62df44413c6914c38ce11a08406084000081108394255ebe985370c1211055df43e2042421f7c09c800191a5a038d5b58e205b15c5cbf9dec0e0e1a35b1146a8e2fd1d9a421085d7086,
  0x1ec0000801bf80100020e509514c5570c2421f7cdf49ae098b04c6bb242ae5fab040750fe3831c7b118690037cdf45b1ba9c838ee0e000a73b86e8751da0f6fe021b86a0186bbfafd0d8360000204420,
  0x1d7894d1ed4ae812442d43787dfe4111c2d001ed9b274c4875437894ad34a0491001ed1605ae67891d8759d48c0031d348b9a24860022886c84210000350d210005393a884800037cdf4cb31a2787d10,
  0x9087df37d09c6bb242ae5c671a3ab04075c259b6903f8e08569afd00446d606aa7071d6cccd701307f0b1ec80211484fa1d0352d0b40014c5509c862d4bdc72832e49f0340d0000d0b40d0008c9d26c,
  0x1a7398e44066d8a1c40001932ce4401198a31c3f1a400d32c60d800008110839425453085c309087df37d0dbc1ce02d0b400084020442021c387082d0b400084020446901820e51c304968d589514c55,
  0x1dc8c5212d4f80d53a2125d10034008740d03400df37d2114e32a2189d1023000df382ce4131dccc2180001932ce4cc1dc8300394bf6077b0bd39b1cc68ba200001a067cc05a1b6060d87501932e2c83,
  0x25a5e9a4d403400df37d210ca89e1f4401f0000204420e50950846b0a88715453df41066c2ddf205ea475704678e0321a1c3048272006acc03f31c460908620d68d5b58d6b5bc2485d70011ec1307f0b,
  0xccf58691a6034000b77ddf00204420e5205087a91d5c119c5514e38c2468cc09570c2421c1209c6b2142a0c81066c3f004c7118801a8835a356d635ad6f5c2180d33077290bdc70b907d484b53ea0c9f,
  0xcc38416c5c0ddc2b262e1a00d0002100811081c309087e5012df37d154950b7a970471b140d034000b421ea5c119c0204420e533025453155c30908704b7cdf6051d6380345dd6b8b1dc690d9681ab56,
  0x14c55df48b278020441f0f83ace01f001c216c721b98ba73b8d69ed1f4063b878041905ddaee501f00053df37de5f03206e48bc30693a66bc4704000dec02045c308362e50210374159b642045217841,
  0xbcc3f084922d4bdc36743601d0001f0377d22dc10443adf2791834612453c0c3081794cd87fa1e0e064025c1ebe98451549e7d01dce44775463bcda405eb0ac43f184b42ea8ec3b15250210000dd1849,
  0x20738c0e050c394cdba6a1c7f1160e7d01707406ceda415a8e2d4b42480d0001f0377d22dc10443adf2791834612453c0c3081794cda8783819009707afa611455279f4076b11ff38204277573918c47,
  0xb40007fad22c9e0843af040c7086e229fc7f8160840007f4612453157ad22c9ec24a71d05c26b88750061b9cd084000741f0015354b940740009c11df77c037462788b1245514c1f706797ac3a18061,
  0x310c39f8710014a1ae464446b000cb53e1ea0d141ac00c5b182f869003ad22e797046015a4598662a389415800544ce15800eb48b9e5c1183461243e158f79ec3e001513b456001513bc3e001d275063,
  0xf82e03ca10a8538ec3f31d08070557d046ac432c24263c8151ff381842705c3681c067573918c1e12197158693906b3d32d3cc712d72b09c00034020442107fad22dc10b6870eb4612453ce27918027,
  0x4201c154537d3561ff0909b38187300b8a10a8f28ec3f31c46d603e09c4c18ccc0795a018a2d6c4891716c5cbc09800d735dd7b28d7f60120000340204421cc01feb48b7042da1e79183461249e0e9c4,
  0xe8600b6871fc2609c3e06c19330630b1d50080007f461249e7100f14c2e286b10a83f8ec3e0001feb48b9e5c11803ad184914d868cc2a09c00034020442107fad22dc10b6879e460d18492783a7100f,
  0x22dc30836204b9421c240e01f1d067778210037d008110341f7ac70087641485e10784d5c47d5b395a1670201f0000204455256fc08400d8de607c00cf5ca03400044020341fd1bad22c4914c2170679,
  0x20442107c3a70bc11b80c7201f00021df37d0448b169c30829cee1ba0336204b9421c241d47607e0f1b81f0037d0081108426d189e1245514f3729f9722192254210002013c877083809800df411,
  0xb04009c00d8db30b000d8763780270001fdf37d00811d188b125c19e45514c6081488084000081107c03085eb09bc1031c80346e07c00dec02045ebd07977307a1e79c0980000c022a996d185512421,
  0x9342c0d04031f39d6008d5967034000e9c10980007c020842700c8e098a36583c154370ec085fc210001fdf37d0081170c20d8812e502465330112c5817a98d8757200d09c6a174770d9660205525739,
  0xd189eeb4b822c492c05514c0fcdd7d29c2ac0c260305c0080000811df41f0842622c5a1b00d030037848e183446240d0002107f7d0081170c20d8812e5024653301105a1b7a903166d68360345525489,
  0x1cc741709a46dba753b80206e0e07805c10b54610440000b7ce5420e501f0000ddf411d188b1245514d1dce0900101100002df37d58b9570e6504c1ad8a78e045301338044000099f03400044020341d,
  0x19fba08000034020477cdf41fd188b1245514d1dce3097ac0401474aa83c41c6001c355b0120520d07c0000b7cdf562e5665069640133895853f018407c0003402df37d0441fd188b1245514f38c24a7,
  0x8344518335050000340208346124531577dc2473ce08b07dc28dbb21b91b0239904078040000081fdf37d58b959941306a97e5164083766d37f14b5212c5bcd8200000d15453ce309020731d05c810ff,
  0x14c55df7091d01f044140d5ebe13941707322dd3274791bb72cd8090c3c007b7008400d8f6b6b5b011c1e00151d8f6b025765e41307a090240014c55254140500003402df37d7afa6648075b012051f4,
  0xb37705e655ec100036baa42c0036bd8dad09c00d31a3098000080d0841008346124531577dc247407c11050357af84e505c1cc8bdf33546c3011779cd9f41b812e616fd6999090000340204020d1849,
  0x14222409a62c433462dec42a0500000b7cdf562e541a0d564013b3ed2ad114110037d0834612453ce02104008040000340204020d184914c55df7091d01f044140d794df0247bcc21bb360c02669027,
  0x7c0a001414654389e895341f0000214f7cdf4140d41f013b3ed2ad114140000d00814e50530477d22c552409a62d4cecb0646e125583014013df81e09f3cb8c3407c000080d14c111577cdf56b25404,
  0x2589309307c00dadb00500041f84ed412000020341414c11df48b15410df16b2540510c074696cec9470ac1205d561cc8d46f898fdf45a9f62db99dfa2dc19bd66da40d3b6c08a80290049ce63949c,
  0xab4350a812024000340214c11df48b15410df00ae5035049eb0abb2cd470225561cc8d84b7ec180b04c09078148244e07c20358dc98c09002429766d23c200000214c120a9a2154b707e422609b9501f,
  0x4696cf05c205e5f1b9f69947d693776bc110000d018086ec0b0000202410df37d0288b58b955901a028000e9c2ec8720280000b7cdf4091274658b959941a61164f00049580900002df37d14c090116b,
  0x818b8130000202b7d02c1046809f069c04794df16299413068205d6041c8110000c468551b06d6f779ddc200a8818b8200001f08000009b209da407c000080d14c55028090437cdf56be54950208b,
  0xdf37d58b959941a5900b469c116820044000281000002739c19e4600280000b7c0400902849d1b95a5db4d4858f040900002028090437cdf45502d1af040c0448b7086e2287d04c2a07f779965f5ec0a,
  0xdf0090408b58b959941a59011dd984dffc06925615008024000080d044090437d22f7c58b95069641545302cffc24a219c110000202410df48bdf1629941116b76de013de4110037ad8ee004c0000809,
  0x50a08eb317c860184682b6dd33422092893a4da38a4b050004a12347a2b0900002552e511f2c524868220000901c39084000082a14c660d05009c110000d0a853157091d09ac28070d01f0400000b7d,
  0x7025bc81904011051a942c2118c70099d30c8608e81400002026ff5481ae7962072f2064100a83514c141291c16c721a1be050000080954aff0696214c2a3239e072f206425e502107c260bda40c81e,
  0xd881c096f20441908765281a0578074684a51c21000099c78d4f421000090080d14c55053adce30901005268431444201c100d42a09819691f6050000240214d52e50350482a68804016ff10c1ae7962,
  0x57ae088000240d205e9084000240214c14087ad22c22cb82a093b2012ad689580d4140000908b2e0a8532255612926090000086246f8918022000020241414d52e50350482a68804016ff10c1ae7962,
  0xa882400002034091b81414c2e0901e69370007c0564010003f0b86e1bda754baeeb4151340109c0f07336ebc0100335ab4577bc05dcbb8dc007f01af8df779942700353bc424000090501d1558608435,
  0x34090085315414077adc245c1cc8b74c9a274791bb72007940d4b0cd98601c100c026055a400400e901906df658fad054000240d00814077ad14c55eb8150842a00424eac1c2c1f401c32098010034c,
  0x77adc245c1d0220a80102c1f0d30a043940d415099a4004000240d008220a814077ad14c55ebb560400f071f40c81b0982e040000340905055cd86e72f98d635a06c000081fcd56c7be5fdde6504000]

set_option maxRecDepth 100000 in
private def cert2 : List Nat := [
  0xe7962d881cd92f214bc0dbf876144702c00004010000903414077ad22c010ebc17080c1b88a7f1fe058010000d02414077ad22c5315738c24731700170a36ec86e02f997375a004000240d0085315414,
  0xf4140cf7f1536f01bc05640100009034100040b1274654a976d35217035e103757f37018140000d024020040b127460740454a976d3521739416dfd15c580d412ed2f90c4100000202449d1952bfc1a,
  0xdb9550381806458188656d5b66e3721f20805c235816106807550085cc28570035c403000090340114c550497d0b8427a005eab94b1412000100241d0500002bad22c10000010280a0000d0240102c10,
  0x6f1e501c00d31da038000285919f72e60080000d0280200409048531573822f0901552bfc5919c8e06b98e796200c030000f072f200c0808c056f00300353b1c080034cdb36bd4f7ad8f45d873d55f6d,
  0x79a4dc008c18070bf3b184c01a99ce680fe6082014c12aeb6be0cd2b0153a6890594e5162b01c004b94a526890580014c55c5b1ec70a505400dade403c000340200737c1807cf06418c0ebe8820147f,
  0x19c0e671fd1f803000090080100fadbfd5206b9e5881c0482a14c070b850324080780518331794070034cbb8080000a008090040d00fadbfd5206b9e5881cbc819f002904baa0442a14c557e1f211da0,
  0x1d4010000300c0000809034010280316a600305fd1952bff9406b9e5881c096f2f000723b2e7f405225712777200c000240a9805fd1952e505a189c601c0000c0300009034010080a00faa01c8eea405,
  0xc000040a168010000300401000030500400c000080b00c0005002008000340a0080914c5500c040145a1b6600305fcdf460191a0832e9942ae7962dd41c692f2ced210080000405000010080e7599c,
  0x300801de401000040040204c020000301002de0030000300b760100000e6500c0000c10e780300003d88030000100966]

private def cert : List Nat := cert0 ++ cert1 ++ cert2

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1.refute 10 10 1023 63 1373 65 0x4000003d5000000f740000c7d50001b5f74000003d5000000f54000003ddfffe0000000000000f3017000000480000fffcc039440000037f000000000000f3fec8156e7bf0ef7ffdca97dddd00f7de18a967d37000800004001000008440244060fbf0000000000000244120002280000deef3ff27500006f7fefa2640080fcee61c0e00400ecece9f2642000fceee1d2ec2000f42ee1e0600000e9ddfffffffffffffffffffffdfffffffffffff001ee6c6279f9e71feee6ce27bf9e71ff20080200804612d00802840000003eceec007ae9861fe3d1c00000000000180700000000000bfbf000000000001062120011000000020000000000cfffcc6ac1e000fffdffffffffff817ffbffffbe7f804f7bc78e95ffff000000000000 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1.cert (by decide +kernel) a hF hC
