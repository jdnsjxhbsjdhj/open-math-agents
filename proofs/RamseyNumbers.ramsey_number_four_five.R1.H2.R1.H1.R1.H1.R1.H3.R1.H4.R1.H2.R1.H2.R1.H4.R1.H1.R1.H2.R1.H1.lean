import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1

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
  0xb2b0500304b24d7b2b0595eca000d595e570035bd5f5a354d50035bb26c90035bc1304002f7be35f0035bd6af7bdc00af2bdd7800d6f5aaf2bc00357d6cd735c00d6efebf800d6c01d7400d5f5b35b5c,
  0xaceb3002b6d8b63d90003558fd8c00d5cbbd8800d5cbaad800d5f5bab2b6362ac0035e053610035e057600035e05015afac0126c000359d604a1262112400af2beaf800d6ec3b0c00d6c0200800d7b5f,
  0xb0f6d00005dad35db000d65354d400d6806dac00d680501400bdefabe800d6649da800d5f5b36369000bcd949c2ce08da00021f66d9c002f3652248582366003572fb65003572f0bc000d596659000d5,
  0xd976495dd4db9dfdbf5c00f7041023029033f3710ab72000761dd4ddc400d6504410003558edc000d6c0300c00d5cb8dbc00d675b357573fcd6721c72eb6e002b3bf46613afcbe9ad23490b1f6cb1505,
  0x36450dc708b6f2ff75dd80035590dd400355c771c00d6f28ca000355ca72800ab36496768da4bc52c591ac6d50f6a6eac8db5d4dbb72d700a33103dcc6add000355cbdcc0052c5950c6d1ae59da4bc,
  0xde800d6ecfb3c00dd148ab364967682f36552eb372b28ca72add85d12f2ccb5a42408f6b6081eb09b3b6aa89e0de0e543379003594310c002cade378002c9c1377b3306b2f08de000b24d795ecdb2f77,
  0x430e1db400d63594c93200374522acd9259da369acefd52f791984e6b6fc23490beb6c442cfb42d1b49a4175434142205f6dd775c01ec8deb7bdf2392d36d003588e37c0009d278866b77b002b62f1fc,
  0xdac044c37e003584c1300035a01004000d5d5cb82fd8f72cbadf400bf774d9b7900081bf774002592f36552eb3d92acdd148db47e195caca376ca72a12f2ccb5a42408f696081eb09b38987837884d32,
  0x5ecf50d0f1777600358d6cd5d5e383658fa28bee00001984e6977f0014b5236472b7612f28ca72acb05d967692f365aceacdb72d2c0a8239a46948f1e9df17b73df4c5df90f376b00d0220c993dd800,
  0x40800d9eb3de7651984e6a1adbf331270b3bea0605f2e328c8a0330e0580dbc29dc382000d5727810035bcbb2e002b3ab36496767db48e2a379da54b523761984e1977fbf1adb48a3be8b3b4780dfad0,
  0x2c5a8e1800356779dc002f384d8f85003572f7840035fddb8300372baafcba376002e6ba2e8002f7be77200364ab2b39654bd9f6d2a08edd8591ac6d50f82dc9c7db8ccd73734106a02902db400d6502,
  0x7cf8b000d59d675000430d15de28002d0aa2c213e2400d5f5b3678800385db75fbaae8e0f64ab363da779d9cc832a77dc386da2149e0989d0290aa2554805dac243f787000d59d274000d59e278000a8,
  0x8242a34cfc768051f905895106902901c91e3639e3800e2aace1362ace752638be37656819f0983f340c5545e41538d001a067c3f67c00e136fe31d9088d05742b10d9fe34003575763d882e38c000d5,
  0x14b87e2385d7eeaba383d92acd9769de767320ca88f891af8ee196ee2b8fe419a05f91000d5d5d8861cbae4000e342908d52e3c00d9785ab389e236988f64d9f6de0f79d7eeaba368806149e09825274,
  0xe176475056149d3e1f91764d3e32ac9d098273923358b08823629695acc724793e4800355f1e4c003558a628003558b62c00ab27427098d7c179d5f7090c39b99b670570bd56e4800355f77dc00db456,
  0x3558d63400db75fe3017d92ace5aaee00579b8243e8de3d83a9e09c2d69de5c00d60f63d800d60fa3e800d62aeab800b035fdcaeaba2fce53952d0b37eb96000d57e9fa000d59db9500082bf7940036d,
  0x2cf9ce19addecb68279a0006d1f9dce7000d6226e6c002d389ab8ce151d7e68005b41708b805b8b4e6400db75fe3017ab0cde5cc3634229e4b42a8b0e61320bcde3db9700358d6632e6000356799e400,
  0xe7c00d906b1b79dd8f6fe11d4e7800d94bc77dd41535c409043fc0ae7400d64ff3fc001b06769c6700364db7857505274c56e1f88e45d934f97d7f8c05eeaba2ac30d8de6422e6a79341d7152aee6c89,
  0x111e2f400d5cd52e0bb2f5f1780d22ec00ab0872a0b0db75fbaae819fa01645aab6b769c9c2d4536ffa0001ac69c68adc00d5f5badead366ad0036dd939ee7dd4dbf5cd8cffda40388fa0000bce126d,
  0xba0b128da569055254bbd8f699cfa10176b467a200359465190011e48c0402d0fe8400d72c37c6c59cc00356737c400e836de0f74ab0872a35fbaae8ab4b128da5161a42d4952ef63da623d74034336b,
  0x62400d612f4bc002f45ddb75fbaae8b1ba0e0f74ab0872c364e8a775bb842ede0349fae8fa46b9df16f65e3017e642356fa20005f179aee900025c94e01f705ccce33a3003a0db783dd2ac21ca8d7eea,
  0x4d16b5f40f0de246f400d61344d000d624691800270b36f7a2003a0ab087db75fbaae82f45de88b3e94a32d5a42f400db783dd2ac2a35fd9277e036fe138805de04bf8c34804da58989048e940035589,
  0xdb783dd2ac2c35fbaae82a0bd15887149a82c56e69c5e16fa0d916b68c230f32de315dcb365ca9dbca3a50036de0f74d7eeaba2ac2a0bd15887149a82c677e22ad174b05b9a7179bdaba462609b0fc04,
  0x303706f400e836de0f74ab0872a0b0d7eeaba3642f456149a76a05b178b1ab6775b85ddbf84e2ba26f7a5260ac9d29aa74cb9e02ae9817e642356cbd00364e31f3d95dbe9800355ef64c96315f37cc00,
  0xd938be8087d7eeaba1bda6b8d5b8b128c95695a41638d0036de0f74ab0b0d938b6f6742f7a0e8b63e11d4159d9e34cde3400d936de0f749d2ac2c38b2f7a0d94bc331dfdc38d15ba2000d57be9a0036f,
  0x74c56e1f88e45d934f97d7f8c05eacab8b3e4df725c98a6609a64002f7a0db783dd2ac21cb0d7eeaba364e2e74e3429a66775bb6fe10237515215a99000b128da5a6456318bf752990036de0f74ab0b0,
  0xab1d41585274f87e478c05e99e52fddd380e4a990008520f8de4800dbf847f38d0036de176475056149d3e1f91764d3e3388ab392e5e991505775e6e34024786751b0aa9e78fa6400e6b64db78575052,
  0xd5723a8003652f19ae9c00d67581444f887a50005d17f9be8800d9379e52fdd8c85e4b91e6ba0000d700c02bf794df39705e35e3085d94bc8239a0001a07398e5c00d635949f9100385db783d7f64,
  0x96766bf6fcbebab71ecc19706b2f81c20d2c2609eac00967691645d5210f692cfb4ad0b47ab00384dbcd700c02b96e8baaebbb3a988c5113c4de6dd405eedea800b94d700c180701ae6fa5e9c4cea3a9,
  0xeacd7eb08921766e378c20c17e03ab00384dbcd7eb37771ece1645de369b69079249aeeb000e136fc12c935ecc19706b2f08c278d824d2e04591764a69079249aeeb000d664a92800acf84dbf04b24d7,
  0xecaead4beb2cc182cb5258705c23e6d4c1f7ab000d561d87000d7ab79252ecae136f00f7771ecee3609a6c91348791c14cdcface3365332082d0b369e1429bac0001708823e6c5f6b8b42a97aeb000,
  0xdbec900c02eae23d7f72bf2fdeb7aee6c17e3187d96cb77ecd1e470b39dd820ca320b42cdf769ca6eac001507c1f4576ae4a6b8af1c0566a1ad2a7ae00304b24d7b3306b2e74c2086c27ad0036fb24d7,
  0x601a95e7fc1b09c23ab003ab35eade4b84dbc0300b5fdc8180739706afc61f9be50b3aae7f8d05415fae14898091ab46d6cb92df0e6e3b855eeb800d6edfb7c00d66348d000d66abaac0035eade4b84,
  0x44d130035fdcafcbf79b3d85415c7c1f5ab6b8af288b42a930e61322a42fb65aa5a6dbb73ae0035bb66d90000200e23eab6fb24d7b2bacb3060b2d4961c2305d4ce6c7deb00035eade4b84c13abebaca,
  0x95e7fc1b09c23ab000d700f5fdc8180739706afc3db942ce7f0e4362616ceb800eabab0136b35eade4b84dbec900c0288facd7f72bf2fdeb7ae05f8c61f65b2ecdb3a9b820521e4b444dae15fac00358,
  0xe136f00c02eabab2d8b52578d806cec24d2de35fdcafceb2fd88fad7c417e6c571f1e06b456eac00d7cd700c180701ae6fa766aab15057338567b9ad1f3ac003aa35eade4b84c13ab013acebaca0601a,
  0x637af0bfb0000f60101002d0857e231f3af0006d1f90842000d6521484004cb5f05f98e22c9026cb8e843568245b03a3d957010522ee4a257ae003588ea3a00392a6b9124495eada4167ac000d7ab792,
  0x42fae0036dd7eeaba299b1b8cb16c3d8f8805fa2ab3832f7a0d92aee039817b92eb0982709eb3932b37aeec091255a41662303c113da270bc235a79200363e235fe3017e16eaba0bb805211585231f7b,
  0x245a4ebc002ee01158c734b7be73b00035fbaae8b1b8cb16c3d8f8805fa2e17b0254bb805211585231f7b637af088305bfaf003a46bbae1b052691074249102d21ec000d610942400d610741c00d6359,
  0x22699d8f88db75fe3017e8b832f7a0baae8d93afa6897247b169059ec400a6b8bab62324483da5f26b9a43145a1a9d7ec400355f27c8002d0b322763e235fe3017e8b83e8385baae8d93afeac59ec097,
  0x5759f0f792002acdb75fe0e992f7a0e16eaba38cd8f92224b32d3b1ab56ee645908e655acc7c575380796e8f14d4ba4eca65000170895bd4312d3b10dc0fae23b20035bc43100035bd3b4e002ace48b4,
  0x8c22260ca5716ce5ba3000480e99ee5800ab0b4d92992f665da36dd7f83e8385baae8ab6775b8591779225f7a7c49808d6be4800ab367d975fe91ae691df76c7bcb452ca0c7e2b2c775faca8c83155c,
  0xdea019cdf14849832817e8e23e201367bb0890370e96ce8c001745f9c3b00036dd7eace0e992f7a07c41799764da385804cadeb922d365baae81645dec3a36796f0e830573a300363d96acd91f1a6b93,
  0x358d66489200015c53777a3002acd92992f665da367da765e176dd7eeaba0b4e4ba325c91e91df149dd320ca850a619da76905b176237b388e4800ab364a64bd99768da765db75fe0fa0baae8b1b85,
  0x8ac00d6f3ec7000d6f1ca6400e176dd7eeaba383d92aca66c62f7a099765d9f68e4a08262ce4ca13b34cc323a3ec45e151e1778e1149199290cb240a9cecb25790e0017994009cd219cc00921dd14bb1,
  0xd621d87400e4a9ad73960035947792002acd936de0e65dbf63de4bdda35fa66eaba31fc7b67c733fd07425a35c487692e78500c0a88ce91645d0a8319d15598098e58c3850c8cf800d5cb92e400d662b,
  0x331bd2fe140a58a328e30bc31674bd0033eab364db7839976fd8f792f768d7e99baae8c7f1ed9f1ccff41d0968da75c2e4e90f82a0c7b08758a153b346f6bed00061fb13acbf10d8becc00d64e8ec400,
  0xc8417e0f799dcb93fe3d15852278fe6e787b4ed867ad7cf8fe002d4b573e0035bb4ed3002acd9265dbf63d9f6de0f79da71ca675ce175fbaae8c7cbdcff1eda341d09218ad68cfb96263b4014eb10f75,
  0x2e75cda7679dcbd86817a671ec83213fbb49d00388f9e40cfc154540aeae76d5d2d0bf08a79ed400b275f272ce27acdb2e63151030140a48fb4002acd9265dbf63d9cbddb75fbaae8a675cda61ac7b20,
  0xdb75fbaae8e0f64ab265dbf5ca6763da779d9e772f61ac7b20c84fe00e23e7bb5017b7414b115a3e2f400d663e8f8000140aed9232d4a5693b70007f1747e41bb600364ab36de0e65dbf63de75fbaae8,
  0x155d6ee800db76375cd3155d9ee400ab67719865dbcd234ddaee000d65284a0002248721791ed400b3364b26cbde487217a09d3a0002fd997790030435f063fb07c267499400c12c9b3306b2f083f800,
  0x4146201503ee400db783ab35fbaae82f7a0ed6fde17649d391e58b32d2c825f8bb1e094a36bee0917c8bf317baee75db0f6933223b1466195526b02b0a65edc06a31f8ee3800e176d2fcc5ee76941456,
  0xbf7b8dec6518bbad8f6988f5d41503017b80038834e2376769ee8006b77b6a89b5af37b7336b6f34b6614849314cce384800d65334cc00d6f34cd000db783ab35fbaae82f7a0ed6fde235dd8e77da77b,
  0xe1c00db783ab35fbaae82f7a0ed6fd9df7b19462799e600363d9566ab36dd7f83baae82f7a0ed787795e6cebbbcef3dcf1e600057151abeec00d6f3ace80014853a8fba0036de0eacd7eeaba0bde83b5,
  0x79800e3bb8ab09c2636de0f5fbaae82f7a0ed6fde17ba79b88e1c656b77b6a89b5af37b7216cdadbcd2d9851314cce379800ab36dd7f83baae82f7a0ed6ad88f7bda462e31d759817ceb9bcefbbcf33d,
  0x75b5c70c00ab38e27098db783d7eeaba0bde83b5bf785ee61279865dbe23d8f697980079b8eee2ac27098db783d7eeaba0bde83b5bf7858486518aad88d6625769ad20175c173139b634570c66e5b024,
  0xed6fde1764158581546618566ab4a3799a96ac982538b7ca9a2ff87002e4cf6e3cf2e1ceedfce90275b5c79800ab36dd7f83baae82f7a0ed785e389879856154661856670ee4cf6e3cf2e1ceedfce902,
  0xe2ca32c786255a57c8536b8c51a9d6e3800e1eac70ca8db783d7eeaba0bde83b5bf76fd7299d8e77da4a32c7864161a69452daf1e1a3206b77b413212d51c4940b47000ab1c32c36de0f5fbaae82f7a0,
  0xba0bde83b5bf7855b96bee023ee00047387ab1c32c36de0f5fbaae82f7a0ed6fde1764e2e9ae3aad9dd6e19788760c7ee3b908d8d630cce38003558c6300005c22df16e25bb90015297c43ee000a68b0,
  0x2f7a0ed6fdd91c32c0a8e1d1ce385219f869dd6eee16b26274e2f8f330cd7651c000230f152ee000e1dc3ab36dd7f83baae82f7a0ed78eee0a32c786deda51a38e002ace38984738770cb0db783d7eea,
  0xdb783ab35fbaae82f7a0ed6fd9df88472ad1656ee299f08c3ce315dda432894fc0159f0016e9df6fab45d16785d916b26315d4f8ba6b14d4894e91aeec85be33653319f788c567c00db783ab35fbaae8,
  0xe23755983f1028c70c002f76dd7eeaba19fab383e80b42c391dec652a93247223da41103f8c05f9be605e89d14e286804400db783ab35fbaae82f7a0ed6fde16ad9dc65e219f2d0aa2c3912721267c00,
  0x848000fc40ec2250176b46de20009c2cf91764002a0a32c78669453169aeadcb570c0067eacdb75fe0eeaba0bde83852d0aa2c132e477b278651896604788d8f65da7893337570c3f100e28e81100223,
  0x16c5e330917b1a4175ec00363da7650451cdb783ab35fbaae82f7a0ed6fdd90651896678a795bccc0a8310fb708498ad4b1317a71788009c4c5375e9ac3122d0b02ab104ca71003583b7520027087465,
  0x2f7a0ed51c67c1170dd97b2c6bf465189e288f6fda78c05ec5e6fa2b0fa425793484d231c107b9e338c68449e200388d8f65d741167d1cdb783ab35fbaae82f7a0ed6fdd936878b7b6b5ace2f922d85a,
  0x465ed3859f003b5a8e4a690e1246a0e589867c00d635945d170011cdb783ab35fbaae82f7a0ed6fdd919f045c3765e2dedad6b3962d85a178914a1a4dac0414d1504400d611545400ab36dd7f83baae8,
  0x68c5aadc110038b7ca9a2fde2001ae6905a76400ed59f764aa261aee589567c006a6a0766e4cf6e3cf2e1ceedfce9197b4e176400d664776400ed45a1791767c95e58986a6a0b933db8f3cb873bb7f3a,
  0xd6758d6cd5d5fa51262114226365d09c0be124006946778c002d0b04719f002bcd6758af4150523247000ab364db75fbab83ba3852f7a0ed6fd47011158581546618566ab59f2c0a828dd92d49578898,
  0xa38006c5ed1db5c905020164700358d662188400254b52c4a3ab0872a01167f61d81e3126328c80004761d82c07b0506c5ed89876d73699050301632000d5d5dc89b4b8898003568e7b400130497b000,
  0x260a80459fd8760b035e00803b24fe88ecd1eacb562628ca47adcc6a4158000d5a4290000d5a56470005e1d1b16d06d8c800254b52c4a3ab0872a01167f61d82c08ca2191c4ca39a5adc4c0005a16da3,
  0x8c8952d4b128eac21ca867ec091db7adda3a4061318bf3179331cc3a547aeb9e043076dace59a81f0aa3ba540004760b01d0d976967a230775d893a1dae95000d5741d000358d64ef8c800ab087b3b09,
  0xdb81d092261859e9a4c89a400d67581385042c5112b6ea5400ab098254b528c872a01167f61d82c0562951d5b56d08019e215600028eac21c11b035ea547b1e28e1d36e6a466e7d6679a9500011d8760,
  0x8cb241987ac9b6e7b04c0035bc8a69002ac260952d4b128ca80459fd8760b0158125ec6c5ed1d880dbcb9d72691407b89a47330bf7d158000d57d1f400011d83617b2aab01020151e48c040400a89295,
  0x8887f1d48089b65da623e235da81043200e8452d4a8e284400d612a4a800d612d4b400355cea8000d662288800d80200758060000b08822051c56000ab087c9c9804761d82c0d784c562b6d88d79a66d,
  0x9b69584400254b52c4a3ab0a80475eafb61d82c02604c5608fb077eab9ec602116ec8088a24143698984c000116037eb02111e87b89b6988e24e2075a82a333211000d5746a30001160360abb7ed86c0,
  0x9b632c93256c9af1644c00011d7abed8760b015823ec1df9807b2118f4508887f1f9bb8880004580d82aedfac089b65da60688e24320cad7403201cf8f5bb1863d000d573dcf00011d83617b2b6d88d7,
  0x599ab79a8f000872028f2609cdedaa1d68f002b621e3de2ccca80611bf86a3c003568f8f400ab01167f60b01d9177a2e23b074365888002c4a3ab0a80459fd8760b035e2d4951322278ab6d88d79a611,
  0x2f1651f87fe19addec6f2cf8b818cc329cf59400ab19fd875e691ae1ac6a6ade6546205940508024ac9611d1650035988220002ac21ca3132222a01167f60b035ee7e26d976988f889c28f691ae1a867,
  0xab0872a01167f61d82c0d7a22a3d65ea35ca6619691ae1ac6d1a9e641102c7805033204b7212cdb1594001f87fdede379b1ec83216bde2c94d79a632c921900359865e6000b128eac21ca867ec0d96b6,
  0xda623d761ae2365e7f61d82ac1d8805990307c2a0163a2ce3b03813916b11a01d09267680c8880001404ea563d71c022609cd72191d86d40a906d0052fd0591c7486400411b70287740a190004c2c4a3,
  0x88011b0226da62300f5de2365ab19fd82226dcca1dd9e599039142a016b2abc74038136d525262450002b0a566588ef0e3113e71091400d63593e4f900359d601c0601a3bcef000d5a522200011b0226,
  0x35a1a802408cfb9576b1d505a3c00d64fb3ec00270b399d2681a0436a1900358499260004c2c4a3ab0a80459fd8760b0165125ec8461989b69e9e2300e45270b37cb8bdfa674a4dd59400d612499c00,
  0x3dcf500357354be7226d2e0be00357d6cd5d68be36223364017461a331a13b42401a2e2f800d60ed3d4293b4001f45e415041ee9400011b0226da623d761ae2365ab19fd876003aaf0a9661dea3940cc,
  0x3287b1d0327a5d6678c10768d2f800046c089b6988f5d86b88d96ac67f60331a1a802909023ac63c1d505aece63dc00a3c11b0226da62300f5de2365d836b01013a52afa8cbe33030684f50a4be00358,
  0xd721a2e76f00c50126ac67f6b0137e414f62307f07559ae8c16842908e551dd039480a0aa3b3dc00ab01167f61d82c0e7e26d9769e9e2388388d74038668f2f8f7a8c775990307c2a016afae2548bce3,
  0x562c17b29500a11139c7d721a2e76f00c50126ac67cf772005025023f0fa1dc7608f7394cbf0a83165cf700361d81051feb10801d090f5678f9684de7200004760d86c0d7abe562c17b29500a11139c7,
  0x2f965000d57d8be000d57e44c002ac2a011d7abed8760b00a32c44c59558b04497b2112f85013a9571c0200f6f2e75c868f7270b3ad77e60206811c8ac4c3308051fa6c3f02a1240004760d86c0d7abe,
  0x99acfb4ad0b455100358445f600049ab6ac2a08e3dcf7002adab01167f5eafb60b016513865b05587db6f2e68a2cc976c56500360b03a87b76525dd17d800df388a29d1001c7dbcb9a288f8f44c260c0,
  0xdbcb9a28b33dc4c301a109023ac4fd8f07e1fc1f399b79c8773f400126adab0872a01167f61d82c0d7b5dd72c3df1c7ea0b313866197652f0f76b3817b6c8b1ec554a5f07c67544fc64c77014c47da90,
  0x2a01167f5eafb61d82c0015033f5c7ea04e19865d97a7b078174558328b36dc771a9f9e20d231cfc792660c97f8e41d39a8d3f400d97601319e3301d684230a63c9c8e67e40001449ab6ac0459fd82c0,
  0x3f46b1b5e66c71ec87203dc00355cd3f400126adab0a804760b01513f76b011051e8661fdc7dbb6f2e403a2a302cc1d3deba8f4c1260be3dc00126ad046c0868fd4146671f6f2e5c83f40086849ab6ac,
  0x767a46bad2cb62116ed1cb07a5472ab4328b3cfd575f643b65389e438800d610e43800355cc574005715d0815100049ab6ac21c1167f5eafb61d82c0594f7da402ea295dbcb9d7299b068a560b3130bf,
  0xca32acb32d694aca39b491f372fcc57337c60f88cd8becd0ac000b325de2e4c9b30dfd73000046ac21c49ab4f7d83617b0e21659fb00fd72b65195d12cdac6b45b2b1aa720001645dab19fd8760b035e,
  0x6b2cd2fcc631476782629aacb07c2ab250cdac043d41d5732a0cb2cac32d375b4b712a25dcce4e3b3943200360d79834aadbb652a00011ab087126ad3df60d85ec38ac0d7abeb05581645d2a19f545c8,
  0x2fc673f432002c0d7abeb0558ab19f6cf61d805d1645e6ca2141ed21eacfb4551b40f70035bd0cac00049ab6ac21ca80459fd7abed8760b00f77b05d166c1560e22b07a19a218f5ca17898272ceca247,
  0x4aba8d94bcda7a7332cb682c90a5288976b60c00d72992ff1e3f61ada52a002b6d88fdea04c2fc49002ac0459fd7abed8760b00a821c49ab432adb6235e692b2118cac1d1b2456345c984cc9cf7ea36e,
  0x11b035eafb610caabab450b0558ab11c2276060f1f388977229a35cac8c8f7d17463dc00d72998af1e72000046c0d7abed8432aaead142c15606b1eaac470b32259fd80498f78b596cc195b1c8720,
  0x7239360cbcda5ccb0d2143f6b04e254401f030fc60c00047608910f0740e02cf643c00acdedd7814b1a7bb15cc002ac3dc98046c0d7abed8432aaead142c15606b1e99f3f4c431da2130be07ccd9bd83,
  0xab4501e86bb05583dc9860c49595ccc8720737a871f69e9c656b49bdb22507c29604490036f4a84c734006c5ed1976f7284c2fdcc00011b035eafb610caabab450b05581ac7aab11c2cc891771f38897,
  0x126ab1407aafac1560f7a675cdbcb3c8491c82904ab1e7e952868c407f696892a003a87b765ad8bcda7a72549171f076970627b04e2d283336b682250a4f7002ac04432470b322761aad9fd7abed82c0,
  0xe2270d76ac0c91c2cdb14848043c134a800126ac04432470b322761aad9fd7abed82c01407ab05583df5c4a9b1484651f9af5449e905a5daed243ed100ad0422cf3dc000475eb0360d86ac67c3247089,
  0x3dc11b0226da623d7788ad83247361aad2a23c8cdb1051eea3330bfa81ca1852a00011d80f7b0226d976988f889c361adba7126ac0c91c2cd9f4a89524690914bf27b8b4a800047603dec089b65da623,
  0x3ddec126ac0c91c2cc8967ec088f88d75d0d97b09c3a42552143c1343c00ab0110c91c2cf61aad9fd82c03de26d96b6da623e235d9c12a71d524140540c761ddb723c8cdb0f70007b186a3a80cc54800,
  0x43c00126ac04432470b322761aaf60b035e3ddec43c7a174e2544b66b5a51972dcb32aca0fd72ab63dc0004760d84f77b049ab032470b32259fb039f43f699b4fde20c7e6fa42576f8050f00011d8361,
  0xba48c8950ab939ed82348249b86700011d8432aacf71aeac470b32246c67f607b1ac1a566b035eafac15624719ca6e7f65adb69e9ccc88c2a43e14e212a170ca04d9e8901d54800d66334a80035691,
  0xe9e23e235da8e70868cc682a00a42408d52200756de2523c8cdb0490035d8925504c954855200011d8432aacf71af9f1b049ab11c2cc8967f5eafb60b01ecb04676b15829869599529b76fe2223e6fa2,
  0xd82c035ec3d735d05ac519fa73dec1b19587b6c7b208420f7c19c00d8760b03a57b3a83dc00d8760b02c935c18b2c49e96c6b31c719c00ab011b0360d859f0caab470b3124f71ac6ce7c6789b65adb69,
  0x361d82c0d7abe59958b07a57b2977900035f6154b60e9f5cd75cd4737c221cd000d722484595837340061ec0d7abe9f2b49e96621ac2b044bea583000d57c166000d57e1650036fe119254800afb61,
  0x351f900067b02bed7361d80d7e9cf7b05587355264afed7700c0b037929a67c9827309e4cfe7e049740593f4c33199191c4c0e68e4a8a37e000d8760b01f091e503187c72b9b8846b7e0001f479885f0,
  0xb5d73418b2c49e96c1b31588f6cdb388521a357340019ebed8760b00d7d735de9d523dec1561cd7e3a87b5c77c0643fb81c25f9df1652cc96941cd0036164b60b0095245f230cc66464707496a0680,
  0xb055835f5cd846764b60bf9f07e5c78f773c009e274c63470272b03c327de4f0d08197660d47f400d87607c2c0afac15606735efed70643fb09a69f9c0f81c0b007e400d6f0a7e000afb61d82c0b24d7,
  0x2cca969d77b5ad58b80071dca16626000d5a4e20002c0afac1560d719f6154b5c64b60e9df8bf9fdea1d0847001745967f023f703368c6a699191f092741d178fee4e6498cd47f4003569284400b02be,
  0x35c67d85cd06552d83a7afac0d72c15622f8c165224874722f0008321a9a8c000b02beb055835c67d85cd06552d7192d83a7b4efe7f6205959f130c6898fec269ac0f02c03a87c22e8bc00190fe94309,
  0x950002f2b6d947c1c4644551377c7a94800ec4e70bce7002e5d7efabf2b3b2b7449e4500359d62fde508649d270022e2d0b0e5e3b000d596a33000d7d72c0d836119dcd067a754a2fe97a87404b8bc00,
  0x29c00d6f4799800d60ee3b800d824507390e335c0781e002acada2c20c95246366197b0101e0fb9062f6f300e700e529514dd7f72baae8bf2fdeb67456b7b9681e000581fe33968002f3651e4731f5ea,
  0x3593575bd5cefe40e82e0bf06d90e3043360f464000d4a320be6a00388d8eb662a66da4bcd9403d742705c26b975fbeb2fd2375ace3395efccb93933374bf46519b9417527e461341a0f214a704e36,
  0x315d6128000f0233ad14000c8331e579cdb17900400004480d641141791200223da66d6376f36dd764000d7f0b520f4000d5d6f573bced05d9035b9062029360f43b400d6f573bd9006429e30f436190,
  0xad98a99b6500c4a84817d7e57193485204a00388d8eb662a660df6900c801d87c572241b468d20043b4171284a0014b129f83d2ac44b88d7763d96b62f36965d00dc3130dd5c8936b45271dd45e1b0bf,
  0x3d000e2363d776945375330372f2b6d9403628bfe40f43b417038dd9c21d3c466011154185d1655c180707a8ed00363ad98a998bcd96e5d7efab5348ace3395efcb4d48dd39419aa1454703d000e2363,
  0x3b40000e323b82f128a700003d7788d8eb6da58aecca79a80e2f375330bf314dddc037128ed3c404a52b03d1002b8967fc4a00388d8cbcd9403d7791e02132789d24d2340000290b02c97b5a88b23d30,
  0x4ac0d8f10025aae17c8044b5ca51e641a271e8f400191e04da32e0c4480048972d708a59900000b6255225cb5c22d663d000078ed07d73618953b400e438cdbf5cadba7dd62c2fc9562a360bc043d8a7,
  0xbf966ad1f1d96b62f2ff0519a3b4000a43c0f41e3b4363d2453bc1a00cd73d98762fa7010b9d70bf668d13ee2b8d095078002c4a3834fb000ed07b5eb001407cef00cd73dba7010fb028f4ac5842c4a3,
  0x52326498320c91c0d12977a8134643fac1e0709561f2318c4e2e18258d4a011200187d781464ac0af8f47b2c1c0958c0100bf8c23ad910d912000d57d500002b661fa7d78143d0002d8958e92223f5c,
  0x35fa7668c23ef5eafac052ec15610028c918ac3b003a57b24c7421b1fd4b0012391775344fbe5e2baac962452b036b01e46ca78fb0036106a4548c00448d78cb619179006912000f4078ed61f5eafac0,
  0xd1b5eafac0b05583eeb62b27cd14966ccfb002c0d7abeb05581e63da686420c91c0c967cb0291f00318c57cced0a86354cfb000d519070725d530ced0001e3b512dbcb9d70eb0d83b3d59e0113748e32,
  0x20c91c0c96572fddd912bb700bb302baee80ec00adb61ab16ae2c340bccc3d654012b04ac0757000ab3a5e62ab1e4fb9178c2f27b20f0325b026bb00448571614b3ec00d622852c003565644800ab079,
  0xe335cbf89e2d8b1ad8bc7f083247033eeeaddae8bf7025a9f2c034a99b496905714c58541150dc2f012340780044aedc02ecc0aebba0fb0001e0ec283ae37d72fe278b62c4fbd8645e3365ad8bc7f208,
  0xba301dd81708f5cb0efeb1700b1d502208620f7a5988257397d8d5000362e355c00245bf6c859b65ad8bca689d27b933283be9d8b6641a0bd6a65ca3315ff540000a4288dc3b0001e0ef609141c3ae37,
  0x5cb65ad8bc60c8820e0848392de95ce500add5212fca57c97200245baae8ddafd9d0290ecb62c7bb52c561605571583002455cafde54183be7435d7200245220834895c2db63061235e1720001e916ea,
  0x8842f3d4f60a4a7714001c0794554c1e9900007c1f54d5c80007a4505c23092eaddae8541722749e219220eefd25491eeeae2596f60c3648cef887ad14956540006197b0c58300150917760781708c24,
  0x714180d9237249d5e5782588a5ddc90009125483542b307a4505c23090180d9233bc0335f043da57013064de344aeb10280d2c48a8f096ab977203099470819a5aea9c900023092ac8d97b60c045c990,
  0x834000782408e4505dc97b2ac540290ec9e2d8b16195c0ab638cd72d96b62f1f37d40052c661e9df7cc009141848cef35d8be9de7278b62c5787b00048b5c80202341e700150acc1e9141708c2425491,
  0x725ec5409e2d97957236714abd8f75296b62f0ccdea818535c39521570000782408e4505dc97b2ac542b38343b2d8b184a36aac2a011905c9900008e23490612120023235d8be9f6379f6fe109e2c5fc,
  0x7b2ac7d76462e571904d570b128c8879dc5330b5951ad53066540000782408e4505dc97b2ac7d550d92571906062d9057122d720d79c2fd94cc665cf3295c0018b628c5319ff834007d41e0902391417,
  0xcdad9cd10e73fa4395d58a46364000d8760b035eaf95c0a03bab09e2c7a5c1ec156190ad8d779392d715c002c0d7a3de5b06c119000361d823235fa77935c4889e2d8b15e15c0001e08c2491417541c9,
  0x5e01f0109e8dcf50d8f50009125483d8760b035eaf8290a03bab2365ed83278b1e9404d2aabe6346b04f51c0792595869eb0ae5b3ccc6019345cc8accc1f2cba662fcc5318ddd26166d2dece6ddce2db,
  0x3d89d01179a06b125ba2aba80200b93538107800078245415c2449508d903d4b14b361d823200c83b00363d80402d37ac40d8f09624eae202511d47f6aa27ea694d71c9002376181f71400d876061234,
  0x61c177c3a795c64180fec2416acc0d7e00a016d3d8e338ecf52308de5d5c28d9000176dff0dc315c0036335c0207a00dc14a338de0e5993d4000782408d50b0360d855c255908c80335cf52c5c50d9c9,
  0xad9c991418073a775400adb5ed8018e9dc9000d795cfec258705ab37e060193816401ae15fc229fb30cde6295dc370c6400035e57180fec2587acd90e10d2e359b228247edc537990000d5961c5000d7,
  0x95cfec258705df065cc734b8d62a05088a4ac197000d761c177c3a795c6005ad3d8e3b800ce31197c3422c314d574393799e65c0035c02d735de16357f0b3239ad7900035d8705990127a87559000123,
  0xb1b00b1702e3303d977a2288e7ecc836a2672aad8cf0c28f0d8118c23c298167d34d900000a0362facdf835ec3d735d61e5705817b14feb1b09b1ec8642addf0651988f233817901ae9d97ea190000d7,
  0x35f5cd76b36408120b9765dec61f652f366066082e08662000d6cd5d5e353618f620b82e000355887b000e5f5cd741605f7ce1483219fc65c000280d8beb37e2c935efeb0f5c64018066cbb32cd71ece,
  0x988526400061c2208d8a5a4da28dd3aac525a400d727427793b0d87b16c605c16d758f06b857505614b7b74c7c368cbe6f9c63c00e9df05998f2d0b0e618f00187ac25008871629d33698f0000a0362f,
  0xb1ec805b83bf67463c49069d5598985a60d62d6900383bf674755662601a279f8b3d9062b0db430c7d6d17fad283400d7f72bf01a06397aaf9415a742189e695fe000a828df4378cd7f9f5000da319d3,
  0x14879368de7b1f232891248b86f8a62a5f72f400751d314a1b002feb0ec6c02c5c0a0d00383bf6c3d735d61c1605ec5b1ac7b2169df277e11d4149d33698ae64220696ee9cb459969002c3d7187b16c6,
  0xd9819820b8218bd000d700b5cd76305a41806635d9c8921f8c65e230035c8c35d61e74058172177c5b48406966e9d690022fe0ec935ec3d735dbf7795a418066cb2f785b36cea6b03b220db1dd486ec5,
  0x62898c3533c30a32c1a3696b01d18f0000d028d7d722f2f58806019047851444f135df7536512f63ea8bd002e8ba8d761e570584eeaa33620000280d8bcd7d735d623832f623dd394e5d977b187d94bc,
  0x61d8f88c812099763c00b0f058bf5c35d87b16c6b1c16d74173e823e0efdb218fdf16e2d16d5981ae9d8f000d7c162fe0efd9d2c3d7187b16c6b1ec8de416d74173e82362df82789d63c49069d564297,
  0x8bec935f5c63c18066cbe16ccb359088c8189083219fc63c00d7f72e6afc89000e1411e0f0535ec3d735dbf6cea6b03b220db1dd486ec514879369ec7c8ca32091248b86f8a9299f764000c162f35f5c,
  0xdf23923c8c2d17879c8e8a000c14d795cfec275c61c23b0ec5b181705ab30280500b5d069d5ea1f089eb08ed502308d2895c8f000d735d04785180647f1182288e1c0796a2271ea28003594611800305]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x7e0d7b3b037f08a239fb368c8899caab633c30a3c36046308f0a6059f4d363000acf0535f5c61e282048265e28000d7d7187c1416d74173e82362ec3b16c6b1c2495cfeacc0a01402c26c88a01a8f3a7,
  0x8bcbd6201806411e145113c4d77dd4d944bd8faa2f400c14bd0280d8bdf8b4ec935ec3d735d63eb38a018066cbe16cc71ec6836c57b3656308120b67820b8218bd00305061ecd96c9b2eccb3419e16b3,
  0xaad2a1483974d56378cb15e75990244a80035e74c175c61c1705802d76ad9df7ce11d41586b441f663c7c8a16d5981ae9d100009c2d2508a0007d9101f58f0030535e232048265d8c0000ac14d7d700d,
  0x581a755662612a2c1e34a800e0efd9d1662618f278a828df57505678de3001669d09de4f847d4c28a1d31c5f5000c2311d375c52152218a0009d09827987629f508b757d4002777b6a9ac1d18f00187,
  0xa60d186cc332f9c9939b15d100030535d87058567d5d406b858a00015858565f5000d7e0efd9d305de5870589de4d2ae161b750c3328cb15852e5763def86eaf9c4a800e0efd35e7427793c177961c17,
  0x9d0083e82408e2862e2fdf16e2d16d5981ae9d100035cd749e2777ba63933461b30ccbe7264e6c578bc00e0ec3c175c35d87b16c6b1c17058bd02805d76fdde6c89d1102789d4ab933e82408d8b8a37b,
  0x757a8180647c3818ecf5e348e28d2c3d40035e57c158705c168ccf51988c235ad4b4a53d4007b411e14647f3812288e28dfb4b4c332c8f8162f002c3c175c35d87b16c6b1d8cb201705b5de0efdde510,
  0x1404d762f069d5ea060191f03d4fa4602408c70530668f08a239b93d40006b978d08f8f000d70d7014bdc158705ac3b16c6b1d8cb211095cfec262f028083d4f50030535e573fb097b58705ed30081a,
  0xb21ed05a573fb093d6ad19417d777c199e406ba7ea1f0e048c23cbd02805b4c0400a3b8012b3118a0898b5363979c31290ab84981092000035c35d8763305442573fb09b0ec5b1ac7b21ed05c162f40a,
  0x2452be1b89da1a77dca64400001404c14d700ac3d735d61c1605ec5b1ac7632c8441ed95cfec24f5ab77c1946623c8c7901ae9e00020fa090238f17962c8e2d1e73d400c175c442c335d87b16c6b1d8c,
  0x79c004b52c23cb32d1ae6b1a71c9e400305d711088c81632247b08321b7a44000e0f850470535ec3d735db3afda6b03b220db1dd486ec5158521e5ecd94ca321102e38969ca9299f744000d94d700895,
  0xba81806411e144f135d412faa8ccf5000bd01404c16c935ec3d735d3d418066cb04785b32cd442b371ec6836c57b36579c8120b67820b8218f5000d700acec0dfc2288e7ecca32254790a469c711b9cf,
  0xc1467d8552d835c3d192b02beb055800ab571e0dc0d6667c982739379e005d133021cd66035118f3734000d4460e591308cb66198000a828e8edceb7319ca800008804c898c679c00c14d7d70f5ba188,
  0x8d4bd000f5b0305afac156067d876035f5c3d1522f6305948921d1c2f40035f053d467d8552d835c3d2c0afac1560bd02ad3011cd3fb09a6b03837a87e460191f05959f8b9ac020a9461a71c0bd000d7,
  0xbf5662609e61cb078d8f3e4f5091f578c0028f86694683d400c14d7d70f5b0360d84672f7a546018064492f400e94f454ba87404b46000c14f5afac0b24d700b5db05582f418066cbb32cd8f6ce21486,
  0xe9dd3000982d16b5b8234cc0035f05e0f79ad6fd61c162789de4dd3e15d486c56148df32b7b6a12a598f5299334a800e0efd35f05de6b52779361c170581a75566261e3aac5274cdf4a93374c00ad783,
  0x62a057ec312d4dfabde3000d795c64acf0561c17069f078f9723c8c4d5e3002b361c8a28dfb30ccb62a050888f535770e5e30035c35d87632c3c16c5b1ac7b201705b5de0f79bf6b54ab7c4cd6d5981a,
  0x632c6b1ec874eb395cfec25e3ab77c1946623c8c4d536238b36b5d3000d795eb3c175c61c1678dd5de811228647ef81329e3000d795eb3c175c61c162f40400b5dea064e05e3e14fcd8dfc31cd2228a3,
  0x3f2ccb342a442b371ec6836c57b189d94ca6408120b67820b8218bd002cec0f7a7ec8a64000c16c974ecbb32cd064180135c4419088c81632247b08321b7a440002f404c14d700ac3d735d61c1605ec5,
  0x836b519f6154b603d192afac15600400b035999f2609c79e00e4d747f5cd37d91074390c0f344000c14d7d70bdba188ba81806411e144f135d412faa8ccbd000bdc16c935c02b0f5cd75d306019b2f85,
  0x4711000305440fe35cbd19f6154b60d70f4b02beb0558b4f09a6b03837a87e4647c16567db72cca95dda7b56d64400035f052f467d8552d835c3d2c0afac1562b5442302156544000c175c2f6c035dc7,
  0xd9665b09844000c14d7d70bdb0360d846744118e9418064492f400c14bdafac0b24d700b5cd76c15611006019b2eccb363db38858c235440002f6c0c16beb055819f61d80d7d70f4549108c16522487,
  0x191fce048a7ecc3628220bc307c14d6e400d70d761d8cb0f05b16c6b1ec82f75d058173db83de6fdad591df1335b56606ba764400e0efdc177935c9e443857521b15852cb9b9cc333cc9910009d75439,
  0x1e4c36242a3f0054545415fbb979bf36c962bd2d644002f70535ec3d735d61c1605ec5630f6b1ac7b219195cfec25b9068390d9cde9eadea0651814a63000754390dba818064529cd00257acd8704785,
  0xb1dd486ec5148797b365328c8e25a72a4a67ddb900305630190638535f5c646232048620dfc64400e0f05b258cb2eccb341906385044bd35c02b0f5cd76cebf69ac0ec825491835f2b1dd486ec515852,
  0xb5db3b03641fc328c82288e6242a3f0059493073c8c1b9736e7896400069da66a0786e400c158c065916e6232062464400c158c064020635d64635e0ec9b2eccb3785044d7b0f5cb3afda6b03b220d,
  0x35f5cd870519d92d80bdd75980e4f664000c16c935ec3d735d63018066cbe16cc646b371ec6b15ecd959020482d9e082e08663000d730563018b0ec9b2ecc35d9171ec6b15ecd960dacecd06785044bd,
  0x35f0563067d8552d835c3d192b02beb05582f75dc249d3f9c78370359b9367c9863e00aad74641550d5517c07c1c77344cc689913002c07405d1647a54551003603dba21241d0c07c1c55544c5955400,
  0x35cbdb2ecc8f6cdb38bd0018cb0305afac156067d87602f4d7d735d648f4549138816567de73f865c267ac0e0dea1f06b0b32a52f2f400c158c19f60d70f4b02beb055835d138f67a7e703ea20d44c00,
  0x19fa5460180644919c00c16e835d88ba81806411e144f135d412faa8cd130030535c02d735d632c0d8361af867b05582f63021cf4060198d4bd000f4549653d00022487470870018cb0305afac1562c9,
  0xbf6742f77c5b5332f400e0efd9d2c3d7187b12c5b1ac7b206705e323bc16e1411277932f4601937b6a85615498a59d6e54a3338ca5a9990bcbd00067d721d7507c15b7b2f400d70d7c14bd44ec0d8361,
  0x3498aa20310914a5a4003bc168d55500067d737b7f1512288e28c8f7edad328c332cb383151003588b5510039b5247d08d4c33800b0f5c61ec4e0cbd5a794dd1972f400e0f5c61ec3b1017058673bf5d,
  0x209972f4002f657d775c61ec3b101605c673bc11180ce19ac5b1864e06b3b1f85b2151df1692cd746edfc239510009c261aa5d000acf5c61ec3b1017d7416df08c23c673bc1195c641818555769d8cc7,
  0xe4d51180645d37be545615466da696e6ca31f56a08a2701c084b11601408000673a35cd75d486c5630ccbdef9c1f39b54400bdf59d6f57be2f93bc160641bbece8e40d63a000b0f5c61ec42f6b354481,
  0xe0efdd70087c491d7f03834673a0ef04785d75d415b7b6947ce7b9b54400e0efd19f5f3bce8b0f5cd76c505ec6b1ec8a6808df16d4cc0800383bf75cb0f5fb16c6b1ec8a681719ce83bc11e175d2789d,
  0x9e4cc544005449de0efdd70087c495d7f03834673bdecda4e8047857521b15852328c8ded897dc7c1209842636011510009de0efdd70087c4673a35f3bc11d755118064dedaa19893e6dac1f5510009e,
  0xda4e8047852f75d7521b158521e4ca321890a8fc5a56ad2b49908da0350a62000d9786e2768851be2996900383bf75c021f12475fc0e0d19cef7b0e80478527551180645d37b6a96a1589397dac0d254,
  0x631905ab4ad25a4445a315c531600724d29dac0445407000d5445ef44400d6b584908425da44945815c0644511000a986590001aa24dace2e543318c00383bf75c021f1245517ca66d7f03834673bdec,
  0x3217d952d669c07000b3287804bc3fb4d7dcf97d003657521b14879323896f8a92991154400270984461b180645d124000ca321f744400d7067d7cef021ecd9783bf5f13a01125491545f29998818064,
  0xd7efa0200019f5dd7ce8e0cef01fb502394dd19749cb801c00d64d5d6f579d96d2e88322086475ef35808000673a35f3bc11e1783d735dbf4087b1f1d9703834075b524544601918c640b32a4928196e,
  0x274d63ef0319cef7b3652f419e14112611d5d18f1cf89dcccc49c00d9467d707c1c7ae77479328c880789229a7474002f407acefdbf2fa064673bc11b0f5cd76c505ec6b1dc7b2060191bb3386635800,
  0xded911705b1b9ac2892d0350a4340434000715493307adcfae1799100365d711219c7c1c7ae775881e47a32b738cd495798980cd31703a3426b34000d624f62000d6f165f400bf807acefdbf2fad709e,
  0x49c002f407acefdbf008064673bf6dbfb5c2789d358fbc0cd019060ded74199755242934000bf807acefdbf008d709e274d63ef0319cef2f419e336944b6dd75275d42b0a4fc5cc055f48cc6f1ac60d0,
  0x5f01b14cec0066b1f81b21fc2c4a3229ad7ecb532cc381591000d02f407acefdbf008064673bf6dd775cb0dc7b1a0db1703e337ad97692c4a3229fb320ca951890a8fc015e4036432c17323204498da,
  0x836c5c0f8c2e3652711d5d05bdcdac333894740019c07acefdbf0083bcbd06785db6fed70d049c6418191e30fbc0dfc229fb328c873cd0000bd01eb3bf6fc0201919cefdb5271806434385bfb5dd72c3,
  0xd60731806e69c5113d0b42c00340bd01eb3bf6fc0201919cefdb6fed775c47464181748d4b8da417c0763e03002308fe05853482aa214a0911d000d019c07acefdbf0083bcbd06785db75dd72c371ec6,
  0xb1780c008fb1f81b21fc2388a359fb6a0b3cb8ca32cc3cc60c63730290225fcd60011d3406701eb3bf6fc020ef2f419e176dd775cb0dc7b1a0db1703e30b87f08a2c1fb42cca3225473dbe1c52700359,
  0x1c00b0ec465cd600007accbd19efed72fdbf0083bc19db785342ad4752719060198d6e30fbc0dfc2388a7eda8328c81c1eb340002f407acefdbf008064d0ab527198673bf6d1911de16fed72c305f01,
  0x1f93440f60112ab1ba2340a32a0b03d68e156b746fa1014d000123d7cef9ceab37c52340d0002b3d7ec9eb6cd986cb340002c0b4e5cbd0035cd76fe19cbd01eb33408120bb5e448635912bfcef064b8,
  0x2449535ba2764d00035f3bc0248c1801cd63eeab7f8561a50540c05358002c0f5160746b8fb0035fddb79009a31a5036a405b7ee4416e315a28b8424584d600098d7cef00c020609e276ce05817ddafd,
  0x2781605efd01cd05989125500ca0d6e8a4c701d9dac04cac9624e4d3db2a7d4375e8370035f3bc027549e35855decdb35800415a50146940cdb001d740cdb0152c35800d7cef00c9e05817260bd63cd0,
  0x2775f05817ddafd3bc1848dd500f790ddf034166244954032835b7b6b05825893691f5cac24ca97a0dc001f2aee6c961f9ae358000609d260bd63c7c1c5560e4365b0d00035fdd8efde403009d548c18,
  0x778cc2ec002635f058370449db3817ddafd1907c1c6cdab8b436cfbeb85670fafd9511774db0001605c03b279bb2c6d559540c0225bcfb0035f058111f064e1417ddafd86d2430ccbd8f9ce239b36c00,
  0x184b07836a92aa2394bb000bb25498d7c160dc11276ce05f76bf4641f07136ecdab9f72d0fb7ebae33079d8cd6e20db00098d7c160df850449dddafde4cdbded7463c561606e1cc612ede0d8cd432f89,
  0xc31f84ad2cdac3700365d7f76bf4641f07136ddf328569e1a50c4301b4695786900369d949e27793488cadac0536f7b15456161193ec001907c1c5dd36c00d7c160df85274982ec9536f7b5d18f15858,
  0x444dbded8f158b06e8fb0035fdd8073bc1800b7998c542ee3f1f37b340562ec0040904028d00035fdd8efde402bf407343b42ec002789dd7c16ddafd01c37047852ef95da4fb244955ab0d1a77b161a4,
  0xe6f88d8e70d94fb0007e1b5a42ec00d7c16d0017ddafd01c9d27837dbcb9a671cc7b3fc83212ec11d8f693ed22dac0548110dec551585846437000b9dbc641f0dbaba70328ae1b5fa76cbf4400027498,
  0x4417a6891254fb44363d9519547b0764b02d20844000d966518190631190035f05c16ddafd0de740629a244953edf2e14c7441d815852e19da824d344000e229a25491e89d92c0b4eb110000111f0bb,
  0x3776c7d92a0035f05b76bf4379d018e1411d00074436f2e699c7363c7b3fc832149e3e28cb0789100011d158521e786da2086b0b449c001907c1c4db77cca320561e56947400d7c16ddafd0de7406385,
  0x901ad6b00a2bd2058400dbdf25a8bf08b7557800dbf651907c36e703206ddc1db08cbfdd5510035fddafd0de7406110e541604417244957c96a3ee6608b4ad25a416057696ae2c496e2ccc951acac0ad,
  0x478ce17694416ac3469dec586930c7e12b4b36b44000d949d261244468e36dacded74e246e184cc779100035fddafd01c17d00160de740601144395da52aa6b1ccfd51578a3297968f8561e5610dc00,
  0x8ad6828d244012a0001c0626348c9d260bd32491255a4e91ae53c6c324002f41c0626348c078aeaa5a0a32a05e0e524add99771f4324c90001c0e59a664c2490002789d0df5fddafd61df10641824495,
  0x2e49d0df5fddafd0478ce151136f7b5d18f1585818789780c148c004431c2e76f27437d7f76bf4073bc1848c1c7577998d9a150573252a24495d090069341490c2cfe7853cc41486b794c9001d548c18,
  0x2f35fddafd36c69328359e069000c94431c2e49e0df5fdd80748c1b3a0194a802de742d073f8694f15852deda8538dbccf2eccb3048c00d7f76bf49d5a09e06ce80b4468af797d77b3d52a0009832510,
  0x451d49cc94409125519e75dfe91100038ba69e2300a5951ac440001a4b0820c9000b4259671a4000df5fddafd01c9d279102e71c32523e5567ab369247425ab41cfc69dec5515902410050312c15400,
  0x694b1822091a78b332542edac2b76c541157db70368d37a037002740606906411e338b3325469f33cc9f22ff4a99b49d9785190db2ef2e32b30625600a834e98bb00037d7f76bf4559d0180678cd9785,
  0x58170df76bf677e237ce136fab56d3bc1806b79e9e625986bee497259549805415fbbe90c76b8ad7e9f0315d714c00d7f76bf43715674064180478ce1765da51059c91255f25aa66d2b496905815c53,
  0x180681c54987e9d65260bd2f84c3005400037d7f76bf41705aad9df6fe1388df0534ccb32d274a696e063b908c115acfac5710c5312151ac1e47d56c596306a7618d758c414c001f06d56c540035f,
  0x26055d0b411636fc72772fb3f06ce8304c079802de44c15852868692c0794c9e17780915cde45455000982705461dec067652f1110456b36f515d073d41acd3b89160007c76f9dcbe06cc08ac4c2c055,
  0x641f07e6fe9c25c58000530df5fddafd150555b79559eac06ce8067652f342de55261e62d071c158521e73f53858e8dde300be24c946b8550032e323302fb32267336a0580035fddafd0dc5315007,
  0x295216ec0a2d9203f0552bc2a08d6f154002f2b6825fce34c1dc0550035fdd818e5e74e50530035fddafd0dc531567406418ab6775b411e3385dbf65325f1e2ccc950586b0a92cda7818521b8ca7ac37,
  0xfa71a797df3740585415000e508459566dbc6900037d7c072208321b92008531562c8af6606f8c154000dc882185301c83e480300b8dd7f7605f4005811e17637f365d9f1c54608cff948fa7457856,
  0xdc851506901d6de556706ce8064bcda48400f90548a924cbe4d0c10259b3ac472a40054b9000f95e9f695b44c2fd8a0d46a029363a49a0fd6f2a400d64ea1a80005c165b780e5069000853bc180681c,
  0xd6651924563a80010c3f3ace9014c9000641f07136c6d425db41cda2f4002e003d7788e33692f3655b6acab4791cc7d7abae33066dd43f614e92348c015882ec00d5f5be30b8360018b0010035fdd855,
  0x85770264940ef6b0176c8d0e9268480fe532bc00d7f761a78cda7652e388e53800077424893854cc3237583c3f3248b614e901aab2bc9a0152b15a51030060035ad60066148d268ea04e382e01701800,
  0xe53802ef8cda7652e38800774440c9dd4cc85770264940ef6bdb2362684894d100035fdd869e53802ef8cda4b8e2385dd2ab158af3328b0fd853a5932688d016a8944e344000e00bbe3369d94b8e2001,
  0x2e388dd2ab2bc56304c03228b83c3f22d853a6a92340515d8815c00ab2ade33652f7802ef692e388007b1327752fdbd3018a854e7250048d8480f6533ac9adb0e700006d7f761a587441100035fdd869,
  0x3a61501499620af00358938570035fdd8a9e537415437214541a6ac01ead004b8e338089388d97692ecbd0191039c57327756f4c00a6153ac94daf6c8d89a122530180001b5fdd869e53802ef8cda765,
  0xf9848d0e926b6b028ea0180000c021a80a4d8e92683f94d100035f067902e41b5480300b76dd394e62154d0c00258b3ad140fc47604e98489a028ea39c00e40b91e4641f0571ac7e76cbf62de10fcc1,
  0x140a3afb61a847aa4356719b22cc283c69002740656d22767e038c05c540035fdd81814e74dd053000550df5fdd80721454ab0692a774e500606ce80662baaf9800803548561e4af39c9924c9444046,
  0x225872e5528ac0300a1a2a6152989483d2f5e0c2118478106a894dfdb2b8284a900187304c01a60a1789022dc22a40061cb954803008641961a15c5e1a5c1854a622400e40b954802304c062ea60fce9,
  0xae4d11a40061cb99fe2be440300889248aa8113430809818eb22c475e0890027f2f1872e6b554b98aae2be4403008892a4791a6152989483d2f5e0c2118478106a3acdfdb2b82848900391e62b59fcbc,
  0xd7f760dc550185315374e539100803e681b058198aeab61e7f158522e4891a49224e044d0c2026063ac8b11d7801800aaeac1e67f2f1872e552e622be44021a61525178118471a8eb02b6c3a48d0fe89,
  0x1505400054bd454000561580015856000562a6f615800156e72a400156e615800152f415400d6f57bcc540035e14c53002bcafc5300006accef062573fb0920482e5c5200245218efc26cede03700007,
  0x9c261136b0158b4fcf140ccc3987784ea7264af002b3022fce5374c14a90e0412aa481f5724ec44c3cee2bca90035bc38af000791c13b2a800c1632aac26110794fca9002eebc056000561505400055,
  0x62d053306384cd8264d8000d5d6f57314c6758ed75cd83324d1847f92dce364d8003593c0d1000642a4a90000614854ba6ebbb257bc856c7699acc08bf394dd3050dc07ab465198a9ea3652f36974505,
  0x1e47ddd394920af00052c769901854ba6ebbb2b314ec1b0885022fce5374c143701e57bc8562bc250858a99b484e4a9ea369360411098b4e8cc314631fc757a64be20a9003a8da4bcd96578c8d109b6b,
  0x364001947e89939ca32939c00ab71da66b3022fce53a8174593f728ca5474e74f09f4edf370e20d8002b3022fce537436038105722aa480e000acf94dd2abe6079098af5347e3600005c2609efa506fc,
  0x2a4280b052c769901ab3022fce53740dc07ab43836365da5d109c2636648dc4e74fd3d1d05e41502014380006d39ce70000601c6b1e8e74fd3d5031116f4f0af104174e36405364003575bd5d8e3e0d9,
  0x1853c18400c7699ea0ea098f015ce7502481e857002a415f8815c001785f504f000398ab8411785f504ea002b3022fce5374c14d809972920791c0aa536d4192d3424d9002b3e5374e62ae1057236000,
  0x21408bf394dd037c76992a42c0a0380942e36457d9769184263a93f4f5401d03800006acc08bf39401ce792f88a97713c08040d3eb7ee03a80001ab3022fce537401f98ab8ea1077171d03016df416e0,
  0x72b2836000acc08bf394dd398ab8410cc42dc4d9361c6a908dda63a40c050cc00c14651b4ff4e87a3640095ef22a400448b9dbeada284411544dd4651b4bf72861002edbc6ef15c0001ab314853b06c2,
  0xdd394e442c00006acc070dc5214c54022c1ba6fcb0aebe5085bb03815eed44aaadbcb9184a90b028510330b845362a55cb71201d0da50392c05b7cecb80134f24cd3c94d3a150a00001807364651b729,
  0x2308f20ba7ad40201c52ea36f8cc6519837414b1db05200006acc8c23c82ad40300807e89ab18c620dcb19ff848cc5969091295210e00a14800d651f0e0006b4b30ce4d0dc000176b4dc3300305022fc,
  0x2c4a3361ad696992cc59c7833c8241c84d800066acc8c23c822c4a36b77f2cc591ac33735044b0f602cd8000ef00c160701a0627faad78e106b09147dc0f9528220c439dd4f63799e674cf1840001ab3,
  0x3f4d9318b43aa17310ec000d5748ea0008223dae364000a018ad41607006accd8e5e80ab8a3228b95d977088397345e5354c194d800028062b53bc03008160701a01ab301c8223c8c14864180ce19861,
  0x3bc180681c0580200eb5362addf0651988223c8c3b1f018061239ad2cc334d92202896ed9ae1840001ab3070163bc033637c2308f20828062b5ab4661941ae9c0201c3723a7faaf6c187841ad0516c5c,
  0xacc280b01c0606161cb9a008c23c8206952ad4ef008078cc52194667c0ec3c6abdb1711c091259a46b3b0ed8b34040a01137148002c4a3dfcf1000591ade63b000741f0182a3a80c0360000a006acc07,
  0x415067c00a6b1362cc28000ec198652308f2088e22837dfda87c0a41c1ae7985d148000a006acc2c062b50681c1855261fa7360652e68023c82c7007148f85e17111b4251341cfc46000ec3c4f800006,
  0x3565b1840005e3205852e20c75558a0402f3b85200287da4ca8d68303a6a148008cccee204600006acc070a02c3bc180681c1840200eb554987e9cb9c72802088f230d81946611852db171d0896d073f,
  0x61719d5a5705c11180461988f208072388a6a0701485d165ab69318d54a45f4cee90d945cf9e21554b80f14800a1e0e950c83e400d6f54338000581195c6405d0414b811876f0c687d4b6903a3514800,
  0xc769043633b901dbc2f1c1d8628c714800058178d41303a36d48240c54a0c40001ab323c8cdb25719a322082801c5d165abc617d0e13525804e90ee52df60bc436284a62e393744a000160a006acc8c,
  0x293a4367ae1e511000111911044000ab411180665d1850a82b1854aac8240cf69d8e88349100007a1c1a84080001ab320b09b3b782308f0a016e141105c0795e32190605d04619b7b6171914b6c12906,
  0x2a0ac618a61f371230009c2d1746b07347c00045c73fc6b1e5cadf51d00016ab41105c64180665d1850a82b5294b08d7246400ab6b320b09b3b782308f0448e22902441113fd100008f2085d165a4,
  0xab510db1194745d165ab729231d871eb90941c7901373434dd1480001c060a2b320b09b3b78ab51d2301147d236152300006acc8f2336c20807174596ada472ae2cb728cb32ab8523b7c780e1ae25923,
  0x7fd2138d100009eacc82c26cede08f0581105ca3228fb47f7b4423311b881cc601d50b5309608cfa4676b0490d42c004891e03d190008a20902198ff445100005201ab320b09b3b782308f0a01604407,
  0x23309b3b781489d42d103ec641f071245090e1210100c42233e6f881480001c060a05242c9dacc82c26cede016e141105f7b440661e87f7810ca8b6a39510002b32308f20a3311b6f1cc756b89680438,
  0x42043530661e87f7810ca8b6a3944300398088435f23a244a20143810c00acca3228b0df9081987a1fd0c42000dfaae1f6331194ce20601d4230890d3e97a0491924d08000280581105c06acc072088f,
  0x5354a0fd143a40542000e30b8adb88dcf70330a2002ad12ec61645d5b48223f94230d9692fc615ab258a4beb19c60015f6c50e2c3148000a00601c1705811e1452abb801f07d2189d27b7b6b309b3b78,
  0xd96b6e20032ec522890b3321524c94ac2551214d1947c7290737452000d59710b000bb2e35de238cda4bcadb655b6acab43f614e92340545370288c81806419a0f4208b22a368201326a512880012027,
  0x148af39dc7e047f180a224030269850f8aa5c87992027000170983e4fcaa001bb25132712d92a8791aeda4fd380c030002ad28b698d636dac13ed8a200363a20d228800ab4591744b5b6ac2bf8c2e001,
  0x17c5608d3e2a53d0a8a20014d4f4232400001ab3022fce52ae08425c769995dc70b4f017c234e53dc2f117e3100c030003583c8300002801ab310c53b06c2216ac022fce5374c769991407e02ad09c26,
  0x2400001ab3022fce537495dc70b82d3c140536481ec2e0002109406acc08bf394dd305e62ae1087d0c0602402dd498a7e30b2893a18c3000060c76990180728b81310dc3b5042880001854ba6ebbb0f0,
  0x84641f071922ae4247909ad34eed4084000842501854ba6ebbb2b3022fce5374c7699c14070c0262bc2e180900b4a96298b15a6631b81d20c74e335cd2a01fd3a108d166f6b397b608400535721e648,
  0x590270007f1e1ab094005b7802318523f8c2e001adb69e235d00c96097700cceb0ac3d8cbb38d98a0102f3b8010038cda4cc3237584040228ebdb0250002801ab310f0514c08b06fcb0b74e5085ab027,
  0x1b8601d6570f5a4a120bcac29ca17cca842000cc321de0f400e3369046b32088f2311f0ce2c258270b89ddedac1cc250c027002ad525500c000614520f9440b800e33690cc110049d5437b6b07d1cc25,
  0x4280d0038cda6364ac4810c61abf3f030dcc70e972a260fc5a5303f000171214410c0001c060a02109f8cda765e1411abb801f4862749ededac10a2c5d3891b8600f442002ae1f5acd94062549224daa,
  0xb3b781082801c0dab4521991d034000842801f8cda62cd0b4101b09b3b78108270449d278952440d180666a949ce493ce1accda54cd00d0038cda411ace570ff6b0137e3ad2d2282b3a40c0376a1e470,
  0x1ab301c271080d2048521a2c2e2ad14b8800d44474430f8663a405418138d88b2520f84cc80340008428e3365e14110349c5d06e1cc600f5ace240d000420842801ab30377b0b89a235ad0340001b09,
  0x1946492c3f000210a00601c11e33690346409c03ddece214868d40d000111938cd97851f1df1e77336cca1c7692f5098cd4c0136fe21126279b0f8c93a593014e44510d5245c09c0008428e3369d9785,
  0x210a006acc070341b067b1e42575480200cb93fb092048221486aaf988aeac0fc791c060420421e85222c9483d2f4ca153780d000b98db6b011154045fae8c1855c524d1495452002a0a8cc010800,
  0x14c5402245b06e9bf2c2baf94216ecab2ed44b6f2e42d1f0bda9408000060840d152e9baeec15ca9bb428acc53b06c2216ac022fce5245c14075102d0ab8cab7800bb694748d3a4600157d0ef174f02d,
  0x2bb6411d90fc0001ab323c280440801d1d44459177926f0910b400acc8c23e3311b6fe207371fa26fd4ca749608cd3e34fa2388a80919da43308400e148120a08e00b920dfc034000a006acc2103705,
  0xfc0200e351480001ab323c28e1411020074751117792a6c961e5bf0fc0001a57acc8c23c28e1411020070b4020cc1e0fe9b1e7736f5c77f05d244967642d0008c23c020cc8e228a38dd224082b25a31,
  0x1c0e5c79d8a64780005d7645600006acc080b0170582804452180462308f01c8e228a33c5021650403b69d8f6fe04d231e0514c000cc1e4b14a0380b60c3a3d80e0002801ab30202c0581105c070842d,
  0x1777f6aca4c6355e90d95f4ce45cf9e22354b80f03c0014806acc080b0170582804460118662308fe140714e09db07800803079c53e8c1385fc4dc912580a1590614c004a39201321244961590141b20,
  0xc60925f7a44d54b0102b100a712a3500810000170581118046acc8c23c8e2290203d04042350c40303c00059850ce370c42b0c400da410d8f6fe23814b8d238e18040002388a4088c61719d586023c59,
  0xc4b14c557a28c91e34100002801ab30202c05b850441701c8f23052180461985303e09db0104182b395284d40a03c0073f813042b00006acc8f2336c0a0080b01661719e1417d033f1645dc71ab691fc,
  0x5eae1f7802388a28f7e0adc72e77d8102b0002801ab30202c0581140a57e174001f3f1645dc71bc431e02540200fb77ecfc32c2a1842b0002801ab30202c0581105eae1f7808cc465338808c223eb10,
  0x353811645d6900b002cc1988e228a33c5addf902164b54100b00ac94aecb7e15c02c0049a6702c0b0001001ab30202c058170a380e142b8229b2e46b71dfc17495245bc0ac000402801ab30202c05811,
  0x8143100006acc280202c05c160340be141123c8c2d0b36b0791f47345c466aad9096de299adb748eb6e09a89c5348cbd8e073300f0002801ab30202c05b850441701c0fe00100ac0b820b97f09524609,
  0x202c05c16037850440b03f800402bb30600c791e6208b24b9d96cb7f36325491825763482fe0577164a668c0b00006acc280202c05c160340f0402b19b8002c8e228a33c5ad164b5e0b63dbf81348c7,
  0x23c8c030b40407e364790969b2388a6a00b00233e6f880400001ab30a0080b0170580d02c111f2ae23cfbcb48c190070846d0fdcacb00200f288d72a28c912940f484380300c003588780f00006acc28,
  0xb0a007e33698b365e140801ab3ab63324495dbf884480c822042388a31f7e818618d92b1203a368f603400ab49524483acc8c25833764301700c00006acc080b02805c16047850340b1907c1c6ae,
  0x3a09e3369230338b096208112442d07856181c5448c103800acc8fe3369230338b096208112388a6e46e0382e2441e1594a10d8303800046b32338cda62c258822388a6e46e4088f004911580e4100e,
  0x440801ab301e2c034018208e2048adf902818ca3225473c6e181a869c752490c8100303a35164956f0010035735656e30bf2e9cb0380002c2801ab32300e0042e004000a38501ab323c0801c2c02c0d,
  0xdceb30229c2308f01c2700f698b2350cc96078586f40c4480c0000b0a38cd97850440801ab30076703608228b0818ca3225473da71b801003672d0b36b073951aa320cc29a070340002c28e3369d9785,
  0x7983e1e4e910805028664180d0022c23c8c258333ac475e5861000c0000b0202801ab304785e3365004641f07136e9c77cca320821e40c2d0b369ca829a14004000a011004640180be3365e147c77c79,
  0x1b180791f5aa45de6b7ad916addb6d4a51c350380002c2801ab30202c00419e431c2e40706fb100952ad6ac8b0641800ca000dcff41d088120e08aac691e492422045e0c222e0f030001806400944,
  0x6acbc1ca7f6988a04000030b32d006acc8c23c8202c070202c0041b067b100c02ad4286b00e9661a2f05b16a7f5208e0d4375286618c10468100000a014d7008160641b61f5c3ac6a0f03562d8a2fc10,
  0x202c00419e431c01c1bec6b5548b9042800373fd040cd0a2b2388a2c2065c011d374c6e5a70385a1f4a1a7c21918da03400d624408400d6f4b0440002006acc2c00419ad41b0a08223c8c0406418a59,
  0x419e431c2e40706fb10080d9661a2f367cfe7fd048a2c34281970044ca3234d73f4c16da7030000400c02c06acc080b00106c1954ab50a39001c6003481aad711e47020c42224660340002c2801ab3,
  0xd7ac3d72feb1700b1dedb20070035eaf8060000701ab30a0080b00b0041b067b1e42b5008032e41003064188659651a2f00502a7f3ac6a2388a11c354c37e8198a3ccda004000400c02c2801ab30202c,
  0x2dd650cf6903800ab77371f6f2fd6572b691ae353fc0303400b0006b0558d7b3f1771c02db76b8b703000258ae2c966da5224800502c002749e6dc962b9b1cff1c59b69489200140800301b0006b0558,
  0x4400c2401d8760d7816125f0d02c001ac156008ab40c03466180fe8c80e6de47268b76141f0a810da565dbf8131cd24028827c2469d631c00c002350cf88ac965264cc2f810000962b8b202db19076f,
  0x614055f41fc66b2c60996a42700001d7816ab761aac7a01f60125f0d02c001ac15633f1771c044962b838599850157d2f3a707f190aa29c60216ace32df9309400258ae7fc21002c001ac1561b76b8b7,
  0x2dc0e6164707c100940002d666de47da4cc268b78d433e21222f8990940000761d835e058497c340b0006b055801c08032adaac701e86b0940d180276dda7281a56d09903000ab761aac7ad78962b838,
  0x1eb60125f0b0166da7a7085b791c9a2dd850401f0400059b698d7882f2add86ab1eb60125f0b00ae085854801f0a805aca29264e32f8ea33021002add8760125f0d7ac00976fc7165cff69035b11989a,
  0x301006c001ac15635e030840375cbf9edc000c00001d781603086ab484d8760125f0d02c001ac156025aac701ac10dbf1c5973fda40d6c460268b761520db3195f522c60996e1b42800d002add86ab,
  0x5635e030ef0080319c0d67c85270985d11f6dd8f1d05b6b50526c0502531030000075e030ef19f6172416d02c001ac156360845f0022ad5976f5989621011c245d3f9c7034000075e058490308547c0c]

set_option maxRecDepth 100000 in
private def cert2 : List Nat := [
  0x6d0ab08400006c001ac15600c8f75e0584918361d81f0d033fc729a258972138b6dc11e905de8aad5938829423092a07cab05ee66380ddd290ed241000001b0006b0558d7007a688403400006c001ac1,
  0x3952808400d781612460d86c02c425a80f1cac6bcaa685ec2409400330cda1a8907c2500010006c001ac15600c8f75e0584918361d81f025a9a6c76f2e4b7294427c866998bf3a8c36781d5ef4ad25a5,
  0xd94bcda4cc0ce356810604c248d825000962b80e0e3920140a4180e0001000761d835e058497c2c001ac15600c8f6cc0878b6dcb72b4a57cb282fcc531b8131c25aaf6ca16169fced07c2ab2c638a6c9,
  0xd835e058497c2c001ac15600c8f421ab46603b8b6dcb72b58509687dbf84e042734a0908400006c001ac15623dd781612460d87607c38831cd28d5f200b6927e32a21a70a8241c16309c00d7816d8760,
  0x1ac15600c0340e726117c35e3bc0305b40cffa2c7011a68960400004001b0006b05580323dd781612460d87607c0212129a6c76f2dcad1086609c885940e0978b038000e392db00a418270001000761,
  0xb0006b05580300d039c9845f0d78ef00818058100878b6dc112dcad0cc25295f22fc27e0410000c531a18668d409c0000c02ab536ed80a0940000a3d258aea6920dbcd80140a199060840000761d82c0,
  0xd7b61d82c067cb36ddf0124ef00c1872622e2f3f16fa216b1c6d4fda68a6318c325d9a9f8d4076ba038000300dd0001b0006b0558d8760d780e724ef04084a6b6fc7165cfc216c5e22940d00001d8760,
  0xab1f0034962b80e5cdc807cb25d41000361258ae5cd6607cbc5d67b2c80e002c001ac1561b70449d175b603400006c001ac156361d835ed00160300d67c872cdb77c0497240eea1b1a6721c7b2003000,
  0x5d4990876f300be094009f0f4da4198b235d742100361d78ae039737201f2c9750400003001b0006b0558d8760d7810724ef0621100867549f05940d278962b9224800503400c7ec001ac156361d835e,
  0xd8760ab1f00340cb0006b0558d79c7038fe6dc118c89a274196d9851fc1f0a95309c00aaab4d70250000c006c001ac156361d7b1f0348621025724185955203400d8760d7ac0ab1f0042476dc9a5cc1f,
  0x124198c80219e1a09c0003001b0006b0558d8760d780d09484d0827d05c93bc1884467549f0594080340000761d82ac7c00d032c001ac156027d72aa798961c2476dda72fc9d281b6a40ec09c00c2401,
  0x5600d8f6cc0335ea680e25f03e2c118345d6d8917c8c5319936482a066cb6546ae8ac937013494130000c006c001ac156361d780d67c85270985d11f6dd8f16c2772418ea152130be3000d00361d835e,
  0x25891e2df2318280031f0340c006c001ac156361d78132129a7236fd70888b165da41300001b0006b05580363dab060d87607c31f0335e04f6fc7042cfc5dd0411d081004c0000761d82ac7c2c001ac1,
  0xa9530ac0009496e2ec08f7610a0917c8c53199397c1f0a8ed54c630ac00006c001ac15600d8f40cd8760d7b1f04dc93bc1884467549f0181650a31c10b3fd042b2108872013000f88af420ac00a6992,
  0x56361d781309496e2c2b72418549650a0912fdf204c0003401b0006b05580301309496e2c848f761d82ac7c0600442bdbf5c108c02fcec5742b002c009496d8760ab1f06dcadd782b6d8f41fc196141f,
  0x2f369e9ccc015a00a41e7cead02c00006c001ac156361d835e0300d04d9f2cf8b6ddf00a1c93bc1819d52740ec3f4bf3199203000d87607c35eb004909c1916ba73f4bf319920a0000340c006c001ac1,
  0x5600cab0648f47cd87607c166037656b8db2dccae4c0d002c0d7abe052ace96c15600ddbcb9ec35c886701e87e6c49a275855941fda54b48005034007b5661745fd979b9c38803400258ae02d660e365,
  0x1d8760ab1f0b000c1937301ac15623d1f35e05b40c0700cfefec700b03486211b659b65da4bd8d40302c00032ac1c47c00761d81f0191a7b62d7034976b8d61f80357d09cfad303400006c001ac1,
  0xcb72acb00f0039b57c03cf909b4c1300001d7816032c001ac156361d800b724ef0621100c647c07c1c79b5587e1b41d5515a0880b00001d781603361d82c0ab0647c07cdcc0b71f6f2e4bf9c1ca1b40b,
  0x1d0e6f8434876669ee33c1e0000102c8701cb367f5e0580cd8760b00647c07c1c77369ca8b62d704c7e1b5ae25d2103dca2fc0f00001d87608847ab0006b05588f75e89b28314c67ff9326cdc6940f,
  0xd83a80245a178fde6f281963d55098caa8ecb32d024000075e0580f124ef00f60d85c9b03a8e881802cb321d9f03006b055891dae25e9ae4f093f81e898c531a626687a352647b824080763e94b02409,
  0x3190002c0003001b0006b0558d8760d7b400580b67c872cc0703c49724ef060020276f2e699c71d0c7b3f1b465c823d98f211d9cc40c9eedc0900001d781603c493bc03063617240b21c0cb0006b0558,
  0x7c07cdce632fc1972a701b40e00009006c001ac156361d835e035c906211598f4649f02589191d003180d0000903001b0006b0558d8760d7aac038647c23d91c0b0640d218840840d003a73d1929f091,
  0xb0558d8760d78647c07c1c63d71f7369c982a2d8b5c0f25dae1f85c04d0f0643d33663658cf07d9403c008ae7bd746731a3289819e6c0f0000c006c001ac156361d835e0340eab2117240d000b9dbc64,
  0x67c0cb0006b0558d8760191f01f0718f5a7558982a0390d98204c00034b30048767c09032c001ac156361d835e03c4909c198c952e9d9219dd0194e28f5e725c988ae0003c000040d21d9f0240cb0006,
  0x2c0d7b60d840e2e76f12427067a77406d194fd98cbf17b7303c00034b30048767c09032c001ac156361d780f724ef060675499204fa87406589a3d79cc626373a3a002462b034000075e0600d2cc87,
  0x91da7272d68f6cc02803b277cb2cb128cb5601765e4220300049804b4f3e5f8a32d5f299d293740a00001d8760d7ac0030090376f2e75c0380f724ef061d00086d194fd98cbf49076dcc6a1780a40c09,
  0x8c8193bd00ca0c531f2a6897c07c13003652f369331a008c240a43ba336b39a2a03c000075e0580947360d7407df08801c007440dd940e0037c59788034000075e05809472c001ac15636067c872a1b7,
  0x3372ba272a0a57a03c0000409470b2d7816d82aeb0006b0558d863d71f7317c0f03486052ceb26cdb2c0d00001b0006b05582741488814000010251c2c8a4b0006b055804d66cac95690140035e05414,
  0xa8c5903c000075e05809d81d1b00ea470b229006b0558dec9d198636d6a324f8831d22a08050891689c12048005990024cc76d2a316414000010251c2c8a4b0006b0558d8760d780f5990024f2843db4,
  0x5600f7b78124d0f6d32b04c14d9769049f299cc7372a34106b03c00470b229360d7900ca0c431f2a6897c07c14000cc04c130000d00409470a4d82aeb0006b055817c0f3a814d976904a9a7c89331db4,
  0x6c001ac1563600275e0580e8c3617c007abb07035b791ca5274b58f5f2e930631781c1267374dc4a504daced418630340000761d81f001c0d03c60034000075ec1c0dc1b040251c2c8a405ac001ac1,
  0x3763a04f6b034002a09f4ac1300001b0006b05580251cd800e28f61e9d00ca1668ca30d789303c603f9b4c272b5db2a0480000760b0006b05580240e59895470a38c2ae8f5c72745f889a40532b03c00,
  0x361d81f0b023d71f732745f31a226d59a30cd41ba649841d0480000761d81f0d7816026ae472c001ac15600e8c0b1034a38cba70096640095049b791fa4274c631781a017631cd4089a266eb007d80,
  0xb0006b0558d85f00300e035d58c0b128cef061664000200c95048936de47e909d31b815da803502266eb007580374f604c0401000ca0010251c28ec001ac156230d82aed7812180fe6d309cad76ca812,
  0xeec9a336b3990d0340000760b0006b05580240e470b229004d7a7c4000f25493ca0606d32bca97c5ec200300000760026ae472c001ac156361d78160103272611ea00c1780400001d7816d8009ab91c,
  0x380c03460c1b0403e9a99c9524df86d30cc357c5ec2003000d7819b0006b05582777b6d46618c935d41f0a56203c00da4bcd9401b0006b0558d8009d781903a30abb618f5c7dcece17cccb35a0b2c29,
  0x3000010010251cb0006b0558d8760d78a402dc93bc18599003d0930480b00001d87607c0040251cb0006b055803232548f402c67a8e30dccf802c0000409470b229361d81f0012c001ac15635ec1c19,
  0x5636102eac845c902c00010010251cb0006b0558d87607c00b91c0ce9cf4648a33190002c0000761d81f0b0006b055802e476dc04026ae4735e0640e8c0a3274b58f5f2e90c63165f64ced07c2a18d53,
  0x4100b00001d8009abb61b000402df017827ea1c901000004094700b2a08767c04b0006b0558d8760d79b791da7272d68f69ab300a8c9925dc0331b3e7cad32452f02c00066cb02ac902800006c001ac1,
  0x30c02fda182df20a49d5d5b724c0d00088d736fdcea33e00c00004c7299d70b9dbc010251cb0006b0558d8760d7b4005b1ecfc0ec808828f216c1b17c09d8f6807cacc182cb2fc42b24ea3c6671acdc,
  0x21d9f0131ca64b9dbc09472c001ac156360d7b4005b1ecfe8ac80a3c85b17889c03000010010251cb0006b0558d8760d780b031f0ab2117240b0036f037a7594a3031002fc0c000b9dbc190600e2c4a3,
  0x190603202c00d86c0ab2117240a00001d8009abb61d7804d700c029f01787709de63bc7b0090540c0501000004094700b2a08767c042e6c001ac156360d7a476dda7272d68f68002acc028000040b,
  0x472ae0107c02fa7b0002549d0ea06d1945e0177300800e9d923f4c60140000409472c001ac156360ab8041f00a2a08767c801db61d781601c32724efea00200c5ee937c69cb62d4951a37ee851b01402,
  0x1400d841a06f6401000006b635f62d7ec03a0efd8c0200001b035ed836101ac156009472ae0107c0299f21ca802fa700b6f2e5d0a019a1b465260fd2fcc2dce102c4a33d5b41d00100001d8760d7809,
  0x6cf270280047006b0558004d73beb6d896659495220912c727401b2ca32bca97c5ec2002c000256667cb36dc0a00096211b3c9c09000ac9a6b635f6101323d121d0147d5180700361104346354599b48,
  0x4077c26935e32c8cacd1b45c9326064efd9006b05580240ac735c2e6b6d8965023400962bc7fb022010044080033f021af02000004ac9a6b635e327c346c8f24d14ef06726d9006b05580280b67c87,
  0x17942ea31da6408000012b269ad8d7d88078c9f002b46c8f24064b9d14efc9b6401ac1560084728a220a3c9db36c99fcad00050bf3a807000019a4d701e32c8c193bf6401ac1561f00219f2cdb702000,
  0xeb80500360008012b26935c0a15323d12e902eeb1e6ec5182650aed02800d661c02c00d82b635c1c05f647b019d73b102800004d701c08d7b613be321241901c002b269ad8d7964efc8f448ca1d01546,
  0xd88081907c87723064efd8c0b00002004acad8d701f60016593bc44117445340a1b05adb807000012b0d700ab6d8005964efd1269c8cfd51728ca40a00360008012b269ad8d702804c8f44015461f479,
  0x80701805029d01b40100007008012b269ad8d7d880bd7b61018ef8cac1d1b2406558d17261247c7c2ae0240c595662e75c9c06d035b2e48a30180021b270340067c876cf270300001c0200669ad8d7,
  0x50080101aebbb0070200995ca913857058498ccefea76f01c000081906049024000080113c51137a5eb8040681b44f852e5df01c000140601800b02ea0180000402ba005000011540200001d8ab6,
  0x17a703000028d702c0002407016320280002009024000140101fa5020000136001c00013610140001406bac040100000806bb00707017bb4040100000801019434484f1444d2e75c7980406ddfe1404,
  0x74017000100500504de60540003c0112c140000a19c13000110240702c05668120000d2e4110000f004500400003806030087400f0000ddbc0e0000c0100902c0601c05004023dd180580d0000b02407,
  0x66402000130400a0500d0381505c0200c1102c0901c0698d0434077dccc06842309036568f655d991bcdf73c020000a00c03000150081600800020021241605c170000603008004050240b010275484b,
  0x203c01138010000f040050200c018040481102c0901c021f86d564fd074c2]

private def cert : List Nat := cert0 ++ cert1 ++ cert2

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1.refute 10 10 1023 63 1310 65 0x7c00000052000000d68000000520000001680000005a000000d4800000000000000c480000035a000000d680000035a000000d680000035a0000000000000035a000000d680000000a0000001680000035a000000d680000037a0000001a8000000000001de5dc0000035a000000d680000035a000000c480000035a000000d680000037af60eff04000000000000000bcf0100d7d8ff009f834089759fb001fa9308d78dfb00e0080000000000000000000000000077f011188f90000dff200b04180000dfd1002865800000000000000000000000000000000fdf7fffffff000befbfff7fff00069c29d4cd3ffff55326ef36ff000f9fbcae7fe60007b77ffabffffd700000000000000febfeffb000000eeffffff000000f6afebe300000000000000000000000000000000000060006e4e600003700000000000000e4ef7bc00e01fcfffdffffffffffffffffffffffffffffffffff9dff200d3383069434 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1.cert (by decide +kernel) a hF hC
