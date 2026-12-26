import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1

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
  0x7f9f78142a0b4d6a3c00a39f77dc005bc0b038108365c001fe814af83400a3a0581400a39fe7f800836259716f5bc00a3a0b5bd6f0025b9725c0020ba3a5b96c008320d8340082e8e8320c0028e82e0b,
  0x816122e6980028e84a12001f7814a8a5c00a52950b296001fe87ce7a5400a3a1f87c00815f77f8d6a50005c22da4c007ddfe5c1700000b03a91a4800815f77f8a4a4400814ef3bc0082df7814d9a4000,
  0xa6e9d0e29e001f7849fe87cd8a70433929d002057de0b0f8443669c001f7010053869b0016fa3e2689e928aa2ca4c154c8450e294a582ca65310369a0029103015a5c05006982ec1ba6400814bb2ec00,
  0x958008168e95a56001f782d715c400861f782cdba8800a3a18860005bc0903e5c89a278a28f4c4300b02ea40efa6aa02aaa1001f782caa2a80001005a7a9d11c430e131a7c40a8000816123ba9f00004,
  0xa2a6b0021fa3a899ac009aa6b9a80087e8e9aa6a002a586ea60028e8621f34ea50021986aa400218a3a1986400861f782ca99740096e5d96c005bea2a41719583c96257a66a3001f782cdc95c0095a57,
  0x1fea3a5191c007de0536a070020681e0600205a3a068180082df7814a791800a3a0b860cd8fc008fa3f8f80082e8e8fa3e0021882e8e90247336400024591a4500218a3a45914007de1837a890026b,
  0x94437006535ca8a01822a9e15aa03b7b464180654852d6a45a1a5486a400a3a126a5a9002184b52d002054852100205848edaa00084e14a9c0084a8e84e130021f7fa122c28a001f75c9720024794a51,
  0x1f7a3a338cc007edfc7f0007e1faa30007de8e7e1f80016fa8e5b97a5da921ba9a6a9ae9c1166ca268c6a6a96a40087e12a385617e8d402a90016f916408faa486e3fa4a468180d062082aa9481c04,
  0x8c697ad541daab0000902951aa8007fa8e7fdff00213a3a198620b91e0587e127f8d034e151084986e1479cd5868be0229d948390de538d8ae2c0b106aa3001f700c02382360023615a34002338d233,
  0x87e182dca77e4090f04034cd40fc082e014048b002c1754cc73186e009ee34c007e1f77fe138161886612a3a1f7fa0b29df902601800ae2bc12850b8854083429c3521b0e61a346aa014031b8b346d26,
  0x7fa1f2c8b2001fe87cb32cc007e2057f9f78621287e0ba38a77e4092dd491685baacd634cd7010d8a76aca70413340b341810f44933cce01cd3002057de1f7f8d6361750faac001f87de8e82e05849fe,
  0xa3a1287cd088400882218800087e8e882200020b860be9e8009e67a9e4008168e9e6790028e82ccfab4005bda9a31fc7f4578ce358d00a0265b97aa39a8459b0d38180d8229481e5194cb32c801aac00,
  0x9e8d30122088a2185681126a79e0d59ee7601c0b9dde9104d3001f77f8d89dc009da779d8007fa8e9da76002127fa052ba7b0028e87cd535400815fe84a789ee832ba7800281a0a8100212a3a81a0400,
  0xa8a570e4049de760028e848d1344008621f31cc70021887cc68d4005be2007a2288615a9e988cc058d000816122ea330016faae9095a586a40aa31fc7f4578ce358d0095245ba883c95c3dab61ba9279,
  0x8fc44350040cea83bc426a400a3a18350d4000c7344d3001f7780d1000c731c005bda9a3009029fc7f457aaea2a421b0f6560f2a4ab65895cd38d23500c0231c0b9eea7856213444f9d9ea31c00a7045,
  0x7fa0584e187de1f84a8e2a4a32c0a406e14038c6854ab008d034834290007de8e92a0c001f78618b62c00849e47f40082cf33cc007de182adfc0020c839e00016fa840934c0f2aa5d91aa481a1ba9a08,
  0xca15120ce850072e40539ccf0d0a8001f77fdf88660c7fa0ba3a1f86212814cd86e4b869fb7e8a48020102cab030a99324f9405615cd0388330d03c7a8cf0140301cc603c1b7a1e416860488d00020b,
  0x33400849fe814e22e4005be3e902457820f8fcd39583c0f658ab69901cf37a032885fd9a87b9b18b2a0ab001ff7e219832187de1384a0587dfe82e8e3361b92e1a7edfa292008040b2aca90540c2a0d0,
  0x6e0f902457f0ab334d09443b94cce29006074ac2ac005bda98faa1902457820f8fc0934ccf336510ea53338a40201d2b0d0001f7860ac2b000a3a0b338ce0020582ceb33c002e4cd0c4cd001fe814e3,
  0x95a5891a997823e83e408fe450f235a566c9a8a6001ff800e20016f33a4d2ae5c834b288019888a6886a60c432a90d07f0062980087cfb340007ddfe298a60020c930ce0016f9700f026a134da97823e,
  0x298d3028c72ae353222088a21a94493540838e0d38a0139e949dcfba743d10604162ad488076a4007ddaf488007ddfe6a8fb0020180ce70021f860c63241938c00860c8320005bcab33a4d298e2804cd,
  0x280c8aa938b1a30016f2ae5c298c734c0a6a6a486ea68fe1d6aa6a1121e9b0d42c8e26b4178063a32cfb02006161af68ca6000598edaf0021f32ccb001ad8e1ad001fea3a376b4007de186b5aa0016f,
  0x850005bc0a03698048212f4ca01a1300218328ca002052f4bd001fe87ce63980087dfe848e48380080e7d80c0082e8e9f203001f77f8d77e8003ed0c199e40020b7de054310c0025a16c5a711a90016f,
  0xa3a1287d008d00015c564751f70875888008161247d1f0020582d1d474005bc0a0268fa60122f4067a61432a19a1e1a15c5616d49874008620ba3a80a20fd8680086685864008628ea1219001f7860dd,
  0x280932e8baa5a0688648ec007fa12394e50016fa502c7ea9d01256a680a026039fe8f11446838e610c0184d4104c1d876596a63785aa78e0c300a370021230cc300212316380022285e3447c618dc00,
  0x309ce25d1d0021287cc2308000111d184648ee4a79c0600678474007dce09e0008160b47a4a0005617e348ec005be940b1fa0100a0268f8393c9ac3f048e58d8c88ec0685219a1e1a15c564861a0016f,
  0x4d043474005be940b1fa95a9da6a039fe8f47521036596a51d0016f0100a024bb87401484005be37a502c7ea9da680a026039fde08428f868431091d474005bc044761115c5688949485ef0741c03496,
  0x495250021f4c1300005615dc19f000982228dc659e400a3a0b3fe370028e82cfe888007dcdf874002f67801a1a0002c0b937484005be9a0268fa529d0b1fa4742002c0e9ee0d048012f4069e04511a0e,
  0x27c5b160044f1499f41c035e81f9d425dce7449274400849fe815149f4000c02e9f1f40016f02809a3c0b03a7b8352104a3686801874069e45715a7c7c9ea524422805b169627d0604c1251dd250020b,
  0x8621f3e4f90021f86013060c6318000ae8f851850e8040221d0b02e3c280002053c0f00016f4742b0e29a96e5f4940a0268f8d9d19e18500408876797d27f0016f96e5f01a7915c567d27c7c9c77a842,
  0x15c56169c745458a08007fa054551500260a06221ec6d1a67da0800a3a0b860fda04005be9a02a800182b0265b97e8f4842c0b9f4318ef79cf09805f18e3b0ea22184f97c9c75429c27c88071f33bc00,
  0xe29a0280996e5fa3d259fe80018efa0a8398222191ea011507a0420353c2f0123bc005bc0a0267c79e6017c638ee81888611a67d1b5e8034bc0501254150002052f0bc00057159c716c584568300282,
  0x89408018be3766899a4c00218a3a657e4008322589a270a0298a24c0240a93a7c941f8002058620b7f9f78940a0380da3cdb3642c0f57a4e41305018505382fa9c0e8043617a001f87e5250016f4742b,
  0x21887e1282dfea3a9c4150040c7b4c5e87116612c3a3d93b4fc07048c12d94b014161e9a541c819fc00815fe7de8f358d80b29c93a650021287dfe861f73916612c49360dd01a4e0020b861f77e68f,
  0x82d0540e694007b8940d932653b4de998399a0e12a4be014097a19e6582e06475708ed00218a39f787e128160b415039a64c4007b9942b8940e0368fa71e60641a9fc2c128d93b4f60e0073b8c0014ed,
  0x7fa1f3ba250380d7e28f35a9d0b0d7010be060c19301965da000a367a4451187a391c210ce40021f504458d9a0674619300087ccc3300015c613ba3417d96001f815c61190ed3b80084a8e7e5f78621f,
  0x848090380d8d91ea729b7a0df2fcc0018a1060deaa83a1b47b7d5141a5140021f84a0b815413d819068c00109a7c1ce25d9d1e8712211e754a147800699d4194937559d0021f67597002057de1882e12,
  0x84902408004940a6580ea3dc77a9f25e80d024e47042e1093b04a7f45007318c04500082cbf9fc004940a6580ea3dc77a9f25e80d0263b391c165c2e10a36450c00524c0020b300c00020b861f7815fe,
  0xa52779582c020062ede9036596a5e43be4c93000a7125028098197a115969302b0c294a74e47ea091585f0120a47e4c00125029965e80e0368f025ea71e9e3324c189141585f1e1025363631a4c0028e,
  0x1d86f432ab0021e3f6931da490021882e8e924fd3f4007ddb06c0009728387a85a4c62a8400a3a1887d03a4c008dd02a1075a1400a3907a10009e18530805084cc330005bc4529a8f97132a70ab2c80c,
  0xc04f7ea9bab800a71acaac776c1590200613d856c0007de0b6b1ac000561745c55e4c0016fa70ab2c81732c1603245a90a6a3e5c1164c0accc01807a261c922a16c249aad971745c555570352133000,
  0x84a1f5f17c0021f5fd2d0016f2acb205ccb03245a90a6a3e5c332a28724865e1e3f649a4d046c008018614b5e91e0cc0028e86104410005be902982c2acb20328f9724c65db0a0c57ab9a065c00a702b,
  0x44c880025c5fdee719f6289f51a888469a521485001fe4691a001f17a49e5fc007b9f62789e0016f034218cd7c0021e925044b4005bca6a3cab970b2030163312d0b941034212ee335f00510a5733000,
  0x970850341906a596a5a1454587117f1f8624812c200850020584920480002ae0d05c165f2974e01307485214002acbc215978ec654b1937146d214008159364c008621f4b12c00062212ab22197001f7,
  0x970040152d93085345ac4412004c761e80d9652c5fda92050d214007de054350d002902982c95c050128f2adac442491ea4c55d931c5200011044d10001fe7dd0b44c6844c007de18441100016f298ab,
  0xf539482569668f971a991648a921c6b10919867489c80e53505da14b4067b46c6811f1d1b0000a6a3cab93059681a1002057ddfe4250900015078b2480005be902982c95ea20f65691648a921c3328f,
  0x6c004931a1680fb15c850021f8628ea228d40db00003a1260e4b0005be902982c95aa2a921ca3cab970852ec0d965a96c23315c6187a3b4b085000ab6811f17e330016f214ab2eccc0680da40a60b2a2,
  0x5bca62acbb818196585617e3b185ea47c2b82a94825960016f2acbb299a015c61659b0480ef9551d2d25494596001fe2d0b4001fe87d186c0005bccc29a8f2aea2a42190b28795c850e92c9ae9ca2e77,
  0xa3d210b8e379ea418e1c8de1401dfd0016f214cc65a4529a8f9705617c63aa63ba2c619ada00adc77c878a04fd920f98502e108fe7f46a0867d1b5f07a09a6c00082e8e3f8ff01cfe000e68384268000,
  0xa0809541e81080d4f0bc049500016f47438944efa680aa3e83a061e025fd8cc424f01c324b4a92548725585007a14631b9157f400860c9324005bc0a0258379c638dc079e21d016330016fa061e02809,
  0x190b2001f99993c0016fa6809480ef4f02002cb4480005be9a02a8fa0e60474ef7f6224f0644f0000ac38a3d3c0b02e3c03aa24f9a713c0016f02a827a9f20255026a9e7c0430353c2f0124f0005bc0a,
  0x97cb22c8005be5ca3d20a402c2c80f025312c8005bd20a402c95ea24f25ca3cb203283982819a668322350101d324b20016f482900b257a883d9728f834b20341a075314d4b402a8001283019ea98222,
  0x16df4479153b8004940e02a0e0ae8f4ec12034bf025506e0131805f300ed3b9f4799f271c7e47858468ee000579f1f20b89a7c1e60021287db86e00087de65400084a1f3d9200020b010082fcbf000a6,
  0x1d25028098d8e3318cb064b4059ec479b81805f688b400061188775351e0025c29a8fa0caba86853ba1c189934546e468008621f6ed15001250380a8382ba3d3b0480d2fc093b861189f271e8517458,
  0x4823550b604cdb001f70e03a38566a70db002128620582e8e87dfe7de8f401031ede336cd91d43d0b0dc015061a0814615b470020e4e0364002fe5c29a8f2ade70b9314811a01cbc9fcb4014b400120,
  0x25f8a3e8d401031807b414083669d0ad2136cdd37807a7043594df0494a1c87341cd9002057fa122b93b02cdf0021891e8e87df7816127f9050229d896520268f401031ecdb015197a0df95407950ae,
  0x36591a1a9561e437400214cc298ab659b079c422d02baba0e2d0005bdb02ade721446108a60b8cc65a5ba928f972834ec22085312c8b49ae9ca2e9b3661d450b40020582e1287e187de8e29e25028b7,
  0x1a8663f90500157561c721c870010c4246619d5840c00374a6a3e5ca51a03ec2c0fe9c88dfaa79867a985684071b224381000028e87d05380005bca6a3cab9702b0c294680fb95a23116ae686242ee93,
  0x110b1b5aaa4c3a890fc88cda0021f3f0fc001f76b90b0016f298ab2ed8381842826a841c007ddfe42d060007316066416816161d100da002057f9f71b4040169d0e0376c69b368681010b55c7210000,
  0x344cc04c8588100368a60b03881c2e2acdd60c05a3d03916a49710f872480e92d3c2800190f000ab79ca66a8f91b62341e241d23443c007de0b43d070003829a8f40cdd970871c8da16d0682a8001907,
  0xa50e30ea80018f0330005bca689a2768c852acc88d65da681da40c90b00495cb40016f3322029a8f2ae5c214b434413375000e0da0b02e81d8379c0543c5d1715871d0a1ac85001f77f90a428005bcb4,
  0x2ae3504e203228f972577ea1d96c2b0e0daa0cb24fc3a3668b9acfc01807324e3300f037c232c8003768519463188db3c000a8a8910cdd002a936514364005bca689a2768c85a3cab970300b02e4853f,
  0x20b5ecd90020582cb72f00082de318c005bccc2c8a689a2768c852acc8010c98d41d38c052d0138828f9702b4fc3981e9b9e03d4e8da10e834ec242f007a14621946336c240016f2d0a689a2768c85,
  0x55c710900081612648da00125028bca3e9018e570f4053653a0acda1585f1e4f036400a3a12404f000125028093686637c6118949aa95b1b4da001fe87db337c007a57f01c0219462368da0021f4b8da,
  0x90a60a0ab79df84310d1e4b20022d8ba3021400090a60a0cd1e8e60f87a001fe3a07a0016f29a2689cab9728f68c858d4c82d013330b201005324e307424a529d9dea218e9c0f4d94e51008c7a1d4da,
  0x244973a0343e5651204c0f69f3a00002809369d24dc130340e554e80002d0b15b8b48502e327100d368008324b33000861f782d0e324005bc2429a2689e28028290a0ab4de323200087dfe849162d000,
  0x89a278a00a2ac280a5838a62b7e25c01005442ab1e82a8b4856b6392c8721c5c76bc892d0c81d4e3060c905c6e5fce80d8f9285f52c80087c340d9be3e400330ce936260a02a89dcb8a62b8b40b741e9,
  0x8b5ad8e4c6431091e1af71cc60016f090a689a278a2298ac85320ab31a2d6b6390a8b20282879c297e25c38c781d1e971daf428b41c4704197f018340d8d0318002c824299f8325071b4e30016f090a6,
  0x9bc24001fe6d0cb0016f1e8c6090a60a0e69aa6d2ade71707d8d26f320005bcc61e82429a2689e28028ab0a02960c083223532c171e8007f976320005bc2429a2689e288a62b028282ade70a5f89702a,
  0x3894e806a7a5215884b20fcc60028e848d22c8005be9251246a44152ac007dd11298001707d8d26f1e8005be5c2aca689a27091f80a0298a1e7028b2318cd3982d0b26a1ea6d320cb41c661d1c716634,
  0x27cd0001f7630cd000245bca60090a41c670440d03cc832d0b0c121320005bc0f03411898280a6274de288a42d8ca2b71c8502e2f8c4cb0016f034aba30117ecc69eea7856212ca9c14159320005bc0b,
  0x76492248007ecc64000087d9e38c0087d2f348000916f9bc561750aaaca616402321e83368c0240a341fb318b32d413320007f8b52d4005bc300b02e7a9f24840e539c70a8b91204a4f8183001c7adf3,
  0x14290a51580dc37000cb7ed000016f0440b400cba3d0b71c30334005bc24348022d2341650719de838ccd04e8c0240a300b50541d02d4f049000c02c0b9f271c2aa3cb90c84a24897731cd24c92001d6,
  0x3250c1b507336990340e50cd2001f782d8a334008d26f32000044110001117c7441c1100011044005bc243223b8d0b441c5d19c5934802248110340f2ae8c3367ba9d0042c370c12104400856212c83f,
  0x444df0d117001fe6d511001853dc0b10d3443c00848f73dc008161882c293acf20b03d584eb0016f09056174d2029ac83e8f931220c0027a9011650e001fe84917404008161882cb72f80d0614c2dc00,
  0x165a66cc6f2ec002f085214003250c1b5073329933a4d0a00a024294de3289a278a62b2142d1b8eba60bb7a8120700143c0245e372f45905518214007f9e1460003250c1b5070046e008068dd131646f,
  0x2ec003250c1b507004297a86e44c6f1c8897b97f0082a314df1ac89000c944c297a889430721bc6e1b4eb0d8f95982caa04361c3837cbb1a00731489001f7448c50021282e8e87dfe7a8c5618ff07034,
  0x297a8cc43c0201a373e4591f0b4448007a98530c2a3fe0e37e431a0593c24443c003fe423fc0084a8e904ff0001904ccc024ce934290282860c0e035c67b9f60b002266a830dcb0c843049cd73095,
  0x30c2a04a0e5003226c003300933a4d0a40a0a1833250c1b507005ea1b8eb0380d04c19078892ed12208837b0388391710df326d1a16e373c002990c398c89000c57589c4680045e6245c0084a8e98517,
  0x90e000cc028ce934297a80d8dd127b8f8164180c90126c7c121c5468008617e26c003300933a4d0a40a0a1830388926c02449400d8323e089002123e0f80001404a3844800330ce934290a00a02585,
  0x4b69455e860b52e0021866d2d001f76c52b0021287d284a0000905d15801aad100110e1e4c5434021c10147859438008492b478005bc2417456430c934870a300a2dde0439fb21429225ea0d083468c5,
  0x7c89a7c02c4840e5554e71dd6064120a8972e432129cd730954e8005be922ad43034ab0010d4786e4b9390016f4b8ce4be4da494462d430952e0016f8982989dea8a00a4bc005bcd14adaa028398644c,
  0x1590e2d0c61e46832479000245bd0e17528008b416456005392ac090293a50cc60dea75d8b104cc6001fe848b12c40084a1f665760016f1768f93030485c7039430016f0900a0268c4a0ce935000a428,
  0x781d5ecdf0a83861d7e5957b0002c12a9f5f8001104561d7b0016f3480a3250c1b8b73ac850340e225550d0bb2ec006b0fba3c38932070b13a0016f02a8c3250c1b9fb6b25b1025e2dd280007a044c8,
  0x8ac280a40a0257904d4c0357c4dd3e0f4da368005bd5060c3402cda55579035790016f034254dd3e0f4da6280052d4c051870016f5ed5060c341140b054da555790357b002055e579001fe87d8e60c00,
  0x915504c280a40a024010d0363e4df0a8e87a5f1268a125dd85a08f3a0005bc0d5f1214f9615804e13800585600d94c0016f89a278a62b0a029028095ed870358a485373682d11565368005be2689e29,
  0x28093250c1b8014e8292ec0436863531210384e03555078e80016f09004004da5300a0a4094840e0b0281395504ce83e57f7d8020a899310b972c120c89a75ded2844e00212310c40020b6dcf90016f,
  0xaad10010b73a083164c54e8022151a224341740050d2f3a0005bc24174d24a00a0268c3250c1b8013a0591a143400c54bc290a1f2269f00b121039557581325c9e7603623c945a09e000245bc5d34928,
  0x4e8011101c84e368630781560ce8000245bc29028c94306e004b72eceb21472038893a0341102a570e8001857a4041c9133a0006b28f9e214114381324e278005bc243250c1b801174d20240a4a09e,
  0x2794c4a25b3365e04400a3a0b6a14c000245bc0189a272793a8a09e000245bcc94306e0040a3a06831472440042dceb2140e224c3328341101c061ca4e800090013a1ac3ee8f9e0383a000090c94306e,
  0x20b49ccd000245bcd21e507004c9314e81a09e000241e4c94306e41e6f322371f0028889e1e8005bd0743128348cd16de05320f1e400044110007a044110016f0447917c74430c91f06e1766f888fe,
  0x138005bc244305b3480a024793246e41c9e00840164da18dac3acf91383407950138000916f3487941c013250c1b9272ecda010da000fba3c3855e070b127000c94306e334e86b040100000a428704e8,
  0x284eaad10010b74a0591a0cd314021e4005beab4400a024da1f0eb49c837a92f0acfb4a0005bc24028c500806449a749c0007815a2947070eb0002440402278c520cda002124a49e000c91387c1a4b4,
  0x1646c0ec350028e4203b0016f0911031406008ab02912435ea4b86e1a5a449ded04c15154350ed592dc4f0d4007fa1f5d4b7000241e467198c5008c84e4591e8005bc240450c325071b8011e47a16cd2,
  0x5526f165ea4010b0dc30148005bc240d4011e467198ab02a8c7a0e39bc597a83014c527ed59148009e8bc304181e8005bc241e467198ab028c50087a1d4359e8bc304180d40082cc1304003151001835,
  0x348005bc0a44809044531646c9bce0a4d4a0186ea10530016f02a381ea3e025ea14da41b95291421901e80c0530020565053000245bc3500c7919c662ac0a1e91200409a30111480da62a70702154869,
  0x916f1e467198ab02a8c0d40100c4aaac7532092165007a85242c30a9c370d4008499a148000916f0d4031e467198ab0287a004a60268c0445204c1d8e2a714c0d7a0d20c02c0baa87084a128007ec37,
  0x1302ca8a940e1000016f0904a2ac0a0268c7ec37a9c414ad580050b4023fa403c0dc005be5b11e5e566a3aac759a9769b10000053130391350b55e94ab69e10441002a58fc4514c000900200cc512800,
  0x31497019121e8eb2f40d039d622800aac752d0370016f090790446619cab0240a0d437401080a0e89cdef1646c9d26f320e01d40844001260a625d6a22a750d40042271420007de8e9c1080028f55d58,
  0x89a270d4790dd0642804424110a4288a009029ef2588a16c739bcc8a4c7c3149940014049d8a600d400005bc09551c304c367d9000016f028094495470c130d986314000916f4289602809418040044a,
  0x1f05ba4cc5000245be2689d064280400509344fb68e8f0242b49e3681d121ea560b0eb55e1a16e5996928000380e4f249c00090351e4374190a01001400fb4ac2b0e0393c9000020b860f23c8000916f,
  0x635290003e110cf0f8000d5091e66f1dc5b2acab001f77f9884a0000d4790dd064280442411400772d1280a428314df5683e110cf400005bc2489a278a2298ac090a1ef028290aa2d02d8500897315f1,
  0x2a5194d472c983a2a6f1dea716cd20d4003484a34800074192f0b20016f400351e4374190a0101133a4d4a0e2804ab37c332c8ab0016f090ce9352838a01a49090d03e5695c0c4732c929008b2001f7,
  0x7e2a6332a442272975e083cce93e5015e210c8d5a94480c40601cacab41d134a8540a403462388152accd80477399ec004310021f600ab000c77ec790016f044790d5094283741804400ab344fba3009,
  0xa904833a4d93e92976507f1e015c56018070c60f2b2ad0743d134a8540a403462030152aca3015ec200771a160404600c40082df78628e84a1f7fe057f8a3aa8a95441006d532c05816e006ca0128c00,
  0x29000110a3000245bcc71e4310ce8c0d23fa4aad4f00299dfc110005bc319aa6c33a4d96c4497a5d0cea43521b0cc005bcce0ce4d93e469420603457820aa011eaaa00c8568aa9c33002a588449356a6,
  0x916fa30790240a7d1f818861290ab2c004034cc5246f348007f91c3300015857798307c09a259d32c0007f91b2ac007ea9456c040f69da88a800024a3dea0ad5ba503f0f60ea8a14108430095a33476,
  0x7e22768ca87a8a40c0a4000245bdf8a3c79a4972008622ac61010cc1bc762a00f4c6a00c02c574a8000245be2689df868cb05240d2a0005bc2418861a3009028797e1f4a3ca42a0d200a36850391e400,
  0x68e8f9e039130df13e76614a8000245bca389a277e1a3a3c028da140e44c460df02c4f9d985290007fa1f46479000350466f0c433000245bc79a48a431c310cc348fead4f00299dfc0c4005bc6218626,
  0x21f6f8e6000241e4012a0a42d06028df8a70d23805735004a6e770e4d40016fa722689da3a3c7a7a82b13d18a52770543d4ca1339512125c50c0d400006994c70e4d2001f7384c70016f28e2689df8,
  0xb0d43753b088214c5f002496755002c09a381d0275010016f28e2689df868c7a7a81e15deca1481400005bca389a277e1a30107a078ef35000090b418079004a37e0a8350df4b039399665f8c7018a8,
  0x514130ad014846e1ce9359457a71eaa6e760cc007f990404005bca41e4a389a277e1a32a2a24069ca269e3507a60cef054a80016f090a828df8a3e14a88a42d0601e40189a2768cdf541150ac384fe07,
  0x47000190601951e464000916f28e2689df868e8f13c50115ea3d457008c8991853dc0b039179ee631400082cf53d4000129b9de890e5080016f0d4a389a277e1a3a3c110cc79290a802c0e0429246146,
  0x4b8005bc2428df8a722689da3a3c01420508da079e0c71e83f01919380577a82b395284a5125c11c0551c0021f67d290016f090a37e28f8d9190067801a2689da31e81e3511ca8912125ed4a0007dd74,
  0xd51c28df8a703389a2768e8f044508d87a46530088b20793304ce39dcb69442b951ea95457088007f8b62d80028df8a3c063be1da402c38c005bd3038c0d03e985501c04822a492e32806088007dd73,
  0x1b82c57c220016f95de80369136d390016f7c8a1281f577c68a4c5871c0ea4a7b049330016f9440b6b6548e6556bc5871d2e0016f28e2689df868e8f190601a86958d6271c48042577044238c000916f,
  0x7c82b0c0d635d750b49604ddb7689135800861f77f808378d80e43a0ace17c803004a146df51a4d80016f0903528df8a703389a2768e8f0451c08aae38d3002277a252e0e43a31d3315c6ba4d398da85,
  0x48b8020d8a70d6284517d413ab17d0e8510021f849fe7e29c15857534de755f512c54154f69f1c9008970b851641db1a09077851001fe87e121a46064116008031dd2a37800815f787dfe8940a025d3,
  0x4054524201bdeb7cc9f0800082df7815fe848a78940a025f4158575245b169f8a3de835cdc0ae7c71c4202d622b86008451150007de127fa0b8161f860a9894090285615d4916c5a5446e2f9f82b8af,
  0x469c08a6f184621602000508141ea8da079e0c70ac7a464cd0fc06394774a1c07b0490541fa8a8a1081c4d01f0016f184a389a277e1a3081ea0ac307e8200016f184a37e29c89a2768e8fab9f271c0e,
  0x1420ea52a21243d580761dc9002c0ea48b7a60bc04c1e049ee7d9a77d4a2278000916f7a5f1710972700f750900016f2c8b702dc403423a6050000241811927802088005bc240cc3528e2689df868e8f,
  0x16f0d4a30c02b07c3389a277e1a3a3c119bc61188580885024277a7455580761dda52a570ab01e2f17a14000054169e8a90016f090508389e1084329c0b7a49000876334900016f5c134024a70016f,
  0x28df80b17ea52900e064000240041f0d4a37e0501902c81e9449c500016f090a389a277e1a37a86154057190e0a4c01a3d669383a49ea28d900350640001f0cc3528df8a3c2b0c050594581a8e093850,
  0x1bc1208caf67413094008621f5f4af0016f0903528df824001a3e7881c2b141081901f0ce2689da30e83d2ba6f18462161f2725c72682703810775db23c9425d5609c00595661a8ae000380e6a224000,
  0x9e0270955059515198581a9051a0737b01e3b4b2094008160b644b20016f090270d4a37e0900068f9e2360ac3389a2768d2e141081900407c119bc61161f271d632680e042921a1f076d499edec09497,
  0xa3e2502c1671c2b0c0d771005084ba014005bc24838a37e004376940f50812c011928f7a42702e92182ac35813269f676ddc250bc002124a8270016f090500d4a37e1080046407c3389a2768e8f04490,
  0x4500110819025a520ea744b374ae0f66f18462584581dcbc008947b80d0381a5042500024010027b8055c2ac04c94000245be2689da3a3c0b015f17115325c0f1a5d3269dd77094014007f9f784a05,
  0x7e2962428f8d82b0cc1138e2689da34ba6f18462161ea7c84b71c761dc0e042921527b4841c04a1d7a1bf08450281de25dd4754951400081dec0f41e2bc500020b4984b000245bc1f0cc3528df8a3c11,
  0xd4a3899f889e8f68c3307c25a582b4b89038e3614150151300b02e5903a8511501864a146e2500d068b507c00815e2250005bca389a277e1a3a3c57161f471c101900087dbc150005bc240941f0d4a3,
  0x7f8a5150007de05624500016f110d10d40902a56526580d4007de056ac35000100ac297e8300bc005be2689c330402d0bd5e040005bdc703810524100016f029a38a0330001f322931ec25000245bc11,
  0x2056d8ba0016fa4a8f4c4aa0b29aa40ae0016f0340f524a50016f0bc440d50c424ce19e4da48505118b03416150950016f0941f1685e0447b200b41602f1103533a4da48505100d150aa05494001f7,
  0x1f897674bc0029481c902e8004310943467254005bc2507c5a1781125095161092d0a4111f81f86089a270cca52b809aa9f4524187ea57300b56102b054177a9f23bd54065eba71150e83d2e9f528494,
  0x78bc37d1d162a27a5f14b03d008977b9d3194e6275f55b51223c9a73c8f0016f09094471500262689c330442507c5e16949064137d00ea3ca50042b241ea041f28da787b0041609a200b62d1ceaa817,
  0x1685e044a5250012568f2e82c23e924c48f0016f0900989a270cc110941f1785a5268f2511c23d7a3902b241ea70636108ee23c005bc242511c540130962689c33025f40441f1785a5240e004baa3ca5,
  0x4509254580042f140000916f0966f07c5a178111103543109254ce1dc580064da48505100d150aa054350002407c25168940049523ca309400090940042507c5a2548f7e08f000245be2689c330941f,
  0x2ba1d7ea57160090082b2427d525141f8eb330ef23c005bc24140357e28f0946289a270ce6f07c5a178112940100c2f2b8580267d525f41f80e875fa95ccc0ac90450eb74454000240d4259bc1f1685e,
  0x52418140601f862725ee7d95c26455755ed288550016f090259bc1f16a7d1f88f140357e28f18a2689c331782b241ea8d8043308f0016f09054140357e0ba0b28f0946289a270ce6f07c5a178112942f,
  0xcc259bc1f1685e044a523d181540b4c4550016f23d180966f07c5a9f47b150500d5f82ea2689c3317811026aa524550583da88e4474550016f0908f460259bc1f16a7d1ec1117aaa05c090d62689c33,
  0x6877505c813c940016f23c090d62689c33044259bc1f1785a52455160100ac507e0e40551d250005bc54140357e0ba0b28f89a270cc259bc1f1685e044a5a493123c005bc54140357e0ba0b28f89a27,
  0x7bc020402b150ba0b0622943d7b8e506814108492deaca29383e69c2701c1d9f3250000916f23c090d62689c33044259bc1f1785a5240e15458141f8a3de900810150ba0b06229494a897a0f4157b8f9,
  0x16f0901107c259bc5e1683589a270cc507e28f150ba154580402b23c095240e7a5f1008977bc94a8842838e50fc10000245bc9423c090d62689c33044259bc1f1785a5240e15458141f8a3df17a497,
  0x900e036a280e7ea3e1400a9a07cb3a294100412a709542289464064a4259287707c0081523094005bc2403413064b52d8013509507c005bc240380da8a039fa8f85002a680aa50ba0ac014fcb506011,
  0x26e1a09850000b7a703f29ce51083500024004ba0b27b070022d804018bd078252dd350fc25000ba0ac907a9860fd50184834ac25000b52cc1307c005bea280e7ea3c0d038119582c9641f6a4110016f,
  0x2086f9e54329482001834a46915400861e5150005bc240467b072a280e7ea6812a3e140080a0241f004ba0b02504c350ac901429c2bd5009a1a7b1971dc83a14cd50df2269497c05a094000900142289,
  0xad0b48494000245bc250467b08454072a280e7ea6812a3e140080a0265b97c132be9c1168901855208500ae940d45000024a24548500226c5023c4b140001dc842004b12c007cd5927c617c88f002ab,
  0x8454a6812250550d425000245bc50a8a039fa8f850020467b070b601825a680a0265b97c82084542be9c0d42b26c0423c4b0d400a50350d4000416f092039fa9a02809a3e6d07a6a868ef00503a586d,
  0xa742c011fa0e0000916f046a214c450e28f096965c29d2dc020100a04cc10d4008621f3e8250016fa8a039fa9a024119ec1c094450e0468393410c11000245bc50a8a039fa8f850020467b070b601825,
  0x1f16552c781994a5206e1e00008c212d8af04c54000245be8f0d6360462689c331eaa20e22d11a141401f0180da267ba7023084b62bc1314c005bc1f0367b12c12140008160b2e04b0022a8b04600294,
  0x5402665deca147720e4c2c840168b0098005bc249ec53a3c358d81189a270cc7a4229c012a20e22d11854048015f8dd0242b1e197a1501208599305819c76525632206d2c0780020b66082001156e07b,
  0x109b26e098000916f0d411a8a26a3e278d8331e8388b44614c01011082e8dda717e958260340e964ee6a503044005bc2414e8f0d6360462689c331e9080057ea7004a88388b4460267b1507804caf]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x1c9651bc00815951500019867145a51d8530021f6f45100040a3c631986748827144270006091051144005bc2434c269aa21856a7a2a7b04e062c60800cba1000004411000110d4110016fa966a09835,
  0x367b3fc1298c23086434d84309c1e2f4530206f150223c264088005be2689c33a3c59930581692d488510889e1b822000671ac681bc6f0020b861241bc005bc531bc6b1a281aaa4c14c00694541c46f,
  0x849b91e0005bc0989a270cc08010fc07d2103454000245bc131e9860783d7b0510040d07c53002055e05100011a51700f41309c27001fe5dc27000245bc40a3c11008038d9200e44c135174617004d35,
  0x6188421881152932d81948453525451ac53000731696514c005bc24088278b44089a27118132c412024900ac114b03314c542d81d0642330121005084e0ba4ac430f4787b85f18197528db5985a10c00,
  0x7c9f5284230021867054001fe63c53000f53e04214400092788740110c0087d8209c000916f0452c1022689c33a3c2209c2b8b44604cb110c530f4ba0041f03423144b6150220016f04c0989a270cdee,
  0x65c3da145108cf91085315110aac2300057181f27d4a115000849ba14c000916f2e8110f4222de2d1022689c46a28120252c50090a3e360ac515402e10c2701997a1542084230cc771d92b14c5415c69,
  0x34430182300451a164c14d0b0c4e315df57c9ea284220016f89a270ce8f9305314c001685e52453000621c103144000916f088b78b44089a2711a8a048090452c5002e2428f10c2701a360ad500ccba,
  0x2945b178000916f1022689c333440908c0107c0d09c30484270016f09023004d10250b14c270028f2e8950b05b1695708c005bc241022689c33a3c114b022a28b75402b2422d8d8460241209d400b942,
  0x105bc5ea50220fce5044491002c7e9709aa6da2812a3c1f10c06011ed4641f0016f0905615c22a704089a270ce7731e2d0044607c202945b07c005bc5615c22a704089a270cc2b8b5ea1190807c20,
  0x1e9197a81b5502b4497007c000416f090229a8409b5831628aa722689c332cdfa0bc0d0842b16a91aa9ea0486e360550bc000c064080000416f08a6a1026d89a270cc5717a940b1fa07eac0104f7a81f,
  0x8d2931a47b080012cc0d03e910495417c7441c20000105bc1fa4c229a8409b5831a4e08d217a2aa78587ba728f044ba3483f9e0e50e420000105bc229a8409b68aa722689c3309c571581f60c200bd08,
  0x16f89a270cc7a7828f0ac903d451842378442f000105bc2007c229a8409b68f2cc0da440f875fa95c9096c51a163701a601425f09c005bc0f0362689c330c12103c00040245bc1f08a6a1026da2983,
  0x1dcf00440004010000245bc100444089a8f89c3308a6a9b68aa9c1f008038d8391304f462767a8f71bc59858f085c10000105bc2408a6a1026da2aa7a701f08027005082e83f0bd183946f858f085c1f,
  0x8d8028504d0400b7a572a502c7e801046760e00407e0e04d170826498cc40581e5e863364663ec11002343c1971dd61a04800800087d8107c005bd3c0300b30d8532aa713e459a20e92269858fda4e17,
  0x2741f000df44462078005bc110400c0e07a2a51d058000916fa502c7e801a3c100300b00a36851727a44d0241108e4c1605b15ca45267d188311807b1f951570170629c7d92c7b5f528811000245be8f,
  0x4100300b1802209e9c9e0c7420067b4a94493208800a503d0884513e763d4270016fa503d39449180577e8100300b078587a5f107c1754c7b08965050627b8220016f0400b4c65da640d088007b5f5,
  0x42004a701e161e97c54e06d71024125e81f14c65014050016f0300b0541c06c270481f194697b95104d7c5041b001f72b4270016f0300b1e85247d1e06c5b1686e71151084210016f092940f4e5125fa,
  0x5bc10030a9a503d394497e80102cc4a62380341a4c54144a9c7b41e0181a001fe3a81e00024005080129ca142018865a4d661ec1b000245bc11a502c7e801a3c100300b08e4c15c16a883d3944908821,
  0x3ec681a43b014000916f01411a502c7e801958100303d39517068953ee5a9641b0e0046b02044075044001be983c2639901b0016fa503d044e5125170142c7ea8f0581b4641a98e648d1021881a00024,
  0x393b04a7f01cc004c184f5400e807000052428f10cfc01816000245bc052428f40e5a346360ac100300b004ba9e2560b25921c73a1404018a9448bd044000928fa502c7e80101411a8a14a7416019aa,
  0x4543a7b454028005bc240142b0400ca3d2e2410301c2316801428070016f01490a3d033442b0400c4b8114286d1c5aaa4cc94183a844775669c0582c1229001e10780070020e0ad204940a0242e4840d,
  0x5080109a9e29c5f9ce7c1414c4971ec7e04c09aa94905c196740a000245bc0715e8f0400c0142b02dc716d2e9f460158a57a8908d8ae025f49f14995c437a0424507b1f93b054ef3301c048627ae9c,
  0x5b16b2808e245670580022e3d058001e4ab188130016f0300b046348ec132a0110007b1fa9341061011ea04c0018861a15ea01011000245bc0701490a3e360ac100312e02c57159ea71df216ca59f40a,
  0x961fa54ea700468a614e4ac4a1ec41014005bc240400ca3c050ac904ba3601c0a0441305a34a4c7b014000916f02805041ad8e42b0328f4ba3c01c908d862186858dd027a9f2020751dc6017c1627c3b,
  0x1d6f090440d42686e4d9aaa4a4a5d7f2214b18b85448356a7018ac0768a540e2aae0144e9500407000055bcce01c005bc240400b030e26b4051103509a1b804e78e8fb9aaa4a51af812219583c16215,
  0x140a0241001c1319c58128593a074170cbaad0e7a0d0058000241001c05028593a05c325071746904c000456f024090000c01628044000303304000030075be270300001d6f8980c00007015f802800,
  0x58000140706c0902811aac16419091690a0112f20c5b7bc8a0740001c050a01b00024028164245a4280116cb4aac70369060101a00013058000280501c1002459160cb3a05c04c671d0163189204c00,
  0x800008c3e0980001c050a4230001b568220000501cc5084000140a01cbb080000290607c000290a07800029090740001c10028110141a059091690a16eab1c1060112f20c4a1e81d1d085224c946834,
  0x32290300004e938d07b1f0fe0581600007044050293a05800090010040004c1a0581d1681e080271fc280a4130000a174290000a138280000a0dc27000130745a0785b0581a07c0408074084df08826,
  0x680001c054bc160000aaac0e0001307634a4c7c1b87b3801e004161d47407c040182103822098060002301c105bc0b43c0e0016f0301b040230240b03a2d8bd378c63202c00030110162b0300004405,
  0x78402a000093ac2900024258280000906def09c005bde0084000407a0800009002008000682008422098272e41a0000785827000070b426000070a8220016fa9c21000230400b614200001002cc3,
  0x233d42b0000a32428000130180e07c1d1c01e00404058833c217068020a2370780004c1e0180e07c0405883004f085c1a00820086111d0270a0290a82b7b02d7c04c0a00008cf20b40002c1184c2b,
  0xb00082cf40cc000b43d0c0310020582cec0c000014360b40004c1e0746d0a0061de110381f004043c2171f41a00820084290a9ec0ac2d1342b0001a008200842a0b82f0002b0b42e0f42e0002333c2e,
  0x2fc0d0e0005bc0d0340001e5f0dc005be5b0cc000ac310d4330b4303cc2c0c4000ac06074707b833060360cc000402302407484360001006c230253e0d4000ac06074700c5110cc3a0b0300c40001c2c,
  0x6c0970839002053c4370000b30812000110481100024264330002400c03000130180e07c080ac1e0746d0a2601c0310cc370e0147b8c00b4343f00f0c40001c0f03c00014340d00004414050000204b,
  0x70250ac34060307d82d0480001e090d000025520ac005be060940002cc40640004e170781d1b4288442f0c47d09c3300c020180e07c080ac7004414049f60b4343f02c0d8370c019130390944704800,
  0x1ca170701a010030000a4401c0000a128190000a41c180000a4301200013074061c01e1b4281dc123c10200c06000130781d1b428844060381f1c20a85c7d09c2f02031008030cc120e0210a42a064bd,
  0xb41a0741e008e50301f0080008c1001d2e07c000322d0300002de907800088262e41d000050c81a0000604c661aa220600001813810120000304e1101000018130a0121a0691b86d3fa3706003064f0,
  0x1b069016931d00e06904044380140002c105381a0000501c10024e801400018130600203222844670a83b06801030000c0f30b01a0000604c180086c1a40c0a2110982a0c00c000230400b71c0c00006,
  0x13018050a2221a4050000604c12030210600219c19015ed0ec11050012c4c0068170340f01c350741e0f405001fe3a41e0000908c1006d370740001e0201c005bce2068000181319c180640c08420,
  0x909803c000241006c2372c090000906dc30340001412064200201c00411050b10681701c353000d03c1d0783d01c000601300cf007075070000300200800030180641900003018670600000c061980c,
  0x2400064040080500c1804c070842a0b808071f5034a11d0098d00f03810230935a402000190080500c1804c200201c01df5034a11d0098d00f03810230935a40700018030105b88d040000296a04000,
  0x4061b00100003038030000204e9300c00004061a402000040141900c130600c01c210a82e0201c00402044142c415024741d4274100f1ec0b0280d004000909703400028a60280002dd902c0002d4f,
  0xc0100813410010000101408004000041600400]

private def cert : List Nat := cert0 ++ cert1

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1.refute 10 10 1023 63 976 51 0x400000394000000b5000000054000000b5000000054000000150000018d4000000f50000002d4000000a50000002dc000000b50000002d4000000f7000000000000000b500000029400000015000000000000006e500000031400000000000077dd3000000000000002d5000000f54000002d5000000b74000002d5000000f540000035d0000ff00fffe0000000000000000000000000000000000000000000000000000000000008b80000000000001bf0000000000001ef0000000000005ff000000000000820e0e61055ff03f47bc16cfe43f00361f4864c4ce50100000000000000000000000000000000000000000000000000000000000000000000000040414040020000004000400000f026a3c0e00000000040000000007cee60d2600000f66e21c0e00000e5fffffff7ffffa3bffffffff1ff7fffffff9ff0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009fbf000000000000000000000000000000000000000f3000020002289b5efffffffffffbcdf7bdfcfdfff400f7bc70e95ffff000000000000 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1.cert (by decide +kernel) a hF hC
