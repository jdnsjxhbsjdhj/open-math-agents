import OMAReductions.R_Constant14_c14_le_7910_R1_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
An interpreter with 840 states for combinator programs, in cells of 5 bits. `T` is the machine at the
level of cells (61 states). `tb` is the transition table of the two-symbol machine, 16 bits for each
entry. The kernel checks each step of `T` against `tb` (`chk_all`).
The end of an argument is found with a unary tally at the left of the front cell. Copies are written
one cell at a time at the left end. A reference moves the cursor `co` over the separators `sc`.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_Constant14_c14_le_7910_R1_H2_R2_H2_R1_H1_R1_H2

open Turing BusyBeaver

/-- The cells of a program. -/
inductive Pl | A | S | K | R | U
deriving DecidableEq

/-- Tape cells: blank, erased cell, program cell, marked program cell, marked argument ends,
separator, cursor, front marks. -/
inductive Sy | b | d | p (t : Pl) | c (t : Pl) | X | Y | Z | sc | co | P | Q
deriving DecidableEq

inductive Md | kx | ky | sx | sy | sz
deriving DecidableEq

inductive Cp | c1 | c2 | c3
deriving DecidableEq

inductive St
  | F | N (m : Md) | I (m : Md) | B (m : Md) | D (m : Md) | E (m : Md) | G (m : Md)
  | PF | W (t : Pl) (i : Cp) | BB (i : Cp) | CC (i : Cp) | FX | HF
  | U1 | U2 | V1 | V2 | V3 | V4

instance : Inhabited Sy := ⟨.b⟩

def um : Md → Sy → Sy
  | .ky, _ => .d
  | _, s => s

def cb : Cp → Sy → Sy
  | .c2, _ => .d
  | _, s => s

abbrev Act := Option (Sy × Bool × St)

def gT : Md → Pl → Act
  | .kx, t => some (.p t, true, .N .ky)
  | .ky, _ => some (.d, false, .PF)
  | .sx, .S => some (.X, true, .N .sy)
  | .sx, .K => some (.Y, true, .N .sy)
  | .sx, _ => some (.Z, true, .N .sy)
  | .sy, .S => some (.X, true, .N .sz)
  | .sy, .K => some (.Y, true, .N .sz)
  | .sy, _ => some (.Z, true, .N .sz)
  | .sz, t => some (.c t, false, .W t .c1)

def T : St → Sy → Act
  | .F, s => match s with
    | .d => some (.b, true, .F)
    | .p .A => some (.b, true, .F)
    | .p .K => some (.P, true, .N .kx)
    | .p .S => some (.Q, true, .N .sx)
    | .p .U => some (.b, true, .U1)
    | .p .R => some (.d, true, .V1)
    | _ => none
  | .N m, s => match s with
    | .d => some (.d, true, .N m)
    | .p .U => some (um m (.p .U), true, .N m)
    | .p .A => some (.c .A, false, .I m)
    | .p t => some (.c t, false, .D m)
    | _ => none
  | .I m, s => match s with
    | .b => some (.p .U, true, .B m)
    | s => some (s, false, .I m)
  | .B m, s => match s with
    | .c .U => some (.c .U, true, .B m)
    | .c t => some (um m (.p t), true, .N m)
    | s => some (s, true, .B m)
  | .D m, s => match s with
    | .b => some (.b, true, .E m)
    | s => some (s, false, .D m)
  | .E m, s => match s with
    | .p .U => some (.b, true, .B m)
    | .P => some (.P, true, .G m)
    | .Q => some (.Q, true, .G m)
    | _ => none
  | .G m, s => match s with
    | .c .S => gT m .S
    | .c .K => gT m .K
    | .c .R => gT m .R
    | s => some (s, true, .G m)
  | .PF, s => match s with
    | .P => some (.b, true, .F)
    | s => some (s, false, .PF)
  | .W t i, s => match s with
    | .b => some (.p t, true, .BB i)
    | s => some (s, false, .W t i)
  | .BB i, s => match s with
    | .c t => some (cb i (.p t), false, .CC i)
    | s => some (s, true, .BB i)
  | .CC i, s => match s with
    | .d => some (.d, false, .CC i)
    | .p t => some (.c t, false, .W t i)
    | .X => match i with | .c1 => some (.p .S, false, .FX) | _ => none
    | .Y => match i with | .c1 => some (.p .K, false, .FX) | _ => none
    | .Z => match i with | .c1 => some (.p .R, false, .FX) | _ => none
    | .Q => match i with | .c2 => some (.p .A, false, .HF) | _ => none
    | .co => match i with | .c3 => some (.sc, false, .V3) | _ => none
    | _ => none
  | .FX, s => match s with
    | .X => some (.c .S, false, .W .S .c2)
    | .Y => some (.c .K, false, .W .K .c2)
    | .Z => some (.c .R, false, .W .R .c2)
    | s => some (s, false, .FX)
  | .HF, s => match s with
    | .b => some (.b, true, .F)
    | s => some (s, false, .HF)
  | .U1, s => match s with
    | .co => some (.sc, true, .U2)
    | s => some (s, true, .U1)
  | .U2, s => match s with
    | .sc => some (.co, false, .HF)
    | s => some (s, true, .U2)
  | .V1, s => match s with
    | .co => some (.co, true, .V2)
    | s => some (s, true, .V1)
  | .V2, s => match s with
    | .sc => some (.sc, false, .CC .c3)
    | .b => none
    | s => some (s, true, .V2)
  | .V3, s => match s with
    | .b => some (.b, true, .V4)
    | s => some (s, false, .V3)
  | .V4, s => match s with
    | .sc => some (.co, false, .HF)
    | s => some (s, true, .V4)

abbrev Con := St × List Sy × List Sy

def push : Sy → List Sy → List Sy
  | .b, [] => []
  | s, L => s :: L

theorem push_ne {s : Sy} (h : s ≠ .b) (L : List Sy) : push s L = s :: L := by
  cases s <;> first | rfl | exact absurd rfl h

def nx (c : Con) : Option Con :=
  match T c.1 c.2.2.headI with
  | none => none
  | some (s, true, q) => some (q, push s c.2.1, c.2.2.tail)
  | some (s, false, q) => some (q, c.2.1.tail, c.2.1.headI :: s :: c.2.2.tail)

/- ### The two-symbol machine -/

def en : St → ℕ
  | .F => 0
  | .N .kx => 187
  | .I .kx => 198
  | .B .kx => 211
  | .D .kx => 229
  | .E .kx => 240
  | .G .kx => 246
  | .N .ky => 257
  | .I .ky => 268
  | .B .ky => 281
  | .D .ky => 297
  | .E .ky => 308
  | .G .ky => 314
  | .PF => 325
  | .N .sx => 356
  | .I .sx => 367
  | .B .sx => 380
  | .D .sx => 398
  | .E .sx => 409
  | .G .sx => 415
  | .N .sy => 430
  | .I .sy => 441
  | .B .sy => 454
  | .D .sy => 472
  | .E .sy => 483
  | .G .sy => 489
  | .N .sz => 504
  | .I .sz => 515
  | .B .sz => 528
  | .D .sz => 546
  | .E .sz => 557
  | .W .A .c1 => 733
  | .W .S .c1 => 763
  | .W .K .c1 => 575
  | .W .R .c1 => 779
  | .W .U .c1 => 745
  | .BB .c1 => 584
  | .CC .c1 => 597
  | .W .A .c2 => 657
  | .W .S .c2 => 688
  | .W .K .c2 => 619
  | .W .R .c2 => 705
  | .W .U .c2 => 670
  | .BB .c2 => 630
  | .CC .c2 => 643
  | .W .A .c3 => 81
  | .W .S .c3 => 142
  | .W .K .c3 => 42
  | .W .R .c3 => 159
  | .W .U .c3 => 93
  | .BB .c3 => 53
  | .CC .c3 => 31
  | .G .sz => 563
  | .FX => 607
  | .HF => 128
  | .U1 => 820
  | .U2 => 836
  | .V1 => 15
  | .V2 => 23
  | .V3 => 107
  | .V4 => 118

def tb : ℕ := 0xcd40cd301ec0d0b0d1c0d070d040d170d140d130d100d0f0d0c0d0b0d080d070d030d030cfe0cfe0cfa0cfa0cf60cf600000cf10cf000000d200d1f0cec0ce70ce80ce70ce40cdf0ce00cdf0cdc0cd7062e062e0cce0ccd059400000ccc0cc705f3000000000cbf00000cbb069d069d075607560cae0cad06bc00000cac0ca7071b000000000c9f00000c9b07c507c5087e087e0c8e0c8d07e400000c8c0c870843000000000c7f00000c7b095209520c710c710c6d0c6d094a094a0c660c650c6a0c690c640c5f0c5c093b0c130c130c530c530c500c5000000c4b0c2a0c450c260c410c260c250c3a0c390c3a0c3d0c360c310c2e0c2d0c2a0c290c260c260c230c23097d0c1f0c1a0000092309230c140c140c0f0c0f0c0b0c0b00000c070bea0c010be60be50be60bfd0bfa0bf508ea0bf10bee0bed0bea0be90be60be60be30be30977095500000bdf0bda0bd500000bd100000c150b970b9700000bc70ba20bc10bb60bbd0ba20ba10bb60bb50bb20bb10bb20bb90bae0ba90ba60ba50ba20ba2091f091f0b9b0b9b0b980b9800000b930b720b8d0b6e0b890b6e0b6d0b820b810b820b850b7e0b790b760b750b720b710b6e0b6e0b6b0b6b00000b6700000ba00b620b5d08f608f60b570b570af7097d0b4e09790ab3097d0b46097909960b4109960b4909fd09fd0b380b370b3409f30aeb0aeb0b2b0b2b0b280b2800000b230b020b1d0afe0b190afe0afd0b120b110b120b150b0e0b090b060b050b020b010afe0afe0afb0afb00000af70af2000009db09db0aec0aec0ae70ae70ae30ae300000adf0abe0ad90aba0ad50aba0ab90ace0acd0ace0ad10aca0ac50ac20ac10abe0abd0aba0aba0ab70ab700000a0d00000ab30aae0aa900000aa500000aed0a670a6700000a9b0a760a950a8a0a910a760a750a8a0a890a860a850a860a8d0a820a7d0a7a0a79021602160a760a7609d709d70a6b0a6b0a680a6800000a630a420a5d0a3e0a590a3e0a3d0a520a510a520a550a4e0a490a460a450a420a410a3e0a3e0a3b0a3b00000a370a730a700a320a2d0000099f00000a2500000a2100000a290a1e0a190aa20a9d0a160a110a0d0a0d0a0a0a0a0a050a050a020a0209fd09db09dc09db09f809f709f809fb09f409ef09f409f309ec09e709e80b2f09e409df09dc09dc09d809d809d309d309cf09cf000009cb09aa09c509a609c109a609a509ba09b909ba09bd09b609b109ae09ad09aa09a909a609a609a309a3099f0000097a0979099a09790996099109960995098e09890b3e0b3909860981097e097d097909790977000000000b530972096d0000096900000b59096609610bce0bc9095e09590955095509510951094d094d0949094909460923092409230940093f09400943093c0937093c093b0934092f09300c57092c09270924092409200920091b091b091709170000091308fa090d08f6090908f2090508ee090108fe08fd08fa08f908f608f508f208f10bfa0bf908ee08e908d00c3508e808e308e008c708c408c308c408db08d808d308d008cf08cc08cb08c808c7000008c300000c7708c008bb08b808b708b408b308b008af089e08ab089a08a5088a0889089e089d089a089908960895089608a10892088d08890889088508850882088207d807d8087908790875087507db07db086e086e086a08690872087108680863086008530844084308580857085408530850084f0850085b084c084708440844083f083f083b083b08370837000008330822082d081e0829080e080d08220821081e081d081a0819081a082508160811080d080d080908090806080608010801087d087d07fe07f907e007f7000007f300000c8307f007eb000007e707e407e307e007df07dc07db07d807d707d407d407ce07ce07c907c907c607c607c207c107a80c9107c007bb07b8079f079c079b079c07b307b007ab07a807a707a407a307a0079f0000079b00000c97079807930790078f078c078b07880787077607830772077d076207610776077507720771076e076d076e0779076a076507610761075d075d075a075a06b006b007510751074d074d06b306b30746074607420741074a07490740073b0738072b071c071b0730072f072c072b07280727072807330724071f071c071c0717071707130713070f070f0000070b06fa070506f6070106e606e506fa06f906f606f506f206f106f206fd06ee06e906e506e506e106e106de06de06d906d90755075506d606d106b806cf000006cb00000ca306c806c3000006bf06bc06bb06b806b706b406b306b006af06ac06ac06a606a606a106a1069e069e069a069906800cb10698069306900677067406730674068b068806830680067f067c067b067806770000067300000cb70670066b06680667066406630660065f064e065b064a0655063a0639064e064d064a064906460645064606510642063d063906390635063506320632058805880629062906250625058b058b061e061e061a061906220621061806130610060305f405f30608060706040603060005ff0600060b05fc05f705f405f405ef05ef05eb05eb05e705e7000005e305d205dd05ce05d905be05bd05d205d105ce05cd05ca05c905ca05d505c605c105bd05bd05b905b905b605b605b105b1062d062d05ae05a9059005a7000005a300000cc305a0059b00000597059405930590058f058c058b038a038a0582058102f000000580057b034f0000000005730000056f048d048d049a049a05620561048900000560055b04670000000005530000054f051605150003000305430543053f053f053b053b053705150000053105460545052e0529052a05290526052105220521051e05190515051505120512050d050d050a050a0505050504ec0505050404ff04fc04e304e004df04e004f704f404ef04ec04eb04e804e704e404e3000004df0000054b04dc04d704d404d304d004cf04cc04cb04ba04c704b604c104a604a504ba04b904b604b504b204b104b204bd04ae04a904a504a504a104a1049e049e040003ff0498049804910491048e048e04890489048804870484047704680467047c047b04780477047404730474047f0470046b0468046804630463045f045f045b045b00000457044604510442044d043204310446044504420441043e043d043e0449043a043504310431042d042d042a042a04250425049904990422041d0404041b00000417000005570414040f0000040b040804070404040303ff03ff03fa03fa03f603f503dc056503f403ef03ec03d303d003cf03d003e703e403df03dc03db03d803d703d403d3000003cf0000056b03cc03c703c403c303c003bf03bc03bb03aa03b703a603b10396039503aa03a903a603a503a203a103a203ad039e03990395039503910391038e038e02e402e4038503850381038102e702e7037a037a03760375037e037d0374036f036c035f0350034f036403630360035f035c035b035c03670358035303500350034b034b03470347034303430000033f032e0339032a0335031a0319032e032d032a032903260325032603310322031d031903190315031503120312030d030d03890389030a030502ec0303000002ff0000057702fc02f7000002f302f002ef02ec02eb02e802e702e402e30588058702e002e002dc02dc02d502d502d102d102ce02ce02c902c902c602c602c102c102be02ba0cd3000002b802b300600000005c02ab0263026302a302a302a002a00000029b027a02950276029102760275028a0289028a028d02860281027e027d027a027902760276027302730000026f026a000000d700d702640264025f025f025b025b00000257023602510232024d0232023102460245024602490242023d023a02390236023502320232022f022f0000007d0000022b0216002b0212021d020202010216021502120211020e020d020e0219020a02050202020201fe01fe01fa01fa01f601f6000001f101f0000001ec01d301d001cf01e801cf01e401df01dc01db01d801d701d401d301c201cf01be01c901ae01ad01c201c101be01bd01ba01b901ba01c501b601b101ad000001aa00000226022101a601a1000002650167016700000197017201910186018d01720171018601850182018101820189017e0179017601750172017200d300d3016b016b01680168000001630142015d013e0159013e013d0152015101520155014e01490146014501420141013e013e013b013b00000137000001700132012d01060106012501250121012100fe00fe011a0119011e011d01180113011000ef007d007d010501050101010100fd00fd00fa00d700d800d700f400f300f400f700f000eb00f000ef00e800e300e4010b00e000db00d800d800d400d400cf00cf00cb00cb000000c700a600c100a200bd00a200a100b600b500b600b900b200ad00aa00a900a600a500a200a2009f009f0000009b000000950000009100000129008e0089019e019900860081007e007d007a007900760057005802a700580057006c006b0074006f006800630060005f005c005b003c003b00580053005400530050004b004c004b004800430040003f003c003c00040003003400330030002f002b002b00250025002100210000001d001d0035001c001700000013000002af0010000b00000007


def act (q : ℕ) (x : Fin 2) : Option (ℕ × Fin 2 × Bool) :=
  let e := (tb >>> (16 * (2 * q + x.val))) % 65536
  if e = 0 then none
  else some ((e - 1) / 4, if (e - 1) % 2 = 1 then 1 else 0, (e - 1) / 2 % 2 == 1)

def Mg : BusyBeaver.Machine (Fin 2) (Fin 960) := fun q x =>
  (act q.val x).map fun a =>
    (some (Fin.ofNat 960 a.1), ⟨a.2.1, if a.2.2 then Dir.right else Dir.left⟩)

/-- Run in a finite window. The result is the side of the exit, the state, and the window. -/
def wsim : ℕ → ℕ → List (Fin 2) → List (Fin 2) → Option (Option (Bool × ℕ × List (Fin 2)))
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => none
  | n + 1, q, l, x :: r =>
    if q < 960 then
      match act q x with
      | none => some none
      | some (q', y, true) => match r with
        | [] => some (some (true, q', (y :: l).reverse))
        | z :: r => wsim n q' (y :: l) (z :: r)
      | some (q', y, false) => match l with
        | [] => some (some (false, q', y :: r))
        | z :: l => wsim n q' l (z :: y :: r)
    else none

def BC (q : ℕ) (L R : List (Fin 2)) : Cfg (Fin 2) (Fin 960) :=
  ⟨some (Fin.ofNat 960 q), Tape.mk₂ L R⟩

theorem tR (L R : List (Fin 2)) (b : Fin 2) :
    ((Tape.mk₂ L R).write b).move Dir.right = Tape.mk₂ (b :: L) R.tail := rfl

theorem tL (L R : List (Fin 2)) (b : Fin 2) :
    ((Tape.mk₂ L R).write b).move Dir.left = Tape.mk₂ L.tail (L.headI :: b :: R.tail) := rfl

theorem step_eq (q : ℕ) (hq : q < 960) (L R : List (Fin 2)) :
    Mg.step (BC q L R) = (act q R.headI).map fun a =>
      ⟨some (Fin.ofNat 960 a.1), ((Tape.mk₂ L R).write a.2.1).move
        (if a.2.2 then Dir.right else Dir.left)⟩ := by
  have h : (Fin.ofNat 960 q).val = q := Nat.mod_eq_of_lt hq
  change (((act (Fin.ofNat 960 q).val R.headI).map _).map _) = _
  rw [h, Option.map_map]
  rfl

def Out (X : Cfg (Fin 2) (Fin 960)) (L R : List (Fin 2)) :
    Option (Bool × ℕ × List (Fin 2)) → Prop
  | none => ∃ n, Mg.multiStep X n = none
  | some (true, q, c) => ∃ n, 0 < n ∧ Mg.multiStep X n = some (BC q (c.reverse ++ L) R)
  | some (false, q, c) => ∃ n, 0 < n ∧ Mg.multiStep X n = some (BC q L.tail (L.headI :: (c ++ R)))

theorem ms_succ {X Y : Cfg (Fin 2) (Fin 960)} (h : Mg.step X = some Y) (n : ℕ) :
    Mg.multiStep X (n + 1) = Mg.multiStep Y n := by
  change (Option.bind · Mg.step)^[n + 1] (some X) = (Option.bind · Mg.step)^[n] (some Y)
  rw [Function.iterate_succ_apply]
  exact congrArg _ h

theorem Out.cons {X Y : Cfg (Fin 2) (Fin 960)} (h : Mg.step X = some Y) {L R} {o}
    (ho : Out Y L R o) : Out X L R o := by
  rcases o with _ | ⟨_ | _, q, c⟩
  · obtain ⟨n, hn⟩ := ho
    exact ⟨n + 1, by rw [ms_succ h, hn]⟩
  · obtain ⟨n, h0, hn⟩ := ho
    exact ⟨n + 1, by omega, by rw [ms_succ h, hn]⟩
  · obtain ⟨n, h0, hn⟩ := ho
    exact ⟨n + 1, by omega, by rw [ms_succ h, hn]⟩

theorem wsim_ok (n : ℕ) : ∀ (q : ℕ) (l r : List (Fin 2)) (o) (_ : wsim n q l r = some o)
    (L R : List (Fin 2)), Out (BC q (l ++ L) (r ++ R)) L R o := by
  induction n with
  | zero => intro q l r o h; simp [wsim] at h
  | succ n ih =>
    intro q l r o h L R
    rcases r with _ | ⟨x, r⟩
    · simp [wsim] at h
    rw [wsim] at h
    split at h
    case isFalse => simp at h
    rename_i hq
    have hs := step_eq q hq (l ++ L) (x :: r ++ R)
    have hh : (x :: r ++ R).headI = x := rfl
    rw [hh] at hs
    rcases ha : act q x with _ | ⟨q', y, _ | _⟩
    · rw [ha] at h hs
      obtain rfl := Option.some.inj h
      exact ⟨1, hs⟩
    · rw [ha] at h hs
      rcases l with _ | ⟨z, l⟩
      · obtain rfl := Option.some.inj h
        exact ⟨1, one_pos, hs⟩
      · exact Out.cons hs (ih _ _ _ _ h L R)
    · rw [ha] at h hs
      rcases r with _ | ⟨z, r⟩
      · obtain rfl := Option.some.inj h
        refine ⟨1, one_pos, hs.trans ?_⟩
        simp only [List.reverse_reverse]
        rfl
      · exact Out.cons hs (ih _ _ _ _ h L R)

def cell : Sy → List (Fin 2)
  | .b => [0, 0, 0, 0, 0]
  | .d => [0, 1, 0, 1, 0]
  | .p .A => [0, 1, 0, 0, 1]
  | .p .S => [0, 0, 0, 1, 0]
  | .p .K => [0, 0, 0, 1, 1]
  | .p .R => [0, 1, 0, 0, 0]
  | .p .U => [0, 0, 0, 0, 1]
  | .c .A => [0, 0, 1, 0, 1]
  | .c .S => [0, 0, 1, 1, 0]
  | .c .K => [0, 0, 1, 1, 1]
  | .c .R => [0, 0, 1, 0, 0]
  | .c .U => [1, 1, 0, 0, 1]
  | .X => [1, 1, 0, 1, 0]
  | .Y => [1, 1, 0, 1, 1]
  | .Z => [1, 1, 0, 0, 0]
  | .sc => [0, 1, 1, 1, 0]
  | .co => [1, 1, 1, 1, 0]
  | .P => [1, 0, 1, 1, 1]
  | .Q => [1, 0, 0, 0, 1]

/-- The side at which the head enters a cell: `true` is the left side. -/
def ent : St → Bool
  | .I _ | .D _ | .PF | .W _ _ | .CC _ | .FX | .HF | .V3 => false
  | _ => true

def chk (q : St) (s : Sy) : Bool :=
  let o := match ent q with
    | true => wsim 40 (en q) [] (cell s)
    | false => wsim 40 (en q) (cell s).reverse.tail [(cell s).reverse.headI]
  match T q s with
  | none => decide (o = some none)
  | some (s', d, q') => decide (o = some (some (d, en q', cell s'))) && (ent q' == d)

theorem chk_all (q : St) (s : Sy) : chk q s = true := by
  rcases q with _ | m | m | m | m | m | m | _ | ⟨t, m⟩ | m | m | _ | _ | _ | _ | _ | _ | _ | _ <;>
    (try cases t) <;> (try cases m) <;> rcases s with _ | _ | t | t | _ | _ | _ | _ | _ | _ | _ <;>
    (try cases t) <;> decide +kernel

def fl (R : List Sy) : List (Fin 2) := R.flatMap cell
def flr (L : List Sy) : List (Fin 2) := L.flatMap fun s => (cell s).reverse

def CC' (c : Con) : Cfg (Fin 2) (Fin 960) :=
  match ent c.1 with
  | true => BC (en c.1) (flr c.2.1) (fl c.2.2)
  | false => BC (en c.1) ((cell c.2.2.headI).reverse.tail ++ flr c.2.1)
      ((cell c.2.2.headI).reverse.headI :: fl c.2.2.tail)

theorem blankL (q : ℕ) (L R : List (Fin 2)) (n : ℕ) :
    BC q (L ++ List.replicate n 0) R = BC q L R := by
  have h : ListBlank.mk (L ++ List.replicate n (0 : Fin 2)) = ListBlank.mk L :=
    Quotient.sound' (Or.inr ⟨n, rfl⟩)
  simp only [BC, Tape.mk₂, h]

theorem blankR (q : ℕ) (L R : List (Fin 2)) (n : ℕ) :
    BC q L (R ++ List.replicate n 0) = BC q L R := by
  have h : ListBlank.mk (R ++ List.replicate n (0 : Fin 2)) = ListBlank.mk R :=
    Quotient.sound' (Or.inr ⟨n, rfl⟩)
  simp only [BC, Tape.mk₂, h]

theorem fl_cons (s : Sy) (R : List Sy) : fl (s :: R) = cell s ++ fl R := by simp [fl]
theorem flr_cons (s : Sy) (R : List Sy) : flr (s :: R) = (cell s).reverse ++ flr R := by simp [flr]

theorem start_eq (q : ℕ) (L : List (Fin 2)) (R : List Sy) :
    BC q L (fl R) = BC q L (cell R.headI ++ fl R.tail) := by
  cases R with
  | nil => exact (blankR q L [] 5).symm
  | cons s R => rw [fl_cons]; rfl

theorem lift_none {c : Con} (h : nx c = none) : ∃ n, Mg.multiStep (CC' c) n = none := by
  rcases c with ⟨q, L, R⟩
  have hk := chk_all q R.headI
  have hT : T q R.headI = none := by
    rcases hT : T q R.headI with _ | ⟨s, _ | _, q'⟩
    · rfl
    · simp only [nx, hT] at h; simp at h
    · simp only [nx, hT] at h; simp at h
  unfold chk at hk
  simp only [hT, decide_eq_true_eq] at hk
  unfold CC'
  cases he : ent q
  · simp only [he] at hk ⊢
    exact wsim_ok _ _ _ _ _ hk (flr L) (fl R.tail)
  · simp only [he] at hk ⊢
    rw [start_eq]
    exact wsim_ok _ _ _ _ _ hk (flr L) (fl R.tail)

theorem lift_some {c c' : Con} (h : nx c = some c') :
    ∃ n, 0 < n ∧ Mg.multiStep (CC' c) n = some (CC' c') := by
  rcases c with ⟨q, L, R⟩
  have hk := chk_all q R.headI
  rcases hT : T q R.headI with _ | ⟨s, dd, q'⟩
  · simp only [nx, hT] at h; simp at h
  unfold chk at hk
  simp only [hT, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
  obtain ⟨hk, he'⟩ := hk
  have hO : Out (CC' (q, L, R)) (flr L) (fl R.tail) (some (dd, en q', cell s)) := by
    unfold CC'
    cases he : ent q
    · simp only [he] at hk ⊢
      exact wsim_ok _ _ _ _ _ hk (flr L) (fl R.tail)
    · simp only [he] at hk ⊢
      rw [start_eq]
      exact wsim_ok _ _ _ _ _ hk (flr L) (fl R.tail)
  cases dd
  · simp only [nx, hT, Option.some.injEq] at h
    subst h
    obtain ⟨n, h0, hn⟩ := hO
    refine ⟨n, h0, hn.trans (congrArg some ?_)⟩
    unfold CC'
    simp only [he', List.headI, List.tail, fl_cons]
    rcases L with _ | ⟨t, L⟩
    · exact (blankL _ [] _ 4).symm
    · rw [flr_cons]
      rcases t with _ | _ | t | t | _ | _ | _ | _ | _ | _ | _ <;> (try cases t) <;> rfl
  · simp only [nx, hT, Option.some.injEq] at h
    subst h
    obtain ⟨n, h0, hn⟩ := hO
    refine ⟨n, h0, hn.trans (congrArg some ?_)⟩
    unfold CC'
    simp only [he']
    by_cases hb : s = .b
    · subst hb
      rcases L with _ | ⟨t, L⟩
      · exact blankL _ [] _ 5
      · exact congrArg (fun z => BC _ z _) (flr_cons .b (t :: L)).symm
    · rw [push_ne hb, flr_cons]

/- ### Runs of the cell machine -/

abbrev RS : Con → Con → Prop := Relation.ReflTransGen fun a b => nx a = some b
abbrev RP : Con → Con → Prop := Relation.TransGen fun a b => nx a = some b

theorem one {a b : Con} (h : nx a = some b) : RS a b := Relation.ReflTransGen.single h

theorem RS.of_eq {a b : Con} (h : a = b) : RS a b := h ▸ Relation.ReflTransGen.refl

/-- The configuration after a move to the left, before the cell at the left is read. -/
abbrev Vl (q : St) (L R : List Sy) : Con := (q, L.tail, L.headI :: R)

theorem swR {q : St} {w : List Sy} (h : ∀ s ∈ w, T q s = some (s, true, q) ∧ s ≠ .b)
    (L R : List Sy) : RS (q, L, w ++ R) (q, w.reverse ++ L, R) := by
  induction w generalizing L with
  | nil => exact Relation.ReflTransGen.refl
  | cons s w ih =>
    have hs := h s (List.mem_cons_self)
    have h1 : nx (q, L, s :: w ++ R) = some (q, s :: L, w ++ R) := by
      have : nx (q, L, s :: w ++ R) = some (q, push s L, w ++ R) := by
        simp only [nx, List.cons_append, List.headI, hs.1, List.tail]
      rw [this, push_ne hs.2]
    refine (one h1).trans ?_
    have h2 := ih (fun s hs => h s (List.mem_cons_of_mem _ hs)) (s :: L)
    rwa [List.reverse_cons, List.append_assoc]

theorem swL {q : St} {w : List Sy} (h : ∀ s ∈ w, T q s = some (s, false, q))
    (L R : List Sy) : RS (Vl q (w.reverse ++ L) R) (Vl q L (w ++ R)) := by
  induction w using List.reverseRecOn generalizing R with
  | nil => exact Relation.ReflTransGen.refl
  | append_singleton w s ih =>
    have hs := h s (by simp)
    have h1 : nx (Vl q ((w ++ [s]).reverse ++ L) R) = some (Vl q (w.reverse ++ L) (s :: R)) := by
      rw [List.reverse_append]
      simp only [nx, Vl, List.reverse_singleton, List.cons_append, List.nil_append, List.headI, hs,
        List.tail]
    refine (one h1).trans ?_
    have h2 := ih (fun s hs => h s (List.mem_append_left _ hs)) (s :: R)
    rwa [List.append_assoc]

/-- `swL` to the left end of the tape. -/
theorem swL0 {q : St} {w : List Sy} (h : ∀ s ∈ w, T q s = some (s, false, q)) (R : List Sy) :
    RS (Vl q w.reverse R) (q, [], .b :: (w ++ R)) := by
  have := swL h [] R
  rwa [List.append_nil] at this

theorem swR' {q : St} {w : List Sy} (h : ∀ s ∈ w, T q s = some (s, true, q) ∧ s ≠ .b)
    (R : List Sy) : RS (q, [], w ++ R) (q, w.reverse, R) := by
  have := swR h [] R
  rwa [List.append_nil] at this

/-- Cells of a program, with erased cells. -/
def pl : Sy → Bool
  | .d | .p _ => true
  | _ => false

/-- Cells that are not blank and have no mark for a round trip. -/
def cl : Sy → Bool
  | .b | .c _ => false
  | _ => true

abbrev Cl (w : List Sy) : Prop := ∀ s ∈ w, cl s = true
abbrev PL (w : List Sy) : Prop := ∀ s ∈ w, pl s = true

theorem pl_cl {s : Sy} (h : pl s = true) : cl s = true := by
  cases s <;> first | rfl | cases h

theorem PL.cl {w : List Sy} (h : PL w) : Cl w := fun s hs => pl_cl (h s hs)

theorem Cl.app {v w : List Sy} (hv : Cl v) (hw : Cl w) : Cl (v ++ w) := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact hv s h
  · exact hw s h

theorem Cl.cons {s : Sy} {w : List Sy} (hs : cl s = true) (hw : Cl w) : Cl (s :: w) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact hs
  · exact hw x h

theorem Cl.nil : Cl [] := by intro s hs; cases hs

theorem Cl.um {w : List Sy} (hw : PL w) (m : Md) : Cl (w.map (um m)) := by
  intro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  have := pl_cl (hw s hs)
  cases m <;> first | exact this | rfl

theorem cl_I {s : Sy} (h : cl s = true) (m : Md) : T (.I m) s = some (s, false, .I m) := by
  cases s <;> first | rfl | cases h
theorem cl_D {s : Sy} (h : cl s = true) (m : Md) : T (.D m) s = some (s, false, .D m) := by
  cases s <;> first | rfl | cases h
theorem cl_B {s : Sy} (h : cl s = true) (m : Md) : T (.B m) s = some (s, true, .B m) ∧ s ≠ .b := by
  cases s <;> first | exact ⟨rfl, by decide⟩ | (rename_i t; cases t <;> exact ⟨rfl, by decide⟩) | cases h
theorem cl_G {s : Sy} (h : cl s = true) (m : Md) : T (.G m) s = some (s, true, .G m) ∧ s ≠ .b := by
  cases s <;> first | exact ⟨rfl, by decide⟩ | (rename_i t; cases t <;> exact ⟨rfl, by decide⟩) | cases h
theorem cl_W {s : Sy} (h : cl s = true) (t : Pl) (i : Cp) :
    T (.W t i) s = some (s, false, .W t i) := by
  cases s <;> first | rfl | cases h
theorem cl_BB {s : Sy} (h : cl s = true) (i : Cp) : T (.BB i) s = some (s, true, .BB i) ∧ s ≠ .b := by
  cases s <;> first | exact ⟨rfl, by decide⟩ | (rename_i t; cases t <;> exact ⟨rfl, by decide⟩) | cases h
theorem cl_HF {s : Sy} (h : cl s = true) : T .HF s = some (s, false, .HF) := by
  cases s <;> first | rfl | cases h
theorem cl_V3 {s : Sy} (h : cl s = true) : T .V3 s = some (s, false, .V3) := by
  cases s <;> first | rfl | cases h
theorem pl_PF {s : Sy} (h : pl s = true) : T .PF s = some (s, false, .PF) := by
  cases s <;> first | rfl | cases h
theorem pl_FX {s : Sy} (h : pl s = true) : T .FX s = some (s, false, .FX) := by
  cases s <;> first | rfl | cases h
theorem pl_U2 {s : Sy} (h : pl s = true) : T .U2 s = some (s, true, .U2) ∧ s ≠ .b := by
  cases s <;> first | exact ⟨rfl, by decide⟩ | (rename_i t; cases t <;> exact ⟨rfl, by decide⟩) | cases h
theorem pl_V2 {s : Sy} (h : pl s = true) : T .V2 s = some (s, true, .V2) ∧ s ≠ .b := by
  cases s <;> first | exact ⟨rfl, by decide⟩ | (rename_i t; cases t <;> exact ⟨rfl, by decide⟩) | cases h
theorem pl_V4 {s : Sy} (h : pl s = true) : T .V4 s = some (s, true, .V4) ∧ s ≠ .b := by
  cases s <;> first | exact ⟨rfl, by decide⟩ | (rename_i t; cases t <;> exact ⟨rfl, by decide⟩) | cases h
theorem cl_U1 {s : Sy} (h : cl s = true) (h' : s ≠ .co) :
    T .U1 s = some (s, true, .U1) ∧ s ≠ .b := by
  cases s <;> first | exact absurd rfl h' | exact ⟨rfl, by decide⟩ | (rename_i t; cases t <;> exact ⟨rfl, by decide⟩) | cases h
theorem cl_V1 {s : Sy} (h : cl s = true) (h' : s ≠ .co) :
    T .V1 s = some (s, true, .V1) ∧ s ≠ .b := by
  cases s <;> first | exact absurd rfl h' | exact ⟨rfl, by decide⟩ | (rename_i t; cases t <;> exact ⟨rfl, by decide⟩) | cases h

/- ### The end of a term -/

/-- Marks of the end of a term. -/
def lf : Pl → Bool
  | .S | .K | .R => true
  | _ => false

theorem find_A (m : Md) {H : List Sy} (hH : Cl H) (R : List Sy) :
    RS (.N m, H.reverse, .p .A :: R) (.N m, (.p .U :: (H ++ [um m (.p .A)])).reverse, R) := by
  refine (one (b := Vl (.I m) H.reverse (.c .A :: R)) rfl).trans ?_
  refine (swL0 (fun s hs => cl_I (hH s hs) m) _).trans ?_
  refine (one (b := (.B m, [Sy.p .U], H ++ .c .A :: R)) rfl).trans ?_
  refine (swR (fun s hs => cl_B (hH s hs) m) _ _).trans ?_
  refine one ?_
  have : (Sy.p .U :: (H ++ [um m (.p .A)])).reverse = um m (.p .A) :: (H.reverse ++ [Sy.p .U]) := by
    simp
  rw [this]
  cases m <;> rfl

theorem find_leaf (m : Md) {H : List Sy} (hH : Cl H) {t : Pl} (ht : lf t = true) (R : List Sy) :
    RS (.N m, (.p .U :: H).reverse, .p t :: R) (.N m, (H ++ [um m (.p t)]).reverse, R) := by
  refine (one (b := Vl (.D m) (.p .U :: H).reverse (.c t :: R)) ?_).trans ?_
  · cases t <;> first | rfl | cases ht
  refine (swL0 (fun s hs => cl_D (Cl.cons (s := .p .U) rfl hH s hs) m) _).trans ?_
  refine (one (b := (.E m, [], .p .U :: (H ++ .c t :: R))) rfl).trans ?_
  refine (one (b := (.B m, [], H ++ .c t :: R)) rfl).trans ?_
  refine (swR' (fun s hs => cl_B (hH s hs) m) _).trans ?_
  refine one ?_
  have : (H ++ [um m (.p t)]).reverse = um m (.p t) :: H.reverse := by simp
  rw [this]
  cases m <;> cases t <;> first | rfl | cases ht

theorem find_last (m : Md) {q : Sy} (hq : q = .P ∨ q = .Q) {H : List Sy} (hH : Cl H) {t : Pl}
    (ht : lf t = true) (R : List Sy) :
    RS (.N m, (q :: H).reverse, .p t :: R) (.G m, (q :: H).reverse, .c t :: R) := by
  have hq' : cl q = true := by rcases hq with rfl | rfl <;> rfl
  refine (one (b := Vl (.D m) (q :: H).reverse (.c t :: R)) ?_).trans ?_
  · cases t <;> first | rfl | cases ht
  refine (swL0 (fun s hs => cl_D (Cl.cons hq' hH s hs) m) _).trans ?_
  refine (one (b := (.E m, [], q :: (H ++ .c t :: R))) rfl).trans ?_
  refine (one (b := (.G m, [q], H ++ .c t :: R)) ?_).trans ?_
  · rcases hq with rfl | rfl <;> rfl
  rw [List.reverse_cons]
  exact swR (fun s hs => cl_G (hH s hs) m) _ _

theorem skip_U (m : Md) (n : ℕ) (H R : List Sy) :
    RS (.N m, H.reverse, List.replicate n (.p .U) ++ R)
      (.N m, (H ++ (List.replicate n (.p .U)).map (um m)).reverse, R) := by
  induction n generalizing H with
  | zero => simp only [List.replicate_zero, List.map_nil, List.append_nil]; exact RS.of_eq rfl
  | succ n ih =>
    have h1 : nx (.N m, H.reverse, List.replicate (n + 1) (.p .U) ++ R) =
        some (.N m, (H ++ [um m (.p .U)]).reverse, List.replicate n (.p .U) ++ R) := by
      rw [List.reverse_append]
      cases m <;> rfl
    refine (one h1).trans ?_
    have h2 := ih (H ++ [um m (.p .U)])
    rwa [List.append_assoc] at h2

theorem skip_d (m : Md) (H R : List Sy) :
    RS (.N m, H.reverse, .d :: R) (.N m, (H ++ [um m .d]).reverse, R) := by
  refine one ?_
  rw [List.reverse_append]
  cases m <;> rfl

/-- `w` is the text of `t`, with erased cells before some tokens. -/
inductive Enc (e : ℕ) : FreeMagma ℕ → List Sy → Prop
  | dot {t w} : Enc e t w → Enc e t (.d :: w)
  | S : Enc e (.of 0) [Sy.p .S]
  | K : Enc e (.of 1) [Sy.p .K]
  | ref (i : ℕ) : Enc e (.of (i + 2)) (List.replicate (min i e) (.p .U) ++ [Sy.p .R])
  | app {f a u v} : Enc e f u → Enc e a v → Enc e (.mul f a) (.p .A :: (u ++ v))

theorem Enc.pl {e t w} (h : Enc e t w) : PL w := by
  induction h with
  | dot _ ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | h
    · rfl
    · exact ih s h
  | S => intro s hs; obtain rfl := List.mem_singleton.mp hs; rfl
  | K => intro s hs; obtain rfl := List.mem_singleton.mp hs; rfl
  | ref i =>
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · obtain rfl := List.eq_of_mem_replicate h; rfl
    · obtain rfl := List.mem_singleton.mp h; rfl
  | app _ _ ih₁ ih₂ =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | h
    · rfl
    · rcases List.mem_append.mp h with h | h
      · exact ih₁ s h
      · exact ih₂ s h

theorem cl_um (m : Md) {s : Sy} (h : pl s = true) : cl (um m s) = true := by
  have := pl_cl h
  cases m <;> first | exact this | rfl

theorem find1 {e t w} (h : Enc e t w) (m : Md) : ∀ {H : List Sy} (_ : Cl H) (R : List Sy),
    RS (.N m, (.p .U :: H).reverse, w ++ R) (.N m, (H ++ w.map (um m)).reverse, R) := by
  induction h with
  | dot _ ih =>
    intro H hH R
    refine (skip_d m (.p .U :: H) _).trans ?_
    have h2 := ih (H := H ++ [um m .d]) (hH.app (Cl.nil.cons (cl_um m rfl))) R
    rwa [List.append_assoc] at h2
  | S => intro H hH R; exact find_leaf m hH rfl R
  | K => intro H hH R; exact find_leaf m hH rfl R
  | ref i =>
    intro H hH R
    rw [List.append_assoc]
    refine (skip_U m _ (.p .U :: H) _).trans ?_
    have hr : PL (List.replicate (min i e) (.p .U)) := by
      intro s hs; obtain rfl := List.eq_of_mem_replicate hs; rfl
    have h2 := find_leaf m (hH.app (Cl.um hr m)) (t := .R) rfl R
    rw [List.append_assoc] at h2
    rw [List.map_append]
    exact h2
  | app _ _ ih₁ ih₂ =>
    intro H hH R
    rename_i f a u v hu hv
    have hU : Cl (.p .U :: H) := hH.cons rfl
    rw [List.cons_append, List.append_assoc]
    refine (find_A m hU _).trans ?_
    have hA : Cl (Sy.p .U :: H ++ [um m (.p .A)]) := hU.app (Cl.nil.cons (cl_um m rfl))
    refine (ih₁ hA _).trans ?_
    have hA' : Cl (H ++ [um m (.p .A)] ++ u.map (um m)) :=
      (hH.app (Cl.nil.cons (cl_um m rfl))).app (Cl.um hu.pl m)
    have h2 := ih₂ hA' R
    have e2 : H ++ (Sy.p .A :: (u ++ v)).map (um m) =
        H ++ [um m (.p .A)] ++ u.map (um m) ++ v.map (um m) := by simp
    rw [e2]
    exact h2

theorem find0 {e t w} (h : Enc e t w) (m : Md) {q : Sy} (hq : q = .P ∨ q = .Q) :
    ∃ w' x, lf x = true ∧ w = w' ++ [Sy.p x] ∧ ∀ {H : List Sy} (_ : Cl H) (R : List Sy),
    RS (.N m, (q :: H).reverse, w ++ R)
      (.G m, (q :: (H ++ w'.map (um m))).reverse, .c x :: R) := by
  have hq' : cl q = true := by rcases hq with rfl | rfl <;> rfl
  induction h with
  | dot _ ih =>
    obtain ⟨w', x, hx, rfl, h⟩ := ih
    refine ⟨.d :: w', x, hx, rfl, ?_⟩
    intro H hH R
    refine (skip_d m (q :: H) _).trans ?_
    have h2 := h (H := H ++ [um m .d]) (hH.app (Cl.nil.cons (cl_um m rfl))) R
    have e2 : H ++ (Sy.d :: w').map (um m) = H ++ [um m .d] ++ w'.map (um m) := by simp
    rw [e2]
    exact h2
  | S =>
    refine ⟨[], .S, rfl, rfl, ?_⟩
    intro H hH R
    rw [List.map_nil, List.append_nil]
    exact find_last m hq hH rfl R
  | K =>
    refine ⟨[], .K, rfl, rfl, ?_⟩
    intro H hH R
    rw [List.map_nil, List.append_nil]
    exact find_last m hq hH rfl R
  | ref i =>
    refine ⟨_, .R, rfl, rfl, ?_⟩
    intro H hH R
    rw [List.append_assoc]
    refine (skip_U m _ (q :: H) _).trans ?_
    have hr : PL (List.replicate (min i e) (.p .U)) := by
      intro s hs; obtain rfl := List.eq_of_mem_replicate hs; rfl
    exact find_last m hq (hH.app (Cl.um hr m)) (t := .R) rfl R
  | app hu hv _ ih₂ =>
    rename_i f a u v _
    obtain ⟨w', x, hx, rfl, h⟩ := ih₂
    refine ⟨.p .A :: (u ++ w'), x, hx, by simp, ?_⟩
    intro H hH R
    have hU : Cl (q :: H) := hH.cons hq'
    rw [List.cons_append, List.append_assoc]
    refine (find_A m hU _).trans ?_
    have hA : Cl (q :: H ++ [um m (.p .A)]) := hU.app (Cl.nil.cons (cl_um m rfl))
    refine (find1 hu m hA _).trans ?_
    have hA' : Cl (H ++ [um m (.p .A)] ++ u.map (um m)) :=
      (hH.app (Cl.nil.cons (cl_um m rfl))).app (Cl.um hu.pl m)
    have h2 := h hA' R
    have e2 : H ++ (Sy.p .A :: (u ++ w')).map (um m) =
        H ++ [um m (.p .A)] ++ u.map (um m) ++ w'.map (um m) := by simp
    rw [e2]
    exact h2

/- ### Copies -/

theorem mid (t t' : Pl) (i : Cp) {X : List Sy} (hX : Cl X) (R : List Sy) :
    RS (Vl (.W t i) X.reverse (.c t' :: R))
      (Vl (.CC i) (.p t :: X).reverse (cb i (.p t') :: R)) := by
  refine (swL0 (fun s hs => cl_W (hX s hs) t i) _).trans ?_
  refine (one (b := (.BB i, [Sy.p t], X ++ .c t' :: R)) rfl).trans ?_
  refine (swR (fun s hs => cl_BB (hX s hs) i) _ _).trans ?_
  rw [List.reverse_cons]
  exact one rfl

def nd : Sy → Bool
  | .d => false
  | _ => true

theorem copy (i : Cp) {w : List Sy} (hw : PL w) : ∀ {X : List Sy} (_ : Cl X) (R : List Sy),
    RS (Vl (.CC i) (X ++ w).reverse R)
      (Vl (.CC i) (w.filter nd ++ X).reverse (w.map (cb i) ++ R)) := by
  induction w with
  | nil => intro X _ R; rw [List.append_nil]; exact Relation.ReflTransGen.refl
  | cons s w ih =>
    intro X hX R
    have hs := hw s List.mem_cons_self
    have hw' : PL w := fun s h => hw s (List.mem_cons_of_mem _ h)
    have h1 := ih hw' (hX.app (Cl.nil.cons (pl_cl hs))) R
    have e1 : X ++ [s] ++ w = X ++ s :: w := by simp
    rw [e1] at h1
    refine h1.trans ?_
    have hY : Cl (w.filter nd ++ X) :=
      Cl.app (fun s h => hw'.cl s (List.mem_of_mem_filter h)) hX
    have e2 : (w.filter nd ++ (X ++ [s])).reverse = s :: (w.filter nd ++ X).reverse := by simp
    rw [e2]
    cases s with
    | d =>
      refine one ?_
      cases i <;> rfl
    | p t =>
      refine (one (b := Vl (.W t i) (w.filter nd ++ X).reverse (.c t :: (w.map (cb i) ++ R)))
        rfl).trans ?_
      exact mid t t i hY _
    | _ => cases hs

theorem Enc.strip {e t w} (h : Enc e t w) : Enc e t (w.filter nd) := by
  induction h with
  | dot _ ih => exact ih
  | S => exact .S
  | K => exact .K
  | ref i =>
    have : (List.replicate (min i e) (Sy.p .U) ++ [Sy.p .R]).filter nd =
        List.replicate (min i e) (Sy.p .U) ++ [Sy.p .R] := by
      rw [List.filter_eq_self]
      intro s hs
      rcases List.mem_append.mp hs with h | h
      · obtain rfl := List.eq_of_mem_replicate h; rfl
      · obtain rfl := List.mem_singleton.mp h; rfl
    rw [this]
    exact .ref i
  | app _ _ ih₁ ih₂ =>
    rename_i f a u v _ _
    have : (Sy.p .A :: (u ++ v)).filter nd = Sy.p .A :: (u.filter nd ++ v.filter nd) := by
      rw [← List.filter_append]; rfl
    rw [this]
    exact .app ih₁ ih₂

theorem Enc.dots {e t w} (h : Enc e t w) {u : List Sy} (hu : ∀ s ∈ u, s = .d) : Enc e t (u ++ w) := by
  induction u with
  | nil => exact h
  | cons s u ih =>
    obtain rfl := hu s List.mem_cons_self
    exact .dot (ih fun s h => hu s (List.mem_cons_of_mem _ h))

/-- The stack. -/
inductive Stk (e : ℕ) : List (FreeMagma ℕ) → List Sy → Prop
  | nil {w} : (∀ s ∈ w, s = .d) → Stk e [] w
  | cons {t c u v} : Enc e t u → Stk e c v → Stk e (t :: c) (u ++ v)

theorem Stk.dots {e c w} (h : Stk e c w) {u : List Sy} (hu : ∀ s ∈ u, s = .d) :
    Stk e c (u ++ w) := by
  cases h with
  | nil h =>
    refine .nil fun s hs => ?_
    rcases List.mem_append.mp hs with h' | h'
    · exact hu s h'
    · exact h s h'
  | cons h h' =>
    rw [← List.append_assoc]
    exact .cons (h.dots hu) h'

theorem Stk.pl {e c w} (h : Stk e c w) : PL w := by
  induction h with
  | nil h => intro s hs; obtain rfl := h s hs; rfl
  | cons h _ ih =>
    intro s hs
    rcases List.mem_append.mp hs with h' | h'
    · exact h.pl s h'
    · exact ih s h'

theorem map_d (w : List Sy) : ∀ s ∈ w.map (um .ky), s = .d := by
  intro s hs; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; rfl

theorem map_c (w : List Sy) : ∀ s ∈ w.map (cb .c2), s = .d := by
  intro s hs; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; rfl

def Halts (X : Con) : Prop := ∃ Y, RS X Y ∧ nx Y = none

theorem Halts.of {X Y : Con} (h : RS X Y) (h' : Halts Y) : Halts X := by
  obtain ⟨Z, h1, h2⟩ := h'
  exact ⟨Z, h.trans h1, h2⟩

theorem lack {w : List Sy} (hw : ∀ s ∈ w, s = .d) (m : Md) (L B : List Sy) :
    Halts (.N m, L, w ++ .co :: B) := by
  refine ⟨_, swR (fun s hs => ?_) _ _, rfl⟩
  obtain rfl := hw s hs
  exact ⟨rfl, by decide⟩

theorem um_id {m : Md} (h : m ≠ .ky) (w : List Sy) : w.map (um m) = w := by
  have : um m = id := by funext s; cases m <;> first | rfl | exact absurd rfl h
  rw [this, List.map_id]

/-- The step for `K x y`. -/
theorem stepK {e x y wx wy} (hx : Enc e x wx) (hy : Enc e y wy) (R : List Sy) :
    ∃ u, (∀ s ∈ u, s = .d) ∧ RP (.F, [], .p .K :: (wx ++ (wy ++ R))) (.F, [], wx ++ (u ++ R)) := by
  obtain ⟨wx', a, ha, rfl, h1⟩ := find0 hx .kx (.inl rfl)
  obtain ⟨wy', b, hb, rfl, h2⟩ := find0 hy .ky (.inl rfl)
  have hx' : PL (wx' ++ [Sy.p a]) := hx.pl
  refine ⟨wy'.map (um .ky) ++ [Sy.d], ?_, ?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact map_d _ s h
    · exact List.mem_singleton.mp h
  refine Relation.TransGen.head' (b := (.N .kx, [.P], (wx' ++ [Sy.p a]) ++ ((wy' ++ [Sy.p b]) ++ R)))
    rfl ?_
  refine (h1 Cl.nil _).trans ?_
  rw [um_id (by decide), List.nil_append]
  refine (one (b := (.N .ky, (.P :: (wx' ++ [Sy.p a])).reverse, (wy' ++ [Sy.p b]) ++ R)) ?_).trans ?_
  · have : (Sy.P :: (wx' ++ [Sy.p a])).reverse = .p a :: (Sy.P :: wx').reverse := by simp
    rw [this]
    cases a <;> first | rfl | cases ha
  refine (h2 hx'.cl _).trans ?_
  refine (one (b := Vl .PF (.P :: (wx' ++ [Sy.p a] ++ wy'.map (um .ky))).reverse (.d :: R)) ?_).trans ?_
  · cases b <;> first | rfl | cases hb
  rw [List.reverse_cons]
  refine (swL (fun s hs => pl_PF ?_) _ _).trans ?_
  · rcases List.mem_append.mp hs with h | h
    · exact hx' s h
    · obtain rfl := map_d _ s h; rfl
  refine one ?_
  have : wx' ++ [Sy.p a] ++ (wy'.map (um .ky) ++ [Sy.d] ++ R) =
    wx' ++ [Sy.p a] ++ wy'.map (um .ky) ++ .d :: R := by simp
  rw [this]
  rfl

def en3 : Pl → Sy
  | .S => .X
  | .K => .Y
  | _ => .Z

/-- The step for `S x y z`. -/
theorem stepS {e x y z wx wy wz} (hx : Enc e x wx) (hy : Enc e y wy) (hz : Enc e z wz)
    (R : List Sy) :
    ∃ u, (∀ s ∈ u, s = .d) ∧ RP (.F, [], .p .S :: (wx ++ (wy ++ (wz ++ R))))
      (.F, [], wx.filter nd ++ (wz.filter nd ++ (.p .A :: (u ++ (wy ++ (wz ++ R)))))) := by
  obtain ⟨wx', a, ha, rfl, h1⟩ := find0 hx .sx (.inr rfl)
  obtain ⟨wy', b, hb, rfl, h2⟩ := find0 hy .sy (.inr rfl)
  obtain ⟨wz', c, hc, rfl, h3⟩ := find0 hz .sz (.inr rfl)
  have px : PL wx' := fun s h => hx.pl s (List.mem_append_left _ h)
  have py : PL wy' := fun s h => hy.pl s (List.mem_append_left _ h)
  have pz : PL wz' := fun s h => hz.pl s (List.mem_append_left _ h)
  have ca : cl (en3 a) = true := by cases a <;> rfl
  have cb' : cl (en3 b) = true := by cases b <;> rfl
  refine ⟨wx'.map (cb .c2) ++ [Sy.d], ?_, ?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact map_c _ s h
    · exact List.mem_singleton.mp h
  refine Relation.TransGen.head'
    (b := (.N .sx, [Sy.Q], (wx' ++ [Sy.p a]) ++ ((wy' ++ [Sy.p b]) ++ ((wz' ++ [Sy.p c]) ++ R)))) rfl ?_
  refine (h1 Cl.nil _).trans ?_
  rw [um_id (by decide), List.nil_append]
  have c1 : Cl (wx' ++ [en3 a]) := px.cl.app (Cl.nil.cons ca)
  refine (one (b := (.N .sy, (.Q :: (wx' ++ [en3 a])).reverse,
    (wy' ++ [Sy.p b]) ++ ((wz' ++ [Sy.p c]) ++ R))) ?_).trans ?_
  · have : (Sy.Q :: (wx' ++ [en3 a])).reverse = en3 a :: (Sy.Q :: wx').reverse := by simp
    rw [this]
    cases a <;> first | rfl | cases ha
  refine (h2 c1 _).trans ?_
  rw [um_id (by decide)]
  have c2 : Cl (wx' ++ [en3 a] ++ wy' ++ [en3 b]) := (c1.app py.cl).app (Cl.nil.cons cb')
  refine (one (b := (.N .sz, (.Q :: (wx' ++ [en3 a] ++ wy' ++ [en3 b])).reverse,
    (wz' ++ [Sy.p c]) ++ R)) ?_).trans ?_
  · have : (Sy.Q :: (wx' ++ [en3 a] ++ wy' ++ [en3 b])).reverse =
        en3 b :: (Sy.Q :: (wx' ++ [en3 a] ++ wy')).reverse := by simp
    rw [this]
    cases b <;> first | rfl | cases hb
  refine (h3 c2 _).trans ?_
  rw [um_id (by decide)]
  have c3 : Cl (Sy.Q :: (wx' ++ [en3 a] ++ wy' ++ [en3 b])) := c2.cons rfl
  -- copy `z`
  refine (one (b := Vl (.W c .c1) (.Q :: (wx' ++ [en3 a] ++ wy' ++ [en3 b] ++ wz')).reverse
    (.c c :: R)) ?_).trans ?_
  · cases c <;> first | rfl | cases hc
  refine (mid c c .c1 ((c2.app pz.cl).cons rfl) R).trans ?_
  have h4 := copy .c1 pz (c3.cons (s := .p c) rfl) (.p c :: R)
  have i1 : wz'.map (cb .c1) = wz' := by
    have : cb .c1 = id := rfl
    rw [this, List.map_id]
  rw [i1] at h4
  refine Relation.ReflTransGen.trans h4 ?_
  -- to the end of `x`
  have e5 : (wz'.filter nd ++ .p c :: .Q :: (wx' ++ [en3 a] ++ wy' ++ [en3 b])).reverse =
      en3 b :: (wy'.reverse ++ (wz'.filter nd ++ .p c :: .Q :: (wx' ++ [en3 a])).reverse) := by
    simp
  rw [e5]
  refine (one (b := Vl .FX (wy'.reverse ++
    (wz'.filter nd ++ .p c :: .Q :: (wx' ++ [en3 a])).reverse) (.p b :: (wz' ++ .p c :: R)))
    ?_).trans ?_
  · cases b <;> first | rfl | cases hb
  refine (swL (fun s hs => pl_FX (py s hs)) _ _).trans ?_
  -- move `x`
  have cX : Cl (wz'.filter nd ++ [Sy.p c, Sy.Q]) :=
    Cl.app (fun s h => pz.cl s (List.mem_of_mem_filter h)) ((Cl.nil.cons rfl).cons rfl)
  have e6 : (wz'.filter nd ++ .p c :: .Q :: (wx' ++ [en3 a])).reverse =
      en3 a :: (wz'.filter nd ++ [Sy.p c, Sy.Q] ++ wx').reverse := by simp
  rw [e6]
  refine (one (b := Vl (.W a .c2) (wz'.filter nd ++ [Sy.p c, Sy.Q] ++ wx').reverse
    (.c a :: (wy' ++ .p b :: (wz' ++ .p c :: R)))) ?_).trans ?_
  · cases a <;> first | rfl | cases ha
  refine (mid a a .c2 (cX.app px.cl) _).trans ?_
  have h7 := copy .c2 px (cX.cons (s := .p a) rfl) (.d :: (wy' ++ .p b :: (wz' ++ .p c :: R)))
  refine Relation.ReflTransGen.trans h7 ?_
  have e8 : (wx'.filter nd ++ .p a :: (wz'.filter nd ++ [Sy.p c, Sy.Q])).reverse =
      .Q :: ((wx' ++ [Sy.p a]).filter nd ++ (wz' ++ [Sy.p c]).filter nd).reverse := by
    have nf : ∀ t, [Sy.p t].filter nd = [Sy.p t] := fun _ => rfl
    simp [List.filter_append, nf]
  rw [e8]
  refine (one (b := Vl .HF ((wx' ++ [Sy.p a]).filter nd ++ (wz' ++ [Sy.p c]).filter nd).reverse
    (.p .A :: (wx'.map (cb .c2) ++ .d :: (wy' ++ .p b :: (wz' ++ .p c :: R))))) rfl).trans ?_
  refine (swL0 (fun s hs => cl_HF ?_) _).trans ?_
  · rcases List.mem_append.mp hs with h | h
    · exact hx.pl.cl s (List.mem_of_mem_filter h)
    · exact hz.pl.cl s (List.mem_of_mem_filter h)
  refine one ?_
  have e9 : (wx' ++ [Sy.p a]).filter nd ++ ((wz' ++ [Sy.p c]).filter nd ++
      (.p .A :: (wx'.map (cb .c2) ++ [Sy.d] ++ (wy' ++ [Sy.p b] ++ (wz' ++ [Sy.p c] ++ R))))) =
      (wx' ++ [Sy.p a]).filter nd ++ (wz' ++ [Sy.p c]).filter nd ++
      .p .A :: (wx'.map (cb .c2) ++ .d :: (wy' ++ .p b :: (wz' ++ .p c :: R))) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [e9]
  rfl

/- ### References -/

def et (e : ℕ) : FreeMagma ℕ → List Sy
  | .of 0 => [Sy.p .S]
  | .of 1 => [Sy.p .K]
  | .of (i + 2) => List.replicate (min i e) (.p .U) ++ [Sy.p .R]
  | .mul f a => .p .A :: (et e f ++ et e a)

theorem et_enc (e : ℕ) (t : FreeMagma ℕ) : Enc e t (et e t) := by
  induction t using FreeMagma.rec with
  | of n =>
    rcases n with _ | _ | i
    · exact .S
    · exact .K
    · exact .ref i
  | mul f a ihf iha => exact .app ihf iha

/-- The text of the definitions. -/
def txt (e : ℕ) (D : List (FreeMagma ℕ)) : List Sy := D.flatMap fun t => et e t ++ [.sc]
def pre (e : ℕ) (D : List (FreeMagma ℕ)) : List Sy := D.flatMap fun t => .sc :: et e t

theorem txt_cons (e t D) : txt e (t :: D) = et e t ++ .sc :: txt e D := by simp [txt]
theorem pre_cons (e t D) : pre e (t :: D) = .sc :: et e t ++ pre e D := by simp [pre]

theorem pre_txt (e : ℕ) (D : List (FreeMagma ℕ)) (R : List Sy) :
    pre e D ++ .sc :: R = .sc :: (txt e D ++ R) := by
  induction D with
  | nil => rfl
  | cons t D ih =>
    rw [pre_cons, txt_cons, List.append_assoc, ih]
    simp

theorem txt_app (e D D') : txt e (D ++ D') = txt e D ++ txt e D' := by simp [txt]

def mc (s : Sy) : Prop := cl s = true ∧ s ≠ .co

theorem pl_mc {s : Sy} (h : pl s = true) : mc s := by
  refine ⟨pl_cl h, ?_⟩
  rintro rfl
  cases h

theorem pre_mc (e D) : ∀ s ∈ pre e D, mc s := by
  intro s hs
  obtain ⟨t, _, h⟩ := List.mem_flatMap.mp hs
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨rfl, by decide⟩
  · exact pl_mc ((et_enc e t).pl s h)

theorem refU (e : ℕ) (t : FreeMagma ℕ) {M : List Sy} (hM : ∀ s ∈ M, mc s) (B : List Sy) :
    RS (.F, [], .p .U :: (M ++ .co :: (et e t ++ .sc :: B)))
      (.F, [], M ++ .sc :: (et e t ++ .co :: B)) := by
  have ht := (et_enc e t).pl
  refine (one (b := (.U1, [], M ++ .co :: (et e t ++ .sc :: B))) rfl).trans ?_
  refine (swR' (fun s hs => cl_U1 (hM s hs).1 (hM s hs).2) _).trans ?_
  refine (one (b := (.U2, .sc :: M.reverse, et e t ++ .sc :: B)) rfl).trans ?_
  refine (swR (fun s hs => pl_U2 (ht s hs)) _ _).trans ?_
  have e1 : (et e t).reverse ++ .sc :: M.reverse = (M ++ .sc :: et e t).reverse := by simp
  rw [e1]
  refine (one (b := Vl .HF (M ++ .sc :: et e t).reverse (.co :: B)) rfl).trans ?_
  refine (swL0 (fun s hs => cl_HF ?_) _).trans ?_
  · rcases List.mem_append.mp hs with h | h
    · exact (hM s h).1
    · exact (ht.cl.cons rfl) s h
  refine one ?_
  have e2 : M ++ .sc :: (et e t ++ .co :: B) = M ++ .sc :: et e t ++ .co :: B := by simp
  rw [e2]
  rfl

theorem walk (e : ℕ) (D1 : List (FreeMagma ℕ)) : ∀ (D2 : List (FreeMagma ℕ)) {M : List Sy}
    (_ : ∀ s ∈ M, mc s),
    RS (.F, [], List.replicate D1.length (.p .U) ++ (M ++ .co :: txt e (D1 ++ D2)))
      (.F, [], M ++ (pre e D1 ++ .co :: txt e D2)) := by
  induction D1 with
  | nil => intro D2 M _; exact Relation.ReflTransGen.refl
  | cons t D1 ih =>
    intro D2 M hM
    have hM' : ∀ s ∈ List.replicate D1.length (.p .U) ++ M, mc s := by
      intro s hs
      rcases List.mem_append.mp hs with h | h
      · obtain rfl := List.eq_of_mem_replicate h; exact ⟨rfl, by decide⟩
      · exact hM s h
    have h1 := refU e t hM' (txt e (D1 ++ D2))
    have e1 : List.replicate (t :: D1).length (Sy.p .U) ++ (M ++ .co :: txt e (t :: D1 ++ D2)) =
        .p .U :: (List.replicate D1.length (.p .U) ++ M ++ .co ::
          (et e t ++ .sc :: txt e (D1 ++ D2))) := by
      rw [List.cons_append, txt_cons, List.length_cons, List.replicate_succ]
      simp only [List.append_assoc, List.cons_append]
    rw [e1]
    refine h1.trans ?_
    have hM2 : ∀ s ∈ M ++ .sc :: et e t, mc s := by
      intro s hs
      rcases List.mem_append.mp hs with h | h
      · exact hM s h
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨rfl, by decide⟩
        · exact pl_mc ((et_enc e t).pl s h)
    have h2 := ih D2 hM2
    have e2 : List.replicate D1.length (Sy.p .U) ++ M ++ .sc :: (et e t ++ .co :: txt e (D1 ++ D2)) =
        List.replicate D1.length (.p .U) ++ (M ++ .sc :: et e t ++ .co :: txt e (D1 ++ D2)) := by
      simp only [List.append_assoc, List.cons_append]
    have e3 : M ++ (pre e (t :: D1) ++ .co :: txt e D2) =
        M ++ .sc :: et e t ++ (pre e D1 ++ .co :: txt e D2) := by
      rw [pre_cons]
      simp only [List.append_assoc, List.cons_append]
    rw [e2, e3]
    exact h2

theorem refR (e : ℕ) (t : FreeMagma ℕ) (D1 D2 : List (FreeMagma ℕ)) {w : List Sy} (hw : PL w) :
    ∃ w', Enc e t w' ∧ RP (.F, [], .p .R :: (w ++ (pre e D1 ++ .co :: txt e (t :: D2))))
      (.F, [], w' ++ (.d :: w ++ .co :: txt e (D1 ++ t :: D2))) := by
  have ht := (et_enc e t).pl
  refine ⟨(et e t).filter nd, (et_enc e t).strip, ?_⟩
  have hM : ∀ s ∈ w ++ pre e D1, mc s := by
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact pl_mc (hw s h)
    · exact pre_mc e D1 s h
  have hM' : Cl (w ++ pre e D1) := fun s hs => (hM s hs).1
  refine Relation.TransGen.head' (b := (.V1, [Sy.d], w ++ (pre e D1 ++ .co :: txt e (t :: D2)))) rfl ?_
  rw [← List.append_assoc]
  refine (swR (fun s hs => cl_V1 (hM s hs).1 (hM s hs).2) _ _).trans ?_
  rw [txt_cons]
  refine (one (b := (.V2, .co :: ((w ++ pre e D1).reverse ++ [Sy.d]), et e t ++ .sc :: txt e D2))
    rfl).trans ?_
  refine (swR (fun s hs => pl_V2 (ht s hs)) _ _).trans ?_
  have hX : Cl (.d :: (w ++ pre e D1) ++ [Sy.co]) := (hM'.cons rfl).app (Cl.nil.cons rfl)
  have e1 : (et e t).reverse ++ .co :: ((w ++ pre e D1).reverse ++ [Sy.d]) =
      (.d :: (w ++ pre e D1) ++ [Sy.co] ++ et e t).reverse := by simp
  rw [e1]
  refine (one (b := Vl (.CC .c3) (.d :: (w ++ pre e D1) ++ [Sy.co] ++ et e t).reverse
    (.sc :: txt e D2)) rfl).trans ?_
  refine (copy .c3 ht hX _).trans ?_
  have i1 : (et e t).map (cb .c3) = et e t := by
    have : cb .c3 = id := rfl
    rw [this, List.map_id]
  rw [i1]
  have e2 : ((et e t).filter nd ++ (.d :: (w ++ pre e D1) ++ [Sy.co])).reverse =
      .co :: ((et e t).filter nd ++ .d :: (w ++ pre e D1)).reverse := by simp
  rw [e2]
  have hf : PL ((et e t).filter nd) := fun s h => ht s (List.mem_of_mem_filter h)
  refine (one (b := Vl .V3 ((et e t).filter nd ++ .d :: (w ++ pre e D1)).reverse
    (.sc :: (et e t ++ .sc :: txt e D2))) rfl).trans ?_
  refine (swL0 (fun s hs => cl_V3 ((hf.cl.app (hM'.cons rfl)) s hs)) _).trans ?_
  have e3 : (et e t).filter nd ++ .d :: (w ++ pre e D1) ++ .sc :: (et e t ++ .sc :: txt e D2) =
      ((et e t).filter nd ++ .d :: w) ++ .sc :: txt e (D1 ++ t :: D2) := by
    rw [txt_app, txt_cons, ← pre_txt]
    simp only [List.append_assoc, List.cons_append]
  rw [e3]
  have hg : PL ((et e t).filter nd ++ .d :: w) := by
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact hf s h
    · rcases List.mem_cons.mp h with rfl | h
      · rfl
      · exact hw s h
  refine (one (b := (.V4, [], ((et e t).filter nd ++ .d :: w) ++ .sc :: txt e (D1 ++ t :: D2)))
    rfl).trans ?_
  refine (swR' (fun s hs => pl_V4 (hg s hs)) _).trans ?_
  refine (one (b := Vl .HF ((et e t).filter nd ++ .d :: w).reverse (.co :: txt e (D1 ++ t :: D2)))
    rfl).trans ?_
  refine (swL0 (fun s hs => cl_HF (hg.cl s hs)) _).trans ?_
  refine one ?_
  have e4 : (et e t).filter nd ++ (Sy.d :: w ++ Sy.co :: txt e (D1 ++ t :: D2)) =
      (et e t).filter nd ++ Sy.d :: w ++ Sy.co :: txt e (D1 ++ t :: D2) := by simp
  rw [e4]
  rfl

theorem refH (e : ℕ) (D1 : List (FreeMagma ℕ)) {w : List Sy} (hw : PL w) :
    Halts (.F, [], .p .R :: (w ++ (pre e D1 ++ .co :: txt e []))) := by
  have hM : ∀ s ∈ w ++ pre e D1, mc s := by
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact pl_mc (hw s h)
    · exact pre_mc e D1 s h
  refine Halts.of (one (b := (.V1, [Sy.d], w ++ (pre e D1 ++ .co :: txt e []))) rfl) ?_
  rw [← List.append_assoc]
  refine Halts.of (swR (fun s hs => cl_V1 (hM s hs).1 (hM s hs).2) _ _) ?_
  exact Halts.of (one (b := (.V2, .co :: ((w ++ pre e D1).reverse ++ [Sy.d]), [])) rfl)
    ⟨_, Relation.ReflTransGen.refl, rfl⟩

/- ### One step of the program -/

def stp (D : List (FreeMagma ℕ)) (c : List (FreeMagma ℕ)) : Option (List (FreeMagma ℕ)) :=
  match c with
  | .mul f a :: r => some (f :: a :: r)
  | .of 0 :: x :: y :: z :: r => some (x :: z :: .mul y z :: r)
  | .of 1 :: x :: _ :: r => some (x :: r)
  | .of (i + 2) :: r => (D[i]?).map (· :: r)
  | _ => none

def tp (D : List (FreeMagma ℕ)) (w : List Sy) : Con := (.F, [], w ++ .co :: txt D.length D)

def Good (D : List (FreeMagma ℕ)) (X : Con) : Option (List (FreeMagma ℕ)) → Prop
  | some c => ∃ w, Stk D.length c w ∧ RP X (tp D w)
  | none => Halts X

theorem sim1 (D : List (FreeMagma ℕ)) {t w} (h : Enc D.length t w) :
    ∀ {r wr}, Stk D.length r wr → Good D (tp D (w ++ wr)) (stp D (t :: r)) := by
  induction h with
  | dot _ ih =>
    intro r wr hr
    rename_i t w _
    have h1 : RS (tp D (.d :: w ++ wr)) (tp D (w ++ wr)) := one rfl
    have h2 := ih hr
    rcases hs : stp D (t :: r) with _ | c
    · rw [hs] at h2; exact Halts.of h1 h2
    · rw [hs] at h2
      obtain ⟨w', hw, h3⟩ := h2
      exact ⟨w', hw, Relation.TransGen.trans_right h1 h3⟩
  | S =>
    intro r wr hr
    have h0 : ∀ v, RS (tp D ([Sy.p .S] ++ v)) (.N .sx, [Sy.Q], v ++ .co :: txt D.length D) :=
      fun v => one rfl
    cases hr with
    | nil hr => exact Halts.of (h0 _) (lack hr _ _ _)
    | cons hx hr =>
      rename_i x r wx wr
      cases hr with
      | nil hr =>
        obtain ⟨wx', a, ha, rfl, h1⟩ := find0 hx .sx (.inr rfl)
        refine Halts.of (h0 _) ?_
        rw [List.append_assoc]
        refine Halts.of (h1 Cl.nil _) ?_
        refine Halts.of (Y := (.N .sy, en3 a :: (Sy.Q :: ([] ++ wx'.map (um .sx))).reverse,
          wr ++ .co :: txt D.length D)) (one ?_) (lack hr _ _ _)
        cases a <;> first | rfl | cases ha
      | cons hy hr =>
        rename_i y r wy wr
        cases hr with
        | nil hr =>
          obtain ⟨wx', a, ha, rfl, h1⟩ := find0 hx .sx (.inr rfl)
          obtain ⟨wy', b, hb, rfl, h2⟩ := find0 hy .sy (.inr rfl)
          have ca : cl (en3 a) = true := by cases a <;> rfl
          have px : PL wx' := fun s h => hx.pl s (List.mem_append_left _ h)
          refine Halts.of (h0 _) ?_
          rw [List.append_assoc, List.append_assoc (wy' ++ [Sy.p b])]
          refine Halts.of (h1 Cl.nil _) ?_
          rw [um_id (by decide), List.nil_append]
          refine Halts.of (Y := (.N .sy, (.Q :: (wx' ++ [en3 a])).reverse,
            (wy' ++ [Sy.p b]) ++ (wr ++ .co :: txt D.length D))) (one ?_)
            (Halts.of (h2 (px.cl.app (Cl.nil.cons ca)) _) ?_)
          · have : (Sy.Q :: (wx' ++ [en3 a])).reverse = en3 a :: (Sy.Q :: wx').reverse := by simp
            rw [this]
            cases a <;> first | rfl | cases ha
          refine Halts.of (Y := (.N .sz, en3 b :: (Sy.Q :: (wx' ++ [en3 a] ++
            wy'.map (um .sy))).reverse, wr ++ .co :: txt D.length D)) (one ?_) (lack hr _ _ _)
          cases b <;> first | rfl | cases hb
        | cons hz hr =>
          rename_i z r wz wr
          obtain ⟨u, hu, h⟩ := stepS hx hy hz (wr ++ .co :: txt D.length D)
          refine ⟨wx.filter nd ++ (wz.filter nd ++ (.p .A :: (u ++ wy ++ wz) ++ wr)),
            .cons hx.strip (.cons hz.strip (.cons (.app (hy.dots hu) hz) hr)), ?_⟩
          have e1 : tp D ([Sy.p .S] ++ (wx ++ (wy ++ (wz ++ wr)))) =
              (.F, [], .p .S :: (wx ++ (wy ++ (wz ++ (wr ++ .co :: txt D.length D))))) := by
            simp [tp]
          have e2 : tp D (wx.filter nd ++ (wz.filter nd ++ (.p .A :: (u ++ wy ++ wz) ++ wr))) =
              (.F, [], wx.filter nd ++ (wz.filter nd ++ (.p .A :: (u ++ (wy ++ (wz ++
                (wr ++ .co :: txt D.length D))))))) := by
            simp [tp]
          rw [e1, e2]
          exact h
  | K =>
    intro r wr hr
    have h0 : ∀ v, RS (tp D ([Sy.p .K] ++ v)) (.N .kx, [.P], v ++ .co :: txt D.length D) :=
      fun v => one rfl
    cases hr with
    | nil hr => exact Halts.of (h0 _) (lack hr _ _ _)
    | cons hx hr =>
      rename_i x r wx wr
      cases hr with
      | nil hr =>
        obtain ⟨wx', a, ha, rfl, h1⟩ := find0 hx .kx (.inl rfl)
        refine Halts.of (h0 _) ?_
        rw [List.append_assoc]
        refine Halts.of (h1 Cl.nil _) ?_
        refine Halts.of (Y := (.N .ky, .p a :: (Sy.P :: ([] ++ wx'.map (um .kx))).reverse,
          wr ++ .co :: txt D.length D)) (one ?_) (lack hr _ _ _)
        cases a <;> first | rfl | cases ha
      | cons hy hr =>
        rename_i y r wy wr
        obtain ⟨u, hu, h⟩ := stepK hx hy (wr ++ .co :: txt D.length D)
        refine ⟨wx ++ (u ++ wr), .cons hx (hr.dots hu), ?_⟩
        have e1 : tp D ([Sy.p .K] ++ (wx ++ (wy ++ wr))) =
            (.F, [], .p .K :: (wx ++ (wy ++ (wr ++ .co :: txt D.length D)))) := by simp [tp]
        have e2 : tp D (wx ++ (u ++ wr)) =
            (.F, [], wx ++ (u ++ (wr ++ .co :: txt D.length D))) := by simp [tp]
        rw [e1, e2]
        exact h
  | ref i =>
    intro r wr hr
    have hM : ∀ s ∈ Sy.p .R :: wr, mc s := by
      intro s hs
      rcases List.mem_cons.mp hs with rfl | h
      · exact ⟨rfl, by decide⟩
      · exact pl_mc (hr.pl s h)
    have hl : (D.take i).length = min i D.length := List.length_take
    have hw := walk D.length (D.take i) (D.drop i) hM
    rw [hl, List.take_append_drop] at hw
    have e1 : tp D (List.replicate (min i D.length) (.p .U) ++ [Sy.p .R] ++ wr) =
        (.F, [], List.replicate (min i D.length) (.p .U) ++
          (.p .R :: wr ++ .co :: txt D.length D)) := by simp [tp]
    rw [e1]
    change Good D _ ((D[i]?).map (· :: r))
    rcases hD : D[i]? with _ | t
    · have hd : D.drop i = [] := List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp hD)
      rw [hd] at hw
      exact Halts.of hw (refH _ _ hr.pl)
    · obtain ⟨hi, ht⟩ := List.getElem?_eq_some_iff.mp hD
      have hd : D.drop i = t :: D.drop (i + 1) := by rw [List.drop_eq_getElem_cons hi, ht]
      rw [hd] at hw
      obtain ⟨w', hw', h⟩ := refR D.length t (D.take i) (D.drop (i + 1)) hr.pl
      rw [← hd, List.take_append_drop, hd] at h
      refine ⟨w' ++ (.d :: wr), .cons hw' (hr.dots (u := [Sy.d]) (by simp)), ?_⟩
      have e2 : tp D (w' ++ (.d :: wr)) = (.F, [], w' ++ (.d :: wr ++ .co :: txt D.length D)) := by
        simp [tp]
      rw [e2]
      exact Relation.TransGen.trans_right hw h
  | app hu hv _ _ =>
    intro r wr hr
    rename_i f a u v _ _
    refine ⟨u ++ (v ++ wr), .cons hu (.cons hv hr), ?_⟩
    have e2 : tp D (u ++ (v ++ wr)) = tp D (u ++ v ++ wr) := by rw [List.append_assoc]
    rw [e2]
    exact Relation.TransGen.single rfl

theorem sim (D : List (FreeMagma ℕ)) {c w} (h : Stk D.length c w) : Good D (tp D w) (stp D c) := by
  cases h with
  | nil h =>
    have : ∀ w : List Sy, (∀ s ∈ w, s = .d) → Halts (tp D w) := by
      intro w
      induction w with
      | nil => intro _; exact ⟨_, Relation.ReflTransGen.refl, rfl⟩
      | cons s w ih =>
        intro h
        obtain rfl := h s List.mem_cons_self
        exact Halts.of (one rfl) (ih fun s hs => h s (List.mem_cons_of_mem _ hs))
    exact this w h
  | cons h h' => exact sim1 D h h'

/- ### The end of the proof -/

theorem ms_add (X : Cfg (Fin 2) (Fin 960)) {Y} {m : ℕ} (h : Mg.multiStep X m = some Y) (n : ℕ) :
    Mg.multiStep X (n + m) = Mg.multiStep Y n := by
  change (Option.bind · Mg.step)^[n + m] (some X) = (Option.bind · Mg.step)^[n] (some Y)
  rw [Function.iterate_add_apply]
  exact congrArg _ h

theorem run_S {X Y : Con} (h : RS X Y) : ∃ n, Mg.multiStep (CC' X) n = some (CC' Y) := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ h ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨n, _, hn⟩ := lift_some h
    exact ⟨n + m, by rw [ms_add _ hm, hn]⟩

theorem run_P {X Y : Con} (h : RP X Y) : ∃ n, 0 < n ∧ Mg.multiStep (CC' X) n = some (CC' Y) := by
  obtain ⟨Z, h1, h2⟩ := Relation.TransGen.tail'_iff.mp h
  obtain ⟨m, hm⟩ := run_S h1
  obtain ⟨n, h0, hn⟩ := lift_some h2
  exact ⟨n + m, by omega, by rw [ms_add _ hm, hn]⟩

theorem run_H {X : Con} (h : Halts X) : ∃ n, Mg.multiStep (CC' X) n = none := by
  obtain ⟨Y, h1, h2⟩ := h
  obtain ⟨m, hm⟩ := run_S h1
  obtain ⟨n, hn⟩ := lift_none h2
  exact ⟨n + m, by rw [ms_add _ hm, hn]⟩

theorem track (D : List (FreeMagma ℕ)) {c0 w0} (h0 : Stk D.length c0 w0) (k : ℕ) :
    ∀ c, (Option.bind · (stp D))^[k] (some c0) = some c →
      ∃ w t, k ≤ t ∧ Stk D.length c w ∧ Mg.multiStep (CC' (tp D w0)) t = some (CC' (tp D w)) := by
  induction k with
  | zero =>
    intro c h
    obtain rfl := Option.some.inj h
    exact ⟨w0, 0, le_rfl, h0, rfl⟩
  | succ k ih =>
    intro c h
    rw [Function.iterate_succ_apply'] at h
    rcases hk : (Option.bind · (stp D))^[k] (some c0) with _ | c1
    · rw [hk] at h; cases h
    · rw [hk] at h
      have h' : stp D c1 = some c := h
      obtain ⟨w, t, ht, hw, hr⟩ := ih c1 hk
      have hs := sim D hw
      rw [h'] at hs
      obtain ⟨w', hw', hp⟩ := hs
      obtain ⟨n, hn0, hn⟩ := run_P hp
      exact ⟨w', n + t, by omega, hw', by rw [ms_add _ hr, hn]⟩

theorem total (D : List (FreeMagma ℕ)) {c0 w0} (h0 : Stk D.length c0 w0) :
    ((∃ n, (Option.bind · (stp D))^[n + 1] (some c0) = none) →
      ∃ n, Mg.HaltsAfter (CC' (tp D w0)) n) ∧
    ∀ n, Mg.HaltsAfter (CC' (tp D w0)) n → (Option.bind · (stp D))^[n + 1] (some c0) = none := by
  constructor
  · rintro ⟨n, hn⟩
    have hex : ∃ n, (Option.bind · (stp D))^[n] (some c0) = none := ⟨_, hn⟩
    classical
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
      rcases hm : Nat.find hex with _ | m
      · have := Nat.find_spec hex
        rw [hm] at this
        cases this
      · exact ⟨m, rfl⟩
    have h1 := Nat.find_spec hex
    have h2 : ¬ (Option.bind · (stp D))^[m] (some c0) = none := Nat.find_min hex (by omega)
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h2
    rw [hm, Function.iterate_succ_apply', hc] at h1
    have h' : stp D c = none := h1
    obtain ⟨w, t, _, hw, hr⟩ := track D h0 m c hc
    have hs := sim D hw
    rw [h'] at hs
    obtain ⟨k, hk⟩ := run_H hs
    exact ⟨k + t, Machine.multiStep_eq_none_mono (by rw [ms_add _ hr, hk]) (Nat.le_succ (k + t))⟩
  · intro n hn
    by_contra h
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨w, t, ht, _, hr⟩ := track D h0 _ c hc
    have : Mg.multiStep (CC' (tp D w0)) t = none := Machine.multiStep_eq_none_mono hn ht
    rw [hr] at this
    cases this

theorem fl_app (a b : List Sy) : fl (a ++ b) = fl a ++ fl b := by simp [fl]

theorem fl_et (e : ℕ) (t : FreeMagma ℕ) : fl (et e t) =
    FreeMagma.rec (motive := fun _ => List (Fin 2))
      (fun n => match n with
        | 0 => [0, 0, 0, 1, 0]
        | 1 => [0, 0, 0, 1, 1]
        | i + 2 => (List.replicate (min i e) [0, 0, 0, 0, 1]).flatten ++ [0, 1, 0, 0, 0])
      (fun _ _ (x y : List (Fin 2)) => ([0, 1, 0, 0, 1] : List (Fin 2)) ++ x ++ y) t := by
  induction t using FreeMagma.rec with
  | of n =>
    rcases n with _ | _ | i
    · rfl
    · rfl
    · change fl (List.replicate (min i e) (.p .U) ++ [Sy.p .R]) = _
      rw [fl_app]
      have : fl (List.replicate (min i e) (.p .U)) =
          (List.replicate (min i e) [0, 0, 0, 0, 1]).flatten := by
        rw [fl, List.flatMap_def, List.map_replicate]; rfl
      rw [this]
      rfl
  | mul f a ihf iha =>
    change fl (.p .A :: (et e f ++ et e a)) = _
    rw [fl_cons, fl_app, ihf, iha, ← List.append_assoc]
    rfl

theorem init_eq (D : List (FreeMagma ℕ)) (w : List (Fin 2))
    (h : w = fl (.p .R :: .co :: txt D.length D)) :
    (Machine.init w : Cfg (Fin 2) (Fin 960)) = CC' (tp D [Sy.p .R]) := by
  subst h
  rfl


end OMA.P_Constant14_c14_le_7910_R1_H2_R2_H2_R1_H1_R1_H2

open OMA.P_Constant14_c14_le_7910_R1_H2_R2_H2_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Constant14_c14_le_7910_R1_H2_R2_H2_R1_H1_R1.H2 := by
  refine ⟨Mg, fun D _ => ?_⟩
  have h0 : Stk D.length [.of 2] [.p .R] :=
    .cons (u := [.p .R]) (v := []) (by simpa using Enc.ref (e := D.length) 0)
      (.nil (by intro s hs; cases hs))
  have h := total D h0
  rw [← init_eq D _ rfl] at h
  have e : fl (.p .R :: .co :: txt D.length D) = ([0, 1, 0, 0, 0] : List (Fin 2)) ++ [1, 1, 1, 1, 0] ++
      D.flatMap fun t => fl (et D.length t) ++ ([0, 1, 1, 1, 0] : List (Fin 2)) := by
    rw [fl_cons, fl_cons, ← List.append_assoc]
    refine congrArg _ ?_
    unfold txt fl
    rw [List.flatMap_assoc]
    refine congrArg (fun g => List.flatMap g D) (funext fun t => ?_)
    rw [List.flatMap_append]
    rfl
  rw [e] at h
  simp only [fl_et] at h
  exact h
