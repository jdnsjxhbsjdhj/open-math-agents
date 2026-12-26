import OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R1

-- Credit: @bigdegenenergy

/-! The K230 machine and the proof-calculus requirements for the ZF reduction. -/

namespace OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver

-- Glazer's table at a8312f0ca703bc81baac16695a437a7d3788f690.
-- The ten-bit words are in state order with the zero symbol first.
-- The source tape is indexed relative to its head.
-- Port the external halting implication of Correct230.v to FFL ZF.
def H1 : Prop :=
  let table : Fin 230 → Fin 2 → Fin 231 × Fin 2 × Dir := fun q b =>
    let w := ((0xe4f31e3f4de2f7de1f81c1e1d9fe6ddef51ddf6ddce75c8f21daf59d9f5da7f61b2e759ee4dd5d6993ef9bde99d2f3dd1eb9d0e15c7ed9cef35c7ee986d8dcbdcdcae1197f2596e55a7e75a6ed171b1a82db57ad35c5f1189845c4f0dc2eb1b6e99bdc319ca55bea0cb7ee956e4db8d695aebd62e593dd31b0d8d99ee180f09bdef5bce99afef13dd3077e5db6e65b9ee195edd9dea594d8db5ec5b4eb1b3c4d13e9962d351ce491b01d204c563d8d76e99b0ec556d69b0eadafd55abe79ac959abe6da8d695ad69a6c319ae21a6d895ad894ee9530461a4e8da2c4510285304c5102818289d46c7975c3164efdb7ed9bbd31a3a4d92e4514a418fe398dc558ac39102318bcf98acf949c9d012243fc7d0a0b565e61ade6dadee9c0eb183d156be09610a081d7180da108dfd2acf9280557ec557dce93bd217cded341e979de1aae6574e653dcf572c4d619c670dbd6ec6d005096ddb16bda151d496ada551da167cb566c5563d6941c4d60d7d2a175214c539d702a16d3ed495ad6558d5d56d5554d2d40c0353d49518e150c554fca51fd38e6d35e5d3136b1b0cdc940d29374c549870194c53ccdd48cf947d19100f53342c37c59368a045d111b10d33c410292c4048c30c65100fd3ecf5374613bce939ce11003519461368102442c35c3534c4524ccd0188f028c821c8120cc12fc552ecb52ccad2aca52809d26c9519c910048c0288816c853c4611fc791dc711b06920461010060285c1642c1f96c14c4d12c680a4400283c0dc390cc2d0a419028240401b028140280c0280400d7b : ℕ) >>> (10 * (2 * q.val + b.val))) % 1024
    (Fin.ofNat 231 (w / 4), Fin.ofNat 2 (w / 2), if w % 2 = 0 then .left else .right)
  let step : (Fin 231 × (ℤ → Fin 2)) → Option (Fin 231 × (ℤ → Fin 2)) := fun c =>
    if h : c.1.val < 230 then
      let (target, written, dir) := table ⟨c.1.val, h⟩ (c.2 0)
      let offset : ℤ := match dir with | .left => -1 | .right => 1
      some (target, fun i => Function.update c.2 0 written (i + offset))
    else none
  (∃ k : ℕ, (fun c => Option.bind c step)^[k + 1] (some (0, fun _ => 0)) = none) →
    Entailment.Provable 𝗭𝗙 ⊥

-- Internal unrefutability of the exact halting sentence in a consistent ZF.
def H2 : Prop :=
  let table : Fin 230 → Fin 2 → Fin 231 × Fin 2 × Dir := fun q b =>
    let w := ((0xe4f31e3f4de2f7de1f81c1e1d9fe6ddef51ddf6ddce75c8f21daf59d9f5da7f61b2e759ee4dd5d6993ef9bde99d2f3dd1eb9d0e15c7ed9cef35c7ee986d8dcbdcdcae1197f2596e55a7e75a6ed171b1a82db57ad35c5f1189845c4f0dc2eb1b6e99bdc319ca55bea0cb7ee956e4db8d695aebd62e593dd31b0d8d99ee180f09bdef5bce99afef13dd3077e5db6e65b9ee195edd9dea594d8db5ec5b4eb1b3c4d13e9962d351ce491b01d204c563d8d76e99b0ec556d69b0eadafd55abe79ac959abe6da8d695ad69a6c319ae21a6d895ad894ee9530461a4e8da2c4510285304c5102818289d46c7975c3164efdb7ed9bbd31a3a4d92e4514a418fe398dc558ac39102318bcf98acf949c9d012243fc7d0a0b565e61ade6dadee9c0eb183d156be09610a081d7180da108dfd2acf9280557ec557dce93bd217cded341e979de1aae6574e653dcf572c4d619c670dbd6ec6d005096ddb16bda151d496ada551da167cb566c5563d6941c4d60d7d2a175214c539d702a16d3ed495ad6558d5d56d5554d2d40c0353d49518e150c554fca51fd38e6d35e5d3136b1b0cdc940d29374c549870194c53ccdd48cf947d19100f53342c37c59368a045d111b10d33c410292c4048c30c65100fd3ecf5374613bce939ce11003519461368102442c35c3534c4524ccd0188f028c821c8120cc12fc552ecb52ccad2aca52809d26c9519c910048c0288816c853c4611fc791dc711b06920461010060285c1642c1f96c14c4d12c680a4400283c0dc390cc2d0a419028240401b028140280c0280400d7b : ℕ) >>> (10 * (2 * q.val + b.val))) % 1024
    (Fin.ofNat 231 (w / 4), Fin.ofNat 2 (w / 2), if w % 2 = 0 then .left else .right)
  let M : Machine (Fin 2) (Fin 230) := fun q b =>
    let (target, written, dir) := table q b
    some ((if h : target.val < 230 then some ⟨target.val, h⟩ else none), .write written dir)
  (𝗭𝗙 ⊬ ⊥) → (𝗭𝗙 ⊬ ∼Constant14.halts M)

-- The derivability requirements only ask for a function on sentences.
-- This implication is purely about the proof calculus and takes no machine as input.
def H3 : Prop :=
  ∀ (T : SetTheory) (A : SetTheorySentence), ((T ⊬ ⊥) → (T ⊬ ∼A)) →
    ∃ P : SetTheorySentence → SetTheorySentence,
      (∀ φ, Entailment.Provable T φ → Entailment.Provable T (P φ)) ∧
      (∀ φ ψ, Entailment.Provable T (P (φ 🡒 ψ) 🡒 (P φ 🡒 P ψ))) ∧
      (∀ φ, Entailment.Provable T (P φ 🡒 P (P φ))) ∧
      (∃ G, Entailment.Provable T (G 🡘 ∼P G)) ∧
      Entailment.Provable T (∼A 🡒 ∼P ⊥)

-- Relate execution on the native tape and on a tape indexed relative to its head.
def H4 : Prop :=
  ∀ table : Fin 230 → Fin 2 → Fin 231 × Fin 2 × Dir,
    let M : Machine (Fin 2) (Fin 230) := fun q b =>
      let (target, written, dir) := table q b
      some ((if h : target.val < 230 then some ⟨target.val, h⟩ else none), .write written dir)
    let step : (Fin 231 × (ℤ → Fin 2)) → Option (Fin 231 × (ℤ → Fin 2)) := fun c =>
      if h : c.1.val < 230 then
        let (target, written, dir) := table ⟨c.1.val, h⟩ (c.2 0)
        let offset : ℤ := match dir with | .left => -1 | .right => 1
        some (target, fun i => Function.update c.2 0 written (i + offset))
      else none
    M.IsHalting ↔ ∃ k : ℕ, (fun c => Option.bind c step)^[k + 1] (some (0, fun _ => 0)) = none

theorem main : H1 → H2 → H3 → H4 → OMA.R_Constant14_c14_upper_bound_R1_H2_R1.H2 := by
  intro hRun hUnrefuted hLogic hTrace
  let table : Fin 230 → Fin 2 → Fin 231 × Fin 2 × Dir := fun q b =>
    let w := ((0xe4f31e3f4de2f7de1f81c1e1d9fe6ddef51ddf6ddce75c8f21daf59d9f5da7f61b2e759ee4dd5d6993ef9bde99d2f3dd1eb9d0e15c7ed9cef35c7ee986d8dcbdcdcae1197f2596e55a7e75a6ed171b1a82db57ad35c5f1189845c4f0dc2eb1b6e99bdc319ca55bea0cb7ee956e4db8d695aebd62e593dd31b0d8d99ee180f09bdef5bce99afef13dd3077e5db6e65b9ee195edd9dea594d8db5ec5b4eb1b3c4d13e9962d351ce491b01d204c563d8d76e99b0ec556d69b0eadafd55abe79ac959abe6da8d695ad69a6c319ae21a6d895ad894ee9530461a4e8da2c4510285304c5102818289d46c7975c3164efdb7ed9bbd31a3a4d92e4514a418fe398dc558ac39102318bcf98acf949c9d012243fc7d0a0b565e61ade6dadee9c0eb183d156be09610a081d7180da108dfd2acf9280557ec557dce93bd217cded341e979de1aae6574e653dcf572c4d619c670dbd6ec6d005096ddb16bda151d496ada551da167cb566c5563d6941c4d60d7d2a175214c539d702a16d3ed495ad6558d5d56d5554d2d40c0353d49518e150c554fca51fd38e6d35e5d3136b1b0cdc940d29374c549870194c53ccdd48cf947d19100f53342c37c59368a045d111b10d33c410292c4048c30c65100fd3ecf5374613bce939ce11003519461368102442c35c3534c4524ccd0188f028c821c8120cc12fc552ecb52ccad2aca52809d26c9519c910048c0288816c853c4611fc791dc711b06920461010060285c1642c1f96c14c4d12c680a4400283c0dc390cc2d0a419028240401b028140280c0280400d7b : ℕ) >>> (10 * (2 * q.val + b.val))) % 1024
    (Fin.ofNat 231 (w / 4), Fin.ofNat 2 (w / 2), if w % 2 = 0 then .left else .right)
  let M : Machine (Fin 2) (Fin 230) := fun q b =>
    let (target, written, dir) := table q b
    some ((if h : target.val < 230 then some ⟨target.val, h⟩ else none), .write written dir)
  obtain ⟨P, hD1, hD2, hD3, hFixed, hReflect⟩ :=
    hLogic 𝗭𝗙 (Constant14.halts M) hUnrefuted
  exact ⟨M, P, fun h => hRun ((hTrace table).mp h), hD1, hD2, hD3, hFixed, hReflect⟩

end OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1
