import OMAReductions.R_OeisA234246_conjecture_6_R1_H2_R1_H2_R1

/-!
# A234246, simultaneous prime witnesses on 50000 < n ≤ 51000

Zhi-Wei Sun's conjecture (iv) appears at https://oeis.org/A234246.
The reductions are by Pixelstorm44 (PR 12636), bravehon8690 (PR 262648)
and walterreade (receipt 132888). For the earlier numerical check up to
one million see bravehon8690's Left to Solve note 2409874. The Lean
certificate in jacobtop-tcg's PR 331085 covers the preceding range.

For n = 50001 + 2i, record A/2, B/2 and m−128 in three seven-bit fields,
low field first. Recover P and Q by the two determinant formulas in
PR 262648 and check the original equations, so no divisibility assumption
is needed. All four primes in each row are at most 6491, below 81².
-/

namespace Pronic234246

private def smallMask : ℕ := 0x828828208a20a08a28ac

private def primeTest (p : ℕ) : Bool :=
  Nat.ble 2 p && Nat.ble p 6491 &&
    ((Nat.ble p 80 && Nat.beq ((smallMask >>> p) % 2) 1) ||
      Nat.beq (Nat.gcd p (Nat.factorial 80)) 1)

private theorem small : ∀ p : Fin 81, (smallMask >>> p.val) % 2 = 1 → p.val.Prime := by
  decide +kernel

private theorem sound {p : ℕ} (h : primeTest p = true) : p.Prime := by
  simp only [primeTest, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  rcases h with ⟨⟨lo, hi⟩, ⟨le, hm⟩ | g⟩
  · exact small ⟨p, by omega⟩ hm
  · refine Nat.prime_def_le_sqrt.2 ⟨lo, ?_⟩
    intro d hd hs hv
    have lim : p.sqrt < 81 := Nat.sqrt_lt.mpr (by omega)
    have div := Nat.dvd_gcd hv (Nat.dvd_factorial (by omega) (by omega : d ≤ 80))
    rw [g, Nat.dvd_one] at div
    omega

private def code : ℕ := 0xb6e00b77ed5a092b5ca89400a21f0b16824036108366fc3487e7a7ce16c1630663ca3f8254f831f3e59266550a8169e1bf2acd8216e853d7c049a1e173090190181343c3d588427c19d868cf33283d4123d6310f3e20f4f3c0540e7e9c40999682c060c1b9a3cfd9a780c985b643ede01e9c723603d0bf60065c524f0903b0c04d864221942ac10946e85fdf4206fca02fd80b86787c86c560273a7c1b65090f1f0a765a11ec090e6e9cac32a54f814e9c727b0fcac33c0e59e1772701b0789272a8cf8266d0309af3832817154034f4d18b3e0939f127541e7f5228f86fcf2846fd2056c7c1a396fc79b0424d860b01197962d3df88057853b3df863e198344e85bb83c600833e0a2284e9da094880a1a4e183280cb1b9a652d0898654acb5225e232a9c31a505519f032ac6013219143e09233422538e2a9c29250182af2ea642c2b0c4859f14bb41226d8f1cc0717785c4df4e05a3348ccd09989c5d7b44a1b81e9c338668cf587e0d2154ead627608509f128d824887c2b34e48ec32a8e7df067c7a368794d4423e795027c1b68678ac36c0da351eac93f60183341e3cf88673108358762284f15203949c314565d21f02b1bb864e03014e78e9f0b11bb86c7c1acaec0d5b460598f110d38950559d87e3a7ce4f7db01bec00db6c3d8060c6c0893e2221f04261922b5ef854e19b583c21812589058f689d22b3cfebb2127c19e3e08d584806d950d2193086a47c3240e64b297df81380475fb208f827ec10a14e39fb74292a211d61086872cf1c023ec63135160f3e196273cc0f83972db29788d24f640ea271ebca149e909381604f88587c42480500dbac3e1b82b6d3853e153cf12193952e80a0eb09032b06167a428901a1689dfb4525da1d3c9c48e9158720023ade90add0b656499b724a6bda1290bb378cd22810cabb21ec10ac402dab0527a78912bd1a398741bf2a52030353df893e3d3bf604add306a0a8e7ec89284e26de90d5198b9e90f271e6ae230a7c1367e48d3f8a8678e029c3443e48f3c7e55e33713d80e3e092488a22e5f0adc31298fcd272469a0e1362714b1801c84618e011741aa3787494712061b0467c19e9944d282f11585256e8819e7909f043e79e48a0d44992c19f06c21b846d190f9944f549c25a093c9cab84819a9f10fd9a7110161436c80bf2a6ae5f106010699453a734e0f834efdb1780c1843960ede91e80732869d2573c51823167c28f663c93f945df9e436e585b97c73052ce5cb355d4829e504dcc006ba40761492b6485db600e5970c9ca8e3e20d1f069138642c040f482d0c34855830347008b669c93364a641a3d5d0943e0dfa4063dfa4289cb9498d43273c3a7d3167c0b096c0ec84e48f8b12ec401b6e01bc7e86da704ddb29b6900b7425e038133c4a16e245bc7e8d3a32acd0b560c0ec0824a41e03225146624327070582752fd821a05c0d7be69fb2436120b3e4991f287920964a10b266507c83c527c14f0cf098624150582da3f1efdf943e15fa42b16b95135e88e98550a84e9cf823d5250399685d79c0ce012900488b7881d49c5520995220927e5c4d7600abb6069c2b6af442cf8a2d5890d51081aec0357a256bd3033e22450140a71f114157e600869054eb41e9ec382ad01a3482dc2816d920f649c4a13e392543c06bb8047ca24903c1a725112232520f1e66ccf587e54e012b3df9d9e5caa70621a156b6118160485a84e68d811cfdf9a5e8d1a406cd20f9490f297875b341efda1e4353109360449f10264323d5120198507b71e18d811cbcb9466b07b012cda0f3ca01a47e9183312fd2036d0ca958704d300c26db30c7ca2c

private def row (i : ℕ) := code >>> (21*i)
private def left (i : ℕ) := 2 * (row i % 128)
private def right (i : ℕ) := 2 * ((row i >>> 7) % 128)
private def root (i : ℕ) := 128 + ((row i >>> 14) % 128)

private def fits (i : ℕ) : Bool :=
  let n := 50001 + 2*i
  let A := left i
  let B := right i
  let m := root i
  let x := 2 * (A + 1)
  let y := B + 1
  let N := n - (x + y)
  let T := m * (m + 1)
  let D := A * (B - 1) + 2 * B
  let P := (B*N - y*T)/D
  let Q := (x*T - A*N)/D
  Nat.ble (x+y) n &&
    (Nat.ble 2 A && Nat.ble 2 B) &&
    (Nat.ble (A+1) P && Nat.ble (B+1) Q) &&
    (primeTest (A+1) && primeTest (B+1)) &&
    (primeTest (P+1) && primeTest (Q+1)) &&
    (Nat.beq (D*P + y*T) (B*N) && Nat.beq (D*Q + A*N) (x*T))

set_option maxHeartbeats 2000000 in
private theorem cover : (List.range 500).all fits = true := by
  decide +kernel

end Pronic234246

open Pronic234246 in
theorem OMA.solution : OMA.R_OeisA234246_conjecture_6_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi odd
  obtain ⟨i, lt, rfl⟩ : ∃ i < 500, n = 50001 + 2*i := by
    obtain ⟨t, ht⟩ := odd
    exact ⟨t-25000, by omega, by omega⟩
  have h := List.all_eq_true.mp cover i (List.mem_range.mpr lt)
  simp only [fits, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨bound, ha, hb⟩, hp, hq⟩, a, b⟩, p, q⟩, eq₁, eq₂⟩
  exact ⟨left i, right i, root i, _, _, bound, ha, hb, hp, hq,
    sound a, sound b, sound p, sound q, eq₁, eq₂⟩
