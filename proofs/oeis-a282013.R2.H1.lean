import OMAReductions.R_oeis_a282013_R2

/-!
# Proof of `H1` of `reductions/oeis-a282013.R2.lean`

The reduction (PR 303021) splits the A282013 conjecture at `n = 1039`; `H1` asks, for every `n ≤ 1039`
not divisible by 16, for two representations `P n x y z w` (distinct unless `n` is one of the listed
exceptions). The original proof by YevhenDiachenko0 follows the certificate
layout of oeis-a272332.R1.H1. The smaller certificate below retains the same ordered witnesses,
recovering the two omitted square roots by integer square root and checking both equations.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a282013.R2.H1.lean (via LTS Wiki)
-- Credit: @YevhenDiachenko0 (original proof and witnesses)

namespace OMA.W56_oeis_a282013_R2_H1

open OMA.S_oeis_a282013

/-- The listed exceptions, as a Boolean test. -/
def isExc (n : ℕ) : Bool :=
  n == 5 || n == 8 || n == 14 || n == 31 || n == 47 || n == 71 || n == 79 || n == 143 || n == 248 || n == 463 || n == 1039

/-- `(x, y, z, w)` satisfies `P n`, with square-root witnesses `s` and `r`. -/
def repOk (n x y z w s r : ℕ) : Bool :=
  (x == s * s) && decide (48 * z ≤ 49 * x + 48 * y) && (49 * x + 48 * y - 48 * z == r * r) &&
    (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 == n)

theorem repOk_sound {n x y z w s r : ℕ} (h : repOk n x y z w s r = true) : P n x y z w := by
  simp only [repOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨⟨s, h1⟩, ⟨(r : ℤ), ?_⟩, h4⟩
  have e : (((49 * x + 48 * y - 48 * z : ℕ)) : ℤ) = ((r * r : ℕ) : ℤ) := by rw [h3]
  push_cast [Nat.cast_sub h2] at e
  linear_combination e

/-- Two representations of `n`, distinct unless `n` is an exception. -/
def pairOk (n x y z w s r x' y' z' w' s' r' : ℕ) : Bool :=
  repOk n x y z w s r && repOk n x' y' z' w' s' r' &&
    (!(x == x' && y == y' && z == z' && w == w') || isExc n)

/-- What `H1` asks for `n`, with the two cases it excludes. -/
def Good (n : ℕ) : Prop :=
  16 ∣ n ∨ 1039 < n ∨
    ∃ u v : ℕ × ℕ × ℕ × ℕ, P n u.1 u.2.1 u.2.2.1 u.2.2.2 ∧
      P n v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
      (u ≠ v ∨ n ∈ ({5,8,14,31,47,71,79,143,248,463,1039} : Finset ℕ))

theorem isExc_sound {n : ℕ} (h : isExc n = true) :
    n ∈ ({5,8,14,31,47,71,79,143,248,463,1039} : Finset ℕ) := by
  simp only [isExc, Bool.or_eq_true, beq_iff_eq] at h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem pairOk_sound {n x y z w s r x' y' z' w' s' r' : ℕ}
    (h : pairOk n x y z w s r x' y' z' w' s' r' = true) : Good n := by
  simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine Or.inr (Or.inr ⟨(x, y, z, w), (x', y', z', w'), repOk_sound h1, repOk_sound h2, ?_⟩)
  rcases h3 with h3 | h3
  · left
    intro he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    simp at h3
  · exact Or.inr (isExc_sound h3)

/-- Store only s, y, z. Since x = s² and n ≤ 1039, their respective radices are 6, 33, 33. -/
def fld (n d k : ℕ) : ℕ :=
  let s := d % 6
  let x := s * s
  let y := d / 6 % 33
  let z := d / 198 % 33
  match k with
  | 0 => x
  | 1 => y
  | 2 => z
  | 3 => Nat.sqrt (n - (x^2 + y^2 + z^2))
  | 4 => s
  | _ => Nat.sqrt (49 * x + 48 * y - 48 * z)

/-- Check both witnesses, including the signs and the exact squares after decoding. -/
def entryOk (n e : ℕ) : Bool :=
  n % 16 == 0 || decide (1039 < n) ||
    let a := fld n (e % 6534)
    let b := fld n (e / 6534)
    pairOk n (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
      (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)

theorem entryOk_sound (n e : ℕ) (h : entryOk n e = true) : Good n := by
  unfold entryOk at h
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact Or.inl (Nat.dvd_of_mod_eq_zero h)
  · exact Or.inr (Or.inl h)
  · exact pairOk_sound h

/-- Check of `k` consecutive entries (base 6534², lowest first) of a chunk `c`, starting at `n`. -/
def chunkOk : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | n, c, k + 1 => entryOk n (c % 42693156) && chunkOk (n + 1) (c / 42693156) k

/-- Check of a list of chunks of 32 entries each, starting at `n`. -/
def allOk : ℕ → List ℕ → Bool
  | _, [] => true
  | n, c :: cs => chunkOk n c 32 && allOk (n + 32) cs

theorem chunkOk_sound :
    ∀ k n c, chunkOk n c k = true → ∀ m, n ≤ m → m < n + k → Good m := by
  intro k
  induction k with
  | zero => intro n c _ m h1 h2; omega
  | succ k ih =>
    intro n c h m h1 h2
    simp only [chunkOk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact entryOk_sound _ _ h.1
    · exact ih (n + 1) _ h.2 m h1 (by omega)

theorem allOk_sound :
    ∀ L n, allOk n L = true → ∀ m, n ≤ m → m < n + 32 * L.length → Good m := by
  intro L
  induction L with
  | nil => intro n _ m h1 h2; simp at h2; omega
  | cons c cs ih =>
    intro n h m h1 h2
    simp only [allOk, Bool.and_eq_true] at h
    simp only [List.length_cons] at h2
    by_cases hm : m < n + 32
    · exact chunkOk_sound 32 n c h.1 m h1 hm
    · exact ih (n + 32) h.2 m (by omega) (by omega)

/-- The certificate: chunk `j`, entry `i` (two base-6534 digits) is for `n = 32 j + i`. -/
def chunks : List ℕ :=
  [0x894bf66fd2f7b4ad99a134ec22b6ca659a8b1c23523eaa5b03afa075f85c73dc5d70d34de48597b10d5586dd695fcff4f9be51c1efadf86ecbfcb23e3802beb64445a71af5a7e4f072037986d7f49f51dd600984f3e83b891e799e86484fb03eef24e76d78,
   0x19f43dfd8fd4e0a216d10b846fe0823972d5143f884691e1643233db6855293a04aa8b752e57a3c5c30c8f16b40dca07461ec08fe630dbea8c4fa123c17e96a12d07df272030354d256deeb26528be5c5ff5985333b714c199d7e54839b30e353395b088910,
   0x1e4c12cc190804282fbd1efbe027751bbe5cd720c1b4295b85bd3699618a40efb275744dc9bb84bd3fb25020a28675b800de27f27c03d65573134522abedf719604bd113e5eae6f6a0eedf1f5fe559ceed6d13de70aab6f72a71afcbc3c25664e871bdb0a18,
   0x1660724ff803102babd10a81666c755d1dcaf0634015b3cd27cd2438271bc17ca2e01631e0876273a6888c345afd1799615abe97839941e0d47e591c7eb13c14da52d2a70229e411436ee87ea05330e53ee3f10d9e8d475d0efeecb414ede4ce25797877bd8,
   0x5a47c8aee8722abcabf635069c95b5570c0b98e8dd32b70d83b97c547c7bff2e63f1229738a4c10fd6bdbae6cdae3f605d483bc77b810d3c7c73fa62bdbe6d32b35ee378c323d7be55b503da465486d952d2d16fe6a220b5028f140161c4afbe3ff1e48950,
   0x2a5a0d03c0f4fc0601cbca799511fb2ae810124c0eda8a7025aa60b11eeeafa80dbe42a6c5a3b1938869dd6dbd61ce1eef7cd730b5f5df60a4cd8d5dac8e78e407b5197a40173c8bde5cc0fe4aa0db4ce30f90781e1fe0efb3741cd0d8e85f3e34154aeb910,
   0x2fab41ec802fd6d43a37c36aa103d88ff61c6529d7f975f2013893ad1301a75eb28dc3350a0a0ad974701917b63428c18fddb35a77f19b2c6017a1cc2ca57a0f1b463e5a571875baf1cc05cc05ff80053053d6c43031e47e8fdbc868eec316ff01f644ae6e0,
   0x1704cd524e4824fc77a2de7badf3d431de1c20aa09edd76121ea09df54e5304a2f0287f3b0f8c95009a2d41b4e48b689af4c0c41f634e78213f2726ad6a1e70a50bca4a6c84b147ecb6ce9746e0e508d62ceb00230436ae8010e63863baa65051663ef736f0,
   0x27c073a2b0890c44b84d16b833605cbb4705b9a3ce7a0baed10283c9da1cddb1b63bc55d1202b294fcba13d140496b5f7caed94514b5c43e2a2905014f2ef300df4f78f1095cf2a9a66bb5a89e8a271f7a4357c70f52dbbd3584745d5a485ba0ca7dc16b918,
   0x17453ce3eb43188f3157c6736a670a62f61c40d9b3fc44563f9de18398e25424ad54a46129a8bc3f9a28a2807413b47118a8114337abd1f57a30160ca9d0a67b9ba2a5784fd293a8975859d3a9a7eff9accf9c1c70824702be8277d55b1c5f269bead50abd0,
   0x2b5413c1280788749292e165b9f31ab9f6af934aa06d152eeabecb3b451030e0273d4a0c1ea485c10b9694cf55762e13a845a110dc93e4e763b01ea966816bb38ee7a9f6c98d7c4bdb0793dc9b78e247f110ef3c76858fdacb14b0c4dcd5dac8eefa16d8da0,
   0x3bb8b98cc2fda7a154c5765a3da3568bcad12589e9b8e107e7d08f95d0b28c473049f486f99f7981facd4fe95835b1eedec4416a653cfd7673caec7a4bab0ca44263908f4f9497a2b5c7ec3cf9d579f2ccf01b99b4f1443286d5e80986932c07951ab7f1f08,
   0x16607a02117da9f2bcd31089d589005b99d2ee358f75bed42e2a8a541cd12bef18ce0629eb232cae4c51f6338162540835f22f4ed9f3610c292d771aef0b81efefd69cb982fa3786b7852ea4360dae3919598c745098da66afe63c4cb664db60462d4772ca8,
   0x1e4be734f2d65ebb7f4a9a804a134eaf58f5eac7ab1010ae378ca4d6c07afaa45c242629ca9a24b24ab1347bc59f05af503293b846e4e3d6b5980f1ce511c0625357de94718715d270756a0aa33df911de80db2c505399d984191e2871517383cdca356a2f8,
   0x286322b00af0f12cd02f00cbbb060f88e0fcb145186b57660aaabfde3206a9b856445b8839cbb905ce0d55fad14bbd195d121c0f34c5dfd447bd4cb6723f45a2e57996ed96758582c97394320c01eb04df6681a71241318816b653bfac1ff4706c3fd4de470,
   0x1746e265b16d44efe27d8f8cb72cda9a2eb9f794f30b5400d6ef51462d78b8c1d82edfc803c7de09817745c0a57f6ad2fd83d4980b2ca0231d285dc358ccbebbb7131ebbc87c30c2b0dddc0fc540e11633c9b6eef4e4e2267d0b35f9ffe547ec47ea0076018,
   0x2b5391098b203e30f44dc98295d0fb377af0fd2fcd8dca53f6d6e346bafb78ec11e50e31a5a56c9e0234946b83f049d16d27c7f4ed5158a7a2ca8f8bc984c4b34e231cc1f8c4b4d6d1a8f76191ca79eb721a64ebd4bff717c363b66e2a3e0d59b4c6706cc48,
   0x391fa93daa4736eefcbf434bf3f53f6ef4e3d324e5c387b24f96b2f46036ddf819e24a70d55b55e501c561e20034e1dea5758b2c9aa9036d13d10807e4e879c1cc39fba13c31a3b079ac4cc55997e870ae73d6f63204de719c88fe270e37354ffbd98496ed8,
   0x1ff4e675bb93959a166f4044c4955994ef8b638e15e8319dc1dc0e43128a1e24cb97881828769c1a1659ad437a4227ffe17096323643dddf43068dee54e7549946f3401a62d1a1b525835cc1962abdb8f5dd73fa3bb45c998b2d9fff976048f84431b579c58,
   0x27bff0eb2b133bf345763e983cdbc6445ba8fc88ddc8a9b051f7bba67cc8ae8e3c9889e11aad7f3a29eeee21e35b328846e3d74d385318a0100d8749101d3617918b8c5697e2158a7bf67df55984b36e2c0e1345ce8de035370b48dc9e564b4295c606db128,
   0x1c8230d61802eef2668fccfa400717f58c1aa06044c68120470afcd48d2691698f5a7802c953568db2b0127c0a42ad656436cf9aec771634a240f35d15ae8ffa62de0c70f692d1d6a7943687ab3db72f38a0cc509153160aabaf3e840beaf42ad0d034245e8,
   0x4011c58db055eff9950b481cf3cbb2c0b64449c3ed78d3c15ba05e4160bf10cfc694d3b84b0c5f9e9ccee97d7297b80bfe37ad9f6fc49e541da20dd21496b5f3931716190fcea3cd1d58da2763d81b4e0dafd259dbfb51cc75b628a991cd20aad9470aacc40,
   0x1703f37bcdd294c792bd74ed684f79c0819936ae5b037c67d7219553618922b65e94a4c38dd424894ed3d460051951310a59292d8b24489c78adfc3c42883b0993922a9e26e9af66944226c0850a00e4bafff656d2dbe2efffbfd63b865ca931850a993f658,
   0x2c17764c5f754bd237ba77c406ad91a2dd216b4316f4eabd1a92da08870bace8f91c77d2bf1d01342cd40d891bbe1cc6edd27abd22ff558837ae417dc697527e8cf6e2ea86ddd7b68d3a5196b8b83c44a21a1dd21b2fd655f68f2fcebb75aa7226a3e763980,
   0x17453ce0f59d6f9616ca74c2cac2ac98b160ca286c0dfdc57f8db402a2125e964abc082b1d4003c2ec8087b3a1812d711531680124f9eac25d2041496da8dbc7d3ae81213345321058690556b1aeec86b554726605015a490318da874930b52592c7b935d10,
   0x3a04c84603f9a80a0602d66e9d56e1cbe7fea622792dd634c1d4c96d80f5a50864ca67e594844f5e0c7d7aab7bde2a66b75ef6dc5b26f69e1f314355901ac8d74f6c43df6e857935bb553d0c642617976346086963af7b7aca0b0819cdb4eeff51038e27098,
   0x4ed87699675ea2eebe93be7d3ad0bc49f1f9313336b7b87cfe22b392b843e86f664c4520276928a65539b3cc9186726e2ffc22dff9906c395a8ae3ff74cb016e074463a18cf590fe28b1c0227ec67b15d0f04c3bae40a6a551fbe44fdb553df316eae4402f0,
   0x3cb2c04196c305bcfb33aec805d6940a44b3dbc1ae369030d0feadc4b989bbf4e97af5fcb8ab66801e8f95fc0d720afdb6016fd03b9d886729d29960140f47c9fc3a8a33203059df03578c68995dc23f491b3febe45e0ee36dc588a8c0c399836db40c09ba0,
   0x1704cd603266cf00c2f2c53107e47b68ce09545cb91c5c131b3c97a33f2e904a06cd3ea061dd6f1f7713d38080fd08a0d08800efb3ab25435d90920b118420106821750fa10f132f320d93f158abe9b91e5c5c8d228acf8509e4a70d7028c8961cf6fc4ca80,
   0x5e78f0ab76b00801ddcb94af450e8d7e422b4be2e06639e14a4242a212e6a0f02e25fce4d40bf8d940a285841d850437b97dde44e948489a7fab97b22382f156125b95465b94fe837f7edf4bf2de9f46f27f53ff5043c1b375c5372c33a9993394b8da65648,
   0x17476517a417de77f34687cf4f962070d8d0ce1154fc0da3899bf3a53c07ade88e6944150efe2d4c50ba04049f8992f12cd5910fbfe5feccbb9f350dcef731c4d03f68f3c862a557e5e0adcc0146c5c504d5703849d8de1eab7fc179c5097ad90b5954ec8a0,
   0x2b5413bc651dc14915589ad30c6e860fccd3362d4d844895ca954ed51bc5d069d2461de2157345ccf3ab9cf66931747fa0904f45118711a71299e9b610134396363ec30ad093b7cb23ce0ca545ffff5635df2aaf430feaaaaac12f3f4f05a69b7d777bace10,
   0x21d8c0938f7bcbfa179610acaf4121e80d98aed8ceeb40956a71a61c4d7e7107f80c062470da42c32e5b368bf5f07ebb98e400]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem cert_ok : allOk 0 chunks = true := by decide +kernel

theorem chunks_length : chunks.length = 33 := by decide +kernel

theorem main : OMA.R_oeis_a282013_R2.H1 := by
  intro n hn h16
  rcases allOk_sound chunks 0 cert_ok n (Nat.zero_le n)
      (by rw [chunks_length]; omega) with h | h | h
  · exact absurd h h16
  · omega
  · exact h

end OMA.W56_oeis_a282013_R2_H1

theorem OMA.solution : OMA.R_oeis_a282013_R2.H1 := OMA.W56_oeis_a282013_R2_H1.main
