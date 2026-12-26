import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1

/-!
Two disjoint nine-cycles with a perfect matching between or within them.
Rotate both cycles to place one crossing pair at the two origins, and reflect
the second cycle so the first further crossing lands in the lower half of the
second cycle. The cyclic four-edge-cut bound forces at least four crossings
(hence at least five by parity), and triangle-freeness forbids chords of
length two. Every non-snark matching admits a two-even-subgraph cover
(contradicting the obstruction hypothesis), while every remaining snark
matching admits a four-even-subgraph cover of total length at most 37
(satisfying 5 * 37 <= 7 * 27).

Bitmask column-intersection architecture adapted from SevenPair (@sovrana).
-/

open SimpleGraph Finset

namespace NinePair

private abbrev Port := Fin 18

private def nxt (i : Port) : Port :=
  if h8 : i.val = 8 then ⟨0, by decide⟩
  else if h17 : i.val = 17 then ⟨9, by decide⟩
  else ⟨i.val + 1, by omega⟩

private def prv (i : Port) : Port :=
  if h0 : i.val = 0 then ⟨8, by decide⟩
  else if h9 : i.val = 9 then ⟨17, by decide⟩
  else ⟨i.val - 1, by omega⟩

private def sideN (i : ℕ) : Bool := Nat.blt i 9
private def side (i : Port) : Bool := sideN i.val

private def portsN : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]

private def lookup18 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 i : ℕ) : ℕ :=
  if Nat.blt i 9 then
    if Nat.blt i 4 then
      if Nat.blt i 2 then (if Nat.beq i 0 then v0 else v1)
      else (if Nat.beq i 2 then v2 else v3)
    else
      if Nat.blt i 6 then (if Nat.beq i 4 then v4 else v5)
      else if Nat.beq i 6 then v6
      else if Nat.beq i 7 then v7
      else v8
  else
    if Nat.blt i 13 then
      if Nat.blt i 11 then (if Nat.beq i 9 then v9 else v10)
      else (if Nat.beq i 11 then v11 else v12)
    else
      if Nat.blt i 15 then (if Nat.beq i 13 then v13 else v14)
      else if Nat.beq i 15 then v15
      else if Nat.beq i 16 then v16
      else v17

private def univ2 : ℕ := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def univ4 : ℕ := 0x1fffffffffffffffffffff

private def ring2_1 (i : ℕ) : ℕ :=
  lookup18
    0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
    0x7bfffdff33dffcffffed918a080b8652da9f6a10babe24eabc0c14b7ddb4c078a8e161baf0665e13d29fff32b1971943fdbb511326652f5b0af3ac48617727ca0901ff761b8a08ca1ec748fd6cad09c972159cde68e68d8caf7042dfe5e46538450394dad5eea157ebbde6d44a42a47995ad247fcc32424a70e9ba89971bac33ffffffff
    0x60253a9ce245f80fc126e7dfff479ada5e4bdff7d77fbf54ff3effc3e5fbf9ff79fbff78fbbadedadf692dfde6ce6fc9f75bffddd9ff1eef5af5bf79f9bd9b5feff9a9bf67df7b7f538f70fbb57ffb6bfebe73dd719fb7f518fbd601a3fbaf7fbfd6b752ffbfeeb9f47d92fb5fffbbe7e7adb81b3fdbdbfefbfe7fefbe453cc182b2306
    0x7bfdee7631dfe07f83ed9fa7f7eff7fadbbbce0ac7c8df1ffdff920fd5aa7ff5f9ec48cd73dd72fa5e296fa3f7b31b17e1ce698baa6dae136b58f5b9766df65fd3baedfccdd6be7c4bd7bbf25dea7cfff5157fe6afef25e7ee74efdfe5ebdf8d1423feebd96cc17d68f9e7fcdbab0473b79f26ffec72f3c8b4f4be9dd73fbc3bffffffff
    0x3d7e3d8fffac9ff67ef7ecda081b8f8f254d79fdfabfb4eabe79edf5ba57dcfaaed3f73ffc629fb5b1def87ca9dfede8fe3bd7f755f25dfd96ff6a46cbfe0dfdefe5f337bb2ddbdbf42d4c4da6f59351eaeb8c1971b6df1df3dbd2a3bab72472ebdc3796e7bfbe83df1f5e476c54ffecdae9dd529f9f0e375bebc9e3bcc8e3c5610f5bc6
    0x468bd3f59e77e34dfd5bf3efffe470fffef297f3bffe6ff5ddc6ff3a67fce37d5baf9dfaabbf6f5ecf67979f76fb1af765f5fa1def3de36ef9e7b7ff3415f38a1e1f8cce57f324a61fdaf3bfff0fecef5735f3feee7dffee0fef6fdeeffcffff7fe3cdfddfedf17ffbfcbffbdbefb75fb7f7a7ffff7bf7ebbd7dbfbdef3ffd7fffffffff
    0x79747c0e61881cb2f3ed9d93ab1f8f88818f6a1c4549d0ea627b82cfddbb3f9bb45d638df449f2bb7c98ff639d15e7189f8a45f216c7bd932e18ec00cbeb4cf7ebe17371bb0efb5fe4e50f4008f03bb0facbac99538a89d5f57097e194236a14c11d327a25f22ed12e6f43042452e8a15f29589bc0b68a5ce2ebeaca93cb829139abbf2e
    0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
    0x0
    0x7e1b1cf4e26ea12673f938514f8c69d2c8bbe92087133e5d9e94570085db20df0afb60e3064bf3a3fb568a31014c6acffcc865d488dfcc3a6ea5d8bb03c7121c910f4f653059946e3ca9c1dec4f99a4d747ad829443cc3b25fbbbfc0062356e4e921138b23dc50371b39ec55a0d034c33ef71c9161236f94be6a930d9867f71556610e8d
    0x4feeff8bdf91fefffe77ffbff67bdfad3fd6bfdffdfcfbea697becff7eedffa3f7759f9dfdf68cfc5ca977effff3bf3183bfdf7f7f65fffdf7dba77dfefbedf3fff9fe9fdfae6bdbd376bfb17fe7fdb7ffc52fdeffe3bd4db1dceffffbffab1f5ffefe7dddfbafe9fecfd3afff6febbce7a9ffff9efe926bf1fdfefff79bb8fffbbfffff
    0x7817027f33fffdfffd8989c70b84217adabb58b673c73d15dfee57b7d957c25c3ecbe3e723edfb1fe3d6bf9b98af71dfffeb618da9def13f28e4fafac32f93cf4337e170b6f59f6c6fcf46ffeadda2ca363ff4f1f67f5eb64f67f1d3c58477fce583e1f6f7eef85757bdfcdc42d2947b9eff269ae123edd49e8bb9809e676f033d6ebb16
    0x7ffffdffffdf1f1003f67e7dff7fded7e54ce76ddc7fd7faf61dbcdcbfbe7dfbd1b5bf1ade933ff19faf4a66e750df7e9d3ebef3d7330ed3d73bfd457dd8febabeec9fdfdb4feaf3ba34b94b9daa5d3fe9d0ff1f3b86bfffbfd80e7dfa7f9c377a7d3efbced9e7aeab6fe3f7fd6febb5f5dfdd7f9efed26ff1fd7e7ff79bf4fdffffffff
    0x7bffffa597aff3effe499bb228e077aa9bb39edaaf956a8d09ebc7a3f6c9df95bf6f5ced7f7ff22e7879fffbdeff38a176d7f93c3eedff2d6edec7fbf637215f6dd3fe65a6baf74c5ddbd7b77e77ebf1fe2f21fecefbe138e77ff5debdea6bf9f79fc9cc3df6bf57d4d85c3a43bafe6f2ea9a7f66153add3eeeb81889d7c8ba2cbb97d06
    0x17001c5b6ff86cd643b7efefd79fa9dd6f7f693f777efff7fffc395f197fab6f76d8a357b4e2cddda7d6fdbcb9ffe75e89ed57cfc5d6eddbf5e9b8148febdeb1d62f6bbbfd752ebff6e5eb5c8bb8f4df97d3fe15f53e5ec779aaafb14215fc960974373bc739d2e96b77abc5fdc531d2fffe5c99bfbcda6dbffdfeff7fcff45d7fe7ffff
    0x6affebadd8979fafbc4e9c90aa7457aeb58e96cdd8b9590aed03eeb4efa4feb3cdefdfb8eb1d36b2dd29126f661099b5ff3aeb3b7f293236aa966febf81d29ef2bf194de178ad3c3eb1a35a37dc72b27792c87ea3bc3bf788655d0cefdef037ff78beefcf8ce2d16be8dd4beca7eee2d9381e3eecc4fb7b2c19f97e992b1abb3b03b3a06
    0x7f1b5ef7e7effd7673f9ffffff8fe9dbcafbe97abf57fefddefed7cfb5df79dfbbfb70ef1eebfbeffbd6eff39dff7edffecffdf58cdfedfb7fedd8ff57efd6dedfcfef75fb7dbe7e3dedcbdfc6f9defdf6fbfd3dc63ecbb77ffbbff18633fee4f97533fb2ffdf6ff5b7bef75f5d3b7f3feff1c9b73b3efddbeebfb9fff6ff75d7fefffff
    0x1e4e30b1d915ed98c06c7aeb073962d374416df78ecc1a2616ba8ff7a24df20f5049f1cf9b40c5c04a975cefeb3953003379a2b772033c5915a2744fc38ede36ef0b09acfa66b91c3563e213b0665b28b8527d6bbc33c4da044403ff9dca91b16deec74dc23afc8e4c613aa5f2fcb3cc108e36e9edc906b41956cf2679808eaa99ef172
    i

private def ring2_2 (i : ℕ) : ℕ :=
  lookup18
    0x0
    0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
    0x7dfdac567dfba17f03ffffd7e3fff77e5e3b426b8688041ff1ec794bc1a143615d6a4008735d727e7b296d202bf3df8360ce4042ea608e11da50b48b70e4f64a111c656c89f62b6c0ac729f246aa5269c07e7ae2aef724c1be7246bfe7d0c70c040afeaaf01543bc60fa37f1ef891547e3c5b6fe5c82e24194441c11043bfc7fe7d4dcf9
    0xf2b73a9df77ffe2fd1bf0781c100c95f7c4fdf57977ffe00e13eff4bf5fbcdea697bfffdca69d95a5d6b6dffc5de4fd9fb9bfff55bf79eeb7bfef76cf9b0bbdeee79e977729d59bff79d60dff55af977fff859d513edb3e518fbb79dabf78f3ffff015d7fffbfd3df2fda0f7476fbfcddfefd39bbfd1fff7bfbfbefffcfe3d5ffbfffff
    0x72d5dffeeedb689dfffe1fefffeffb7bfeffa69b87fe4bfff1ee533b65ece32d597cced2a3ff6f6a5fefdfbf57ea1b7761f77a5cff4df77b696197bb3cf5fec2191f6fe8fede6e671bdefbfafbbe7cee9f147bfeeec92cebaf7c7dde7f4cdfcd5d6bfeef98c0597cb2f0bdfa9faf97136717a2ef6463f1eba41d373c6b375c7e9ef0a439
    0x3f7e6c0b71bfdffb03a5fd10031bffa4433dff6c7801b40a6fb9bccfdb931cd3b7f3732d5f51d0bdfab96d62b935e7899f8a85e392f71e97969efcc5cbeafd7de7e0fb3fa9bdfbf9ec752cf504f9d391e8ef8e8599f6f315fcb39675d5f3e13aa29c731a673fafd34dafc305e55168fcfde87d1d9bbc4e5c7be2facb97cbb399ffbfffff
    0x4fabbbf59e7ff77ffefa62effce6747ffef2ddf3fffffff59fcf7ff4b66ffbeccbae9cf3afbeafc7a767f2dd67eab8fff27dfffdedbae3ecfdef13ffb63db3aadc1f8cce56f395be1bbaf3bfff4fef6f37fc777eee7f7efa5bcfe9bf6bdc9fef7ff3cde5faddd32ef3d3fcfbdfbfd77faadff7e67fcffdb39d9f15377c347d6ec65440d1
    0x3255c52aefc068c409059d7843b9cb86275d220f80b4040e70b4f13b49d084733dd1675e51655c3859d80db2baff4f422dd3180353651e530371ec0249c2ce5d23e67fbda90c6e61fe575c6076b01499c813988711a4a50da4301e58d6abf059840e721b552facd1cc2cb305f34439d4f5e4ac3d9830024d7260fac987cbf2ddffbfffff
    0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
    0x1e4e30b1d915ed98c06c7aeb073962d374416df78ecc1a2616ba8ff7a24df20f5049f1cf9b40c5c04a975cefeb3953003379a2b772033c5915a2744fc38ede36ef0b09acfa66b91c3563e213b0665b28b8527d6bbc33c4da044403ff9dca91b16deec74dc23afc8e4c613aa5f2fcb3cc108e36e9edc906b41956cf2679808eaa99ef172
    0x7f1f3ffdfefee1b7f7ff7ff3ffae7dffc8bbebab87733e5dfefe77b1e7fba3df1ffb68eb7e5ffbb7fbfeea311bfeebcfffc87ffdcaffee7fefa5ddbfb3e7d6fdd10f6f6dfb7dbe6e3efdc3dfdffbfa4df6fefe6dc6ffe7bfffbbfffd5663f7eef9e9f7ef73dcd33f5bbbff5de5d135ffffff9ebf79b3efddbeebbb0d9f6ff75ffff7ffff
    0x37f9fde2cd011e480af6f63cf5fffed5374cf75dfcbec7ffa391b84e3fbe7db7e9b4df1cddb255e89d2b55eee751de7e40379e7277a11fc2d75f3f477dd87f3abefa9fbf4dcb61b3fd33bd60352e5fb7c9d14b9e3984b94bbcfc1e2ebfffd8139e7e1f198c372ff8ac6623e3bf2ffbc47142f9659edc122f617446ff6198dcfcc69944e9
    0x4aa6569d32fee3fffd0d8de3cedab72adff73cbb23e1f8677dee47bbc4418a4dfe4b64e7236dea5f72d5bf9d7bffa3a1ffd9f19fbedef5fd38f5c2ba823789c569177ae8bfb4ff4cd7cf6fbfead5f2c9b76fbde7cefb46bd6327f7d36dc867ede783fbee73ffdfd75f99df1cd3f01c7bafbd36bf69b3efd9beebbb899f7fbb5ffbe7ffff
    0x3559a97aed71fc9c6bfe775df73fe8d5667febf7df7ebffefe95b97e7bbff5fe4ff4fbdbdcd2ddf7cfae6466bdacff5fabaf4ee3c17f4adad76b3dc57dedfefbd7eda5bf794f08bbaa7dfafcd5aa1dfe4ff5de39b565ffc79cdb2a2dd237fc9e1c7cf633ff0970a8ebe7bbe7bcdfe3d6d956d949bfec522e5314fe77628374fd345e82f9
    0x6afff7a7f28f9f6bbcffdcf3bbfadf7bf9c8f7c8f889557b517ffeadefe47eb1b9afdfbceb3d3a2afb799bdb47535abbf67abb7d7fa9b775ab97c7fbf2def7ee2bfedf569fbef7655d9e15e37f5ffb21f83e27ee5bdfbd7fe775d7dfbfea936ff7abfffdb8ffaf57bcbad7bbe73bdf3de6e9bfff54f7bfdbfdeb3fe99f7ffbffffbfffff
    0x15f51c7e3f7e62f45bf1736f5deffef5def76d3727f7aefdbefc575bd25b814e7651206757e7cddd36f6efb4fbefefee5dc554d6a2f6cfef5d79fd160ff3de15f40f6be9e8fdedfeb6f5ee7e96f8d6dea7d7f8d7ecfc62afffaa3f7956f5fdd9ac7e510357b5dbff437f3b453fc535d67d7ffc35bbb9697d3e74e816edce574ccfd4c5f9
    0x7feef3dbdf91ffdbef8ecfbff7f3b72f375d9edffeeed3a671ebb9ff7fa5fff5ffaedf9ff9bcfe7ecdad7dcffffb9731a3bfbb6b7f7d7fd5f7dfb7edfcfcefeb6ff4bdbedfa67bb9db7f3fb17b277dbbdbed6ffebfe7fd5db077e6bffbdeebbf57dffefefd7bbfe8fce6d7bbdf3fdb7fe7ccf7ffdefed6ebf1ff7ffb77bbf8ffffbfffff
    0x7e1b1cf4e26ea12673f938514f8c69d2c8bbe92087133e5d9e94570085db20df0afb60e3064bf3a3fb568a31014c6acffcc865d488dfcc3a6ea5d8bb03c7121c910f4f653059946e3ca9c1dec4f99a4d747ad829443cc3b25fbbbfc0062356e4e921138b23dc50371b39ec55a0d034c33ef71c9161236f94be6a930d9867f71556610e8d
    i

private def spoke2_1 (i : ℕ) : ℕ :=
  lookup18
    0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
    0x4000200cc20030000126e75f7f479ad256095ef4541db1543f3eb48224b3f87571e9e450f99a1ec2d6000cd4e68e6bc0244aeecd99ad0a4f50c53b79e88d835f6fe0089e475f735e138b7029352f6368dea632197197273508fbd201a1b9ac7bafc6b252a115ea81442192bb5bd5b866a52db8033cdbdb58f16457668e453cc00000000
    0x7dfdae56fdfba37f03fffff7f7ffffff7f7bd7efc7c9df1ff3fffb4be3eb7fe75f7ede4d7fddf3fe7f696ded6ffbffbf62ceeeeefbfadeb5ff5cf7bffeecfe7ff7fe65ededf7ff7debffbff2d7faf67fcdfe7be3bfff76f3feffffbfffdbdfcfbefeffaffa155fbc74fa3ffbffbd5fc7ebd7fffe7fcffff59f565d776cffffffe7d4dcf9
    0x7dffbddffffbbfff7ffff1da081b8e577e5f73f5babf24eab20c7df3ebf5c06a0e73f73afc66df17f3dffd7c29dffdeb7ebbd67677f25ffd9ef7ae4ee9f62fea2d4577673bab49cbbeef4cfde6bd83494afe98db78f6de98bffb52bfffd4657aefde959ef6973f96f7be3ed36e54ffcdc9e5fd7e5f8f4e775b4b59632cdbeff7e7d4dcf9
    0x4683d3f9ce737f89fd1a737dfff47875fef6b7f73d776bf543867ffa6ffda30f573fbff28fbfed4feff797df5e6cf6ff1ff5be7cff9ff3eefda79fffbd93fba23c5f1ecb76fb65a7bffaf7bffb1fefae1ffef3ffde59fafa1daf3d7c5f5cfbffffffc97d3ed37ffeb7e6b9bbb7fffb9f6d76fbad73edfdffef1f777e6bf75ffe9ef0a439
    0x7bf5ee7a61db7cbb83ac1f35f7ffff70dbbfee0e4541db1f63bf12cfddab3f87f57c6ac557ddf0eb7eb96fe3df24f71f9bce2deabacfbe936f18ddb9ffebfe77f1fa7ff9ecdeff7debf7bff259fa7fbebdde7fe79fcb20f3fc34bd7d554bdb8d943ffa6b38524ffc24e3e1bcb7bb48b36d1e7aad60e4f9dce696765e53f71eba9ef0a439
    0x3fffaffbffffffff0eb66e7c54fbff777f7dfdeffab7bf1fbfbd7df5ba47dce6eff2fe775ff69de5b3ff68fcebeefdeffa7fbfeff9fa5efdd7ff5bfffffebf7df5feffbfecfddff9fb3ffcfff7ffd75fadfe5f67bdf7763bfa9ff83f7bdf95ebbefeff87fa1fdfaed593fcffffbd5ffee8deff643fcd7db75f9655777cf47feec65440d1
    0x68b83f19e77e34d0c12626c54e070777e7095e3bab62f159d847d302244c0644ba29c720bb60d448367009c62ea18e76075ba0de938426cd1e713ff3414b308141e8c8e44f104a01b1af0bff70fc44f05345366ac75762a0a8f681e6bdc95eb3ee2cd85da0dd12ed190bcfbdbad175ea0d6a7643f4975a31d1415356c347d6ec65440d1
    0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
    0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
    0x31f5e37f3dff5fd98d8ec7eeb9f7b67ff76d56ff7aefc5b7f7efbbfffb36df7cfd8eff7efbbd7f5fa7fffddefebfd5fe7f77baabf7ba33c7997e7fc6fd3cffef6ef6b1faeff7ffb5efdf7e6fbb1e67fa8bbff7f7bbdf7effee67503ffddcfdfbb6dfedf6fe27ffdee5f63ffa5fbfdf7fd95ee36effddfdff4f976df26ffc4feaaddef172
    0x37f9fdf4ec6e030003fe7678fdfffed7e56de7698e3bc6ffb695bb48a7ba3dffc9be7c7ade1b77e3bf7fc874675cceee7c54bef2d6bb0ec2df3f5d873dd47e3cbcce1fef695bf4b7bcb9f94e953a5f7dc9fadb2f099ce3fbfebb1e2c3e7bdce3ba7d1f8b2a1557bea9722f73bdbd7fc77956d9657fdd7fbf6f76477f69fcd7fcc6d144e9
    0x7e8ff80cc20e2effe7ff7baf4fbffad3ff7bfdbafb8eaef29f3eb6b66e9bfa7ef7e5cfdfd7ec4ee7c79f5fd7fffaea162d5df7e7eedffecffdf07bfbef76d75fddb7eaf6dba759fd5fbffb47777fff5dfef0beecdf9e149f0bfffae3ffbebcb9ffedf0d39371ff9fcd21f2bbfbd7fce6b20fbe57fdd3fbb6f76c7ff69fc9bfec29144e9
    0x400025a6870ecfffdbfe5cfd79fa97d7eff79b773eabd77fff67b7f4977a26e6edae3f7a1eccddfe7d6b59d39afe7dfebe947cfe9def1feb9e53abe8befdfe5d33f61ba7df51dbfe7ef6efce3ddb6ce17ffdee1f57d5ec758a7fba34795f7ce8de2f737f32f58f97fb7bfcdbed515dadb767a89ffad7fbc1f16fff76ae77f5f344682f9
    0x6cffe3fef8579f39bdfe745dff7fde77f4ccf7e5d8eb957af617fefcefb674fac9b7ffbacb9d3ff3dfaf02476700dfffff3aaef3fb3b12f69b377fef79dcffeebbfc95de5bcfd9f3ab3e3cebf5cf1f2e69fcdfeb3bc5bfff9ed55a6fffff976ffeebfef7facf6dbebfaff7ffbe7fcfbdd157fb6fdeef77be51167f77e2b37fffb45e82f9
    0x7dfff7f6b76ff379fff9737f7debfe73daf1fff2afc7a6fd12ffd7ebf6db55dcbb377cef5ffffb6f7affefd3dfef7eeb76d7bcf4baffdfed5f7fd7ff77f6f75efddeff65eafffd7c1dffdefff67fdff8eeff79ffcefde1bfffff7f7fbffaffe9feffd9c73ff7ffffd5fa7f7b37bbdfff6c7fbf7773f36ddf7e626916ed7e5feecfdcc5f9
    0x15e4b55a3f7862d9cfb7636f55fbbe757f757fb767eea7f733fd397b5a7b876c7614af57f5f6cd5d26fffd9cfbefe76a01f516cef3f6dfcdd57bb714aff2ff31f43e7babecf76dbdd6f7fe7cbb3ef5da8fd77ad7fdfd74cff9ae6f3f7bdcfd9b0efedd07d733dbe9e5f63bcb3fad59de6d7eff75bffc586f7f746c766dde5ceecfd4c5f9
    0x7effbdfcfa7ea3afffff38514ffc7ff6fdbfffa5c7bb3f5fbf957f30cffba6ff4effeff3e75ff7b3ff7f9a3d634cebeffdf867defbffde3eeeb7ffbbabd73b3db13f5fef34dbd5effebbf5fefdffbb4f7d7edaeb7dfdf7fadfbfffce7fef57ffefabdf8ff3de5937bfbdfcdfaafc7ccf3ff7fff5ed6f7fb6ff7e976d98f7ffb7d6710e8d
    i

private def spoke2_2 (i : ℕ) : ℕ :=
  lookup18
    0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
    0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
    0x20253a982045e80fc0000281c000881a1c4bd947977fbe00e1386b43e5ebc9ea295bff78ca28d8184d692dfd40c207c9f31bfbd159f71ee25af4b748f1b09b5eee39a937609d493f538d60db955ad963f81851d5108db3e418db940182f38f3fbf501550feabc439f05c80e1076eab81c3a4901a37d1dbe6bbbe3eefbc40380182b2306
    0x72d6dfffa28c5e9dfee40fafffeffbeba9ffbf9efffffbffffff96bf7efeffbffbfdfff7affbefebdeffdbffd7ae3b7eff77ffbdbfdff7ff6def5bfdbf7ffdf7fffbfbfbfedffef7f5beffffb9fffdfebf81ff7fffc9ffffeffdfdc63d6fbffffbf5fff78feafc6fbfd5edfe9bffeebb3e3b4bc7e77ffdbeefbfe7fefbf41faa186b2306
    0x7dfeac5731ac977f02e5ef97e3fff7ee093b5b6efe89b41ffffdbccfdab35ff3ffeb712d7f59f2fffa396960abb7ff8afe4ec5a3aaf28e95dede78cdf36ef57ff7f8f17f89f7bbfce4a72df704ebd379e0ebfe63bff7f7d5fef3c6a7a5f3a73ea294ffb2e73fe6af6ddf67f5ebd96cefbae95fd6df9eee14dfe6ccd394f8bfab614f5bc6
    0x4dabb3f59f64b766fc5be2fffcf404dfbdc259f7fffffff59e57eff4be7ffffeee8fbdfffcaebfd7a556b2ddeedffcfefe7dffbf6dbae9ecffff6b7ef71f03bffeff94d75763959ef7abd70fff47af7f77fbf57b773fdffe53cfebabaabf3ef7fff78df5fffff6afff5f7eff7afeffef9affdff2ffdfbfb7dfffcdf7fcfcefe7614f5bc6
    0x70d5d7feefc02884fd5f9ffffffd8bdbbdcf229f87fe4bfff076c33b6dfce73f7c5defdef0ef7f7a5dde9fbfdedf5f766df77a1e7f4dfd7b6b71ef3a7dd74ed73bff77f1ff4e6e47f7cfdf4afbb63cfedf13f9fb77898defa77c7fcabe2f7ed5dd6fbeff9de27cfdbe7c3ffe3aeebf8357378afbe473b3efe67deffcebffcef739ebbf2e
    0x7dfe7edf71bf9fbbf7ffff97bf5fbff9d9affffc7f4bfbfbef7b8ecfffbf7f9ff67ffbadfedbf3fffebfff6fdd15f7bddfaee7febedffdbffe9efffdffff7df7fff9f373fffffbdfe5edafdf89fffbf6ffefeff9ffdbdbf7fffff7e7bd776fb6fbfdbffeaff27fff3fff4ffe2cfbeeab5f3b5bdbe7fffffeefffeffefbff8fb339ebbf2e
    0x4daa3ad5103f973bf6fa6287bc463479d8a2ddf07f4bfbf18f4b0ec4b62f7b8cc22e98a1ae9aa3c7a627f24d4500b0bdd22ce7fcac9ae1acfc8e13fdb63d31a2dc19804256f3919e01a8a39f894feb6637ec6778ee5b5af25bcfe1a729540fa67bf18de4aad0532e33d34cfa0cbbc62b0a1b53c267cffdb28d9f053678340d2200400000
    0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
    0x7efbdcf6e36fbf6e7bf9b85d4fddebd2fffffd74ff9fffff9f95df4e9ddf7cffeafff7f787ebf7ebff579fffe54d7efffcffe5d6bddfddba7efffafb4fdf3b1ebfffdff734dbd5fffdabfdfee4fd9fff7d7bd9bb7d3cdbf25fffbfc2afbf5ef5ef371b9bafff7cf7bf7decf7bafefec33ef77dd1e76f7fb6ff7ed7fff8f7ffb556690e8d
    0x48e6c21f33fffffffd0989cf0a51832afff71cf67bcdf9a25d6fcfffd845de68f64fb7f7a3edae5f66d5bfdffcaf35b1bfffe18fbd5ef1bd38fae2f8ce3fa9c76ff5f0d2b6b6dfddc3ce7ebfead5a5fa3f2fb5f3ff7b5ef44347e1d3e99c2ffd6797e8f6ffebfcc7f7dddcbe5afece3b8ebd67dae76ffdf2df9ffdf2fef72ba3396ebb16
    0x7d5fab7ffffffdb7f7fb7bdf3b2549ffe8bbcbe6df5f3f98de7ffff5fbfff7fa17ffbbfbfedfbfb7effeea739cae7ddfbfee6fedc97fea3fefaafdfdffeff6ffd7ede557f27f9eff2afcd2dfdffbad7e7ebef679f77ffff6dfdbe9fdd237bffe79fde4f7ffc8f02ff3fffcff6cdfe7bfdeffcfdaf76ffdf6df9ffd76fee767a33d7ebb16
    0x7fffffe7df8f1f6396f3fabe39e55fffb988d74cfc9f4799837bfec5bffe7fb3b1bf9f3cffbf37a8bd7bdbfbc6535cfe5476bf7c7fa1bf27ef9eff7fffda773ebefadf57c6fbf7f77db295433f7fef37f89a63de7b9eb97afffcddfebfff9b73fbff0ddd8cf6af7fb47e64fb6f2fffad76ebeff6d65fbdf7edff45fefdfccfa2cfb97d06
    0x5fa65edd1ffe63f7d701abae4cc537ae9fb71c3f27f7ea85afea47d3945b8b4ff65b246737efe7dd34d7ffbdfaffa5e45dd5f59ebed6fdaf7cfcfa3e8f330915fc137ae9e6f1ffdef7e3ef1faaf5e6dfb7cbf9d7eeba42b87baefdf26ddd6ff1ebd709ce47f6dfff575d6c5c5be43ceb3fbf66b6eb1bedf5aeffc19efdfc8f02cbe17d06
    0x7f0aebd9cdf1fd9fe70eaf9ce615218e273f9affdf7efb86ef83a9f63dbfffffcffeffdbbcdaf7f7cd8f746fbcbcb555abbfefabdd5f789af6ee3aedfd2d29fbdff1b4bf77431a9beb6bfb9de9a72dff5fe9df39b723dfd018dfe8a6e91f6eb65bd5aefeef4a74a8ffc5ecfed8feeaeb9b9643caef4ed6a6c39fd7ff72b1acb3306b3a06
    0x6a1befa5e0ef9d2fb47fbcd0aa1c49dae9aaf3e8d9197d5bcf17eea4adfe7ebb89fffff8ae5b33a3fb5b927b041478dffe7aefbddd8bb03aaaa64afbf30f31fe9bfbd657375b96476d8ad1cfeddfab657c3a9729531b9ff24fddd9c6ad2b1666fba1affdaace6417bf99ecfee0faeea99ab30bca6547bf96cf8b97ed9a75afb3306b3a06
    0x1f5ef2f3dff5efd9c77f7eeb87fdefdffe677ff79fdedfbef7feefffa7edf2af555bf7cfff70ddd36fbf7fefeb7fdfe5f77debff7a2b3ef997a6f56ff3bfdf7fefbf2dbefffefd7e7d6fe6fbfdee7f6af97b7d7fbdb3eefefcc597ffdfdbd5bbefeed75dea7efdfe7df3bee7fefefbcd93beb6ebfddb97f4f95ecf6efdc0feaa9def172
    i

private def ring4_1 (i : ℕ) : ℕ :=
  lookup18
    0x14f7bf0b7c9b632370e76f
    0x17f3e7fbbfdbdfffc102df
    0x1702edfd93ff1cfcc1064e
    0x7004004836600b4861800
    0x98c26200808409b0
    0xc106600000880521
    0x2012060400000301e400
    0x27330274008003100208
    0xc3fbb0b3c8090611006dc
    0x10c000502019200060a122
    0x20125608002000309c02
    0x410dadb43409cdc801004
    0x14822b83008c9a800008
    0x313002093040019810040
    0x11083101841308002001
    0xd0086841a610200a2000
    0x8082180002610400e4290
    0x80804506002d342004091
    i

private def ring4_2 (i : ℕ) : ℕ :=
  lookup18
    0x4800548a404000840920
    0x8800000a0200200000164
    0xb012006020220021e122
    0x3307221009980349c69b
    0x17f2ff22319d9f7f60c2df
    0x1713ed263115fc7506fa99
    0x6104800819604f824e847
    0x10c880d982720300c0e044
    0x114ca0d406724584910120
    0x7a3891162a119a00802
    0x184989d2cb06e2ca0005
    0x20398474ab44e24b1420
    0xce039d05c050066503750
    0x4280002288018265a1208
    0x72710000080403d0a1228
    0xf2710000050001d4a0790
    0x1e02862005508491000090
    0x110303099d50a49db50002
    i

private def ring4_3 (i : ℕ) : ℕ :=
  lookup18
    0xb0000200100001c081000
    0x10080024000c0000120000
    0x444002000400010c1800
    0x888a0004c104740101000
    0x84044140002300013400
    0x8a85241c802038210c000
    0x4701f936699800c201b0
    0xf500c20098d603c681047
    0xb0044000105481c460a4c
    0x6701c06068443200406d9
    0xf4304200110391d25436a
    0x13870400081c390130a8b2
    0x130b0404087a1301154021
    0x800e3d0407be4c025c886
    0x10c0a79eb67bccc2818f1c
    0x108ce39eba01ecc2b4714a
    0x10bc180bb2890b228bb96d
    0x670582606810b204a1c95
    i

private def ring4_4 (i : ℕ) : ℕ :=
  lookup18
    0x4b05a8b40a4bee123e493
    0x7bd805413bdc26dfe98
    0xf0918590fc0c13e9201b1
    0x10751adda082208a22e164
    0x184b01be3ee9d809de0b6f
    0x754a81c059c447c6d0846
    0x1988a40448006304191608
    0x10a05626c01b1fc3070db0
    0x28341f4f36cbedaa8f1b3
    0xf8ce1a9f8641cc69bf24c
    0x1084a470a426c0020e7090
    0xb4ba322b491c321444349
    0x10704429a3806018aa8d86
    0x14c45c0d0c7a03245eff31
    0x87cffe54d05a7c07464e7
    0x17424443f6081b17c18c6d
    0x1414054487f600c709c02
    0x9bffad64bac1cfd10e76c
    i

private def spoke4_1 (i : ℕ) : ℕ :=
  lookup18
    0x18c80400401bf34260e1b3
    0x30458f0c340bcdcb1e5b0
    0xf10a062c24c303000491
    0x1002adf910991c48471e4e
    0x700409c410400340211b0
    0x59c40200800c0c91
    0x2012c70260000389e121
    0x721047000800011e608
    0xc188809488010620004d4
    0x18c80400401bf34260e1b3
    0x10e0120628190000503d20
    0x430c88d4b40bcdcb08c06
    0x40458f0c040104600100c
    0x307820b10048c83010048
    0x302081192801311812041
    0xc10059402203280a0001
    0x8d829e841800060046290
    0x25d06024c3020e0201
    i

private def spoke4_2 (i : ℕ) : ℕ :=
  lookup18
    0x1104a0808c320584150800
    0x8c800542a604200840844
    0x8301200c000200021e046
    0x8315227029ba036827b9
    0x17c1f8002194077c290444
    0xe112040088630a663846
    0x1103a526b083f88d2212de
    0x16d8c8d903e407f8e40803
    0x184200d8400468451e164
    0x1104a0808c320584150800
    0x1fea00c3a9a7fb6a0807
    0x38700da6604200811425
    0xcc0005428ae44841b2370
    0x8c839d2748518400a2558
    0x30f10022800581b500020
    0x800000000d040204015b8
    0x112596200500848c4a0700
    0xf0185299800200cb50092
    i

private def spoke4_3 (i : ℕ) : ℕ :=
  lookup18
    0x4420000548004e1a4c
    0x1b080004010c001c1a1000
    0x104c4026000800011e1800
    0x8cce0024c1447411c0800
    0x80ca4410c106440112400
    0x82c56008802208211f400
    0x8ef53b8fe6b9b82d2c1b0
    0xf170dd93fe4f83caa11f7
    0x4504820088828202e1a0b
    0x4420000548004e1a4c
    0x933182607947a3d2145b3
    0x1cc40020090c001c15ebd8
    0x8c000400662a0025e893
    0x1b0be7d44801f7c13088a7
    0x18c0444ef6002802a4479a
    0x4c44000c7a200035fe56
    0x30fb950888e7e03fc827
    0x16cc402db4080002c1a5f8
    i

private def spoke4_4 (i : ℕ) : ℕ :=
  lookup18
    0x6331b7fb3c8003b8b1520
    0x4b7e70b14b703234e1a0b
    0xf0ea5d95bd37cfcffff29
    0x1f7c0284af42e1b4b0e0d5
    0x83e1b639e6bf883fcea0b
    0x1f1fa9a23b759c75b30329
    0x1edc0c184d9c2778741e4e
    0x928f222881b7cc71e1bb8
    0x122317d23377a119affc03
    0x6331b7fb3c8003b8b1520
    0x1f0845d95c42dcc49582dc
    0x1bcf075210b703234a33d9
    0x1b3be70b1711a339eececf
    0x4b41824affa633cf472b7
    0x1cb8a3e8417fa4e42a9bd6
    0x1f3ebba6bb0dbcd7b5e88a
    0x16030417be777b1bb1106f
    0x8feba8203d37cf1607b6e
    i

private def agree2 (i j : ℕ) : ℕ :=
  univ2 ^^^ ((spoke2_1 i ^^^ spoke2_1 j) ||| (spoke2_2 i ^^^ spoke2_2 j))

private def agree4 (i j : ℕ) : ℕ :=
  univ4 ^^^
    ((spoke4_1 i ^^^ spoke4_1 j) ||| (spoke4_2 i ^^^ spoke4_2 j) |||
     (spoke4_3 i ^^^ spoke4_3 j) ||| (spoke4_4 i ^^^ spoke4_4 j))

private def allowedN (i j : ℕ) : Bool :=
  if Nat.beq i 0 then Nat.beq j 9
  else if sideN i != sideN j then true
  else
    let d := if Nat.ble i j then j - i else 9 + j - i
    !(Nat.beq d 0) && !(Nat.beq d 1) && !(Nat.beq d 2) && !(Nat.beq d 7) && !(Nat.beq d 8)

private def costN (i j : ℕ) : ℕ :=
  if sideN i == sideN j then 0 else 1

private def eraseNat (x : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: ys => if Nat.beq y x then ys else y :: eraseNat x ys

private def check4 (acc : List (ℕ × ℕ)) : ℕ :=
  acc.foldl (fun z p => z &&& agree4 p.1 p.2) univ4

private def scan : ℕ → List ℕ → ℕ → ℕ → Bool → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _, _, _, _, _ => false
  | _ + 1, [], b, _, _, z2, acc =>
      !(Nat.beq b 0) || !(Nat.beq z2 0) || !(Nat.beq (check4 acc) 0)
  | n + 1, i :: l, b, nL, crossed, z2, acc =>
      if Nat.blt nL b then true
      else l.all fun j =>
        !allowedN i j ||
          let cross := sideN i != sideN j
          if !crossed && cross && !(Nat.ble j 13) then true
          else
            let dnL := (if sideN i then 1 else 0) + (if sideN j then 1 else 0)
            scan n (eraseNat j l) (b - costN i j) (nL - dnL) (crossed || cross)
              (z2 &&& agree2 i j) ((i, j) :: acc)

private theorem valid2 : ∀ i : Port,
    (ring2_1 i.val ||| ring2_2 i.val) = univ2 ∧
    (spoke2_1 i.val ||| spoke2_2 i.val) = univ2 ∧
    spoke2_1 i.val = (ring2_1 i.val ^^^ ring2_1 (prv i).val) ∧
    spoke2_2 i.val = (ring2_2 i.val ^^^ ring2_2 (prv i).val) := by
  decide +kernel

private theorem valid4 : ∀ i : Port,
    (((ring4_1 i.val ||| ring4_2 i.val) ||| ring4_3 i.val) ||| ring4_4 i.val) = univ4 ∧
    (((spoke4_1 i.val ||| spoke4_2 i.val) ||| spoke4_3 i.val) ||| spoke4_4 i.val) = univ4 ∧
    spoke4_1 i.val = (ring4_1 i.val ^^^ ring4_1 (prv i).val) ∧
    spoke4_2 i.val = (ring4_2 i.val ^^^ ring4_2 (prv i).val) ∧
    spoke4_3 i.val = (ring4_3 i.val ^^^ ring4_3 (prv i).val) ∧
    spoke4_4 i.val = (ring4_4 i.val ^^^ ring4_4 (prv i).val) := by
  decide +kernel

private def degAt (r : ℕ → ℕ) (k : ℕ) (i : Port) : ℕ :=
  ((r i.val).testBit k).toNat + ((r (prv i).val).testBit k).toNat +
    (((r i.val).testBit k) ^^ ((r (prv i).val).testBit k)).toNat

private def budget4Check : Bool :=
  (List.range 85).all fun k =>
    Nat.ble
      ((List.finRange 18).foldl
        (fun acc i =>
          acc + degAt ring4_1 k i + degAt ring4_2 k i + degAt ring4_3 k i + degAt ring4_4 k i) 0)
      74

private theorem budget4_ok : budget4Check = true := by
  decide +kernel

private theorem univ4_lt : univ4 < 2 ^ 85 := by
  decide +kernel

private theorem testBit_univ4_lt (k : ℕ) (hk : univ4.testBit k = true) : k < 85 := by
  by_contra hge
  have hlt : univ4 < 2 ^ k := lt_of_lt_of_le univ4_lt (Nat.pow_le_pow_right (by decide) (by omega))
  have hf := Nat.testBit_lt_two_pow hlt
  rw [hf] at hk
  cases hk

private theorem foldl_add_eq_sum {α : Type} (f : α → ℕ) (l : List α) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private theorem budget4_sum (k : ℕ) (hk : univ4.testBit k = true) :
    ∑ i : Port, (degAt ring4_1 k i + degAt ring4_2 k i + degAt ring4_3 k i + degAt ring4_4 k i) ≤ 74 := by
  have hklt : k < 85 := testBit_univ4_lt k hk
  have hall := (List.all_eq_true.mp budget4_ok) k (List.mem_range.mpr hklt)
  have hble :
      (List.finRange 18).foldl
        (fun acc i =>
          acc + degAt ring4_1 k i + degAt ring4_2 k i + degAt ring4_3 k i + degAt ring4_4 k i) 0 ≤ 74 :=
    Nat.ble_eq.mp hall
  have hfold :
      (List.finRange 18).foldl
        (fun acc i =>
          acc + degAt ring4_1 k i + degAt ring4_2 k i + degAt ring4_3 k i + degAt ring4_4 k i) 0 =
      ∑ i : Port, (degAt ring4_1 k i + degAt ring4_2 k i + degAt ring4_3 k i + degAt ring4_4 k i) := by
    have heq :
        (fun acc (i : Port) =>
          acc + degAt ring4_1 k i + degAt ring4_2 k i + degAt ring4_3 k i + degAt ring4_4 k i) =
        (fun acc (i : Port) =>
          acc + (degAt ring4_1 k i + degAt ring4_2 k i + degAt ring4_3 k i + degAt ring4_4 k i)) := by
      funext acc i; omega
    rw [heq, foldl_add_eq_sum, Nat.zero_add, ← Fin.sum_univ_def]
  omega

set_option maxHeartbeats 4000000 in
private theorem test_1_4 :
    scan 8 [2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17] 3 6 false
      ((univ2 &&& agree2 0 9) &&& agree2 1 4) [(1, 4), (0, 9)] = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem test_1_5 :
    scan 8 [2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17] 3 6 false
      ((univ2 &&& agree2 0 9) &&& agree2 1 5) [(1, 5), (0, 9)] = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem test_1_6 :
    scan 8 [2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17] 3 6 false
      ((univ2 &&& agree2 0 9) &&& agree2 1 6) [(1, 6), (0, 9)] = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem test_1_7 :
    scan 8 [2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17] 3 6 false
      ((univ2 &&& agree2 0 9) &&& agree2 1 7) [(1, 7), (0, 9)] = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem test_1_10 :
    scan 8 [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] 2 7 true
      ((univ2 &&& agree2 0 9) &&& agree2 1 10) [(1, 10), (0, 9)] = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem test_1_11 :
    scan 8 [2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17] 2 7 true
      ((univ2 &&& agree2 0 9) &&& agree2 1 11) [(1, 11), (0, 9)] = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem test_1_12 :
    scan 8 [2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17] 2 7 true
      ((univ2 &&& agree2 0 9) &&& agree2 1 12) [(1, 12), (0, 9)] = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem test_1_13 :
    scan 8 [2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17] 2 7 true
      ((univ2 &&& agree2 0 9) &&& agree2 1 13) [(1, 13), (0, 9)] = true := by
  decide +kernel

private theorem test_after_09 :
    scan 9 [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17] 3 8 false
      (univ2 &&& agree2 0 9) [(0, 9)] = true := by
  rw [scan]
  have hlt : Nat.blt 8 3 = false := by decide
  rw [hlt, if_neg Bool.false_ne_true, List.all_eq_true]
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · rw [Bool.or_eq_true]; exact Or.inr test_1_4
  · rw [Bool.or_eq_true]; exact Or.inr test_1_5
  · rw [Bool.or_eq_true]; exact Or.inr test_1_6
  · rw [Bool.or_eq_true]; exact Or.inr test_1_7
  · decide
  · rw [Bool.or_eq_true]; exact Or.inr test_1_10
  · rw [Bool.or_eq_true]; exact Or.inr test_1_11
  · rw [Bool.or_eq_true]; exact Or.inr test_1_12
  · rw [Bool.or_eq_true]; exact Or.inr test_1_13
  · decide
  · decide
  · decide
  · decide

private theorem eraseNat_sublist (x : ℕ) (l : List ℕ) : (eraseNat x l).Sublist l := by
  induction l with
  | nil => simp [eraseNat]
  | cons a t ih =>
    unfold eraseNat
    by_cases h : Nat.beq a x = true
    · rw [if_pos h]; exact List.Sublist.cons a (List.Sublist.refl t)
    · rw [if_neg h]; exact List.Sublist.cons_cons a ih

private theorem mem_eraseNat_iff {x y : ℕ} {l : List ℕ} (hd : l.Nodup) :
    y ∈ eraseNat x l ↔ y ≠ x ∧ y ∈ l := by
  induction l with
  | nil => simp [eraseNat]
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hd
    unfold eraseNat
    by_cases h : Nat.beq a x = true
    · rw [if_pos h]
      have heq : a = x := Nat.eq_of_beq_eq_true h
      subst heq
      simp only [List.mem_cons]
      constructor
      · intro hyt
        exact ⟨fun hy => ha (hy ▸ hyt), Or.inr hyt⟩
      · rintro ⟨hyx, rfl | hyt⟩
        · exact absurd rfl hyx
        · exact hyt
    · rw [if_neg h]
      have hne : a ≠ x := fun he => h (Nat.beq_eq.mpr he)
      simp only [List.mem_cons, ih ht]
      constructor
      · rintro (rfl | ⟨hyx, hyt⟩)
        · exact ⟨hne, Or.inl rfl⟩
        · exact ⟨hyx, Or.inr hyt⟩
      · rintro ⟨hyx, rfl | hyt⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hyx, hyt⟩

private theorem count_filter_eraseNat (p : ℕ → Bool) {x : ℕ} {l : List ℕ}
    (hd : l.Nodup) (hx : x ∈ l) :
    ((eraseNat x l).filter p).length + (if p x then 1 else 0) = (l.filter p).length := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    obtain ⟨_, ht⟩ := List.nodup_cons.mp hd
    unfold eraseNat
    by_cases h : Nat.beq a x = true
    · rw [if_pos h]
      have heq : a = x := Nat.eq_of_beq_eq_true h
      subst heq
      simp only [List.filter_cons]
      cases p a <;> simp
    · rw [if_neg h]
      have hne : a ≠ x := fun he => h (Nat.beq_eq.mpr he)
      have hxt : x ∈ t := (List.mem_cons.mp hx).resolve_left hne.symm
      have hih := ih ht hxt
      simp only [List.filter_cons]
      cases p a <;> simp <;> omega

private theorem foldl_land_testBit (acc : List (ℕ × ℕ)) (init k : ℕ) :
    (acc.foldl (fun z p => z &&& agree4 p.1 p.2) init).testBit k = true ↔
      init.testBit k = true ∧ ∀ p ∈ acc, (agree4 p.1 p.2).testBit k = true := by
  induction acc generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_and, Bool.and_eq_true, List.mem_cons]
    constructor
    · rintro ⟨⟨hi, ha⟩, ht⟩
      refine ⟨hi, fun p hp => ?_⟩
      rcases hp with rfl | hp
      · exact ha
      · exact ht p hp
    · rintro ⟨hi, hall⟩
      exact ⟨⟨hi, hall a (Or.inl rfl)⟩, fun p hp => hall p (Or.inr hp)⟩

private theorem agree2_symm (a b : ℕ) : agree2 a b = agree2 b a := by
  unfold agree2
  rw [Nat.xor_comm (spoke2_1 a), Nat.xor_comm (spoke2_2 a)]

private theorem agree4_symm (a b : ℕ) : agree4 a b = agree4 b a := by
  unfold agree4
  rw [Nat.xor_comm (spoke4_1 a), Nat.xor_comm (spoke4_2 a),
      Nat.xor_comm (spoke4_3 a), Nat.xor_comm (spoke4_4 a)]

private def crossingL (mN : ℕ → ℕ) (l : List ℕ) : Finset ℕ :=
  l.toFinset.filter fun i => sideN i = true ∧ sideN (mN i) = false

private theorem crossingL_card_le_filter (mN : ℕ → ℕ) (l : List ℕ) :
    (crossingL mN l).card ≤ (l.filter sideN).length := by
  have hsub : crossingL mN l ⊆ (l.filter sideN).toFinset := by
    intro x hx
    obtain ⟨hxl, hxs, _⟩ := mem_filter.mp hx
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp hxl, hxs⟩)
  exact (card_le_card hsub).trans (List.toFinset_card_le _)

private theorem drop_pair_L (mN : ℕ → ℕ) (hm : Function.Involutive mN)
    (i : ℕ) (l : List ℕ) (hd : (i :: l).Nodup) :
    (crossingL mN (i :: l)).card ≤ (crossingL mN (eraseNat (mN i) l)).card + costN i (mN i) := by
  let S := crossingL mN (eraseNat (mN i) l)
  have hi_nodup := List.nodup_cons.mp hd
  have keep (x : ℕ) (hx : x ∈ crossingL mN (i :: l)) (hi : x ≠ i) (hj : x ≠ mN i) : x ∈ S := by
    obtain ⟨ha, hb⟩ := mem_filter.mp hx
    have hxl := (List.mem_cons.mp (List.mem_toFinset.mp ha)).resolve_left hi
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr ((mem_eraseNat_iff hi_nodup.2).mpr ⟨hj, hxl⟩), hb⟩
  by_cases he : sideN i = sideN (mN i)
  · simp only [costN, he, beq_self_eq_true, ↓reduceIte, Nat.add_zero]
    apply card_le_card
    intro x hx
    have h := (mem_filter.mp hx).2
    apply keep x hx
    · intro hxi; subst hxi; exact (fun h => Bool.noConfusion h) (h.1.symm.trans (he.trans h.2))
    · intro hxm; subst hxm; rw [hm] at h; exact (fun h => Bool.noConfusion h) (h.1.symm.trans (he.symm.trans h.2))
  · have hc : costN i (mN i) = 1 := by simp [costN, he]
    rw [hc]
    by_cases hsi : sideN i = true
    · have hsm : sideN (mN i) = false := by
        cases h : sideN (mN i)
        · rfl
        · exact (he (hsi.trans h.symm)).elim
      have sub : crossingL mN (i :: l) ⊆ insert i S := by
        intro x hx
        by_cases hxi : x = i
        · exact mem_insert.mpr (Or.inl hxi)
        · apply mem_insert.mpr; right
          apply keep x hx hxi
          intro hxm; subst hxm
          have h := (mem_filter.mp hx).2.1
          rw [hsm] at h; cases h
      exact (card_le_card sub).trans (card_insert_le _ _)
    · have hsi' : sideN i = false := Bool.eq_false_iff.mpr hsi
      have sub : crossingL mN (i :: l) ⊆ insert (mN i) S := by
        intro x hx
        by_cases hxm : x = mN i
        · exact mem_insert.mpr (Or.inl hxm)
        · apply mem_insert.mpr; right
          apply keep x hx _ hxm
          intro hxi; subst hxi
          have h := (mem_filter.mp hx).2.1
          rw [hsi'] at h; cases h
      exact (card_le_card sub).trans (card_insert_le _ _)

private theorem sound (mN : ℕ → ℕ) (hm : Function.Involutive mN)
    (hn : ∀ i, i < 18 → mN i ≠ i)
    (ha : ∀ i, i < 18 → allowedN i (mN i) = true)
    (n : ℕ) (l : List ℕ) (b nL : ℕ) (crossed : Bool) (z2 : ℕ) (acc : List (ℕ × ℕ))
    (hl18 : ∀ x ∈ l, x < 18)
    (hd : l.Nodup)
    (hsort : l.Pairwise (· < ·))
    (hc : ∀ x ∈ l, mN x ∈ l)
    (hb : b ≤ (crossingL mN l).card)
    (hnL : (l.filter sideN).length = nL)
    (hcr : crossed = false → ∀ x ∈ l, sideN x = true → sideN (mN x) = false →
      (∀ y ∈ l, y < x → sideN y = true → sideN (mN y) = true) → mN x ≤ 13)
    (hacc : ∀ x < 18, x ∉ l → (x, mN x) ∈ acc ∨ (mN x, x) ∈ acc)
    (ok : scan n l b nL crossed z2 acc = true) :
    (∃ k, z2.testBit k = true ∧ ∀ x ∈ l, (agree2 x (mN x)).testBit k = true) ∨
    (∃ k, univ4.testBit k = true ∧ ∀ x < 18, (agree4 x (mN x)).testBit k = true) := by
  induction n generalizing l b nL crossed z2 acc with
  | zero => simp [scan] at ok
  | succ n ih =>
    cases l with
    | nil =>
      have hb0 : b = 0 := by
        simp [crossingL] at hb
        omega
      have hbeq0 : Nat.beq 0 0 = true := rfl
      simp only [scan, hb0, hbeq0, Bool.not_true, Bool.false_or, Bool.or_eq_true,
        Bool.not_eq_true'] at ok
      rcases ok with hz2 | hch
      · have hne : z2 ≠ 0 := fun h => by rw [h] at hz2; cases hz2
        have hex : ∃ k, z2.testBit k = true := by
          by_contra! hall
          apply hne
          apply Nat.eq_of_testBit_eq
          intro k
          simpa using hall k
        obtain ⟨k, hk⟩ := hex
        exact Or.inl ⟨k, hk, fun _ h => absurd h List.not_mem_nil⟩
      · have hne : check4 acc ≠ 0 := fun h => by rw [h] at hch; cases hch
        have hex : ∃ k, (check4 acc).testBit k = true := by
          by_contra! hall
          apply hne
          apply Nat.eq_of_testBit_eq
          intro k
          simpa using hall k
        obtain ⟨k, hk⟩ := hex
        rw [check4, foldl_land_testBit] at hk
        refine Or.inr ⟨k, hk.1, fun x hx => ?_⟩
        rcases hacc x hx List.not_mem_nil with h1 | h2
        · exact hk.2 (x, mN x) h1
        · rw [agree4_symm]
          exact hk.2 (mN x, x) h2
    | cons i l =>
      have hnb : Nat.blt nL b = false := by
        by_contra h
        have hlt : nL < b := Nat.blt_eq.mp (Bool.eq_true_of_not_eq_false h)
        have hle := hb.trans (crossingL_card_le_filter mN (i :: l))
        omega
      rw [scan, hnb, if_neg Bool.false_ne_true, List.all_eq_true] at ok
      have hi18 : i < 18 := hl18 i (List.mem_cons_self)
      have hi_nodup := List.nodup_cons.mp hd
      have hi_sort := List.pairwise_cons.mp hsort
      have hj : mN i ∈ l := (List.mem_cons.mp (hc i List.mem_cons_self)).resolve_left (hn i hi18)
      have step := ok (mN i) hj
      have hai : allowedN i (mN i) = true := ha i hi18
      simp only [hai, Bool.not_true, Bool.false_or] at step
      have hguard : (!crossed && (sideN i != sideN (mN i)) && !(Nat.ble (mN i) 13)) = false := by
        cases hcb : crossed
        · cases hdiff : (sideN i != sideN (mN i))
          · simp
          · have hilt : i < mN i := hi_sort.1 (mN i) hj
            have hsi : sideN i = true := by
              by_contra hsf
              have h9i : 9 ≤ i := by
                by_contra hlt9
                exact hsf (Nat.blt_eq.mpr (by omega))
              have hsmf : sideN (mN i) = false :=
                Bool.eq_false_iff.mpr fun h => by have := Nat.blt_eq.mp h; omega
              have hsif : sideN i = false := Bool.eq_false_iff.mpr hsf
              rw [hsif, hsmf] at hdiff
              simp at hdiff
            have hsm : sideN (mN i) = false := by
              cases h : sideN (mN i)
              · rfl
              · rw [hsi, h] at hdiff; simp at hdiff
            have hle13 : mN i ≤ 13 :=
              hcr hcb i List.mem_cons_self hsi hsm fun y hy hlt _ => by
                rcases List.mem_cons.mp hy with rfl | hyl
                · exact absurd rfl (Nat.ne_of_lt hlt)
                · exact absurd (hi_sort.1 y hyl) (Nat.not_lt.mpr hlt.le)
            have hble : Nat.ble (mN i) 13 = true := Nat.ble_eq.mpr hle13
            simp [hble]
        · simp
      rw [hguard, if_neg Bool.false_ne_true] at step
      have hsub := eraseNat_sublist (mN i) l
      have hl18' : ∀ x ∈ eraseNat (mN i) l, x < 18 :=
        fun x hx => hl18 x (List.mem_cons_of_mem i (hsub.subset hx))
      have hd' : (eraseNat (mN i) l).Nodup := hi_nodup.2.sublist hsub
      have hsort' : (eraseNat (mN i) l).Pairwise (· < ·) := hi_sort.2.sublist hsub
      have hc' : ∀ x ∈ eraseNat (mN i) l, mN x ∈ eraseNat (mN i) l := by
        intro x hx
        obtain ⟨hne, hxl⟩ := (mem_eraseNat_iff hi_nodup.2).mp hx
        have hmi : mN x ≠ i := fun h => hne ((hm x).symm.trans (congrArg mN h))
        exact (mem_eraseNat_iff hi_nodup.2).mpr
          ⟨fun h => hi_nodup.1 (hm.injective h ▸ hxl),
           (List.mem_cons.mp (hc x (List.mem_cons_of_mem i hxl))).resolve_left hmi⟩
      have hb' : b - costN i (mN i) ≤ (crossingL mN (eraseNat (mN i) l)).card :=
        Nat.sub_le_iff_le_add.mpr (hb.trans (drop_pair_L mN hm i l hd))
      have hnL' : ((eraseNat (mN i) l).filter sideN).length =
          nL - ((if sideN i then 1 else 0) + (if sideN (mN i) then 1 else 0)) := by
        have h1 := count_filter_eraseNat sideN hi_nodup.2 hj
        have h2 : ((i :: l).filter sideN).length = (l.filter sideN).length + (if sideN i then 1 else 0) := by
          simp only [List.filter_cons]
          cases sideN i <;> simp
        omega
      have hcr' : (crossed || (sideN i != sideN (mN i))) = false →
          ∀ x ∈ eraseNat (mN i) l, sideN x = true → sideN (mN x) = false →
          (∀ y ∈ eraseNat (mN i) l, y < x → sideN y = true → sideN (mN y) = true) →
          mN x ≤ 13 := by
        intro hor x hx hxs hxm hmin
        rw [Bool.or_eq_false_iff] at hor
        obtain ⟨hcb, hsame⟩ := hor
        have hseq : sideN i = sideN (mN i) := by
          revert hsame
          cases sideN i <;> cases sideN (mN i) <;> decide
        apply hcr hcb x (List.mem_cons_of_mem i (hsub.subset hx)) hxs hxm
        intro y hy hyx hys
        rcases List.mem_cons.mp hy with rfl | hyl
        · rw [← hseq]; exact hys
        · by_cases hym : y = mN i
          · subst hym
            rw [hm, hseq]; exact hys
          · exact hmin y ((mem_eraseNat_iff hi_nodup.2).mpr ⟨hym, hyl⟩) hyx hys
      have hacc' : ∀ x < 18, x ∉ eraseNat (mN i) l →
          (x, mN x) ∈ (i, mN i) :: acc ∨ (mN x, x) ∈ (i, mN i) :: acc := by
        intro x hx hxn
        by_cases hxi : x = i
        · subst hxi; exact Or.inl List.mem_cons_self
        by_cases hxm : x = mN i
        · subst hxm; rw [hm]; exact Or.inr List.mem_cons_self
        have hxnil : x ∉ i :: l := by
          intro hmem
          have hxl := (List.mem_cons.mp hmem).resolve_left hxi
          exact hxn ((mem_eraseNat_iff hi_nodup.2).mpr ⟨hxm, hxl⟩)
        rcases hacc x hx hxnil with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      rcases ih _ _ _ _ _ _ hl18' hd' hsort' hc' hb' hnL' hcr' hacc' step with
        ⟨k, hk, rest⟩ | hr
      · rw [Nat.testBit_and, Bool.and_eq_true] at hk
        refine Or.inl ⟨k, hk.1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxl
        · exact hk.2
        by_cases hxm : x = mN i
        · rw [hxm, hm, agree2_symm]
          exact hk.2
        · exact rest x ((mem_eraseNat_iff hi_nodup.2).mpr ⟨hxm, hxl⟩)
      · exact Or.inr hr

private theorem chosen (m : Port → Port) (hm : Function.Involutive m)
    (hn : ∀ i, m i ≠ i)
    (hm0 : m ⟨0, by decide⟩ = ⟨9, by decide⟩)
    (ha : ∀ i : Port, allowedN i.val (m i).val = true)
    (hb : 4 ≤ (crossingL (fun x => if h : x < 18 then (m ⟨x, h⟩).val else x) portsN).card)
    (hfirst : ∀ x : Port, side x = true → x.val ≠ 0 → side (m x) = false →
      (∀ y : Port, y.val ≠ 0 → y.val < x.val → side y = true → side (m y) = true) →
      (m x).val ≤ 13) :
    (∃ r s : Port → Bool,
      (∀ i, (r i || s i) = true) ∧
      (∀ i, ((r i ^^ r (prv i)) || (s i ^^ s (prv i))) = true) ∧
      (∀ i, (r i ^^ r (prv i)) = (r (m i) ^^ r (prv (m i)))) ∧
      (∀ i, (s i ^^ s (prv i)) = (s (m i) ^^ s (prv (m i))))) ∨
    (∃ r1 r2 r3 r4 : Port → Bool,
      (∀ i, (((r1 i || r2 i) || r3 i) || r4 i) = true) ∧
      (∀ i, ((((r1 i ^^ r1 (prv i)) || (r2 i ^^ r2 (prv i))) ||
              (r3 i ^^ r3 (prv i))) || (r4 i ^^ r4 (prv i))) = true) ∧
      (∀ i, (r1 i ^^ r1 (prv i)) = (r1 (m i) ^^ r1 (prv (m i)))) ∧
      (∀ i, (r2 i ^^ r2 (prv i)) = (r2 (m i) ^^ r2 (prv (m i)))) ∧
      (∀ i, (r3 i ^^ r3 (prv i)) = (r3 (m i) ^^ r3 (prv (m i)))) ∧
      (∀ i, (r4 i ^^ r4 (prv i)) = (r4 (m i) ^^ r4 (prv (m i)))) ∧
      ∑ i : Port,
        (((r1 i).toNat + (r1 (prv i)).toNat + (r1 i ^^ r1 (prv i)).toNat) +
         ((r2 i).toNat + (r2 (prv i)).toNat + (r2 i ^^ r2 (prv i)).toNat) +
         ((r3 i).toNat + (r3 (prv i)).toNat + (r3 i ^^ r3 (prv i)).toNat) +
         ((r4 i).toNat + (r4 (prv i)).toNat + (r4 i ^^ r4 (prv i)).toNat)) ≤ 74) := by
  let mN (x : ℕ) : ℕ := if h : x < 18 then (m ⟨x, h⟩).val else x
  have hmN_val (i : Port) : mN i.val = (m i).val := by simp [mN, i.isLt]
  have hmN_lt (x : ℕ) (hx : x < 18) : mN x < 18 := by simp [mN, hx]
  have hmN_inv : Function.Involutive mN := by
    intro x
    by_cases hx : x < 18
    · simp only [mN, hx, ↓reduceDIte, Fin.is_lt, Fin.eta]
      rw [hm]
    · simp [mN, hx]
  have hmN_ne (x : ℕ) (hx : x < 18) : mN x ≠ x := by
    simp only [mN, hx, ↓reduceDIte]
    exact fun h => hn ⟨x, hx⟩ (Fin.ext h)
  have hmN_a (x : ℕ) (hx : x < 18) : allowedN x (mN x) = true := by
    simp only [mN, hx, ↓reduceDIte]
    exact ha ⟨x, hx⟩
  have hmN0 : mN 0 = 9 := by
    simpa [mN] using congrArg Fin.val hm0
  have hmN9 : mN 9 = 0 := by
    rw [← hmN0, hmN_inv]
  let l0 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17]
  have hl0_sub : ∀ x, x ∈ l0 ↔ x < 18 ∧ x ≠ 0 ∧ x ≠ 9 := by
    intro x
    simp only [l0, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hl0_18 : ∀ x ∈ l0, x < 18 := fun x hx => ((hl0_sub x).mp hx).1
  have hl0_nd : l0.Nodup := by decide
  have hl0_sort : l0.Pairwise (· < ·) := by decide
  have hl0_cl : ∀ x ∈ l0, mN x ∈ l0 := by
    intro x hx
    obtain ⟨hx18, hx0, hx9⟩ := (hl0_sub x).mp hx
    refine (hl0_sub (mN x)).mpr ⟨hmN_lt x hx18, ?_, ?_⟩
    · intro h; exact hx9 ((hmN_inv x).symm.trans (by rw [h, hmN0]))
    · intro h; exact hx0 ((hmN_inv x).symm.trans (by rw [h, hmN9]))
  have hl0_b : 3 ≤ (crossingL mN l0).card := by
    have hdrop := drop_pair_L mN hmN_inv 0 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] (by decide)
    have her : eraseNat (mN 0) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] = l0 := by
      rw [hmN0]; decide
    have hcost : costN 0 (mN 0) = 1 := by rw [hmN0]; decide
    rw [her, hcost] at hdrop
    change 4 ≤ (crossingL mN (0 :: [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17])).card at hb
    omega
  have hl0_nL : (l0.filter sideN).length = 8 := by decide
  have hl0_cr : false = false → ∀ x ∈ l0, sideN x = true → sideN (mN x) = false →
      (∀ y ∈ l0, y < x → sideN y = true → sideN (mN y) = true) → mN x ≤ 13 := by
    intro _ x hx hxs hxm hmin
    obtain ⟨hx18, hx0, _⟩ := (hl0_sub x).mp hx
    have hxm' : side (m ⟨x, hx18⟩) = false := by
      change sideN (m ⟨x, hx18⟩).val = false
      rw [← hmN_val ⟨x, hx18⟩]
      exact hxm
    have h1 := hfirst ⟨x, hx18⟩ hxs hx0 hxm'
      (fun y hy0 hyx hys => by
        have hyl0 : y.val ∈ l0 := (hl0_sub y.val).mpr
          ⟨y.isLt, hy0, fun hy9 => by
            have : sideN y.val = false := by rw [hy9]; decide
            exact Bool.noConfusion (hys.symm.trans this)⟩
        change sideN (m y).val = true
        rw [← hmN_val y]
        exact hmin y.val hyl0 hyx hys)
    rw [hmN_val ⟨x, hx18⟩]
    exact h1
  have hl0_acc : ∀ x < 18, x ∉ l0 → (x, mN x) ∈ [(0, 9)] ∨ (mN x, x) ∈ [(0, 9)] := by
    intro x hx hxn
    have hcases : x = 0 ∨ x = 9 := by
      by_contra h
      push Not at h
      exact hxn ((hl0_sub x).mpr ⟨hx, h.1, h.2⟩)
    rcases hcases with rfl | rfl
    · exact Or.inl (by simp [hmN0])
    · exact Or.inr (by simp [hmN9])
  rcases sound mN hmN_inv hmN_ne hmN_a 9 l0 3 8 false (univ2 &&& agree2 0 9) [(0, 9)]
      hl0_18 hl0_nd hl0_sort hl0_cl hl0_b hl0_nL hl0_cr hl0_acc test_after_09 with
      ⟨k, hk, hall⟩ | ⟨k, hk, hall⟩
  · rw [Nat.testBit_and, Bool.and_eq_true] at hk
    have hfull : ∀ i : Port, (agree2 i.val (m i).val).testBit k = true := by
      intro i
      rw [← hmN_val]
      by_cases hi0 : i.val = 0
      · rw [hi0, hmN0]; exact hk.2
      by_cases hi9 : i.val = 9
      · rw [hi9, hmN9, agree2_symm]; exact hk.2
      exact hall i.val ((hl0_sub i.val).mpr ⟨i.isLt, hi0, hi9⟩)
    have compat (i : Port) :
        (spoke2_1 i.val).testBit k = (spoke2_1 (m i).val).testBit k ∧
        (spoke2_2 i.val).testBit k = (spoke2_2 (m i).val).testBit k := by
      have e := hfull i
      simp only [agree2, Nat.testBit_xor, Nat.testBit_or, hk.1] at e
      generalize (spoke2_1 i.val).testBit k = a, (spoke2_1 (m i).val).testBit k = b,
        (spoke2_2 i.val).testBit k = c, (spoke2_2 (m i).val).testBit k = d at e ⊢
      revert e
      exact (by decide : ∀ a b c d : Bool, (true ^^ ((a ^^ b) || (c ^^ d))) = true →
        a = b ∧ c = d) a b c d
    refine Or.inl ⟨fun i => (ring2_1 i.val).testBit k, fun i => (ring2_2 i.val).testBit k, ?_, ?_, ?_, ?_⟩
    · intro i; rw [← Nat.testBit_or, (valid2 i).1, hk.1]
    · intro i
      rw [← Nat.testBit_xor, ← Nat.testBit_xor, ← (valid2 i).2.2.1, ← (valid2 i).2.2.2,
          ← Nat.testBit_or, (valid2 i).2.1, hk.1]
    · intro i
      rw [← Nat.testBit_xor, ← Nat.testBit_xor, ← (valid2 i).2.2.1, ← (valid2 (m i)).2.2.1]
      exact (compat i).1
    · intro i
      rw [← Nat.testBit_xor, ← Nat.testBit_xor, ← (valid2 i).2.2.2, ← (valid2 (m i)).2.2.2]
      exact (compat i).2
  · have compat4 (i : Port) :
        (spoke4_1 i.val).testBit k = (spoke4_1 (m i).val).testBit k ∧
        (spoke4_2 i.val).testBit k = (spoke4_2 (m i).val).testBit k ∧
        (spoke4_3 i.val).testBit k = (spoke4_3 (m i).val).testBit k ∧
        (spoke4_4 i.val).testBit k = (spoke4_4 (m i).val).testBit k := by
      have e := hall i.val i.isLt
      rw [hmN_val] at e
      simp only [agree4, Nat.testBit_xor, Nat.testBit_or, hk] at e
      generalize (spoke4_1 i.val).testBit k = a1, (spoke4_1 (m i).val).testBit k = b1,
        (spoke4_2 i.val).testBit k = a2, (spoke4_2 (m i).val).testBit k = b2,
        (spoke4_3 i.val).testBit k = a3, (spoke4_3 (m i).val).testBit k = b3,
        (spoke4_4 i.val).testBit k = a4, (spoke4_4 (m i).val).testBit k = b4 at e ⊢
      revert e
      exact (by decide : ∀ a1 b1 a2 b2 a3 b3 a4 b4 : Bool,
        (true ^^ ((((a1 ^^ b1) || (a2 ^^ b2)) || (a3 ^^ b3)) || (a4 ^^ b4))) = true →
        a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4) a1 b1 a2 b2 a3 b3 a4 b4
    refine Or.inr
      ⟨fun i => (ring4_1 i.val).testBit k, fun i => (ring4_2 i.val).testBit k,
       fun i => (ring4_3 i.val).testBit k, fun i => (ring4_4 i.val).testBit k,
       ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [← Nat.testBit_or, ← Nat.testBit_or, ← Nat.testBit_or, (valid4 i).1, hk]
    · intro i
      rw [← Nat.testBit_xor, ← Nat.testBit_xor, ← Nat.testBit_xor, ← Nat.testBit_xor,
          ← (valid4 i).2.2.1, ← (valid4 i).2.2.2.1, ← (valid4 i).2.2.2.2.1, ← (valid4 i).2.2.2.2.2,
          ← Nat.testBit_or, ← Nat.testBit_or, ← Nat.testBit_or, (valid4 i).2.1, hk]
    · intro i
      rw [← Nat.testBit_xor, ← Nat.testBit_xor, ← (valid4 i).2.2.1, ← (valid4 (m i)).2.2.1]
      exact (compat4 i).1
    · intro i
      rw [← Nat.testBit_xor, ← Nat.testBit_xor, ← (valid4 i).2.2.2.1, ← (valid4 (m i)).2.2.2.1]
      exact (compat4 i).2.1
    · intro i
      rw [← Nat.testBit_xor, ← Nat.testBit_xor, ← (valid4 i).2.2.2.2.1, ← (valid4 (m i)).2.2.2.2.1]
      exact (compat4 i).2.2.1
    · intro i
      rw [← Nat.testBit_xor, ← Nat.testBit_xor, ← (valid4 i).2.2.2.2.2, ← (valid4 (m i)).2.2.2.2.2]
      exact (compat4 i).2.2.2
    · exact budget4_sum k hk

private theorem rot (i : Port) :
    nxt (prv i) = i ∧ prv (nxt i) = i ∧ nxt i ≠ prv i ∧
    side (nxt i) = side i ∧ side (prv i) = side i := by
  revert i
  decide +kernel

private theorem indexCycle {V : Type} {F : SimpleGraph V} {u : V}
    (p : F.Walk u u) (hp : p.IsCycle) (hl : p.length = 9) :
    ∃ f : Fin 9 ↪ V, (∀ x, x ∈ p.toSubgraph.verts ↔ ∃ i, f i = x) ∧
      ∀ i, F.Adj (f i) (f (i + 1)) := by
  let f : Fin 9 ↪ V := ⟨fun i => p.getVert i.val, by
    intro i j h
    apply Fin.ext
    apply hp.getVert_injOn' _ _ h
    · change i.val ≤ p.length - 1; omega
    · change j.val ≤ p.length - 1; omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro x
    rw [Walk.mem_verts_toSubgraph]
    constructor
    · intro hx
      obtain ⟨i, hi, hb⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      by_cases h : i < 9
      · exact ⟨⟨i, h⟩, hi⟩
      have he : i = p.length := by omega
      refine ⟨0, ?_⟩
      change p.getVert 0 = x
      simpa [he] using hi
    · rintro ⟨i, rfl⟩
      exact Walk.getVert_mem_support p _
  · intro i
    have he : f (i + 1) = p.getVert (i.val + 1) := by
      change p.getVert ((i.val + 1) % 9) = _
      by_cases h : i.val + 1 < 9
      · rw [Nat.mod_eq_of_lt h]
      have hi : i.val + 1 = 9 := by omega
      rw [hi, show 9 % 9 = 0 by decide, ← hl]
      simp
    rw [he]
    exact p.adj_getVert_succ (by omega : i.val < p.length)

private def toPort : Fin 9 ⊕ Fin 9 ≃ Port where
  toFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr i => ⟨i.val + 9, by omega⟩
  invFun i :=
    if h : i.val < 9 then .inl ⟨i.val, h⟩
    else .inr ⟨i.val - 9, by omega⟩
  left_inv := by
    rintro (i | i) <;> simp [i.isLt]
  right_inv := by
    intro i
    apply Fin.ext
    by_cases h : i.val < 9
    · simp [h]
    · simp [h]; omega

private theorem label {V : Type} {F : SimpleGraph V} {u v : V}
    (p : F.Walk u u) (q : F.Walk v v) (hp : p.IsCycle) (hq : q.IsCycle)
    (hl : p.length = 9) (hr : q.length = 9)
    (hd : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (hu : ∀ a, a ∈ p.toSubgraph.verts ∨ a ∈ q.toSubgraph.verts) :
    ∃ e : Port ≃ V, (∀ i, F.Adj (e i) (e (nxt i))) ∧
      ∀ i, e i ∈ p.toSubgraph.verts ↔ side i = true := by
  obtain ⟨f, hf, af⟩ := indexCycle p hp hl
  obtain ⟨g, hg, ag⟩ := indexCycle q hq hr
  have left (i) := (hf (f i)).mpr ⟨i, rfl⟩
  have right (j) := (hg (g j)).mpr ⟨j, rfl⟩
  have ne (i j) : f i ≠ g j := fun h => Set.disjoint_left.mp hd (left i) (h.symm ▸ right j)
  let a : Fin 9 ⊕ Fin 9 → V := Sum.elim f g
  have bij : Function.Bijective a := by
    constructor
    · rintro (i | i) (j | j) h
      · exact congrArg Sum.inl (f.injective h)
      · exact (ne i j h).elim
      · exact (ne j i h.symm).elim
      · exact congrArg Sum.inr (g.injective h)
    · intro x
      rcases hu x with h | h
      · obtain ⟨i, rfl⟩ := (hf x).mp h; exact ⟨.inl i, rfl⟩
      · obtain ⟨i, rfl⟩ := (hg x).mp h; exact ⟨.inr i, rfl⟩
  let e : Port ≃ V := toPort.symm.trans (Equiv.ofBijective a bij)
  have hnxt_eq : ∀ i : Port,
      toPort.symm (nxt i) = Sum.map (· + 1) (· + 1) (toPort.symm i) := by
    decide +kernel
  have hside_eq : ∀ i : Port,
      side i = Sum.elim (fun _ => true) (fun _ => false) (toPort.symm i) := by
    decide +kernel
  refine ⟨e, ?_, ?_⟩
  · intro i
    change F.Adj (a (toPort.symm i)) (a (toPort.symm (nxt i)))
    rw [hnxt_eq i]
    cases toPort.symm i with
    | inl j => exact af j
    | inr j => exact ag j
  · intro i
    change a (toPort.symm i) ∈ p.toSubgraph.verts ↔ side i = true
    rw [hside_eq i]
    cases toPort.symm i with
    | inl j => exact iff_of_true (left j) rfl
    | inr j => exact iff_of_false (fun h => Set.disjoint_left.mp hd h (right j)) Bool.false_ne_true

private def shiftPort (a b : Fin 9) : Port ≃ Port :=
  toPort.symm.trans ((Equiv.sumCongr (Equiv.addRight a) (Equiv.addRight b)).trans toPort)

private theorem shiftPort_props (a b : Fin 9) :
    shiftPort a b ⟨0, by decide⟩ = ⟨a.val, by omega⟩ ∧
    shiftPort a b ⟨9, by decide⟩ = ⟨b.val + 9, by omega⟩ ∧
    (∀ i : Port, shiftPort a b (nxt i) = nxt (shiftPort a b i)) ∧
    (∀ i : Port, side (shiftPort a b i) = side i) := by
  revert a b
  decide +kernel

private def reflR : Port ≃ Port :=
  toPort.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin 9)) (Equiv.neg (Fin 9))).trans toPort)

private theorem reflR_props :
    reflR ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
    reflR ⟨9, by decide⟩ = ⟨9, by decide⟩ ∧
    (∀ i : Port, side i = true → reflR i = i) ∧
    (∀ i : Port, side (reflR i) = side i) ∧
    (∀ i : Port, reflR (nxt i) = nxt (reflR i) ∨ reflR (nxt i) = prv (reflR i)) ∧
    (∀ i : Port, side i = false → i.val ≠ 9 → ¬ i.val ≤ 13 → (reflR i).val ≤ 13) := by
  decide +kernel

private def pick (r : Port → Bool) (i j : Port) : Bool :=
  if j = nxt i then r i else if j = prv i then r (prv i) else r i ^^ r (prv i)

private theorem pickNext (r : Port → Bool) (i : Port) : pick r i (nxt i) = r i := by
  simp [pick]

private theorem pickPrev (r : Port → Bool) (i : Port) : pick r i (prv i) = r (prv i) := by
  simp [pick, (rot i).2.2.1.symm]

private theorem pickMatch (r : Port → Bool) (m : Port → Port)
    (hs : ∀ i, m i ≠ nxt i ∧ m i ≠ prv i) (i : Port) :
    pick r i (m i) = (r i ^^ r (prv i)) := by
  simp [pick, (hs i).1, (hs i).2]

private theorem symmetricPick (r : Port → Bool) (m : Port → Port)
    (hm : Function.Involutive m) (hs : ∀ i, m i ≠ nxt i ∧ m i ≠ prv i)
    (hc : ∀ i, (r i ^^ r (prv i)) = (r (m i) ^^ r (prv (m i))))
    (i j : Port) (h : j = nxt i ∨ j = prv i ∨ j = m i) :
    pick r i j = pick r j i := by
  rcases h with rfl | rfl | rfl
  · have h := pickPrev r (nxt i)
    rw [(rot i).2.1] at h
    exact (pickNext r i).trans h.symm
  · have h := pickNext r (prv i)
    rw [(rot i).1] at h
    exact (pickPrev r i).trans h.symm
  · have h := pickMatch r m hs (m i)
    rw [hm] at h
    rw [pickMatch r m hs, h, hc i]

private theorem card_filter_three {E : Type} [DecidableEq E] (a b c : E)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (P : E → Prop) [DecidablePred P]
    (u v : Bool) (ha : P a ↔ u = true) (hb : P b ↔ v = true)
    (hc : P c ↔ (u ^^ v) = true) :
    (({a, b, c} : Finset E).filter P).card = u.toNat + v.toNat + (u ^^ v).toNat ∧
    Even (({a, b, c} : Finset E).filter P).card := by
  have h : a ∉ ({b, c} : Finset E) := by simp [ab, ac]
  rw [card_filter, sum_insert h, sum_insert (by simpa using bc), sum_singleton]
  cases u <;> cases v <;> simp [ha, hb, hc]

private theorem twice_card_edges_eq_sum_inc {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset) :
    ∑ v : V, (S.filter (v ∈ ·)).card = 2 * S.card := by
  classical
  calc ∑ v : V, (S.filter (v ∈ ·)).card
      = ∑ v : V, ∑ x ∈ S, if v ∈ x then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [card_filter]
    _ = ∑ x ∈ S, ∑ v : V, if v ∈ x then 1 else 0 := Finset.sum_comm
    _ = ∑ x ∈ S, 2 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          induction x using Sym2.inductionOn with
          | _ a b =>
            have hab : a ≠ b := (mem_edgeFinset.mp (hS hx)).ne
            have hfilt : (univ.filter fun v : V => v ∈ s(a, b)) = {a, b} := by
              ext v; simp [Sym2.mem_iff]
            rw [← card_filter, hfilt, card_pair hab]
    _ = 2 * S.card := by simp [Nat.mul_comm]

private theorem makeRow {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (deg : ∀ v, G.degree v = 3)
    (e : Port ≃ V) (m : Port → Port) (hm : Function.Involutive m)
    (hs : ∀ i, m i ≠ nxt i ∧ m i ≠ prv i)
    (adj : ∀ i j, G.Adj (e i) (e j) ↔ j = nxt i ∨ j = prv i ∨ j = m i)
    (r : Port → Bool)
    (hc : ∀ i, (r i ^^ r (prv i)) = (r (m i) ^^ r (prv (m i)))) :
    ∃ S ⊆ G.edgeFinset,
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (2 * S.card = ∑ i : Port, ((r i).toNat + (r (prv i)).toNat + (r i ^^ r (prv i)).toNat)) ∧
      ∀ i j, G.Adj (e i) (e j) → pick r i j = true → s(e i, e j) ∈ S := by
  classical
  let P (a : Sym2 V) := ∃ i j, a = s(e i, e j) ∧ pick r i j = true
  have iffP (i j) (h : G.Adj (e i) (e j)) : P s(e i, e j) ↔ pick r i j = true := by
    constructor
    · rintro ⟨x, y, hxy, hp⟩
      simp only [Sym2.eq_iff, e.injective.eq_iff] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp
      · exact (symmetricPick r m hm hs hc _ _ ((adj _ _).mp h)).trans hp
    · exact fun hp => ⟨i, j, rfl, hp⟩
  let S := G.edgeFinset.filter P
  have hSS : S ⊆ G.edgeFinset := filter_subset _ _
  have hdegAt (i : Port) :
      (S.filter (e i ∈ ·)).card = (r i).toNat + (r (prv i)).toNat + (r i ^^ r (prv i)).toNat ∧
      Even (S.filter (e i ∈ ·)).card := by
    let a (j : Port) := s(e i, e j)
    have inj : Function.Injective a := by
      intro j k he
      simp only [a, Sym2.eq_iff, e.injective.eq_iff] at he
      rcases he with ⟨_, h⟩ | ⟨h, h'⟩
      · exact h
      · exact h'.trans h
    have ab := inj.ne (rot i).2.2.1
    have ac := inj.ne (hs i).1.symm
    have bc := inj.ne (hs i).2.symm
    have ha := (adj i (nxt i)).mpr (.inl rfl)
    have hb := (adj i (prv i)).mpr (.inr (.inl rfl))
    have hd := (adj i (m i)).mpr (.inr (.inr rfl))
    have mem (j) (hj : G.Adj (e i) (e j)) : a j ∈ G.incidenceFinset (e i) := by
      rw [incidenceFinset_eq_filter]
      exact mem_filter.mpr ⟨mem_edgeFinset.mpr hj, Sym2.mem_mk_left _ _⟩
    have inc : G.incidenceFinset (e i) = {a (nxt i), a (prv i), a (m i)} := by
      symm
      apply eq_of_subset_of_card_le
      · simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨mem _ ha, mem _ hb, mem _ hd⟩
      · rw [card_incidenceFinset_eq_degree, deg]
        simp [ab, ac, bc]
    have hcomm : S.filter (e i ∈ ·) = (G.incidenceFinset (e i)).filter P := by
      rw [incidenceFinset_eq_filter, Finset.filter_comm]
    rw [hcomm, inc]
    exact card_filter_three _ _ _ ab ac bc P (r i) (r (prv i))
      (by rw [iffP i _ ha, pickNext])
      (by rw [iffP i _ hb, pickPrev])
      (by rw [iffP i _ hd, pickMatch r m hs])
  refine ⟨S, hSS, ?_, ?_, fun i j h hp => mem_filter.mpr ⟨mem_edgeFinset.mpr h, (iffP i j h).mpr hp⟩⟩
  · intro v
    obtain ⟨i, rfl⟩ := e.surjective v
    exact (hdegAt i).2
  · rw [← twice_card_edges_eq_sum_inc G S hSS]
    rw [← Equiv.sum_comp e (fun v => (S.filter (v ∈ ·)).card)]
    exact Finset.sum_congr rfl fun i _ => (hdegAt i).1

private theorem ringNeighbors {V : Type} (F : SimpleGraph V)
    (e : Port ≃ V) (step : ∀ i, F.Adj (e i) (e (nxt i)))
    (hF : ∀ v, (F.neighborSet v).ncard = 2) (i j : Port) :
    F.Adj (e i) (e j) ↔ j = nxt i ∨ j = prv i := by
  have back := (step (prv i)).symm
  rw [(rot i).1] at back
  have eq : ({e (nxt i), e (prv i)} : Set V) = F.neighborSet (e i) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
      (Set.finite_of_ncard_ne_zero (by rw [hF]; decide))
    · rintro x (rfl | hx)
      · exact step i
      · rw [Set.mem_singleton_iff] at hx
        exact hx.symm ▸ back
    · rw [hF, Set.ncard_pair (e.injective.ne (rot i).2.2.1)]
  change e j ∈ F.neighborSet (e i) ↔ _
  rw [← eq]
  simp

private theorem edgeCard_eq_27 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (deg : ∀ v, G.degree v = 3) (e : Port ≃ V) :
    G.edgeFinset.card = 27 := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hcardV : Fintype.card V = 18 := by
    rw [← Fintype.card_congr e]
    decide
  have hdegsum : ∑ v : V, G.degree v = 54 := by
    simp [deg, hcardV]
  omega

private theorem cycleUnder {V : Type} {F G : SimpleGraph V} {v : V}
    (h : F ≤ G) (p : F.Walk v v) :
    (p.mapLe h).toSubgraph.verts ⊆ p.toSubgraph.verts := by
  intro x hx
  simpa [Walk.mem_verts_toSubgraph, Walk.mapLe] using hx

private theorem allPortsN (i : Port) : i.val ∈ portsN := by
  revert i
  decide +kernel

private theorem allowed_of_avoid (x y : Port) (hx : x.val ≠ 0)
    (h0 : y ≠ x) (h1 : y ≠ nxt x) (h2 : y ≠ prv x)
    (h3 : y ≠ nxt (nxt x)) (h4 : y ≠ prv (prv x)) :
    allowedN x.val y.val = true := by
  have hall : (List.finRange 18).all (fun a => (List.finRange 18).all (fun b =>
      (Nat.beq a.val 0) || (b == a) || (b == nxt a) || (b == prv a) ||
      (b == nxt (nxt a)) || (b == prv (prv a)) || allowedN a.val b.val)) = true := by
    decide +kernel
  have hxy := List.all_eq_true.mp (List.all_eq_true.mp hall x (List.mem_finRange x)) y (List.mem_finRange y)
  have hb0 : Nat.beq x.val 0 = false := Bool.eq_false_iff.mpr fun h => hx (Nat.beq_eq.mp h)
  have hb1 : (y == x) = false := beq_eq_false_iff_ne.mpr h0
  have hb2 : (y == nxt x) = false := beq_eq_false_iff_ne.mpr h1
  have hb3 : (y == prv x) = false := beq_eq_false_iff_ne.mpr h2
  have hb4 : (y == nxt (nxt x)) = false := beq_eq_false_iff_ne.mpr h3
  have hb5 : (y == prv (prv x)) = false := beq_eq_false_iff_ne.mpr h4
  simpa [hb0, hb1, hb2, hb3, hb4, hb5] using hxy

private theorem reflR_symm_eq : ∀ z : Port, reflR.symm z = reflR z := by
  decide +kernel

end NinePair

open NinePair

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
  classical
  intro V _ _ G F _ mate rs cyc disjoint cover hF inv fixed sep edges tri deg cut noRows lens
  obtain ⟨⟨u, p⟩, ⟨v, q⟩, rfl, hl, hr⟩ :
      ∃ a b : Σ a : V, F.Walk a a, rs = [a, b] ∧ a.2.length = 9 ∧ b.2.length = 9 := by
    cases rs with
    | nil => simp at lens
    | cons a rs =>
      cases rs with
      | nil => simp at lens
      | cons b rs =>
        simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at lens
        exact ⟨a, b, by rw [lens.2.2], lens.1, lens.2.1⟩
  have hp : p.IsCycle := cyc ⟨u, p⟩ (by simp)
  have hq : q.IsCycle := cyc ⟨v, q⟩ (by simp)
  have hd : Disjoint p.toSubgraph.verts q.toSubgraph.verts :=
    (List.pairwise_cons.mp disjoint).1 ⟨v, q⟩ (by simp)
  have hu (x) : x ∈ p.toSubgraph.verts ∨ x ∈ q.toSubgraph.verts := by
    obtain ⟨w, hw, hx⟩ := cover x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  obtain ⟨f, step, shore⟩ := label p q hp hq hl hr hd hu
  have sub : F ≤ G := fun a b h => (edges a b).mpr (.inl h)
  let S := p.toSubgraph.verts
  let D : Set (Sym2 V) := {z | ∃ a b, z = s(a, b) ∧ a ∈ S ∧ b ∉ S ∧ G.Adj a b}
  have bound : 4 ≤ D.ncard :=
    cut S ⟨u, p.mapLe sub, hp.mapLe sub, cycleUnder sub p⟩
      ⟨v, q.mapLe sub, hq.mapLe sub,
        fun _ hx hy => Set.disjoint_left.mp hd hy (cycleUnder sub q hx)⟩
  have cross : ∃ a b : Fin 9, mate (f ⟨a.val, by omega⟩) = f ⟨b.val + 9, by omega⟩ := by
    obtain ⟨_, x, y, _, hx, hy, h⟩ := Set.nonempty_of_ncard_ne_zero (show D.ncard ≠ 0 by omega)
    obtain ⟨i, rfl⟩ := f.surjective x
    obtain ⟨j, rfl⟩ := f.surjective y
    have hsi : side i = true := (shore i).mp hx
    have hsj : side j = false := Bool.eq_false_iff.mpr (mt (shore j).mpr hy)
    have hi9 : i.val < 9 := Nat.blt_eq.mp hsi
    have hj9 : 9 ≤ j.val := by
      by_contra hlt9
      have ht := Nat.blt_eq.mpr (by omega : j.val < 9)
      exact Bool.noConfusion (ht.symm.trans hsj)
    refine ⟨⟨i.val, hi9⟩, ⟨j.val - 9, by omega⟩, ?_⟩
    have hfi : (⟨i.val, by omega⟩ : Port) = i := Fin.ext rfl
    have hfj : (⟨j.val - 9 + 9, by omega⟩ : Port) = j := Fin.ext (by dsimp; omega)
    rw [hfi, hfj]
    refine ((edges _ _).mp h).resolve_left fun hh => ?_
    rcases (ringNeighbors F f step hF i j).mp hh with rfl | rfl
    · exact (fun h => Bool.noConfusion h) (hsi.symm.trans ((rot i).2.2.2.1.symm.trans hsj))
    · exact (fun h => Bool.noConfusion h) (hsi.symm.trans ((rot i).2.2.2.2.symm.trans hsj))
  obtain ⟨a, b, hab⟩ := cross
  let e0 : Port ≃ V := (shiftPort a b).trans f
  have hsp := shiftPort_props a b
  have step0 (i : Port) : F.Adj (e0 i) (e0 (nxt i)) := by
    change F.Adj (f (shiftPort a b i)) (f (shiftPort a b (nxt i)))
    rw [hsp.2.2.1]
    exact step _
  have shore0 (i : Port) : e0 i ∈ S ↔ side i = true := by
    change f (shiftPort a b i) ∈ S ↔ side i = true
    rw [← hsp.2.2.2 i]
    exact shore _
  let m0 (i : Port) : Port := e0.symm (mate (e0 i))
  have em0 (i : Port) : e0 (m0 i) = mate (e0 i) := e0.apply_symm_apply _
  have hm0_09 : m0 ⟨0, by decide⟩ = ⟨9, by decide⟩ := by
    apply e0.injective
    rw [em0]
    change mate (f (shiftPort a b ⟨0, by decide⟩)) = f (shiftPort a b ⟨9, by decide⟩)
    rw [hsp.1, hsp.2.1, hab]
  -- Choose e as either e0 or reflR.trans e0 so the first further crossing lands in 10..13
  let firstBad : Prop :=
    ∃ x : Port, side x = true ∧ x.val ≠ 0 ∧ side (m0 x) = false ∧
      (∀ y : Port, y.val ≠ 0 → y.val < x.val → side y = true → side (m0 y) = true) ∧
      ¬ (m0 x).val ≤ 13
  let e : Port ≃ V := if firstBad then reflR.trans e0 else e0
  have hrr := reflR_props
  have consecutive (i : Port) : F.Adj (e i) (e (nxt i)) := by
    dsimp only [e]
    split_ifs
    · change F.Adj (e0 (reflR i)) (e0 (reflR (nxt i)))
      rcases hrr.2.2.2.2.1 i with h1 | h2
      · rw [h1]; exact step0 _
      · rw [h2]
        have hback := (step0 (prv (reflR i))).symm
        rwa [(rot (reflR i)).1] at hback
    · exact step0 i
  have sideE (i : Port) : e i ∈ S ↔ side i = true := by
    dsimp only [e]
    split_ifs
    · change e0 (reflR i) ∈ S ↔ side i = true
      rw [← hrr.2.2.2.1 i]
      exact shore0 _
    · exact shore0 i
  let m (i : Port) : Port := e.symm (mate (e i))
  have em (i : Port) : e (m i) = mate (e i) := e.apply_symm_apply _
  have hm : Function.Involutive m := by
    intro i
    apply e.injective
    rw [em, em, inv]
  have hn (i : Port) : m i ≠ i := fun h => fixed _ ((em i).symm.trans (congrArg e h))
  have hs (i : Port) : m i ≠ nxt i ∧ m i ≠ prv i := by
    rw [← not_or, ← ringNeighbors F e consecutive hF, em]
    exact sep _
  have adj (i j : Port) : G.Adj (e i) (e j) ↔ j = nxt i ∨ j = prv i ∨ j = m i := by
    rw [edges, ringNeighbors F e consecutive hF, ← em, e.injective.eq_iff, or_assoc,
        (eq_comm : m i = j ↔ j = m i)]
  have hm09 : m ⟨0, by decide⟩ = ⟨9, by decide⟩ := by
    apply e.injective
    rw [em]
    dsimp only [e]
    split_ifs
    · change mate (e0 (reflR ⟨0, by decide⟩)) = e0 (reflR ⟨9, by decide⟩)
      rw [hrr.1, hrr.2.1, ← em0, hm0_09]
    · rw [← em0, hm0_09]
  have ha (i : Port) : allowedN i.val (m i).val = true := by
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by decide⟩ := Fin.ext hi0
      subst hi
      rw [hm09]
      decide
    · have am := (adj i (m i)).mpr (.inr (.inr rfl))
      have avoid (j : Port) (hj : G.Adj (e i) (e j))
          (k : Port) (hk : G.Adj (e j) (e k)) : m i ≠ k := by
        rintro rfl
        exact (G.isIndepSet_neighborSet_of_triangleFree tri (e j)) hj.symm hk am.ne am
      have fwd (x : Port) := (adj x (nxt x)).mpr (.inl rfl)
      have bwd (x : Port) := (adj x (prv x)).mpr (.inr (.inl rfl))
      exact allowed_of_avoid i (m i) hi0 (hn i) (hs i).1 (hs i).2
        (avoid _ (fwd i) _ (fwd _)) (avoid _ (bwd i) _ (bwd _))
  have hfirst : ∀ x : Port, side x = true → x.val ≠ 0 → side (m x) = false →
      (∀ y : Port, y.val ≠ 0 → y.val < x.val → side y = true → side (m y) = true) →
      (m x).val ≤ 13 := by
    by_cases hfb : firstBad
    · have hm_eq (z : Port) : m z = reflR.symm (m0 (reflR z)) := by
        apply reflR.injective
        apply e0.injective
        have h1 : e (m z) = mate (e z) := em z
        simp only [e, hfb, ↓reduceIte, Equiv.trans_apply] at h1
        rw [Equiv.apply_symm_apply, em0]
        exact h1
      have hrefl_symm := reflR_symm_eq
      intro x hxs hx0 hxm hmin
      have hrx : reflR x = x := hrr.2.2.1 x hxs
      have hmx : m x = reflR (m0 x) := by rw [hm_eq x, hrx, hrefl_symm]
      have hm0s : side (m0 x) = false := by
        rw [hmx, hrr.2.2.2.1] at hxm; exact hxm
      have hm0_ne9 : (m0 x).val ≠ 9 := by
        intro h9
        have h9' : m0 x = ⟨9, by decide⟩ := Fin.ext h9
        have : x = ⟨0, by decide⟩ := by
          have := hm0_09.trans h9'.symm
          have hinv0 : Function.Involutive m0 := fun z => by
            apply e0.injective; rw [em0, em0, inv]
          exact (hinv0.injective this).symm
        exact hx0 (congrArg Fin.val this)
      obtain ⟨x0, hx0s, hx0ne, hx0m, hx0min, hx0gt⟩ := hfb
      have hxeq : x = x0 := by
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have := hx0min x hx0 hlt hxs
          exact (fun h => Bool.noConfusion h) (this.symm.trans hm0s)
        · have := hmin x0 hx0ne hgt hx0s
          rw [hm_eq x0, hrr.2.2.1 x0 hx0s, hrefl_symm, hrr.2.2.2.1] at this
          exact (fun h => Bool.noConfusion h) (this.symm.trans hx0m)
      subst hxeq
      rw [hmx]
      exact hrr.2.2.2.2.2 (m0 x) hm0s hm0_ne9 hx0gt
    · intro x hxs hx0 hxm hmin
      have hm_eq (z : Port) : m z = m0 z := by
        apply e0.injective
        have : e (m z) = mate (e z) := em z
        simp only [e, hfb, ↓reduceIte] at this
        rw [em0]; exact this
      by_contra hgt
      apply hfb
      refine ⟨x, hxs, hx0, ?_, fun y hy0 hyx hys => ?_, ?_⟩
      · rwa [← hm_eq x]
      · rw [← hm_eq y]; exact hmin y hy0 hyx hys
      · rwa [← hm_eq x]
  have hb : 4 ≤ (crossingL (fun x => if h : x < 18 then (m ⟨x, h⟩).val else x) portsN).card := by
    let mN (x : ℕ) : ℕ := if h : x < 18 then (m ⟨x, h⟩).val else x
    let edge (x : ℕ) : Sym2 V := if h : x < 18 then s(e ⟨x, h⟩, e (m ⟨x, h⟩)) else s(e ⟨0, by decide⟩, e ⟨0, by decide⟩)
    have incl : D ⊆ edge '' (↑(crossingL mN portsN) : Set ℕ) := by
      rintro z ⟨x, y, rfl, hx, hy, h⟩
      obtain ⟨i, rfl⟩ := e.surjective x
      obtain ⟨j, rfl⟩ := e.surjective y
      have hsi : side i = true := (sideE i).mp hx
      have hsj : side j = false := Bool.eq_false_iff.mpr (mt (sideE j).mpr hy)
      rcases (adj i j).mp h with rfl | rfl | rfl
      · exact (fun h => Bool.noConfusion h) (hsi.symm.trans ((rot i).2.2.2.1.symm.trans hsj))
      · exact (fun h => Bool.noConfusion h) (hsi.symm.trans ((rot i).2.2.2.2.symm.trans hsj))
      · refine ⟨i.val, ?_, ?_⟩
        · refine mem_filter.mpr ⟨List.mem_toFinset.mpr (allPortsN i), hsi, ?_⟩
          have hmni : mN i.val = (m i).val := by simp [mN, i.isLt]
          rw [hmni]
          exact hsj
        · simp [edge, i.isLt]
    rw [← Set.ncard_coe_finset]
    exact bound.trans ((Set.ncard_le_ncard incl).trans Set.ncard_image_le)
  rcases chosen m hm hn hm09 ha hb hfirst with
    ⟨r, s, hr, hd2, cr, cs⟩ | ⟨r1, r2, r3, r4, hr4, hd4, c1, c2, c3, c4, hbud⟩
  · obtain ⟨S1, ss1, es1, -, ps1⟩ := makeRow G deg e m hm hs adj r cr
    obtain ⟨S2, ss2, es2, -, ps2⟩ := makeRow G deg e m hm hs adj s cs
    refine (noRows ⟨S1, S2, ss1, ss2, Subset.antisymm (union_subset ss1 ss2) ?_, es1, es2⟩).elim
    intro x hx
    induction x using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨i, rfl⟩ := e.surjective a
      obtain ⟨j, rfl⟩ := e.surjective b
      have h : G.Adj (e i) (e j) := mem_edgeFinset.mp hx
      have ok : (pick r i j || pick s i j) = true := by
        rcases (adj i j).mp h with rfl | rfl | rfl
        · rw [pickNext, pickNext, hr]
        · rw [pickPrev, pickPrev, hr]
        · rw [pickMatch r m hs, pickMatch s m hs, hd2]
      rw [Bool.or_eq_true] at ok
      exact mem_union.mpr (ok.imp (ps1 i j h) (ps2 i j h))
  · obtain ⟨S1, ss1, es1, hc1, ps1⟩ := makeRow G deg e m hm hs adj r1 c1
    obtain ⟨S2, ss2, es2, hc2, ps2⟩ := makeRow G deg e m hm hs adj r2 c2
    obtain ⟨S3, ss3, es3, hc3, ps3⟩ := makeRow G deg e m hm hs adj r3 c3
    obtain ⟨S4, ss4, es4, hc4, ps4⟩ := makeRow G deg e m hm hs adj r4 c4
    refine ⟨[S1, S2, S3, S4], ?_, ?_, ?_⟩
    · intro T hT
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl | rfl
      · exact ⟨ss1, es1⟩
      · exact ⟨ss2, es2⟩
      · exact ⟨ss3, es3⟩
      · exact ⟨ss4, es4⟩
    · intro x hx
      induction x using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨i, rfl⟩ := e.surjective a
        obtain ⟨j, rfl⟩ := e.surjective b
        have h : G.Adj (e i) (e j) := mem_edgeFinset.mp hx
        have ok : (((pick r1 i j || pick r2 i j) || pick r3 i j) || pick r4 i j) = true := by
          rcases (adj i j).mp h with rfl | rfl | rfl
          · rw [pickNext, pickNext, pickNext, pickNext, hr4]
          · rw [pickPrev, pickPrev, pickPrev, pickPrev, hr4]
          · rw [pickMatch r1 m hs, pickMatch r2 m hs, pickMatch r3 m hs, pickMatch r4 m hs, hd4]
        simp only [Bool.or_eq_true] at ok
        rcases ok with ((h1 | h2) | h3) | h4
        · exact ⟨S1, by simp, ps1 i j h h1⟩
        · exact ⟨S2, by simp, ps2 i j h h2⟩
        · exact ⟨S3, by simp, ps3 i j h h3⟩
        · exact ⟨S4, by simp, ps4 i j h h4⟩
    · have hE27 : G.edgeFinset.card = 27 := edgeCard_eq_27 G deg e
      have h2sum : 2 * (S1.card + S2.card + S3.card + S4.card) ≤ 74 := by
        have hadd :
            2 * (S1.card + S2.card + S3.card + S4.card) =
            2 * S1.card + 2 * S2.card + 2 * S3.card + 2 * S4.card := by omega
        rw [hadd, hc1, hc2, hc3, hc4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
        exact hbud
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hE27]
      omega
