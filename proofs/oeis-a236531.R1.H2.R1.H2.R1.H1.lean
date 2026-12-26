import OMAReductions.R_oeis_a236531_R1_H2_R1_H2_R1

-- Prime rank certificate adapted from SkylerIreland's proof of
-- oeis-a246810.R1.H1 in this repository.
namespace RankTable
open OMA.S_oeis_a236531


def wheel : ℕ := 0x5628da9dc960ba04d0efe0e71eb66ae0eba4032ef99e0395b390ee5e47e07a4ef89bfde0cf710a6253453c89dc1c94a0baf8bd26ea7e578b6e70f7efc204c57ddd1c844822ed27a0d951b8869713edaed299fc113ca07505dbb7ffb44bb7595a33890b6db909ead3b0964431f97e673668cac0000000000000000000000000000000000000000000

theorem wheel_eq : wheel = Nat.factorial 179 := by decide +kernel

def flag (n : ℕ) : ℕ :=
  if n ≤ 179 then if 2 ≤ n ∧ n.minFac = n then 1 else 0
  else if n.gcd wheel = 1 then 1 else 0

theorem flag_eq (n : ℕ) (hn : n < 180^2) :
    flag n = if n.Prime then 1 else 0 := by
  by_cases h : n ≤ 179
  · simp only [flag, if_pos h, Nat.prime_def_minFac]
  · have eqv : n.Coprime wheel ↔ n.Prime := by
      rw [wheel_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)]
      constructor
      · intro hmin
        by_contra hnp
        have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
        have hle : 180^2 ≤ n.minFac^2 := Nat.pow_le_pow_left (by omega) 2
        omega
      · intro hp
        simpa [hp.minFac_eq] using (show 179 < n by omega)
    simp only [flag, if_neg h]
    change (if n.Coprime wheel then 1 else 0) = _
    simp only [eqv]

def countInterval (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => countInterval base k + flag (base+k)

theorem count_add_interval (base k : ℕ) (h : base+k ≤ 180^2) :
    Nat.count Nat.Prime (base+k) = Nat.count Nat.Prime base + countInterval base k := by
  induction k with
  | zero => simp [countInterval]
  | succ k ih =>
    rw [Nat.add_succ, Nat.count_succ, ih (by omega), countInterval,
      flag_eq _ (by omega), Nat.add_assoc]

/- Each word packs 64 consecutive primes, least-significant field first. -/
def primeAtBlock : ℕ → ℕ
  | 0 => 0x26e04cc092811b02320454087810d020e040407d80f101de03a407280e301be034c06380c5018202fc05a80b3015a029c051809d012e02540458089010601fc038806d00d6019c032806100b2014c0278049008e010c01e803b006a00bc0158029004a007c00e801700260044006800b000e00140018002
  | 1 => 0x59e0b1415e82b305560a94150829505260a341438283050209dc135826904ca097c12c825704a2092c120823b047208cc1168223043a082c10481fd03ee07cc0f581e703be074c0e781cd039207040dd81b7036206bc0d281a3033206440c6818502fe05ec0ba816f02ce05840ae815b02a2052c09e8139
  | 2 => 0x916120423f846908c6117422a844f08921114221843f085a109c212841b0832103c204840707fa0fec1fa83f107ca0f7c1eb83d107960f1c1dc83b3075a0ea41d08397071e0e2c1bb837306e20db41af835b06b20d541a3833d06760cdc19a832b06520c74189830506020be417a82ef05ce0b8c16e82d7
  | 3 => 0xca6193432486470c8218f4317862b0c46187c30b86110c1a181c2fd85f30bce176c2ea85d10b9e172c2e485bf0b6616b42d585a70b3e16642ca85930b1e16042bb85650aba155c2a8852f0a52149c28d85170a2a144428585090a0613fc27e84eb09c2135426784cd098e130425e84b10952128c24e8493
  | 4 => 0x10a2210441f88331052209c4118821102a203c40287f70fda1fac3f087db0fa61f3c3e687c90f861eec3da879f0f3a1e343c587790ee61db43b087570eaa1d443a7874b0e8a1cdc393871f0e261c2437e86fb0dee1bc436f86d90da61b3436286bb0d721ab435186a10d3a1a14341867f0cf2199432d8655
  | 5 => 0x14c2295c5248a3d147228c45108a1f142627f44fb89f513de27ac4f189d9138e26b44d489a31336263c4c4898512ee25c44b5895f12b225544a7894d1292250c49a892f12562494491891d120e241447c88f511de23a447088dd11b6232c46188bf117a22b4452889f1136220c438886910be217442c8853
  | 6 => 0x18be316c6208c31185e30946088c0b180e2fec5fa8be917c22f745e78bcb17862ee45db8b9b17322e4c5c68b8916f62dbc5b28b5d16ae2d445a38b3f165a2ca45918b1b162a2c445818af315e22bb45738ae515b22b3c5608abd156a2aac5548a9f15322a5c5498a8b150a2a0453f8a7b14ea29bc5338a63
  | 7 => 0x1cae392c71d8e351c5e389c7108e1d1c2e38246ff8dfd1be6379c6f28ddb1baa374c6e68dc91b8e36f46db8dab1b4636346c58d871b0a36046bc8d691aaa353c69f8d3d1a5a34ac6908d1f1a26343c6818d0119f633dc6788ceb19ca338c6638cbb197232d46598c9d192a32446448c8318ee31cc6368c61
  | 8 => 0x20e641a4828903f207a40e481590252042407c80790031ffa3fec7f78fe91fb23f4c7e88fbb1f6a3ecc7d68fa71f463e847ca8f7f1ed63d9c7ad8f591ea63d3c7a68f471e863cc47948f251e2e3c347858f071df23bbc7768edb1daa3b447618eb91d6e3ac474d8e951d1e3a1c73e8e751ce239ac72e8e59
  | 9 => 0x251e49f493c927324e2497c9299247248248dc918922b2452488c90f921d241a47ec8fa91ef23ce475c8e891c5238646ac8d391a52342466c8c69183230245bc8b4916322be45648a39145227244b489391152216441487e90f321e2439c86490c1217642c485790a5214642748499091210e421483d9079
  | 10 => 0x297a52dca5894a1293e5264a46947528e251bca359459289a5114a1d9433285e5084a0d93ff27f24fcc9f693eb27be4f649ea93c327764ebc9cf939d27264e449c5938727024dec9b6936926ce4d749ab934f26924d149a19337265a4c9c98c930d260e4bf496f92d1259a4b0495f92b9256a4acc9579297
  | 11 => 0x2db25b4cb6796c32d7a5ad4b5796a92d3e5a5cb4996752cde59b4b3496552c9e5914b1e96392c665894b0d96192c2a584cb0796092c0e57dcaeb95cd2b8a5704add95b52b36565cac8958f2b0655fcabe956b2ace5594aaf95492a865504a9e95372a5654a4a92951f2a2e5444a85950529ce538ca6a94cb
  | 12 => 0x31d66394c6f98d931ae6344c6398c1317262ccc5698a7313a626cc47988530fe61f4c3b987130ce6154c269849308660ecc1b9835303a604cc0397ff2fea5fccbf497e12faa5f2cbe497bf2f725eccbd2979f2f365e54bc6977b2eee5d8cbae97412e665c9cb91970f2e125be4b7b96ed2dd65b94b7096db
  | 13 => 0x36766cdcd989b2f364a6c8cd829aff35f66bccd719ad735aa6b3cd649ab935626ab4d559aa735266a24d439a7d34f669acd349a51349a68fcd1a9a2f345a688cd109a1734226814d0199fd33da676cce799c7336a66c4cd599a933466664ccb9993330265e4cad995132926514c99993132366454c7e98f5
  | 14 => 0x3b12761cebe9d7b3aea75c4eb49d633aba754cea59d413a7e74e4e9a9d233a42746ce849cf939e67384e649cb7396a7294e519c99391a722ce409c7338aa713ce259c45387a70cce169c2b384e7064e099c0937ee6fbcdec9bd737a26f14ddf9ba7373a6e44dc19b7f36e66dacdb29b5936aa6d3cda39b41
  | 15 => 0x3fc27f4cfdd9fb53f5e7e94fce9f993f2e7e44fc29f7b3eea7d9cfa89f4b3e927ce4f8d9f0f3e1a7c04f7e9ef73dde7b8cf6e9ecb3d8e7b14f609ebb3d5a7a84f4a9e8f3d1279c4f369e4f3c9a7924f1e9e2f3c567894f0b9e133c16781cf009df93bea7784eed9dd73b8a76dced99da73b4a767cecc9d95
  | 16 => 0x4436883d104a20343f687d50f8a1e943ca87750eba1c7438286d50d9a1af4342865d0caa18542fa85cd0afa15b42b2853d0a4a141426a844d086a0ff41f683bd076a0e741c68315061a0b9416282ad050a08940fa81dd034a06540c6817d028a04d408e80cd016a029404e807500da0113ffe7fccff59fe7
  | 17 => 0x48be9135221a441487a90a520ca417481690151fca3f347de8f8d1eea3d547928f151dfa3b1475a8e9d1caa38f47068dad1b1a35946a68d451a2a33546668cbd194a32746168c25181a2f745da8b95170a2db457a8add151a29f453a8a45143a28544fe89d5139a26744c6893d125a239446288ad112a221
  | 18 => 0x12cfa59d4b2e964d2c6a5814ae6953d2a5a5434a7a94c5293a5194a26941d280a4fb49ee93d526fa4dd49b2935d266a4cb498a92ed25aa4af4942926d242a47f48fa91e5235a467
  | _ => 0

def primeAt (j : ℕ) : ℕ :=
  (primeAtBlock (j/64) >>> (15*(j%64))) % 32768

def Step (j : ℕ) : Prop :=
  let p := primeAt j
  let q := primeAt (j+1)
  p < q ∧ q < 180^2 ∧ flag p = 1 ∧ flag q = 1 ∧
    countInterval p (q-p) = 1

private instance (j : ℕ) : Decidable (Step j) := by
  unfold Step
  infer_instance

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
theorem steps : ∀ i : Fin 1189, Step i.val := by decide +kernel

theorem prime_count (i : ℕ) (hi : i ≤ 1189) :
    Nat.count Nat.Prime (primeAt i) = i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    obtain ⟨hlt, hq, _, _, hgap⟩ := steps ⟨i, by omega⟩
    change primeAt i < primeAt (i+1) at hlt
    change primeAt (i+1) < 180^2 at hq
    change countInterval (primeAt i) (primeAt (i+1)-primeAt i) = 1 at hgap
    have hadd := Nat.add_sub_of_le hlt.le
    have h := count_add_interval (primeAt i) (primeAt (i+1)-primeAt i) (by omega)
    rw [hadd, hgap, ih (by omega)] at h
    exact h

theorem nth_eq (j : ℕ) (hj : j < 1189) :
    Nat.nth Nat.Prime j = primeAt j := by
  obtain ⟨hlt, hq, hp, _, _⟩ := steps ⟨j, hj⟩
  change primeAt j < primeAt (j+1) at hlt
  change primeAt (j+1) < 180^2 at hq
  change flag (primeAt j) = 1 at hp
  have hprime : (primeAt j).Prime := by
    by_contra hn
    simp [flag_eq _ (hlt.trans hq), hn] at hp
  have hc := prime_count j hj.le
  simpa only [hc] using Nat.nth_count hprime


private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : n.Prime := Nat.prime_def_minFac.mpr h

private def data : ℕ → ℕ
  | 0 => 0x1800ad1cc0ab06231f07817909413b07413909005908e2d908c06d09005308e05106815713e
  | 1 => 0x2411862210941950b01570780ad08e0ab0741db1500712860ab0b606d1862cf0b222b068157
  | 2 => 0x00200d1860ad00a0ab0ce00709000508e0030022591f20d10be1ef0ce1751bc1610be0c9098
  | 3 => 0x0c901a0070ea0051e400300239118601101c0e101a00d0ea0d700a2430140072d60050b2003
  | 4 => 0x03402101403103c01101c02d01a00d2d602900a1f501400719800510000300200d0ea02900a
  | 5 => 0x01111e02d12800d12602900a0451ca00712000504000300202b03c02901c03901a1091bc023
  | 6 => 0x1ec0292bc04506206d13e02304002106810903c05901c03901a1330ea05303405101403103c
  | 7 => 0x00715000504000300215703c05910c03906210912005303405114003107805910002d06802b
  | 8 => 0x09817507805901c24301a24109005308e05101406d07801109423706800d09007100a045062
  | 9 => 0x0390742e90900710340ab08c03113e17909402d06802b09002908e0ab0621332d602324a021
  | 10 => 0x08e0030021751980d10b21950b01573d80ad0be04518e24115018b04019509826503c161094
  | 11 => 0x0d101c0e101a1750ea18b0be0c90144a518601124a0e109800d18005900a2430b0007090005
  | _ => 0

private abbrev fits (n r : ℕ) :=
  r-1 < 1189 ∧
  let p := primeAt (r-1)
  0 < r ∧ n = n-r+r ∧ P (n-r) ∧ P (n-r+2) ∧ P (p+2)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem tbl : ∀ i : Fin 12, ∀ j : Fin 25,
    fits (959+25*i.val+j.val) ((data i.val >>> (12*j.val)) % 4096) := by decide +kernel

theorem solve : OMA.R_oeis_a236531_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  have t := tbl ⟨(n-959)/25,by omega⟩ ⟨(n-959)%25,by omega⟩
  dsimp only at t
  rw [show 959+25*((n-959)/25)+(n-959)%25 = n by omega] at t
  let r := (data ((n-959)/25) >>> (12*((n-959)%25))) % 4096
  change fits n r at t
  obtain ⟨hr,hh⟩ := t
  have eq : prime r = primeAt (r-1) := nth_eq _ hr
  obtain ⟨ha,hb,hc,hd,he⟩ := hh
  refine ⟨n-r,r,ha,hb,ok _ hc,ok _ hd,?_⟩
  rw [eq]
  exact ok _ he
end RankTable

theorem OMA.solution : OMA.R_oeis_a236531_R1_H2_R1_H2_R1.H1 := RankTable.solve
