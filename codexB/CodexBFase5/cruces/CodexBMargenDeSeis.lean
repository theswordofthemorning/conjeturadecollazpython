import CodexBBloquesParaLaDistancia
import CodexBFilasPorBloques

/- Codex B · R314. Comprobación por el núcleo para k hasta 11207.
   Generado por control/CodexBMargenDeSeis.py. -/
namespace CodexBMargenDeSeis
open CodexBFilasPorBloques (Hecho parte junta)
open CodexBCertificarLaSeparacion (Inversa)
open CodexBBloquesParaLaDistancia (Intervalos Cubre pasada Aviso intervalo)
set_option maxHeartbeats 18000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 30000

def inverso : ℕ := 0x18937368911fb8839244074879d228dd3c3359466bbc048793c38a68464b233809d5cfc715c74011f6085c15abfa13dd6b77b60f4038ecd418bb7526a6a760bfdfcb9eac0c521874ca874a0d034e5897d21d93fbe2013b11f62bfc97b4048fcffd10d48d045a8a8245264f1dec0d4f7c9ed946b38f2f69a315a89ed50255299fbb62cdb8bbf3c549acc53550fc0bc03fc3a5f179e9ce3690b2b34af4a976e6ca80f8b384f3af0721e4a3be21d530bf4e3991f18e85e7a20026970a64f9ef684a1c62a0ba4c28742cffb9fad4c84ee03526e461db7fc6941d26d4a47398f420e1296986c37d94c0a34c6ae5e5cd515b871563ecfe5d6c1d1c5786da926d93a7a2a461957dca6e42b444f423088db454fbcc4cf76136000b30636c337558133588308a16ff2eb0f8fc16ee8ccb66ec372402de8386d49938ac0906d3811591a963ca62fe57ac0ddd1ca454966f17e9cf83101fe177c05976532cc4ae6c25f72011621658b9d2656584180ed69a44a40c8e255802d86e956dfef4a4c118073308e912d1f905fb62ed3a560d5d0f4ae507a14b8b48323af755aa3c019e7ddab2cb4a45dae99124fdc14acc2765147a8a58b50de35d0003f6f7e6d098e45502ba153dad69d6729dfb05674aaa2dc5fe31ac8557290bd60a63ce95846f77566272c2142a8f74c9ac05b97add0eb31c6be316356026de4ed8549712b809664ce9999678946ad50ef3ddbb6e810bf83f3a9bad7d3faff571f2244223359bed05d20e76d88c2455f59db3f89f2d822b007fc2c275b47f19c41ee6925e3bb5d1692a36bda2b2bf0ca28b5162f631d3145129149a63042ecf85ce8ade7fd48be03f3af4e48a1e590cc37abad5475c46ff48160724e33d0123fd520552f73bd34808f48e7ed21c463b5864d8a087146b718fce47fc2e87ee208be2d363e1579b4fdafc42e3ce417a12ae42d019d2138bb0e10c0b0aa61d99a67674d1217a669983b6c6efa11657fb80ab08db594e8365823e1e22832039f2b2cfcf52da336d44cc55883d6deea9dea24385964ff0a39fae0415ecf67c7997cfba5e6bcc57a46bf7cfc6bc7b3260f0350c7880d1480543d7ee30a2916338e3bbe5abc404cc0b5c996f67beaf0edb4424897c44410b7ba430805a0ad6352bacbe68c1b65babfbe6547f9df635ee739cc5343b2f5c6afd077d0689cbc583381ca6b18aa4bbc540e8b0ad800a0a20deece94afb2d620e9573e6d4bfea330090880dc3682be0b61791a1674b09c9234845882edadc219114f11961ed30e4bf14d72e3d49a9b2a9dc6bed42743cd7cf6946712ecfd58e429930c0c0ac754b00e97fcd0256ff26fcb812303487d49b94127f3071af79a0928764375e748e4869f6b9d313bcf9754da59a2b74bfd77593218223ab8a6771e5bca02ac6f34e42bca955159083d0a72543c03be43c24e2689a8b9efaff77a4ac2af164e5d52491b7e2cd5ad33f1da48e98b344093201e6f3f2ee3ba7ba8150479cebccc4681097743dacf70a9c4a38079b81c4a07b071b651a312f4809ea5937a7d59d6d164d8a94a04a3d6421db824f3ec33389320ee1f2d902df2092f8b20591155d841e0be073c4cf57b1f705b37cf9f42c9a9845325d87bd41d17f9802b1e3ad53793ed1a3222b3542420395a080b838b575933ca239d8093ca3b58b692923fc8b1bb15386ea666ac988765bfbf34454772a8b7a77a190eda53d42bf09fcf9c698ad6cbcf945ed8f425cfd10cd9f00fb0dec5950d2877b89072a91c53f0e3940ca4e2fdb1d0cb05c0c5708963f28282456c764b4c847d7fc4654a4d3b9fe24dd7d22a1515cfec18fbb4d7051474ab4494353567a35bde582e7917ab3154cca00dc5980ea8c25afa44b8a888cfe839c7a6e8ae0e46b6d80e8f55676d518d5bb0dd3d9a10a41a785737de9cba46e8ab56be87cd03178ede4f9fafbca8c8b4b681b3e8d7f1c6be9ef3b79eb2dd8edbb73bf1d2015258e39a0e4d1f3abced7e6ef99d47754409c2422b2d2731e7324d8ff90d9f20c17d8de5959e90bb0c4f39a3a83dab1668180bc2d6a52e3e24e4108b6c572c20a2714ad3c12a536b6b6882bd96f6079395f4cbfd2913db883a0c7e85dc5ba4ae1ccdedf45911315ca800942721da741426c5ed1f80d25cb2008f7542824504fe83004c9d9dda1732002ef614fc59d6bd5f1a12868b251eb1a9b67db27ed954ea2354d49f276ecfd50e1c1d9f2a0fe82f76f1c8a8e38cc25c406c307d2c5e03afbe432f8d594a1091d33021b0bb62d5bedc5b29a2c105a49693aa4e9361cd8cdd46d61d3da8324b51370a15cf88285e49b4c1e950eeab635e05bd76ee20d96d3eb69bdb03e90ba77cc973b0275c0b5ba88c7b48c4f8aa6d9aad4850b8b28515c4df6e81c3133e1f23f3e4b7327f0cdfda18f05ed3ca5b7de02e620fcf1e5ba3177f6189567fed7bf1e7bddbfb916c68dd2fb4adc8ae4252177735361d837a08507be0121365b6056f4a233e5d34d51498f9f9c3ea7a0e2b3c8153fa9b5f342bf5c088030381810e2c0838787d561044b1dd0c2d786e3d741cd2cd707c44e83fc0e072a379ee6583101a0dd79a40477b92d9abecdc46c23145bf3656705ec9d9b1800b9a58aaf79880f99853ec38f31f95d6ed65f1a6c4bc26b2a051f3162f73df3c2d422c24bd6d5177bbb932f6e113114c2cd4cff3fb1aa87da669d006aa992a8dcba2499184c805b27ab528057f0eb6b8f6b1f6e4b0c44747b3998050b69ccbb9420052facfd035fc5afab51f92badf159ad049b49994ec7ea99d475e68b0714ca1768479451853fcbf0840c2cb17b396b22959324c75ffc7c956a917dfc6ab9ed1f7acb97c72f1779c3711aa12b84c8b81eb7b868b58d9235d5f49bb9455bd5a1e2147224df21537e4c92e21c7d31964a141a79ac77e6d6038bccacae12a16aa5170583e9598b5e2a9e9369fe368fd2397a2c82e387247e37bb4f4524632c0cec380fdfd63a838807d1d4594f9ebb830c69843c09879e8692f9f6f6c3cf6877164325c870309e6d487c46beaf429aae47fad5027207977902fd3c363f95887e3e96db57101f55d28c180c95ae81628b9a80dc779f0fea07a89b362d97334caf0d5eecd5e697d35637da9392637049c25f78d7fbb6808d2d8afd86ecc7078f4a3697b9dbc5da729ad63e69e2a8de6b22f58f3a9d7e9b78a343662aa6d901a700bd4467fe57d66771fa5b56017e3a1ec2d0252a6544bbaed29ea58c67da6f11ae5e5763327f5f1a53cb6314c4262753ce6f3272fa4bfcc966d2152e440cce0c6f440012d6400152bd130a3b70161a6a837a662076770c3915bc8b5f9599ea32eff2880a34288ee493825e9991045183064b13c91609f3ce141fd6f8a61899ba9b66694ded9faacb757977bf6bb0b4d3bfb30d7e928849bfaa82ef67e2e34da78d336bf6e26e299af04c8adee8ed4184ca8a2959a87e615ac2ed01bfa844e0a9294e2077ed4a5df24ffdd16f0f4110173764c8c4e2bf806202a787b8cbd1bbde8b77fbe0788cf219b35a465015e0d1d312a69504d8ec097ce87808a86340eb663cc21162f78b4cd0dfefd562ba5b85dc5c9344296d51c5cc1951de6cdc9d17d15c907af10dace8521c24df12d40cfe7c780b76bed2f123ecd6a8074ac1916c0288856b3dca63a92b8e65a6b46b9816b60d56d741b1f222a09d5b52a0011535f6ec8c4f3dc75df58782016f8d8aeea31ea496921dcac30f218bdd1f5d1d322fbfd6713fd61826aff56585be11ac4274a9b93c3f2ee56ac3a72f57196dc254b09b5ca2329b94d59e4c89ba4f9c6bf9d69a8ea44eb92d9f30526125d3abaa150a9abdb76cb24a0a977c1ccdbfaab2209fc7f943643b3407612124401faf5935a7024130d823006df658295e2b45f0e01f118d31cc9f7a29bef83b380362b819d091b9f8eddc7c41733209a8f15684ebac6e11594e3d3ba9a4843ac68f519c63b5fc32beb3d79903fd908238039a13e5a6a57a3771e07d451237f991b8098cb49097197817da6724205d45a59f847b9180a9c83e58b4c2db8ccf1c81a83e7fd415b982bb4fa505fb25f5467e5792d50d21e3de06c24ff34b67bfbe5cc7743bee8fc1031c5bb38e173bc3e85509c1eec298bb2f05e6da4f0709e74b42b5c9a1b2b192ca2e2d20d87239bc0915ca657d1bda30d4f38e3e58e2965eff456896fc2d05e979b1c17be512dbbfd0ba562ef2a646e2bb8e849129c2f84e1ffd00de3eaf28d5f5b0e30503b47ce047fc89da983951661d6932b802000c26de727158191cc793f5ffe147f850d7eb686c7f7f4010ad30df4802353cc08dcf41285a7197b7704f9aad37669db91f1fb20edca9c4a21b64ea941ca60885a9698031b20980952dee0a2e09ab5b969a4325d4a070e40487318bb8aab3bed9d6f06753cc460afe6439e4c954f8e15a9ba13c7ed226556bbc4d528fc4547cd7d0ddd86590934fa19af671e1f14e3b59ba925a3f86332a54f6be39821565f979f9335b63f589c36a8536bb291d6fe8c514c7316b7ecf2823a873517069846822e7f6f13d26ed77e88b40bf91ad8b0f5c59ffcacfe15a2ccd6b024881c4b706151f99b14ae95b63c6b62970edd492477bb65fe10a4071b490823f09ca1f2a934520b484f32db548864cddc5ead0fd8bde024474cc6d08d3d563ef6e676cb7e753ed48de6cd93ca390c839b0c5891ea92221afcf0e4de530fd5657d6896caddfe741c1689a0fc23442c16c1f50656b67ac0e92531e90bc5c92713c91cf9aea0c8db6c8f063900fb7da0705c25ee996e7c79c27f4d7749c2e5b4b3fa347b872a40352a9982ee36c5e592c4747de22fd2c708e0186525287c2c5a523f8f43a5e1683b68b99c31f00258040a7f8de47fc2137907c9d1d2fdcdf1908fb9698b0ab2045d43855db39e2407f5f20e056bc93174604b0ed65407e70beefa84ed307

def tramos : Intervalos := [(6, 6), (7, 7), (8, 8), (9, 11), (12, 17), (18, 23), (24, 47), (48, 95), (96, 191), (192, 383), (384, 767), (768, 1535), (1536, 3071), (3072, 6143), (6144, 11206)]

def verifica := pasada 6 11207 inverso tramos

theorem exacta : Inversa 11207 inverso 28021 := by decide +kernel

theorem cubre : Cubre 6 11207 tramos := by
  intro r a b
  simp only [tramos,List.mem_cons,List.not_mem_nil,or_false]
  by_cases h6 : r≤6
  · exact ⟨(6,6),by simp,by change 6≤r;omega,h6⟩
  by_cases h7 : r≤7
  · exact ⟨(7,7),by simp,by change 7≤r;omega,h7⟩
  by_cases h8 : r≤8
  · exact ⟨(8,8),by simp,by change 8≤r;omega,h8⟩
  by_cases h9 : r≤11
  · exact ⟨(9,11),by simp,by change 9≤r;omega,h9⟩
  by_cases h12 : r≤17
  · exact ⟨(12,17),by simp,by change 12≤r;omega,h12⟩
  by_cases h18 : r≤23
  · exact ⟨(18,23),by simp,by change 18≤r;omega,h18⟩
  by_cases h24 : r≤47
  · exact ⟨(24,47),by simp,by change 24≤r;omega,h24⟩
  by_cases h48 : r≤95
  · exact ⟨(48,95),by simp,by change 48≤r;omega,h48⟩
  by_cases h96 : r≤191
  · exact ⟨(96,191),by simp,by change 96≤r;omega,h96⟩
  by_cases h192 : r≤383
  · exact ⟨(192,383),by simp,by change 192≤r;omega,h192⟩
  by_cases h384 : r≤767
  · exact ⟨(384,767),by simp,by change 384≤r;omega,h384⟩
  by_cases h768 : r≤1535
  · exact ⟨(768,1535),by simp,by change 768≤r;omega,h768⟩
  by_cases h1536 : r≤3071
  · exact ⟨(1536,3071),by simp,by change 1536≤r;omega,h1536⟩
  by_cases h3072 : r≤6143
  · exact ⟨(3072,6143),by simp,by change 3072≤r;omega,h3072⟩
  by_cases h6144 : r≤11206
  · exact ⟨(6144,11206),by simp,by change 6144≤r;omega,h6144⟩
  omega

private theorem r0 : Hecho verifica 0 128 := parte verifica 0 128 (by decide +kernel)
private theorem r128 : Hecho verifica 128 256 := parte verifica 128 128 (by decide +kernel)
private theorem r256 : Hecho verifica 256 384 := parte verifica 256 128 (by decide +kernel)
private theorem r384 : Hecho verifica 384 512 := parte verifica 384 128 (by decide +kernel)
private theorem r512 : Hecho verifica 512 640 := parte verifica 512 128 (by decide +kernel)
private theorem r640 : Hecho verifica 640 768 := parte verifica 640 128 (by decide +kernel)
private theorem r768 : Hecho verifica 768 896 := parte verifica 768 128 (by decide +kernel)
private theorem r896 : Hecho verifica 896 1024 := parte verifica 896 128 (by decide +kernel)
private theorem r1024 : Hecho verifica 1024 1152 := parte verifica 1024 128 (by decide +kernel)
private theorem r1152 : Hecho verifica 1152 1280 := parte verifica 1152 128 (by decide +kernel)
private theorem r1280 : Hecho verifica 1280 1408 := parte verifica 1280 128 (by decide +kernel)
private theorem r1408 : Hecho verifica 1408 1536 := parte verifica 1408 128 (by decide +kernel)
private theorem r1536 : Hecho verifica 1536 1664 := parte verifica 1536 128 (by decide +kernel)
private theorem r1664 : Hecho verifica 1664 1792 := parte verifica 1664 128 (by decide +kernel)
private theorem r1792 : Hecho verifica 1792 1920 := parte verifica 1792 128 (by decide +kernel)
private theorem r1920 : Hecho verifica 1920 2048 := parte verifica 1920 128 (by decide +kernel)
private theorem r2048 : Hecho verifica 2048 2176 := parte verifica 2048 128 (by decide +kernel)
private theorem r2176 : Hecho verifica 2176 2304 := parte verifica 2176 128 (by decide +kernel)
private theorem r2304 : Hecho verifica 2304 2432 := parte verifica 2304 128 (by decide +kernel)
private theorem r2432 : Hecho verifica 2432 2560 := parte verifica 2432 128 (by decide +kernel)
private theorem r2560 : Hecho verifica 2560 2688 := parte verifica 2560 128 (by decide +kernel)
private theorem r2688 : Hecho verifica 2688 2816 := parte verifica 2688 128 (by decide +kernel)
private theorem r2816 : Hecho verifica 2816 2944 := parte verifica 2816 128 (by decide +kernel)
private theorem r2944 : Hecho verifica 2944 3072 := parte verifica 2944 128 (by decide +kernel)
private theorem r3072 : Hecho verifica 3072 3200 := parte verifica 3072 128 (by decide +kernel)
private theorem r3200 : Hecho verifica 3200 3328 := parte verifica 3200 128 (by decide +kernel)
private theorem r3328 : Hecho verifica 3328 3456 := parte verifica 3328 128 (by decide +kernel)
private theorem r3456 : Hecho verifica 3456 3584 := parte verifica 3456 128 (by decide +kernel)
private theorem r3584 : Hecho verifica 3584 3712 := parte verifica 3584 128 (by decide +kernel)
private theorem r3712 : Hecho verifica 3712 3840 := parte verifica 3712 128 (by decide +kernel)
private theorem r3840 : Hecho verifica 3840 3968 := parte verifica 3840 128 (by decide +kernel)
private theorem r3968 : Hecho verifica 3968 4096 := parte verifica 3968 128 (by decide +kernel)
private theorem r4096 : Hecho verifica 4096 4224 := parte verifica 4096 128 (by decide +kernel)
private theorem r4224 : Hecho verifica 4224 4352 := parte verifica 4224 128 (by decide +kernel)
private theorem r4352 : Hecho verifica 4352 4480 := parte verifica 4352 128 (by decide +kernel)
private theorem r4480 : Hecho verifica 4480 4608 := parte verifica 4480 128 (by decide +kernel)
private theorem r4608 : Hecho verifica 4608 4736 := parte verifica 4608 128 (by decide +kernel)
private theorem r4736 : Hecho verifica 4736 4864 := parte verifica 4736 128 (by decide +kernel)
private theorem r4864 : Hecho verifica 4864 4992 := parte verifica 4864 128 (by decide +kernel)
private theorem r4992 : Hecho verifica 4992 5120 := parte verifica 4992 128 (by decide +kernel)
private theorem r5120 : Hecho verifica 5120 5248 := parte verifica 5120 128 (by decide +kernel)
private theorem r5248 : Hecho verifica 5248 5376 := parte verifica 5248 128 (by decide +kernel)
private theorem r5376 : Hecho verifica 5376 5504 := parte verifica 5376 128 (by decide +kernel)
private theorem r5504 : Hecho verifica 5504 5632 := parte verifica 5504 128 (by decide +kernel)
private theorem r5632 : Hecho verifica 5632 5760 := parte verifica 5632 128 (by decide +kernel)
private theorem r5760 : Hecho verifica 5760 5888 := parte verifica 5760 128 (by decide +kernel)
private theorem r5888 : Hecho verifica 5888 6016 := parte verifica 5888 128 (by decide +kernel)
private theorem r6016 : Hecho verifica 6016 6144 := parte verifica 6016 128 (by decide +kernel)
private theorem r6144 : Hecho verifica 6144 6272 := parte verifica 6144 128 (by decide +kernel)
private theorem r6272 : Hecho verifica 6272 6400 := parte verifica 6272 128 (by decide +kernel)
private theorem r6400 : Hecho verifica 6400 6528 := parte verifica 6400 128 (by decide +kernel)
private theorem r6528 : Hecho verifica 6528 6656 := parte verifica 6528 128 (by decide +kernel)
private theorem r6656 : Hecho verifica 6656 6784 := parte verifica 6656 128 (by decide +kernel)
private theorem r6784 : Hecho verifica 6784 6912 := parte verifica 6784 128 (by decide +kernel)
private theorem r6912 : Hecho verifica 6912 7040 := parte verifica 6912 128 (by decide +kernel)
private theorem r7040 : Hecho verifica 7040 7168 := parte verifica 7040 128 (by decide +kernel)
private theorem r7168 : Hecho verifica 7168 7296 := parte verifica 7168 128 (by decide +kernel)
private theorem r7296 : Hecho verifica 7296 7424 := parte verifica 7296 128 (by decide +kernel)
private theorem r7424 : Hecho verifica 7424 7552 := parte verifica 7424 128 (by decide +kernel)
private theorem r7552 : Hecho verifica 7552 7680 := parte verifica 7552 128 (by decide +kernel)
private theorem r7680 : Hecho verifica 7680 7808 := parte verifica 7680 128 (by decide +kernel)
private theorem r7808 : Hecho verifica 7808 7936 := parte verifica 7808 128 (by decide +kernel)
private theorem r7936 : Hecho verifica 7936 8064 := parte verifica 7936 128 (by decide +kernel)
private theorem r8064 : Hecho verifica 8064 8192 := parte verifica 8064 128 (by decide +kernel)
private theorem r8192 : Hecho verifica 8192 8320 := parte verifica 8192 128 (by decide +kernel)
private theorem r8320 : Hecho verifica 8320 8448 := parte verifica 8320 128 (by decide +kernel)
private theorem r8448 : Hecho verifica 8448 8576 := parte verifica 8448 128 (by decide +kernel)
private theorem r8576 : Hecho verifica 8576 8704 := parte verifica 8576 128 (by decide +kernel)
private theorem r8704 : Hecho verifica 8704 8832 := parte verifica 8704 128 (by decide +kernel)
private theorem r8832 : Hecho verifica 8832 8960 := parte verifica 8832 128 (by decide +kernel)
private theorem r8960 : Hecho verifica 8960 9088 := parte verifica 8960 128 (by decide +kernel)
private theorem r9088 : Hecho verifica 9088 9216 := parte verifica 9088 128 (by decide +kernel)
private theorem r9216 : Hecho verifica 9216 9344 := parte verifica 9216 128 (by decide +kernel)
private theorem r9344 : Hecho verifica 9344 9472 := parte verifica 9344 128 (by decide +kernel)
private theorem r9472 : Hecho verifica 9472 9600 := parte verifica 9472 128 (by decide +kernel)
private theorem r9600 : Hecho verifica 9600 9728 := parte verifica 9600 128 (by decide +kernel)
private theorem r9728 : Hecho verifica 9728 9856 := parte verifica 9728 128 (by decide +kernel)
private theorem r9856 : Hecho verifica 9856 9984 := parte verifica 9856 128 (by decide +kernel)
private theorem r9984 : Hecho verifica 9984 10112 := parte verifica 9984 128 (by decide +kernel)
private theorem r10112 : Hecho verifica 10112 10240 := parte verifica 10112 128 (by decide +kernel)
private theorem r10240 : Hecho verifica 10240 10368 := parte verifica 10240 128 (by decide +kernel)
private theorem r10368 : Hecho verifica 10368 10496 := parte verifica 10368 128 (by decide +kernel)
private theorem r10496 : Hecho verifica 10496 10624 := parte verifica 10496 128 (by decide +kernel)
private theorem r10624 : Hecho verifica 10624 10752 := parte verifica 10624 128 (by decide +kernel)
private theorem r10752 : Hecho verifica 10752 10880 := parte verifica 10752 128 (by decide +kernel)
private theorem r10880 : Hecho verifica 10880 11008 := parte verifica 10880 128 (by decide +kernel)
private theorem r11008 : Hecho verifica 11008 11136 := parte verifica 11008 128 (by decide +kernel)
private theorem r11136 : Hecho verifica 11136 11207 := parte verifica 11136 71 (by decide +kernel)

theorem todo : Hecho verifica 0 11207 :=
  (junta (junta (junta (junta (junta (junta r0 r128) (junta r256 (junta r384 r512))) (junta (junta r640 (junta r768 r896)) (junta r1024 (junta r1152 r1280)))) (junta (junta (junta r1408 r1536) (junta r1664 (junta r1792 r1920))) (junta (junta r2048 (junta r2176 r2304)) (junta r2432 (junta r2560 r2688))))) (junta (junta (junta (junta r2816 r2944) (junta r3072 (junta r3200 r3328))) (junta (junta r3456 (junta r3584 r3712)) (junta r3840 (junta r3968 r4096)))) (junta (junta (junta r4224 r4352) (junta r4480 (junta r4608 r4736))) (junta (junta r4864 (junta r4992 r5120)) (junta r5248 (junta r5376 r5504)))))) (junta (junta (junta (junta (junta r5632 r5760) (junta r5888 (junta r6016 r6144))) (junta (junta r6272 (junta r6400 r6528)) (junta r6656 (junta r6784 r6912)))) (junta (junta (junta r7040 r7168) (junta r7296 (junta r7424 r7552))) (junta (junta r7680 (junta r7808 r7936)) (junta r8064 (junta r8192 r8320))))) (junta (junta (junta (junta r8448 r8576) (junta r8704 (junta r8832 r8960))) (junta (junta r9088 (junta r9216 r9344)) (junta r9472 (junta r9600 r9728)))) (junta (junta (junta r9856 r9984) (junta r10112 (junta r10240 r10368))) (junta (junta r10496 (junta r10624 r10752)) (junta r10880 (junta r11008 r11136)))))))

theorem vale : Aviso 6 11207 :=
  intervalo exacta (by decide) cubre (fun P h=>todo P (Nat.zero_le _) h)

end CodexBMargenDeSeis
#print axioms CodexBMargenDeSeis.exacta
#print axioms CodexBMargenDeSeis.cubre
#print axioms CodexBMargenDeSeis.todo
#print axioms CodexBMargenDeSeis.vale
