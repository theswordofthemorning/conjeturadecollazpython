import CodexBExcluyeCopias

/- Codex B · Certificados obtenidos por CodexBCopiasV.py.
   El núcleo comprueba las trayectorias y todas las exclusiones. -/
namespace CodexBTablasV
open CodexBDosCopias CodexBExcluyeCopias CodexBVRepetidas
set_option maxHeartbeats 0
variable {w : ℕ}

def lista23 : List ℕ := [
  22987, 57521, 92049, 126538, 161056, 195505, 230104,
  264651, 298955, 333610, 368202, 402737, 435786, 471768,
  506297, 540824, 575320, 609857, 644299, 678885, 713425,
  747928, 782112, 816985, 851417, 885541, 920549, 954922,
  989592, 1023896, 1058609, 1092802, 1127320, 1162204, 1196232,
  1231239, 1265768, 1300273, 1334808, 1369304, 1403825, 1438273,
  1472872, 1505969, 1541925, 1574872, 1610968, 1645401, 1680017,
  1714536, 1749057, 1783494, 1818073, 1852619, 1887121, 1919960,
  1956184, 1990705, 2024869, 2059737, 2092832, 2128785, 2163224,
  2197809, 2232330, 2266873, 2301398, 2335897, 2370341, 2404960,
  2439473, 2473880, 2508465, 2543033, 2577565, 2612057, 2646593,
  2681125, 2715651, 2750129, 2784600, 2819121, 2853721, 2888250,
  2922776, 2957276, 2991816, 3024856, 3059417, 3095370, 3129880,
  3164056, 3198940, 3233376, 3267627, 3302360, 3336997, 3371544,
  3405981, 3440536, 3475089, 3509632, 3544152, 3578661, 3613192,
  3647688, 3682201, 3716753, 3751256, 3785793, 3820320, 3854809,
  3889352, 3923761, 3958346, 3992920, 4027441, 4061970, 4096473,
  4131010, 4165533, 4200033, 4234213, 4269016, 4303576, 4338048,
  4372660, 4407153, 4441700, 4476197, 4510680, 4545261, 4579784,
  4614301, 4648736, 4683185, 4717861, 4752386, 4786888, 4821393,
  4855589, 4890417, 4924632, 4959509, 4993969, 5028552, 5063077,
  5097600, 5132101, 5166513, 5201163, 5235659, 5270193, 5304704,
  5339225, 5373768, 5408288, 5442449, 5477328, 5511754, 5546368,
  5580888, 5615392, 5649925, 5684453, 5718978, 5753137, 5787595,
  5822424, 5857064, 5891493, 5926082, 5960601, 5995143, 6029668,
  6064165, 6098609, 6133169, 6167746, 6202264, 6236795, 6271290,
  6305835, 6338920, 6374857, 6409393, 6443864, 6478436, 6512954,
  6547484, 6581977, 6616523, 6651045, 6685528, 6720085, 6754505,
  6789080, 6823641, 6858149, 6892325, 6927211, 6961736, 6996235,
  7030680, 7065297, 7099813, 7134251, 7168840, 7203361, 7237899,
  7272395, 7306929, 7341464, 7375882, 7410504, 7445024, 7479496,
  7514059, 7548490, 7583008, 7617240, 7652145, 7686617, 7721161,
  7755360, 7790145, 7824344, 7858904, 7893803, 7928281, 7962840,
  7997336, 8031525, 8066408, 8100907, 8135429, 8169880, 8204491,
  8239000, 8273530, 8308000, 8342571, 8377089]
theorem copia23 : Copia 2 0 23 5 1 (aplica 23 5 lista23) := by
  apply CodexBDosCopias.tabla (by decide) (by decide +kernel)
  decide +kernel

def lista24 : List ℕ := [
  46024, 112049, 184101, 253145, 322148, 391225, 460232,
  529304, 597912, 667403, 735705, 805477, 874528, 943560,
  1012593, 1081649, 1150681, 1219736, 1288736, 1357784, 1426853,
  1495907, 1564939, 1633969, 1702872, 1772064, 1841116, 1910048,
  1979185, 2047793, 2114392, 2186283, 2254641, 2321368, 2393376,
  2461643, 2531537, 2600522, 2669617, 2738661, 2806987, 2876568,
  2945745, 3014105, 3083872, 3152869, 3221937, 3290801, 3360037,
  3429073, 3498117, 3564289, 3636197, 3705240, 3774245, 3843288,
  3912369, 3981208, 4049738, 4119499, 4188544, 4257573, 4326616,
  4395672, 4462513, 4533745, 4602798, 4671793, 4740704, 4809922,
  4878913, 4947761, 5017052, 5086065, 5155130, 5224113, 5293208,
  5362251, 5431260, 5499608, 5569369, 5638429, 5707441, 5776331,
  5845553, 5914588, 5983633, 6052680, 6121672, 6190513, 6259808,
  6328793, 6397882, 6466754, 6535896, 6605001, 6674016, 6743089,
  6812121, 6881073, 6950181, 7019265, 7088305, 7157344, 7226385,
  7295435, 7364401, 7433509, 7502564, 7570888, 7640641, 7709643,
  7778705, 7847768, 7913873, 7985841, 8054449, 8123943, 8192971,
  8262023, 8331066, 8400066, 8468953, 8538072, 8607153, 8676097,
  8745320, 8813528, 8883403, 8952394, 9021400, 9090522, 9159569,
  9228616, 9297473, 9366699, 9435722, 9504775, 9573777, 9642840,
  9711904, 9778072, 9849995, 9918855, 9987889, 10057105, 10126154,
  10195204, 10264202, 10332568, 10402328, 10471320, 10540235, 10609409,
  10678473, 10747537, 10816577, 10885593, 10954657, 11023704, 11092737,
  11161777, 11230785, 11299850, 11368907, 11437959, 11506976, 11576024,
  11645085, 11714129, 11782986, 11852213, 11921256, 11990293, 12059339,
  12128330, 12196697, 12266277, 12335495, 12404529, 12473547, 12541916,
  12611672, 12680665, 12749713, 12818792, 12887840, 12956875, 13025681,
  13094859, 13163993, 13233048, 13302090, 13371057, 13439960, 13509220,
  13578264, 13647304, 13716298, 13785376, 13854425, 13923473, 13992473,
  14061528, 14130597, 14199644, 14268683, 14337681, 14406721, 14475808,
  14544793, 14613848, 14682929, 14751800, 14821009, 14890049, 14959104,
  15028121, 15097177, 15166229, 15235229, 15304136, 15373355, 15442400,
  15511257, 15580482, 15649496, 15718557, 15787608, 15856601, 15925681,
  15994673, 16063765, 16132817, 16201816, 16270858, 16339941, 16408984,
  16478001, 16546776, 16616001, 16685144, 16754181]
theorem copia24 : Copia 2 0 24 5 1 (aplica 24 5 lista24) := by
  apply CodexBDosCopias.tabla (by decide) (by decide +kernel)
  decide +kernel

def lista27 : List ℕ := [
  1104600, 2761675, 4418520, 6075680, 7732697, 9389713, 11046705,
  12703704, 14360472, 16016672, 17602481, 19331761, 20988760, 22645770,
  24302795, 25958321, 27616544, 29273817, 30929752, 32587569, 34244568,
  35901841, 37558858, 39215873, 40868568, 42529624, 44186901, 45843912,
  47500248, 49157925, 50814940, 52454688, 54128954, 55785945, 57442705,
  59099978, 60756952, 62412721, 64070944, 65726937, 67385009, 69041969,
  70698968, 72356041, 74013063, 75667377, 77327064, 78984088, 80640984,
  82297816, 83954648, 85612128, 87268056, 88925873, 90581976, 92240160,
  93897105, 95554113, 97211185, 98868197, 100525208, 102181848, 103839153,
  105420721, 107153240, 108810187, 110462936, 112105393, 113781280, 115438289,
  117095281, 118752305, 120404952, 122066321, 123723329, 125380273, 127037337,
  128694360, 130351371, 132008369, 133661073]
theorem copia27 : Copia 2 0 27 4 1 (aplica 27 4 lista27) := by
  apply CodexBDosCopias.tabla (by decide) (by decide +kernel)
  decide +kernel

def lista32 : List ℕ := [
  35349464, 88373169, 141397963, 194422346, 247446488, 300470826, 353495240,
  406484913, 459541464, 512568101, 565592264, 618613720, 671638816, 724665125,
  777689547, 830713816, 883738117, 936762411, 989786689, 1042810840, 1095697189,
  1148857304, 1201883848, 1254908104, 1305723080, 1360956709, 1413981000, 1467005288,
  1520028632, 1573053861, 1626078129, 1679102425, 1732126680, 1785150424, 1838175297,
  1891199588, 1944221617, 1997213643, 2050272450, 2103296728, 2156320689, 2209345312,
  2262369568, 2315393881, 2368418176, 2421442456, 2474466745, 2527490993, 2580515289,
  2633539480, 2686563761, 2739587649, 2792603848, 2845636765, 2898661041, 2951685336,
  3004709592, 3057732568, 3110758193, 3163782488, 3216806744, 3269831064, 3322855320,
  3375879601, 3428903385, 3481928216, 3534950347, 3587976778, 3641000920, 3694024625,
  3747049649, 3800073905, 3853097688, 3906087896, 3959146801, 4012171057, 4065194840,
  4118219665, 4171243921, 4224268235, 4277283800]
theorem copia32 : Copia 2 0 32 4 1 (aplica 32 4 lista32) := by
  apply CodexBDosCopias.tabla (by decide) (by decide +kernel)
  decide +kernel

def lista44 : List ℕ := [
  434374964056, 1085937306584, 1737499855832, 2389055674289, 3033837639601, 3692185537496, 4343749640593,
  4995305458648, 5645177755569, 6298012784561, 6949999424945, 7601535358897, 8253124317131, 8904686737329,
  9556249209305, 10207785143256, 10859374101464, 11510936541105, 12162498992049, 12786913004504, 13465623885745,
  14117186331936, 14768748776408, 15420311224113, 16071873670104, 16723436115889, 17374998562378]
theorem copia44 : Copia 2 0 44 3 1 (aplica 44 3 lista44) := by
  apply CodexBDosCopias.tabla (by decide) (by decide +kernel)
  decide +kernel

def lista49 : List ℕ := [
  13886424632280, 34749997124568, 55599942375345, 76449993673688, 97299991120856, 118149976968152, 138131238570968,
  159849986773937, 180699984841688, 201549983271896, 222386407380913, 243249979873201, 264099129759665, 284949976423128,
  305799974697944, 326649969658840, 347499971234776, 368349969522584, 389199967797448, 410049966020529, 430899964347173,
  451749962618801, 472382773414872, 493449959171761, 514299957446616, 535149952407473, 555999953996353]
theorem copia49 : Copia 2 0 49 3 1 (aplica 49 3 lista49) := by
  apply CodexBDosCopias.tabla (by decide) (by decide +kernel)
  decide +kernel

theorem excluye21 : ¬Dos 21 w := by
  intro g
  have u := tope g
  rcases (show w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 ∨ w=8 ∨ w=9 ∨ w=10 ∨ w=11 ∨ w=12 ∨ w=13 ∨ w=14 ∨ w=15 ∨ w=16 ∨ w=17 ∨ w=18 ∨ w=19 ∨ w=20 ∨ w=21 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=1) (by decide +kernel) g
  · exact excluye (n:=1) (by decide +kernel) g
  · exact excluye (n:=5) (by decide +kernel) g
  · exact excluye (n:=47) (by decide +kernel) g
  · exact excluye (n:=23) (by decide +kernel) g
  · exact excluye (n:=2) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g

theorem excluye22 : ¬Dos 22 w := by
  intro g
  have u := tope g
  rcases (show w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 ∨ w=8 ∨ w=9 ∨ w=10 ∨ w=11 ∨ w=12 ∨ w=13 ∨ w=14 ∨ w=15 ∨ w=16 ∨ w=17 ∨ w=18 ∨ w=19 ∨ w=20 ∨ w=21 ∨ w=22 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=14) (by decide +kernel) g
  · exact excluye (n:=6) (by decide +kernel) g
  · exact excluye (n:=8) (by decide +kernel) g
  · exact excluye (n:=26) (by decide +kernel) g
  · exact excluye (n:=17) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g

theorem excluye23 (l : w≠5) : ¬Dos 23 w := by
  intro g
  have u := tope g
  rcases (show w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=6 ∨ w=7 ∨ w=8 ∨ w=9 ∨ w=10 ∨ w=11 ∨ w=12 ∨ w=13 ∨ w=14 ∨ w=15 ∨ w=16 ∨ w=17 ∨ w=18 ∨ w=19 ∨ w=20 ∨ w=21 ∨ w=22 ∨ w=23 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=8) (by decide +kernel) g
  · exact excluye (n:=593) (by decide +kernel) g
  · exact excluye (n:=344) (by decide +kernel) g
  · exact excluye (n:=35) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g
  · exact excluye (n:=0) (by decide +kernel) g

theorem excluye25 : ¬Dos 25 4 := excluye (n:=11) (by decide +kernel)
theorem excluye30 : ¬Dos 30 4 := excluye (n:=17) (by decide +kernel)
theorem excluye42 : ¬Dos 42 3 := excluye (n:=24) (by decide +kernel)
theorem excluye47 : ¬Dos 47 3 := excluye (n:=26) (by decide +kernel)

end CodexBTablasV
#print axioms CodexBTablasV.copia23
#print axioms CodexBTablasV.copia24
#print axioms CodexBTablasV.copia27
#print axioms CodexBTablasV.copia32
#print axioms CodexBTablasV.copia44
#print axioms CodexBTablasV.copia49
#print axioms CodexBTablasV.excluye21
#print axioms CodexBTablasV.excluye22
#print axioms CodexBTablasV.excluye23
#print axioms CodexBTablasV.excluye25
#print axioms CodexBTablasV.excluye30
#print axioms CodexBTablasV.excluye42
#print axioms CodexBTablasV.excluye47
