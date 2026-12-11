import Std

namespace VicunasCicloDelTrio

/-- Estado del mapa positivo sobre numeradores de denominador 545747 y su peso. -/
def avanzar : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, estado => estado
  | t+1, (x, s) =>
      if x%2 = 0 then avanzar t (x/2, s)
      else avanzar t ((3*x+545747)/2, s+1)

theorem sumar (i j : Nat) (estado : Nat × Nat) :
    avanzar (i+j) estado = avanzar j (avanzar i estado) := by
  induction i generalizing estado with
  | zero => simp [avanzar]
  | succ i ih =>
    rcases estado with ⟨x,s⟩
    rw [Nat.succ_add]
    simp only [avanzar]
    split <;> apply ih

private theorem concatenar {i j : Nat} {a b c : Nat × Nat}
    (h : avanzar i a = b) (k : avanzar j b = c) : avanzar (i+j) a = c := by
  rw [sumar, h, k]

/- Cada igualdad entre puntos de control se decide en el núcleo. Los puntos
   sólo facilitan la verificación por bloques; su composición cubre cada paso. -/
set_option maxRecDepth 8192
set_option Elab.async false
private theorem hasta_segunda0 : avanzar 1000 (12046, 0) = (25166812, 496) := by decide +kernel
private theorem hasta_segunda1 : avanzar 1000 (25166812, 496) = (10950013, 998) := by decide +kernel
private theorem hasta_segunda2 : avanzar 1000 (10950013, 998) = (195161, 1499) := by decide +kernel
private theorem hasta_segunda3 : avanzar 1000 (195161, 1499) = (775522, 2001) := by decide +kernel
private theorem hasta_segunda4 : avanzar 1000 (775522, 2001) = (819436, 2521) := by decide +kernel
private theorem hasta_segunda5 : avanzar 1000 (819436, 2521) = (10169456, 2995) := by decide +kernel
private theorem hasta_segunda6 : avanzar 1000 (10169456, 2995) = (1820234, 3474) := by decide +kernel
private theorem hasta_segunda7 : avanzar 1000 (1820234, 3474) = (2092639, 3968) := by decide +kernel
private theorem hasta_segunda8 : avanzar 1000 (2092639, 3968) = (531725, 4484) := by decide +kernel
private theorem hasta_segunda9 : avanzar 1000 (531725, 4484) = (282494, 4995) := by decide +kernel
private theorem hasta_segunda10 : avanzar 1000 (282494, 4995) = (831046, 5485) := by decide +kernel
private theorem hasta_segunda11 : avanzar 1000 (831046, 5485) = (175448, 5972) := by decide +kernel
private theorem hasta_segunda12 : avanzar 1000 (175448, 5972) = (24400390, 6456) := by decide +kernel
private theorem hasta_segunda13 : avanzar 1000 (24400390, 6456) = (269330, 6959) := by decide +kernel
private theorem hasta_segunda14 : avanzar 1000 (269330, 6959) = (360740, 7460) := by decide +kernel
private theorem hasta_segunda15 : avanzar 1000 (360740, 7460) = (1439275, 7942) := by decide +kernel
private theorem hasta_segunda16 : avanzar 1000 (1439275, 7942) = (1355995, 8440) := by decide +kernel
private theorem hasta_segunda17 : avanzar 1000 (1355995, 8440) = (395074, 8968) := by decide +kernel
private theorem hasta_segunda18 : avanzar 1000 (395074, 8968) = (25352602, 9449) := by decide +kernel
private theorem hasta_segunda19 : avanzar 1000 (25352602, 9449) = (704686, 9945) := by decide +kernel
private theorem hasta_segunda20 : avanzar 1000 (704686, 9945) = (15560194, 10469) := by decide +kernel
private theorem hasta_segunda21 : avanzar 1000 (15560194, 10469) = (108266, 10938) := by decide +kernel
private theorem hasta_segunda22 : avanzar 1000 (108266, 10938) = (4412846, 11416) := by decide +kernel
private theorem hasta_segunda23 : avanzar 1000 (4412846, 11416) = (2792668, 11909) := by decide +kernel
private theorem hasta_segunda24 : avanzar 1000 (2792668, 11909) = (73330, 12408) := by decide +kernel
private theorem hasta_segunda25 : avanzar 1000 (73330, 12408) = (930475, 12902) := by decide +kernel
private theorem hasta_segunda26 : avanzar 1000 (930475, 12902) = (118643, 13394) := by decide +kernel
private theorem hasta_segunda27 : avanzar 1000 (118643, 13394) = (30106, 13902) := by decide +kernel
private theorem hasta_segunda28 : avanzar 1000 (30106, 13902) = (2967043, 14401) := by decide +kernel
private theorem hasta_segunda29 : avanzar 1000 (2967043, 14401) = (1200626, 14905) := by decide +kernel
private theorem hasta_segunda30 : avanzar 1000 (1200626, 14905) = (2073100, 15407) := by decide +kernel
private theorem hasta_segunda31 : avanzar 1000 (2073100, 15407) = (8827006, 15921) := by decide +kernel
private theorem hasta_segunda32 : avanzar 1000 (8827006, 15921) = (2566513, 16393) := by decide +kernel
private theorem hasta_segunda33 : avanzar 1000 (2566513, 16393) = (22666, 16888) := by decide +kernel
private theorem hasta_segunda34 : avanzar 1000 (22666, 16888) = (764168, 17386) := by decide +kernel
private theorem hasta_segunda35 : avanzar 1000 (764168, 17386) = (40495, 17873) := by decide +kernel
private theorem hasta_segunda36 : avanzar 1000 (40495, 17873) = (587530, 18378) := by decide +kernel
private theorem hasta_segunda37 : avanzar 1000 (587530, 18378) = (636017, 18870) := by decide +kernel
private theorem hasta_segunda38 : avanzar 1000 (636017, 18870) = (7821569, 19370) := by decide +kernel
private theorem hasta_segunda39 : avanzar 1000 (7821569, 19370) = (857485, 19882) := by decide +kernel
private theorem hasta_segunda40 : avanzar 1000 (857485, 19882) = (3151228, 20381) := by decide +kernel
private theorem hasta_segunda41 : avanzar 1000 (3151228, 20381) = (1009435, 20894) := by decide +kernel
private theorem hasta_segunda42 : avanzar 1000 (1009435, 20894) = (63347, 21400) := by decide +kernel
private theorem hasta_segunda43 : avanzar 1000 (63347, 21400) = (984145, 21901) := by decide +kernel
private theorem hasta_segunda44 : avanzar 1000 (984145, 21901) = (10071616, 22411) := by decide +kernel
private theorem hasta_segunda45 : avanzar 1000 (10071616, 22411) = (884557, 22915) := by decide +kernel
private theorem hasta_segunda46 : avanzar 1000 (884557, 22915) = (2444015, 23376) := by decide +kernel
private theorem hasta_segunda47 : avanzar 1000 (2444015, 23376) = (2768806, 23871) := by decide +kernel
private theorem hasta_segunda48 : avanzar 1000 (2768806, 23871) = (1963118, 24346) := by decide +kernel
private theorem hasta_segunda49 : avanzar 1000 (1963118, 24346) = (65355934, 24846) := by decide +kernel
private theorem hasta_segunda50 : avanzar 1000 (65355934, 24846) = (756013, 25352) := by decide +kernel
private theorem hasta_segunda51 : avanzar 1000 (756013, 25352) = (1068214, 25858) := by decide +kernel
private theorem hasta_segunda52 : avanzar 1000 (1068214, 25858) = (1921711, 26350) := by decide +kernel
private theorem hasta_segunda53 : avanzar 1000 (1921711, 26350) = (4291436, 26842) := by decide +kernel
private theorem hasta_segunda54 : avanzar 1000 (4291436, 26842) = (293636, 27340) := by decide +kernel
private theorem hasta_segunda55 : avanzar 1000 (293636, 27340) = (251030, 27836) := by decide +kernel
private theorem hasta_segunda56 : avanzar 1000 (251030, 27836) = (697493, 28340) := by decide +kernel
private theorem hasta_segunda57 : avanzar 1000 (697493, 28340) = (388819, 28853) := by decide +kernel
private theorem hasta_segunda58 : avanzar 1000 (388819, 28853) = (160567, 29338) := by decide +kernel
private theorem hasta_segunda59 : avanzar 1000 (160567, 29338) = (2822392, 29833) := by decide +kernel
private theorem hasta_segunda60 : avanzar 1000 (2822392, 29833) = (604621, 30325) := by decide +kernel
private theorem hasta_segunda61 : avanzar 1000 (604621, 30325) = (12800659, 30811) := by decide +kernel
private theorem hasta_segunda62 : avanzar 1000 (12800659, 30811) = (1674082, 31326) := by decide +kernel
private theorem hasta_segunda63 : avanzar 1000 (1674082, 31326) = (131359, 31849) := by decide +kernel
private theorem hasta_segunda64 : avanzar 1000 (131359, 31849) = (895325, 32364) := by decide +kernel
private theorem hasta_segunda65 : avanzar 1000 (895325, 32364) = (1041310, 32852) := by decide +kernel
private theorem hasta_segunda66 : avanzar 1000 (1041310, 32852) = (4000243, 33372) := by decide +kernel
private theorem hasta_segunda67 : avanzar 1000 (4000243, 33372) = (163625, 33895) := by decide +kernel
private theorem hasta_segunda68 : avanzar 880 (163625, 33895) = (263800, 34330) := by decide +kernel

theorem hasta_segunda : avanzar 68880 (12046, 0) = (263800, 34330) :=
  (@concatenar 64000 4880 (12046, 0) (131359, 31849) (263800, 34330)
  (@concatenar 32000 32000 (12046, 0) (8827006, 15921) (131359, 31849)
    (@concatenar 16000 16000 (12046, 0) (1439275, 7942) (8827006, 15921)
      (@concatenar 8000 8000 (12046, 0) (2092639, 3968) (1439275, 7942)
        (@concatenar 4000 4000 (12046, 0) (775522, 2001) (2092639, 3968)
          (@concatenar 2000 2000 (12046, 0) (10950013, 998) (775522, 2001)
            (@concatenar 1000 1000 (12046, 0) (25166812, 496) (10950013, 998)
              hasta_segunda0
              hasta_segunda1)
            (@concatenar 1000 1000 (10950013, 998) (195161, 1499) (775522, 2001)
              hasta_segunda2
              hasta_segunda3))
          (@concatenar 2000 2000 (775522, 2001) (10169456, 2995) (2092639, 3968)
            (@concatenar 1000 1000 (775522, 2001) (819436, 2521) (10169456, 2995)
              hasta_segunda4
              hasta_segunda5)
            (@concatenar 1000 1000 (10169456, 2995) (1820234, 3474) (2092639, 3968)
              hasta_segunda6
              hasta_segunda7)))
        (@concatenar 4000 4000 (2092639, 3968) (175448, 5972) (1439275, 7942)
          (@concatenar 2000 2000 (2092639, 3968) (282494, 4995) (175448, 5972)
            (@concatenar 1000 1000 (2092639, 3968) (531725, 4484) (282494, 4995)
              hasta_segunda8
              hasta_segunda9)
            (@concatenar 1000 1000 (282494, 4995) (831046, 5485) (175448, 5972)
              hasta_segunda10
              hasta_segunda11))
          (@concatenar 2000 2000 (175448, 5972) (269330, 6959) (1439275, 7942)
            (@concatenar 1000 1000 (175448, 5972) (24400390, 6456) (269330, 6959)
              hasta_segunda12
              hasta_segunda13)
            (@concatenar 1000 1000 (269330, 6959) (360740, 7460) (1439275, 7942)
              hasta_segunda14
              hasta_segunda15))))
      (@concatenar 8000 8000 (1439275, 7942) (2792668, 11909) (8827006, 15921)
        (@concatenar 4000 4000 (1439275, 7942) (704686, 9945) (2792668, 11909)
          (@concatenar 2000 2000 (1439275, 7942) (395074, 8968) (704686, 9945)
            (@concatenar 1000 1000 (1439275, 7942) (1355995, 8440) (395074, 8968)
              hasta_segunda16
              hasta_segunda17)
            (@concatenar 1000 1000 (395074, 8968) (25352602, 9449) (704686, 9945)
              hasta_segunda18
              hasta_segunda19))
          (@concatenar 2000 2000 (704686, 9945) (108266, 10938) (2792668, 11909)
            (@concatenar 1000 1000 (704686, 9945) (15560194, 10469) (108266, 10938)
              hasta_segunda20
              hasta_segunda21)
            (@concatenar 1000 1000 (108266, 10938) (4412846, 11416) (2792668, 11909)
              hasta_segunda22
              hasta_segunda23)))
        (@concatenar 4000 4000 (2792668, 11909) (30106, 13902) (8827006, 15921)
          (@concatenar 2000 2000 (2792668, 11909) (930475, 12902) (30106, 13902)
            (@concatenar 1000 1000 (2792668, 11909) (73330, 12408) (930475, 12902)
              hasta_segunda24
              hasta_segunda25)
            (@concatenar 1000 1000 (930475, 12902) (118643, 13394) (30106, 13902)
              hasta_segunda26
              hasta_segunda27))
          (@concatenar 2000 2000 (30106, 13902) (1200626, 14905) (8827006, 15921)
            (@concatenar 1000 1000 (30106, 13902) (2967043, 14401) (1200626, 14905)
              hasta_segunda28
              hasta_segunda29)
            (@concatenar 1000 1000 (1200626, 14905) (2073100, 15407) (8827006, 15921)
              hasta_segunda30
              hasta_segunda31)))))
    (@concatenar 16000 16000 (8827006, 15921) (2768806, 23871) (131359, 31849)
      (@concatenar 8000 8000 (8827006, 15921) (857485, 19882) (2768806, 23871)
        (@concatenar 4000 4000 (8827006, 15921) (40495, 17873) (857485, 19882)
          (@concatenar 2000 2000 (8827006, 15921) (22666, 16888) (40495, 17873)
            (@concatenar 1000 1000 (8827006, 15921) (2566513, 16393) (22666, 16888)
              hasta_segunda32
              hasta_segunda33)
            (@concatenar 1000 1000 (22666, 16888) (764168, 17386) (40495, 17873)
              hasta_segunda34
              hasta_segunda35))
          (@concatenar 2000 2000 (40495, 17873) (636017, 18870) (857485, 19882)
            (@concatenar 1000 1000 (40495, 17873) (587530, 18378) (636017, 18870)
              hasta_segunda36
              hasta_segunda37)
            (@concatenar 1000 1000 (636017, 18870) (7821569, 19370) (857485, 19882)
              hasta_segunda38
              hasta_segunda39)))
        (@concatenar 4000 4000 (857485, 19882) (984145, 21901) (2768806, 23871)
          (@concatenar 2000 2000 (857485, 19882) (1009435, 20894) (984145, 21901)
            (@concatenar 1000 1000 (857485, 19882) (3151228, 20381) (1009435, 20894)
              hasta_segunda40
              hasta_segunda41)
            (@concatenar 1000 1000 (1009435, 20894) (63347, 21400) (984145, 21901)
              hasta_segunda42
              hasta_segunda43))
          (@concatenar 2000 2000 (984145, 21901) (884557, 22915) (2768806, 23871)
            (@concatenar 1000 1000 (984145, 21901) (10071616, 22411) (884557, 22915)
              hasta_segunda44
              hasta_segunda45)
            (@concatenar 1000 1000 (884557, 22915) (2444015, 23376) (2768806, 23871)
              hasta_segunda46
              hasta_segunda47))))
      (@concatenar 8000 8000 (2768806, 23871) (251030, 27836) (131359, 31849)
        (@concatenar 4000 4000 (2768806, 23871) (1068214, 25858) (251030, 27836)
          (@concatenar 2000 2000 (2768806, 23871) (65355934, 24846) (1068214, 25858)
            (@concatenar 1000 1000 (2768806, 23871) (1963118, 24346) (65355934, 24846)
              hasta_segunda48
              hasta_segunda49)
            (@concatenar 1000 1000 (65355934, 24846) (756013, 25352) (1068214, 25858)
              hasta_segunda50
              hasta_segunda51))
          (@concatenar 2000 2000 (1068214, 25858) (4291436, 26842) (251030, 27836)
            (@concatenar 1000 1000 (1068214, 25858) (1921711, 26350) (4291436, 26842)
              hasta_segunda52
              hasta_segunda53)
            (@concatenar 1000 1000 (4291436, 26842) (293636, 27340) (251030, 27836)
              hasta_segunda54
              hasta_segunda55)))
        (@concatenar 4000 4000 (251030, 27836) (2822392, 29833) (131359, 31849)
          (@concatenar 2000 2000 (251030, 27836) (388819, 28853) (2822392, 29833)
            (@concatenar 1000 1000 (251030, 27836) (697493, 28340) (388819, 28853)
              hasta_segunda56
              hasta_segunda57)
            (@concatenar 1000 1000 (388819, 28853) (160567, 29338) (2822392, 29833)
              hasta_segunda58
              hasta_segunda59))
          (@concatenar 2000 2000 (2822392, 29833) (12800659, 30811) (131359, 31849)
            (@concatenar 1000 1000 (2822392, 29833) (604621, 30325) (12800659, 30811)
              hasta_segunda60
              hasta_segunda61)
            (@concatenar 1000 1000 (12800659, 30811) (1674082, 31326) (131359, 31849)
              hasta_segunda62
              hasta_segunda63))))))
  (@concatenar 4000 880 (131359, 31849) (163625, 33895) (263800, 34330)
    (@concatenar 2000 2000 (131359, 31849) (1041310, 32852) (163625, 33895)
      (@concatenar 1000 1000 (131359, 31849) (895325, 32364) (1041310, 32852)
        hasta_segunda64
        hasta_segunda65)
      (@concatenar 1000 1000 (1041310, 32852) (4000243, 33372) (163625, 33895)
        hasta_segunda66
        hasta_segunda67))
    hasta_segunda68))

private theorem regreso_primera0 : avanzar 1000 (263800, 0) = (443359, 500) := by decide +kernel
private theorem regreso_primera1 : avanzar 1000 (443359, 500) = (36157, 1009) := by decide +kernel
private theorem regreso_primera2 : avanzar 1000 (36157, 1009) = (900577, 1490) := by decide +kernel
private theorem regreso_primera3 : avanzar 1000 (900577, 1490) = (349300, 1987) := by decide +kernel
private theorem regreso_primera4 : avanzar 1000 (349300, 1987) = (5737610, 2481) := by decide +kernel
private theorem regreso_primera5 : avanzar 1000 (5737610, 2481) = (4876528, 2987) := by decide +kernel
private theorem regreso_primera6 : avanzar 1000 (4876528, 2987) = (807058, 3498) := by decide +kernel
private theorem regreso_primera7 : avanzar 1000 (807058, 3498) = (697024, 4019) := by decide +kernel
private theorem regreso_primera8 : avanzar 1000 (697024, 4019) = (1174927, 4510) := by decide +kernel
private theorem regreso_primera9 : avanzar 1000 (1174927, 4510) = (380090, 5001) := by decide +kernel
private theorem regreso_primera10 : avanzar 1000 (380090, 5001) = (1120720, 5495) := by decide +kernel
private theorem regreso_primera11 : avanzar 1000 (1120720, 5495) = (1656886, 5984) := by decide +kernel
private theorem regreso_primera12 : avanzar 1000 (1656886, 5984) = (935302, 6470) := by decide +kernel
private theorem regreso_primera13 : avanzar 1000 (935302, 6470) = (270592, 6938) := by decide +kernel
private theorem regreso_primera14 : avanzar 1000 (270592, 6938) = (371624, 7447) := by decide +kernel
private theorem regreso_primera15 : avanzar 1000 (371624, 7447) = (10887752, 7908) := by decide +kernel
private theorem regreso_primera16 : avanzar 1000 (10887752, 7908) = (227642, 8437) := by decide +kernel
private theorem regreso_primera17 : avanzar 1000 (227642, 8437) = (1564231, 8930) := by decide +kernel
private theorem regreso_primera18 : avanzar 1000 (1564231, 8930) = (121174, 9431) := by decide +kernel
private theorem regreso_primera19 : avanzar 1000 (121174, 9431) = (1239221, 9904) := by decide +kernel
private theorem regreso_primera20 : avanzar 1000 (1239221, 9904) = (218701, 10395) := by decide +kernel
private theorem regreso_primera21 : avanzar 1000 (218701, 10395) = (10500790, 10890) := by decide +kernel
private theorem regreso_primera22 : avanzar 1000 (10500790, 10890) = (1865648, 11420) := by decide +kernel
private theorem regreso_primera23 : avanzar 1000 (1865648, 11420) = (2028781, 11905) := by decide +kernel
private theorem regreso_primera24 : avanzar 1000 (2028781, 11905) = (1902763, 12430) := by decide +kernel
private theorem regreso_primera25 : avanzar 1000 (1902763, 12430) = (672403, 12911) := by decide +kernel
private theorem regreso_primera26 : avanzar 1000 (672403, 12911) = (2181631, 13404) := by decide +kernel
private theorem regreso_primera27 : avanzar 1000 (2181631, 13404) = (1712350, 13917) := by decide +kernel
private theorem regreso_primera28 : avanzar 1000 (1712350, 13917) = (795601, 14422) := by decide +kernel
private theorem regreso_primera29 : avanzar 1000 (795601, 14422) = (1293944, 14902) := by decide +kernel
private theorem regreso_primera30 : avanzar 1000 (1293944, 14902) = (703822, 15385) := by decide +kernel
private theorem regreso_primera31 : avanzar 1000 (703822, 15385) = (815323, 15920) := by decide +kernel
private theorem regreso_primera32 : avanzar 1000 (815323, 15920) = (522559, 16397) := by decide +kernel
private theorem regreso_primera33 : avanzar 1000 (522559, 16397) = (387691, 16895) := by decide +kernel
private theorem regreso_primera34 : avanzar 1000 (387691, 16895) = (748138, 17405) := by decide +kernel
private theorem regreso_primera35 : avanzar 1000 (748138, 17405) = (141188, 17915) := by decide +kernel
private theorem regreso_primera36 : avanzar 1000 (141188, 17915) = (2342992, 18396) := by decide +kernel
private theorem regreso_primera37 : avanzar 1000 (2342992, 18396) = (3217780, 18906) := by decide +kernel
private theorem regreso_primera38 : avanzar 1000 (3217780, 18906) = (154555, 19396) := by decide +kernel
private theorem regreso_primera39 : avanzar 1000 (154555, 19396) = (2069311, 19934) := by decide +kernel
private theorem regreso_primera40 : avanzar 1000 (2069311, 19934) = (2052121, 20414) := by decide +kernel
private theorem regreso_primera41 : avanzar 1000 (2052121, 20414) = (592448, 20928) := by decide +kernel
private theorem regreso_primera42 : avanzar 1000 (592448, 20928) = (566698, 21429) := by decide +kernel
private theorem regreso_primera43 : avanzar 1000 (566698, 21429) = (15389464, 21957) := by decide +kernel
private theorem regreso_primera44 : avanzar 1000 (15389464, 21957) = (3183247, 22473) := by decide +kernel
private theorem regreso_primera45 : avanzar 1000 (3183247, 22473) = (2205724, 22975) := by decide +kernel
private theorem regreso_primera46 : avanzar 1000 (2205724, 22975) = (419357, 23477) := by decide +kernel
private theorem regreso_primera47 : avanzar 1000 (419357, 23477) = (207142, 23960) := by decide +kernel
private theorem regreso_primera48 : avanzar 1000 (207142, 23960) = (2127658, 24418) := by decide +kernel
private theorem regreso_primera49 : avanzar 1000 (2127658, 24418) = (3664768, 24947) := by decide +kernel
private theorem regreso_primera50 : avanzar 1000 (3664768, 24947) = (150035, 25444) := by decide +kernel
private theorem regreso_primera51 : avanzar 1000 (150035, 25444) = (2023951, 25941) := by decide +kernel
private theorem regreso_primera52 : avanzar 1000 (2023951, 25941) = (711673, 26444) := by decide +kernel
private theorem regreso_primera53 : avanzar 1000 (711673, 26444) = (669844, 26904) := by decide +kernel
private theorem regreso_primera54 : avanzar 1000 (669844, 26904) = (865138, 27383) := by decide +kernel
private theorem regreso_primera55 : avanzar 1000 (865138, 27383) = (2418502, 27890) := by decide +kernel
private theorem regreso_primera56 : avanzar 1000 (2418502, 27890) = (3184391, 28388) := by decide +kernel
private theorem regreso_primera57 : avanzar 1000 (3184391, 28388) = (1596595, 28908) := by decide +kernel
private theorem regreso_primera58 : avanzar 1000 (1596595, 28908) = (851590, 29415) := by decide +kernel
private theorem regreso_primera59 : avanzar 1000 (851590, 29415) = (730147, 29937) := by decide +kernel
private theorem regreso_primera60 : avanzar 1000 (730147, 29937) = (867182, 30415) := by decide +kernel
private theorem regreso_primera61 : avanzar 1000 (867182, 30415) = (773633, 30918) := by decide +kernel
private theorem regreso_primera62 : avanzar 1000 (773633, 30918) = (639680, 31433) := by decide +kernel
private theorem regreso_primera63 : avanzar 1000 (639680, 31433) = (4005643, 31958) := by decide +kernel
private theorem regreso_primera64 : avanzar 1000 (4005643, 31958) = (4117934, 32448) := by decide +kernel
private theorem regreso_primera65 : avanzar 1000 (4117934, 32448) = (512428, 32965) := by decide +kernel
private theorem regreso_primera66 : avanzar 1000 (512428, 32965) = (588115, 33436) := by decide +kernel
private theorem regreso_primera67 : avanzar 1000 (588115, 33436) = (13105507, 33953) := by decide +kernel
private theorem regreso_primera68 : avanzar 1000 (13105507, 33953) = (1021153, 34445) := by decide +kernel
private theorem regreso_primera69 : avanzar 1000 (1021153, 34445) = (73885, 34936) := by decide +kernel
private theorem regreso_primera70 : avanzar 1000 (73885, 34936) = (15131332, 35427) := by decide +kernel
private theorem regreso_primera71 : avanzar 1000 (15131332, 35427) = (223250, 35922) := by decide +kernel
private theorem regreso_primera72 : avanzar 1000 (223250, 35922) = (4292383, 36416) := by decide +kernel
private theorem regreso_primera73 : avanzar 1000 (4292383, 36416) = (2541928, 36896) := by decide +kernel
private theorem regreso_primera74 : avanzar 1000 (2541928, 36896) = (699887, 37425) := by decide +kernel
private theorem regreso_primera75 : avanzar 1000 (699887, 37425) = (2237449, 37926) := by decide +kernel
private theorem regreso_primera76 : avanzar 1000 (2237449, 37926) = (4240085, 38437) := by decide +kernel
private theorem regreso_primera77 : avanzar 1000 (4240085, 38437) = (1674985, 38942) := by decide +kernel
private theorem regreso_primera78 : avanzar 1000 (1674985, 38942) = (381382, 39433) := by decide +kernel
private theorem regreso_primera79 : avanzar 1000 (381382, 39433) = (793921, 39895) := by decide +kernel
private theorem regreso_primera80 : avanzar 1000 (793921, 39895) = (1498681, 40380) := by decide +kernel
private theorem regreso_primera81 : avanzar 1000 (1498681, 40380) = (718007, 40881) := by decide +kernel
private theorem regreso_primera82 : avanzar 1000 (718007, 40881) = (3463141, 41400) := by decide +kernel
private theorem regreso_primera83 : avanzar 1000 (3463141, 41400) = (92725, 41875) := by decide +kernel
private theorem regreso_primera84 : avanzar 1000 (92725, 41875) = (263950, 42356) := by decide +kernel
private theorem regreso_primera85 : avanzar 1000 (263950, 42356) = (556753, 42854) := by decide +kernel
private theorem regreso_primera86 : avanzar 1000 (556753, 42854) = (3812825, 43369) := by decide +kernel
private theorem regreso_primera87 : avanzar 1000 (3812825, 43369) = (29802037, 43855) := by decide +kernel
private theorem regreso_primera88 : avanzar 1000 (29802037, 43855) = (24526, 44354) := by decide +kernel
private theorem regreso_primera89 : avanzar 1000 (24526, 44354) = (561493, 44851) := by decide +kernel
private theorem regreso_primera90 : avanzar 1000 (561493, 44851) = (1969813, 45364) := by decide +kernel
private theorem regreso_primera91 : avanzar 1000 (1969813, 45364) = (994789, 45846) := by decide +kernel
private theorem regreso_primera92 : avanzar 1000 (994789, 45846) = (676027, 46338) := by decide +kernel
private theorem regreso_primera93 : avanzar 1000 (676027, 46338) = (478054, 46828) := by decide +kernel
private theorem regreso_primera94 : avanzar 1000 (478054, 46828) = (907085, 47315) := by decide +kernel
private theorem regreso_primera95 : avanzar 1000 (907085, 47315) = (1660331, 47815) := by decide +kernel
private theorem regreso_primera96 : avanzar 1000 (1660331, 47815) = (79484, 48320) := by decide +kernel
private theorem regreso_primera97 : avanzar 1000 (79484, 48320) = (424477, 48794) := by decide +kernel
private theorem regreso_primera98 : avanzar 1000 (424477, 48794) = (1149446, 49303) := by decide +kernel
private theorem regreso_primera99 : avanzar 1000 (1149446, 49303) = (205238, 49804) := by decide +kernel
private theorem regreso_primera100 : avanzar 1000 (205238, 49804) = (5606887, 50306) := by decide +kernel
private theorem regreso_primera101 : avanzar 1000 (5606887, 50306) = (639919, 50801) := by decide +kernel
private theorem regreso_primera102 : avanzar 1000 (639919, 50801) = (4795499, 51301) := by decide +kernel
private theorem regreso_primera103 : avanzar 1000 (4795499, 51301) = (1092001, 51793) := by decide +kernel
private theorem regreso_primera104 : avanzar 1000 (1092001, 51793) = (9730747, 52285) := by decide +kernel
private theorem regreso_primera105 : avanzar 1000 (9730747, 52285) = (949232, 52797) := by decide +kernel
private theorem regreso_primera106 : avanzar 1000 (949232, 52797) = (1727704, 53294) := by decide +kernel
private theorem regreso_primera107 : avanzar 1000 (1727704, 53294) = (870817, 53801) := by decide +kernel
private theorem regreso_primera108 : avanzar 1000 (870817, 53801) = (19271927, 54298) := by decide +kernel
private theorem regreso_primera109 : avanzar 1000 (19271927, 54298) = (57181, 54785) := by decide +kernel
private theorem regreso_primera110 : avanzar 922 (57181, 54785) = (12046, 55254) := by decide +kernel

theorem regreso_primera : avanzar 110922 (263800, 0) = (12046, 55254) :=
  (@concatenar 64000 46922 (263800, 0) (4005643, 31958) (12046, 55254)
  (@concatenar 32000 32000 (263800, 0) (815323, 15920) (4005643, 31958)
    (@concatenar 16000 16000 (263800, 0) (10887752, 7908) (815323, 15920)
      (@concatenar 8000 8000 (263800, 0) (697024, 4019) (10887752, 7908)
        (@concatenar 4000 4000 (263800, 0) (349300, 1987) (697024, 4019)
          (@concatenar 2000 2000 (263800, 0) (36157, 1009) (349300, 1987)
            (@concatenar 1000 1000 (263800, 0) (443359, 500) (36157, 1009)
              regreso_primera0
              regreso_primera1)
            (@concatenar 1000 1000 (36157, 1009) (900577, 1490) (349300, 1987)
              regreso_primera2
              regreso_primera3))
          (@concatenar 2000 2000 (349300, 1987) (4876528, 2987) (697024, 4019)
            (@concatenar 1000 1000 (349300, 1987) (5737610, 2481) (4876528, 2987)
              regreso_primera4
              regreso_primera5)
            (@concatenar 1000 1000 (4876528, 2987) (807058, 3498) (697024, 4019)
              regreso_primera6
              regreso_primera7)))
        (@concatenar 4000 4000 (697024, 4019) (1656886, 5984) (10887752, 7908)
          (@concatenar 2000 2000 (697024, 4019) (380090, 5001) (1656886, 5984)
            (@concatenar 1000 1000 (697024, 4019) (1174927, 4510) (380090, 5001)
              regreso_primera8
              regreso_primera9)
            (@concatenar 1000 1000 (380090, 5001) (1120720, 5495) (1656886, 5984)
              regreso_primera10
              regreso_primera11))
          (@concatenar 2000 2000 (1656886, 5984) (270592, 6938) (10887752, 7908)
            (@concatenar 1000 1000 (1656886, 5984) (935302, 6470) (270592, 6938)
              regreso_primera12
              regreso_primera13)
            (@concatenar 1000 1000 (270592, 6938) (371624, 7447) (10887752, 7908)
              regreso_primera14
              regreso_primera15))))
      (@concatenar 8000 8000 (10887752, 7908) (2028781, 11905) (815323, 15920)
        (@concatenar 4000 4000 (10887752, 7908) (1239221, 9904) (2028781, 11905)
          (@concatenar 2000 2000 (10887752, 7908) (1564231, 8930) (1239221, 9904)
            (@concatenar 1000 1000 (10887752, 7908) (227642, 8437) (1564231, 8930)
              regreso_primera16
              regreso_primera17)
            (@concatenar 1000 1000 (1564231, 8930) (121174, 9431) (1239221, 9904)
              regreso_primera18
              regreso_primera19))
          (@concatenar 2000 2000 (1239221, 9904) (10500790, 10890) (2028781, 11905)
            (@concatenar 1000 1000 (1239221, 9904) (218701, 10395) (10500790, 10890)
              regreso_primera20
              regreso_primera21)
            (@concatenar 1000 1000 (10500790, 10890) (1865648, 11420) (2028781, 11905)
              regreso_primera22
              regreso_primera23)))
        (@concatenar 4000 4000 (2028781, 11905) (1712350, 13917) (815323, 15920)
          (@concatenar 2000 2000 (2028781, 11905) (672403, 12911) (1712350, 13917)
            (@concatenar 1000 1000 (2028781, 11905) (1902763, 12430) (672403, 12911)
              regreso_primera24
              regreso_primera25)
            (@concatenar 1000 1000 (672403, 12911) (2181631, 13404) (1712350, 13917)
              regreso_primera26
              regreso_primera27))
          (@concatenar 2000 2000 (1712350, 13917) (1293944, 14902) (815323, 15920)
            (@concatenar 1000 1000 (1712350, 13917) (795601, 14422) (1293944, 14902)
              regreso_primera28
              regreso_primera29)
            (@concatenar 1000 1000 (1293944, 14902) (703822, 15385) (815323, 15920)
              regreso_primera30
              regreso_primera31)))))
    (@concatenar 16000 16000 (815323, 15920) (207142, 23960) (4005643, 31958)
      (@concatenar 8000 8000 (815323, 15920) (2069311, 19934) (207142, 23960)
        (@concatenar 4000 4000 (815323, 15920) (141188, 17915) (2069311, 19934)
          (@concatenar 2000 2000 (815323, 15920) (387691, 16895) (141188, 17915)
            (@concatenar 1000 1000 (815323, 15920) (522559, 16397) (387691, 16895)
              regreso_primera32
              regreso_primera33)
            (@concatenar 1000 1000 (387691, 16895) (748138, 17405) (141188, 17915)
              regreso_primera34
              regreso_primera35))
          (@concatenar 2000 2000 (141188, 17915) (3217780, 18906) (2069311, 19934)
            (@concatenar 1000 1000 (141188, 17915) (2342992, 18396) (3217780, 18906)
              regreso_primera36
              regreso_primera37)
            (@concatenar 1000 1000 (3217780, 18906) (154555, 19396) (2069311, 19934)
              regreso_primera38
              regreso_primera39)))
        (@concatenar 4000 4000 (2069311, 19934) (15389464, 21957) (207142, 23960)
          (@concatenar 2000 2000 (2069311, 19934) (592448, 20928) (15389464, 21957)
            (@concatenar 1000 1000 (2069311, 19934) (2052121, 20414) (592448, 20928)
              regreso_primera40
              regreso_primera41)
            (@concatenar 1000 1000 (592448, 20928) (566698, 21429) (15389464, 21957)
              regreso_primera42
              regreso_primera43))
          (@concatenar 2000 2000 (15389464, 21957) (2205724, 22975) (207142, 23960)
            (@concatenar 1000 1000 (15389464, 21957) (3183247, 22473) (2205724, 22975)
              regreso_primera44
              regreso_primera45)
            (@concatenar 1000 1000 (2205724, 22975) (419357, 23477) (207142, 23960)
              regreso_primera46
              regreso_primera47))))
      (@concatenar 8000 8000 (207142, 23960) (2418502, 27890) (4005643, 31958)
        (@concatenar 4000 4000 (207142, 23960) (2023951, 25941) (2418502, 27890)
          (@concatenar 2000 2000 (207142, 23960) (3664768, 24947) (2023951, 25941)
            (@concatenar 1000 1000 (207142, 23960) (2127658, 24418) (3664768, 24947)
              regreso_primera48
              regreso_primera49)
            (@concatenar 1000 1000 (3664768, 24947) (150035, 25444) (2023951, 25941)
              regreso_primera50
              regreso_primera51))
          (@concatenar 2000 2000 (2023951, 25941) (669844, 26904) (2418502, 27890)
            (@concatenar 1000 1000 (2023951, 25941) (711673, 26444) (669844, 26904)
              regreso_primera52
              regreso_primera53)
            (@concatenar 1000 1000 (669844, 26904) (865138, 27383) (2418502, 27890)
              regreso_primera54
              regreso_primera55)))
        (@concatenar 4000 4000 (2418502, 27890) (730147, 29937) (4005643, 31958)
          (@concatenar 2000 2000 (2418502, 27890) (1596595, 28908) (730147, 29937)
            (@concatenar 1000 1000 (2418502, 27890) (3184391, 28388) (1596595, 28908)
              regreso_primera56
              regreso_primera57)
            (@concatenar 1000 1000 (1596595, 28908) (851590, 29415) (730147, 29937)
              regreso_primera58
              regreso_primera59))
          (@concatenar 2000 2000 (730147, 29937) (773633, 30918) (4005643, 31958)
            (@concatenar 1000 1000 (730147, 29937) (867182, 30415) (773633, 30918)
              regreso_primera60
              regreso_primera61)
            (@concatenar 1000 1000 (773633, 30918) (639680, 31433) (4005643, 31958)
              regreso_primera62
              regreso_primera63))))))
  (@concatenar 32000 14922 (4005643, 31958) (1660331, 47815) (12046, 55254)
    (@concatenar 16000 16000 (4005643, 31958) (793921, 39895) (1660331, 47815)
      (@concatenar 8000 8000 (4005643, 31958) (223250, 35922) (793921, 39895)
        (@concatenar 4000 4000 (4005643, 31958) (13105507, 33953) (223250, 35922)
          (@concatenar 2000 2000 (4005643, 31958) (512428, 32965) (13105507, 33953)
            (@concatenar 1000 1000 (4005643, 31958) (4117934, 32448) (512428, 32965)
              regreso_primera64
              regreso_primera65)
            (@concatenar 1000 1000 (512428, 32965) (588115, 33436) (13105507, 33953)
              regreso_primera66
              regreso_primera67))
          (@concatenar 2000 2000 (13105507, 33953) (73885, 34936) (223250, 35922)
            (@concatenar 1000 1000 (13105507, 33953) (1021153, 34445) (73885, 34936)
              regreso_primera68
              regreso_primera69)
            (@concatenar 1000 1000 (73885, 34936) (15131332, 35427) (223250, 35922)
              regreso_primera70
              regreso_primera71)))
        (@concatenar 4000 4000 (223250, 35922) (2237449, 37926) (793921, 39895)
          (@concatenar 2000 2000 (223250, 35922) (2541928, 36896) (2237449, 37926)
            (@concatenar 1000 1000 (223250, 35922) (4292383, 36416) (2541928, 36896)
              regreso_primera72
              regreso_primera73)
            (@concatenar 1000 1000 (2541928, 36896) (699887, 37425) (2237449, 37926)
              regreso_primera74
              regreso_primera75))
          (@concatenar 2000 2000 (2237449, 37926) (1674985, 38942) (793921, 39895)
            (@concatenar 1000 1000 (2237449, 37926) (4240085, 38437) (1674985, 38942)
              regreso_primera76
              regreso_primera77)
            (@concatenar 1000 1000 (1674985, 38942) (381382, 39433) (793921, 39895)
              regreso_primera78
              regreso_primera79))))
      (@concatenar 8000 8000 (793921, 39895) (29802037, 43855) (1660331, 47815)
        (@concatenar 4000 4000 (793921, 39895) (92725, 41875) (29802037, 43855)
          (@concatenar 2000 2000 (793921, 39895) (718007, 40881) (92725, 41875)
            (@concatenar 1000 1000 (793921, 39895) (1498681, 40380) (718007, 40881)
              regreso_primera80
              regreso_primera81)
            (@concatenar 1000 1000 (718007, 40881) (3463141, 41400) (92725, 41875)
              regreso_primera82
              regreso_primera83))
          (@concatenar 2000 2000 (92725, 41875) (556753, 42854) (29802037, 43855)
            (@concatenar 1000 1000 (92725, 41875) (263950, 42356) (556753, 42854)
              regreso_primera84
              regreso_primera85)
            (@concatenar 1000 1000 (556753, 42854) (3812825, 43369) (29802037, 43855)
              regreso_primera86
              regreso_primera87)))
        (@concatenar 4000 4000 (29802037, 43855) (994789, 45846) (1660331, 47815)
          (@concatenar 2000 2000 (29802037, 43855) (561493, 44851) (994789, 45846)
            (@concatenar 1000 1000 (29802037, 43855) (24526, 44354) (561493, 44851)
              regreso_primera88
              regreso_primera89)
            (@concatenar 1000 1000 (561493, 44851) (1969813, 45364) (994789, 45846)
              regreso_primera90
              regreso_primera91))
          (@concatenar 2000 2000 (994789, 45846) (478054, 46828) (1660331, 47815)
            (@concatenar 1000 1000 (994789, 45846) (676027, 46338) (478054, 46828)
              regreso_primera92
              regreso_primera93)
            (@concatenar 1000 1000 (478054, 46828) (907085, 47315) (1660331, 47815)
              regreso_primera94
              regreso_primera95)))))
    (@concatenar 8000 6922 (1660331, 47815) (1092001, 51793) (12046, 55254)
      (@concatenar 4000 4000 (1660331, 47815) (205238, 49804) (1092001, 51793)
        (@concatenar 2000 2000 (1660331, 47815) (424477, 48794) (205238, 49804)
          (@concatenar 1000 1000 (1660331, 47815) (79484, 48320) (424477, 48794)
            regreso_primera96
            regreso_primera97)
          (@concatenar 1000 1000 (424477, 48794) (1149446, 49303) (205238, 49804)
            regreso_primera98
            regreso_primera99))
        (@concatenar 2000 2000 (205238, 49804) (639919, 50801) (1092001, 51793)
          (@concatenar 1000 1000 (205238, 49804) (5606887, 50306) (639919, 50801)
            regreso_primera100
            regreso_primera101)
          (@concatenar 1000 1000 (639919, 50801) (4795499, 51301) (1092001, 51793)
            regreso_primera102
            regreso_primera103)))
      (@concatenar 4000 2922 (1092001, 51793) (870817, 53801) (12046, 55254)
        (@concatenar 2000 2000 (1092001, 51793) (949232, 52797) (870817, 53801)
          (@concatenar 1000 1000 (1092001, 51793) (9730747, 52285) (949232, 52797)
            regreso_primera104
            regreso_primera105)
          (@concatenar 1000 1000 (949232, 52797) (1727704, 53294) (870817, 53801)
            regreso_primera106
            regreso_primera107))
        (@concatenar 2000 922 (870817, 53801) (57181, 54785) (12046, 55254)
          (@concatenar 1000 1000 (870817, 53801) (19271927, 54298) (57181, 54785)
            regreso_primera108
            regreso_primera109)
          regreso_primera110)))))

end VicunasCicloDelTrio

#print axioms VicunasCicloDelTrio.sumar
#print axioms VicunasCicloDelTrio.hasta_segunda
#print axioms VicunasCicloDelTrio.regreso_primera
