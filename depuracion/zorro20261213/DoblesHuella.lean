/- Certificados individuales para los 47 índices enumerados en h=20.
   La exhaustividad en la franja corresponde a los dos recuentos. -/
import PuertosHuella
namespace DoblesHuella
open Salidas RaicesGrafo PuertosHuella

def filas : List (Nat × Nat × Nat) :=
  [
   (1048917,51,37),(1053013,55,29),(1073455,43,29),(1109845,53,29),
   (1130325,46,34),(1153327,133,37),(1178965,54,46),(1188181,43,43),
   (1253461,42,75),(1254741,68,55),(1270101,39,73),(1319253,29,29),
   (1343317,43,32),(1374511,30,28),(1374549,36,43),(1380181,62,43),
   (1384789,29,42),(1414447,54,29),(1444821,32,32),(1445845,45,45),
   (1473877,53,28),(1474005,32,75),(1486293,41,113),(1512751,29,45),
   (1533397,42,60),(1593685,60,35),(1607509,89,63),(1633109,42,56),
   (1656661,39,39),(1686997,74,38),(1695189,29,76),(1722325,31,28),
   (1728853,40,45),(1774549,62,62),(1778005,62,43),(1814869,38,38),
   (1818069,41,35),(1839445,29,42),(1850837,48,53),(1871317,43,86),
   (1896277,35,47),(1920853,39,51),(1922389,70,40),(1923157,57,57),
   (1962325,54,54),(1973589,47,37),(2052437,48,37)]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 10000000 in
theorem visitas : ∀ f ∈ filas, f.2.1≤133 ∧ f.2.2≤133 ∧
    Puerto f.1 (iterar f.2.1 (9*f.1+2)) ∧ Puerto f.1 (iterar f.2.2 (81*f.1+20)) := by
  decide +kernel

theorem quedan {k i j : Nat} (p : (k,i,j) ∈ filas) (H : Nat) : Resta k H := by
  obtain ⟨_,_,u,v⟩ := visitas _ p
  rintro _ a (rfl|rfl) _
  · exact ⟨i,u⟩
  exact ⟨j,v⟩

def y (k : Nat) := 81*k+20
def x (k : Nat) := 9*k+2

set_option maxRecDepth 5000 in
theorem cadenas :
    (iterar 37 (y 1851131)=y 1267991 ∧ iterar 46 (y 1267991)=y 1236667 ∧
      iterar 52 (y 1236667)=y 169610) ∧
    (iterar 86 (y 1959331)=y 1472570 ∧ iterar 32 (y 1472570)=x 1195477 ∧
      iterar 37 (x 1195477)=y 818880) ∧
    (iterar 48 (y 1986037)=y 1452731 ∧ iterar 32 (y 1452731)=y 1179371 ∧
      iterar 59 (y 1179371)=x 921228) ∧
    (iterar 37 (y 2041723)=y 1398543 ∧ iterar 43 (y 1398543)=y 1212439 ∧
      iterar 70 (y 1212439)=y 1011336) := by decide +kernel

#print axioms visitas
#print axioms quedan
#print axioms cadenas
end DoblesHuella
