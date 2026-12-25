import CodexBAvocetasCincoSonNecesariasCuandoUnHijoPideTres

/- Codex B · R2153 · Avocetas. Las dos clases simples se resuelven en
los relojes uno y 167. El tercer resto se abre en tres clases de
relojes uno y 169. Las veinticinco identidades valen para todo índice. -/
namespace CodexBAvocetasDosReglasYUnaExcepcionQueSeRepite
open Salidas (iterar)
open Reinicios (peso alzar)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad (Rango)

def ficha : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | 0 => (167652875122954153865530447027844816848348952967,62482618822032675889474557772575511540628627018367,124840022014817867066165110635136920379281748852015,166954172329979617045339880018803602634006912959,249596566943470744323807551330264438957246494247535,499026179714611509030569762780510074311858981582107)
  | 1 => (164069823321142589798399593722036388009620654937,62479942732608852214697573486382793737247909368447,124837345925394043391388126348944202575901031202095,163386053098214717342694165095179864793050046399,249592998824238979424104905615340815219405537380975,499022611595379744130867117065586450574018024715547)
  | 2 => (658053231730896889186839902816158443908962010043,62848886261173342843951140409485488230002849370751,125206289453958534020641693272046897068655971204399,655310757850868889680783395898772521799636716143,250084923528991633596442994846144407876412124050715,499514536300132398303205206296390043231024611385279)
  | 3 => (3808272375883624017008286129282929078918881638255,65201704082599117707875724830122980962329807180415,127559107275384308884566277692684389800982929014063,3792401186418568708246895956748762831568913795695,253222013957559333415009107406994398186181401130267,502651626728700098121771318857240033540793888464831)
  | _ => (336534050048339206896297999508282096113742733461,62608751836875565093963083795125610673306452251263,124966155029660756270653636657687019511959574084911,335131525453831889696707910085602446204440556827,249764744296594596596458919360331237800816927891391,499194357067735361303221130810576873155429415225967)

def origen (i : ℕ) := (ficha i).1
def temprana (i r : ℕ) := if r=1 then (ficha i).2.1 else (ficha i).2.2.1
def tardia (i r : ℕ) :=
  if r=0 then (ficha i).2.2.2.1 else
  if r=1 then (ficha i).2.2.2.2.1 else (ficha i).2.2.2.2.2
def X (i t : ℕ) := origen i+modulo 1 104*t

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

variable {i r x y k U : ℕ}

theorem datos (e : i<5) : borde 167<origen i ∧ borde 168<origen i ∧
    borde 182<origen i ∧ borde 183<origen i ∧ borde 181<origen i ∧
    origen i%2=1 ∧ origen i<modulo 1 104 ∧ origen i ≤ iterar 1 (origen i) := by
  interval_cases i <;> decide +kernel

theorem rangos : Rango 164 104 ∧ Rango 166 105 ∧ Rango 168 106 := by
  unfold Rango
  decide +kernel

def Semilla (x y k U : ℕ) :=
  0<y ∧ y<x ∧ peso k y=U+1 ∧ peso 1 x=1 ∧ iterar k y=iterar 1 x

theorem dos (e : i<5) (a : 0<r) (b : r<3) :
    Semilla (X i r) (temprana i r) 167 105 := by
  unfold Semilla
  interval_cases i <;> interval_cases r <;> decide +kernel

theorem tres (e : i<5) (b : r<3) :
    Semilla (X i (3*r)) (tardia i r) 169 106 := by
  unfold Semilla
  interval_cases i <;> interval_cases r <;> decide +kernel

attribute [local irreducible] Salidas.iterar Reinicios.peso

theorem eleva (e : Semilla x y k U) (l : 2^k≤modulo 1 U) (q : ℕ) :
    0<y+2^k*q ∧ y+2^k*q<x+modulo 1 U*q ∧
    iterar k (y+2^k*q)=iterar 1 (x+modulo 1 U*q) := by
  obtain ⟨p,b,f,w,z⟩ := e
  refine ⟨by omega,Nat.add_lt_add_of_lt_of_le b (Nat.mul_le_mul_right q l),?_⟩
  rw [modulo,mul_assoc,(alzar ..).1,(alzar ..).1,z,f,w,←mul_assoc,←pow_add,add_comm U 1]

theorem simple (e : i<5) (a : 0<r) (b : r<3) :
    Unica (X i r) 1 105 :=
  ⟨1,le_rfl,167,_,_,eleva (dos e a b) (by decide +kernel)⟩

theorem triple (e : i<5) (b : r<3) :
    Unica (X i (3*r)) 1 106 :=
  ⟨1,le_rfl,169,_,_,eleva (tres e b) (by decide +kernel)⟩

end CodexBAvocetasDosReglasYUnaExcepcionQueSeRepite
#print axioms CodexBAvocetasDosReglasYUnaExcepcionQueSeRepite.datos
#print axioms CodexBAvocetasDosReglasYUnaExcepcionQueSeRepite.rangos
#print axioms CodexBAvocetasDosReglasYUnaExcepcionQueSeRepite.dos
#print axioms CodexBAvocetasDosReglasYUnaExcepcionQueSeRepite.tres
#print axioms CodexBAvocetasDosReglasYUnaExcepcionQueSeRepite.eleva
#print axioms CodexBAvocetasDosReglasYUnaExcepcionQueSeRepite.simple
#print axioms CodexBAvocetasDosReglasYUnaExcepcionQueSeRepite.triple
