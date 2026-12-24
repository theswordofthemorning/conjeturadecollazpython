import CodexBAvocetasElPesoDeLasDosParejas

/- Codex B · R779 · Avocetas. A profundidad d=j+K, se permiten por separado los cuatro relojes entre j+1 y d+5. Las columnas válidas equivalen a las dos desigualdades sobre el destino. -/
namespace CodexBAvocetasVentanaSobreLaFila
open Salidas (iterar T)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasCuatroEnProgresion (Cuatro)
open CodexBAvocetasUnSoloEmparejamientoLocal (Par Dos fila)
open CodexBAvocetasElPesoDeLasDosParejas (ancho limite)
open CodexBAvocetasElRelojMasTemprano (avanza)
open CodexBAvocetasFilaDeUves (N V)
open CodexBAvocetasCuentaDeUnaFibra (base)
open CodexBAvocetasReflejo (interior)
open Reinicios (peso alzar)
open CodexBAvocetasUnaColumnaDePesoAlto (unidad)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def Ventana (K j i : ℕ) :=
  i<2^(j+K) ∧ Dos (K+4) (avanza (j+1) (N (j+K) i))
def Destino (K w y : ℕ) :=
  y%3≠0 ∧ 0<y ∧ y<ancho K w ∧ Dos (K+4) (fila y (ancho K w))

variable {K j i : ℕ}

theorem primero (i : ℕ) : T (V i)=base i ∧ V i%2=0 := by
  unfold T V base CodexBTodasLasClasesEnCadaLinea.linea
  split <;> omega

theorem posicion (j i : ℕ) : iterar (j+1) (V i)=iterar j (base i) ∧
    peso (j+1) (V i)=peso j (base i) := by
  rw [iterar,peso,(primero i).1,(primero i).2,zero_add]
  exact ⟨rfl,rfl⟩

theorem rango (j i K : ℕ) :
    i<2^(j+K) ↔ iterar j (base i)<ancho K (peso j (base i)) := by
  constructor
  · intro l
    have a : base i<2^j*(2^K*9) := by
      rw [←mul_assoc,←pow_add,base]
      omega
    have f := interior (x:=base i) (y:=2^j*(2^K*9)-base i) (b:=2^K*9) (d:=j)
      (by omega) (by omega)
    rwa [ancho,mul_comm]
  intro t
  have f := (BasesPadres.cota j (base i)).trans_lt (Nat.mul_lt_mul_of_pos_left t (by positivity))
  rw [ancho,←mul_assoc,←mul_assoc,←pow_add,mul_comm _ (3^_)] at f
  have a := (Nat.mul_lt_mul_left (by positivity : 0<3^peso j (base i))).mp f
  unfold base at a
  omega

theorem traslada (K j i : ℕ) :
    avanza (j+1) (N (j+K) i)=fila (iterar j (base i)) (ancho K (peso j (base i))) := by
  funext p
  have h : N (j+K) i p=V i+2^(j+1)*(2^K*9*p) := by
    unfold N V CodexBAvocetasPreguntas.numero CodexBTodasLasClasesEnCadaLinea.linea
    ring
  rw [avanza,h,(alzar ..).1,(posicion ..).1,(posicion ..).2,fila,ancho]
  ring

theorem equivalente (K j i : ℕ) :
    Ventana K j i ↔ Destino K (peso j (base i)) (iterar j (base i)) := by
  have u := unidad (j+1) i
  rw [(posicion ..).1] at u
  rw [Ventana,rango,traslada,Destino]
  exact ⟨fun h=>⟨u,by omega,h⟩,fun h=>h.2.2⟩

theorem acotado (h : Ventana K j i) : peso j (base i)≤2*K+9 := by
  obtain ⟨_,x,v,e⟩ := (equivalente ..).mp h
  exact limite x v e

end CodexBAvocetasVentanaSobreLaFila
#print axioms CodexBAvocetasVentanaSobreLaFila.primero
#print axioms CodexBAvocetasVentanaSobreLaFila.posicion
#print axioms CodexBAvocetasVentanaSobreLaFila.rango
#print axioms CodexBAvocetasVentanaSobreLaFila.traslada
#print axioms CodexBAvocetasVentanaSobreLaFila.equivalente
#print axioms CodexBAvocetasVentanaSobreLaFila.acotado
