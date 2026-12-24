import CodexBAvocetasClasificacion

/- Codex B · R671 · Avocetas. En la fila 8+18i, los prefijos 2,3 y 6,9 absorben el factor nueve. Cada visita a uno selecciona exactamente una pareja. -/
namespace CodexBAvocetasFilaDeUves
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasDosParejas (Senal Reunion detector)
open CodexBAvocetasRelojesLibres (exacta)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDosFases (descompone)
open CodexBAvocetasUltimos (rama)
open CodexBTodasLasClasesEnCadaLinea (linea)
open CodexBAvocetasDemora (baja)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def V (i : ℕ) := linea 8 18 i
def N (d i : ℕ) := numero 8 18 d i
def Exacta (d i k : ℕ) :=
  iterar (d+5) (N d i (2*3^k))=iterar (d+4) (N d i (3*3^k))
def Libre (d i k : ℕ) :=
  Cita (d+5) (N d i (2*3^k)) (N d i (3*3^k))

variable {i d h k : ℕ}

theorem positiva (i : ℕ) : 0<V i := by unfold V linea;omega

theorem cabe (t : iterar (d+1) (V i)=1) : i<2^d := by
  have b := baja (d+1) (V i)
  rw [t,mul_one,pow_succ] at b
  unfold V linea at b
  omega

theorem traduce (d i p k : ℕ) :
    N d i (p*3^k)=rama (V i) (d+1) (p*3^(k+2)) := by
  rw [N,descompone,rama,V,pow_succ,pow_add]
  ring

theorem reloj (d i k : ℕ) :
    Exacta d i k ↔ iterar (d+1) (V i)=1 ∧ (peso (d+1) (V i)+k)%2=0 := by
  rw [Exacta,traduce,traduce]
  change Senal (V i) (d+1) (k+2) ↔ _
  rw [detector (positiva _)]
  omega

theorem visita (d i : ℕ) :
    (Exacta d i 0 ∨ Exacta d i 1) ↔ iterar (d+1) (V i)=1 := by
  rw [reloj,reloj]
  omega

theorem libre (t : iterar (d+1) (V i)=1) (k : ℕ) :
    Libre d i k ↔ Exacta d i k := by
  rw [Libre,Exacta,traduce,traduce]
  exact exacta (k:=k+2) (positiva _) t (by omega)

theorem seleccion (t : iterar (h+1) (V i)=1) (n k : ℕ) :
    Libre (h+2*n) i k ↔ (peso (h+1) (V i)+n+k)%2=0 := by
  have e : h+2*n+1=h+1+2*n := by omega
  have g : iterar (h+2*n+1) (V i)=1 := by
    rw [e,sumar,t,(CodexBElSaldoDeImparesAlLlegarAUno.par n).1]
  rw [libre g,reloj,and_iff_right g,e,Cota.sumaPeso,t,(CodexBElSaldoDeImparesAlLlegarAUno.par n).2]

end CodexBAvocetasFilaDeUves
#print axioms CodexBAvocetasFilaDeUves.positiva
#print axioms CodexBAvocetasFilaDeUves.cabe
#print axioms CodexBAvocetasFilaDeUves.traduce
#print axioms CodexBAvocetasFilaDeUves.reloj
#print axioms CodexBAvocetasFilaDeUves.visita
#print axioms CodexBAvocetasFilaDeUves.libre
#print axioms CodexBAvocetasFilaDeUves.seleccion
