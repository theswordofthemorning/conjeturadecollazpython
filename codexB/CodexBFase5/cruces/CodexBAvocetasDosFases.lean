import CodexBAvocetasTresCambios
import CodexBFilasCompletasALaFechaElegida

/- Codex B · R648 · Avocetas. Tras la llegada del sufijo a uno, todas las columnas futuras pasan por dos familias explícitas. El reloj del sufijo se separa de su posición. -/
namespace CodexBAvocetasDosFases
open Salidas (iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasPreguntas (numero)
open CodexBTodasLasClasesEnCadaLinea (linea)
open CodexBElSaldoDeImparesAlLlegarAUno (par)
open CodexBLaColaDePotenciasDeDos (PrimeraConPeso)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {h d x a m w i : ℕ}

def salida (e z b : ℕ) := 1+e+3^(z+e)*b

theorem uno (j : ℕ) :
    iterar j 1=1+j%2 ∧ peso j 1=j/2+j%2 := by
  rcases (Nat.mod_two_eq_zero_or_one j) with g|g
  · rw [g,Nat.add_zero,Nat.add_zero]
    have v := par (j/2)
    rw [show 2*(j/2)=j by omega] at v
    exact v
  have u : iterar (2*(j/2)+1) 1=2 ∧ peso (2*(j/2)+1) 1=j/2+1 := by
    rw [sumar,Cota.sumaPeso,(par _).1,(par _).2]
    exact ⟨by decide +kernel,by rw [show peso 1 1=1 by decide +kernel]⟩
  rw [show 2*(j/2)+1=j by omega] at u
  rw [g]
  exact u

theorem tras (l : iterar h x=1) (b t : ℕ) :
    iterar (h+t) x=1+t%2 ∧ peso (h+t) x=peso h x+t/2+t%2 ∧
    iterar (h+t) (x+2^(h+t)*b)=salida (t%2) (peso h x+t/2) b := by
  rw [(alzar ..).1,sumar,Cota.sumaPeso,l,(uno t).1,(uno t).2,←add_assoc]
  exact ⟨rfl,rfl,rfl⟩

theorem descompone (a m d i p : ℕ) :
    numero a m d i p = linea a m i+2^d*(m*p) := by
  unfold numero linea
  ring

theorem fases (l : PrimeraConPeso w h (linea a m i)) (p t : ℕ) :
    iterar (h+t) (numero a m (h+t) i p)=salida (t%2) (w+t/2) (m*p) := by
  rw [descompone, (tras l.1.1 _ t).2.2,l.2]

theorem pares (l : PrimeraConPeso w h (linea a m i)) (p q : ℕ) :
    iterar (h+2*q) (numero a m (h+2*q) i p)=1+3^(w+q)*(m*p) := by
  rw [fases l,show 2*q%2=0 by omega,show 2*q/2=q by omega]
  rfl

theorem impares (l : PrimeraConPeso w h (linea a m i)) (p q : ℕ) :
    iterar (h+(2*q+1)) (numero a m (h+(2*q+1)) i p)=2+3^(w+q+1)*(m*p) := by
  rw [fases l,show (2*q+1)%2=1 by omega,show (2*q+1)/2=q by omega]
  rfl

end CodexBAvocetasDosFases
#print axioms CodexBAvocetasDosFases.uno
#print axioms CodexBAvocetasDosFases.tras
#print axioms CodexBAvocetasDosFases.descompone
#print axioms CodexBAvocetasDosFases.fases
#print axioms CodexBAvocetasDosFases.pares
#print axioms CodexBAvocetasDosFases.impares
