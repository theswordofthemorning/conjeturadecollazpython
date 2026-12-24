import CodexBAvocetasLaTablaDelBordeDerecho

/- Codex B · R1114 · Avocetas. Si la distancia reflejada vuelve a un mismo valor, la fase binaria y la respuesta de la tabla se repiten tras a lo sumo dos a la t menos dos vueltas. -/
namespace CodexBAvocetasLaVueltaDeUnaDistancia
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasReflejo (menos retro vivo simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLevantarElReflejo (partir)
open CodexBAvocetasDosRazones (pocos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
attribute [local irreducible] CodexBAvocetasReflejo.retro CodexBAvocetasPesoReflejado.cuenta
variable {a b c d e h i j k l m n p q r s t u v w x y z H W L M N P : ℕ}
open CodexBAvocetasLasDosEscalasDelReflejo (escala pos tope sube techo cae suelo mitad)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas Cuatro izq der)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (ramas lista prefijo corte valor extra adicion)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
variable {A B D E F G J K Q R U V X : ℕ}
open CodexBAvocetasElPrecioDeUnRelojAnterior (separa grande gasto)
open CodexBAvocetasElPocoCrecimientoDeUnaVisita (coste umbral tiempo lento grande_umbral)
open CodexBAvocetasNingunRelojAntesDelCorte (Alta alta espacio previo)
open CodexBAvocetasTrasladarLasDosReuniones (cambia lee)
open CodexBAvocetasTodoElRelojEnLaLlegada (tableroK cita acierto margen)
open CodexBAvocetasLasDosCifrasDelReloj (factor resto cabe completa salida cotas cruza)
open CodexBAvocetasUnRepresentantePorResiduo (igual)
open CodexBAvocetasLaDistanciaQuePermiteUnaCita (separa necesaria corta)
open CodexBAvocetasLaSegundaCoordenadaDeLaTabla (reuniones)
open CodexBAvocetasLasAlturasDePocoCrecimiento (bajas cuenta_bajas)
open Finset
open CodexBAvocetasLaTablaDelBordeDerecho (muestra tabla fila grande residuo finito equivale positivo errores estable)
open CodexBAvocetasLaVueltaDelTresEntrePotenciasDeDos (vuelta fase vuelve)

def Vuelve (k a r : ℕ) := retro (a+r) k=retro a k

theorem avanza (g : Vuelve k a r) (n : ℕ) :
    retro (a+r*n) k=retro a k ∧
    cuenta (a+r*n) k=cuenta a k+n*cuenta r (retro a k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := (partir a r k).1.symm.trans g
    rw [mul_add,mul_one,←add_assoc,(partir ..).1,(partir ..).2,ih.1,ih.2,e,add_mul,one_mul,add_assoc]
    exact ⟨rfl,rfl⟩

theorem vuelta_pos (t : ℕ) : 0<vuelta t := by unfold vuelta;positivity

theorem restaura (g : Vuelve k a r) (z : 3≤t) (b : a≤d) (m : ℕ) :
    retro (d+r*vuelta t*m) k=retro d k ∧
    escala (d+r*vuelta t*m) k%2^t=escala d k%2^t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le b
  have v := avanza g (vuelta t*m)
  rw [show a+n+r*vuelta t*m=a+r*(vuelta t*m)+n by ring,
    (partir (a+r*(vuelta t*m)) n k).1,(partir a n k).1,v.1]
  refine ⟨rfl,?_⟩
  apply fase z
  rw [(partir (a+r*(vuelta t*m)) n k).2,(partir a n k).2,v.1,v.2]
  have l : vuelta t*m*cuenta r (retro a k) ≡ 0 [MOD vuelta t] := by
    rw [mul_assoc]
    exact Nat.mul_mod_right _ _
  exact ((Nat.ModEq.refl (cuenta a k)).add l).add (Nat.ModEq.refl _)

theorem repite (g : Vuelve k a r) (z : 3≤t) (b : a≤d) (m : ℕ) :
    fila t (d+r*vuelta t*m) k=fila t d k := by
  unfold fila
  rw [(restaura g z b m).1,(restaura g z b m).2]

end CodexBAvocetasLaVueltaDeUnaDistancia
#print axioms CodexBAvocetasLaVueltaDeUnaDistancia.avanza
#print axioms CodexBAvocetasLaVueltaDeUnaDistancia.vuelta_pos
#print axioms CodexBAvocetasLaVueltaDeUnaDistancia.restaura
#print axioms CodexBAvocetasLaVueltaDeUnaDistancia.repite
