import CodexBAvocetasUnaFranjaEnLosPisosImpares

/- Codex B · R1283 · Avocetas. La prueba del tablero con plazo libre alcanza 8D/3 en altura par y 65D/32 en impar, con cotas explícitas del reloj. -/
namespace CodexBAvocetasElIntervaloQueSeRecuperaEnCadaAltura
open Salidas (T iterar sumar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero exacto)
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnaReglaParaCuatroEntradas (Regla Estable Columna Nivel doble divide baja pisos resto)
variable {R : Regla}
open CodexBAvocetasElCosteDeUnaPreimagen (posible paso)
open CodexBAvocetasQuincePasosPosibles (Fila lista cabe toma)
variable {F₀ : Fila}
open CodexBAvocetasCopiarLasMascaras (banda par alcance primero lee)
open CodexBAvocetasDieciseisRondasParaLosRestos (aplica vuelta repite final)
open CodexBAvocetasLaPosicionDeCadaNumero (ancho lugar origen compara sube residuos avanza vuelve)
open CodexBAvocetasTresMarcasArrastranLaCuarta (Prueba Crece Tres Fiel marca ambas pareja)
variable {P : Prueba}
open CodexBAvocetasLaGarantiaDeUnaRonda (ronda)
open CodexBAvocetasCopiarLasMascaras (copia valido)
open CodexBAvocetasSeDuplicaLaFranja (Tramo todas unidad)
open CodexBAvocetasLaInduccionPorAlturas (Pares)
open CodexBAvocetasOchentaPasosParaLaBase (Final creciente pares inicial a_uno contacto sigue)
open CodexBAvocetasCadaRamaAltaTieneCompania (Una avanza cambia)
open CodexBAvocetasReunionOEntradaEnElCiclo (Alternativa delante despues Desplaza estable tres crece pares_d duplica)
open CodexBAvocetasMasAllaDelDobleEnDieciseisRondas (borde cubre)
open CodexBAvocetasLosResiduosUnidadPorEncimaDelCorte (unidades caja)
open CodexBAvocetasLosMultiplosDelModuloInferior (por_dos mitad amplia)
open CodexBAvocetasElPasoDeUnaRamaAltaALaOtra (lleva trae impar empuja)
open CodexBAvocetasHastaOchoTerciosEnLosPisosPares (extiende)
open CodexBAvocetasUnTritoMenosPorVuelta (inverso consume transfiere)
open CodexBAvocetasUnaFranjaEnLosPisosImpares (todos)

def Ancho (D x : ℕ) := (D%3=1 ∧ 3*x<8*D) ∨ 32*x<65*D

theorem impar_o_par (d : ℕ) : 2^d%3=1 ∨ 2^d%3=2 := by
  have h := unidad d
  rw [Nat.mod_mod_of_dvd _ (by decide : 3∣81)] at h
  omega

theorem llega (v : 8≤d) (f : Nivel (Alternativa t q) (2^d))
    (p : 1≤q) (h : Tramo Final (2^d) t)
    (a : 0<x) (b : Ancho (2^d) x) : Final (t+16*q+1+d*q) x := by
  unfold Ancho at b
  rcases impar_o_par d with r|r
  · have k : q+1≤d*q := by
      have m := Nat.mul_le_mul_right q (by omega : 2≤d)
      omega
    exact creciente (by omega : t+16*q+1+q+1≤t+16*q+1+d*q)
      (extiende v f p h r a (by omega))
  exact todos v f p h r a (by omega)

theorem contiene (x D : ℕ) (a : x<2*D) : Ancho D x :=
  Or.inr (by omega)

end CodexBAvocetasElIntervaloQueSeRecuperaEnCadaAltura
#print axioms CodexBAvocetasElIntervaloQueSeRecuperaEnCadaAltura.impar_o_par
#print axioms CodexBAvocetasElIntervaloQueSeRecuperaEnCadaAltura.llega
#print axioms CodexBAvocetasElIntervaloQueSeRecuperaEnCadaAltura.contiene
