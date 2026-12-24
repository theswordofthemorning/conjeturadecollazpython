import CodexBUnaCopiaYUnBit
import CodexBRamificacionDeUnaFecha

/- Codex B · R361. W W seguido del bit opuesto al inicial sirve para toda palabra W. Una única clase de índices exige la copia y el corte. -/
namespace CodexBUnComienzoEnCualquierSubfamilia
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBLaDistanciaEntreCambios (intervalo)
open CodexBElSiguienteSegundoIndice (orden otra salto basico crece)
open CodexBTresBloquesDobles (Doble gira)
open CodexBGirarAdelantaLaPareja (desde doble no_gira)
open CodexBFibonacciEnLasPrimerasParejas (Banda Escala tres dos)
open CodexBPrimerAnchoSinRepetidos (Separa)
open CodexBUnaSolaParejaAdelanta (existe)
open CodexBElInicioDeCadaCambio (Cambio aparece cambia exactamente comienzo)
open Finset Classical
open CodexBCuantasParejasTomaUnaSemilla (posicion cuadrado lista cambios)
open CodexBLongitudDeUnaCopia (por_fecha copia)
open CodexBDosBloquesDeParidad (criterio)
open CodexBLaUltimaAlarmaAparente (tope fin ultima limpio)
open CodexBCuantasParejasTomaUnaSemilla (primer)
open CodexBElInicioDeCadaCambio (unica)
open CodexBElPeriodoBreveDelCentro (Cerca Tramo copia_a diferentes paso comun empuja)
open CodexBLaFronteraIzquierda (anterior solo_una ultimo dos_juntas)
open CodexBCuatroConIndicePequeno (Cortas Buena cuatro a_lo_sumo_dos)
open CodexBElPeriodoLlegaAlSegundo (pasa quedan)
open CodexBElCuartoObligaAGirar (descarta)
open CodexBCuatroEnUnaFranjaDeCambios (franja cardinal_dos)
open CodexBLogaritmoDeLosCambios (avanza tramos dobla logaritmo)
open CodexBUnaListaDeTodosLosCambios (finReal aparentes aparente final)
open CodexBCuantasFalsasAlarmasEnTotal (limite cuenta total separacion)
open CodexBUnaCopiaYUnBit (Primitiva primera amplia)
open CodexBRamificacionDeUnaFecha (X Sale juntos conserva compara)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b u v h g d N B : ℕ}
set_option maxHeartbeats 2150000

def Rotura (x p : ℕ) := Sale x 0 p p
def Alarma (x p : ℕ) := Primera x p 0 p ∧ Rotura x p

theorem inicial (a : Doble s p) (h : 0<p) (r : s 0≠s (2*p)) :
    Primitiva s (2*p+1) := by
  refine ⟨by omega,?_⟩
  intro d b l e
  have v := e (p-d) (by omega)
  have w := e (2*p-d) (by omega)
  have y := a (p-d) (by omega)
  have z := a 0 h
  rw [show d+(p-d)=p by omega] at v
  rw [show d+(2*p-d)=2*p by omega] at w
  rw [show p+(p-d)=2*p-d by omega] at y
  rw [add_zero] at z
  exact r (z.trans (v.symm.trans (y.trans w)))

theorem doble (g : Rotura x p) : Doble (bits x) p := by
  intro i l
  simpa only [zero_add] using (paridad.mpr g.1) i l

theorem cambio_bit (g : Rotura x p) : bits x 0≠bits x (2*p) := by
  intro h
  by_cases u : p=0
  · subst p
    exact g.2 (Nat.ModEq.refl _)
  apply g.2
  rw [nueva g.1,zero_add,←two_mul]
  have t := doble g 0 (by omega)
  rw [add_zero] at t
  exact t.symm.trans h

theorem prepara (h : 0<p) (g : Rotura x p) : Primitiva (bits x) (2*p+1) :=
  inicial (doble g) h (cambio_bit g)

theorem siguiente (h : 0<p) (g : Rotura x p) (e : Rotura x (2*p+1)) :
    Alarma x (2*p+1) := ⟨primera (doble e) (prepara h g),e⟩

theorem elige (h : 0<p) (c : Nat.Coprime 2 q) (x : ℕ) :
    ∃ z<2^(p+1), ∀ t, Rotura (X x p q t) p ↔ t%2^(p+1)=z := by
  have d : Coincide x 0 p 0 := by unfold Coincide Nat.ModEq;rw [pow_zero];omega
  simpa only [Rotura,zero_add,add_zero] using CodexBRamificacionDeUnaFecha.otra h c rfl d p

theorem exacta (a : Alarma x p) :
    Cambio x p ∧ primer x p=0 ∧ iterar 0 x≠iterar p x ∧ valor x (0,p)=p := by
  have d : iterar 0 x≠iterar p x := fun h=>a.2.2 (by unfold Coincide;rw [h])
  have l := (par a.1 d).1
  have w : ¬p+1≤valor x (0,p) := fun c=>a.2.2 ((valoracion (hasta a.1 d) a.1.1 le_rfl).mpr c)
  exact ⟨cambia a.1,unica (posicion (cambia a.1)) a.1,d,by omega⟩

end CodexBUnComienzoEnCualquierSubfamilia
#print axioms CodexBUnComienzoEnCualquierSubfamilia.inicial
#print axioms CodexBUnComienzoEnCualquierSubfamilia.doble
#print axioms CodexBUnComienzoEnCualquierSubfamilia.cambio_bit
#print axioms CodexBUnComienzoEnCualquierSubfamilia.prepara
#print axioms CodexBUnComienzoEnCualquierSubfamilia.siguiente
#print axioms CodexBUnComienzoEnCualquierSubfamilia.elige
#print axioms CodexBUnComienzoEnCualquierSubfamilia.exacta
