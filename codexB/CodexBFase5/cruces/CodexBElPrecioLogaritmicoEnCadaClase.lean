import CodexBTantasAlarmasComoSeQuiera

/- Codex B · R379. Orden logarítmico en cada altura, subfamilia y clase identitaria. Se meten todos los destinos pequeños a la vez, en la misma franja y con un calendario común a los 6800 padres. -/
namespace CodexBElPrecioLogaritmicoEnCadaClase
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
open CodexBTresMarcasEnLaPalabra (Hueco Marcas cual central derecha)
open CodexBLosDosRelojesDeLasMarcas (Reloj exacto corto largo lectura)
open CodexBDosHuecosConLaMismaLongitud (mapa bandas dos_cambios)
open CodexBElMapaDeLosHuecos (Serie marcas tramo recuento)
open CodexBCopiaSimultanea (D alza cabecera)
open CodexBCincoFechasDeAjuste (cambia)
open CodexBEscribirTodosLosBits (Escribe solo_uno alguno)
open CodexBUnCalendarioAMedida (Plan trama completa genera determina empieza)
open CodexBDosBloquesDeParidad (suma)
open CodexBElPesoDeUnaSerie (iguales)
open CodexBEncuentroDieciseis (viajero)
open CodexBAlcanzaCadaViajero (clase)
open CodexBCincoFechasDeAjuste (reducido baja)
open CodexBCopiaSimultanea (apto sincroniza dentro)
open CodexBLaSubfamiliaDeLasMarcas (Dentro Copia caben interna mantiene)
open CodexBCartografia (Coordenadas ventana)
open CodexBFijarElDestinoConUnImpar (umbral)
open CodexBCopiaSimultanea (Q A)
open CodexBVentanaTernaria (largo)
open CodexBUnaUnidadDeErrorEnElDestino (acota coloca)
open CodexBUnaCopiaEnCadaFranja (Codigo decodifica)
open CodexBOchoEtiquetasEnLaBanda (Guarda guarda)
open IgualdadIdentitaria (Identicos)
open CodexBEnLaAlturaBinariaExacta (EscribeTodo inyecta)
open CodexBOchoPesosTrasLasMarcas (inicio gasto llega demora)
open CodexBUnaListaDeTodosLosCambios (aparentes aparente)
open CodexBCuantasFalsasAlarmasEnTotal (limite cuenta)
open CodexBTantasAlarmasComoSeQuiera (rapido coste todos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b c u v h g d N B m w : ℕ}
set_option maxHeartbeats 2900000

variable {f : ℕ → ℕ} {L K P M H e : ℕ}

def precio (b h : ℕ) := 4*(D b+4)+7+2*3^(D b+h+12)
def pares (b h N : ℕ) := Nat.log 3 (N/precio b h)

theorem presupuesto (l : precio b h≤N) (a : ℕ) :
    coste a b h*3^pares b h N≤N := by
  have z : 0<precio b h := by unfold precio;omega
  have w : N/precio b h≠0 :=
    Nat.one_le_iff_ne_zero.mp ((Nat.le_div_iff_mul_le z).mpr (by rw [one_mul];exact l))
  have t : coste a b h≤precio b h := by
    have g := CodexBTrazo.cota (D b) a
    have e := Nat.pow_le_pow_right (n:=3) (by decide)
      (by omega : peso (D b) a+h+12≤D b+h+12)
    unfold coste precio
    omega
  exact (Nat.mul_le_mul t (Nat.pow_log_le_self 3 w)).trans (Nat.mul_div_le _ _)

theorem cada_altura (p : viajero a) (q : reducido a b h) (l : precio b h≤N) (j : N≤H) :
    ∃ R : ℕ → ℕ, Set.InjOn R (Set.Icc 1 (2^(H-N))) ∧
      ∀ x, 0<x → x≤2^(H-N) →
        Dentro a b h 1 0 (rapido (D b)) (pares b h N) (R x) ∧
        2^H<R x ∧ R x<2^(H+1) ∧ Codigo (inicio a b (pares b h N)+1) N x (R x) ∧
        Identicos x (R x) ∧ 2*pares b h N≤#(aparentes (R x) (H+1)) ∧
        #(aparentes (R x) (H+1))≤limite (H+1) := by
  have := todos p q _ (H-N) (presupuesto l a)
  rwa [Nat.add_sub_of_le j] at this

theorem mitad (p : viajero a) (q : reducido a b h) (u : 0<x)
    (l : 2*precio b h≤H) (c : x≤2^(H/2)) :
    ∃ y∈clase a b h, viajero y ∧ Identicos x y ∧ 2^H<y ∧ y<2^(H+1) ∧
      2*Nat.log 3 (H/(2*precio b h))≤#(aparentes y (H+1)) ∧
      #(aparentes y (H+1))≤limite (H+1) := by
  obtain ⟨R,_,g⟩ := cada_altura p q (by omega : precio b h≤H/2) (by omega : H/2≤H)
  obtain ⟨d,r,e,_,k,t,m⟩ := g x u
    (c.trans (Nat.pow_le_pow_right (by decide) (by omega : H/2≤H-H/2)))
  unfold pares at t
  rw [Nat.div_div_eq_div_mul] at t
  exact ⟨R x,d.pertenece,d.es,k,r,e,t,m⟩

theorem en_uno (p : viajero a) (q : reducido a b h) (l : 2*precio b h≤H) :
    ∃ y∈clase a b h, viajero y ∧ IgualdadIdentitaria.LlegaA1 y ∧
      2^H<y ∧ y<2^(H+1) ∧
      2*Nat.log 3 (H/(2*precio b h))≤#(aparentes y (H+1)) ∧
      #(aparentes y (H+1))≤limite (H+1) := by
  obtain ⟨y,z,t,k,m⟩ := mitad p q (by decide : 0<1) l (Nat.one_le_pow _ _ (by decide))
  exact ⟨y,z,t,(IgualdadIdentitaria.llega_a_1_iff _).mpr (IgualdadIdentitaria.identicos_symm k),m⟩

end CodexBElPrecioLogaritmicoEnCadaClase
#print axioms CodexBElPrecioLogaritmicoEnCadaClase.presupuesto
#print axioms CodexBElPrecioLogaritmicoEnCadaClase.cada_altura
#print axioms CodexBElPrecioLogaritmicoEnCadaClase.mitad
#print axioms CodexBElPrecioLogaritmicoEnCadaClase.en_uno
