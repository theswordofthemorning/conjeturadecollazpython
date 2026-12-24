import CodexBFijarElDestinoConUnImpar

/- Codex B · R375. Una sola unidad en el destino basta para pagar toda la corrección. Los extremos se pueden tomar estrictos. -/
namespace CodexBUnaUnidadDeErrorEnElDestino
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b c u v h g d N B m w : ℕ}
set_option maxHeartbeats 2600000

variable {f : ℕ → ℕ} {L K P M H e : ℕ}

theorem aumento (a b h t : ℕ) :
    3^(peso (D b) a+1)*alza a b h t=
    3^(peso (D b) a+1)*a+2^D b*(3*(3^Q a b h*t)) := by
  rw [CodexBEscribirTodosLosBits.alzada,CodexBRamificacionDeUnaFecha.X,Q,pow_add _ _ (h+2),pow_succ]
  ring

theorem borde (r : reducido a b h) (e : largo (Q a b h)+3≤L)
    (m : CodexBUnImparEnFechaFija.Ajuste (Q a b h) (A a b) L z t) :
    3^(peso (D b) a+1)*alza a b h t<2^(D b+L)*z ∧
    2^(D b+L)*z<3^(peso (D b) a+1)*alza a b h t+2^(D b+L) := by
  obtain ⟨i,w,s⟩ := m
  have h₀ := umbral r (by omega : largo (Q a b h)+2≤L-1) (by decide : 1%3≠0)
  rw [mul_one] at h₀
  have k : 2^i≤2^(largo (Q a b h)-1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have z₀ : 2^(L-1)<2^L := Nat.pow_lt_pow_right (by decide) (by omega)
  have t₀ : 3^(peso (D b) a+1)*a≤2^D b*(3*A a b) := by
    have u := Nat.mul_le_mul_left 3 (BasesPadres.cota (D b) a)
    rw [pow_succ',mul_assoc]
    exact u.trans_eq (by unfold A;ring)
  have v : 0<2^i := by positivity
  have f : 2^(D b+L)*z =
      2^D b*(3*A a b)+2^D b*(3*(3^Q a b h*t))+2^D b*2^i := by
    rw [pow_add,mul_assoc,←s]
    ring
  have y := Nat.mul_lt_mul_of_pos_left (by omega : 3*A a b+2^i<2^L) (by positivity : 0<2^D b)
  rw [mul_add,←pow_add 2 (D b) L] at y
  have d : 0<2^D b*2^i := by positivity
  rw [f,aumento]
  omega

def acota (N K x z : ℕ) :=
    3^K*x<2^N*z ∧ 2^N*z<3^K*x+2^N

theorem coloca (r : reducido a b h) (e : largo (Q a b h)+3≤L) (p : z%3≠0) :
    ∃ x∈clase a b h, iterar (D b+L) x=z ∧ peso (D b+L) x=peso (D b) a+1 ∧
      acota (D b+L) (peso (D b) a+1) x z := by
  obtain ⟨t,g⟩ := CodexBUnImparEnFechaFija.existe p
    (umbral r (by omega : largo (Q a b h)+2≤L) p)
  have b₀ := borde r e g
  obtain ⟨i,l,g⟩ := g
  obtain ⟨u,w⟩ := CodexBUnImparEnFechaFija.recorre g (by omega : i<L)
  refine ⟨alza a b h t,⟨t,rfl⟩,?_⟩
  rw [sumar,Cota.sumaPeso,(cabecera _ _ _ _).1,(cabecera _ _ _ _).2,u,w]
  exact ⟨rfl,rfl,b₀⟩

end CodexBUnaUnidadDeErrorEnElDestino
#print axioms CodexBUnaUnidadDeErrorEnElDestino.aumento
#print axioms CodexBUnaUnidadDeErrorEnElDestino.borde
#print axioms CodexBUnaUnidadDeErrorEnElDestino.coloca
