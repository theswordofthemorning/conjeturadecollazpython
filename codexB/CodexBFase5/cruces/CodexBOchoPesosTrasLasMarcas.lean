import CodexBEnLaAlturaBinariaExacta

/- Codex B · R377. Siete bits libres después de las marcas pagan las ocho etiquetas de identidad. Un solo paso impar posterior ubica cada destino en la fecha indicada. -/
namespace CodexBOchoPesosTrasLasMarcas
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b c u v h g d N B m w : ℕ}
set_option maxHeartbeats 2800000

variable {f : ℕ → ℕ} {L K P M H e : ℕ}

def demora (P h : ℕ) := 2*3^(P+7+(h+2))+3

theorem ocho (p : viajero y) (q : reducido y b h) (e : peso (D b) y=P)
    (l : demora P h≤L) :
    EscribeTodo (D b+7+L) (P+1) (fun x=>x∈clase y b h) := by
  intro t v z g
  obtain ⟨i,w,r⟩ := CodexBCincoFechasDeAjuste.prolonga y b h (show t≤7 by omega)
  obtain ⟨_,a⟩ := baja p q w
  have j : D (b+7)=D b+7 := by unfold D;omega
  rw [←j,e] at r
  have u : largo (Q (alza y b h i) (b+7) h)+3≤L := by
    rw [Q,r,CodexBVentanaTernaria.largo]
    unfold demora at l
    have := Nat.pow_le_pow_right (n:=3) (by decide) (by omega : P+t+(h+2)≤P+7+(h+2))
    omega
  obtain ⟨x,k,d,f,s⟩ := coloca a u g
  rw [r,show P+t+1=P+1+t by omega] at f s
  rw [j] at d f s
  refine ⟨x,?_,d,f,s⟩
  obtain ⟨m,rfl⟩ := k
  exact ⟨i+2^7*m,by exact CodexBLaSubfamiliaDeLasMarcas.anida y b h i 7 m⟩

def inicio (a b n : ℕ) := peso (D b) a+(n+3)
def gasto (a b h n : ℕ) (f : ℕ → ℕ) := f (n+2)+7+demora (inicio a b n) h

theorem llega (g : Plan (D b) f) (p : viajero a) (q : reducido a b h)
    (l : gasto a b h n f≤N) :
    EscribeTodo N (inicio a b n+1) (Dentro a b h 1 0 f n) := by
  obtain ⟨y,r,w⟩ := interna g p q (by decide : 1≠0) (by decide) (by decide) n
  have u := w y ⟨0,by simp⟩
  have t := CodexBElPesoDeUnaSerie.par g u.serie
  rw [u.pesoEntrada,←caben g n] at t
  let L := N-(f (n+2)+7)
  unfold gasto at l
  have e := ocho u.es r t (show demora (peso (D b) a+(n+3)) h≤L by unfold L inicio at *;omega)
  rw [caben g n,show f (n+2)+7+L=N by unfold L;omega] at e
  intro i b z p
  obtain ⟨x,v,d,s,h⟩ := e i b z p
  exact ⟨x,w x v,d,s,h⟩

end CodexBOchoPesosTrasLasMarcas
#print axioms CodexBOchoPesosTrasLasMarcas.ocho
#print axioms CodexBOchoPesosTrasLasMarcas.llega
