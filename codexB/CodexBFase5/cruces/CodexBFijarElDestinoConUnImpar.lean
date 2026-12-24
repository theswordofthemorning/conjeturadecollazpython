import CodexBLaSubfamiliaDeLasMarcas
import CodexBUnidadConEtiqueta

/- Codex B · R374. Colocación explícita de todo destino coprimo con tres, incluido el uno. La cota depende del peso del prefijo y del número de tritos. -/
namespace CodexBFijarElDestinoConUnImpar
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
open CodexBCopiaSimultanea (Q A)
open CodexBVentanaTernaria (largo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b c u v h g d N B m w : ℕ}
set_option maxHeartbeats 2300000

variable {f : ℕ → ℕ} {L K P M H e : ℕ}

theorem umbral (r : reducido a b h) (e : largo (Q a b h)+2≤L) (p : z%3≠0) :
    3*A a b+2^(largo (Q a b h)-1)≤2^L*z := by
  have v : a<2^(D b)*3^(h+2) := by
    rw [show 2^(D b)*3^(h+2)=589824*(2^b*3^h) by unfold D;rw [pow_add,pow_add];ring]
    exact r
  have g : A a b<3^(Q a b h) := by
    unfold Q
    rw [pow_add]
    exact CodexBResiduoTrazo.tamano v
  let R := largo (Q a b h)
  have u : R<2^R := Nat.lt_two_pow_self
  have f : 2^(R-1)≤2^R := Nat.pow_le_pow_right (by decide) (by omega)
  have d : 2^(R+2)≤2^L*z := (Nat.pow_le_pow_right (by decide) e).trans
    (Nat.le_mul_of_pos_right _ (by omega))
  rw [pow_add] at d
  have := show R=2*3^(Q a b h) by rfl
  change 3*A a b + 2^(R-1)≤2^L*z
  omega

theorem coloca (r : reducido a b h) (e : largo (Q a b h)+2≤L) (p : z%3≠0) :
    ∃ x∈clase a b h, iterar (D b+L) x=z ∧ peso (D b+L) x=peso (D b) a+1 := by
  obtain ⟨t,i,l,g⟩ := CodexBUnImparEnFechaFija.existe p (umbral r e p)
  obtain ⟨u,w⟩ := CodexBUnImparEnFechaFija.recorre g (by omega : i<L)
  refine ⟨alza a b h t,⟨t,rfl⟩,?_⟩
  rw [sumar,Cota.sumaPeso,(cabecera _ _ _ _).1,(cabecera _ _ _ _).2,u,w]
  exact ⟨rfl,rfl⟩

theorem cota (z₀ : iterar N x=z) : x≤2^N*z := by
  rw [←z₀]
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0<3^peso N x)).trans (BasesPadres.cota N x)

def limite (a b h n : ℕ) := 2*3^(peso (D b) a+(n+3)+(h+2))+2

theorem serie (g : Plan (D b) f) (p : viajero a) (r : reducido a b h)
    (e : limite a b h n≤L) (z₀ : z%3≠0) :
    ∃ x, Dentro a b h 1 0 f n x ∧ iterar (f (n+2)+L) x=z ∧
      peso (f (n+2)+L) x=peso (D b) a+(n+4) ∧ x≤2^(f (n+2)+L)*z := by
  obtain ⟨y,q,w⟩ := interna g p r (by decide : 1≠0) (by decide) (by decide) n
  have d := w y ⟨0,by simp⟩
  have c := CodexBElPesoDeUnaSerie.par g d.serie
  rw [d.pesoEntrada] at c
  have t := caben g n
  have o : largo (Q y (b+(f (n+2)-D b)) h)+2≤L := by
    rw [Q,t,c];exact e
  obtain ⟨x,k,v,s⟩ := coloca q o z₀
  rw [t] at v s
  exact ⟨x,w x k,v,by rw [s,c];omega,cota v⟩

end CodexBFijarElDestinoConUnImpar
#print axioms CodexBFijarElDestinoConUnImpar.umbral
#print axioms CodexBFijarElDestinoConUnImpar.coloca
#print axioms CodexBFijarElDestinoConUnImpar.cota
#print axioms CodexBFijarElDestinoConUnImpar.serie
