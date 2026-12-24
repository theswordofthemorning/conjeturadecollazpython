import CodexBLaSubfamiliaDeLasMarcas

/- Codex B · R373. Todas las listas de marcas que caben en H y todas las subfamilias de profundidad ternaria h comparten la fecha y el peso de la copia, incluso al invertir los bits. -/
namespace CodexBElMismoMapaConPesosOpuestos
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b c u v h g d N B m w : ℕ}
set_option maxHeartbeats 2150000

variable {f : ℕ → ℕ} {L K P M H e : ℕ}

theorem todas (g : Plan (D b) f) (p : viajero a) (s : reducido a b h)
    (r : u≠v) (u₀ : u<2) (v₀ : v<2) (w₀ : f (n+2)≤H)
    (l : 2*3^(H+(h+2))≤L) :
    ∃ R : ℕ → ℕ, ∀ w, viajero w →
      Dentro a b h u v f n (R w) ∧ Copia (2*H+L) (H+1) w (R w) := by
  obtain ⟨y,q,c⟩ := interna g p s r u₀ v₀ n
  let B := b+(f (n+2)-D b)
  let j := 2*H-f (n+2)
  have t : D B=f (n+2) := caben g n
  have e := (c y ⟨0,by simp⟩).es
  have k : CodexBCopiasDeTodosLosPadres.lista y B h j H L :=
    ⟨e,q,by omega,by unfold j;omega,l⟩
  have z : D (B+j)=2*H := by unfold D j at *;omega
  refine ⟨CodexBCopiasDeTodosLosPadres.replica y B h j H L,fun w m=>?_⟩
  obtain ⟨a₀,v₁,a₁,v₂⟩ := CodexBCopiasDeTodosLosPadres.todos k m
  rw [z] at a₁ v₂
  exact ⟨c _ a₀,v₁,a₁,v₂⟩

theorem cambia_peso (g : Plan (D b) f)
    (r : Dentro a b h 1 0 f n x) (s : Dentro a b h 0 1 f n y) :
    peso (f (n+2)) y+D b+2*(n+3)=peso (f (n+2)) x+f (n+2) := by
  have t := CodexBElPesoDeUnaSerie.par g r.serie
  have e := CodexBElPesoDeUnaSerie.impar g s.serie
  rw [r.pesoEntrada] at t
  rw [s.pesoEntrada] at e
  omega

theorem contrarios (g : Plan (D b) f) (p : viajero a) (s : reducido a b h)
    (w₀ : f (n+2)≤H) (l : 2*3^(H+(h+2))≤L) :
    ∃ R S : ℕ → ℕ, ∀ w z, viajero w → viajero z →
      Dentro a b h 1 0 f n (R w) ∧ Dentro a b h 0 1 f n (S z) ∧
      Copia (2*H+L) (H+1) w (R w) ∧ Copia (2*H+L) (H+1) z (S z) ∧
      peso (f (n+2)) (S z)+D b+2*(n+3)=peso (f (n+2)) (R w)+f (n+2) ∧
      (∀ e : Coordenadas, CodexBCartografia.mapa (ventana 45) (R w) (S z) e ↔
        CodexBCartografia.mapa (ventana 45) w z e) ∧
      ∀ k<n, ∀ t, f (k+1)+1≤t → t≤f (k+2) →
        (Separa (R w) t ↔ Separa (S z) t) ∧
        ∀ i j, Primera (R w) t i j ↔ Primera (S z) t i j := by
  obtain ⟨R,e⟩ := todas g p s (by decide : 1≠0) (by decide) (by decide) w₀ l
  obtain ⟨S,d⟩ := todas g p s (by decide : 0≠1) (by decide) (by decide) w₀ l
  refine ⟨R,S,fun w z v u=>?_⟩
  obtain ⟨r,i⟩ := e w v
  obtain ⟨t,j⟩ := d z u
  exact ⟨r,t,i,j,cambia_peso g r t,mantiene v u i j,fun _ a _ b c=>iguales r.serie t.serie a b c⟩

end CodexBElMismoMapaConPesosOpuestos
#print axioms CodexBElMismoMapaConPesosOpuestos.todas
#print axioms CodexBElMismoMapaConPesosOpuestos.cambia_peso
#print axioms CodexBElMismoMapaConPesosOpuestos.contrarios
