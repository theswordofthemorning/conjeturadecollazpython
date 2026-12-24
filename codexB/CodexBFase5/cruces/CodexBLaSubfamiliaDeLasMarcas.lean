import CodexBElPesoDeUnaSerie
import CodexBCopiasDeTodosLosPadres

/- Codex B · R372. El prefijo de marcas se conserva en toda la progresión. Se puede copiar dentro de ella el mapa de la red de 45. -/
namespace CodexBLaSubfamiliaDeLasMarcas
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
open CodexBCartografia (Coordenadas ventana)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b c u v h g d N B m w : ℕ}
set_option maxHeartbeats 2150000

variable {f : ℕ → ℕ} {L K P M H e : ℕ}

structure Dentro (a b h u v : ℕ) (f : ℕ → ℕ) (n x : ℕ) : Prop where
  pertenece : x∈clase a b h
  es : viajero x
  serie : Serie (bits x) u v f n
  pesoEntrada : peso (D b) x=peso (D b) a

theorem anida (a b h i j t : ℕ) :
    alza (alza a b h i) (b+j) h t=alza a b h (i+2^j*t) := by
  unfold alza
  rw [pow_add];ring

theorem interna (g : Plan (D b) f) (p : viajero a) (s : reducido a b h)
    (u₀ : u≠v) (u₁ : u<2) (v₁ : v<2) (n : ℕ) :
    ∃ y, reducido y (b+(f (n+2)-D b)) h ∧
      ∀ x∈clase y (b+(f (n+2)-D b)) h, Dentro a b h u v f n x := by
  obtain ⟨i,t,z⟩ := completa g a h n u₀ u₁ v₁
  refine ⟨alza a b h i,(baja p s t).2,?_⟩
  rintro x ⟨k,rfl⟩
  change Dentro a b h u v f n (alza (alza a b h i) _ _ _)
  rw [anida]
  exact ⟨⟨_,rfl⟩,by unfold viajero alza;rw [Nat.add_mul_mod_self_left];exact p,
    (z _).mpr (by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t]),(cabecera ..).2⟩

theorem caben (g : Plan (D b) f) (n : ℕ) :
    D (b+(f (n+2)-D b))=f (n+2) := by
  have := empieza g (n+2)
  unfold D at *
  omega

def Copia (N K w x : ℕ) := viajero x ∧ iterar N x=T w ∧ peso N x=K

theorem mantiene (p : viajero w) (q : viajero z) (r : Copia N K w x) (s : Copia N K z y)
    (e : Coordenadas) :
    CodexBCartografia.mapa (ventana 45) x y e ↔ CodexBCartografia.mapa (ventana 45) w z e := by
  rw [CodexBCoordenadasEn45.completa r.1 s.1 le_rfl,
      CodexBCoordenadasEn45.completa p q le_rfl,
      CodexBCuartoPiso.cola r.2 s.2,
      CodexBCuartoPiso.cola (CodexBCuartoPiso.uno p) (CodexBCuartoPiso.uno q)]

end CodexBLaSubfamiliaDeLasMarcas
#print axioms CodexBLaSubfamiliaDeLasMarcas.anida
#print axioms CodexBLaSubfamiliaDeLasMarcas.interna
#print axioms CodexBLaSubfamiliaDeLasMarcas.caben
#print axioms CodexBLaSubfamiliaDeLasMarcas.mantiene
