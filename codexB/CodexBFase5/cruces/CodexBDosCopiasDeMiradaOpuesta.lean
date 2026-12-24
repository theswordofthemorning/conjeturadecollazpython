import CodexBElDestinoDeCadaAmpliacion

/- Codex B · R396. En la misma subfamilia, contracción y expansión con el mismo mapa de primeras parejas y el mismo destino en el mismo instante y peso. -/
namespace CodexBDosCopiasDeMiradaOpuesta
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBLaFaseDeLaCopia (copia Marca fase)
open CodexBCadaBloqueLeeUnaLetra (baja sube divide)
open CodexBAmpliarTodasLasPrimerasParejas (PrimeraEn texto multiplica exacta)
open CodexBPrimerAnchoSinRepetidos (Separa)
open CodexBUnaSolaParejaAdelanta (existe)
open CodexBElInicioDeCadaCambio (Cambio aparece cambia unica exactamente)
open CodexBElZoomHastaCualquierCorte (Dibuja escala viaje limpia cambios)
open CodexBEscribirTodosLosBits (alzada Escribe solo_uno)
open CodexBCopiaSimultanea (D alza)
open CodexBRamificacionDeUnaFecha (conserva)
open CodexBDosBloquesDeParidad (criterio)
open CodexBAmpliacionEnCadaSubfamilia (cabecera marca rama prefijo)
open CodexBCuatroEnUnaFranjaDeCambios (franja)
open CodexBCadaBloqueLeeUnaLetra (coloca fin)
open CodexBVisita (paso)
open CodexBPrecioInverso (primer)
open CodexBCopiasEnProgresion (positivo)
open CodexBLaParteFijaDelBloque (Plano medio pares impares cota)
open CodexBSubirOBajarConElMismoDibujo (cae trepa)
open CodexBLaUltimaAlarmaAparente (tope ultima reloj)
open CodexBNoSePuedeRepetirUnBloqueEntero (aparente techo distinto)
open CodexBAmpliarTodosLosRelojes (Rompe valora corta exacta_fase)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBAlcanzaCadaViajero (clase)
open CodexBCincoFechasDeAjuste (reducido)
open CodexBLaSubfamiliaDeLasMarcas (Copia anida mantiene)
open CodexBCopiasDeTodosLosPadres (replica lista todos)
open CodexBVentanaTernaria (largo)
open CodexBCartografia (Coordenadas ventana)
open CodexBElDestinoDeCadaAmpliacion (Copiada llegada recibe)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s c w z : ℕ → ℕ} {a b d h i j k L m n p q r t u v x y H N A B I J K : ℕ}
set_option maxHeartbeats 2800000

structure Gemelas (a b h L H : ℕ) (s : ℕ → ℕ) (N K v x y : ℕ) : Prop where
  izquierda : Copiada a b h 1 L H s N K v x
  derecha : Copiada a b h 0 L H s N K v y
  una : iterar N x = iterar N y
  iguales : Identicos x y
  separadas : x≠y
  signo : ∀ k, (k+1)*L≤2*H →
    64*iterar ((k+1)*L) x ≤ iterar (k*L) x ∧
    8*iterar (k*L) y ≤ iterar ((k+1)*L) y
  mapa : ∀ n, L≤n → n≤H → ∀ i j, Primera x n i j ↔ Primera y n i j
  aparentes : ∀ n, L≤n → n≤H → ∀ i j, Primera x n i j →
    iterar i x≠iterar j x ∧ iterar i y≠iterar j y

theorem une (l : 3*D b+6≤L) (p : L≤H)
    (g : Copiada a b h 1 L H s N K v x)
    (q : Copiada a b h 0 L H s N K v y) : Gemelas a b h L H s N K v x y := by
  have l₀ : 16≤D b := by unfold D;omega
  have h₁ : 0<x := lt_of_lt_of_le (by decide) (grande g.2.2.1)
  have h₂ : 0<y := lt_of_lt_of_le (by decide) (grande q.2.2.1)
  have e := g.2.2.2.1.trans q.2.2.2.1.symm
  have m (n : ℕ) (r : L≤n) (t : n≤H) (i j : ℕ) : Primera x n i j ↔ Primera y n i j :=
    (escala (marca (by omega) a (by decide)) g.2.1 r t).trans
      (escala (marca (by omega) a (by decide)) q.2.1 r t).symm
  have z (k : ℕ) (w : (k+1)*L≤2*H) :=
    And.intro (cae l₀ (by omega) h₁ g.2.1 w) (trepa l₀ l q.2.1 w)
  refine ⟨g,q,e,(CodexBIdentidad.shortcut ..).mpr ⟨N,N,e⟩,?_,z,m,?_⟩
  · intro r
    have u := z 0 (by rw [zero_add,one_mul];omega)
    rw [r,zero_mul,iterar] at u
    omega
  intro n r t i j w
  exact ⟨aparente l₀ l h₁ (by decide) g.2.1 r t w,
    aparente l₀ l h₂ (by decide) q.2.1 r t ((m n r t i j).mp w)⟩

theorem todas (r : viajero a) (d : reducido a b h) (l : 3*D b+6≤L) (p : L≤H)
    (f : ∀ i, s i<2) (m : largo (2*H+(h+2))≤t) :
    ∃ F G : ℕ → ℕ, ∀ v, viajero v →
    Gemelas a b h L H s (llegada H t) (2*H+1) v (F v) (G v) := by
  obtain ⟨F,g⟩ := recibe r d (by omega) p (by decide : 1<2) f m
  obtain ⟨G,q⟩ := recibe r d (by omega) p (by decide : 0<2) f m
  exact ⟨F,G,fun v w=>une l p (g v w) (q v w)⟩

end CodexBDosCopiasDeMiradaOpuesta
#print axioms CodexBDosCopiasDeMiradaOpuesta.une
#print axioms CodexBDosCopiasDeMiradaOpuesta.todas
