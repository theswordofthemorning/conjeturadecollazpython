import CodexBHastaDondeCabeUnaCopia
import CodexBLaSubfamiliaDeLasMarcas

/- Codex B · R395. La ampliación se puede imponer sin perder la sincronización de los destinos en la red de 45. -/
namespace CodexBElDestinoDeCadaAmpliacion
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s c w z : ℕ → ℕ} {a b d h i j k L m n p q r t u v x y H N A B I J K : ℕ}
set_option maxHeartbeats 2250000

def Copiada (a b h u L H : ℕ) (s : ℕ → ℕ) (N K v x : ℕ) :=
  x∈clase a b h ∧ Dibuja x L H (cabecera a (D b) u) s ∧ Copia N K v x

theorem guarda (r : viajero a) (t : reducido a b h) (l : 2*D b+4≤L)
    (p : L≤H) (e : u<2) (f : ∀ i, s i<2) :
    ∃ y, viajero y ∧ reducido y (b+(2*H-D b)) h ∧
      ∀ x∈clase y (b+(2*H-D b)) h,
      x∈clase a b h ∧ Dibuja x L H (cabecera a (D b) u) s := by
  obtain ⟨i,v,z⟩ := rama l p a h e f
  obtain ⟨g,w⟩ := CodexBCincoFechasDeAjuste.baja r t v
  refine ⟨_,g,w,?_⟩
  rintro x ⟨k,rfl⟩
  change alza (alza a b h i) (b+(2*H-D b)) h k ∈ clase a b h ∧
    Dibuja (alza (alza a b h i) (b+(2*H-D b)) h k) L H (cabecera a (D b) u) s
  rw [anida]
  exact ⟨⟨_,rfl⟩,(z _).mpr (by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt v])⟩

def llegada (H t : ℕ) := 2*H+2*H+t

theorem recibe (r : viajero a) (d : reducido a b h) (l : 2*D b+4≤L)
    (p : L≤H) (e : u<2) (f : ∀ i, s i<2) (m : largo (2*H+(h+2))≤t) :
    ∃ F : ℕ → ℕ, ∀ v, viajero v → Copiada a b h u L H s (llegada H t) (2*H+1) v (F v) := by
  obtain ⟨y,g,w,z⟩ := guarda r d l p e f
  have q : D (b+(2*H-D b))=2*H := by unfold D at *;omega
  have k : lista y (b+(2*H-D b)) h (2*H) (2*H) t :=
    ⟨g,w,q.le,by omega,m⟩
  refine ⟨replica y (b+(2*H-D b)) h (2*H) (2*H) t,fun v pv=>?_⟩
  obtain ⟨a₁,a₂,a₃,a₄⟩ := todos k pv
  rw [show D (b+(2*H-D b)+2*H)+t=llegada H t by unfold D llegada at *;omega] at a₃ a₄
  exact ⟨(z _ a₁).1,(z _ a₁).2,a₂,a₃,a₄⟩

theorem red {M P : ℕ} (g : Copiada a b h u L H s N K M x)
    (w : Copiada i j k v L H c N K P y) (m : viajero M) (p : viajero P)
    (e : Coordenadas) :
    CodexBCartografia.mapa (ventana 45) x y e ↔
    CodexBCartografia.mapa (ventana 45) M P e :=
  mantiene m p g.2.2 w.2.2 e

end CodexBElDestinoDeCadaAmpliacion
#print axioms CodexBElDestinoDeCadaAmpliacion.guarda
#print axioms CodexBElDestinoDeCadaAmpliacion.recibe
#print axioms CodexBElDestinoDeCadaAmpliacion.red
