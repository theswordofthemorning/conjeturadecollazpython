import CodexBUnExtremoPorCadaBloque

/- Codex B · R468. Un plazo fijo deja al menos una salida irreducible en cada 3 por 2^k parámetros de la muestra, para k pasos libres suficientes. -/
namespace CodexBElMinimoDeSalidasQueSiempreQueda
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBLaPrimeraUveEntreTodosLosDesfases (Comun)
open CodexBLasUvesAntesDeTodaVuelta (SinVuelta alinea)
open CodexBUnaUveMenosQueSemillas (Viajeros uves simetria)
open CodexBLaRelacionDePrimerEncuentro (Juntas previa)
open CodexBElPrecioDeUnCicloDesconocido (Periodico corte propiedades invierte)
open CodexBUnaCajaEnCualquierAltura (Caja Mucho alto bajo)
open CodexBLosPesosEnUnaSolaCoordenada (sitio sitio_menor llegan)
open CodexBLaCotaQueViajaConElIntervalo (junta_cotas traslada)
open CodexBElDeficitQueNuncaDisminuye (grupos total crece)
open CodexBContarAristasEnLugarDeParejas (bifurca enlaces finales es_bifurca)
open CodexBDeCadaAristaASuOrigen (pasos destino sale llega visita ultima frontera conserva)
open CodexBLaPrimeraUveAntesDeLaFecha (Admisibles Pronta certeza detecta exacta)
open CodexBLasUvesQueYaExistenEnLaVentana (para vistas abiertas hasta cabe seguros tiempo limite)
open CodexBNingunaPrimeraUveEsPeriodica (adelante previo libre ajeno solo_antes ninguno)
open CodexBSoloElCicloPuedeFingirUnaUve (candidatos salidas vueltas diagnostico residuo)
open CodexBCuantosDestinosEnCincoN (recta primera tempranas observadas)
open CodexBElMaximoEnUnaSolaProgresion (serie frente fila pertenece empieza aumenta largo copia)
open CodexBTodosLosNuevesDelMapa (tramo salto cardinal son bloque proporcion)
open CodexBCopiaSimultanea (D Q A alza cabecera)
open CodexBCincoFechasDeAjuste (prolonga)
open CodexBElUltimoSaltoDeLaVentana (supera cima)
open CodexBUnExtremoPorCadaBloque (Cima punta inyectiva sale_sola)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M : ℕ} {C S A B Z : Finset ℕ}
set_option maxHeartbeats 2450000


def espacio (k : ℕ) := 3*2^k
def muestra (a b h N : ℕ) := tramo a (2^b*3^h) N

theorem cantidad (a b h N : ℕ) : #(muestra a b h N)=N := cardinal (by positivity) a N
theorem viajeros (p : viajero a) (b h N : ℕ) : Viajeros (muestra a b h N) := son p _ N

theorem indices (a b h : ℕ) (t : espacio k*M≤N) :
    ∃ f : ℕ → ℕ, (∀ i<M, f i<N ∧ 2*N≤3*f i ∧ Cima a b h k (f i)) ∧
      ∀ i j, f i=f j → i=j := by
  let d := N-2^k*M
  unfold espacio at t
  rw [mul_assoc] at t
  choose f r using (fun i=>CodexBUnExtremoPorCadaBloque.existe a b h k (d+2^k*i))
  have l : ∀ i j, i<j → f i<d+2^k*j := by
    intro i j v
    have h₁ := (r i).2.1
    have w := Nat.mul_le_mul_left (2^k) (show i+1≤j from v)
    rw [Nat.mul_succ] at w
    omega
  refine ⟨f,?_,?_⟩
  · intro i v
    obtain ⟨p,_,u⟩ := r i
    have w := l i M v
    unfold d at *
    exact ⟨by omega,by omega,u⟩
  intro i j e
  rcases lt_trichotomy i j with p|p|p
  · have := (l i j p).trans_le (r j).1
    omega
  · exact p
  have := (l j i p).trans_le (r i).1
  omega

theorem muchas (a h : ℕ) (p : 2*D b<k) (t : espacio k*M≤N) :
    M≤#(salidas (muestra a b h N) (D b+k)) := by
  cases k with
  | zero => omega
  | succ n =>
    obtain ⟨f,u,v⟩ := indices a b h t
    rw [←card_range M]
    apply card_le_card_of_injOn (fun i=>punta a b h (n+1) (f i))
    · intro i l
      obtain ⟨s,r,w⟩ := u i (mem_range.mp l)
      exact sale_sola (by omega) w s r
    intro i l j z e
    exact v i j (inyectiva (u i (mem_range.mp l)).2.2 (u j (mem_range.mp z)).2.2 e)

theorem quedan (a h N : ℕ) (p : 2*D b<k) :
    N/espacio k≤#(salidas (muestra a b h N) (D b+k)) :=
  muchas a h p (Nat.mul_div_le _ _)

theorem estrictas (p : viajero a) (l : 2*D b<k) (t : i≤D b+k) (h N : ℕ) :
    N/espacio k+#(vistas (muestra a b h N) i)≤N := by
  have r := card_le_card (CodexBLasUvesQueYaExistenEnLaVentana.sube (muestra a b h N) t)
  have u := CodexBSoloElCicloPuedeFingirUnaUve.contabilidad (viajeros p b h N) (D b+k)
  rw [cantidad] at u
  have := quedan a h N l
  omega

theorem necesarias (p : viajero a) (l : 2*D b<k) (t : i≤D b+k)
    (g : N≤#(vistas (muestra a b h N) i)+L) : N<espacio k*(L+1) := by
  have v := estrictas p l t h N
  have f : 0<espacio k := by unfold espacio;positivity
  rw [mul_comm]
  exact (Nat.div_lt_iff_lt_mul f).mp (by omega)

end CodexBElMinimoDeSalidasQueSiempreQueda
#print axioms CodexBElMinimoDeSalidasQueSiempreQueda.cantidad
#print axioms CodexBElMinimoDeSalidasQueSiempreQueda.viajeros
#print axioms CodexBElMinimoDeSalidasQueSiempreQueda.indices
#print axioms CodexBElMinimoDeSalidasQueSiempreQueda.muchas
#print axioms CodexBElMinimoDeSalidasQueSiempreQueda.quedan
#print axioms CodexBElMinimoDeSalidasQueSiempreQueda.estrictas
#print axioms CodexBElMinimoDeSalidasQueSiempreQueda.necesarias
