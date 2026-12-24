import CodexBElUltimoRelevoDeLaMuestra

/- Codex B · R471. El ancho de las capas nuevas se estabiliza. A partir de la primera capa mínima, T envía cada capa biyectivamente a la siguiente. -/
namespace CodexBElAnchoQuePermanece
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
open CodexBElMinimoDeSalidasQueSiempreQueda (espacio muestra cantidad viajeros muchas quedan estrictas necesarias)
open CodexBComoSeParteUnaClase (Repite)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm LlegaA1 llega_a_1_iff Collatz)
open CodexBLasSalidasSonLaCapaNueva (puntos Alcance antes inclusion suma capa fecha unica anterior baja nuevas volumen)
open CodexBElUltimoRelevoDeLaMuestra (cerrado completo sigue candidatos_todos relevo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M : ℕ} {C S A B Z : Finset ℕ}
set_option maxHeartbeats 2450000


open scoped Classical

def Minima (S : Finset ℕ) (k : ℕ) := ∀ j, #(salidas S k)≤#(salidas S j)

theorem existe (S : Finset ℕ) : ∃ k, Minima S k := by
  let P := fun t=>∃ i, #(salidas S i)=t
  have e : ∃ t, P t := ⟨_,0,rfl⟩
  obtain ⟨k,h⟩ := Nat.find_spec e
  exact ⟨k,fun j=>h.le.trans (Nat.find_min' e ⟨j,rfl⟩)⟩

noncomputable def nivel (S : Finset ℕ) := Nat.find (existe S)
noncomputable def ancho (S : Finset ℕ) := #(salidas S (nivel S))

theorem minimo (S : Finset ℕ) : Minima S (nivel S) := Nat.find_spec (existe S)
theorem menor (S : Finset ℕ) (k : ℕ) : ancho S≤#(salidas S k) := minimo S k

theorem alcanza : Minima S k ↔ #(salidas S k)=ancho S :=
  ⟨fun h=>le_antisymm (h _) (menor S k),fun e j=>e.le.trans (menor S j)⟩

theorem despues (p : Minima S k) (l : k≤j) : Minima S j :=
  fun i=>(baja S l).trans (p i)

theorem umbral : Minima S k ↔ nivel S≤k :=
  ⟨fun p=>Nat.find_min' (existe S) p,despues (minimo S)⟩

theorem transicion (p : Minima S k) : (salidas S k).image T=salidas S (k+1) :=
  (eq_of_subset_of_card_le (anterior S k) (card_image_le.trans (p _))).symm

theorem transporta (p : Minima S k) (i : ℕ) :
    (salidas S k).image (iterar i)=salidas S (k+i) := by
  induction i with
  | zero => rw [show iterar 0 = id by funext x;rw [iterar];rfl,image_id,add_zero]
  | succ i ih =>
    have v : iterar (i+1)=T ∘ iterar i := by funext x;exact paso x i
    rw [v,←image_image,ih,←add_assoc,transicion (despues p (Nat.le_add_right k i))]

theorem llega (p : Minima S k) (t : x∈salidas S k) (i : ℕ) :
    iterar i x∈salidas S (k+i) := by
  rw [←transporta p i]
  exact mem_image_of_mem _ t

theorem inyectiva (p : Minima S k) (i : ℕ) : Set.InjOn (iterar i) ↑(salidas S k) := by
  apply card_image_iff.mp
  rw [transporta p]
  exact le_antisymm (baja S (Nat.le_add_right k i)) (p _)

theorem alineacion (p : Minima S k) (u : x∈salidas S k) (v : y∈salidas S k)
    (e : iterar i x = iterar j y) : i=j ∧ x=y := by
  have b := llega p u i
  rw [e] at b
  have l := Nat.add_left_cancel (unica b (llega p v j))
  exact ⟨l,inyectiva p j u v (by rwa [l] at e)⟩

theorem recta (p : Minima S k) (i : ℕ) :
    #(puntos S (k+i))=#(puntos S k)+i*ancho S := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [←add_assoc,volumen,ih,alcanza.mp (despues p (Nat.le_add_right k i)),Nat.succ_mul,
      add_assoc]

end CodexBElAnchoQuePermanece
#print axioms CodexBElAnchoQuePermanece.existe
#print axioms CodexBElAnchoQuePermanece.minimo
#print axioms CodexBElAnchoQuePermanece.menor
#print axioms CodexBElAnchoQuePermanece.alcanza
#print axioms CodexBElAnchoQuePermanece.despues
#print axioms CodexBElAnchoQuePermanece.umbral
#print axioms CodexBElAnchoQuePermanece.transicion
#print axioms CodexBElAnchoQuePermanece.transporta
#print axioms CodexBElAnchoQuePermanece.llega
#print axioms CodexBElAnchoQuePermanece.inyectiva
#print axioms CodexBElAnchoQuePermanece.alineacion
#print axioms CodexBElAnchoQuePermanece.recta
