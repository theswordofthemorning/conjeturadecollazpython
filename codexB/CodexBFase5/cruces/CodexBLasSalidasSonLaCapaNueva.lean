import CodexBElMinimoDeSalidasQueSiempreQueda

/- Codex B · R469. Las salidas del mapa coinciden con la capa de primera visita desde toda la muestra. Ese ancho sólo puede disminuir. -/
namespace CodexBLasSalidasSonLaCapaNueva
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M : ℕ} {C S A B Z : Finset ℕ}
set_option maxHeartbeats 2450000


def puntos (S : Finset ℕ) (k : ℕ) := pasos S (fun _=>k)
def Alcance (S : Finset ℕ) (w : ℕ) := ∃ x∈S, ∃ i, iterar i x=w

theorem antes : z∈puntos S k ↔ ∃ x∈S, ∃ i<k, iterar i x=z := sale
theorem inclusion (S : Finset ℕ) (h : i≤k) : puntos S i⊆puntos S k := by
  intro z t
  obtain ⟨x,p,j,l,r⟩ := antes.mp t
  exact antes.mpr ⟨x,p,j,l.trans_le h,r⟩

theorem suma (S : Finset ℕ) (k : ℕ) :
    puntos S (k+1)=S∪(puntos S k).image T := by
  ext z
  rw [antes,puntos,visita]
  simp only [Nat.lt_succ_iff]

theorem capa (S : Finset ℕ) (k : ℕ) : salidas S k=puntos S (k+1) \ puntos S k := by
  rw [suma]
  rfl

theorem fecha : z∈salidas S k ↔
    (∃ x∈S, iterar k x=z) ∧ ∀ y∈S, ∀ j<k, iterar j y≠z := by
  rw [capa,mem_sdiff,antes,antes]
  constructor
  · rintro ⟨⟨x,h,i,l,e⟩,u⟩
    have t : i=k := by
      by_contra f
      exact u ⟨x,h,i,by omega,e⟩
    exact ⟨⟨x,h,by rwa [←t]⟩,fun y r j v b=>u ⟨y,r,j,v,b⟩⟩
  rintro ⟨⟨x,h,e⟩,f⟩
  exact ⟨⟨x,h,_,Nat.lt_succ_self _,e⟩,fun ⟨y,t,i,l,u⟩=>f y t i l u⟩

theorem unica (p : z∈salidas S i) (q : z∈salidas S j) : i=j := by
  obtain ⟨⟨x,h,e⟩,f⟩ := fecha.mp p
  obtain ⟨⟨y,t,v⟩,g⟩ := fecha.mp q
  rcases lt_trichotomy i j with l|l|l
  · exact (g x h i l e).elim
  · exact l
  exact (f y t j l v).elim

theorem anterior (S : Finset ℕ) (k : ℕ) :
    salidas S (k+1)⊆(salidas S k).image T := by
  intro z h
  obtain ⟨⟨x,p,e⟩,v⟩ := fecha.mp h
  refine mem_image.mpr ⟨iterar k x,fecha.mpr ⟨⟨x,p,rfl⟩,?_⟩,(paso _ _).symm.trans e⟩
  intro y t j l g
  exact v y t (j+1) (by omega) (by rw [paso,g,←paso,e])

theorem baja (S : Finset ℕ) (h : i≤k) : #(salidas S k)≤#(salidas S i) := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (card_le_card (anterior S k)).trans (card_image_le.trans ih)

theorem nuevas (p : Viajeros S) (k : ℕ) : #(candidatos S k)+#(salidas S k)=#S :=
  conserva p (fun _=>k)

theorem volumen (S : Finset ℕ) (k : ℕ) : #(puntos S (k+1))=#(puntos S k)+#(salidas S k) := by
  rw [capa,add_comm (#(puntos S k))]
  exact (card_sdiff_add_card_eq_card (inclusion S (Nat.le_succ _))).symm

end CodexBLasSalidasSonLaCapaNueva
#print axioms CodexBLasSalidasSonLaCapaNueva.antes
#print axioms CodexBLasSalidasSonLaCapaNueva.inclusion
#print axioms CodexBLasSalidasSonLaCapaNueva.suma
#print axioms CodexBLasSalidasSonLaCapaNueva.capa
#print axioms CodexBLasSalidasSonLaCapaNueva.fecha
#print axioms CodexBLasSalidasSonLaCapaNueva.unica
#print axioms CodexBLasSalidasSonLaCapaNueva.anterior
#print axioms CodexBLasSalidasSonLaCapaNueva.baja
#print axioms CodexBLasSalidasSonLaCapaNueva.nuevas
#print axioms CodexBLasSalidasSonLaCapaNueva.volumen
