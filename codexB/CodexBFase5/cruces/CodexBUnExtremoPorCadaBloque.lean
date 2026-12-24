import CodexBElUltimoSaltoDeLaVentana

/- Codex B · R467. En cada bloque consecutivo de 2^k parámetros, cualquier subfamilia contiene una racha impar de largo k tras los bits fijados. Las cimas son inyectivas. -/
namespace CodexBUnExtremoPorCadaBloque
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M : ℕ} {C S A B Z : Finset ℕ}
set_option maxHeartbeats 2450000


def Cima (a b h k i : ℕ) := peso k (iterar (D b) (alza a b h i))=k

theorem existe (a b h k j : ℕ) : ∃ i, j ≤ i ∧ i<j+2^k ∧ Cima a b h k i := by
  obtain ⟨u,l,e⟩ := prolonga (alza a b h j) b h (le_refl k)
  have t := (cabecera (alza a b h j) b h u).2
  have r : alza (alza a b h j) b h u=alza a b h (j+u) := by unfold alza;ring
  rw [Cota.sumaPeso,t,r] at e
  exact ⟨j+u,by omega,by omega,Nat.add_left_cancel e⟩

def punta (a b h k i : ℕ) := iterar (D b+k) (alza a b h i)

theorem inyectiva (u : Cima a b h k i) (v : Cima a b h k j)
    (e : punta a b h k i=punta a b h k j) : i=j := by
  have l := cima u
  have t := cima v
  rw [←sumar] at l t
  unfold punta at e
  rw [e,t] at l
  have r := Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (by positivity) l)
  rw [(cabecera ..).1,(cabecera ..).1] at r
  exact (Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel r)).symm

theorem altura (a b h : ℕ) (l : 2*j≤3*i) :
    2*(iterar (D b) (alza a b h j)+1)<3*(iterar (D b) (alza a b h i)+1) := by
  have e := Nat.mul_le_mul_left (3^Q a b h) l
  rw [mul_left_comm _ 2,mul_left_comm _ 3] at e
  rw [(cabecera ..).1,(cabecera ..).1]
  omega

theorem pertenece (a b h k : ℕ) (l : i<N) :
    punta a b h k i∈tramo a (2^b*3^h) N∪
      (pasos (tramo a (2^b*3^h) N) (fun _=>D b+k)).image T :=
  visita.mpr ⟨_,mem_image.mpr ⟨i,mem_range.mpr l,rfl⟩,D b+k,le_rfl,rfl⟩

theorem sale_sola (p : 2*D b≤n) (u : Cima a b h (n+1) i)
    (l : i<N) (t : 2*N≤3*i) :
    punta a b h (n+1) i∈salidas (tramo a (2^b*3^h) N) (D b+(n+1)) := by
  refine mem_sdiff.mpr ⟨pertenece _ _ _ _ l,?_⟩
  intro g
  obtain ⟨y,r,k,z,w⟩ := sale.mp g
  obtain ⟨j,hj,rfl⟩ := mem_image.mp r
  have s := mem_range.mp hj
  exact (supera p z u (altura a b h (by omega : 2*j≤3*i))).ne w

end CodexBUnExtremoPorCadaBloque
#print axioms CodexBUnExtremoPorCadaBloque.existe
#print axioms CodexBUnExtremoPorCadaBloque.inyectiva
#print axioms CodexBUnExtremoPorCadaBloque.altura
#print axioms CodexBUnExtremoPorCadaBloque.pertenece
#print axioms CodexBUnExtremoPorCadaBloque.sale_sola
