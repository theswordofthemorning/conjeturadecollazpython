import CodexBAvocetasHastaVeintiunoElTercerPasoNoSumaNada

/- Codex B · R1880 · Avocetas. Si el rival tiene plazo cero y la guía hace pausa al final, el último paso propio no puede aportar una respuesta distinta. -/
namespace CodexBAvocetasUnPasoFinalQueNoCambiaElDescenso
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa distinta)
open CodexBAvocetasElRitmoDeLasSegundasClases (uno no_juntas)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Gana Mejor decide_rectangulo)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Mismas)
open CodexBAvocetasDecidirTodasLasEsquinasConLasListasCortas (examina primera)
open CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos (cupo)
open CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible (vuelta todo)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (Base)
open CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo (Repite Desde)
open CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores (Comun comun pasa posee forzoso)
open CodexBAvocetasCuandoLaUltimaFechaPuedeSerUnDescenso (mejor_cero baja sin_pausa)
open CodexBAvocetasElPeriodoMinimoDeLosDosRelojes (binario)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {F : ℕ → Prop}
open CodexBAvocetasLasDosBasesQueSeSeparanAlPasoVeintidos (positiva negativa testigo tercero)
open CodexBAvocetasDesdeVeintidosSeNecesitaElTercerBit (escala tercer_bit)
open CodexBAvocetasLaRamaRivalEnLosUltimosTresImpares (regreso huella tres_impares)
open CodexBAvocetasSeNecesitanSietePasosParesParaEntrarPorElOtroLado (cota final_par excluye)
open CodexBAvocetasUnaUltimaParidadComunSePuedeQuitar (final_paso suprime ultimos)
open CodexBAvocetasHastaVeintiunoElTercerPasoNoSumaNada (de_dos hasta_veintiuno menor_caja)

theorem previo (a : Pausa d) : Gana n (d+1) 0 ↔ Gana n d 0 := by
  rw [baja,baja]
  constructor
  · rintro ⟨i,t,l⟩
    rcases le_or_gt i d with r|r
    · exact ⟨i,r,l⟩
    rw [show i=d+1 by omega] at l
    refine ⟨d,le_rfl,?_⟩
    by_contra! h
    have u : minimo d≤peso d n := minimo_le.mpr h
    have v : minimo (d+1)≤peso (d+1) n := by rw [a,partes];omega
    exact l.not_ge (minimo_le.mp v)
  rintro ⟨i,t,l⟩
  exact ⟨i,by omega,l⟩

theorem reduce (a : Pausa d) (l : i≤d+1) (u : k≤0) (q : ℕ) :
    Gana (n+vuelta d 0*q) i k ↔ Gana n i k := by
  rcases le_or_gt i d with z|z
  · exact todo z u q
  rw [show k=0 by omega,show i=d+1 by omega,previo a,previo a]
  exact todo le_rfl le_rfl q

theorem limite (t : Comun (d+1) 0 p) (a : Pausa d) : 2^d∣p := by
  have h : Comun d 0 p := by
    obtain ⟨N,v⟩ := t
    exact ⟨N,fun n l i r k z=>v n l i (by omega) k z⟩
  rcases Nat.eq_zero_or_pos d with rfl|v
  · rw [pow_zero];exact one_dvd _
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
  exact sin_pausa h (fun l=>no_juntas l a)

theorem subcaja (t : Comun D K p) (l : d≤D) (v : k≤K) : Comun d k p := by
  obtain ⟨N,h⟩ := t
  exact ⟨N,fun n b i r j z=>h n b i (r.trans l) j (z.trans v)⟩

theorem transfiere (t : ∀n,∀d≤D,∀k≤K,Gana (n+p) d k ↔ Gana n d k) : Comun D K p := by
  refine ⟨borde (max D K)+1,fun n r d u k v=>?_⟩
  have a := u.trans (le_max_left D K)
  have b := v.trans (le_max_right D K)
  have h : borde (max D K)<n := by omega
  rw [decide_rectangulo (h.trans_le (Nat.le_add_right ..)) a b,decide_rectangulo h a b,t n d u k v]

end CodexBAvocetasUnPasoFinalQueNoCambiaElDescenso
#print axioms CodexBAvocetasUnPasoFinalQueNoCambiaElDescenso.previo
#print axioms CodexBAvocetasUnPasoFinalQueNoCambiaElDescenso.reduce
#print axioms CodexBAvocetasUnPasoFinalQueNoCambiaElDescenso.limite
#print axioms CodexBAvocetasUnPasoFinalQueNoCambiaElDescenso.subcaja
#print axioms CodexBAvocetasUnPasoFinalQueNoCambiaElDescenso.transfiere
