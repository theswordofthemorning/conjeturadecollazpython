import CodexBAvocetasUnaUltimaParidadComunSePuedeQuitar

/- Codex B · R1879 · Avocetas. A plazo rival no mayor que veintiuno, la comparación por pendientes da en tres pasos propios la misma respuesta que en dos, sin hipótesis sobre el origen. -/
namespace CodexBAvocetasHastaVeintiunoElTercerPasoNoSumaNada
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

theorem de_dos (t : Mejor n 3 k) (l : k≤21) : Gana n 2 k := by
  by_cases h : n%2=0
  · exact ⟨1,by decide,0,Nat.zero_le _,(mejor_cero ..).mpr (by simp [peso,h])⟩
  have a : n%2=1 := by omega
  have p : peso 1 n=1 := by simp [peso,a]
  by_cases r : iterar 1 n%2=0
  · refine ⟨2,le_rfl,0,Nat.zero_le _,(mejor_cero ..).mpr ?_⟩
    rw [show (2:ℕ)=1+1 by rfl,partes 1,p,r];decide
  have b : iterar 1 n%2=1 := by omega
  rcases Nat.eq_zero_or_pos k with rfl|z
  · have w := (mejor_cero ..).mp t
    have f : 2≤peso 3 n := by rw [show (3:ℕ)=2+1 by rfl,partes 2,partes 1,p,b];omega
    exact (w.not_ge ((by decide : 2^3≤3^2).trans (Nat.pow_le_pow_right (by decide) f))).elim
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero z.ne'
  obtain ⟨x,e,v⟩ := t
  have q := ultimos e a b l (v.elim le_of_lt (fun s=>s.1.le))
  exact ⟨2,le_rfl,j,Nat.le_succ _,suprime e q v⟩

theorem hasta_veintiuno (t : K≤21) : Gana n 3 K ↔ Gana n 2 K := by
  constructor
  · rintro ⟨d,u,k,r,v⟩
    rcases le_or_gt d 2 with z|z
    · exact ⟨d,z,k,r,v⟩
    rw [show d=3 by omega] at v
    obtain ⟨i,l,j,m,s⟩ := de_dos v (r.trans t)
    exact ⟨i,l,j,m.trans r,s⟩
  rintro ⟨d,u,k,r,v⟩
  exact ⟨d,by omega,k,r,v⟩

theorem menor_caja (t : K≤21) (l : d≤3) (u : k≤K) (q : ℕ) :
    Gana (n+vuelta 2 K*q) d k ↔ Gana n d k := by
  rcases le_or_gt d 2 with z|z
  · exact todo z u q
  rw [show d=3 by omega,hasta_veintiuno (u.trans t),hasta_veintiuno (u.trans t)]
  exact todo le_rfl u q

end CodexBAvocetasHastaVeintiunoElTercerPasoNoSumaNada
#print axioms CodexBAvocetasHastaVeintiunoElTercerPasoNoSumaNada.de_dos
#print axioms CodexBAvocetasHastaVeintiunoElTercerPasoNoSumaNada.hasta_veintiuno
#print axioms CodexBAvocetasHastaVeintiunoElTercerPasoNoSumaNada.menor_caja
