import CodexBAvocetasLaRamaRivalEnLosUltimosTresImpares

/- Codex B · R1877 · Avocetas. Para alcanzar un entero congruente con menos uno módulo veintisiete desde un último paso par, tres impares exigen siete pares. Una pendiente de veintisiete octavos los excluye hasta veintiuno. -/
namespace CodexBAvocetasSeNecesitanSietePasosParesParaEntrarPorElOtroLado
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

theorem cota (a : 2^(k+1)*27≤2^3*3^peso (k+1) x) (u : k+1≤21) :
    3≤peso (k+1) x ∧ k+1≤peso (k+1) x+6 := by
  have b := pocos (k+1) x
  constructor
  · by_contra! l
    have v := Nat.pow_le_pow_right (by decide : 0<3) (show peso (k+1) x≤2 by omega)
    have r := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤k+1 by omega)
    by_cases j : k=0
    · have := Nat.pow_le_pow_right (by decide : 0<3) (show peso (k+1) x≤1 by omega)
      omega
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤k+1 by omega)
    omega
  by_contra! v
  have y : ∀i : Fin 15,2^3*3^(i:ℕ)<2^((i:ℕ)+7)*27 := by decide +kernel
  have z := y ⟨peso (k+1) x,by omega⟩
  dsimp only at z
  have r := Nat.pow_le_pow_right (by decide : 0<2) (show peso (k+1) x+7≤k+1 by omega)
  omega

theorem final_par (v : iterar k x%2=0)
    (e : iterar (k+1) x=26+27*q) (t : 3≤peso (k+1) x) :
    peso (k+1) x+7≤k+1 := by
  have h : T (iterar k x)=26+27*q := by
    rw [sumar] at e
    simpa only [iterar] using e
  rw [T,ite_eq_left v] at h
  have b : iterar k x=52+3^3*(2*q) := by omega
  rw [partes,v,add_zero] at t ⊢
  by_contra! p
  have z := huella t (by omega : k+3≤8+peso k x) b
  rw [tres_impares.1] at z
  contradiction

theorem excluye (a : 2^(k+1)*27≤2^3*3^peso (k+1) x) (u : k+1≤21)
    (e : iterar (k+1) x=26+27*q) : iterar k x%2=1 := by
  obtain ⟨t,r⟩ := cota a u
  by_contra! l
  have := final_par (by omega : iterar k x%2=0) e t
  omega

end CodexBAvocetasSeNecesitanSietePasosParesParaEntrarPorElOtroLado
#print axioms CodexBAvocetasSeNecesitanSietePasosParesParaEntrarPorElOtroLado.cota
#print axioms CodexBAvocetasSeNecesitanSietePasosParesParaEntrarPorElOtroLado.final_par
#print axioms CodexBAvocetasSeNecesitanSietePasosParesParaEntrarPorElOtroLado.excluye
