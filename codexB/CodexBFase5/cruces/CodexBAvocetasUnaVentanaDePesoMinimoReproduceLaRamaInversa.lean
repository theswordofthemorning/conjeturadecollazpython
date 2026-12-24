import CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa

/- Codex B · R1886 · Avocetas. Cuando la fase de la fecha supera a las de las primeras L fechas, los últimos L pasos con pesos mínimos reproducen la rama inversa canónica. -/
namespace CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le monotono)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa estricto distinta)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza mismo_resto)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase rango positiva)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (unica cambia diferente)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa iguala fase_mayor)
open CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir (reloj)
open CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos (cupo ultima le_ultima activa_ultima)
open CodexBAvocetasElPrimerRivalDelPropioDestino (estricta real_cero)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (Base)
open CodexBAvocetasElPeriodoMinimoParaLaFechaPropiaCero (turno)
open CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores (Comun)
open CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes (periodo minimo_periodo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {α β γ θ ω : ℚ}
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior resta bajo orden perfil posible Extremo existe)
open CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas (desde retrocede inversa preparados certificado)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (congruentes alcance misma_respuesta Dura Atajo divide)
open CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa (baja sube incompatibles certificado_todo resultado)

open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (llega)

theorem tres_fases (t : 0< i) : factor i (inferior i)=3*fase i := by
  rw [fase,resta t,factor,factor,pow_succ]
  field_simp

theorem recorta (t : 0< i) (p : fase i<fase (r+i)) :
    minimo (r+i)=minimo r+inferior i := by
  have c := (rango r).1
  have u := (rango r).2
  have v := (rango i).1
  have w := (rango i).2
  have y : fase r*fase i≤1/3 := by
    by_contra! q
    have g : fase r*fase i≤fase i := mul_le_of_le_one_left (by linarith) u
    exact p.not_ge ((llega q (g.trans w)).trans_le g)
  apply unica
  · rw [CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos.suma,show factor r (minimo r)=fase r from rfl,tres_fases t]
    nlinarith [mul_pos (sub_pos.mpr c) (sub_pos.mpr v)]
  rw [CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos.suma,tres_fases t]
  change fase r*(3*fase i)≤1
  linarith

def Record (L d : ℕ) := ∀i,0< i → i≤L → fase i<fase d
def Guia (L d n : ℕ) := ∀i≤L,peso (d-i) n=minimo (d-i)

theorem retroceso (t : L≤d) (p : Record L d) (a : i≤L) :
    minimo d=minimo (d-i)+inferior i := by
  rcases Nat.eq_zero_or_pos i with rfl|u
  · rw [Nat.sub_zero,show inferior 0=0 by decide +kernel,Nat.add_zero]
  have y : d-i+i=d := Nat.sub_add_cancel (a.trans t)
  exact (congrArg minimo y.symm).trans (recorta u (by rw [y];exact p i u a))

theorem extremo (t : L≤d) (p : Record L d) (h : Guia L d n) :
    Extremo L (iterar d n) := by
  refine ⟨iterar (d-L) n,by rw [←sumar,Nat.sub_add_cancel t],?_⟩
  intro i u
  have a := suma (d-L) i n
  rw [show d-L+i=d-(L-i) by omega,h _ (by omega),h _ le_rfl] at a
  have f := retroceso t p (show L-i≤L by omega)
  have b := retroceso t p le_rfl
  unfold perfil
  omega

end CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa
#print axioms CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa.tres_fases
#print axioms CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa.recorta
#print axioms CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa.retroceso
#print axioms CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa.extremo
