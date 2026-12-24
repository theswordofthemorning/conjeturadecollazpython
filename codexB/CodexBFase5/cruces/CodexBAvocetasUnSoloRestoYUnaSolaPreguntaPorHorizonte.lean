import CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas

/- Codex B · R1884 · Avocetas. Todos los extremos para el mismo largo comparten un resto ternario. Una sola respuesta por horizonte decide si todos certifican o todos admiten un rival por pendiente. -/
namespace CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte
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

open CodexBAvocetasSoloCuentanLosTritosDelRetraso (mon tritos)
open CodexBAvocetasUnPeriodoEntreLaMitadYLosTresMedios (cabe)
open CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo (multiplo)

theorem congruentes (a : Extremo L x) (b : Extremo L y) : x≡y [MOD 3^inferior L] := by
  obtain ⟨u,rfl,v⟩ := a
  obtain ⟨w,rfl,t⟩ := b
  have h := mismo_resto (d:=L) (a:=u) (b:=w) fun i l=>(v i l).trans (t i l).symm
  have p (n : ℕ) (e : ∀i≤L,peso i n=perfil L i) :
      iterar L n%3^inferior L=iterar L (n%2^L)%3^inferior L := by
    have z := e L le_rfl
    rw [perfil,Nat.sub_self,show inferior 0=0 by decide +kernel,Nat.sub_zero] at z
    have r := alzar L (n%2^L) (n/2^L)
    rw [Nat.mod_add_div] at r
    rw [r.2] at z
    rw [r.1,z,Nat.add_mul_mod_self_left]
  exact (p u v).trans ((congrArg (fun n=>iterar L n%3^inferior L)
    (show u%2^L=w%2^L from h)).trans (p w t).symm)

theorem alcance (H : ℕ) : cupo H≤ inferior (H+1) := by
  have p := (cabe H).1
  have q := (bajo (H+1)).2
  rw [pow_succ 2] at q
  have t : 3^tritos H<3^(inferior (H+1)+1) := by omega
  have u := (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp t
  rw [cupo,iguala (activa_ultima H)]
  exact (mon (le_ultima H)).trans (by omega)

theorem misma_respuesta (a : Extremo (H+1) x) (b : Extremo (H+1) y) :
    Busca x 0 H ↔ Busca y 0 H := by
  have h : x%3^cupo H=y%3^cupo H :=
    (congruentes a b).of_dvd (pow_dvd_pow 3 (alcance H))
  have p (n : ℕ) : Busca n 0 H ↔ Busca (n%3^cupo H) 0 H := by
    have r := multiplo (turno H) (n/3^cupo H) (n%3^cupo H)
    rwa [Nat.mod_add_div] at r
  exact (p x).trans (by rw [h];exact (p y).symm)

def Dura (H : ℕ) := ∀y,Extremo (H+1) y → ¬Busca y 0 H
def Atajo (H : ℕ) := ∀y,Extremo (H+1) y → Busca y 0 H

theorem divide (H : ℕ) : Dura H ∨ Atajo H := by
  obtain ⟨x,t⟩ := existe (H+1)
  by_cases h : Busca x 0 H
  · exact Or.inr fun _ v=>(misma_respuesta t v).mp h
  exact Or.inl fun _ v w=>h ((misma_respuesta t v).mpr w)

end CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte
#print axioms CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte.congruentes
#print axioms CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte.alcance
#print axioms CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte.misma_respuesta
#print axioms CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte.divide
