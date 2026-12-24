import CodexBAvocetasLasDosBasesQueSeSeparanAlPasoVeintidos

/- Codex B · R1875 · Avocetas. Todo período eventual común con tres pasos propios y al menos veintidós pasos rivales es divisible por ocho. -/
namespace CodexBAvocetasDesdeVeintidosSeNecesitaElTercerBit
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

theorem escala (a : Desde F p) (n : ℕ) (w : 0<b) :
    Desde (fun i=>F (n+b*i)) p := by
  obtain ⟨N,h⟩ := a
  have t (j x : ℕ) (u : N≤x) : F (x+p*j) ↔ F x := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ,←add_assoc,h _ (by omega),ih]
  refine ⟨N,fun i r=>?_⟩
  dsimp only
  rw [mul_add,←add_assoc,mul_comm b p]
  exact t _ _ (r.trans ((Nat.le_mul_of_pos_left _ w).trans (Nat.le_add_left ..)))

theorem tercer_bit (h : Comun 3 K p) (a : 22≤K) : 2^3∣p := by
  let F := fun i=>Gana (3695175+3^14*i) 3 22
  have t : Repite F (2^3) := by
    intro i
    unfold F
    have v := todo (n:=3695175+3^14*i) (D:=3) (K:=22) le_rfl le_rfl 1
    rw [vuelta,tercero.1,mul_one,mul_comm (2^3),add_assoc,←mul_add] at v
    exact v
  have e : Desde F p := escala (pasa h le_rfl a) _ (by positivity)
  refine forzoso (d:=2) t e (show 0≡4 [MOD 2^2] by decide) ?_ ?_
  · simpa [F] using testigo.1
  unfold F
  rw [tercero.2]
  exact testigo.2

end CodexBAvocetasDesdeVeintidosSeNecesitaElTercerBit
#print axioms CodexBAvocetasDesdeVeintidosSeNecesitaElTercerBit.escala
#print axioms CodexBAvocetasDesdeVeintidosSeNecesitaElTercerBit.tercer_bit
