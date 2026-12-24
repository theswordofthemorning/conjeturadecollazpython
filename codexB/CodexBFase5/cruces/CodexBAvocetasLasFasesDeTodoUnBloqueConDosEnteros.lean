import CodexBAvocetasLaSumaDeLasInversasPorBloquesCompletosOParciales

/- Codex B · R2004 · Avocetas. Para certificar longitudes se conservan la potencia de tres corriente y la suma de fases a ese denominador. Un segundo examen compara potencias opuestas en cada corte. -/
namespace CodexBAvocetasLasFasesDeTodoUnBloqueConDosEnteros
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja escala limites)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (diferencia)
open CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil (encadena)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa)
open CodexBAvocetasTreintaYDosMillonesDePasosDelRival (conjunto)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior bajo resta)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R S : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasElMayorInversoSePuedePonerAlPrincipioDelBloque (Malla despues antes enlaza)
open CodexBAvocetasCadaPosicionSeCargaAUnTerminoDistintoDeLaGuia (total mueve gira suma_una)
open CodexBAvocetasLaSumaDeLasInversasPorBloquesCompletosOParciales (positiva_total acotada varias agrupada)

def datos : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | i+1 =>
    let (p,s) := datos i
    if 2^(i+1)≤p then (p,s+2^i) else (3*p,3*(s+2^i))

theorem correcto (i : ℕ) :
    (datos i).1=3^minimo i ∧ ((datos i).2:ℚ)=3^minimo i*total i := by
  induction i with
  | zero => norm_num [datos,total,show minimo 0=0 by decide +kernel]
  | succ i ih =>
    obtain ⟨p,q⟩ := ih
    have z := CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo.siguiente i
    have t : total (i+1)=total i+2^i/3^minimo i := sum_range_succ _ i
    rw [datos,t]
    dsimp only
    rw [p]
    split
    next b =>
      have u := Nat.clog_le_of_le_pow b
      have e : minimo (i+1)=minimo i := le_antisymm u z.1
      simp only [e, Nat.cast_add, Nat.cast_pow,Nat.cast_ofNat,q,true_and]
      field_simp
    next b =>
      have u : minimo i≠minimo (i+1) := fun g=>b (g.symm ▸ piso (i+1))
      have e : minimo (i+1)=minimo i+1 := by omega
      simp only [e,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,q]
      constructor
      · exact mul_comm ..
      field_simp

theorem potencias (i : ℕ) : 0<(datos i).1 := by rw [(correcto i).1];positivity

theorem calcula (i : ℕ) : total i=(datos i).2/(↑(datos i).1:ℚ) := by
  rw [(correcto i).2,(correcto i).1,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem valida (h : ∀r ∈ range B,r=0 ∨ (datos r).1*(datos (B-r)).1≤3*2^B) :
    Malla B := by
  intro r p l
  have a := (h r (mem_range.mpr l)).resolve_left p.ne'
  rw [(correcto _).1,(correcto _).1,resta p,←pow_add,add_right_comm,pow_succ,mul_comm (3:ℕ)] at a
  exact Nat.le_of_mul_le_mul_right a (by decide)

end CodexBAvocetasLasFasesDeTodoUnBloqueConDosEnteros
#print axioms CodexBAvocetasLasFasesDeTodoUnBloqueConDosEnteros.correcto
#print axioms CodexBAvocetasLasFasesDeTodoUnBloqueConDosEnteros.potencias
#print axioms CodexBAvocetasLasFasesDeTodoUnBloqueConDosEnteros.calcula
#print axioms CodexBAvocetasLasFasesDeTodoUnBloqueConDosEnteros.valida
