import CodexBAvocetasElPolinomioFrenteAlExponencial

/- Codex B · R1145 · Avocetas. Para cubrir todos los tramos de largo fijo hacen falta más de logaritmo en base dos de seis pasos por altura salvo una corrección logarítmica explícita. Antes de la cota hay un tramo de ramas cero aisladas. -/
namespace CodexBAvocetasElPlazoQueNecesitaElAmarre
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasReflejo (retro simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLasDosEscalasDelReflejo (escala cae pos suelo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (extra adicion)
open CodexBAvocetasUnSextoDelFactor (seis)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero)
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e h i j k l m n p q r s t u v w x y z A B C D E F G H L M N P Q R U V W X : ℕ}
open CodexBAvocetasUnaColumnaJuntoAUnaFraccion (indice rama coef mas cabe delante prefijo llega)
open CodexBAvocetasMedirCualquierReloj (Cerca Vista antes luego)
open CodexBAvocetasLaSeparacionDeLosDosFactores (todas escala_mas Razones separa)
open CodexBAvocetasLosExponentesDeUnaCita (Casi cancela cita)
open Real (log)
open CodexBAvocetasDosLogaritmosEnUnaFranja (recta Estrecha estrecha)
open CodexBAvocetasElDeterminanteDeDosEscalas (incompatible)
open CodexBAvocetasUnaDeLasDosFranjasEstaVacia (una)
open CodexBAvocetasLaMismaEscalaParaTodaLaRacha (Aislada falla elige misma)
open CodexBAvocetasUnTramoSinParejaParaElCero (Hueco impide retrocede tramo)
open CodexBAvocetasUnHuecoDeLargoExponencial (ancho digitos)
open CodexBAvocetasUnaAlturaDeSemillas (Racha)
open CodexBAvocetasElegirLaFaseEnCadaAltura (Preparada prepara)
open CodexBAvocetasLaFirmaDelSufijo (Firma)
open CodexBAvocetasReflejo (uno)
open CodexBAvocetasPesoReflejado (sigue)
open CodexBAvocetasLosUnosDetrasDelHueco (semilla)
open CodexBAvocetasElCosteDeLasDosEscalas (precio hueco)
open CodexBAvocetasElPolinomioFrenteAlExponencial (constante sexto potencia alto polinomio temprano)

theorem posterior (g : Racha H W (3^W-1) L) (b : 1≤d)
    (h : constante H*d^6*2^(d+t)≤6^d) : Hueco d L (d+t) := by
  have u : 2^(d+t)≤2^(3*d) := by
    have c : 0<constante H*d^6 := by unfold constante;positivity
    rw [pow_mul]
    exact ((Nat.le_mul_of_pos_left _ c).trans h).trans (Nat.pow_le_pow_left (by decide) _)
  have v : d+t≤3*d :=
    le_of_not_gt fun r=>u.not_gt (Nat.pow_lt_pow_right (by decide) r)
  apply hueco g
  apply Nat.le_of_mul_le_mul_right _ (show 0<2^d by positivity)
  calc
    _ ≤ constante H*d^6*2^t*2^d := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (polinomio b v H))
    _ = constante H*d^6*2^(d+t) := by rw [pow_add];ring
    _ ≤ 6^d := h
    _ = _ := by rw [←mul_pow];rfl

theorem total (g : Racha H W (3^W-1) L) (b : 4*H+116≤d)
    (h : constante H*d^6*2^q≤6^d) : Hueco d L q := by
  rcases le_total q d with u|u
  · exact retrocede (temprano g b) u
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le u
  exact posterior g (by omega) h

theorem exige (g : Racha H W (3^W-1) L) (b : 4*H+116≤d)
    (r : tablero 0 1 L d q=true) :
    d<q ∧ 6^d<2^58*3^H*d^6*2^q := by
  exact ⟨lt_of_not_ge fun u=>impide (retrocede (temprano g b) u) r,
    lt_of_not_ge fun v=>impide (total g b v) r⟩

theorem uniforme (L : ℕ) : ∃ H, ∀ d q, 4*H+116≤d →
    (2^58*3^H*d^6*2^q≤6^d → Hueco d L q) ∧
    (tablero 0 1 L d q=true → d<q ∧ 6^d<2^58*3^H*d^6*2^q) := by
  obtain ⟨W,H,c⟩ := prepara L
  have g := c.inicia H le_rfl
  exact ⟨H,fun _ _ v=>⟨total g v,exige g v⟩⟩

end CodexBAvocetasElPlazoQueNecesitaElAmarre
#print axioms CodexBAvocetasElPlazoQueNecesitaElAmarre.posterior
#print axioms CodexBAvocetasElPlazoQueNecesitaElAmarre.total
#print axioms CodexBAvocetasElPlazoQueNecesitaElAmarre.exige
#print axioms CodexBAvocetasElPlazoQueNecesitaElAmarre.uniforme
