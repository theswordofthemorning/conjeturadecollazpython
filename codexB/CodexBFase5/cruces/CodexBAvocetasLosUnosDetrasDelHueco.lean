import CodexBAvocetasUnHuecoDeLargoExponencial

/- Codex B · R1142 · Avocetas. La misma semilla de llegada máxima que producía aciertos tempranos después del corte da una lista de distancias con peso casi máximo para crear huecos más largos en el tiempo. -/
namespace CodexBAvocetasLosUnosDetrasDelHueco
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

theorem final (g : Firma H i W (3^W-1)) (h : H≤b) :
    escala b (2^H-i)=3^(W+(b-H)) := by
  have v : i+(2^H-i)=2^H*1 := by rw [Nat.add_sub_of_le g.bajo.le,mul_one]
  have e := (comun v).symm.trans g.cuenta
  have u := (uno v).mp (by
    rw [g.valor,g.cuenta,mul_one,Nat.sub_add_cancel (show 0<3^W by positivity)])
  have t := (sigue u (b-H)).2
  rw [Nat.add_sub_of_le h,e] at t
  unfold escala
  rw [t]

theorem lista (g : Racha H W (3^W-1) L) (h : H≤b) :
    ∃ e, L<e ∧ e≤2^H ∧ ∀j≤L, escala b (e-j)=3^(W+(b-H)) := by
  obtain ⟨i,p,v⟩ := g
  have l := (v L le_rfl).bajo
  refine ⟨2^H-i,by omega,by omega,fun j r=>?_⟩
  rw [Nat.sub_sub]
  exact final (v j r) h

theorem semilla (g : Racha H W (3^W-1) L) (z : 32*(d+t+2)≤2^s)
    (b : H+(s+s)+4≤d) (f : 16*2^(s+s+t)≤3^(W+(d-(s+s)-H))) :
    Hueco d L (d+t) := by
  obtain ⟨e,p,l,v⟩ := lista g (by omega : H≤d-(s+s))
  have h : 16*e≤2^(d-(s+s)) := by
    calc
      _ ≤ 16*2^H := Nat.mul_le_mul_left _ l
      _ = 2^(4+H) := by rw [pow_add];rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  apply tramo (by omega) z p h
  intro j a
  rwa [v j a]

end CodexBAvocetasLosUnosDetrasDelHueco
#print axioms CodexBAvocetasLosUnosDetrasDelHueco.final
#print axioms CodexBAvocetasLosUnosDetrasDelHueco.lista
#print axioms CodexBAvocetasLosUnosDetrasDelHueco.semilla
