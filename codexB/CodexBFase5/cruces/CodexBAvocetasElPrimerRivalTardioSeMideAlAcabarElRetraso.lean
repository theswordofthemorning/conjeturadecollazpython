import CodexBAvocetasTreintaYDosMillonesDePasosDelRival

/- Codex B · R1927 · Avocetas. El principio de comparación de sufijos también acota las visitas de un primer rival con reloj más largo. Al terminar la ventaja inicial de pasos, está al menos en el origen multiplicado por el exceso de peso. -/
namespace CodexBAvocetasElPrimerRivalTardioSeMideAlAcabarElRetraso
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasRecortarElIndice (suelo)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste estricto)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite Ras)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (exacto)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase rango positiva)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa)
open CodexBAvocetasSiElRivalLlegaDespuesLaDiferenciaEstaActiva (tarde)
open CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos (corta firme)
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (dobla paridad ultimo tramo valor cero siguiente)
open CodexBAvocetasSiNingunSufijoPesaMasGanaElRelojCompleto (separar Supera)
open CodexBAvocetasSiLosPrefijosNoTriplicanHayUnRivalDePendienteMayor (BajoTres esencial otra)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas sin_cita sin_busca)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}

theorem finales (b : BajoTres d n) (m : Inicial n d k x) (t : i≤d) (l : i<k) :
    tramo k i x≤tramo d i n := by
  by_contra! a
  exact m.2 i l ⟨ultimo k i x,by rw [ultimo,←sumar,Nat.sub_add_cancel l.le,m.1.1],
    Or.inl (otra b t a)⟩

theorem soporte (b : BajoTres d n) (m : Inicial n d k x) (t : i≤d) (l : i≤k) :
    valor d i n≤valor k i x := by
  induction i with
  | zero => rw [cero,cero,m.1.1]
  | succ i ih =>
    have a := ih (by omega) (by omega)
    have v := siguiente (by omega : i<k) x
    have c := siguiente (by omega : i<d) n
    have u := Nat.pow_le_pow_right (by decide : 0<3) (finales b m (by omega : i≤d) (by omega))
    omega

theorem desfase (b : BajoTres d n) (m : Inicial n d (d+s) x) (t : 0<s) :
    peso s x+tramo (d+s) d x=minimo s+peso d n ∧
    tramo (d+s) d x≤peso d n ∧ minimo s≤peso s x := by
  have a := finales b m le_rfl (by omega)
  have v := (tarde m).2
  have r := separar (n:=x) (show d≤d+s by omega)
  rw [show d+s-d=s by omega] at r
  rw [show tramo d d n=peso d n by rw [tramo,ultimo,Nat.sub_self,iterar]] at a
  omega

theorem aumento (b : BajoTres d n) (m : Inicial n d (d+s) x) (t : 0<s) :
    3^(peso s x-minimo s)*dobla n≤dobla (iterar s x) := by
  have a := soporte b m le_rfl (by omega)
  have e : ultimo (d+s) d x=iterar s x := by rw [ultimo,show d+s-d=s by omega]
  have z : ultimo d d n=n := by rw [ultimo,Nat.sub_self,iterar]
  rw [valor,valor,e,z,show tramo d d n=peso d n by rw [tramo,z]] at a
  have r := desfase b m t
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^tramo (d+s) d x)
  rw [←mul_assoc,←pow_add,show tramo (d+s) d x+(peso s x-minimo s)=peso d n by omega]
  exact a

end CodexBAvocetasElPrimerRivalTardioSeMideAlAcabarElRetraso
#print axioms CodexBAvocetasElPrimerRivalTardioSeMideAlAcabarElRetraso.finales
#print axioms CodexBAvocetasElPrimerRivalTardioSeMideAlAcabarElRetraso.soporte
#print axioms CodexBAvocetasElPrimerRivalTardioSeMideAlAcabarElRetraso.desfase
#print axioms CodexBAvocetasElPrimerRivalTardioSeMideAlAcabarElRetraso.aumento
