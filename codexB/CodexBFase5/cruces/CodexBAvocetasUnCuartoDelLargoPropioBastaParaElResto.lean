import CodexBAvocetasRestarElBloqueTernarioDelOrigen

/- Codex B · R1929 · Avocetas. En una guía y para un primer rival tardío, el resto positivo tras restar el bloque binario es a lo sumo un cuarto del largo propio. El retraso no entra en esta cota. -/
namespace CodexBAvocetasUnCuartoDelLargoPropioBastaParaElResto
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
open CodexBAvocetasElPrimerRivalTardioSeMideAlAcabarElRetraso (finales soporte desfase aumento)
open CodexBAvocetasRestarElBloqueTernarioDelOrigen (crece multiplo pasa empieza)

theorem no_negativo (d n : ℕ) : 0≤coste d n := by unfold coste;positivity

theorem identidad (m : Inicial n d (d+s) x) :
    (x:ℚ)+coste (d+s) x=fase s*((n:ℚ)+coste d n) := by
  have a : inversa (d+s) x=fase s*inversa d n := by
    change factor (d+s) (peso (d+s) x)=factor s (minimo s)*factor d (peso d n)
    rw [mul_comm,←CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos.suma,(tarde m).2]
  rw [←exacto,←exacto,m.1.1,a]
  ring

theorem freno (h : Ras d (3^minimo s*N)) (m : Inicial (3^minimo s*N) d (d+s) x)
    (g : x=u+2^s*N) : 4*u≤d := by
  have e := identidad m
  have r : fase s*((3:ℚ)^minimo s*N)=(2:ℚ)^s*N := by
    rw [fase,factor]
    field_simp
  have z := estricto (firme h)
  have v := mul_le_of_le_one_left (no_negativo d (3^minimo s*N)) (rango s).2
  have p := no_negativo (d+s) x
  have y : (x:ℚ)=(u:ℚ)+(2:ℚ)^s*N := by exact_mod_cast g
  rw [mul_add] at e
  push_cast at e
  have a : 4*(u:ℚ)<1+d := by linarith only [p,e,v,z,y,r]
  have b : 4*u<1+d := by exact_mod_cast a
  omega

theorem resto (h : Ras d (3^minimo s*N)) (m : Inicial (3^minimo s*N) d (d+s) x)
    (t : 0<s) : ∃u,0<u ∧ 4*u≤d ∧ Previa (s+1) u ∧ x=u+2^s*N := by
  obtain ⟨u,v⟩ := Nat.exists_eq_add_of_le (multiplo (esencial h) m t)
  rw [add_comm] at v
  obtain ⟨a,b⟩ := empieza m t v
  exact ⟨u,a,freno h m v,b,v⟩

end CodexBAvocetasUnCuartoDelLargoPropioBastaParaElResto
#print axioms CodexBAvocetasUnCuartoDelLargoPropioBastaParaElResto.no_negativo
#print axioms CodexBAvocetasUnCuartoDelLargoPropioBastaParaElResto.identidad
#print axioms CodexBAvocetasUnCuartoDelLargoPropioBastaParaElResto.freno
#print axioms CodexBAvocetasUnCuartoDelLargoPropioBastaParaElResto.resto
