import CodexBAvocetasElExtremoDeLaDerechaEsUnaFaseRecord

/- Codex B · R1900 · Avocetas. Toda trayectoria de peso mínimo en cada prefijo satisface el umbral de dos novenos. La condición local de orden vale hasta 301993, y sin límite bajo Rhin. -/
namespace CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasDosFraccionesConsecutivas (Par)
open CodexBAvocetasRestarLosDosExtremos (resta_der)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa bit distinta)
open CodexBAvocetasElRitmoDeLasSegundasClases (no_juntas separadas)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase veces positiva)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen (Seguro anterior hasta_aqui completo)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza fijo)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (Extremo)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura Atajo)
open CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa (Record Guia extremo)
open CodexBAvocetasLlevarUnaReunionHastaLaProximaFaseRecord (mayor propaga)
open CodexBAvocetasUnAdelantoDeLaGuiaValeParaTodasSusCopias (al_menos guias)
open CodexBAvocetasElAtajoEquivaleAGanarAntesEnLaGuia (arriba)
open CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj (igualdad)
open CodexBAvocetasLaHipotesisDeRhinParaElCorte (Rhin)
open CodexBAvocetasMedirUnaPerdidaPorElInteriorYPorElUltimoPaso (franja)
open CodexBAvocetasLosDosQuintosDecidenElSegundoDesvio (respuesta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {α β γ θ ω : ℚ}
open CodexBAvocetasElExtremoDeLaDerechaEsUnaFaseRecord (superior separa domina record)

theorem corta (h : Ras d n) (t : i≤d) : Ras i n :=
  fun j a=>h j (a.trans t)

theorem firme (h : Ras d n) : Previa d n := by
  intro i t
  rw [h _ t.le]
  exact piso _

theorem dos (h : Ras (d+2) n) : franja d n := by
  rw [respuesta (firme h)]
  refine Or.inl ⟨corta h (by omega),?_⟩
  by_cases p : iterar d n%2=0
  · have a := (bit (corta h (by omega : d+1≤d+2))).mp p
    have t : iterar (d+1) n%2≠0 := mt (bit h).mp (no_juntas a)
    exact Or.inr (by omega)
  exact Or.inl (by omega)

theorem sin_rhin (p : 1<n) (h : Ras d n) (l : d≤301993) : Seguro n d := by
  rcases le_or_gt d 12 with a|a
  · exact anterior p a
  obtain ⟨r,t⟩ := Nat.exists_eq_add_of_le (by omega : 2≤d)
  rw [add_comm] at t
  subst d
  exact hasta_aqui p (dos h) l

theorem con_rhin (v : Rhin) (p : 1<n) (h : Ras d n) : Seguro n d := by
  rcases le_or_gt d 12 with a|a
  · exact anterior p a
  obtain ⟨r,t⟩ := Nat.exists_eq_add_of_le (by omega : 2≤d)
  rw [add_comm] at t
  subst d
  exact completo v p (dos h)

end CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos
#print axioms CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos.corta
#print axioms CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos.firme
#print axioms CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos.dos
#print axioms CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos.sin_rhin
#print axioms CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos.con_rhin
