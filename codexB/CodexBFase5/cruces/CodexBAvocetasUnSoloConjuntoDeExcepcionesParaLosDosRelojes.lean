import CodexBAvocetasLosPesosGrandesEnUnIntervaloCualquiera

/- Codex B · R1577 · Avocetas. Un corte lineal en los bits de precisión basta para acotar todas las esquinas salvo una proporción explícita de orígenes en intervalos suficientemente largos. -/
namespace CodexBAvocetasUnSoloConjuntoDeExcepcionesParaLosDosRelojes
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElErrorDeLosPrimerosBits (diferencia)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta (riesgos)
open CodexBAvocetasDosSumandosParaLaImagen (pesadas)
open CodexBAvocetasCuantasSalidasPuedeTenerUnPiso (muchas)
open CodexBAvocetasUnCortePosteriorQueSirveSiempre (plazo)
open CodexBAvocetasMenosDeLaMitadEnLaImagenPosterior (cotas)
open CodexBAvocetasUnCorteExplicitoParaCualquierPrecision (corte cota)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasUnaTablaPeriodicaParaTodosLosTiempos (escala minimo alto alcanza)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasElDescensoYLaHoraDelPrimerSocio (cubre eje)
open CodexBAvocetasLaTraslacionQueConservaTodasLasCitasAcotadas (cara)
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria cuenta)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {P : Finset ℕ} {I J : Finset (ℕ × ℕ)}
open CodexBAvocetasElPesoNecesarioParaSeguirArriba (pesados fuera)
open CodexBAvocetasLosPesosGrandesEnUnIntervaloCualquiera (escasos)

noncomputable def malos (B N : ℕ) :=
  range (escala (B+1)) ∪ riesgos (corte (B+2)) N ∪ pesados (corte (B+2)) N

theorem cuantos (t : minimo (B+1)≤N) : 2^B*(malos B N).card≤N := by
  have q := (alcanza (B+1)).trans t
  have a := cota q
  have b := escasos q
  have u : (malos B N).card≤escala (B+1)+(riesgos (corte (B+2)) N).card+
      (pesados (corte (B+2)) N).card := by
    unfold malos
    refine (card_union_le ..).trans ?_
    apply Nat.add_le_add_right
    exact (card_union_le ..).trans (by rw [card_range])
  have v := Nat.mul_le_mul_left (2^B) u
  rw [mul_add,mul_add] at v
  unfold minimo at t
  rw [pow_succ',pow_succ',mul_assoc,mul_assoc] at t a b
  rw [show B+1+1=B+2 by omega] at a b
  omega

theorem buenos (l : n<N) (v : n∉malos B N) :
    escala (B+1)≤n ∧ Termina n (corte (B+2)) ∧ iterar (corte (B+2)) n<n := by
  rw [malos,mem_union,mem_union,mem_range] at v
  have u : escala (B+1)≤n := le_of_not_gt fun a=>v (.inl (.inl a))
  have p : 0<n := (alto _).trans_le u
  have t : 3^(corte (B+2))≤n := by
    rw [escala,seis] at u
    exact (Nat.pow_le_pow_left (by decide : 3≤6) _).trans u
  have a := fuera t l (fun h=>v (.inr h))
  exact ⟨u,cubre p l (fun h=>v (.inl (.inr h))) a,a⟩

end CodexBAvocetasUnSoloConjuntoDeExcepcionesParaLosDosRelojes
#print axioms CodexBAvocetasUnSoloConjuntoDeExcepcionesParaLosDosRelojes.cuantos
#print axioms CodexBAvocetasUnSoloConjuntoDeExcepcionesParaLosDosRelojes.buenos
