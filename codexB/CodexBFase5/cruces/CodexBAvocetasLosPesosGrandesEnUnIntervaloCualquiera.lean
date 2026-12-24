import CodexBAvocetasElPesoNecesarioParaSeguirArriba

/- Codex B · R1576 · Avocetas. Al extender la cuenta de pesos altos a bloques binarios completos basta un margen explícito para el último bloque. -/
namespace CodexBAvocetasLosPesosGrandesEnUnIntervaloCualquiera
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

theorem incluye (l : N≤M*2^H) :
    pesados H N⊆((pesadas H) ×ˢ (range M)).image (fun t=>t.1+2^H*t.2) := by
  intro n a
  obtain ⟨g,q⟩ := mem_filter.mp a
  have p := Nat.mod_lt n (by positivity : 0<2^H)
  have u := (Nat.div_lt_iff_lt_mul (by positivity : 0<2^H)).mpr ((mem_range.mp g).trans_le l)
  have e := (alzar H (n%2^H) (n/2^H)).2
  rw [Nat.mod_add_div] at e
  rw [e] at q
  have h : n%2^H∈pesadas H := mem_filter.mpr ⟨mem_range.mpr p,q⟩
  exact mem_image.mpr ⟨(n%2^H,n/2^H),mem_product.mpr ⟨h,mem_range.mpr u⟩,Nat.mod_add_div ..⟩

theorem bloques (l : N≤M*2^H) : (pesados H N).card≤(pesadas H).card*M := by
  refine ((card_le_card (incluye l)).trans card_image_le).trans ?_
  rw [card_product,card_range]

theorem piso (B : ℕ) : 2^(B+1)*(pesadas (corte B)).card≤2^(corte B) := by
  have h : B+1≤2*B+11+8 := by omega
  have u := (Nat.pow_le_pow_right (by decide : 0<2) h).trans
    (Nat.pow_le_pow_left (by decide : 2≤3) _)
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ u).trans
    (CodexBAvocetasUnFactorTresCadaSesentaYCuatro.paso (by decide) (by decide : 3*50^64≤51^64) (muchas _))

theorem escasos (t : 2^(corte B)≤N) : 2^B*(pesados (corte B) N).card≤N := by
  obtain ⟨a,b⟩ := cotas t rfl
  let M := N/2^(corte B)
  calc
    _ ≤ 2^B*((pesadas (corte B)).card*(2*M)) := Nat.mul_le_mul_left _ (bloques b.le)
    _ = 2^(B+1)*(pesadas (corte B)).card*M := by rw [pow_succ];ring
    _ ≤ _ := (Nat.mul_le_mul_right M (piso B)).trans (by rw [mul_comm];exact a)

end CodexBAvocetasLosPesosGrandesEnUnIntervaloCualquiera
#print axioms CodexBAvocetasLosPesosGrandesEnUnIntervaloCualquiera.incluye
#print axioms CodexBAvocetasLosPesosGrandesEnUnIntervaloCualquiera.bloques
#print axioms CodexBAvocetasLosPesosGrandesEnUnIntervaloCualquiera.piso
#print axioms CodexBAvocetasLosPesosGrandesEnUnIntervaloCualquiera.escasos
