import CodexBAvocetasTodoRestoAlcanzaUnRecord

/- Codex B · R1288 · Avocetas. Los récords de peso positivo hasta d son un subconjunto de la lista reducida. Se cuentan firmas distintas y se conserva la cota superior. -/
namespace CodexBAvocetasLasListasQueSeCuentan
open Salidas (T iterar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso elige sube limite)
open CodexBAvocetasTrasladarLaParejaAlta (baja)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil estreno)
open CodexBAvocetasDosAntecesoresDelPisoInferior (Pendiente Reducida)
open CodexBAvocetasLaPrimeraAlturaDeCadaResto (altura origen inicio crece recorta_resto)
open CodexBAvocetasElPrecioDeCadaPesoMenor (cota)
open CodexBAvocetasElMaximoDeLasAlturasTernarias (nivel pico domina umbral alcanza extremos)
open CodexBAvocetasElMaximoEnLaAlturaDelResto (escala)
open CodexBAvocetasElResponsableTambienEsPregunta (Record entra origen_maximo)
open CodexBAvocetasUnMaximoSinEmpates (unidad no_iguales)
open CodexBAvocetasUnFinalCortoParaElMaximo (potencia)
open CodexBAvocetasDeUnaColumnaBinariaATres (preimagen)
open CodexBAvocetasCuantasParejasHayEnLaLista (preguntas nuevas exacta)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasAnadirUnTritoSinCambiarLosAnteriores (levanta muchos)
open CodexBAvocetasCuantoCuestaBorrarUnPrefijoDePesos (techo antes piso minimo)
open CodexBAvocetasTodoRestoAlcanzaUnRecord (extiende barato sin_tope)

noncomputable def pendientes (d : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (preguntas d).filter fun z=>∃m≤d, Pendiente m z.1 z.2

noncomputable def records (d : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (pendientes d).filter fun z=>∃m≤d, Record m z.1 z.2

theorem miembro (d w y : ℕ) :
    (w,y)∈pendientes d ↔ ∃m≤d, Pendiente m w y := by
  classical
  rw [pendientes,mem_filter]
  refine ⟨fun g=>g.2,fun g=>⟨?_,g⟩⟩
  obtain ⟨m,l,t⟩ := g
  exact mem_biUnion.mpr ⟨m,mem_range.mpr (by omega),(exacta ..).mpr t.1⟩

theorem presente (d w y : ℕ) :
    (w,y)∈records d ↔ 0<w ∧ ∃m≤d, Record m w y := by
  classical
  rw [records,mem_filter,miembro]
  constructor
  · rintro ⟨⟨_,_,l⟩,h⟩
    exact ⟨l.1.1,h⟩
  rintro ⟨p,m,l,t⟩
  exact ⟨⟨m,l,entra p t⟩,m,l,t⟩

theorem cotas (d : ℕ) : (records d).card≤(pendientes d).card ∧
    (pendientes d).card≤(preguntas d).card ∧ (preguntas d).card^20≤3^20*2^(19*d) := by
  classical
  refine ⟨?_,?_,CodexBAvocetasDiecinueveVeinteavos.cota_total d⟩
  · unfold records
    exact card_filter_le ..
  unfold pendientes
  exact card_filter_le ..

theorem conserva (v : d≤e) : records d⊆records e := by
  rintro ⟨w,y⟩ a
  obtain ⟨p,m,l,g⟩ := (presente ..).mp a
  exact (presente ..).mpr ⟨p,m,l.trans v,g⟩

end CodexBAvocetasLasListasQueSeCuentan
#print axioms CodexBAvocetasLasListasQueSeCuentan.miembro
#print axioms CodexBAvocetasLasListasQueSeCuentan.presente
#print axioms CodexBAvocetasLasListasQueSeCuentan.cotas
#print axioms CodexBAvocetasLasListasQueSeCuentan.conserva
