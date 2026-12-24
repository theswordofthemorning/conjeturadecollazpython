import CodexBAvocetasElPesoDeUnaFirmaDificil

/- Codex B · R1190 · Avocetas. Las preguntas de una altura y las anteriores se cuentan por firmas distintas. Ninguna se añade en dos alturas. -/
namespace CodexBAvocetasCuantasParejasHayEnLaLista
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma partes impar)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista estreno testigo)
open CodexBAvocetasLaListaExactaDeSalidas (Piso criterio escalon)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLaSumaSegunElPesoBinario (solo indice valor suma)
open CodexBAvocetasElPesoDeUnaFirmaDificil (candidatos factor cota)

def firma (d i : ℕ) := (peso d i,iterar d i)

noncomputable def nuevas (d : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((candidatos d).image (firma d)).filter fun s=>Dificil d s.1 s.2

noncomputable def preguntas (d : ℕ) : Finset (ℕ × ℕ) := (range (d+1)).biUnion nuevas

theorem exacta (d w y : ℕ) : (w,y)∈nuevas d ↔ Dificil d w y := by
  classical
  unfold nuevas
  rw [mem_filter]
  refine ⟨fun l=>l.2,fun h=>⟨?_,h⟩⟩
  obtain ⟨i,f,p,_,b⟩ := testigo h
  rw [←f.cuenta] at b
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr f.bajo,p,b⟩,
    by rw [firma,f.cuenta,f.valor]⟩

theorem una (l : (w,y)∈nuevas d) (u : (w,y)∈nuevas e) : d=e := by
  have a := (exacta ..).mp l
  have b := (exacta ..).mp u
  exact le_antisymm (((estreno ..).mp a.2.1 e).mp b.2.1.1)
    (((estreno ..).mp b.2.1 d).mp a.2.1.1)

theorem cubre (d q : ℕ) :
    Lista d q ↔ ∀s∈preguntas d, Salida s.1 s.2 q := by
  constructor
  · rintro h ⟨w,y⟩ l
    obtain ⟨m,v,u⟩ := mem_biUnion.mp l
    exact h _ (Nat.le_of_lt_succ (mem_range.mp v)) _ _ ((exacta ..).mp u)
  intro g m v w y f
  exact g (w,y) (mem_biUnion.mpr ⟨m,mem_range.mpr (by omega),(exacta ..).mpr f⟩)

theorem cuenta (d : ℕ) :
    (preguntas d).card≤∑j∈range (d+1), (candidatos j).card := by
  apply le_trans card_biUnion_le
  apply sum_le_sum
  intro j _
  classical
  exact (card_filter_le ..).trans card_image_le

end CodexBAvocetasCuantasParejasHayEnLaLista
#print axioms CodexBAvocetasCuantasParejasHayEnLaLista.exacta
#print axioms CodexBAvocetasCuantasParejasHayEnLaLista.una
#print axioms CodexBAvocetasCuantasParejasHayEnLaLista.cubre
#print axioms CodexBAvocetasCuantasParejasHayEnLaLista.cuenta
