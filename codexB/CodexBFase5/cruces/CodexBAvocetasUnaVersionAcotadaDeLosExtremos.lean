import CodexBAvocetasLaPruebaFinitaDeCualquierOrigen

/- Codex B · R1571 · Avocetas. La lista de entrada proporciona su propio lado de prueba y permite buscar los dos extremos sin salir del conjunto finito. -/
namespace CodexBAvocetasUnaVersionAcotadaDeLosExtremos
open Salidas (T iterar sumar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria cuenta)
open CodexBAvocetasDosExtremosDeUnaListaQueSeRepite (Anclas Fila exige)
open CodexBAvocetasReconocerUnaListaEntreDosExtremos (Cabe Cuadro Ensayo cierra completa lee)
open CodexBAvocetasElPeriodoDelEnsayoParaTodaLaLista (grande misma repite_aqui)
open CodexBAvocetasUnaSolaCopiaPermiteDecidirLaRepeticion (Repite Ventana decide_fila)
open CodexBAvocetasLaPruebaFinitaDeCualquierOrigen (cualquier_origen)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {P : Finset ℕ} {I J : Finset (ℕ × ℕ)}

def lado (I : Finset (ℕ × ℕ)) := max 1 (I.sup fun t=>max t.1 t.2)

theorem cabe (I : Finset (ℕ × ℕ)) : Cabe (lado I) I := by
  intro t a
  apply max_le_iff.mp
  exact le_trans (le_sup (f:=fun v : ℕ × ℕ=>max v.1 v.2) a) (le_max_right ..)

theorem positivo (I : Finset (ℕ × ℕ)) : 0<lado I := by
  unfold lado
  exact Nat.zero_lt_one.trans_le (le_max_left ..)

def Busca (n : ℕ) (I : Finset (ℕ × ℕ)) :=
  (∃t∈I,t.2=0) ∧ ((∃t∈I,t.1=0) ∨ (3∣n ∧ ∃t∈I,t.1=1))

theorem busca : Busca n I ↔ Anclas n I := by
  have a : (∃t∈I,t.2=0) ↔ (∃D,(D,0)∈I) := by
    constructor
    · rintro ⟨⟨D,k⟩,u,v⟩
      change k=0 at v
      exact ⟨D,v ▸ u⟩
    rintro ⟨D,u⟩
    exact ⟨(D,0),u,rfl⟩
  have b (d : ℕ) : (∃t∈I,t.1=d) ↔ (∃k,(d,k)∈I) := by
    constructor
    · rintro ⟨⟨i,k⟩,u,v⟩
      change i=d at v
      exact ⟨k,v ▸ u⟩
    rintro ⟨k,u⟩
    exact ⟨(d,k),u,rfl⟩
  rw [Busca,a,b,b,Anclas]

end CodexBAvocetasUnaVersionAcotadaDeLosExtremos
#print axioms CodexBAvocetasUnaVersionAcotadaDeLosExtremos.cabe
#print axioms CodexBAvocetasUnaVersionAcotadaDeLosExtremos.positivo
#print axioms CodexBAvocetasUnaVersionAcotadaDeLosExtremos.busca
