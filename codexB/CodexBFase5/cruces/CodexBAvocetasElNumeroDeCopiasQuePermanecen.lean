import CodexBAvocetasLaVentanaDeLasCopias

/- Codex B · R1217 · Avocetas. Una pregunta de peso w de la lista tiene a lo sumo el máximo de uno y la parte entera de w/2 copias. -/
namespace CodexBAvocetasElNumeroDeCopiasQuePermanecen
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite partes impar)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste pesado fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista primera_impar testigo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElMayorSaltoEnCadaPeso (avanza salto cargo tramo antes)
open CodexBAvocetasDoceCargosConsecutivos (bloque suma doce)
open CodexBAvocetasUnaUnidadPorPasoImpar (total)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad minimo maximo cero)
open CodexBAvocetasElAhorroDelPrimerImpar (bajo ahorro mas_de_medio afina)
open CodexBAvocetasLaVentanaDeLasCopias (centro valor indice cerca menor corta dificil)

def copias (d w y : ℕ) :=
  (range (2^d)).filter (fun i=>peso d i=w ∧ iterar d i=y)

theorem lee (d w y i : ℕ) : i∈copias d w y ↔ Firma d i w y := by
  rw [copias,mem_filter,mem_range]
  exact ⟨fun h=>⟨h.1,h.2.1,h.2.2⟩,fun f=>⟨f.bajo,f.cuenta,f.valor⟩⟩

theorem existe (h : Dificil d w y) : (copias d w y).Nonempty := by
  obtain ⟨i,f⟩ := h.2.1.1
  exact ⟨i,(lee ..).mpr f⟩

theorem posiciones (h : Dificil d w y) : ∃m, m∈copias d w y ∧
    ∀i∈copias d w y, ∃k<max 1 (w/2), i=m+2*k := by
  have v := existe h
  let m := (copias d w y).min' v
  have s := (copias d w y).min'_mem v
  have f : Firma d m w y := (lee ..).mp s
  have p := primera_impar h.2.1 h.1 f
  refine ⟨m,s,fun i z=>?_⟩
  have r : m≤ i := min'_le _ _ z
  have g := (lee ..).mp z
  have q := primera_impar h.2.1 h.1 g
  have u := dificil h f g
  exact ⟨(i-m)/2,by omega,by omega⟩

theorem cota (h : Dificil d w y) : (copias d w y).card≤max 1 (w/2) := by
  obtain ⟨m,_,z⟩ := posiciones h
  rw [←card_range (max 1 (w/2))]
  apply card_le_card_of_injOn (fun i=>(i-m)/2)
  · intro i v
    obtain ⟨k,p,b⟩ := z i v
    change (i-m)/2∈range (max 1 (w/2))
    exact mem_range.mpr (by omega)
  intro i p j q e
  obtain ⟨k,_,a⟩ := z i p
  obtain ⟨l,_,b⟩ := z j q
  change (i-m)/2=(j-m)/2 at e
  omega

end CodexBAvocetasElNumeroDeCopiasQuePermanecen
#print axioms CodexBAvocetasElNumeroDeCopiasQuePermanecen.lee
#print axioms CodexBAvocetasElNumeroDeCopiasQuePermanecen.existe
#print axioms CodexBAvocetasElNumeroDeCopiasQuePermanecen.posiciones
#print axioms CodexBAvocetasElNumeroDeCopiasQuePermanecen.cota
