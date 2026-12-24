import CodexBAvocetasLosDosPesosAnteriores

/- Codex B · R1319 · Avocetas. Al pasar el umbral, la suma de los binomiales se acota por tres veces el primero. -/
namespace CodexBAvocetasLaColaDeLosPesosAltos
open Salidas (T iterar)
open Reinicios (peso)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite ancho)
open CodexBAvocetasLasFirmasNuevasQueResisten (Dificil testigo)
open CodexBAvocetasCuantasParejasHayEnLaLista (preguntas nuevas exacta)
open CodexBAvocetasLasListasQueSeCuentan (records pendientes cotas conserva)
open CodexBAvocetasLasDosContribucionesAUnPeso (pesados miembro)
open CodexBAvocetasCuantasPalabrasTienenCadaPeso (binomial)
open CodexBAvocetasElPrecioDeQuitarUnaFecha (proporcion)
open CodexBAvocetasElBinomialSeRecuperaConRecords (aproxima)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasMargenLogaritmicoParaLosRecords (gasto margen potencia vale coste)
open CodexBAvocetasElPrimerPesoQueCompensaLaAltura (umbral central ley suficiente piso techo posible positivo sube)
open CodexBAvocetasElCambioDeUnPisoAlSiguiente (igual uno crece tres varios)
open CodexBAvocetasUnaCotaExponencialParaLosRecords (crecen)
open CodexBAvocetasSinMargenDeAltura (factor alza minimo recorta mismo_piso)
open CodexBAvocetasLosDosPesosAnteriores (ancho_peso primero segundo)

theorem decae (h : umbral d≤w) : 3*d.choose (w+1)≤2*d.choose w := by
  have a := piso d
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos w)
  rw [mul_assoc,Nat.choose_succ_right_eq,mul_comm 3,mul_comm 2,mul_assoc,mul_assoc]
  have b : (d-w)*3≤2*(w+1) := by omega
  exact Nat.mul_le_mul_left _ b

theorem cola (h : umbral d≤w) (n : ℕ) :
    (∑ i∈range n,d.choose (w+i))≤3*d.choose w := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    have b := ih (by omega : umbral d≤w+1)
    have c := decae h
    rw [sum_range_succ',Nat.add_zero]
    have t : (∑i∈range n,d.choose (w+(i+1)))=∑i∈range n,d.choose (w+1+i) :=
      sum_congr rfl fun i _=>congrArg (Nat.choose d) (by omega)
    rw [t]
    omega

def grupo (d w : ℕ) := (pesados d w).image (fun i=>(w,iterar d i))

def altos (d : ℕ) := (range (d+1)).biUnion fun i=>grupo d (umbral d+i)

theorem alguno (f : Firma d i w y) : (w,y)∈grupo d w :=
  mem_image.mpr ⟨i,(miembro ..).mpr ⟨f.bajo,f.cuenta⟩,by rw [f.valor]⟩

theorem grupo_le (d w : ℕ) : (grupo d w).card≤d.choose w :=
  card_image_le.trans (binomial ..).le

theorem altos_le (d : ℕ) : (altos d).card≤3*central d := by
  refine card_biUnion_le.trans ((sum_le_sum ?_).trans (cola (d:=d) le_rfl _))
  intro i _
  exact grupo_le ..

end CodexBAvocetasLaColaDeLosPesosAltos
#print axioms CodexBAvocetasLaColaDeLosPesosAltos.decae
#print axioms CodexBAvocetasLaColaDeLosPesosAltos.cola
#print axioms CodexBAvocetasLaColaDeLosPesosAltos.alguno
#print axioms CodexBAvocetasLaColaDeLosPesosAltos.grupo_le
#print axioms CodexBAvocetasLaColaDeLosPesosAltos.altos_le
