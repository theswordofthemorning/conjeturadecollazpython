import CodexBAvocetasDecidirLaListaPorCuatroBits

/- Codex B · R867 · Avocetas. La lista impar iguala las posiciones 3 y 7, la par iguala 2 y 6. Una sola columna de paso dos recupera los otros dos pares de extremos. -/
namespace CodexBAvocetasDeLasListasALosDosExtremos
open CodexBAvocetasDiferencias (Fila nula_iff)
variable {a b i j k v z D x w d y : ℕ} {f g : Fila}

open CodexBAvocetasBorrarLasParejasDeIndices (lee Pareja junta extremos)
open Salidas (T iterar)
open Reinicios (peso alzar)

open CodexBAvocetasCuatroListasParaTresNiveles
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {l : List Orden}

open CodexBAvocetasDecidirLaListaPorCuatroBits (elige)

def Anula (D z : ℕ) (g : Fila) :=
  ∀ t : Orden, Cabe D z t → lee g (fila t.2.2 (salto t))=false

theorem suma (h : Anula D z g) (u : Util D z l) : lee g (claves l)=false := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [claves,List.flatMap_cons,junta,h t (u _ (by simp)),Bool.false_xor]
    exact ih (fun q b=>u _ (by simp [b]))

theorem tres (h : Anula D z g) (p : D%2=1) (u : z%2=1) : g 3=g 7 :=
  extremos cancela.1 (suma h ((elige p z).1 u))

theorem dos (h : Anula D z g) (p : D%2=1) (u : z%2=0) : g 2=g 6 := by
  rcases (elige p z).2 u with l|l|l
  · exact extremos cancela.2.1 (suma h l)
  · exact extremos cancela.2.2.1 (suma h l)
  exact extremos cancela.2.2.2 (suma h l)

theorem otro (h : Anula D z g) (b : i<2) (e : g (2+i)=g (6+i)) : g i=g (4+i) := by
  have v : Cabe D z (1,0,i) := by
    unfold Cabe salto
    dsimp only
    have q := CodexBAvocetasDosRazones.pocos 1 (D*i+z)
    norm_num
    omega
  have t : lee g (fila i 2)=false := h _ v
  have m : Pareja (fila i 2++[2+i,6+i]) i (4+i) := by
    interval_cases i <;> decide +kernel
  apply extremos m
  rw [junta,t,lee,lee,lee,e]
  simp

theorem extremos_de_cuatro (h : Anula D z g) (p : D%2=1) (a : j<4) (b : z%2=j%2) :
    g j=g (4+j) := by
  interval_cases j
  · exact otro h (by decide) (dos h p b)
  · exact otro h (by decide) (tres h p b)
  · exact dos h p b
  exact tres h p b

end CodexBAvocetasDeLasListasALosDosExtremos
#print axioms CodexBAvocetasDeLasListasALosDosExtremos.suma
#print axioms CodexBAvocetasDeLasListasALosDosExtremos.tres
#print axioms CodexBAvocetasDeLasListasALosDosExtremos.dos
#print axioms CodexBAvocetasDeLasListasALosDosExtremos.otro
#print axioms CodexBAvocetasDeLasListasALosDosExtremos.extremos_de_cuatro
