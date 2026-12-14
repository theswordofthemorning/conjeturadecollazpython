/- Cada tiempo de la media vuelta representa dos fases. Si alguna
   es baja, ambas caben en 195 bits. Agrupamos por el número acumulado
   de desacuerdos, plegando los extremos cuando la longitud lo exige. -/
import FasesOpuestas
import Pliegue
namespace Camaleonas
open Salidas

def pliegue (l : ℕ) : ℕ :=
  if l<418431909043184456 then 0 else if l<630118245525664765 then 74
  else if l<3992395809636468899 then 75 else 79

def marcaMedia (l x y i : ℕ) :=
  let d := desacuerdos i x y
  if d≤80-pliegue l then d else d-pliegue l

def bajoPar (l x y i : ℕ) := i<l ∧ (iterar i x<2^130 ∨ iterar i y<2^130)

structure MediaCorta (l x y : ℕ) : Prop extends Opuestas l x y where
  largo : l<2^66
  piso : ∀ i, 2^71≤ iterar i x
  inicio : x<2^130
  pocos : desacuerdos l x y≤81

variable {l x y i j s : ℕ}

set_option maxRecDepth 4096 in
theorem plazos_pliegue (l : ℕ) (hp : pliegue l≠0) :
    74≤pliegue l ∧ pliegue l≤79 ∧
    plazoD 195 (pliegue l)+plazoD 195 40<l ∧
    plazoD 195 (pliegue l)+2*plazoD 195 (80-pliegue l)<l := by
  have h (p n : ℕ) (hn : n≤l) (ht : 74≤p ∧ p≤79 ∧
      plazoD 195 p+plazoD 195 40<n ∧ plazoD 195 p+2*plazoD 195 (80-p)<n) :
      74≤p ∧ p≤79 ∧ plazoD 195 p+plazoD 195 40<l ∧
      plazoD 195 p+2*plazoD 195 (80-p)<l := by omega
  unfold pliegue at hp ⊢
  split
  · split at hp <;> omega
  split
  · exact h _ 418431909043184456 (by omega) (by decide +kernel)
  split
  · exact h _ 630118245525664765 (by omega) (by decide +kernel)
  exact h _ 3992395809636468899 (by omega) (by decide +kernel)

theorem MediaCorta.origen (h : MediaCorta l x y) : bajoPar l x y 0 := by
  have := h.rot.longitud
  exact ⟨by omega,Or.inl h.inicio⟩

theorem MediaCorta.tramo (h : MediaCorta l x y) (hi : bajoPar l x y i)
    (hij : i≤j) (hj : j≤l) (hs : desacuerdos j x y≤desacuerdos i x y+s) :
    j-i<plazoD 195 s := by
  obtain ⟨hu,hv⟩ := razones_opuestas h.toOpuestas h.piso h.largo h.pocos i (by omega)
  have he := desacuerdos_suma i (j-i) x y
  rw [Nat.add_sub_of_le hij] at he
  have hb := hi.2
  exact plazo_desacuerdos (x:=iterar i x) (y:=iterar i y) (by omega) (by omega) (by omega)
    (by rw [←sumar,←sumar,Nat.add_sub_of_le hij]; exact (girar_par h.rot j (by omega)).1.distinta)

theorem MediaCorta.agrupar (h : MediaCorta l x y) :
    Pliegue l x y 195 81 (pliegue l) (bajoPar l x y) := by
  refine ⟨h.origen,fun hi => hi.1,h.pocos,?_,fun hi hij hj hs => h.tramo hi hij hj hs⟩
  intro hp
  have ht := plazos_pliegue l hp
  exact ⟨by omega,by omega,ht.2.2⟩

theorem MediaCorta.extremos (h : MediaCorta l x y) (hi : bajoPar l x y i)
    (hp : pliegue l≠0) : desacuerdos i x y≤80-pliegue l ∨ pliegue l<desacuerdos i x y :=
  h.agrupar.extremos hi hp

theorem MediaCorta.etiqueta (h : MediaCorta l x y) (hi : bajoPar l x y i) :
    marcaMedia l x y i < 82-pliegue l :=
  h.agrupar.etiqueta hi

theorem MediaCorta.igual (h : MediaCorta l x y) (hi : bajoPar l x y i)
    (hj : bajoPar l x y j) (hij : i≤j) (he : marcaMedia l x y i=marcaMedia l x y j) :
    j < i+195 :=
  h.agrupar.igual hi hj hij he

#print axioms plazos_pliegue
#print axioms MediaCorta.tramo
#print axioms MediaCorta.etiqueta
#print axioms MediaCorta.igual
end Camaleonas
