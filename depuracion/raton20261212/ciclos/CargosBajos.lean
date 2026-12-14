/- Asignar 81 etiquetas, o seis en los periodos largos. Para las entradas
   impares inferiores a 2^130 cada cargo acota por arriba 9·2^71/x. -/
import TramosBajos
namespace Camaleonas
open Salidas

def cupo (n : Nat) := if n<umbralLargo then 81 else 6
def etiqueta (n x y i : Nat) :=
  let d := desacuerdos i x y
  if n<umbralLargo ∨ d≤4 then d else d-75

theorem etiqueta_menor {n x y i : Nat} (hd : desacuerdos n x y≤80) (hi : Bajo n x i) :
    etiqueta n x y i<cupo n := by
  have ht := desacuerdos_suma i (n-i) x y
  rw [Nat.add_sub_of_le (Nat.le_of_lt hi.1)] at ht
  unfold etiqueta cupo
  dsimp only
  split <;> split <;> omega

theorem misma_etiqueta {n x y i j : Nat} (hr : Rotacion n x y)
    (hd : desacuerdos n x y≤80) (hx : x<2^129)
    (hi : Bajo n x i) (hj : Bajo n x j) (hij : i≤j)
    (hs : etiqueta n x y i=etiqueta n x y j) : j<i+195 := by
  apply una_etiqueta hr hd hi hij (Nat.le_of_lt hj.1)
  by_cases hn : n<umbralLargo
  · simpa [etiqueta,hn] using hs.symm
  have hl := extremos_bajos hr hd hx (by omega) hi
  have hu := extremos_bajos hr hd hx (by omega) hj
  have ht := desacuerdos_suma i (j-i) x y
  rw [Nat.add_sub_of_le hij] at ht
  have hp := separar_extremos hr hd hx (by omega) hi hj
  simp only [etiqueta,hn,false_or] at hs
  split at hs <;> split at hs <;> omega

def cargo (x : Nat) : Nat :=
  if x%2=0 ∨ 2^130≤x then 0
  else if 9*2^71≤4*x then 4
  else if 3*2^71≤2*x then 6
  else 9

theorem paga {x : Nat} (hm : 2^71≤x) (ho : x%2=1) (hb : x<2^130) :
    9*2^71 ≤ cargo x*x := by
  unfold cargo
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem cargo_nulo {x : Nat} (hx : 2^130≤x) : cargo x=0 := by simp [cargo,hx]

theorem cotas_cargo (x : Nat) :
    cargo x ≤ 9 ∧ (0<cargo x → x%2=1) ∧ (3*2^71≤2*x → cargo x≤6) ∧
    (9*2^71≤4*x → cargo x≤4) := by
  unfold cargo
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem tres_cargos {x : Nat} (hm : 2^71≤x) :
    cargo x + cargo (T x) + cargo (T (T x)) ≤ 19 := by
  have h := cotas_cargo x
  have g := cotas_cargo (T x)
  have f := cotas_cargo (T (T x))
  have he (z : Nat) (ho : z%2=1) : 2*T z=3*z+1 := by unfold T; split <;> omega
  by_cases h1 : 0<cargo x
  · have ha := he x (h.2.1 h1)
    by_cases h2 : 0<cargo (T x)
    · have hb := he (T x) (g.2.1 h2)
      have hx := g.2.2.1 (by omega)
      have hy := f.2.2.2 (by omega)
      omega
    omega
  omega

#print axioms etiqueta_menor
#print axioms misma_etiqueta
#print axioms paga
#print axioms tres_cargos
end Camaleonas
