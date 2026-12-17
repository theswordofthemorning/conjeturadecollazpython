/- Condiciones enteras para contar todas las primeras caídas
   tardías con un pico de altura al menos Y. -/
import DosPesos
namespace CotaPicoPotencia
open Salidas PalabrasExcursion DosParesFinales DemoraDiadica DosPesos
open TiempoTecho SumaParidades SumaBinomial
variable {x h i M Y k : Nat}

def cargo (M Y h i r s : Nat) :=
  if 2^h<2*3^(r+s) ∧ 3^(r+s)<4*2^h ∧ 2^i*Y<3^r*(2*M) then 1 else 0

def fila (M Y h i : Nat) :=
  2*total i (fun r => total (h-i) (cargo M Y h i r))

def limite (M Y h : Nat) := suma (fila M Y h) (h+1)

def coste (M Y h x i : Nat) := perfil i (h-i) (cargo M Y h i) x

def Alto (M Y h x : Nat) :=
  2*h<x ∧ x≤M ∧ (Primera x (h+1) ∨ Primera x (h+2)) ∧
  ∃ i, i≤h ∧ Y≤iterar i x

theorem aporta (g : 2^h≤M) (p : Alto M Y h x) : 1≤suma (coste M Y h x) (h+1) := by
  obtain ⟨u,b,t,i,v,r⟩ := p
  have a : Tarda h x := by
    intro j w
    rcases t with e|e <;> exact e.2 j (by omega)
  have m := (PesoDelPico.franja a u).2
  have n : 3^(cuenta h x)<4*2^h := by
    rcases t with e|e <;> exact PesoDelPico.total e (by omega) (by omega)
  have y := PesoDelPico.separar b g v r
  have d := ContraccionParidades.suma i (h-i) x
  rw [Nat.add_sub_of_le v] at d
  rw [d] at m n
  refine Nat.le_trans ?_ (termino (coste M Y h x) (Nat.lt_succ_of_le v))
  unfold coste perfil cargo
  rw [if_pos ⟨m,n,y⟩]
  exact Nat.le_refl _

theorem todos (v : i≤h) : suma (fun x => coste M Y h x i) (2^(h+1))=fila M Y h i := by
  have s := mitad i (h-i) (cargo M Y h i)
  rw [Nat.add_sub_of_le v] at s
  exact s

theorem cota (g : 2^h≤M) (u : M<2^(h+1)) (p : Muchos k (Alto M Y h)) :
    k≤limite M Y h := by
  obtain ⟨f,a,b⟩ := p
  have e := inferior (fun i => suma (coste M Y h (f i)) (h+1)) 1
    (fun i v => aporta g (a i v))
  rw [Nat.mul_one] at e
  have t := inyectiva (fun x => suma (coste M Y h x) (h+1)) (g:=f) (l:=k) (n:=2^(h+1))
    (fun i v => Nat.lt_of_le_of_lt (a i v).2.1 u)
    (fun i j v t eq => by have := b i j (by omega) t eq; omega)
  refine Nat.le_trans (Nat.le_trans e t) ?_
  rw [cruzar]
  exact comparar (fun i v => Nat.le_of_eq (todos (by omega)))

end CotaPicoPotencia
#print axioms CotaPicoPotencia.aporta
#print axioms CotaPicoPotencia.todos
#print axioms CotaPicoPotencia.cota
