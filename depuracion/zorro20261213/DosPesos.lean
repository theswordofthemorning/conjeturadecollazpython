/- Dos tramos sucesivos de una palabra de paridades. El coste
   puede depender de los dos pesos, sin hipótesis de probabilidad. -/
import PesoDelPico
namespace DosPesos
open Salidas PalabrasExcursion TiempoTecho SumaParidades SumaBinomial
variable {h M Y i k x : Nat}

theorem cruzar (f : Nat → Nat → Nat) (a b : Nat) :
    suma (fun i => suma (f i) b) a=suma (fun j => suma (fun i => f i j) a) b := by
  induction a with
  | zero =>
    simp only [suma,constante,Nat.mul_zero]
  | succ a ih =>
    rw [suma,ih]
    have t (j : Nat) : suma (fun i => f i j) (a+1)=suma (fun i => f i j) a+f a j := rfl
    simp only [t,adicion]

theorem partir (f : Nat → Nat) (a b : Nat) :
    suma f (a*b)=suma (fun i => suma (fun j => f (i+a*j)) b) a := by
  rw [cruzar (fun i j => f (i+a*j))]
  induction b with
  | zero => simp [suma]
  | succ b ih =>
    rw [Nat.mul_succ,CapasPrefijos.partir,ih,suma]
    simp only [Nat.add_comm (a*b)]

def perfil (a b : Nat) (f : Nat → Nat → Nat) (x : Nat) :=
  f (cuenta a x) (cuenta b (iterar a x))

theorem periodoDoble (a b : Nat) (f : Nat → Nat → Nat) :
    suma (perfil a b f) (2^(a+b))=total a (fun i => total b (f i)) := by
  rw [Nat.pow_add,partir,← naturales]
  have g (i : Nat) : suma (fun j => perfil a b f (i+2^a*j)) (2^b)=
      total b (f (cuenta a i)) := by
    have t (j : Nat) := TrasladoSufijo.trasladar i a j
    simp only [perfil,fun j => (t j).1,fun j => (t j).2]
    exact periodo b _ (SufijoDiadico.impar _) _
  simp only [g]

theorem mitad (a b : Nat) (f : Nat → Nat → Nat) :
    suma (perfil a b f) (2^(a+b+1))=2*total a (fun i => total b (f i)) := by
  have g (j : Nat) : perfil a b f (2^(a+b)+j)=perfil a b f j := by
    have t := TrasladoSufijo.trasladar j (a+b) 1
    have v := TrasladoSufijo.previo j (a+b) 1 a (by omega)
    rw [Nat.mul_one,Nat.add_comm] at v
    have e := t.1
    rw [Nat.mul_one,Nat.add_comm j,ContraccionParidades.suma,ContraccionParidades.suma a b j,v] at e
    unfold perfil
    rw [v,Nat.add_left_cancel e]
  rw [Nat.pow_succ,Nat.mul_two,CapasPrefijos.partir]
  simp only [g,periodoDoble,Nat.two_mul]

end DosPesos
#print axioms DosPesos.cruzar
#print axioms DosPesos.partir
#print axioms DosPesos.periodoDoble
#print axioms DosPesos.mitad
