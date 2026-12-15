/- Cinco clases con un límite común de 42 para el comienzo de los plazos. -/
import FamiliasExtremas
namespace RamaImpar.Extremos
open Salidas Reinicios
set_option maxHeartbeats 5000000

def termino (r : Nat) : Int :=
  match r with
  | 0 => 27
  | 1 => -17
  | 3 => -33
  | 6 => 15
  | _ => 7

def diferencia (n m : Nat) : Int := 9*(m:Int)-8*(n:Int)

def candidatos := [0,1,3,6,7]

def corresponde (r : Nat) (f : Fila) :=
  decide (f.h+2≤42 ∧ f.n%9=r ∧ diferencia f.n f.m=termino r)

theorem existen : candidatos.all (fun r => filas.any (corresponde r))=true := by
  decide +kernel

def Serie (n m H : Nat) := ∀ i, Forzada (n+9*2^H*i) (m+2^(H+3)*i) H

theorem conserva (n m H i : Nat) :
    (n+9*2^H*i)%9=n%9 ∧ diferencia (n+9*2^H*i) (m+2^(H+3)*i)=diferencia n m := by
  unfold diferencia
  rw [Nat.pow_add,Nat.mul_assoc 9,Nat.mul_right_comm (2^H) (2^3)]
  omega

theorem cincoRestos {r H : Nat} (a : r ∈ candidatos) (b : 42≤H) :
    ∃ n m, Serie n m H ∧ ∀ i, (n+9*2^H*i)%9=r ∧
        diferencia (n+9*2^H*i) (m+2^(H+3)*i)=termino r := by
  obtain ⟨f,l,v⟩ := List.any_eq_true.mp (List.all_eq_true.mp existen r a)
  simp only [corresponde,decide_eq_true_eq] at v
  obtain ⟨t,g⟩ := progresion l (H-(f.h+2))
  rw [show f.h+(H-(f.h+2))+2=H by omega] at g
  refine ⟨N f t,M f t,g,?_⟩
  intro i
  obtain ⟨u,w⟩ := conserva (N f t) (M f t) H i
  obtain ⟨x,y⟩ := conserva f.n f.m f.h t
  exact ⟨u.trans (x.trans v.2.1),w.trans (y.trans v.2.2)⟩

#print axioms existen
#print axioms cincoRestos
end RamaImpar.Extremos
