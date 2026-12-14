/- Dos clases binarias con sólo dos sitios finales para las dieciséis ramas. -/
import TransporteOnce

namespace Transporte
open Salidas TresUnos

def baseA := 84932590215291369900279122419081
def baseB := 104798756987843166598191777
def zA := 456566294437931718662829103
def zB := 45017926655119698566575

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

theorem origenA : Tabla baseA 107 54 (zA+1) zA := by decide +kernel
theorem menorA : Tabla (baseA/2) 106 54 (zA+1) zA := by decide +kernel
theorem origenB : Tabla baseB 88 46 zB (zB+1) := by decide +kernel
theorem menorB : Tabla (baseB/2) 87 46 (zB+1) (zB+1) := by decide +kernel

#print axioms origenA
#print axioms menorA
#print axioms origenB
#print axioms menorB

def Perfil (k h a b d : Nat) :=
  iterar (h+1) (fila k)=a ∧ iterar h (fila (k/2))=b ∧
  ∀ j, 1≤j → j≤7 →
    iterar (h+1) (sitio k j)=d ∧ iterar h (sitio (k/2) j)=d

theorem mitad (k h v : Nat) : (k+2^(h+1)*v)/2=k/2+2^h*v := by
  rw [Nat.pow_succ',Nat.mul_assoc]
  omega

theorem perfil {k h p a b d : Nat}
    (hg : Tabla k (h+1) p a d) (hm : Tabla (k/2) h p b d) (v : Nat) :
    Perfil (k+2^(h+1)*v) h (a+3^p*(15*v)) (b+3^p*(15*v)) (d+3^p*(15*v)) := by
  unfold Perfil
  rw [mitad,← cero,← cero (k/2+2^h*v)]
  refine ⟨tabla_entera hg v 0 (by decide),tabla_entera hm v 0 (by decide),?_⟩
  intro j hl hu
  rw [tabla_entera hg v j hu,tabla_entera hm v j hu,if_neg (show j≠0 by omega),
      if_neg (show j≠0 by omega)]
  exact ⟨rfl,rfl⟩

theorem peso_correr (h x v : Nat) : peso h (x+2^h*v)=peso h x := by
  induction h generalizing x v with
  | zero => rfl
  | succ h ih =>
    have he : T (x+2^(h+1)*v)=T x+2^h*(3^(x%2)*v) := by
      have he := trasladar 1 x (2^h*v)
      simp only [iterar,peso,Nat.zero_add,Nat.pow_one] at he
      rw [Nat.pow_succ',Nat.mul_assoc, Nat.mul_left_comm (2^h) (3^(x%2))]
      exact he
    rw [peso, he, ih, peso, Nat.pow_succ',Nat.mul_assoc]
    omega

theorem peso_tabla {k h p a b : Nat} (ht : Tabla k h p a b) (v j : Nat) (hj : j≤7) :
    peso h (sitio (k+2^h*v) j)+2*j=p := by
  rw [correr,Nat.mul_left_comm 15 (2^h),Nat.mul_left_comm (9^j) (2^h),peso_correr]
  exact (ht ⟨j,by omega⟩).2

theorem pasaA (v : Nat) : Pasa (baseA+2^107*v) 106 := by
  intro j hj
  rw [mitad baseA 106,tabla_entera origenA v j hj,tabla_entera menorA v j hj]
  exact ⟨rfl,Nat.add_right_cancel ((peso_tabla origenA v j hj).trans
    (peso_tabla menorA v j hj).symm)⟩

theorem casoA (v : Nat) :
    let z := zA+15*3^54*v
    Perfil (baseA+2^107*v) 106 (z+1) (z+1) z := by
  have hh := perfil origenA menorA v
  dsimp only
  rw [show 3^54*(15*v)=15*3^54*v by omega, Nat.add_right_comm zA 1] at hh
  exact hh

theorem casoB (v : Nat) :
    let z := zB+15*3^46*v
    Perfil (baseB+2^88*v) 87 z (z+1) (z+1) := by
  have hh := perfil origenB menorB v
  dsimp only
  rw [show 3^46*(15*v)=15*3^46*v by omega, Nat.add_right_comm zB 1] at hh
  exact hh

#print axioms pasaA
#print axioms casoA
#print axioms casoB
end Transporte
