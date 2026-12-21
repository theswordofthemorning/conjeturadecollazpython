import UltimaAltura
import AvisoPrevio

/- Margen de precio hasta 448 y certificados de las familias que
   dejan atrás los primeros inicios. -/
namespace PrimerGlobal
open Salidas Reinicios CimaCiclo UltimaAltura
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2048

def prueba (i : Nat) : Bool :=
  let v:=4961*i/7863
  decide (2^i<3^(v+1) ∧ (0<i → 3^v*(128724+i)<2^i*128724))

theorem filas : (List.range 449).all prueba = true := by decide +kernel

theorem ancho : margen 448 128724 := by
  intro i hi p f
  have t:=List.all_eq_true.mp filas i (List.mem_range.mpr (by omega))
  simp only [prueba,decide_eq_true_eq] at t
  have q : p≤4961*i/7863 := by
    apply Nat.le_of_not_gt
    intro k
    exact Nat.not_le_of_lt (Nat.lt_trans f t.1)
      (Nat.pow_le_pow_right (by decide : 0<3) k)
  have s : 0<i := by
    by_cases e : i=0
    · have :=Nat.one_le_pow p 3 (by decide)
      rw [e,Nat.pow_zero] at f
      omega
    omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0<3) q)) (t.2 s)

def cita (x j y d : Nat) :=
  AvisoPrevio.vale (j,d,x,y,1,3^(peso j x-peso d y))

theorem clase {x j y d : Nat} (a : cita x j y d=true) (q : Nat) :
    visita (x+2^j*q) j := by
  unfold cita at a
  obtain ⟨p,k,m⟩:=AvisoPrevio.familia a q
  rw [Nat.mul_one] at k m
  exact ⟨_,d,p,k,m.symm⟩

theorem primero (q : Nat) :
    visita (217740015+2^378*q) 378 :=
  clase (y:=197832815) (d:=26) (by decide +kernel) q

theorem uno (q : Nat) :
    visita (1200991791+2^397*q) 397 :=
  clase (y:=945984843) (d:=2) (by decide +kernel) q

theorem tres (q : Nat) :
    visita (2788008987+2^442*q) 442 :=
  clase (y:=2141780175) (d:=1) (by decide +kernel) q

theorem prolonga {x j : Nat} (h : visita x j) (d : Nat) :
    visita x (j+d) := by
  obtain ⟨y,t,p,q,e⟩:=h
  exact ⟨y,t+d,p,q,by rw [sumar,e,sumar j]⟩

theorem separa (q : Nat) : (∃ t,q=2*t) ∨ ∃ t,q=1+2*t := by
  rcases Nat.mod_two_eq_zero_or_one q with h|h
  · exact Or.inl ⟨q/2,by omega⟩
  exact Or.inr ⟨q/2,by omega⟩

theorem dos (q : Nat) : visita (1827397567+2^431*q) 433 := by
  rcases separa q with ⟨r,rfl⟩|⟨r,rfl⟩
  · rw [←Nat.mul_assoc,←Nat.pow_succ]
    rcases separa r with ⟨t,rfl⟩|⟨t,rfl⟩
    · rw [←Nat.mul_assoc,←Nat.pow_succ]
      exact clase (y:=1478929456) (d:=0) (by decide +kernel) t
    rw [Nat.mul_add, Nat.mul_one,←Nat.add_assoc,←Nat.mul_assoc,←Nat.pow_succ]
    exact clase (y:=1729213167+2^23*3^258) (d:=24) (by decide +kernel) t
  rw [Nat.mul_add, Nat.mul_one,←Nat.add_assoc,←Nat.mul_assoc,←Nat.pow_succ]
  exact prolonga (clase (x:=1827397567+2^431) (j:=432)
      (y:=iterar 432 (1827397567+2^431)) (d:=0) (by decide +kernel) r) 1

#print axioms filas
#print axioms ancho
#print axioms primero
#print axioms uno
#print axioms dos
#print axioms tres
end PrimerGlobal
