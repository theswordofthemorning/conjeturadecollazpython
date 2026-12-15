/- Deducir el calendario y el reloj forzado desde una sola fila. -/
import OtrasTardias
import TodosLosIndices
namespace RamaImpar.Tardia
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
attribute [local irreducible] iterar peso T

theorem desdeUnica {n h m : Nat} (o : 9*m=8*n+7)
    (b : unica h m (h+5) 0 (peso h n+3) (3*iterar h n+2)=true) (i : Nat) :
    UnicoD (n+9*2^h*i) h := by
  intro z j v
  rw [(alzarNueve _ _ _).1,(alzarNueve _ _ _).2,
      show 3*(iterar h n+3^(peso h n+2)*i)+2=3*iterar h n+2+3^(peso h n+3)*i by
        rw [show peso h n+3=peso h n+2+1 by omega,Nat.pow_succ' (m:=3) (n:=peso h n+2),
            Nat.mul_assoc 3 (3^(peso h n+2)),Nat.mul_add]
        omega] at v
  obtain ⟨eq,a⟩ := leerTardia b v
  rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm (2^h) (2^3) i] at eq
  rw [Nat.mul_assoc 9 (2^h)]
  omega

theorem baseCuatro {f : Inicio} (l : f ∈ inicios) :
    0<f.n ∧ HayDos f.n f.h ∧ ¬Uniforme f.n f.h ∧
    ∀ t a, 2^a∣iterar f.h (f.n+9*2^f.h*t)+1 →
      UnicoD (f.n+9*2^f.h*t) (f.h+a) := by
  have d := List.all_eq_true.mp cuatro _ l
  simp only [revisa,Bool.and_eq_true,decide_eq_true_eq] at d
  obtain ⟨⟨⟨p,mp,ml,_,o,x,y,u,c,v,w,g,r,_⟩,e⟩,b⟩ := d
  have t : HayDos f.n f.h := by
    refine ⟨_,x,⟨_,0,y,u,?_⟩,⟨_,f.h+3,mp,ml,?_,?_,?_⟩⟩
    · unfold Alcanza
      simp only [peso,iterar,Nat.add_sub_cancel,Nat.sub_zero,Nat.pow_zero,Nat.one_mul]
      exact ⟨trivial,by omega,c⟩
    · omega
    · exact Nat.le_of_eq w
    · rw [w,Nat.sub_self,Nat.pow_zero,Nat.mul_one,Nat.pow_add]
      omega
  refine ⟨p,t,?_,fun i a z => unicoRacha g r (desdeUnica o b) z⟩
  rw [decideArbol p t g r]
  exact soloIdentidad (by omega) e

theorem cuandoPI {n h q : Nat} (p : 0<n) (u : UnicoD n h) (x : iterar h n=4*q+2)
    (l : 9*2^(h+1)<3^(peso h n+2)) (no : ¬Directa n (h+1))
    {m j : Nat} (mp : 0<m) (b : m<n)
    (g : Alcanza (h+2) (peso (h+2) n+2) (iterar (h+2) n) m j) :
    9*m=8*n+7 ∧ j=h+2+3 := by
  have v := parImpar _ _ x
  rw [sumaPesos,Salidas.sumar,v.1,v.2,show peso h n+1+2=peso h n+2+1 by omega] at g
  have y : 9*2^(h+1+1)<3^(peso h n+2+1) := by
    rw [Nat.pow_succ 2 (h+1),Nat.pow_succ 3 (peso h n+2)]
    omega
  obtain ⟨i,_,c⟩ := dosEntradas g y (by omega : 2*(3*q+2)=3*(2*q+1)+1)
  rcases c with c|c
  · apply False.elim
    apply no
    rw [directaListo p,(ultimo h _).1,(ultimo h _).2,x,T,if_pos (by omega),
        show (4*q+2)/2=2*q+1 by omega,show (4*q+2)%2=0 by omega,Nat.add_zero]
    exact ⟨m,i,mp,b,c⟩
  have e : 9*2^(h+1)<3^(peso h n+2+1) := by rw [Nat.pow_succ]; omega
  obtain ⟨k,_,r⟩ := soloPar c e (by omega)
  rw [show 2*(2*(3*q+2))=3*iterar h n+2 by omega] at r
  have := u _ _ r
  omega

theorem cuestaSalida {f : Inicio} (l : f ∈ inicios) {t a : Nat}
    (r : 2^a∣iterar f.h (f.n+9*2^f.h*t)+1) (b : ¬(f.h=23 ∧ a=0)) :
    9*2^(f.h+a+1)<3^(peso (f.h+a) (f.n+9*2^f.h*t)+2) := by
  have v := List.all_eq_true.mp cuatro _ l
  simp only [revisa,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,e,u⟩,_⟩,_⟩ := v
  rw [sumaPesos,pesoUnos r,(alzarNueve _ _ _).2]
  cases a with
  | zero => simp only [Nat.add_zero]; omega
  | succ a =>
    rw [show f.h+a.succ+1=f.h+2+a by omega,show peso f.h f.n+a.succ+2=peso f.h f.n+3+a by omega,
        Nat.pow_add 2 (f.h+2),Nat.pow_add 3 (peso f.h f.n+3),←Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right e (Nat.two_pow_pos _))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

#print axioms baseCuatro
#print axioms cuandoPI
#print axioms cuestaSalida
end RamaImpar.Tardia
