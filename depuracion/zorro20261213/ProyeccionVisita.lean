/- Proyectar desde la hoja hacia el visitante. El exponente ternario
   paga la longitud de los dos recorridos, incluso las ramas gratuitas. -/
import ParteImparVisita
import TerminalesHuella
namespace ProyeccionVisita
open Salidas VecinasPrefijo TerminalesHuella ParteImparVisita

variable {p q a A b B t U k n j : Nat}

theorem color (h : Bin a A) (f : ∃ F, FinImpar A F ∧ F%4=1) :
    ∃ F, FinImpar a F ∧ F%4=1 := by
  obtain ⟨r,u,v,o,h,g⟩ := h
  obtain ⟨F,m,s⟩ := f
  have e : FinImpar A (3^r*(u+8*v)) := ⟨r,_,g,by omega,rfl⟩
  have d := TerminalesHuella.unico e m
  rw [Nat.mul_add,Nat.mul_left_comm (3^r) 8] at d
  exact ⟨_,⟨r,u,h,o,rfl⟩,by omega⟩

theorem retroceder (g : 1<a) (h : Control p q (k+1) a A) (r : Baja B A) :
    ∃ b, 1<b ∧ Baja b a ∧ Control p q k b B := by
  have e := datos h.bin
  have f := resto h
  rcases r with ⟨u,v⟩|⟨u,v,w⟩|⟨u,v⟩|⟨u,v,w,z⟩
  · rw [show B=2*A by omega]
    exact ⟨2*a,by omega,.inl ⟨by omega,by omega⟩,
      transportar h (par h.bin) 2 1 (by decide) (by omega) (by omega)⟩
  · have d : 4*a=3*((4*a-1)/3)+1 := by omega
    exact ⟨(4*a-1)/3,by omega,.inr (.inl ⟨by omega,by omega,d⟩),
      transportar h (doble h.bin d w) 4 3 (by decide) (by omega) (by omega)⟩
  · rw [show B=(3*A+1)/2 by omega]
    exact ⟨(3*a+1)/2,by omega,.inr (.inr (.inl ⟨by omega,by omega⟩)),
      transportar h (regreso h.bin (by omega)) 3 2 (by decide) (by omega) (by omega)⟩
  · have eq : B=2*A+1 := by omega
    rw [eq] at z ⊢
    exact ⟨2*a+1,by omega,.inr (.inr (.inr
      ⟨by omega,by omega,by omega,color (vertical h.bin) z⟩)),
      transportar h (vertical h.bin) 2 1 (by decide) (by omega) (by omega)⟩

theorem rama (g : 1<t) (h : Control p q (k+n) t U) (r : Camino A n U) :
    ∃ a, 1<a ∧ Camino a n t ∧ Control p q k a A := by
  induction r generalizing k t with
  | fin => exact ⟨t,g,.fin _,h⟩
  | @paso x y n z u _ ih =>
    rw [show k+(n+1)=k+1+n by omega] at h
    obtain ⟨b,gb,rb,hb⟩ := ih g h
    obtain ⟨a,ga,ra,ha⟩ := retroceder gb hb u
    exact ⟨a,ga,.paso ra rb,ha⟩

theorem retrocederT (g : 0<a) (h : Control p q (k+1) a A) (r : T B=A) :
    ∃ b, 0<b ∧ T b=a ∧ Control p q k b B := by
  have e := datos h.bin
  have f := resto h
  unfold T at r
  split at r
  · rw [show B=2*A by omega]
    exact ⟨2*a,by omega,Salidas.paso _ (by omega),
      transportar h (par h.bin) 2 1 (by decide) (by omega) (by omega)⟩
  · have d : 2*a=3*((2*a-1)/3)+1 := by omega
    exact ⟨(2*a-1)/3,by omega,Salidas.paso _ (by omega),
      transportar h (impar h.bin d (show 2*A=3*B+1 by omega)) 2 3 (by decide)
        (by omega) (by omega)⟩

theorem prefijo (g : 0<a) (h : Control p q (k+j) a (iterar j A)) :
    ∃ x, 0<x ∧ iterar j x=a ∧ Control p q k x A := by
  induction j generalizing A k with
  | zero => exact ⟨a,g,rfl,h⟩
  | succ j ih =>
    rw [abrir,show k+(j+1)=k+1+j by omega] at h
    obtain ⟨b,gb,eb,hb⟩ := ih (A:=T A) (k:=k+1) h
    obtain ⟨x,gx,ex,hx⟩ := retrocederT gb hb rfl
    exact ⟨x,gx,by rw [abrir,ex,eb],hx⟩

theorem proyectar (g : 1<t) (h : Control p q (k+j+n) t U)
    (r : Camino (iterar j A) n U) :
    ∃ x, 0<x ∧ Camino (iterar j x) n t ∧ Control p q k x A := by
  obtain ⟨b,gb,rb,hb⟩ := rama g h r
  obtain ⟨x,gx,ex,hx⟩ := prefijo (by omega) hb
  exact ⟨x,gx,by rw [ex]; exact rb,hx⟩

theorem origen (h : Control p q 4 a A) : a%81=A%81 ∧ a%8=A%8 := by
  have r : 81 ∣ A-a := h.tres
  have := datos h.bin
  omega

#print axioms color
#print axioms retroceder
#print axioms proyectar
#print axioms origen
end ProyeccionVisita
