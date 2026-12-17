/- Etiquetas exactas hasta la bifurcación inclusive. -/
import RelojFuente
namespace HojasFuente
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal IndiceTerminal
open FechasTerminales SalidaTerminal RelojFuente

variable {a x s t n l d H F : Nat}

theorem mitadDoble (r : a%2=1) (p : FinImpar a F) (z : F%4=3) :
    Hoja (2*a+1) t ↔ Hoja a t := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    have f : FinImpar (2*a+1) (3*F) := by
      obtain ⟨j,u,m,o,rfl⟩ := p
      refine ⟨j+1,u,?_,o,?_⟩
      · rw [Nat.pow_succ',Nat.mul_assoc]; omega
      rw [Nat.pow_succ',Nat.mul_assoc]
    have b : Baja (2*a+1) a :=
      Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,3*F,f,by omega⟩))
    refine ⟨fun q => ?_,FechasTerminales.paso b⟩
    obtain ⟨c,h,v⟩ := abrir b q
    by_cases e : c=a
    · exact e ▸ v
    have w : 3*c+1=2*(2*a+1) := by unfold Baja at h; omega
    have y := conservar (b:=c/2) p (by omega)
    rw [show c=2*(c/2)+1 by omega] at v
    exact FechasTerminales.paso (b:=c/2) (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))
      ((ih _ (by omega) (by omega) y).mp v)

theorem primera (q : Fuente n s) (p : Entrada x n (d+1)) (v : Hoja x t) : t=s := by
  obtain ⟨a,u,g,h,o,e⟩ := p
  have f : FinImpar a (36*n+27) := by
    refine ⟨d+1+1,u,?_,o,?_⟩
    · rw [Nat.pow_succ,Nat.mul_assoc]; exact h
    rw [Nat.pow_succ',Nat.mul_assoc]
    omega
  rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (2^d) 2] at h
  have w : Hoja a t := by
    rcases g with rfl|rfl
    · exact v
    exact (mitadDoble (by omega) f (by omega)).mp v
  exact mismoValor w.2 q.2 (mantener (by omega) f (by omega) w).1 (FuenteTerminal.valor q).1

theorem union (q : Fuente n s) (p : Entrada x n 0) :
    Hoja x t ↔ t=s ∨ Hoja (18*n+13) t := by
  have f : FinImpar (24*n+17) (36*n+27) := ⟨1,12*n+9,by omega,by omega,by omega⟩
  have y : Fuente n t ↔ t=s := ⟨fun z => unica z q,fun z => z.symm ▸ q⟩
  rcases final p with rfl|rfl
  · rw [divide,y]
  rw [mitadDoble (by omega) f (by omega),divide,y]

theorem prefijo (q : Indice s l) (f : Fuente n s) (p : Reloj s n d) (h : H≤d) :
    Hojas H (9*l+2) t ↔ t=s ∨ (H=d ∧ Hoja (18*n+13) t) := by
  have w := inicial q p
  constructor
  · rintro ⟨i,u,r⟩
    have v := fecha (i:=i) w (by omega)
    by_cases e : i=d
    · rw [show d-i=0 by omega] at v
      rcases (union f v).mp r with z|z
      · exact Or.inl z
      exact Or.inr ⟨by omega,z⟩
    rw [show d-i=(d-i-1)+1 by omega] at v
    exact Or.inl (primera f v r)
  rintro (rfl|⟨rfl,r⟩)
  · exact ⟨0,Nat.zero_le _,IndiceTerminal.contiene q⟩
  have v := fecha w (Nat.le_refl H)
  rw [Nat.sub_self] at v
  exact ⟨H,Nat.le_refl _,(union f v).mpr (Or.inr r)⟩

#print axioms mitadDoble
#print axioms primera
#print axioms union
#print axioms prefijo
end HojasFuente
