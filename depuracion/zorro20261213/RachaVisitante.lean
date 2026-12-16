/- Un prefijo en 5 módulo 9 admite dos visitantes de la familia izquierda.
   La longitud de la racha impar determina cuál de los dos se reúne. -/
import ProgresionesVisitante
import Triangulo
namespace RachaVisitante
open Salidas RaicesGrafo CribaIzquierda ProgresionesVisitante

theorem unir {a b i j M : Nat} (p : iterar i a+1=3*M) (q : iterar j b+1=M)
    (r : M%4=3) : iterar (i+2) a=iterar (j+2) b := by
  rw [sumar i 2, sumar j 2]
  exact (Triangulo.fin (x:=(3*M-1)/4) (Or.inl (by omega))).trans
    (Triangulo.fin (Or.inr (by omega))).symm

theorem corto {k H p n z u : Nat} (e : iterar p (9*k+2)=z)
    (r : z%9=5) (t : 2*z+1<9*k+2) (d : z+1=2^n*u) (o : u%2=1)
    (g : 0<n) (w : 1≤p) (h : p+n+2≤H) : Contacto H k (9*k+2) := by
  cases n with
  | zero => omega
  | succ n =>
    have f : iterar (p+(n+1)) (9*k+2)+1=3^(n+1)*u := by
      rw [sumar, e]
      exact Triangulo.racha _ _ _ d
    have im : 3^n%2=1 := by rw [Nat.pow_mod]; simp
    have imp : 3^n*u%2=1 := by rw [Nat.mul_mod, im, o]
    rw [Nat.pow_succ', Nat.mul_assoc] at f
    rw [Nat.pow_succ', Nat.mul_assoc] at d
    by_cases b : (3^n*u)%4=3
    · have v : z/2+1=2^n*u := by omega
      refine ⟨(z/2)/9,z/2,p+(n+1)+2,n+2,by omega,Or.inl (by omega),h,by omega,?_⟩
      exact unir f (Triangulo.racha n _ _ v) b
    · have v : 2*z+1+1=2^(n+1+1)*u := by
        rw [Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ',Nat.mul_assoc]
        omega
      have a := Triangulo.racha _ _ _ v
      rw [Nat.pow_succ', Nat.mul_assoc,Nat.pow_succ',Nat.mul_assoc] at a
      refine ⟨(2*z+1)/9,2*z+1,p+(n+1)+2,n+1+1+2,by omega,
        Or.inl (by omega),h,by omega,?_⟩
      exact (unir a f (by omega)).symm

theorem factor {a : Nat} (p : 0<a) : ∃ n s, a=2^n*s ∧ s%2=1 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases e : a%2=1
    · exact ⟨0,a,by simp,e⟩
    obtain ⟨n,s,r,f⟩ := ih (a/2) (by omega) (by omega)
    exact ⟨n+1,s,by rw [Nat.pow_succ',Nat.mul_assoc]; omega,f⟩

theorem cota {h n s : Nat} (e : 2^n*s<2^(h+1)) (f : s%2=1) : n≤h := by
  apply Nat.le_of_not_lt
  intro a
  have w := Nat.pow_le_pow_right (by decide : 0<2) a
  have t := Nat.mul_le_mul_left (2^n) (show 1≤s by omega)
  omega

theorem catorce {k H : Nat} (e : k%16=14) (h : 5≤H) : Contacto H k (9*k+2) := by
  have b := trasladado 4 14 (k/16)
  rw [show 14+2^4*(k/16)=k by omega,show termino 4 14=8 by decide,
      show pendiente 4 14=9 by decide] at b
  apply (mismo k H).mp
  refine ⟨4,by omega,?_⟩
  have a : Reloj k 5 (iterar 4 (9*k+2)) := by
    apply (progresiones _ _ _).mpr
    rcases (show k/16%3=0 ∨ k/16%3=1 ∨ k/16%3=2 by omega) with m|m|m
    · exact ⟨⟨8,2,27,8⟩,by decide +kernel,k/48,by dsimp; omega,by dsimp; omega⟩
    · exact ⟨⟨2,1,27,17⟩,by decide +kernel,k/48,by dsimp; omega,by dsimp; omega⟩
    · exact ⟨⟨32,30,27,26⟩,by decide +kernel,k/48,by dsimp; omega,by dsimp; omega⟩
  obtain ⟨l,b,j,u,t,g,w⟩ := a
  exact ⟨l,b,j,u,t,by omega,w⟩

theorem cincuenta {k H : Nat} (e : k%128=55) (h : 7≤H) : Contacto H k (9*k+2) := by
  have b := trasladado 7 55 (k/128)
  rw [show 55+2^7*(k/128)=k by omega,show termino 7 55=35 by decide,
      show pendiente 7 55=81 by decide] at b
  apply (mismo k H).mp
  refine ⟨7,h,?_⟩
  have a : Reloj k 3 (iterar 7 (9*k+2)) := by
    apply (progresiones _ _ _).mpr
    exact ⟨⟨8,2,27,8⟩,by decide +kernel,3*(k/128)+1,by dsimp; omega,by dsimp; omega⟩
  obtain ⟨l,b,j,u,t,g,w⟩ := a
  exact ⟨l,b,j,u,t,by omega,w⟩

#print axioms corto
#print axioms factor
#print axioms cota
#print axioms catorce
#print axioms cincuenta
end RachaVisitante
