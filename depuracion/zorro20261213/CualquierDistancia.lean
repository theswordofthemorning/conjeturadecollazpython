/- Dos sitios a distancia d<2^k se pueden reunir en 3k pasos con
   igual peso. Cada bloque reduce al menos a la mitad la distancia. -/
import VisitanteDesplazado
import SalidaProgresion
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 2200000

theorem mitadDistancia (d : Nat) :
    ∃ r h g, 0<r ∧ 1≤h ∧ h≤3 ∧ 2*g≤d ∧ peso h r=peso h (r+d) ∧
      iterar h (r+d)=iterar h r+g := by
  by_cases e : d%2=0
  · refine ⟨2,1,d/2,by decide,by decide,by decide,by omega,?_,?_⟩
    · simp [peso]; omega
    · simp [iterar,T]; split <;> omega
  rcases show d%8=1 ∨ d%8=3 ∨ d%8=5 ∨ d%8=7 by omega with a|a|a|a
  · refine ⟨4,3,3*(d/8),by decide,by decide,by decide,by omega,?_⟩
    rw [show 4+d=5+2^3*(d/8) by omega,(alzar 3 _ _).1,(alzar 3 _ _).2]
    have h : peso 3 4=1 ∧ peso 3 5=1 ∧ iterar 3 4=2 ∧ iterar 3 5=2 := by decide
    rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
    exact ⟨rfl,rfl⟩
  · refine ⟨2,3,3*(d/8)+1,by decide,by decide,by decide,by omega,?_⟩
    rw [show 2+d=5+2^3*(d/8) by omega,(alzar 3 _ _).1,(alzar 3 _ _).2]
    have h : peso 3 2=1 ∧ peso 3 5=1 ∧ iterar 3 2=1 ∧ iterar 3 5=2 := by decide
    rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
    exact ⟨rfl,by omega⟩
  · refine ⟨5,3,3*(d/8)+2,by decide,by decide,by decide,by omega,?_⟩
    rw [show 5+d=2+2^3*(d/8+1) by omega,(alzar 3 _ _).1,(alzar 3 _ _).2]
    have h : peso 3 2=1 ∧ peso 3 5=1 ∧ iterar 3 2=1 ∧ iterar 3 5=2 := by decide
    rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
    exact ⟨rfl,by omega⟩
  · refine ⟨5,3,3*(d/8)+3,by decide,by decide,by decide,by omega,?_⟩
    rw [show 5+d=4+2^3*(d/8+1) by omega,(alzar 3 _ _).1,(alzar 3 _ _).2]
    have h : peso 3 4=1 ∧ peso 3 5=1 ∧ iterar 3 4=2 ∧ iterar 3 5=2 := by decide
    rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
    exact ⟨rfl,by omega⟩

attribute [local irreducible] iterar peso T

theorem prolongarIgual {x y h : Nat} (v : ReuneIgual h x y) (L : Nat) :
    ReuneIgual (h+L) x y := by
  unfold ReuneIgual
  rw [Salidas.sumar,Salidas.sumar h L y,sumaPesos,sumaPesos h L y,v.1,v.2]
  exact ⟨rfl,rfl⟩

theorem anteponerIgual {r h d z g L : Nat}
    (p : 0<r) (w : peso h r=peso h (r+d)) (a : iterar h (r+d)=iterar h r+g)
    (v : ReuneIgual L z (z+g)) : ∃ x, 0<x ∧ ReuneIgual (h+L) x (x+d) := by
  obtain ⟨t,u,e⟩ := ajustar (iterar h r) z (3^peso h r) L (imparTres _)
  refine ⟨r+2^h*t,by omega,?_⟩
  have f := trasladaIgual v u
  rw [Nat.add_right_comm r (2^h*t)]
  unfold ReuneIgual
  rw [Salidas.sumar,Salidas.sumar h L (r+d+_),sumaPesos,sumaPesos h L (r+d+_),
      (alzar h r t).1,(alzar h r t).2,(alzar h (r+d) t).1,(alzar h (r+d) t).2,←w,a,
      Nat.add_right_comm (iterar h r) g,e,Nat.add_right_comm z (2^L*u)]
  exact ⟨f.1,by rw [f.2]⟩

theorem cualquierDistancia (k d : Nat) (l : d<2^k) :
    ∃ x, 0<x ∧ ReuneIgual (3*k) x (x+d) := by
  induction k generalizing d with
  | zero =>
    have z : d=0 := by omega
    subst d; exact ⟨1,by decide,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨r,h,g,p,_,b,c,w,a⟩ := mitadDistancia d
    rw [Nat.pow_succ] at l
    obtain ⟨z,_,v⟩ := ih g (by omega)
    obtain ⟨x,e,u⟩ := anteponerIgual p w a v
    exact ⟨x,e,by rw [show 3*(k+1)=h+3*k+(3-h) by omega]; exact prolongarIgual u _⟩

#print axioms mitadDistancia
#print axioms anteponerIgual
#print axioms cualquierDistancia
end RamaImpar
