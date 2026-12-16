/- El peso ajustado se suma a lo largo de una cadena. Los dos últimos
   índices cuentan los enlaces de 35 y de 46 pasos. -/
import CosteEnlace
namespace CadenaEnlace
open Salidas TresUnos FranjaEnlace EnlaceInterior CosteEnlace

inductive Ruta (N : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | fin {k a e : Nat} (x : Lado k a e) (l : N≤k) (u : k<2*N) :
      Ruta N k a e k a e 0 0 0 0
  | paso {k a e m b f t c g n i j v w : Nat} (x : Lado k a e) (s : m<k)
      (u : k<2*N) (p : iterar i a=b) (d : 28≤i)
      (r : Ruta N m b f t c g n j v w) :
      Ruta N k a e t c g (n+1) (i+j) ((if i=35 then 1 else 0)+v)
        ((if i=46 then 1 else 0)+w)

theorem extremos {N k a e t c g n j v w : Nat} (r : Ruta N k a e t c g n j v w) :
    Lado k a e ∧ Lado t c g ∧ N≤t ∧ t≤k ∧ k<2*N ∧ (0<n → t<k) ∧
      iterar j a=c ∧ 28*n≤j := by
  induction r with
  | fin x l u => exact ⟨x,x,l,by omega,u,by omega,rfl,by omega⟩
  | paso x s u p d _ ih =>
    obtain ⟨_,z,l,b,_,_,e,q⟩ := ih
    exact ⟨x,z,l,by omega,u,by omega,by rw [sumar,p,e],by omega⟩

theorem contar {N k a e t c g n j v w : Nat} (h : 1048576≤N)
    (r : Ruta N k a e t c g n j v w) (l : j≤400) :
    11*(peso j a+e)+3*n≤7*j+11*g ∧
    (11*(peso j a+e)+3*n=7*j+11*g → n=v+w ∧ j=35*v+46*w) := by
  induction r with
  | fin => simp [peso]
  | @paso k a e m b f t c g n i j v w x s u p d r ih =>
    obtain ⟨y,_,a1,a2,_,_,_,_⟩ := extremos r
    obtain ⟨q,tq,_,fq⟩ := rigido x y h (by omega) s u p (by omega)
    obtain ⟨o,z⟩ := coste d fq
    obtain ⟨b1,b2⟩ := ih (by omega)
    rw [EntradaDirecta.sumarPeso,p]
    refine ⟨by omega,fun a3 => ?_⟩
    obtain ⟨_,_⟩ := b2 (by omega)
    rcases z (by omega) with eq|eq <;> simp [eq] <;> omega

theorem limite {N k a e t c g n j v w : Nat} (h : 1048576≤N)
    (r : Ruta N k a e t c g n j v w) (l : j≤400) :
    n≤10 ∧ (10≤n → j=394 ∧ v=6 ∧ w=4 ∧ peso j a+e=248+g) := by
  by_cases b : n<10
  · omega
  obtain ⟨x,y,u,_,o,s,p,d⟩ := extremos r
  obtain ⟨q,z,T,_⟩ := rigido x y h u (s (by omega)) o p l
  obtain ⟨a1,a2⟩ := contar h r l
  obtain ⟨_,_,_,_⟩ := diez d l T (by omega) (by omega)
  obtain ⟨_,_⟩ := a2 (by omega)
  omega

#print axioms extremos
#print axioms contar
#print axioms limite
end CadenaEnlace
