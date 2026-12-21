import ColaConSigno
import ColaDeCima

namespace ResiduoDeCola
open Salidas Reinicios GiroMinimo BandasLibres

theorem levantar {n k a v : Nat} (e : 3^k*a%2^n=v+1) :
    ∃ b, 3^k*a-1=v+2^n*b := by
  have h:=Nat.mod_add_div (3^k*a) (2^n)
  rw [e] at h
  exact ⟨(3^k*a)/2^n,by omega⟩

theorem padres {k n r a t K v : Nat}
    (h : iterar 16 r+3^(peso 16 r+2)*t+1=2^k*a)
    (e : 3^k*a%2^(n+2)=v+1) (par : v%2=0) (impar : T v%2=1)
    (hk : 4*(n+2)≤k) (hK : k+(n+2)≤K) (hw : 11≤peso 16 r)
    (fin : 4961*(16+K)+7863 < 7863*(peso 16 r+k+peso (n+2) v)) :
    viva r K t=true := by
  obtain ⟨b,f⟩:=levantar e
  apply ColaConSigno.padre h hk hK hw
  · rw [f,(bit v (n+1) b).1,par]
  · rw [f,(bit v (n+1) b).2,(bit _ n _).1,impar]
  rw [f,(alzar _ _ _).2]
  exact fin

theorem ventaja {s k n w t : Nat} (p : 0<t)
    (u : k+n=s+11*t) (r : k+w=s+7*t) :
    2^(k+n)*3^s<3^(k+w)*2^s := by
  have a : (2^11)^t<(3^7)^t := Nat.pow_lt_pow_left (by decide) (by omega)
  rw [u,r,Nat.pow_add,Nat.pow_add,Nat.pow_mul,Nat.pow_mul]
  calc
    _ = 2^s*3^s*(2^11)^t := by ac_rfl
    _ < 2^s*3^s*(3^7)^t := Nat.mul_lt_mul_of_pos_left a
         (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    _ = _ := by ac_rfl

theorem globales {k n v a x s t : Nat} (hx : 1<x) (h : x+1=2^k*a)
    (e : 3^k*a%2^n=v+1) (hk : 0<k) (l : 8*t≤k) (p : 0<t)
    (u : k+n=s+11*t) (r : k+peso n v=s+7*t) :
    (∃ y, 1<y ∧ y≤x ∧ ¬CimaCiclo.visita y (s+1)) ∧
    (∃ y j, 1<y ∧ y≤x ∧ s<j ∧ 2^j<3^peso j y ∧
         ∀ b, libre j (peso j y) b y (iterar j y)) := by
  obtain ⟨b,f⟩:=levantar e
  have g:=repetir vuelta1 k x a h
  rw [Nat.one_mul] at g
  rw [←g,Nat.add_sub_cancel] at f
  apply ColaDeCima.dos_minimos hx h hk (show 2*(4*t)≤k by omega)
  · rw [f,(alzar _ _ _).2]
    omega
  rw [f,(alzar _ _ _).2]
  exact ventaja p u r

#print axioms levantar
#print axioms padres
#print axioms ventaja
#print axioms globales
end ResiduoDeCola
