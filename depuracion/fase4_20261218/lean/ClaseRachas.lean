import DosRachasSigno

/- Construcción en cada padre. Sin recorrer posiciones ni parámetros. -/
namespace ClaseRachas
open Salidas Reinicios GiroMinimo DosRachasSigno

theorem trasladar (u z e n : Nat) (hu : u<2^n) :
    ∃ t<2^n, ∃ y, z+3^e*t=u+2^n*y := by
  let d:=2^n
  have p : 0<d:=Nat.pow_pos (by decide)
  let v:=u+d-z%d
  have hz:=Nat.mod_lt z p
  have hv : z%d+v=u+d := by unfold v; omega
  obtain ⟨t,r,g⟩:=resuelve n e v
  have h : (z+3^e*t)%d=u := by
    rw [Nat.add_mod,g,Nat.add_mod_mod,hv,Nat.add_mod_right,Nat.mod_eq_of_lt hu]
  refine ⟨t,r,(z+3^e*t)/d,?_⟩
  rw [←h,Nat.mod_add_div]

theorem construir (z e k m : Nat) :
    ∃ t<2^(k+1+m), ∃ a q, z+3^e*t+1=2^k*a ∧ 3^k*a+1=2^(m+1)*q := by
  let d:=2^(m+1)
  have p : 0<d:=Nat.pow_pos (by decide)
  obtain ⟨u,r,h⟩:=resuelve (m+1) k (d-1)
  have j : 2^(k+1+m)=2^k*d := by rw [show k+1+m=k+(m+1) by omega,Nat.pow_add]
  have g : 2^k*u<2^(k+1+m) := by
    rw [j]
    exact Nat.mul_lt_mul_of_pos_left r (Nat.pow_pos (by decide))
  obtain ⟨t,ht,y,f⟩:=trasladar _ (z+1) e _ g
  rw [j,Nat.mul_assoc,←Nat.mul_add] at f
  refine ⟨t,ht,u+d*y,(3^k*u)/d+1+3^k*y,by omega,?_⟩
  have h' : (3^k*u)%d=d-1 := h.trans (Nat.mod_eq_of_lt (by omega : d-1<d))
  have b:=Nat.mod_add_div (3^k*u) d
  change 3^k*(u+d*y)+1=d*((3^k*u)/d+1+3^k*y)
  rw [Nat.mul_add,Nat.mul_left_comm (3^k) d,Nat.mul_add d,Nat.mul_add d,Nat.mul_one]
  omega

theorem superviviente {r k m K : Nat} (hk : 2≤k) (hm : 0<m)
    (hw : 11≤peso 16 r) (hK : k+1+m≤K)
    (s : 4961*(16+K)+7863<7863*(peso 16 r+k+m)) :
    ∃ t<2^(k+1+m), viva r K t=true := by
  obtain ⟨t,ht,a,q,g,d⟩:=construir (iterar 16 r) (peso 16 r+2) k m
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le hK
  refine ⟨t,ht,?_⟩
  unfold viva
  rw [(entrada _ _).1]
  exact pasa g d hk hm _ n _ _ hw s

theorem cota {r K l : Nat} (hw : 11≤peso 16 r)
    (h : 3≤l) (e : peso 16 r+l=4961*(16+K)/7863+2) (p : l+1≤K) :
    ∃ t<2^(l+1), viva r K t=true := by
  rw [show l+1=l-1+1+1 by omega]
  exact superviviente (by omega) (by omega) hw (by omega) (by omega)

#print axioms trasladar
#print axioms construir
#print axioms superviviente
#print axioms cota
end ClaseRachas
