/- Tritonas. Un testigo proporcional cruzado de defecto 33.
   Sólo se calculan residuos y palabras de longitud acotada. -/
import Progresion
namespace TresMarcas.Ultimo.Potencias
open Salidas Reinicios

def modulo : Nat := 205891132094649

def residuoEn (m : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | i+1,n => (residuoEn m i (n/2)^2 * 2^(n%2)) % m

theorem exactoEn {m i n : Nat} (hm : 1<m) (h : n<2^i) : residuoEn m i n=2^n%m := by
  induction i generalizing n with
  | zero =>
    rw [show n=0 by omega]
    exact (Nat.mod_eq_of_lt hm).symm
  | succ i ih =>
    rw [Nat.pow_succ] at h
    have f : 2^n=(2^(n/2))^2 * 2^(n%2) := by
      rw [←Nat.pow_mul,←Nat.pow_add,show n/2*2+n%2=n by omega]
    rw [residuoEn,ih (by omega),f,Nat.mul_mod _ (2^(n%2)) m,
      Nat.pow_mod (2^(n/2)%m) 2, Nat.mod_mod]
    rw [Nat.mul_mod ((2^(n/2))^2) (2^(n%2)) m,Nat.pow_mod (2^(n/2)) 2]

abbrev residuo := residuoEn modulo

theorem exacto {i n : Nat} (h : n<2^i) : residuo i n=2^n%modulo :=
  exactoEn (by decide) h

theorem cifra : residuo 47 74269899357931=127676629765721 := by decide +kernel

theorem origen {k : Nat}
    (e : 2^(2*k-47)%modulo=127676629765721) :
    ∃ t, t%3=1 ∧ 2^(2*k-47)=59046252400838+68630377364883*t := by
  have a := Nat.mod_add_div (2^(2*k-47)) modulo
  rw [e] at a
  unfold modulo at a
  exact ⟨1+3*(2^(2*k-47)/205891132094649),by omega,by omega⟩

def Z (t : Nat) := 121083718008816+140737488355328*t

set_option maxRecDepth 4096 in
theorem bloques (t : Nat) :
    iterar 47 (3*Z t+2)=59046252400838+68630377364883*t ∧
    Reinicios.peso 47 (3*Z t+2)=28 ∧
    iterar 33 (Z t)=60975+16384*(59046252400838+68630377364883*t) ∧
    Reinicios.peso 33 (Z t)=29 := by
  have a := alzar 47 363251154026450 (3*t)
  have b := alzar 33 121083718008816 (16384*t)
  have l : iterar 47 363251154026450=59046252400838 ∧
      Reinicios.peso 47 363251154026450=28 := by decide +kernel
  have r : iterar 33 121083718008816=967413799335390767 ∧
      Reinicios.peso 33 121083718008816=29 := by decide +kernel
  rw [l.1,l.2,show 363251154026450+2^47*(3*t)=3*Z t+2 by unfold Z; omega] at a
  rw [r.1,r.2,show 121083718008816+2^33*(16384*t)=Z t by unfold Z; omega] at b
  exact ⟨by omega,a.2,by omega,b.2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem llegada :
    iterar 211 60975=1 ∧ Reinicios.peso 211 60975=123 := by decide +kernel

theorem colaLarga {k : Nat} (hk : 122≤k) :
    iterar (2*k-33) 60975=1 ∧ Reinicios.peso (2*k-33) 60975=k+1 := by
  let s := k-122
  have c := unoDos (2*s)
  rw [show 2*k-33=211+2*s by unfold s; omega,sumar,sumaPeso,llegada.1,llegada.2]
  unfold s at *
  omega

theorem testigo {k t : Nat} (hk : 122≤k) (a : t%3=1)
    (b : 2^(2*k-47)=59046252400838+68630377364883*t) :
    Proporcional k (Z t) (2*k) 29 := by
  refine ⟨by unfold Z; omega,by unfold Z; omega,Or.inl (by omega),Or.inr ?_⟩
  obtain ⟨l,p,r,q⟩ := bloques t
  rw [←b] at l r
  have g : 16384*2^(2*k-47)=2^(2*k-33) := by
    change 2^14*2^(2*k-47)=_
    rw [←Nat.pow_add,show 14+(2*k-47)=2*k-33 by omega]
  rw [g] at r
  have f := alzar (2*k-33) 60975 1
  rw [Nat.mul_one,Nat.mul_one,(colaLarga hk).1,(colaLarga hk).2] at f
  have h : ∀ i, Reinicios.peso i (2^i)=0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Nat.pow_succ',Reinicios.peso,Salidas.paso (2^i) (Or.inl rfl),ih]; omega
  have e : 2*k=47+(2*k-47) := by omega
  have d : 2*k=33+(2*k-33) := by omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [e,sumar,l,potencia]
  · rw [d,sumar,r,f.1]
  · rw [e,sumaPeso,l,p,h]
  · rw [d,sumaPeso,r,q,f.2]

theorem certificado {k : Nat} (hk : 122≤k) (u : 2*k-47<2^47)
    (e : residuo 47 (2*k-47)=127676629765721) :
    ∃ z, Proporcional k z (2*k) 29 := by
  obtain ⟨t,a,b⟩ := origen (k:=k) ((exacto u).symm.trans e)
  exact ⟨Z t,testigo hk a b⟩

theorem inicial : ∃ z, Proporcional 37134949678989 z 74269899357978 29 :=
  certificado (k:=37134949678989) (by decide) (by decide) cifra

theorem familiaReal (n : Nat) :
    Mejora (74269899357979+137260754729766*n)
      (2^(74269899357979+137260754729766*n)) := by
  obtain ⟨z,h⟩ := inicial
  have u := infinitas h n
  rwa [show 2*(37134949678989+3^29*n)+1=74269899357979+137260754729766*n by omega] at u

#print axioms exacto
#print axioms cifra
#print axioms llegada
#print axioms testigo
#print axioms inicial
#print axioms familiaReal
end TresMarcas.Ultimo.Potencias
