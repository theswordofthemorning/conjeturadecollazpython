import CodexBPrecioVeintiocho

/- Codex B · Los dos atajos excepcionales nacen dentro del
   prefijo común de 16 pasos y desembocan en clase 1 módulo 9.
   Primero se normaliza la pareja de progresiones. -/
namespace CodexBDosExcepciones
open Salidas Reinicios CodexBArranque CodexBAjusteEnlace CodexBParejasOnce
open CodexBOncePrefijo CodexBNudoDeV CodexBUltimoBrazo
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s d l a x y z k c : ℕ}

def Oferta (r s d k l : ℕ) :=
  0<d ∧ d≤16 ∧ peso d r=k+1 ∧ 3*589824=l*2^d ∧ 0<l ∧
  3^(k+1)*589824=2^d*(l*3^k) ∧ 4*2^d*4≤5*3^(k+1) ∧
  iterar d r<l*3^k ∧ iterar d r%l=V s%l

def Cita (r s d x y : ℕ) := En r x ∧ En s y ∧ iterar d x=V y

theorem cabecera14 (b : r%65536=47871) :
    peso 14 r=10 ∧ iterar 14 r=172534+236196*(r/65536) := by
  have e := alzar 14 47871 (4*(r/65536))
  rw [←mul_assoc,show 2^14*4=65536 by decide,show 47871+65536*(r/65536)=r by omega,
    show peso 14 47871=10 by decide +kernel,
    show iterar 14 47871=172534 by decide +kernel,←mul_assoc] at e
  exact ⟨e.2,e.1⟩

theorem cabecera15 (b : r%65536=53759) :
    peso 15 r=11 ∧ iterar 15 r=290632+354294*(r/65536) := by
  have e := alzar 15 53759 (2*(r/65536))
  rw [←mul_assoc,show 2^15*2=65536 by decide,show 53759+65536*(r/65536)=r by omega,
    show peso 15 53759=11 by decide +kernel,
    show iterar 15 53759=290632 by decide +kernel,←mul_assoc] at e
  exact ⟨e.2,e.1⟩

theorem cuatro_padre (p : Padre s) : s%4=3 := by
  have m := cuatro (dentro p 0)
  simpa only [P,mul_zero,add_zero] using m

theorem primera (p : Padre r) (q : Padre s) (a : s%9=1) (b : r%65536=47871) :
    Oferta r s 14 9 108 := by
  obtain ⟨w,e⟩ := cabecera14 b
  have := (CodexBTachaPadres.padres.2 _ p).2
  have := cuatro_padre q
  refine ⟨by decide,by decide,w,by decide,by decide,by decide,by decide,?_,?_⟩
  · rw [e];omega
  rw [e,V];omega

theorem segunda (p : Padre r) (q : Padre s) (a : s%9=1) (b : r%65536=53759) :
    Oferta r s 15 10 54 := by
  obtain ⟨w,e⟩ := cabecera15 b
  have := (CodexBTachaPadres.padres.2 _ p).2
  have := cuatro_padre q
  refine ⟨by decide,by decide,w,by decide,by decide,by decide,by decide,?_,?_⟩
  · rw [e];omega
  rw [e,V];omega

theorem avanza (h : Oferta r s d k l) (t : ℕ) :
    iterar d (P r t)=iterar d r+l*3^k*t := by
  obtain ⟨_,b,w,_,_,a,_⟩ := h
  have e : 2^d*(2^(16-d)*9)=589824 := by
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le b];rfl
  have f : 3^(k+1)*(2^(16-d)*9)=l*3^k := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^d)
    rw [mul_left_comm,e,a]
  rw [show P r t=r+2^d*(2^(16-d)*9*t) by rw [←mul_assoc,e];rfl,
    (alzar _ _ _).1,w,←mul_assoc,f]

theorem pareja (p : Padre r) (q : Padre s) (h : Oferta r s d k l) :
    Enlace r s d k (Cita r s d) := by
  have lev := avanza h
  obtain ⟨_,_,_,a,m,_,_,b,c⟩ := h
  have g : V s<l*2^d := by rw [←a,V];have := (CodexBTachaPadres.padres.2 s q).2;omega
  obtain ⟨u,y,v,z,e⟩ := rectangulo (Nat.Coprime.pow k d (by decide : Nat.Coprime 3 2))
    (by positivity) (by positivity) (a:=iterar d r/l) (b:=V s/l)
    ((Nat.div_lt_iff_lt_mul m).mpr (by rwa [mul_comm]))
    ((Nat.div_lt_iff_lt_mul m).mpr (by rwa [mul_comm]))
  have f : iterar d r+l*3^k*u=V s+l*2^d*v := by
    calc
      _ = iterar d r%l+l*(iterar d r/l+3^k*u) := by
        rw [mul_add,←add_assoc,Nat.mod_add_div,mul_assoc]
      _ = _ := by rw [c,e,mul_add,←add_assoc,Nat.mod_add_div,mul_assoc]
  refine ⟨u,y,v,z,fun n=>⟨dentro p _,dentro q _,?_⟩⟩
  rw [lev,mul_add,←add_assoc,f,V,V,P,←a]
  rw [show l*3^k*(2^d*n)=l*2^d*(3^k*n) by ring,←a]
  ring

end CodexBDosExcepciones
#print axioms CodexBDosExcepciones.primera
#print axioms CodexBDosExcepciones.segunda
#print axioms CodexBDosExcepciones.avanza
#print axioms CodexBDosExcepciones.pareja
