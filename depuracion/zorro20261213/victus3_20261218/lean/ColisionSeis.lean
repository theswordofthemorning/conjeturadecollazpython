import PilotoSeis
import Interseccion

/-! Dos relojes alineados después de 16 y 25 pasos. -/
namespace ColisionSeis
open Salidas Reinicios FechaImpar CuatroImpares CuentaPares IdentidadBase
open Deriva PilotoSeis
set_option maxHeartbeats 95000000
set_option maxRecDepth 4096

def credito (v : Nat) := ([
    21476784608080253083807,20492013705896641850926,19835499771107567695672,18960147858055468822000,
    18376579916020736239552,17598489326641092796288,17079762267054663834112,16388126187606091884544,
    15465944748341329285120,14851157122164820885504,14031440287262809686016,13484962397328135553024,
    12756325210748570042368,11784808961975816028160,11137131462793980018688,10273561463884865339392,
    9697848131278788886528,8930230354470686949376,8418485169931952324608,7736158257213639491584,
    6826389040255889047552,6219876228950722084864,5411192480543832801280,4872069981605906612224,
    4153239983022005026816,3194799984910136246272,2555839986168890392576,1703893321180562587648,
    1135928877855010717696,378642953420941557760,126214311942918504448,42071431450244153344,
    14023804619352702976,4674595675722219520,1558192694512058368,519391700775337984,
    173124702863097856,57702370225684480,19228259346546688,6403555720167424,
    2128654511374336,703687441776640,228698418577408,70368744177664,
    17592186044416,0 ] : List Nat)[v]?.getD 0

def hojas (i r p : Nat) : Bool :=
  decide (i=45 ∧ p=43486543872 ∧ (r=1825774398 ∨ r=23506265502))

theorem intervalo_ok : valida 45 credito=true := by decide +kernel

theorem clasificar :
    revisar 45 6 credito hojas 30 16 54 81 11 86667527 15 7020069200=true := by
  decide +kernel

end ColisionSeis
#print axioms ColisionSeis.clasificar

namespace ColisionSeis
open Salidas Reinicios FechaImpar CuatroImpares CuentaPares IdentidadBase
open Deriva PilotoSeis

variable {h t k : Nat}

theorem arranque (k : Nat) :
    iterar 16 (n (54+81*k))=alza 6 11 86667527 k ∧
    peso 16 (n (54+81*k))=11 ∧
    iterar 24 (T (22518783+2^25*k))=alza 6 15 7020069200 k ∧
    peso 24 (T (22518783+2^25*k))=20 := by
  have g := alzar 16 32062879 (729*k)
  have a := alzar 25 22518783 k
  rw [show iterar 16 32062879=86667527 by decide +kernel,
      show peso 16 32062879=11 by decide +kernel] at g
  rw [show iterar 25 22518783=7020069200 by decide +kernel,
      show peso 25 22518783=21 by decide +kernel] at a
  rw [show 25=24+1 by decide,iterar,peso,show 24+1=25 by decide,
      show (22518783+2^25*k)%2=1 by omega] at a
  rw [show n (54+81*k)=32062879+2^16*(729*k) by unfold n; omega]
  unfold alza
  omega

theorem aplicar (ini : 16≤h) (fin : h≤45) (l : ¬ Llega (n (54+81*k)) h 2)
    (su : Alto (n (54+81*k)) (h+8) (T (22518783+2^25*k)))
    (eq : iterar (h+8) (T (22518783+2^25*k))=iterar h (n (54+81*k)))
    (pe : peso (h+8) (T (22518783+2^25*k))=peso h (n (54+81*k))+5) :
    Marcado hojas h (54+81*k) := by
  let N := n (54+81*k)
  let u := T (22518783+2^25*k)
  have st : 212383≤N := by unfold N n; omega
  have cw := cota_peso h N
  have pn : 100*(peso h N+1)≤N := by omega
  have sn : Alto N h N := alto (by omega) l rfl (by omega)
  have ph : 3^peso (h+8) u=243*3^peso h N := by
    unfold u N
    rw [pe,Nat.pow_add,Nat.mul_comm]
  have hb : 2^(h+8)=256*2^h := by rw [Nat.pow_add,Nat.mul_comm]
  obtain ⟨x1,x2,z1,z2⟩ := arranque k
  change iterar 16 N=_ at x1
  change peso 16 N=_ at x2
  change iterar 24 u=_ at z1
  change peso 24 u=_ at z2
  have a : Tramo 16 11 (alza 6 11 86667527 k) (h-16) (iterar h N) (peso h N) := by
    refine ⟨by decide,?_,?_,?_⟩
    · rw [← x1,← sumar,Nat.add_sub_of_le ini]
    · rw [← x1,← x2,← junta,Nat.add_sub_of_le ini]
    intro i li
    have r := piso (a:=1) (b:=1) pn sn sn rfl (by simp) (by simp)
      (i:=16+i) (by omega)
    rw [junta,x1,x2] at r
    exact r
  have c : Tramo 16 15 (alza 6 15 7020069200 k) (h-16) (iterar h N) (peso h N) := by
    refine ⟨by decide,?_,?_,?_⟩
    · rw [← z1,← sumar,show 24+(h-16)=h+8 by omega]
      exact eq
    · change peso (h+8) u=peso h N+5 at pe
      rw [show h+8=24+(h-16) by omega,junta,z1,z2] at pe
      omega
    intro i li
    have r := piso pn sn su eq ph hb (i:=24+i) (by omega)
    change 100*243*2^(24+i)≤101*256*3^peso (24+i) u at r
    rw [junta,z1,z2,show 24+i=16+i+8 by omega,Nat.pow_add 2 (16+i),
        show 20+peso i (alza 6 15 7020069200 k)=15+peso i (alza 6 15 7020069200 k)+5 by omega,
        Nat.pow_add 3 (15+_)] at r
    omega
  have r := concede 30 intervalo_ok (by omega) (by omega) clasificar a c
  rwa [Nat.add_sub_of_le ini] at r

theorem doble (ini : 16≤h) (fin : h≤45)
    (a : ¬ Vieja t) (l : ¬ Llega (n t) h 2) (b : Llega (n t) h 6) :
    h=45 ∧ ∃ v, t=1825774398+43486543872*v ∨ t=23506265502+43486543872*v := by
  obtain ⟨k,rfl,su,eq,pe⟩ := procedencia ini fin a l b
  obtain ⟨i,r,p,v,li,et,ho⟩ := aplicar ini fin l su eq pe
  simp only [hojas,decide_eq_true_eq] at ho
  rw [ho.2.1] at et
  exact ⟨by omega,v,by omega⟩
end ColisionSeis
#print axioms ColisionSeis.doble
