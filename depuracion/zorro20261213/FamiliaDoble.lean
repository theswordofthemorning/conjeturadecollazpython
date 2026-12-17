/- Ensamblaje sin parámetros libres de la familia en cada octava. -/
import ElegirPesoDoble
namespace FamiliaDoble
open Salidas PalabrasExcursion MinimosTecho PresupuestoDoble BinomialesCaida
open OctavaDoble ElegirPesoDoble
variable {X M h i k l r : Nat}

def Baja (M X h x : Nat) := Minimo M x ∧ x≤X ∧
    ∃ j, j<2^(plazo h+1) ∧ iterar j x<x

theorem tiempo {H : Nat} (a : h+1≤2^H) (g : 2*H+5≤plazo h)
    (w : ancho h≤2*h) (e : k≤h) :
    2^(plazo h)+ancho h+2+k≤2^(plazo h+1) := by
  have t : 4*2^H≤2^(plazo h) := by
    rw [show 4=2^2 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ]
  omega

theorem completo (g : 4194304≤h) (p : 2^h≤X) (u : X<2^(h+1)) (t : M^25≤X^28)
    (v : X^28<(M+1)^25) (f : i=39*h/100) (e : i+3+k=h)
    (d : l=(80441*k+199999)/200000) (a : 8*2^i*M≤3^(r+1)*X) (b : 3^r*X<8*2^i*M) :
    Muchos (2^(exponente h+1)) (Baja M X h) := by
  have x := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4≤h)) p
  obtain ⟨xm,m⟩ := inferior p v
  have y := superior u t
  obtain ⟨ih,rh,pr,qr,pl,ql,_⟩ := MargenesDoble.corte g f e (suelo u m a)
    (cima (by omega) u t b) d
  have entrada : CaidaDoble.Datos (i-16) (r+1-16) k l X M (2^(nivel h)-1) (h-1) := by
    have h1 : h=h-1+1 := by omega
    have o : 2^h=2*2^(h-1) := by
      calc
        _ = 2^(h-1+1) := by rw [← h1]
        _ = _ := Nat.pow_succ'
    refine ⟨by omega,by omega,by omega,?_,pr,?_,?_,xm,?_⟩
    · rw [Nat.pow_succ,o] at u
      omega
    · rw [show 4+(i-16)+12=i by omega,show 4+(r+1-16)+12=r+1 by omega]
      exact a
    · rw [show 4+(i-16)+12=i by omega,show 4+(r+1-16)+12=r+1 by omega,Nat.pow_succ',
        Nat.mul_assoc 3]
      rw [Nat.mul_assoc 8] at b
      rw [Nat.mul_assoc 24]
      omega
    · rw [Nat.sub_add_cancel (Nat.pow_pos (by decide : 0<2))]
      exact vuelve g f e d y
  obtain ⟨H,z,hh⟩ := altura g
  obtain ⟨j1,j2,j3,j4,j5⟩ := margenes g hh
  have mn := menores (by unfold nivel; omega : nivel h+1≤2^H) j1 j2 m
  have tn := tardias (by rw [Nat.pow_succ]; omega : ancho h+1≤2^(H+1)) j3 j4
  have vol := volumen g f e hh z pr qr pl ql
  have R := CaidaDoble.minima entrada vol
    (by have := Nat.pow_pos (n:=nivel h) (by decide : 0<2); omega : 2^(nivel h)-1<2^(nivel h))
    mn y (PesoUmbral.ternaria (ancho h)) tn
  refine imagen (f:=id) R ?_ (fun _ _ _ _ s => s)
  rintro x ⟨m,_,s,j,u,r⟩
  exact ⟨m,s,j,Nat.lt_of_lt_of_le u (tiempo z j4 j5 (by omega)),r⟩

theorem octava (g : 4194304≤h) (p : 2^h≤X) (u : X<2^(h+1)) (t : M^25≤X^28)
    (v : X^28<(M+1)^25) :
    Muchos (2^(exponente h+1)) (Baja M X h) := by
  let i := 39*h/100
  let k := h-i-3
  have y := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) p
  obtain ⟨r,a,b⟩ := elegir i y (inferior p v).1
  exact completo g p u t v (i:=i) rfl (k:=k) (by unfold k i; omega) rfl a b

end FamiliaDoble
#print axioms FamiliaDoble.tiempo
#print axioms FamiliaDoble.completo
#print axioms FamiliaDoble.octava
