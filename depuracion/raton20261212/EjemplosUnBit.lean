/- Certificados pequeños para alturas grandes, incluidos M(120) y el perfil −88. -/
import UnBitRama
namespace FrecuenciaRama
open Salidas Copa TresUnos

def Ensayo (x h m w : Nat) :=
  let y := x+2^h*w
  iterar h x≤2 ∧ iterar h (729*x)≤2 ∧
  iterar (h+(m+3)) y=iterar (h+(m+3)) (729*y) ∧
  peso (h+(m+3)) y=6+peso (h+(m+3)) (729*y)

instance (x h m w : Nat) : Decidable (Ensayo x h m w) := by unfold Ensayo; infer_instance

def Repite (x H m : Nat) := ∀ n,
    let h := H+4*(2^m*n)
    iterar (h+(m+3)) (punto h x)=iterar (h+(m+3)) (729*punto h x)

theorem girar_dos {x h : Nat} (ht : iterar h x≤2) (hx : 0<x) (c j : Nat) :
    iterar (h+4*j) (x+2^(h+4*j)*c) =
    iterar h (x+2^h*(c*9^j)) := by
  have hl : 0<iterar h x := by
    clear ht
    induction h generalizing x with
    | zero => exact hx
    | succ k ih => rw [iterar]; exact ih (by unfold T; split <;> omega)
  have hu : iterar (4*j) (iterar h x)=iterar h x ∧ peso (4*j) (iterar h x)=2*j := by
    rcases (show iterar h x=1 ∨ iterar h x=2 by omega) with hh|hh
    · rw [hh,(PruebaM.uno _).1,(PruebaM.uno _).2]
      omega
    rw [hh]
    have he := PruebaM.uno (1+4*j)
    rw [sumar,InicioTernario.peso_suma,show iterar 1 1=2 by decide,show peso 1 1=1 by decide] at he
    omega
  rw [trasladar,trasladar,sumar,InicioTernario.peso_suma,hu.1,hu.2,Nat.pow_add,
      Nat.pow_mul,Nat.mul_assoc,Nat.mul_comm _ c]

theorem repite {x h m i w : Nat} (hx : 0<x) (hv : Ensayo x h m w)
    (hi : Retiro.potencia (2^(m+3)) i=w) : Repite x (h+4*i) m := by
  obtain ⟨ha,hb,hc,hp⟩ := hv
  intro n
  let r := i+2^m*n
  have hr : 9^r%2^(m+3)=w := by
    have hs := Banda.periodo 1 r m
    have ht := Banda.periodo 1 i m
    rw [Nat.mul_one,Nat.mul_one,show r%2^m=i%2^m by unfold r; rw [Nat.add_mul_mod_self_left]] at hs
    rw [Nat.mul_one,Nat.mul_one] at ht
    rw [hs,←ht,←Retiro.potencia_mod,hi]
  have hg := Nat.mod_add_div (9^r) (2^(m+3))
  rw [hr] at hg
  have h1 := girar_dos ha hx 1 r
  have h2 := girar_dos hb (by omega) 729 r
  rw [Nat.mul_one,Nat.one_mul] at h1
  dsimp only
  unfold punto
  rw [show h+4*i+4*(2^m*n)=h+4*r by unfold r; omega,Nat.mul_add 729,Nat.mul_comm 729 (2^_),
      sumar,sumar (h+4*r),h1,h2,←sumar,←sumar,
      ←Nat.mul_left_comm 729,←Nat.mul_add 729,←hg,Nat.mul_add (2^h),←Nat.add_assoc x,
      ←Nat.mul_assoc (2^h),←Nat.pow_add,Nat.mul_add 729,Nat.mul_left_comm 729 (2^_),
      trasladar,trasladar,hc,hp,Nat.pow_add,Nat.mul_comm (3^6),Nat.mul_assoc]

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

theorem muestra1466 : Repite 1466 164 10 :=
  repite (h:=164) (i:=0) (w:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem muestra120 : Repite (2^120-1) 979 32 :=
  repite (h:=979) (i:=0) (w:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem muestra88 :
    Repite (27*2^120-88) 73404902976035293297684795498840063 117 :=
  repite (h:=1059) (i:=18351225744008823324421198874709751)
    (w:=992019865646787954628321287222200569)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms repite
#print axioms muestra1466
#print axioms muestra120
#print axioms muestra88
end FrecuenciaRama
