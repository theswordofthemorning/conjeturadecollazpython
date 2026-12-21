import PuenteEscala

namespace DosProgresiones
open Salidas Reinicios HormigasCasilla PuenteEscala
set_option maxHeartbeats 1500000

theorem encadena (j k a x b c : Nat) :
    fila (j+k) a (fila j a x b) c = fila j a x (b + 2^k*c) := by
  unfold fila
  rw [Nat.mul_add,Nat.mul_add,←Nat.add_assoc,Nat.pow_add,Nat.mul_assoc,
      Nat.mul_left_comm a (2^k)]

theorem desplaza (j k a x b c : Nat) :
    fila j a x (b+2^k*c) = fila j a x b + (2^(j+k)*a)*c := by
  rw [←encadena]
  unfold fila
  rw [←Nat.mul_assoc (2^(j+k)) a]

def plazo (j p : Nat) := 2*j+(2*((2*j+1)+(2*j+1)+p)+10)

theorem une {j p a x y : Nat} (ha : a%2=1) (hp : a≤2^p)
    (hx : x≤2^j*a) (hy : y≤2^j*a) :
    let l:=plazo j p
    let S:=2^l*a
    ∃ e f, fila j a x e ≤ S ∧ fila j a y f ≤ 2*S ∧
     ∀ q, let u:=fila j a x e + S*q
          let v:=fila j a y f + 2*S*q
          iterar l u=iterar (l+1) v ∧ peso l u=peso (l+1) v := by
  let l:=2*j
  let s:=l+1+(l+1)+p
  let n:=2*s
  obtain ⟨b,hb,bx⟩:=completa j x a j j ha (peso_cabe _ _) (by omega)
  obtain ⟨c,hc,cy⟩:=completa j y a (j+1) j ha (peso_cabe _ _) (by omega)
  let u:=fila j a x b
  let v:=fila j a y c
  have hu : u ≤ 2^l*a:=by rw [show l=j+j by unfold l;omega]; exact cota_fila hx hb
  have hv : v ≤ 2^(l+1)*a:=by rw [show l+1=j+(j+1) by unfold l;omega]; exact cota_fila hy hc
  have ku : peso l u=j:=by rw [show l=j+j by unfold l;omega]; exact bx
  have kv : peso (l+1) v=j:=by rw [show l+1=j+(j+1) by unfold l;omega]; exact cy
  have xu : iterar l u ≤ 2^s := Nat.le_trans (fila_alta hu hp)
    (Nat.pow_le_pow_right (by decide) (by unfold s; omega))
  have xv : iterar (l+1) v ≤ 2^s := fila_alta hv hp
  obtain ⟨r,hr,h⟩:=doble ha ku kv (talla xu xv)
  change ∃ e f, fila j a x e ≤ 2^(l+(n+10))*a ∧ fila j a y f ≤ 2*(2^(l+(n+10))*a) ∧ _
  have dos : 2^(l+1+(n+10))*a=2*(2^(l+(n+10))*a):=by
    rw [show l+1+(n+10)=l+(n+10)+1 by omega,Nat.pow_succ',Nat.mul_assoc]
  have f1 : fila j a x (b+2^j*r)=fila l a u r:= by
    rw [←encadena,show l=j+j by unfold l;omega]
  have f2 : fila j a y (c+2^(j+1)*r)=fila (l+1) a v r:=by
    rw [←encadena,show l+1=j+(j+1) by unfold l;omega]
  refine ⟨b+2^j*r,c+2^(j+1)*r,?_,?_,fun q => ?_⟩
  · rw [f1]; exact cota_fila hu hr
  · rw [f2,←dos]; exact cota_fila hv hr
  have e:=h q
  dsimp only at e
  generalize heq : 2*s = t at e
  have nt : t=n:=heq.symm
  rw [nt] at e
  rw [desplaza,desplaza,dos,show l+1+(n+10)=l+(n+10)+1 by omega,←f1,←f2] at e
  exact e

#print axioms une
end DosProgresiones
