/- Relojes independientes y el estado de las órbitas tras los m bits comunes. -/
import MargenSeparacion

namespace SeparacionP
open Salidas TresUnos SieteRelojes PositivasP

def Par (k a b p q : Nat) :=
  ∃ u w, u≤k ∧ w≤k ∧ u+p=w+q ∧ 3^u*a≤3^w*b+3^k ∧ 3^w*b≤3^u*a+3^k

def Estado (x m k : Nat) := ∃ d, 1≤d ∧ d≤7 ∧
  Par k (iterar m x) (iterar m (destino x d)) (peso m x) (peso m (destino x d)+2*d)

def Alineado (k a b p q v : Nat) :=
    let A := a+3^p*v
    let B := b+3^q*v
    iterar k A=iterar k B ∧ peso k A+p=peso k B+q

def Local (x m k v : Nat) := ∃ d, 1≤d ∧ d≤7 ∧
  Alineado k (iterar m x) (iterar m (destino x d)) (peso m x) (peso m (destino x d)+2*d) v

theorem prolongar {x d i h : Nat} (hi : i≤h) (he : iterar i x=iterar i (destino x d))
    (hp : peso i x=peso i (destino x d)+2*d) :
    iterar h x=iterar h (destino x d) ∧ peso h x=peso h (destino x d)+2*d := by
  rw [←Nat.add_sub_of_le hi,sumar,sumar i (h-i) (destino x d),
    InicioTernario.peso_suma,InicioTernario.peso_suma i (h-i) (destino x d),he,hp]
  exact ⟨rfl,by omega⟩

theorem dividir (x d m k v : Nat) :
    let y := x+2^m*v
    (iterar (m+k) y=iterar (m+k) (destino y d) ∧ peso (m+k) y=peso (m+k) (destino y d)+2*d) ↔
    Alineado k (iterar m x) (iterar m (destino x d)) (peso m x) (peso m (destino x d)+2*d) v := by
  dsimp only [Alineado]
  rw [sumar,sumar m k (destino _ _),InicioTernario.peso_suma,
    InicioTernario.peso_suma m k (destino _ _),Dirigir.desplazar,
    Nat.mul_left_comm (9^d) (2^m),Transporte.peso_correr,Transporte.peso_correr,
    trasladar,trasladar,Nat.pow_add, Nat.pow_mul, show 3^2=9 by decide, Nat.mul_assoc]
  exact and_congr_right fun _ => by omega

theorem local_encuentro {x m k v : Nat} (h : Local x m k v) :
    Encuentro (x+2^m*v) (m+k) := by
  obtain ⟨d,hd,hu,hl⟩ := h
  exact ⟨d,m+k,m+k,hd,hu,Nat.le_refl _,Nat.le_refl _,((dividir x d m k v).mpr hl).1⟩

theorem criterio {x m k v D : Nat} (hx : 0<x) (hs : Separados (m+k+14) D)
    (hl : D*(2^(m+k)*destino x 7)<3^m*v) :
    Encuentro (x+2^m*v) (m+k) ↔ Local x m k v := by
  refine ⟨?_,local_encuentro⟩
  rintro ⟨d,i,j,hd,hu,hi,hj,he⟩
  obtain ⟨hij,hp⟩ := separar hx hu hi hj hs hl he
  subst j
  exact ⟨d,hd,hu,(dividir _ _ _ _ _).mp (prolongar hi he hp)⟩

theorem medir {k a b p q v : Nat} (hl : Alineado k a b p q v) :
    Par k a b p q := by
  obtain ⟨he,hp⟩ := hl
  let u := peso k (a+3^p*v)
  let w := peso k (b+3^q*v)
  refine ⟨u,w,Dirigir.peso_le _ _,Dirigir.peso_le _ _,hp,?_⟩
  have ha := Dirigir.producto k (a+3^p*v)
  have hb := Dirigir.producto k (b+3^q*v)
  rw [he,Nat.mul_add,←Nat.mul_assoc (3^_) (3^p),←Nat.pow_add,hp] at ha
  rw [Nat.mul_add,←Nat.mul_assoc (3^_) (3^q),←Nat.pow_add] at hb
  unfold u w
  omega

theorem necesario {x m k v D : Nat} (hx : 0<x) (hs : Separados (m+k+14) D)
    (hl : D*(2^(m+k)*destino x 7)<3^m*v)
    (he : Encuentro (x+2^m*v) (m+k)) : Estado x m k := by
  obtain ⟨d,hd,hu,h⟩ := (criterio hx hs hl).mp he
  exact ⟨d,hd,hu,medir h⟩

#print axioms criterio
#print axioms necesario


theorem ordenar {k a b p q C : Nat} (h : Par k a b p q) (hle : p≤q) (hc : C%2=1) :
    ∃ t r, 0<t ∧ r≤16*k+10 ∧
      iterar r (a+3^p*(C*t))=iterar r (b+3^q*(C*t)) := by
  obtain ⟨u,w,hu,hw,he,hl,hr⟩ := h
  let g := q-p
  have hg : g≤k := by unfold g; omega
  have ho : (3^p*C)%2=1 := by rw [Nat.mul_mod,Nat.pow_mod,hc]; simp
  have ha : 3^w*(3^g*a)≤3^w*(b+3^k) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,show w+g=u by unfold g; omega,Nat.mul_add]
    exact Nat.le_trans hl (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) _)
  have hb : 3^w*b≤3^w*(3^g*a+3^k) := by
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.pow_add,show w+g=u by unfold g; omega]
    exact Nat.le_trans hr (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) _)
  have ha' := Nat.le_of_mul_le_mul_left ha (Nat.pow_pos (by decide))
  have hb' := Nat.le_of_mul_le_mul_left hb (Nat.pow_pos (by decide))
  have ht : Dirigir.Cerca (2^(2*k+1)) (3^g) a b := by
    have := Nat.pow_le_pow_left (by decide : 3≤2^2) k
    have := Nat.pow_le_pow_right (by decide : 0<3) hg
    unfold Dirigir.Cerca
    rw [Nat.pow_succ,Nat.pow_mul]
    omega
  obtain ⟨r,z,hz,_,hj⟩ := Dirigir.dirigir _ _ _ _ _ ho ht
  refine ⟨z+2^r*1,r,by have := Nat.two_pow_pos r; omega,by omega,?_⟩
  have hh := hj 1
  rw [←Nat.mul_assoc (3^g) (3^p),←Nat.pow_add,show g+p=q by unfold g; omega,
    Nat.mul_assoc,Nat.mul_assoc (3^q)] at hh
  exact hh

theorem reunir {k a b p q C : Nat} (h : Par k a b p q) (hc : C%2=1) :
    ∃ t r, 0<t ∧ r≤16*k+10 ∧
      iterar r (a+3^p*(C*t))=iterar r (b+3^q*(C*t)) := by
  by_cases hp : p≤q
  · exact ordenar h hp hc
  obtain ⟨u,w,hu,hw,he,hl,hr⟩ := h
  obtain ⟨t,r,ht,hk,hj⟩ := ordenar ⟨w,u,hw,hu,he.symm,hr,hl⟩ (by omega : q≤p) hc
    (k:=k) (a:=b) (b:=a)
  exact ⟨t,r,ht,hk,hj.symm⟩

theorem suficiente {x m k C : Nat} (h : Estado x m k) (hc : C%2=1) :
    ∃ t, 0<t ∧ Encuentro (x+2^m*(C*t)) (m+(16*k+10)) := by
  obtain ⟨d,hd,hu,hl⟩ := h
  obtain ⟨t,r,ht,hr,he⟩ := reunir hl hc
  refine ⟨t,ht,d,m+r,m+r,hd,hu,Nat.add_le_add_left hr m,Nat.add_le_add_left hr m,?_⟩
  rw [sumar,sumar m r (destino _ _),Dirigir.desplazar,Nat.mul_left_comm (9^d) (2^m),
    trasladar,trasladar]
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_assoc (3^_)] at he
  exact he

#print axioms suficiente
end SeparacionP
