/- Transferencia con margen uniforme en toda la clase del primer sitio. -/
import LongitudVisita
namespace Franjas.Simultanea
open Salidas Reinicios AlturaVecinas Capas Plazos Cuarta Escala
set_option maxHeartbeats 6000000

def Firme (n i J : Nat) :=
  ∃ j m b, j≤J ∧ j≤i ∧ 0<m ∧ 2000*m<1793*(n%2^i) ∧ 0<b ∧ 2000*b<1793*2^i ∧
    ∀ t, iterar j (m+b*t)=iterar i (n%2^i+2^i*t)

theorem normal {n i J : Nat} (v : Firme n i J) : Certificado n i J := by
  obtain ⟨j,m,b,y,a,t,u,f,c,z⟩ := v
  exact ⟨j,m,b,y,a,t,by omega,f,by omega,z⟩

theorem margen {r i a D W : Nat} (d : 0<D) (hr : 0<r)
    (e : 3^peso i r=D*a) (u : 2000*W*iterar i r<1793*D*r) :
    2000*(W*a)<1793*2^i := by
  have h := Nat.mul_le_mul_left (2000*W) (pendiente r i)
  rw [e] at h
  have v := Nat.mul_lt_mul_of_pos_left u (Nat.two_pow_pos i)
  apply (Nat.mul_lt_mul_left d).mp
  apply (Nat.mul_lt_mul_right hr).mp
  rw [show D*(2000*(W*a))*r=2000*W*(D*a*r) by ac_rfl,
      show D*(1793*2^i)*r=2^i*(1793*D*r) by ac_rfl]
  rw [Nat.mul_left_comm (2000*W) (2^i)] at h
  exact Nat.lt_of_le_of_lt h v

theorem factor {n i k : Nat} (e : n%2097152=1989627) (a : 21≤i) (u : k≤14) :
    ∃ d, 3^peso i (n%2^i)=3^k*3^d := by
  have b := (levantar (n:=n) (i:=21)).2
  rw [show 2^21=2097152 by decide,e,show peso 21 1989627=14 by decide] at b
  have t := pesoCrece (n:=n) a
  rw [(levantar (n:=n) (i:=i)).2] at t
  refine ⟨peso i (n%2^i)-k,?_⟩
  rw [←Nat.pow_add,Nat.add_sub_of_le (by omega)]

theorem uno (s : Nat) : iterar 1 (2*s+1)=3*s+2 := by
  rw [iterar,iterar]
  unfold T
  split <;> omega

theorem baja {n h i : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (u : 21≤i) (d : 25000*i<n%2^i) (t : iterar i n%3=2)
    (b : 500*iterar i n≤643*n) : Firme n i 1 := by
  let r := n%2^i
  let s := iterar i r/3
  have e := (residuo hn l).2.1
  obtain ⟨k,f⟩ := factor e u (by decide : 1≤14)
  change 3^peso i r=3*3^k at f
  have x : iterar i r=3*s+2 := by
    have := Quinto.igual e u (Nat.le_refl i)
    unfold s r; omega
  have g : 2000*2*iterar i r<1793*3*r := by
    have := escalar hn (Una.cociente81 l a (Nat.le_refl _)) b
    unfold r; omega
  have y := margen (by decide : 0<3) (by unfold r; omega : 0<r) f g
  refine ⟨1,2*s+1,2*3^k,by decide,by omega,by omega,?_,
    Nat.mul_pos (by decide) (Nat.pow_pos (by decide)),y,?_⟩
  · change 2000*(2*s+1)<1793*r; omega
  intro v
  change iterar 1 _=iterar i (r+2^i*v)
  rw [(alzar i r v).1,x,f,show 2*s+1+2*3^k*v=2*(s+3^k*v)+1 by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega,uno,Nat.mul_add,←Nat.mul_assoc]
  omega

theorem alta {n h i : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (u : 21≤i) (d : 25000*i<n%2^i) (t : iterar i n%81=47)
    (b : 1000000*iterar i n≤1512821*n) : Firme n i 4 := by
  let r := n%2^i
  let s := iterar i r/27
  have e := (residuo hn l).2.1
  obtain ⟨k,f⟩ := factor e u (by decide : 3≤14)
  change 3^peso i r=27*3^k at f
  have x : iterar i r=27*s+20 := by
    have := Quinto.igual e u (Nat.le_refl i)
    unfold s r; omega
  have g : 2000*16*iterar i r<1793*27*r := by
    have := escalar hn (Una.cociente81 l a (Nat.le_refl _)) b
    unfold r; omega
  have y := margen (by decide : 0<27) (by unfold r; omega : 0<r) f g
  refine ⟨4,16*s+11,16*3^k,by decide,by omega,by omega,?_,
    Nat.mul_pos (by decide) (Nat.pow_pos (by decide)),y,?_⟩
  · change 2000*(16*s+11)<1793*r; omega
  intro v
  change iterar 4 _=iterar i (r+2^i*v)
  rw [(alzar i r v).1,x,f,show 16*s+11+16*3^k*v=16*(s+3^k*v)+11 by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega,cuatro,Nat.mul_add,←Nat.mul_assoc]
  omega

#print axioms baja
#print axioms alta

theorem quinta {n h i : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (w : Quinto.Adelanto n i) : Firme n i 5 := by
  obtain ⟨s,k,x,p,_,_,_,v⟩ := Quinto.deCero hn l a w
  have f : 3^peso i (n%2^i)=81*3^k := by rw [p,Nat.pow_add,Nat.mul_comm]
  have d := VentanaLarga.comun hn l a (by decide : 4≤5) (by decide) w.1 w.2.2
  obtain ⟨u,_,_,b⟩ := Quinto.firma hn l a w
  have g : 2000*32*iterar i (n%2^i)<1793*81*(n%2^i) := by
    have := escalar hn (Una.cociente81 l a (Nat.le_refl _)) b
    omega
  have y := margen (by decide : 0<81) (by omega) f g
  exact ⟨5,32*s+7,32*3^k,by decide,by omega,by omega,by omega,
    Nat.mul_pos (by decide) (Nat.pow_pos (by decide)),y,v⟩

theorem ampliarFirme {n i j J : Nat} (a : j≤J) (v : Firme n i j) : Firme n i J := by
  obtain ⟨k,m,b,t,p⟩ := v
  exact ⟨k,m,b,Nat.le_trans t a,p⟩

theorem cuatroFirme {n h i : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (v : Visita n i 4) (e : ∀ j<i, ¬Visita n j 4) :
    25000*i<n%2^i ∧ Firme n i 4 := by
  have d := VentanaLarga.comun hn l a (Nat.le_refl 4) (by decide) v e
  by_cases s : Visita n i 1
  · have w : Primera n i := ⟨s,e⟩
    obtain ⟨u,_,t,lim,b|b⟩ := finalUno hn l a w
    · exact ⟨d,ampliarFirme (by decide : 1≤4) (baja hn l a (by omega) d t b)⟩
    exact ⟨d,alta hn l a (by omega) d b (by omega)⟩
  obtain ⟨k,hk,g,f,c,_⟩ := necesaria hn l a s v
  have ki : k=i := Nat.le_antisymm hk (Nat.le_of_not_lt fun p =>
    e k p (desdeMarca (Nat.le_refl k) c))
  subst k
  exact ⟨d,alta hn l a (by have := g.1; omega) d f.2.1 f.2.2⟩

theorem primerSitio {n h i J : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (u : 4≤J) (b : J≤15) (v : Visita n i J)
    (e : ∀ j<i, ¬Visita n j J) : 25000*i<n%2^i ∧ Firme n i J := by
  by_cases y : Visita n i 4
  · obtain ⟨d,p⟩ := cuatroFirme hn l a y (fun j g t => e j g (subir u t))
    exact ⟨d,ampliarFirme u p⟩
  have s : 5≤J := by
    by_cases w : J=4
    · subst J; exact (y v).elim
    omega
  have g : Quinto.Adelanto n i := ⟨(primerasVisitas hn l a).2.mpr (subir b v),y,
    fun j t z => e j t (subir s z)⟩
  exact ⟨VentanaLarga.comun hn l a u b v e,ampliarFirme s (quinta hn l a g)⟩

theorem elegir {n k J : Nat} (v : Visita n k J) : ∃ i≤k, Visita n i J ∧ ∀ j<i, ¬Visita n j J := by
  induction k with
  | zero => exact ⟨0,Nat.le_refl _,v,by intro j p; omega⟩
  | succ k ih =>
    by_cases c : Visita n k J
    · obtain ⟨i,p,f⟩ := ih c
      exact ⟨i,by omega,f⟩
    refine ⟨k+1,Nat.le_refl _,v,?_⟩
    rintro j s ⟨i,t,u⟩
    exact c ⟨i,by omega,u⟩

theorem todos {n i J : Nat} (v : Firme n i J) :
    ∃ j m b, j≤J ∧ j≤i ∧ ∀ t, 0<m+b*t ∧ 2000*(m+b*t)<1793*(n%2^i+2^i*t) ∧
        iterar j (m+b*t)=iterar i (n%2^i+2^i*t) := by
  obtain ⟨j,m,b,y,a,p,u,_,q,z⟩ := v
  refine ⟨j,m,b,y,a,fun t => ⟨by omega,?_,z t⟩⟩
  have e := Nat.mul_le_mul_right t (Nat.le_of_lt q)
  rw [Nat.mul_add,Nat.mul_add 1793,←Nat.mul_assoc 2000,←Nat.mul_assoc 1793]
  omega

theorem transferencia {n h k J : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : k≤h) (u : 4≤J) (b : J≤15) :
    (Visita n k J ↔ Afin n k J) ∧ (Visita n k J ↔ ∃ i≤k, Firme n i J) := by
  have f (v : Visita n k J) : ∃ i≤k, Firme n i J := by
    obtain ⟨i,p,m,e⟩ := elegir v
    exact ⟨i,p,(primerSitio hn l (by omega) u b m e).2⟩
  constructor
  · constructor
    · intro v
      obtain ⟨i,p,t⟩ := f v
      exact ⟨i,p,normal t⟩
    rintro ⟨i,p,t⟩
    obtain ⟨j,r,c,d,g,y⟩ := fisica t
    have pos : 0<r := by
      by_cases h0 : r=0
      · rw [h0,nula] at y; have := (l.1 i (by omega)).1; omega
      omega
    exact ⟨i,p,j,by omega,r,pos,g,y⟩
  refine ⟨f,?_⟩
  rintro ⟨i,p,t⟩
  obtain ⟨j,r,c,d,g,y⟩ := fisica (normal t)
  have pos : 0<r := by
    by_cases h0 : r=0
    · rw [h0,nula] at y; have := (l.1 i (by omega)).1; omega
    omega
  exact ⟨i,p,j,by omega,r,pos,g,y⟩

#print axioms primerSitio
#print axioms transferencia
#print axioms todos
end Franjas.Simultanea
