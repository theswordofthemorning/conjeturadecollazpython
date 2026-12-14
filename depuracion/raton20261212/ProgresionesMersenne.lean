/- Del parámetro libre a una progresión en el exponente. -/
import CompararAlturas
namespace PruebaM
open Salidas Copa

theorem logaritmo {m l w : Nat} (hw : w<2^l) :
    ∃ v, v<2^l ∧ ∀ t, ∃ q,
      9^(2^m*(v+2^l*t))=1+2^(m+3)*(w+2^l*q) := by
  have h8 : 8≤2^(m+3) := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤m+3 by omega)
  have h1 : 1+2^(m+3)*w < 2^(m+l+3) := by
    have h := Nat.mul_le_mul_left (2^(m+3)) (show w+1≤2^l from hw)
    rw [Nat.mul_add,Nat.mul_one,←Nat.pow_add,show m+3+l=m+l+3 by omega] at h
    omega
  have h2 : 1%8=(1+2^(m+3)*w)%8 := by
    rw [Nat.pow_add,Nat.mul_comm (2^m),Nat.mul_assoc,Nat.add_mul_mod_self_left]
  obtain ⟨i,r,hi,he⟩ := Banda.acotado (w:=1) (by decide) h2 h1
  rw [Nat.mul_one,show m+l+3=m+3+l by omega,Nat.pow_add 2 (m+3) l,Nat.mul_assoc,
      Nat.add_assoc,←Nat.mul_add] at he
  have hd : 2^m ∣ i := by
    apply Retiro.orden
    rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨v,rfl⟩ := hd
  rw [Nat.pow_add] at hi
  have hv := Nat.lt_of_mul_lt_mul_left hi
  refine ⟨v,hv,?_⟩
  intro t
  have hp := Banda.periodo 1 (2^m*(v+2^l*t)) (m+l)
  rw [Nat.mul_one,Nat.mul_one,Nat.pow_add 2 m l,Nat.mul_mod_mul_left,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv,he,Nat.mul_add (2^(m+3)),
      ←Nat.mul_assoc,←Nat.pow_add,show m+3+l=m+l+3 by omega,←Nat.add_assoc,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h1] at hp
  refine ⟨9^(2^m*(v+2^l*t))/2^(m+l+3),?_⟩
  have hg := Nat.mod_add_div (9^(2^m*(v+2^l*t))) (2^(m+l+3))
  rw [hp,show 2^(m+l+3)=2^(m+3)*2^l by rw [←Nat.pow_add, show m+3+l=m+l+3 by omega],
      Nat.mul_assoc (2^(m+3)),Nat.add_assoc,←Nat.mul_add] at hg
  rw [←Nat.pow_add,show m+3+l=m+l+3 by omega] at hg
  exact hg.symm

#print axioms logaritmo

theorem levantar {n a h s : Nat} (hn : 9^n=1+2^h*s) :
    Z (a+2*n)=Z a+2^h*(3^a*s) := by
  have hp := suma_uno (a+2*n)
  rw [Nat.pow_add,Nat.pow_mul,show 3^2=9 by decide,hn,Nat.mul_add,Nat.mul_one,
    Nat.mul_left_comm (3^a) (2^h)] at hp
  have := suma_uno a
  omega

theorem progresion (c d m : Nat) :
    ∃ l v, l≤16*d+22*m+118 ∧ v<2^l ∧ ∀ t,
      let n := 2^m*(v+2^l*t)
      iterar (m+3+l) (Z (c+2*n))=iterar (m+3+l) (Z (c+d+2*n)) := by
  have h1 : Z c+1=3^0*3^c := by simp [suma_uno]
  have h2 : Z (c+d)+1=3^d*3^c := by rw [suma_uno,Nat.add_comm,Nat.pow_add]
  obtain ⟨l,w,hl,hw,hg⟩ := Dirigir.prolongar (C:=3^c) (G:=d)
    h1 (by decide) h2 (by decide) (by rw [Nat.pow_mod]; simp) (by omega) (by omega) (m+3)
  obtain ⟨v,hv,hh⟩ := logaritmo (m:=m) hw
  refine ⟨l,v,by omega,hv,?_⟩
  intro t n
  obtain ⟨q,hq⟩ := hh t
  rw [levantar (a:=c) hq,levantar (a:=c+d) hq]
  have he := hg q
  rw [Nat.pow_zero,Nat.one_mul,←Nat.pow_add,Nat.add_comm d c] at he
  exact he

theorem nueves_progresion (n m : Nat) :
    ∃ l v, l≤22*m+182 ∧ v<2^l ∧ ∀ t,
      let j := n+2^m*(v+2^l*t)
      iterar (m+3+l) (Z (32+2*j))=iterar (m+3+l) (Z (36+2*j)) := by
  obtain ⟨l,v,hl,hv,he⟩ := progresion (32+2*n) 4 m
  refine ⟨l,v,by omega,hv,?_⟩
  intro t j
  have hh := he t
  dsimp only at hh
  rw [show 32+2*j=32+2*n+2*(2^m*(v+2^l*t)) by unfold j; omega,
    show 36+2*j=32+2*n+4+2*(2^m*(v+2^l*t)) by unfold j; omega]
  exact hh

#print axioms progresion
#print axioms nueves_progresion

open PuentesP SieteRelojes

theorem en_y (n m : Nat) :
    ∃ l v, l≤22*m+182 ∧ v<2^l ∧ ∀ t,
      let j := n+2^m*(v+2^l*t)
      let y := Nucleo 16180 (9^j)
      iterar (54+(m+3+l)) y=iterar (54+(m+3+l)) (destino y 1) := by
  obtain ⟨l,v,hl,hv,he⟩ := nueves_progresion n m
  refine ⟨l,v,hl,hv,?_⟩
  intro t j y
  obtain ⟨ha,hb⟩ := cortes (t:=9^j) (show Fila 16180 54 32 1 36 by decide +kernel)
    (Nat.pow_pos (by decide))
  change iterar 54 y=Sitio 1 32 (9^j) at ha
  change iterar 54 (destino y 1)=Sitio 1 36 (9^j) at hb
  rw [sumar,sumar 54 _ (destino y 1),ha,hb]
  have hh : 9^j=3^(2*j) := by rw [Nat.pow_mul]
  unfold Sitio
  rw [hh,←Nat.pow_add,←Nat.pow_add]
  exact he t

theorem toda_altura (k : Nat) (hk : 5≤k) :
    ∃ l v, l≤22*k+138 ∧ v<2^l ∧ ∀ t,
      let b := 2^(k-2)*(2*(v+2^l*t)+1)
      (∃ z, Z b=2^k*z ∧ z%2=1) ∧ iterar (k+1+l) (Z b)=iterar (k+1+l) (Z (b-4)) := by
  obtain ⟨l,v,hl,hv,he⟩ := progresion (2^(k-2)-4) 4 (k-2)
  refine ⟨l,v,by omega,hv,?_⟩
  intro t b
  have hb : 8≤2^(k-2) := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤k-2 by omega)
  have hh : b=2^(k-2)+2*(2^(k-2)*(v+2^l*t)) := by
    unfold b
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 2,Nat.add_comm]
  constructor
  · obtain ⟨z,hz,ho⟩ := altura_exacta (k-3) (v+2^l*t)
    rw [show k-3+1=k-2 by omega,show k-3+3=k by omega] at hz
    exact ⟨z,by unfold Z b; rw [hz,Nat.add_sub_cancel],ho⟩
  have hg := he t
  dsimp only at hg
  rw [show k-2+3=k+1 by omega,show 2^(k-2)-4+4+2*(2^(k-2)*(v+2^l*t))=b by omega,
      show 2^(k-2)-4+2*(2^(k-2)*(v+2^l*t))=b-4 by omega] at hg
  exact hg.symm

#print axioms en_y
#print axioms toda_altura

def coste : Nat → Nat → Nat
  | 0, m => m
  | d+1, m => 23*coste d m+134

theorem anidar (c m l v w r t : Nat) :
    c+2*(2^m*(v+2^l*(w+2^r*t)))=
      c+2*(2^m*v)+2*(2^(m+l)*(w+2^r*t)) := by
  rw [Nat.pow_add,Nat.mul_assoc (2^m) (2^l),Nat.mul_add (2^m) v,Nat.mul_add 2,Nat.add_assoc]

theorem juntos (c m D : Nat) :
    ∃ l v, m+l≤coste D m ∧ v<2^l ∧ ∀ t,
      let b := c+2*(2^m*(v+2^l*t))
      ∀ d, d≤D → iterar (m+3+l) (Z b)=iterar (m+3+l) (Z (b+d)) := by
  induction D with
  | zero =>
    refine ⟨0,0,Nat.le_refl _,by decide,?_⟩
    intro t b d hd
    simp only [show d=0 by omega,Nat.add_zero]
  | succ D ih =>
    obtain ⟨l,v,hl,hv,hh⟩ := ih
    obtain ⟨r,w,hr,hw,he⟩ := progresion (c+2*(2^m*v)+D) 1 (m+l)
    refine ⟨l+r,v+2^l*w,?_,?_,?_⟩
    · rw [coste]
      omega
    · have ht := Nat.mul_le_mul_left (2^l) (show w+1≤2^r from hw)
      rw [Nat.mul_add,Nat.mul_one,←Nat.pow_add] at ht
      omega
    intro t b d hd
    have hb : b=c+2*(2^m*(v+2^l*(w+2^r*t))) := by
      unfold b
      rw [Nat.pow_add,Nat.mul_assoc (2^l),Nat.add_assoc v,←Nat.mul_add]
    have ha (i : Nat) (hi : i≤D) :
        iterar (m+3+(l+r)) (Z b)=iterar (m+3+(l+r)) (Z (b+i)) := by
      have hp := hh (w+2^r*t) i hi
      rw [hb,←Nat.add_assoc (m+3),sumar,sumar (m+3+l) r (Z (_+i)),hp]
    by_cases hs : d≤D
    · exact ha d hs
    rw [ha D (Nat.le_refl D)]
    have ht := he t
    dsimp only at ht
    rw [anidar] at hb
    rw [show m+l+3+r=m+3+(l+r) by omega,
        show c+2*(2^m*v)+D+2*(2^(m+l)*(w+2^r*t))=b+D by omega,
        show c+2*(2^m*v)+D+1+2*(2^(m+l)*(w+2^r*t))=b+d by omega] at ht
    exact ht

#print axioms juntos

theorem bloque (c m D : Nat) (hc : 0<c) :
    ∃ l v, m+l≤coste D m ∧ v<2^l ∧ ∀ t,
      let b := c+2*(2^m*(v+2^l*t))
      0<b ∧ ∃ y, ∀ d, d≤D →
        iterar (b+d+(m+3+l)) (M (b+d))=y ∧
        (4≤b → iterar (b+d+4+(m+3+l)) (X (b+d+4))=y) := by
  obtain ⟨l,v,hl,hv,he⟩ := juntos c m D
  refine ⟨l,v,hl,hv,?_⟩
  intro t b
  refine ⟨by unfold b; omega,iterar (m+3+l) (Z b),?_⟩
  intro d hd
  have ha : iterar (m+3+l) (Z (b+d))=iterar (m+3+l) (Z b) := (he t d hd).symm
  constructor
  · rw [sumar,cima,ha]
  intro hb
  rw [sumar,cima88 (by omega),Nat.add_sub_cancel,ha]

#print axioms bloque
end PruebaM
