/- Paso de los mínimos binarios a los mínimos con dos relojes sin usar Rhin. -/
import MargenFinito
namespace SeparacionP
open Salidas TresUnos PositivasP SieteRelojes PruebaM

theorem banda {n x : Nat} (hc : iterar n x=1 ∨ iterar n x=2) (i : Nat) :
    i≤2*peso i x+n+1 ∧ 2*peso i x≤i+n+1 := by
  have hh := Dirigir.peso_le n x
  by_cases hi : i≤n
  · have := Dirigir.peso_le i x
    omega
  rcases hc with he|he
  · have := (fase he (by omega : n≤i)).2
    omega
  have hv : iterar (n+1) x=1 := by rw [sumar,he]; decide
  have := (fase hv (by omega : n+1≤i)).2
  rw [InicioTernario.peso_suma,he,show peso 1 2=0 by decide] at this
  omega

theorem banda_vecino {n x i m k : Nat} (hc : iterar n x=1 ∨ iterar n x=2)
    (hi : i≤m+k) (v : Nat) :
    i≤2*peso i (x+2^m*v)+n+k+1 ∧ 2*peso i (x+2^m*v)≤i+n+k+1 := by
  let j := min i m
  have hj : j≤m := Nat.min_le_right _ _
  have hw : peso j (x+2^m*v)=peso j x := by
    rw [show 2^m=2^j*2^(m-j) by rw [←Nat.pow_add,Nat.add_sub_of_le hj],
      Nat.mul_assoc,Transporte.peso_correr]
  have hp := InicioTernario.peso_suma j (i-j) (x+2^m*v)
  rw [show j+(i-j)=i by unfold j; omega,hw] at hp
  have := Dirigir.peso_le (i-j) (iterar j (x+2^m*v))
  have := banda hc j
  have : i-j≤k := by unfold j; omega
  omega

theorem sincronizar {x n m k v i j d : Nat} (hx : 0<x) (hc : EnCiclo x n) (hn : n+k≤990)
    (hl : 32768*(2^(m+k)*destino x 7)<3^m*v)
    (hd : d≤7) (hi : i≤m+k) (hj : j≤m+k)
    (he : iterar i (x+2^m*v)=iterar j (destino (x+2^m*v) d)) :
    i=j ∧ peso i (x+2^m*v)=peso j (destino (x+2^m*v) d)+2*d := by
  obtain ⟨_,ha⟩ := rama hx (Nat.zero_le 7) hi v
  rw [Dirigir.destino_cero,Nat.mul_zero,Nat.add_zero,he] at ha
  obtain ⟨_,hb⟩ := rama hx hd hj v
  have ho := hc 0 (by decide)
  rw [Dirigir.destino_cero] at ho
  have h1 := banda_vecino ho hi v
  have h2 := banda_vecino (hc d hd) hj (9^d*v)
  rw [←Nat.mul_left_comm (9^d) (2^m),←Dirigir.desplazar] at h2
  have ht := distancia (a:=m+k-i) (b:=m+k-j) (p:=peso i (x+2^m*v))
    (q:=peso j (destino (x+2^m*v) d)+2*d) (by omega) (by omega)
  rcases ht with h|h|h
  · exact False.elim (excluir (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) h ha hb hl)
  · exact False.elim (excluir (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) h hb ha hl)
  obtain ⟨ht,hp⟩ := Fuego.exponentes h
  exact ⟨by omega,hp⟩

#print axioms sincronizar


theorem propagar {x n k : Nat} (h : 32768*(2^(n+k)*destino x 7)<3^n)
    (s : Nat) : 32768*(2^(n+s+k)*destino x 7)<3^(n+s) := by
  rw [show n+s+k=n+k+s by omega,Nat.pow_add 2 (n+k) s,Nat.pow_add 3 n s,Nat.mul_right_comm (2^(n+k)),
    ←Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) s))

theorem minimo_ciclo {x n k C : Nat} (hx : 0<x) (hc : C%2=1)
    (he : EnCiclo x n) (hn : n+k≤990) (hb : Borde x n k)
    (hl : 32768*(2^(n+k)*destino x 7)<3^n) (r : Nat) : Primero x (n+2*r) C k := by
  refine ⟨?_,opcion_encuentro hc ((repetir he _ r).mpr ((calcular _ _ _).mp hb.2))⟩
  rintro t ht ⟨d,i,j,hd,hu,hi,hj,h⟩
  have hv := Nat.mul_pos (by omega : 0<C) ht
  obtain ⟨hij,hp⟩ := sincronizar hx he hn (Nat.lt_of_lt_of_le (propagar hl (2*r))
    (Nat.le_mul_of_pos_right _ hv)) hu hi hj h
  subst j
  exact hb.1 ((calcular _ _ _).mpr ((repetir he k r).mp
    ⟨C*t,d,hd,hu,(dividir _ _ _ _ _).mp (prolongar hi h hp)⟩))

set_option exponentiation.threshold 1000
theorem minimo2828 {C m : Nat} (hc : C%2=1) (hm : 148≤m) : Primero 2828 m C 9 := by
  rcases (show m=148+2*((m-148)/2) ∨ m=149+2*((m-148)/2) by omega) with h|h <;> rw [h]
  · exact minimo_ciclo (by decide) hc (ciclos pequeno) (by decide) par2828 (by decide) _
  exact minimo_ciclo (by decide) hc (siguiente (ciclos pequeno)) (by decide) impar2828 (by decide) _

theorem minimoY {C m : Nat} (hc : C%2=1) (hm : 872≤m) : Primero (Y 12) m C (20+m%2) := by
  rcases (show m=872+2*((m-872)/2) ∨ m=873+2*((m-872)/2) by omega) with h|h
  · rw [show m%2=0 by omega,h]
    exact minimo_ciclo (by decide) hc (ciclos doce) (by decide) parY (by decide) _
  rw [show m%2=1 by omega,h]
  exact minimo_ciclo (by decide) hc (siguiente (ciclos doce)) (by decide) imparY (by decide) _

#print axioms minimo_ciclo
#print axioms minimo2828
#print axioms minimoY
end SeparacionP
