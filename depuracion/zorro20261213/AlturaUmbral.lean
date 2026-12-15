/- Dos reglas de Fase 3 para levantar una visita y para decidir
   los umbrales de altura sin redondeo en la ventana de la ruta. -/
import UmbralUno
namespace Franjas.Umbral
open Salidas Reinicios AlturaVecinas Capas Plazos Escala
set_option maxHeartbeats 5000000

theorem cifras {n h i m b l : Nat} (hn : 0<n) (g : Llega n n (n+1) 0 0 h)
    (a : i≤h) (e : Primera n i) (f : Linea n i m b) (ll : l≤i)
    (v : i*2^i<3*(n%2^l)*(2^i-b)) : Afin n i 1 := by
  have y := f.2.2.2.2.2.2.1
  apply (exacto hn g a e f).mpr
  apply Nat.lt_of_not_ge
  intro neg
  have c := Nat.lt_of_lt_of_le v (Nat.mul_le_mul_right (2^i-b)
    (Nat.mul_le_mul_left 3 (masCifras (n:=n) ll)))
  have t := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ neg)) y
  rw [←Nat.mul_assoc,←Nat.mul_assoc (3*(n%2^i))] at t
  have z := Nat.le_of_mul_le_mul_right t (by
    have := Escala.minimo (residuo hn g).2.1 (by have := (datos hn g a e).1; omega : 21≤i)
    omega)
  rw [Nat.sub_mul] at z
  rw [Nat.mul_sub] at c
  omega

theorem compara {n h j u v : Nat} (l : Llega n n (n+1) 0 0 h) (a : j≤h)
    (_hn : 0<n) (_hv : 0<v) (alto : u*n≤v*iterar j n)
    (pequeno : v*3^peso j n < u*2^j)
    {G : Nat} (brecha : (G+1)*(v*3^peso j n)≤G*(u*2^j))
    (c : (G+1)*j<3*n) : False := by
  have b := costo (r:=n) (i:=j) (fun k h => (l.1 k (by omega)).1)
  have t : (3*n-j)*(u*2^j*n) ≤ 3*n*(v*3^peso j n*n) := by
    calc
      _ = (3*n-j)*(2^j*(u*n)) := by ac_rfl
      _ ≤ (3*n-j)*(2^j*(v*iterar j n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ alto)
      _ = v*((3*n-j)*(2^j*iterar j n)) := by ac_rfl
      _ ≤ v*(3*n*(3^peso j n*n)) := Nat.mul_le_mul_left _ b
      _ = _ := by ac_rfl
  have := (Escala.margen brecha t (by omega) c).1
  omega

theorem alturaMinima (rh : Separacion) {n h j : Nat} (hn : 0<n)
    (l : Llega n n (n+1) 0 0 h) (a : j≤h) (u : 3≤j)
    (tam : (j^14+1)*j<3*n) : 2^j<3^peso j n := by
  have distinto : 3^peso j n≠2^j := by
    have impar : 3^peso j n%2=1 := by rw [Nat.pow_mod]; simp
    rw [show 2^j=2*2^(j-1) by rw [←Nat.pow_succ',show (j-1).succ=j by omega]]
    omega
  apply Nat.lt_of_not_ge
  intro y
  have f := separarDos rh (by omega) (Nat.lt_of_le_of_ne y distinto)
  apply compara (u:=1) (v:=1) l a hn (by decide) (by simpa using (l.1 j a).1)
    (by simpa using Nat.lt_of_le_of_ne y distinto) _ tam
  simpa using f

theorem sinVisita (rh : Separacion) {n h j : Nat} (hn : 0<n)
    (l : Llega n n (n+1) 0 0 h) (a : j≤h) (u : 3≤j)
    (tam : (j^14+1)*j<3*n) (t : iterar j n%3=2)
    (no : ¬Visita n j 1) : 3*2^j<2*3^peso j n := by
  have w := alturaMinima rh hn l a u tam
  have alto : 3*n≤2*iterar j n := by
    apply Nat.le_of_not_lt
    intro lt
    exact no ⟨j,Nat.le_refl _,1,by omega,2*(iterar j n/3)+1,by omega,by omega,
      by rw [Simultanea.uno]; omega⟩
  have p : 1≤peso j n := by
    by_cases f : peso j n=0
    · rw [f,Nat.pow_zero] at w; have := Nat.two_pow_pos j; omega
    omega
  have ej : 2^j=2*2^(j-1) := by rw [←Nat.pow_succ',show (j-1).succ=j by omega]
  have ep : 3^peso j n=3*3^(peso j n-1) := by
    rw [←Nat.pow_succ',show (peso j n-1).succ=peso j n by omega]
  apply Nat.lt_of_not_ge
  intro y
  rw [ej,ep] at y
  have impar : 3^(peso j n-1)%2=1 := by rw [Nat.pow_mod]; simp
  have par : 2^(j-1)%2=0 := by
    rw [show 2^(j-1)=2*2^(j-2) by rw [←Nat.pow_succ',show (j-2).succ=j-1 by omega]]; omega
  have f := separarDos rh (by omega : 2≤j-1)
    (by omega : 3^(peso j n-1)<2^(j-1))
  have c := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right j
    (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.sub_le j 1) 14) 1)) tam
  apply compara l a hn (by decide) alto (by rw [ej,ep]; omega) _ c
  rw [ep,ej,show 2*(3*3^(peso j n-1))=6*3^(peso j n-1) by omega,
    show 3*(2*2^(j-1))=6*2^(j-1) by omega,Nat.mul_left_comm _ 6,Nat.mul_left_comm _ 6]
  exact Nat.mul_le_mul_left _ f

#print axioms cifras
#print axioms alturaMinima
#print axioms sinVisita
end Franjas.Umbral
