/- Dos o más tramos de coste tres en una cadena de longitud ocho. -/
import NueveEnlace
namespace OchoEnlace
open Salidas TresUnos EnlaceInterior DiecisieteEnlace NueveEnlace

def cortos : List Nat → Nat
  | [] => 0
  | j::L => (if j=35 ∨ j=46 then 1 else 0)+cortos L

theorem contar {L : List Nat} {J R : Nat} (s : Suma L J R) :
    11*R+4*L.length≤7*J+cortos L := by
  induction s with
  | fin => simp [cortos]
  | paso l p _ ih =>
    obtain ⟨u,v⟩ := CosteEnlace.coste l p
    rw [List.length_cons,cortos]
    split <;> omega

theorem hay {L : List Nat} (g : 0<cortos L) : ∃ i ∈ L, i=35 ∨ i=46 := by
  induction L with
  | nil => simp [cortos] at g
  | cons i l ih =>
    rw [cortos] at g
    split at g
    · next q => exact ⟨i,by simp,q⟩
    obtain ⟨j,m,p⟩ := ih (by omega)
    exact ⟨j,List.mem_cons_of_mem _ m,p⟩

theorem reducir {h k a e t c g : Nat} {L : List Nat} (v : 20≤h)
    (r : Lista h k a e t c g L) (u : L.sum≤400) (b : 8≤L.length) :
    h≤35 ∧ 2≤cortos L := by
  obtain ⟨x,y,l,_,t1,s,p,d⟩ := extremos r
  rw [Nat.pow_succ'] at t1
  have base : 1048576≤2^h := Nat.pow_le_pow_right (by decide : 0<2) v
  obtain ⟨q,A,P,_⟩ := rigido x y base l (s (by omega)) t1 p u
  obtain ⟨z,B,E⟩ := pesos v r u
  rw [show q=z by omega] at P
  have w := (DiecisieteEnlace.contar B u).1
  have := poco (by omega) u P
  have := contar B
  have f : 2≤cortos L := by omega
  obtain ⟨i,m,o⟩ := hay (L:=L) (by omega)
  have := d i m
  exact ⟨by omega,f⟩

theorem siete {h k a e t c g : Nat} {L : List Nat} (v : 36≤h)
    (r : Lista h k a e t c g L) (u : L.sum≤400) : L.length≤7 := by
  by_cases b : 8≤L.length
  · have := (reducir (by omega) r u b).1
    omega
  omega

#print axioms contar
#print axioms reducir
#print axioms siete
end OchoEnlace
