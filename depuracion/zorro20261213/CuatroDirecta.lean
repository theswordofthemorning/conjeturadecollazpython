/- En la progresión de 29, una visita de cuatro impares funciona en
   cada padre hasta la última longitud permitida por su pendiente. -/
import CorteExacto
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 2800000
attribute [local irreducible] iterar peso T

-- Índice por peso físico a los 16 pasos.
def umbral29 : Nat → Nat
  | 11 => 35
  | 12 => 33
  | 13 => 30
  | 14 => 27
  | 15 => 25
  | _ => 22

theorem tablaUmbral {w : Nat} (lo : 11≤w) (hi : w≤16) :
    100*(16*3^(w+(umbral29 w-1)+2)) ≤ 99*2^(45+(umbral29 w-1)) ∧
    2^(45+umbral29 w)<16*3^(w+umbral29 w+2) := by
  have o : w=11 ∨ w=12 ∨ w=13 ∨ w=14 ∨ w=15 ∨ w=16 := by omega
  rcases o with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem menorUmbral {w s : Nat} (lo : 11≤w) (hi : w≤16) (h : s<umbral29 w) :
    100*(16*3^(w+s+2)) ≤ 99*2^(45+s) := by
  let d := umbral29 w-1-s
  have e : umbral29 w-1=s+d := by unfold d; omega
  have b := (tablaUmbral lo hi).1
  rw [e,show w+(s+d)+2=w+s+2+d by omega,←Nat.add_assoc,
      Nat.pow_add 3 _ d,Nat.pow_add 2 _ d,←Nat.mul_assoc 16,←Nat.mul_assoc 100,←Nat.mul_assoc 99] at b
  have l := Nat.mul_le_mul_left (100*(16*3^(w+s+2))) (Nat.pow_le_pow_left (by decide : 2≤3) d)
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans l b) (Nat.two_pow_pos d)

theorem mayorUmbral {w s : Nat} (lo : 11≤w) (hi : w≤16) (h : umbral29 w≤s) :
    2^(45+s)<16*3^(w+s+2) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have b := Nat.mul_lt_mul_of_pos_right (tablaUmbral lo hi).2 (Nat.two_pow_pos d)
  have l := Nat.mul_le_mul_left (16*3^(w+umbral29 w+2)) (Nat.pow_le_pow_left (by decide : 2≤3) d)
  rw [show w+(umbral29 w+d)+2=w+umbral29 w+2+d by omega,
      ←Nat.add_assoc 45, Nat.pow_add 2 _ d,Nat.pow_add 3 _ d,←Nat.mul_assoc 16]
  exact Nat.lt_of_lt_of_le b l

theorem tamanoCuatro {s d q t n m : Nat} (sd : s=9+d)
    (x : iterar 16 n+1=2^s*q) (b : 3^d*q=288248217+2^29*t)
    (m4 : m+1=16*(95111+3^11*t)) (lo : 11≤peso 16 n)
    (h : s<umbral29 (peso 16 n)) : m<n := by
  have a : 2^29*m≤16*(3^(s+2)*q) := by
    rw [show s+2=11+d by omega,Nat.pow_add,Nat.mul_assoc,b]
    omega
  have c := (errorPares 16 n).1
  rw [x] at c
  have l := Nat.pow_le_pow_right (n:=2) (by decide) (show 16-peso 16 n≤5 by omega)
  have u := Nat.le_trans c (Nat.mul_le_mul_left _ (Nat.add_le_add_left l n))
  have v : 2^(45+s)*m ≤ 16*3^(peso 16 n+s+2)*(n+32) := by
    calc
      _ = 2^16*2^s*(2^29*m) := by
        rw [show 45+s=16+s+29 by omega,Nat.pow_add,Nat.pow_add]
        ac_rfl
      _ ≤ 2^16*2^s*(16*(3^(s+2)*q)) := Nat.mul_le_mul_left _ a
      _ = 16*3^(s+2)*(2^16*(2^s*q)) := by ac_rfl
      _ ≤ 16*3^(s+2)*(3^(peso 16 n)*(n+32)) := Nat.mul_le_mul_left _ u
      _ = _ := by rw [show peso 16 n+s+2=s+2+peso 16 n by omega,Nat.pow_add 3 (s+2) (peso 16 n)]; ac_rfl
  have f : 100*m≤99*(n+32) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (45+s))
    rw [Nat.mul_left_comm _ 100]
    refine Nat.le_trans (Nat.mul_le_mul_left 100 v) ?_
    rw [←Nat.mul_assoc 100, Nat.mul_left_comm _ 99,←Nat.mul_assoc 99]
    exact Nat.mul_le_mul_right _ (menorUmbral lo (cantidad _ _) h)
  omega

theorem directaCuatro {s d q t n : Nat} (a : n%589824 ∈ QuinceMenos.pendientes)
    (sd : s=9+d) (x : iterar 16 n+1=2^s*q) (b : 3^d*q=288248217+2^29*t)
    (h : s<umbral29 (peso 16 n)) : Directa n (16+s+29) := by
  have lo : 11≤peso 16 n := by have := pesoPendiente a; omega
  let m := 16*(95111+3^11*t)-1
  have u : m+1=2^4*(95111+3^11*t) := by unfold m; omega
  have j := unos u
  have i := pesoUnos (show 2^4 ∣ m+1 from ⟨_,u⟩)
  have l := tamanoCuatro sd x b u lo h
  obtain ⟨w,y⟩ := pesosCentro sd x b (a:=0) (by simp)
  rw [Nat.add_zero,Nat.add_zero] at w
  apply daDirecta
  refine ⟨m,4,by omega,l,?_⟩
  unfold Alcanza
  rw [i,w,show peso 16 n+s+6+2-4=peso 16 n+s+2+2 by omega,
      Nat.pow_add 3 (peso 16 n+s+2) 2,show 16+s+29=45+s by omega]
  have f := menorUmbral lo (cantidad _ _) h
  rw [show 16+s+29=45+s by omega] at y
  exact ⟨by omega,by omega,by omega⟩

#print axioms menorUmbral
#print axioms mayorUmbral
#print axioms tamanoCuatro
#print axioms directaCuatro
end RamaImpar
