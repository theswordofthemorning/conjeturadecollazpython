import FechaImpar
import Precio

/-! Si una reunión nueva tiene a lo sumo cuatro impares adicionales
y no sirven dos, la parte del rival tras las dos primeras entradas
impares tiene exactamente h+4 pasos y peso w+2. -/
namespace CuatroImpares
open Salidas Reinicios FechaImpar

variable {n m h j k x y w u : Nat}

def Llega (n h d : Nat) : Prop :=
  ∃ m j, 0<m ∧ m<n ∧ iterar j m=iterar h n ∧ peso j m≤peso h n+d

def Alto (n j x : Nat) := ∀ i, i≤j → n≤iterar i x

theorem cota_peso (j x : Nat) : peso j x ≤ j := by
  induction j with
  | zero => simp [peso]
  | succ j ih => rw [peso_ultimo]; omega

theorem alto (pos : 0<x) (libre : ¬ Llega n h 2) (e : iterar j x=iterar h n)
    (p : peso j x≤peso h n+2) : Alto n j x := by
  intro i hi
  by_cases r : n≤iterar i x
  · exact r
  apply False.elim ∘ libre
  refine ⟨iterar i x,j-i,Precio.positivo pos,by omega,?_,?_⟩
  · rw [← sumar,Nat.add_sub_of_le hi,e]
  · rw [← Nat.add_sub_of_le hi, junta] at p
    omega

theorem superior (a : Alto n j x) (b : x+peso j x≤3*n) :
    2^j * iterar j x ≤ 3^peso j x * (x+peso j x) := by
  induction j with
  | zero => simp [iterar,peso]
  | succ j ih =>
    have c := a j (by omega)
    rw [peso_ultimo] at b
    have d := ih (fun i hi => a i (by omega)) (by omega)
    rw [ultimo,peso_ultimo,Nat.pow_succ,Nat.mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one (iterar j x) with z|z
    · rw [z,Nat.add_zero]
      have t : 2*T (iterar j x) = iterar j x := by unfold T; rw [if_pos z]; omega
      rw [t]
      exact d
    · rw [z,Nat.pow_succ]
      have aux : 2^j ≤ 3^peso j x * 3 := by
        have pos : 0<n := by omega
        apply Nat.le_of_mul_le_mul_right _ pos
        calc
          _ ≤ 2^j * iterar j x := Nat.mul_le_mul_left _ c
          _ ≤ 3^peso j x * (x+peso j x) := d
          _ ≤ 3^peso j x * (3*n) := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ac_rfl
      have t : 2*T (iterar j x) = 3*iterar j x+1 := by
        unfold T
        rw [if_neg (by omega)]
        omega
      rw [t,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^j) 3,
          ← Nat.add_assoc x, Nat.mul_add (3^peso j x*3), Nat.mul_one]
      rw [Nat.mul_right_comm (3^peso j x) 3, Nat.mul_comm _ 3]
      exact Nat.add_le_add (Nat.mul_le_mul_left 3 d) aux

theorem reloj (hn : 100*(peso h n+1)≤n) (a : Alto n h n)
    (e : iterar j u=iterar h n) (p : peso j u=peso h n+2)
    (c : Alto n j u) (small : 4*u≤9*n) : j=h+4 ∧ 3*n<2*u := by
  have an := superior a (by omega)
  have au := superior c (by omega)
  have bn := Precio.inferior h n
  have bu := Precio.inferior j u
  rw [e,p,Nat.pow_add] at au bu
  have pos : 0<3^peso h n := Nat.pow_pos (by decide)
  have l : h+4≤j := by
    apply Classical.byContradiction
    intro r
    have s : 2^j*iterar h n ≤ 2^(h+3)*iterar h n :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.pow_add,Nat.mul_right_comm] at s
    have v := Nat.le_trans bu (Nat.le_trans s (Nat.mul_le_mul_right _ an))
    rw [Nat.mul_assoc,Nat.mul_assoc] at v
    have u0 : n≤u := c 0 (by omega)
    have g := Nat.le_of_mul_le_mul_left v pos
    omega
  have r : j≤h+4 := by
    apply Classical.byContradiction
    intro z
    have s : 2^(h+5)*iterar h n ≤ 2^j*iterar h n :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.pow_add,Nat.mul_right_comm] at s
    have v := Nat.le_trans (Nat.mul_le_mul_right _ bn) (Nat.le_trans s au)
    rw [Nat.mul_assoc,Nat.mul_assoc] at v
    have g := Nat.le_of_mul_le_mul_left v pos
    omega
  have eq : j=h+4 := by omega
  rw [eq,Nat.pow_add 2,Nat.mul_right_comm (2^h)] at au
  have v := Nat.le_trans (Nat.mul_le_mul_right _ bn) au
  rw [Nat.mul_assoc,Nat.mul_assoc] at v
  have g := Nat.le_of_mul_le_mul_left v pos
  exact ⟨eq,by omega⟩

-- Eliminar mitades iniciales y, si la primera reducción está a dos pasos,
-- volver a empezar en ella. Así se cubren todos los relojes del visitante.
theorem apertura (hn : 100*(peso h n+1)≤n)
    (libre : ¬ Llega n h 2) (pos : 0<m) (menor : m<n)
    (fin : iterar j m=iterar h n) (cupo : peso j m≤peso h n+4) :
    ∃ u, 0<u ∧ (u+1)%9=0 ∧ iterar (h+4) u=iterar h n ∧
      peso (h+4) u=peso h n+2 ∧ Alto n (h+4) u := by
  induction j using Nat.strongRecOn generalizing m with
  | ind j ih =>
    have p : peso h n+2 < peso j m := by
      by_cases r : peso j m≤peso h n+2
      · exact False.elim (libre ⟨m,j,pos,menor,fin,r⟩)
      omega
    have size := cota_peso j m
    obtain ⟨l, rfl⟩ : ∃ l, j=l+1+1 := ⟨j-2,by omega⟩
    have pm : 0<T m := Precio.positivo (i:=1) pos
    have pn : 0<T (T m) := Precio.positivo (i:=1) pm
    have an : Alto n h n := alto (by omega) libre rfl (by omega)
    rw [peso] at cupo p
    rw [iterar] at fin
    rcases Nat.mod_two_eq_zero_or_one m with z|z
    · have d : T m<n := by unfold T; rw [if_pos z]; omega
      exact ih (l+1) (by omega) pm d fin (by omega)
    rw [z] at cupo p
    have formula : 2*T m=3*m+1 := by unfold T; rw [if_neg (by omega)]; omega
    by_cases corto : peso (l+1) (T m) ≤ peso h n + 2
    · have c := alto pm libre fin corto
      have r := reloj hn an fin (by omega) c (by omega)
      omega
    rw [peso] at p cupo corto
    rw [iterar] at fin
    rcases Nat.mod_two_eq_zero_or_one (T m) with z'|z'
    · have eq : T (T m)=T m / 2 := if_pos z'
      have d : T (T m)<n := by omega
      exact ih l (by omega) pn d fin (by omega)
    have g : T (T m)=(3*T m+1)/2 := if_neg (show T m%2≠0 by omega)
    have formula' : 2*T (T m)=3*T m+1 := by omega
    have pp : peso l (T (T m))=peso h n+2 := by omega
    have c := alto pn libre fin (by omega)
    obtain ⟨r,_⟩ := reloj hn an fin pp c (by omega)
    rw [r] at fin pp c
    exact ⟨_,pn,by omega,fin,pp,c⟩

end CuatroImpares
#print axioms CuatroImpares.apertura
