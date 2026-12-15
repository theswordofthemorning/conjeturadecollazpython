/- Un bloque de 2e pasos divide la distancia por al menos 2^e.
   Certificados positivos para las 1024 entradas, comprobados en el núcleo. -/
import CualquierDistancia
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def bloqueCifras (i : Nat) : Nat × Nat :=
  if i%4=0 then (1,4) else
  match i%16 with
  | 1 | 6 => (2,4)
  | 2 | 13 => (2,8)
  | 5 | 15 => (2,5)
  | 10 | 11 | 14 => (2,10)
  | _ =>
    match i%256 with
    | 3 | 115 | 119 => (4,21)
    | 7 => (4,106)
    | 9 => (4,104)
    | 19 => (4,208)
    | 23 | 25 | 163 | 167 | 169 | 247 | 249 => (4,113)
    | 35 => (4,192)
    | 51 | 227 | 243 => (4,53)
    | 55 | 135 => (4,141)
    | 57 | 137 => (4,140)
    | 67 | 147 | 183 => (4,213)
    | 71 | 99 | 185 => (4,42)
    | 73 => (4,40)
    | 83 => (4,85)
    | 87 | 201 => (4,26)
    | 89 => (4,24)
    | 121 => (4,20)
    | 131 => (4,96)
    | 179 => (4,48)
    | 195 => (4,32)
    | 199 => (4,197)
    | 211 => (4,16)
    | 231 => (4,138)
    | 233 => (4,136)
    | _ =>
      (5,match i with
          | 39 => 141
          | 41 => 34
          | 103 => 48
          | 105 | 151 => 35
          | 153 => 369
          | 215 => 618
          | 217 => 616
          | 295 => 525
          | 297 | 407 | 871 | 983 => 75
          | 359 => 394
          | 361 => 282
          | 409 => 576
          | 471 => 704
          | 473 | 553 | 665 => 52
          | 551 | 663 => 53
          | 615 | 919 => 938
          | 617 | 921 => 936
          | 727 => 448
          | 729 => 596
          | 807 => 26
          | 809 => 24
          | 873 => 186
          | _ => 180)

def Bueno (i e r : Nat) : Prop :=
  0<e ∧ e≤5 ∧ 0<r ∧ 2^(2*e) ∣ 1024 ∧
  peso (2*e) r=peso (2*e) (r+i) ∧
  iterar (2*e) r≤iterar (2*e) (r+i) ∧
  2^e*(iterar (2*e) (r+i)-iterar (2*e) r)≤i ∧
  2^e*3^peso (2*e) r≤2^(2*e)

instance (i e r : Nat) : Decidable (Bueno i e r) := by
  unfold Bueno
  infer_instance

theorem tablaCifras : ∀ i : Fin 1024,
    Bueno i.val (bloqueCifras i.val).1 (bloqueCifras i.val).2 := by decide +kernel

def inicioCifras (d : Nat) : Nat :=
  match d with
  | 0 => 1
  | 1 => 4
  | 2 => 8
  | 3 => 10
  | 4 | 5 => 16
  | 6 => 20
  | 7 => 106
  | 8 | 10 => 32
  | 9 => 104
  | 11 => 42
  | 12 | 13 => 40
  | 14 | 15 => 212
  | 16 | 20 | 21 => 64
  | 17 => 96
  | 18 | 19 => 208
  | 22 => 84
  | 23 => 298
  | 24 | 26 => 80
  | 25 => 296
  | 27 => 426
  | 28 => 85
  | 29 => 84
  | 30 => 424
  | 31 => 789
  | _ => 128

theorem baseCifras : ∀ k : Fin 6, ∀ d : Fin 33, 0<k.val → d.val≤2^k.val →
    0<inicioCifras d.val ∧ ReuneIgual (2*k.val+2) (inicioCifras d.val)
       (inicioCifras d.val+d.val) := by unfold ReuneIgual; decide +kernel

attribute [local irreducible] iterar peso T

theorem reducirCifras (d : Nat) :
    ∃ r e g, 0<r ∧ 0<e ∧ e≤5 ∧ 2^e*g≤d ∧ peso (2*e) r=peso (2*e) (r+d) ∧
      iterar (2*e) (r+d)=iterar (2*e) r+g := by
  let i := d%1024
  let e := (bloqueCifras i).1
  let r := (bloqueCifras i).2
  have tabla : Bueno i e r := tablaCifras ⟨i,by unfold i; omega⟩
  obtain ⟨a,b,c,⟨q,j⟩,w,o,u,v⟩ := tabla
  let t := q*(d/1024)
  have hd : i+2^(2*e)*t=d := by
    unfold t
    rw [←Nat.mul_assoc,←j]
    exact Nat.mod_add_div d 1024
  let g := iterar (2*e) (r+i)-iterar (2*e) r
  refine ⟨r,e,g+3^peso (2*e) r*t,c,a,b,?_,?_⟩
  · rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.le_trans (Nat.add_le_add u (Nat.mul_le_mul_right t v)) (Nat.le_of_eq hd)
  rw [show r+d=r+i+2^(2*e)*t by rw [Nat.add_assoc,hd],
      (alzar (2*e) (r+i) t).1,(alzar (2*e) (r+i) t).2,←w]
  unfold g
  exact ⟨rfl,by omega⟩

theorem dosPorCifra (k d : Nat) (p : 0<k) (l : d≤2^k) :
    ∃ x, 0<x ∧ ReuneIgual (2*k+2) x (x+d) := by
  induction k using Nat.strongRecOn generalizing d with
  | ind k ih =>
    by_cases h : k≤5
    · have b := Nat.pow_le_pow_right (n:=2) (by decide) h
      exact ⟨inicioCifras d,baseCifras ⟨k,by omega⟩ ⟨d,by omega⟩ p l⟩
    obtain ⟨r,e,g,u,v,b,t,w,a⟩ := reducirCifras d
    have j : g≤2^(k-e) := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos e)
      rw [←Nat.pow_add,show e+(k-e)=k by omega]
      exact Nat.le_trans t l
    obtain ⟨x,_,m⟩ := ih (k-e) (by omega) g (by omega) j
    rw [show 2*k+2=2*e+(2*(k-e)+2) by omega]
    exact anteponerIgual u w a m

#print axioms tablaCifras
#print axioms baseCifras
#print axioms reducirCifras
#print axioms dosPorCifra
end RamaImpar
