import Reinicios

/-! Un corte de la trayectoria dado por el número de impares consumidos.
La entrada siguiente ha de ser impar para fijar el sitio sin ambigüedad.
Se invierte T en progresiones acotando sólo el número de impares. -/
namespace FechaImpar
open Salidas Reinicios
set_option maxHeartbeats 1500000

def Cita (n d : Nat) :=
  ∃ h m j, peso h n = d+1 ∧ iterar h n%2 = 1 ∧ 0 < m ∧ m < n ∧
    peso j m ≤ 3*d+1 ∧ iterar j m = iterar h n

variable {a b k n y m l d h j t : Nat}

theorem junta (h j n : Nat) :
    peso (h+j) n = peso h n + peso j (iterar h n) := by
  induction h generalizing n with
  | zero => simp [peso,iterar]
  | succ h ih => rw [Nat.succ_add,peso,peso,iterar,ih,Nat.add_assoc]

theorem ultimo (h n : Nat) : iterar (h+1) n = T (iterar h n) := by
  rw [sumar]
  rfl

theorem peso_ultimo (h n : Nat) :
    peso (h+1) n = peso h n + iterar h n%2 := by
  rw [junta]
  simp [peso]

theorem cota (h n : Nat) :
    2^peso h n * (iterar h n + 1) ≤ 3^peso h n * (n+1) := by
  induction h generalizing n with
  | zero => simp [peso,iterar]
  | succ h ih =>
    rw [peso,iterar,Nat.pow_add,Nat.pow_add,Nat.mul_assoc, Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (ih (T n)))
    rw [Nat.mul_left_comm (2^(n%2)) (3^peso h (T n)),
        Nat.mul_left_comm (3^(n%2)) (3^peso h (T n))]
    apply Nat.mul_le_mul_left
    rcases Nat.mod_two_eq_zero_or_one n with e|e <;> unfold T <;>
      simp [e] <;> omega

-- Usar un límite de peso mayor permite comparar con una única potencia.
theorem cota_cupo {l n k : Nat} (p : peso l n ≤ k) :
    2^k*(iterar l n + 1) ≤ 3^k*(n+1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_comm (2^peso l n),Nat.mul_comm (3^peso l n),
      Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (cota l n))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) t))

def cerrado : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_,_,_ => false
  | f+1,k,n,a,y,b =>
    if 3^k*n < 2^k*(y+1) ∧ 3^k*a ≤ 2^k*b then true
    else decide (n≤y ∧ a≤b) &&
      (if k=0 then true else
        cerrado f k n a (2*y) (2*b) && decide (b%3=0) &&
        (if y%3=2 then cerrado f (k-1) n a ((2*y-1)/3) (2*(b/3)) else true))

theorem visita_mitad (p : peso l m=0) : iterar l m ≤ m := by
  have h := cota l m
  rw [p] at h
  simp at h
  exact h

theorem no_menor {f : Nat} (c : cerrado f k n a y b = true)
    (p : peso l m ≤ k) (e : iterar l m = y+b*t) : n+a*t ≤ m := by
  induction f generalizing k y b l with
  | zero => simp [cerrado] at c
  | succ f ih =>
    rw [cerrado] at c
    split at c
    · rename_i final
      have u := cota_cupo (n:=m) p
      have v := Nat.mul_le_mul_right t final.2
      rw [e, Nat.add_right_comm y, Nat.mul_add, ← Nat.mul_assoc (2^k) b] at u
      have w := final.1
      apply Classical.byContradiction
      intro no
      have r := Nat.mul_le_mul_left (3^k) (by omega : m+1 ≤ n+a*t)
      rw [Nat.mul_add _ n, ← Nat.mul_assoc (3^k) a] at r
      omega
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    have menor := Nat.add_le_add c.1.1 (Nat.mul_le_mul_right t c.1.2)
    by_cases cero : k=0
    · have u := visita_mitad (l:=l) (m:=m) (by omega)
      omega
    have recu := c.2
    simp only [if_neg cero,Bool.and_eq_true,decide_eq_true_eq] at recu
    cases l with
    | zero => rw [iterar] at e; omega
    | succ l =>
      rw [ultimo,T] at e
      rw [peso_ultimo] at p
      split at e
      · apply ih recu.1.1 (l:=l) (by omega)
        rw [Nat.mul_assoc]
        omega
      rename_i impar
      have db := recu.1.2
      have div : 3*((b/3)*t)=b*t := by
        rw [← Nat.mul_assoc, show 3*(b/3) = b by omega]
      have rem : y%3=2 := by omega
      have impar_rec := recu.2
      rw [if_pos rem] at impar_rec
      apply ih impar_rec (l:=l) (by omega)
      rw [Nat.mul_assoc]
      omega

theorem retroceder (fin : peso h n = d) (impar : iterar h n%2 = 1)
    (c : ∀ m j, peso j m ≤ 3*d-2 → iterar j m = iterar h n → n ≤ m)
    {i : Nat} (temprano : i<d) : ¬ Cita n i := by
  rintro ⟨r,x,l,p,_,_,menor,px,eq⟩
  have hr : r ≤ h := by
    by_cases eh : r ≤ h
    · exact eh
    let k := r-(h+1)
    have e : r=h+1+k := by unfold k; omega
    rw [e,junta,peso_ultimo,fin,impar] at p
    omega
  have w := junta r (h-r) n
  rw [Nat.add_sub_of_le hr,p,fin] at w
  apply Nat.not_le_of_lt menor
  apply c x (l+(h-r))
  · rw [junta,eq]
    omega
  rw [sumar,eq,← sumar,Nat.add_sub_of_le hr]

end FechaImpar
#print axioms FechaImpar.cota_cupo
#print axioms FechaImpar.no_menor
#print axioms FechaImpar.retroceder
