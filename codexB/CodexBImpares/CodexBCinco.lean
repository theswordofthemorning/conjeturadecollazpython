import CodexBCorteImpar
import ColaDeCima

/- Codex B. Al comparar visitantes verdaderos se puede acotar el número
   de pares a partir de la diferencia de relojes. -/
namespace CodexBCinco
open Salidas Reinicios CodexBCorteImpar
open UltimoImpar (tope)
set_option maxHeartbeats 1000000

theorem ratio {m q k x y : Nat} (p : peso m x=m)
    (r : iterar (q+m) y=iterar m x) (e : peso (q+m) y+k=q+m) :
    2^q*3^k*(x+1) ≤ 3^q*(y+2^k) := by
  have l:=Nat.mul_le_mul_left (3^k) (ColaDeCima.margen (q+m) y k e)
  rw [r,←Nat.mul_assoc (3^k) (3^_),←Nat.pow_add,Nat.add_comm k,e,
      Nat.pow_add 2 q m,Nat.mul_assoc (2^q),CodexBPase.llenos p,
      Nat.pow_add 3 q m] at l
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=m) (by decide : 0<3))
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using l

theorem monotona {q k : Nat} (h : q≤k) : 2^k*3^q≤2^q*3^k := by
  have a:=Nat.mul_le_mul_left (2^q*3^q) (Nat.pow_le_pow_left (by decide : 2≤3) (k-q))
  rw [Nat.mul_right_comm _ _ (2^_),Nat.mul_assoc (2^q) (3^q),
      ←Nat.pow_add,←Nat.pow_add,Nat.add_sub_of_le h] at a
  exact a

theorem mas {q k x y : Nat} (l : y<x) (e : 2^q*3^k*(x+1)≤3^q*(y+2^k)) :
    k<q := by
  by_contra! g
  have z:=Nat.mul_le_mul_right y (show 1≤2^k from Nat.pow_pos (by decide))
  have t:=Nat.mul_le_mul_left (3^q) (show y+2^k≤2^k*(y+1) by
    rw [Nat.mul_add,Nat.mul_one];omega)
  rw [←Nat.mul_assoc,Nat.mul_comm (3^q) (2^k)] at t
  have a:=Nat.le_trans e (Nat.le_trans t (Nat.mul_le_mul_right (y+1) (monotona g)))
  have b:=Nat.le_of_mul_le_mul_left a
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  omega

theorem topeNueve {q k x y : Nat} (g : 25993≤x) (l : y<x)
    (a : q≤27) (e : 2^q*3^k*(x+1)≤3^q*(y+2^k)) : k≤9 := by
  by_contra! r
  have w:=Nat.mul_le_mul_left (3^10) e
  rw [Nat.mul_left_comm (3^10) (3^q)] at w
  have b:=Nat.add_le_add (Nat.mul_le_mul_right y
    (Nat.pow_le_pow_right (by decide : 0<3) (show 10≤k by omega))) (monotona (show 10≤k by omega))
  rw [Nat.mul_comm (2^k),Nat.mul_comm (2^10),←Nat.mul_add,←Nat.mul_add] at b
  have t:=Nat.le_trans w (Nat.mul_le_mul_left (3^q) b)
  have h : 2^q*3^10*(x+1)≤3^q*(y+2^10) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=k) (by decide : 0<3))
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using t
  have f:=Nat.mul_le_mul_left (2^27) h
  rw [←Nat.mul_assoc (2^27) (3^q)] at f
  have z:=Nat.le_trans f (Nat.mul_le_mul_right _ (monotona a))
  have j : 2^27*3^10*(x+1)≤3^27*(y+2^10) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=q) (by decide : 0<2))
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using z
  omega

theorem quitar {m q x y : Nat} (p : peso (m+1) x=m+1) (l : y<x)
    (r : iterar (q+m+1) y=iterar (m+1) x) (a : 5≤m)
    (c : q+m+1≤peso (q+m+1) y+9) :
    iterar (q+m) y=iterar m x := by
  have v:=tope (q+m+1) y
  have e:=ratio (q:=q) p (k:=q+m+1-peso (q+m+1) y)
    (y:=y) (by rw [←Nat.add_assoc];exact r) (by rw [←Nat.add_assoc];omega)
  have b:=mas l e
  have d : 3^(m+1)∣iterar (m+1) x+1 := by
    apply Nat.Coprime.dvd_of_dvd_mul_left
      (Nat.Coprime.pow_left (m+1) (Nat.Coprime.pow_right (m+1) (by decide : Nat.Coprime 3 2)))
    rw [CodexBPase.llenos p]
    exact Nat.dvd_mul_right _ _
  obtain ⟨t,h⟩:=dvd_trans (pow_dvd_pow 3 (show 6≤m+1 by omega)) d
  have z:=ultimo (d:=q+m) (y:=y) (t:=t) CodexBPrimera.seis
    (by decide) (by omega) c (by rw [r]; exact h)
  rw [IntervaloVisita.suma] at p
  simp [peso] at p
  have w:=tope m x
  have j : iterar m x%2=1 := by omega
  rw [sumar,sumar (n:=x)] at r
  change T (iterar (q+m) y)=T (iterar m x) at r
  unfold T at r
  split at r <;> split at r <;> omega

theorem cinco {m q x y : Nat} (p : peso m x=m) (l : y<x) (g : 25993≤x)
    (v : q≤27) (a : 5≤m) :
    iterar (q+m) y=iterar m x ↔ iterar (q+5) y=iterar 5 x := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases t : m=4
    · subst m;rfl
    have j:=p
    rw [IntervaloVisita.suma] at j
    have h:=tope m x
    have k:=tope 1 (iterar m x)
    have e:=ih (by omega) (by omega)
    rw [←e,←Nat.add_assoc]
    constructor
    · intro r
      have b:=tope (q+m+1) y
      have f:=ratio (q:=q) p (k:=q+m+1-peso (q+m+1) y)
        (y:=y) (by rw [←Nat.add_assoc];exact r) (by rw [←Nat.add_assoc];omega)
      have z:=topeNueve g l v f
      exact quitar p l r (by omega) (by omega)
    intro r
    rw [sumar,sumar (n:=x),r]

#print axioms ratio
#print axioms mas
#print axioms topeNueve
#print axioms quitar
#print axioms cinco
end CodexBCinco
