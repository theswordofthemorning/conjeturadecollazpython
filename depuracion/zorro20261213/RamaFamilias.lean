/- De los cortes finitos al enunciado sobre un mismo origen n.
   Los visitantes pueden tener cualquier reloj fijo, incluso después de 1. -/
import RamaControl
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 900000
attribute [local irreducible] iterar peso T

theorem alzarNueve (h r t : Nat) :
    iterar h (r+9*2^h*t) = iterar h r+3^(peso h r+2)*t ∧
    peso h (r+9*2^h*t) = peso h r := by
  rw [Nat.pow_add, show 3^2=9 by decide, Nat.mul_assoc (3^peso h r),
      show 9*2^h*t = 2^h*(9*t) by ac_rfl]
  exact alzar h r (9*t)

theorem dos {x : Nat} (a : x%4=3) : x%2=1 ∧ T x%2=1 := by
  unfold T
  split <;> omega

theorem desde18 {r d t : Nat} (v : hoja r=true) (hd : d<4)
    (b : (iterar 16 r+3^(peso 16 r+2)*d)%4=3) :
    let n := r+589824*d+9*2^18*t
    let p := peso 18 n+2
    Cerrada n 18 p (iterar 18 n) ∧ iterar 18 n%9=8 ∧ 15 ≤ p := by
  simp only [hoja, Bool.and_eq_true, decide_eq_true_eq,List.all_eq_true,List.mem_range] at v
  have l := v.2 d hd
  simp only [b,bne_self_eq_false,Bool.false_eq_true,if_false,Bool.and_eq_true,beq_iff_eq] at l
  let x := iterar 16 r+3^(peso 16 r+2)*d
  let u := T (T x)
  let p := peso 16 r+2
  have f : u%9=8 ∧ limpia 18 (r+589824*d) 23 0 (p+2) u=true := l.1
  have g : limpia 18 0 23 0 (p+3) (3*u+2)=true := l.2
  have a : iterar 16 (r+589824*d)=x ∧ peso 16 (r+589824*d)=peso 16 r :=
    alzarNueve 16 r d
  have e : iterar 18 (r+589824*d)=u ∧ peso 18 (r+589824*d)=p := by
    rw [(ultimo 17 _).1, (ultimo 17 _).2, (ultimo 16 _).1, (ultimo 16 _).2, a.1, a.2]
    have ax := dos (show x%4=3 from b)
    rw [ax.1,ax.2]
    exact ⟨rfl,rfl⟩
  have q := alzarNueve 18 (r+589824*d) t
  dsimp only
  rw [q.1,q.2,e.1,e.2]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro m j visita
    exact (leer f.2 visita).2
  · intro m j visita
    have eq : 3*(u+3^(p+2)*t)+2=3*u+2+3^(p+3)*t := by
      rw [show 3^(p+3) = 3*3^(p+2) from Nat.pow_succ',Nat.mul_assoc 3 (3^(p+2)),Nat.mul_add]
      omega
    rw [eq] at visita
    exact (leer g visita).1 rfl
  · rw [Nat.pow_add, show 3^2=9 by decide, show 3^p*9*t=9*(3^p*t) by ac_rfl]
    have := f.1
    omega
  · exact Nat.add_le_add_right v.1 2

theorem arranque {n : Nat} (v : hoja (n%589824)=true) (b : iterar 16 n%4=3) :
    Cerrada n 18 (peso 18 n+2) (iterar 18 n) ∧ iterar 18 n%9=8 ∧ 15≤peso 18 n+2 := by
  let r := n%589824
  let d := n/589824%4
  let t := n/589824/4
  have eq : n=r+589824*d+9*2^18*t := by unfold r d t; omega
  have l : iterar 16 n=iterar 16 r+3^(peso 16 r+2)*(d+4*t) := by
    conv => lhs; rw [show n=r+9*2^16*(d+4*t) by omega]
    exact (alzarNueve 16 r (d+4*t)).1
  rw [Nat.mul_add, show 3^(peso 16 r+2)*(4*t)=4*(3^(peso 16 r+2)*t) by ac_rfl] at l
  have k : d<4 := Nat.mod_lt _ (by decide)
  rw [eq]
  exact desde18 (r:=r) v k (by omega)

theorem familias {n : Nat} (v : hoja (n%589824)=true) (s : Nat)
    (bits : ∀ i<2+s, iterar (16+i) n%2=1) :
    Cerrada n (18+s) (peso (18+s) n+2) (iterar (18+s) n) := by
  have a := bits 0 (by omega)
  change iterar 16 n%2=1 at a
  have b := bits 1 (by omega)
  rw [(ultimo 16 n).1] at b
  have u := arranque v (by unfold T at b; split at b <;> omega)
  have l (t : Nat) (ht : t<s) : iterar (18+t) n%2=1 := by
    rw [show 18+t=16+(2+t) by omega]
    exact bits _ (by omega)
  have aux (k : Nat) (hk : k≤s) : peso (18+k) n=peso 18 n+k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc 18 k 1, (ultimo (18+k) n).2,l k (by omega),ih (by omega),Nat.add_assoc]
  rw [aux s (by omega), show peso 18 n+s+2=peso 18 n+2+s by omega, Salidas.sumar]
  exact todaRama (by decide) (by have := u.2.2; omega) u.2.1 u.1 s
    (fun t ht => by rw [← Salidas.sumar]; exact l t ht)

#print axioms alzarNueve
#print axioms desde18
#print axioms arranque
#print axioms familias
end RamaImpar
