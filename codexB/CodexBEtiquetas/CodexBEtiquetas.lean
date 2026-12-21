import PrecioLibre

/- Codex B. Dos etiquetas a la vez en un nodo, el bit del parámetro
   local y la paridad de la trayectoria. -/
namespace CodexBEtiquetas
open Salidas Reinicios FranjaPalabras PrecioLibre

structure Nodo where
  j : Nat
  u : Nat
  x : Nat

def paso (a : Nodo) := 2^a.j*3^a.u
def llegada (a : Nodo) := iterar a.j a.x
def grado (a : Nodo) := peso a.j a.x + a.u
def pendiente (a : Nodo) := 3^grado a
def ruta (a : Nodo) (n q : Nat) :=
  letras n (iterar a.j (a.x + paso a*q))
def abierto (a : Nodo) :=
  ¬pase a.j (peso a.j a.x) a.u a.x (llegada a)

theorem afin (a : Nodo) (q : Nat) :
    iterar a.j (a.x+paso a*q)=llegada a+pendiente a*q := by
  unfold paso llegada pendiente grado
  rw [Nat.mul_assoc,(alzar _ _ _).1,Nat.pow_add,Nat.mul_assoc]

theorem restoOrdenado {x y n : Nat} (h : y≤x) (p : letras n x=letras n y) :
    x%2^n=y%2^n := by
  obtain ⟨u,hu⟩:=distancia p
  exact Nat.mod_eq_mod_iff.mpr ⟨0,u,by rw [Nat.zero_mul,Nat.mul_comm u]; omega⟩

theorem resto {a b : Nodo} {n q : Nat} (e : ruta a n q=ruta b n q) :
    (llegada a+pendiente a*q)%2^n=(llegada b+pendiente b*q)%2^n := by
  unfold ruta at e
  rw [afin,afin] at e
  rcases Nat.le_total (llegada a+pendiente a*q) (llegada b+pendiente b*q) with h|h
  · exact (restoOrdenado h e.symm).symm
  exact restoOrdenado h e

theorem quitar {x y r s m : Nat} (a : x%m=y%m)
    (e : (x+r)%m=(y+s)%m) : r%m=s%m := by
  rw [Nat.add_mod x r,a,←Nat.add_mod y r] at e
  obtain ⟨u,v,h⟩:=Nat.mod_eq_mod_iff.mp e
  exact Nat.mod_eq_mod_iff.mpr ⟨u,v,by omega⟩

theorem resta {x y m : Nat} (e : x%m=y%m) : m ∣ x-y := by
  by_cases h : y≤x
  · have b : (y+(x-y))%m=(y+0)%m := by
      rw [Nat.add_sub_of_le h,Nat.add_zero,e]
    have g:=quitar (x:=y) rfl b
    rw [Nat.dvd_iff_mod_eq_zero,g,Nat.zero_mod]
  rw [Nat.sub_eq_zero_of_le (by omega)]
  exact Nat.dvd_zero _

theorem pendienteMod {a b : Nodo} {i m n q : Nat}
    (e : ruta a (i+n) q = ruta b (i+n) q)
    (d : ruta a (i+n) (q+2^i*(2*m+1)) = ruta b (i+n) (q+2^i*(2*m+1))) :
    2^n ∣ pendiente a-pendiente b := by
  have g:=resto d
  rw [Nat.mul_add,Nat.mul_add (pendiente b),←Nat.add_assoc,←Nat.add_assoc (llegada b)] at g
  have h := resta (quitar (resto e) g)
  rw [←Nat.sub_mul,Nat.pow_add,Nat.mul_left_comm (pendiente a - pendiente b)] at h
  have odd : Nat.Coprime 2 (2*m+1) := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec,show (2*m+1)%2=1 by omega,Nat.gcd_one_left]
  exact Nat.Coprime.dvd_of_dvd_mul_right (odd.pow_left n)
    ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide : 0<2))).mp h)

theorem dos {a b : Nodo} {i m n q : Nat}
    (pa : pendiente a<2^n) (pb : pendiente b<2^n)
    (za : llegada a<2^(i+n)) (zb : llegada b<2^(i+n))
    (e : ruta a (i+n) q = ruta b (i+n) q)
    (d : ruta a (i+n) (q+2^i*(2*m+1)) = ruta b (i+n) (q+2^i*(2*m+1))) :
    grado a=grado b ∧ llegada a=llegada b := by
  have u:=Nat.eq_zero_of_dvd_of_lt (pendienteMod e d) (by omega)
  have v:=Nat.eq_zero_of_dvd_of_lt (pendienteMod e.symm d.symm) (by omega)
  have h : pendiente a=pendiente b := by omega
  have t:=resto e
  rw [h,Nat.add_comm (llegada a),Nat.add_comm (llegada b)] at t
  have s:=quitar (x:=pendiente b*q) rfl t
  rw [Nat.mod_eq_of_lt za,Nat.mod_eq_of_lt zb] at s
  exact ⟨(Nat.pow_right_inj (by decide : 1<3)).mp h,s⟩

theorem comparar (a b : Nodo) :
    paso b * 3^grado a = (2^b.j*3^peso a.j a.x)*3^(a.u+b.u) := by
  unfold paso grado
  rw [Nat.pow_add 3 (peso a.j a.x),Nat.pow_add 3 a.u]
  ac_rfl

theorem estricta {a b : Nodo} (g : grado a=grado b)
    (h : paso b < paso a) :
    2^b.j*3^peso a.j a.x < 2^a.j*3^peso b.j b.x := by
  have k:=Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (n:=grado a) (by decide : 0<3))
  rw [comparar a b,g,comparar b a,Nat.add_comm b.u a.u] at k
  exact (Nat.mul_lt_mul_right (Nat.pow_pos (by decide : 0<3))).mp k

theorem orden {a b : Nodo} (g : grado a=grado b)
    (z : llegada a=llegada b) (p : abierto a) : paso a≤paso b := by
  by_cases h : paso b < paso a
  · have k:=estricta g h
    unfold grado at g
    exact False.elim (p ⟨b.j,b.x,z.symm,by omega,Nat.le_of_lt k,fun e=>False.elim (Nat.ne_of_lt k e)⟩)
  omega

theorem fecha {a b : Nodo} (p : paso a=paso b) : a.j≤b.j := by
  have t : 2^a.j ∣ 2^b.j*3^b.u := by
    change 2^a.j ∣ paso b
    rw [←p]
    exact Nat.dvd_mul_right _ _
  have e := Nat.Coprime.dvd_of_dvd_mul_right
    (((by decide : Nat.Coprime 2 3).pow_left a.j).pow_right b.u) t
  have d := Nat.le_of_dvd (Nat.pow_pos (by decide : 0<2)) e
  by_cases h : b.j<a.j
  · exact False.elim (Nat.not_lt_of_le d (Nat.pow_lt_pow_right (by decide : 1<2) h))
  omega

theorem primero {a b : Nodo} (p : abierto a) (j : a.j=b.j)
    (w : peso a.j a.x=peso b.j b.x) (z : llegada a=llegada b) :
    a.x≤b.x := by
  by_cases h : b.x<a.x
  · exact False.elim (p ⟨b.j,b.x,z.symm,by omega,by rw [w,j]; exact Nat.le_refl _,fun _=>h⟩)
  omega

theorem identifica {a b : Nodo} (p : abierto a) (r : abierto b)
    (g : grado a=grado b) (z : llegada a=llegada b) : a=b := by
  have k:=Nat.le_antisymm (orden g z p) (orden g.symm z.symm r)
  have j:=Nat.le_antisymm (fecha k) (fecha k.symm)
  unfold paso at k
  rw [j] at k
  have u := (Nat.pow_right_inj (by decide : 1<3)).mp
    (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) k)
  unfold grado at g
  have w : peso a.j a.x=peso b.j b.x := by omega
  have x:=Nat.le_antisymm (primero p j w z) (primero r j.symm w.symm z.symm)
  cases a
  cases b
  simp_all only

theorem rigidez {a b : Nodo} {i m n q : Nat}
    (p : abierto a) (r : abierto b)
    (pa : pendiente a<2^n) (pb : pendiente b<2^n)
    (za : llegada a<2^(i+n)) (zb : llegada b<2^(i+n))
    (e : ruta a (i+n) q = ruta b (i+n) q)
    (d : ruta a (i+n) (q+2^i*(2*m+1)) = ruta b (i+n) (q+2^i*(2*m+1))) :
    a=b := by
  obtain ⟨g,z⟩:=dos pa pb za zb e d
  exact identifica p r g z

/-- Basta la divergencia a un índice fijo para longitudes arbitrarias.
    Las dos palabras testigo pueden depender de la longitud. -/
theorem ramas {a b : Nodo} (p : abierto a) (r : abierto b) (i : Nat)
    (h : ∀ N, ∃ n q m : Nat, N ≤ n ∧
       ruta a (i+n) q = ruta b (i+n) q ∧
       ruta a (i+n) (q+2^i*(2*m+1)) = ruta b (i+n) (q+2^i*(2*m+1))) :
    a=b := by
  obtain ⟨n,q,m,t,e,d⟩:=h (pendiente a+pendiente b+llegada a+llegada b)
  have u:=Nat.lt_two_pow_self (n:=n)
  have v:=Nat.lt_two_pow_self (n:=i+n)
  exact rigidez p r (by omega) (by omega) (by omega) (by omega) e d

theorem traslado (n x t : Nat) :
    letras n (x+2^n*t)=letras n x := by
  induction n generalizing x t with
  | zero => rfl
  | succ n ih =>
    rw [letras,letras,(bit x n t).1,(bit x n t).2,ih]

theorem mismas {n x y : Nat} (e : x%2^n=y%2^n) :
    letras n x=letras n y := by
  obtain ⟨s,t,h⟩:=Nat.mod_eq_mod_iff.mp e
  rw [Nat.mul_comm s,Nat.mul_comm t] at h
  rw [←traslado n x s,h,traslado]

theorem dosPruebas (a b : Nodo) (n : Nat) :
    (ruta a n 0=ruta b n 0 ∧ ruta a n 1=ruta b n 1) ↔
    (llegada a%2^n=llegada b%2^n ∧ pendiente a%2^n=pendiente b%2^n) := by
  constructor
  · rintro ⟨p,r⟩
    have g:=resto p
    have h:=resto r
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at g h
    exact ⟨g,quitar g h⟩
  rintro ⟨z,v⟩
  unfold ruta
  simp only [afin]
  simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero]
  exact ⟨mismas z,mismas (by rw [Nat.add_mod,Nat.add_mod (llegada b),z,v])⟩

theorem todas (a b : Nodo) (n : Nat) :
    (∀ q, ruta a n q=ruta b n q) ↔
    (llegada a%2^n=llegada b%2^n ∧ pendiente a%2^n=pendiente b%2^n) := by
  constructor
  · intro h
    exact (dosPruebas a b n).mp ⟨h 0,h 1⟩
  rintro ⟨z,v⟩ q
  unfold ruta
  rw [afin,afin]
  apply mismas
  rw [Nat.add_mod,Nat.add_mod (llegada b),Nat.mul_mod,Nat.mul_mod (pendiente b),z,v]

theorem borde {a b : Nodo} {n : Nat}
    (p : pendiente a=pendiente b)
    (e : llegada a%2^n=llegada b%2^n)
    (h : llegada a%2^(n+1)≠llegada b%2^(n+1)) (q : Nat) :
    ruta a n q=ruta b n q ∧ ruta a (n+1) q≠ruta b (n+1) q := by
  refine ⟨(todas a b n).mpr ⟨e,by rw [p]⟩ q,?_⟩
  intro t
  have s:=resto t
  rw [p,Nat.add_comm (llegada a),Nat.add_comm (llegada b)] at s
  exact h (quitar (x:=pendiente b*q) rfl s)

def separacion (j x y n : Nat) := ∀ q,
  ruta ⟨j,2,x⟩ n q=ruta ⟨j,2,y⟩ n q ∧
  ruta ⟨j,2,x⟩ (n+1) q≠ruta ⟨j,2,y⟩ (n+1) q

set_option maxHeartbeats 0 in
theorem ejemplos :
    separacion 23 (212383+589824*35) (212383+589824*60) 5 ∧
    separacion 23 (413119+589824*48) (81147+589824*19) 28 ∧
    separacion 34 (262143+589824*249406) (262143+589824*129878) 23 ∧
    separacion 34 (524287+589824*50658) (262143+589824*238936) 28 := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro q <;> apply borde <;> decide +kernel

#print axioms afin
#print axioms pendienteMod
#print axioms identifica
#print axioms rigidez
#print axioms ramas
#print axioms dosPruebas
#print axioms todas
#print axioms borde
#print axioms ejemplos
end CodexBEtiquetas
