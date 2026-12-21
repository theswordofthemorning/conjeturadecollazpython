import PendienteInversa

/- En cada resto se guarda una ruta que llega a él. Levantar por
   el módulo cambia la entrada y conserva la palabra elegida. -/
namespace AlturaInversa
open Salidas Reinicios Letras Raices QuinceMenos
variable {z r j x : ℕ}

def K : ℕ := 3
def M := 3^K
def datos : List (ℕ × ℕ) :=
  [(0,0), (0,1), (1,1), (0,3), (3,3), (1,3), (0,6), (0,7), (2,3), (0,9), (0,10), (1,7), (0,12), (4,7), (1,9), (0,15), (0,16), (2,7), (0,18), (0,19), (4,11), (0,21), (3,19), (1,15), (0,24), (0,25), (3,7)]
def ruta (r : ℕ) := datos.getD r (0,r)
def largo (r : ℕ) := (ruta r).1
def salida (r : ℕ) := (ruta r).2
def carga (r : ℕ) := peso (largo r) (salida r)

theorem correcta : ∀ r : Fin M,
    iterar (largo r) (salida r)=r.val ∧ carga r ≤ K ∧ largo r ≤ 16 := by
  decide +kernel

theorem levantar_ruta (h : 0<z) (a : r=z%M) :
    ∃ y>0, iterar (largo r) y=z ∧ peso (largo r) y=carga r := by
  have l : r<M := a.symm ▸ Nat.mod_lt z (show 0<M by decide)
  obtain ⟨v,q,_⟩ := correcta ⟨r,l⟩
  let u := 3^(K-carga r)*(z/M)
  let y := salida r+2^largo r*u
  have d : iterar (largo r) y=z := by
    rw [show y=salida r+2^largo r*u from rfl,(alzar _ _ _).1]
    change iterar (largo r) (salida r)+3^carga r*(3^(K-carga r)*(z/M))=z
    rw [v,←mul_assoc,←pow_add,Nat.add_sub_of_le q]
    change r+M*(z/M)=z
    rw [a,Nat.mod_add_div]
  have s (k) : iterar k 0=0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterar,show T 0=0 by decide,ih]
  have g : 0<y := Nat.pos_of_ne_zero (fun b => by rw [b,s] at d; omega)
  exact ⟨y,g,d,(alzar _ _ _).2⟩

def exigeRuta (j r : ℕ) := carga r + umbral (j-largo r)

theorem visita (hj : 68≤j) (a : 1<x) (hm : Minimo x) (d : r=iterar j x%M) :
    exigeRuta j r ≤ peso j x := by
  obtain ⟨y,h,e,f⟩ := levantar_ruta (BasesPadres.positivo j x hm.1) d
  have l : r<M := d.symm ▸ Nat.mod_lt _ (show 0<M by decide)
  have t : largo r ≤ 16 := (correcta ⟨r,l⟩).2.2
  rw [exigeRuta,←f]
  exact diferencia (by omega) (by omega) a hm h e

#print axioms correcta
#print axioms levantar_ruta
#print axioms visita
end AlturaInversa
