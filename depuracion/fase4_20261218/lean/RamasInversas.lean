import LecturaInversa

/- Cuenta por el lado de las continuaciones binarias. Las dos mitades
   de la suma pueden permutar el orden de los hijos. -/
namespace AlturaInversa
open Salidas Reinicios Letras Raices EnlacePar Finset
variable {a i n u : ℕ}

abbrev Funcion := ℕ → Estado → Ficha → ℕ
def devolver (j : ℕ) (F : Funcion) (i : ℕ) (c : Estado) (f : Ficha) :=
  valor (F (destino j i false) (cambio j c false)) (prueba j c f false) +
  valor (F (destino j i true) (cambio j c true)) (prueba j c f true)

def finales : ℕ → Funcion
  | 0 => fun i c f => if i=1 then 0 else if minimo 389 c ≤ f.w then 1 else 0
  | n+1 => devolver (388-n) (finales n)

theorem vacio (n : ℕ) (c : Estado) (f : Ficha) : finales n 1 c f=0 := by
  induction n generalizing f c with
  | zero => simp [finales]
  | succ n ih =>
    rw [finales,devolver,absorbe,absorbe]
    cases prueba (388-n) c f false <;> cases prueba (388-n) c f true <;> simp [valor,ih]

def sumarFilas (r a n : ℕ) (F : Funcion) :=
  ∑ t ∈ range (2^n), valor (F (posicion r a t n) (rastro r a t n)) (marcaRuta r a t n)

set_option maxRecDepth 6000 in
theorem avanzar (ha : a%2=1) (r n : ℕ) (F : Funcion) :
    sumarFilas r a (n+1) F=sumarFilas r a n (devolver (16+n) F) := by
  unfold sumarFilas
  rw [pow_succ,Nat.mul_two,sum_range_add,←sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  obtain ⟨p,_⟩ := periodos le_rfl r a t (n:=n)
  obtain ⟨q,s⟩ := datos_iguales le_rfl r a t (n:=n)
  rw [Nat.add_comm (2^n),posicion,posicion,rastro,rastro,marcaRuta,marcaRuta,p,q,s,bifurca ha]
  cases marcaRuta r a t n <;> cases bitEn r a t n <;> simp [valor,devolver,add_comm]

theorem total (ha : a%2=1) (r : ℕ) (h : n+u=373) :
    sumarFilas r a n (finales u) =
      finales 373 (arranque (peso 16 r)) inicio (Letras.inicial r) := by
  induction n generalizing u with
  | zero =>
    have e : u=373 := by omega
    rw [e,sumarFilas,pow_zero,range_one,sum_singleton,posicion,rastro,marcaRuta,valor]
  | succ n ih =>
    rw [avanzar ha,show 16+n=388-u by omega,←finales]
    exact ih (by omega)

#print axioms vacio
#print axioms avanzar
#print axioms total
end AlturaInversa
