import RestoInverso

/- La ficha de signo se descarta también cuando el peso contradice una
   ruta disponible. El vecino sigue su trayectoria previa en paralelo. -/
namespace AlturaInversa
open Salidas Reinicios Letras Raices EnlacePar
variable {r a t i n : ℕ}

def rastro (r a t : ℕ) : ℕ → Estado
  | 0 => inicio
  | i+1 => cambio (16+i) (rastro r a t i) (bitEn r a t i)

def prueba (j : ℕ) (c : Estado) (f : Ficha) (b : Bool) : Option Ficha :=
  if minimo j c ≤ f.w then Letras.paso j f b else none

def marcaRuta (r a t : ℕ) : ℕ → Option Ficha
  | 0 => some (Letras.inicial r)
  | i+1 => (marcaRuta r a t i).bind
      (fun f => prueba (16+i) (rastro r a t i) f (bitEn r a t i))

theorem real (r a t n : ℕ) :
    valido (rastro r a t n) (iterar (16+n) (entrada r a t)) := by
  induction n with
  | zero => simp [rastro,valido,inicio,Nat.mod_one]
  | succ n ih =>
    rw [rastro,←Nat.add_assoc,sumar (16+n)]
    exact sigue ih

theorem persiste (h : 1<entrada r a t) (hm : Minimo (entrada r a t)) (n : ℕ) :
    ∃ f, marcaRuta r a t n=some f ∧ Valida (16+n) (entrada r a t) f := by
  induction n with
  | zero => exact EnlacePar.necesario h hm 0
  | succ n ih =>
    obtain ⟨f,e,p⟩ := ih
    obtain ⟨g,l,c⟩ := Letras.conserva h hm (by omega : 0<16+n) p
    have u : minimo (16+n) (rastro r a t n) ≤ f.w := by
      rw [p.1]
      exact necesario (real r a t n) h hm
    refine ⟨g,?_,c⟩
    rw [marcaRuta,e,Option.bind_some,prueba,ite_eq_left u]
    exact l

theorem datos_iguales (hi : i≤n) (r a t : ℕ) :
    rastro r a (t+2^n) i=rastro r a t i ∧
    marcaRuta r a (t+2^n) i=marcaRuta r a t i := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    have e : entrada r a (t+2^n) = entrada r a t + 2^(16+i)*(2*(a*2^(n-(i+1)))) := by
      unfold entrada
      rw [pow_add,show 2^n = 2^(i+1)*2^(n-(i+1)) by
        rw [←pow_add,Nat.add_sub_of_le hi]]
      ring
    have d : bitEn r a (t+2^n) i = bitEn r a t i := by
      unfold bitEn Letras.bit
      rw [e,(alzar _ _ _).1,show ∀ a b : ℕ, a*(2*b)=2*(a*b) by intros;ring]
      simp
    obtain ⟨p,q⟩ := ih (by omega)
    rw [rastro,rastro,marcaRuta,marcaRuta,p,q,d]
    exact ⟨rfl,rfl⟩

theorem repeticion (r a t n k : ℕ) :
    rastro r a (t+2^n*k) n=rastro r a t n ∧
    marcaRuta r a (t+2^n*k) n=marcaRuta r a t n := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨p,q⟩ := datos_iguales le_rfl r a (t+2^n*k) (n:=n)
    rw [Nat.mul_succ,←Nat.add_assoc,p,q]
    exact ih

#print axioms real
#print axioms persiste
#print axioms repeticion
end AlturaInversa
