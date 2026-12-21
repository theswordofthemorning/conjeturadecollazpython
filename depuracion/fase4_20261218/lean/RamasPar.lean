import TramoPar
import Renglones

/- El parámetro t se recorre por sus bits bajos. La permutación de los
   dos hijos puede cambiar de una rama a otra. -/
namespace EnlacePar
open Finset Salidas Reinicios Letras Cota
variable {i n a u : ℕ}

theorem periodos (hi : i≤n) (r a t : ℕ) :
    posicion r a (t+2^n) i = posicion r a t i ∧
    trazo r a (t+2^n) i = trazo r a t i := by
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
    rw [posicion,posicion,trazo,trazo,p,q,d]
    exact ⟨rfl,rfl⟩

theorem levantar (r a t n k : ℕ) :
    posicion r a (t+2^n*k) n = posicion r a t n ∧
    trazo r a (t+2^n*k) n = trazo r a t n := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨p,q⟩ := periodos le_rfl r a (t+2^n*k) (n:=n)
    rw [Nat.mul_succ,←Nat.add_assoc,p,q]
    exact ih

theorem bifurca (ha : a%2=1) (r t i : ℕ) :
    bitEn r a (t+2^i) i = !bitEn r a t i := by
  have e : entrada r a (t+2^i) = entrada r a t + 2^(16+i)*a := by
    unfold entrada
    rw [pow_add]
    ring
  have p := Cota.impar a (peso (16+i) (entrada r a t)) ha
  unfold bitEn Letras.bit
  rw [e,(alzar _ _ _).1]
  rcases Nat.mod_two_eq_zero_or_one (iterar (16+i) (entrada r a t)) with h|h <;>
    simp [Nat.add_mod _ (3^_ * a),h,p]

def aplica (j : ℕ) (F : ℕ → Ficha → ℕ) (i : ℕ) (f : Ficha) :=
  valor (F (destino j i false)) (Letras.paso j f false) +
  valor (F (destino j i true)) (Letras.paso j f true)

def cuenta : ℕ → ℕ → Ficha → ℕ
  | 0 => fun i _ => if i=1 then 0 else 1
  | n+1 => aplica (388-n) (cuenta n)

theorem muerto (n : ℕ) (f : Ficha) : cuenta n 1 f = 0 := by
  induction n generalizing f with
  | zero => simp [cuenta]
  | succ n ih =>
    rw [cuenta,aplica,absorbe,absorbe]
    cases Letras.paso (388-n) f false <;> cases Letras.paso (388-n) f true <;>
      simp [valor,ih]

def filaTotal (r a n : ℕ) (F : ℕ → Ficha → ℕ) :=
  ∑ t ∈ range (2^n), valor (F (posicion r a t n)) (trazo r a t n)

set_option maxRecDepth 6000 in
theorem siguienteFila (ha : a%2=1) (r n : ℕ) (F : ℕ → Ficha → ℕ) :
    filaTotal r a (n+1) F = filaTotal r a n (aplica (16+n) F) := by
  unfold filaTotal
  rw [pow_succ,Nat.mul_two,sum_range_add,←sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  obtain ⟨p,q⟩ := periodos le_rfl r a t (n:=n)
  rw [Nat.add_comm (2^n),posicion,posicion,trazo,trazo,p,q,bifurca ha]
  cases trazo r a t n <;> cases bitEn r a t n <;>
    simp [valor,aplica,add_comm]

theorem total (ha : a%2=1) (r : ℕ) (h : n+u=373) :
    filaTotal r a n (cuenta u) = cuenta 373 (arranque (peso 16 r)) (Letras.inicial r) := by
  induction n generalizing u with
  | zero =>
    have e : u=373 := by omega
    rw [e,filaTotal,pow_zero,range_one,sum_singleton,posicion,trazo,valor]
  | succ n ih =>
    rw [siguienteFila ha,show 16+n=388-u by omega,←cuenta]
    exact ih (by omega)

#print axioms levantar
#print axioms bifurca
#print axioms total
end EnlacePar
