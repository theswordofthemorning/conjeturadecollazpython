import Celdas
import DosSeries

/-! La base basta incluso si todas las fichas sobreviven. Se leen todas
    las filas por suma y reducción módulo base menos uno. -/
namespace Letras
open Finset QuinceMenos IgualdadIdentitaria

def comienzo (x : ℕ) : Vector :=
  ⟨1055*x^11+715*x^12+270*x^13+60*x^14+5*x^15, 0,
   1570*x^11+1750*x^12+980*x^13+325*x^14+65*x^15+5*x^16, 0⟩

def correr (x : ℕ) : ℕ → Vector
  | 0 => comienzo x
  | n+1 => mover x (16+n) (correr x n)

def resultado (n : ℕ) : ℕ :=
  let x := 2^(n+14)
  let v := correr x n
  1 + (v.a + v.p + v.b + v.q) % (x-1)

theorem origenes (F : Ficha → ℕ) :
    masa 0 F =
      (1055*F ⟨11,true,false⟩ + 715*F ⟨12,true,false⟩ + 270*F ⟨13,true,false⟩ +
      60*F ⟨14,true,false⟩ + 5*F ⟨15,true,false⟩ + 0*F ⟨16,true,false⟩) +
      (1570*F ⟨11,false,false⟩ + 1750*F ⟨12,false,false⟩ + 980*F ⟨13,false,false⟩ +
      325*F ⟨14,false,false⟩ + 65*F ⟨15,false,false⟩ + 5*F ⟨16,false,false⟩) := by
  unfold masa
  simp only [pow_zero,range_one,sum_singleton,ciclo,valor]
  rw [Raices.padres,List.sum_toFinset _ Raices.distintos]
  exact entrada (fun w a => F ⟨w,a,false⟩)

theorem empieza (x : ℕ) : vector 0 x = comienzo x := by
  unfold vector
  rw [origenes,origenes,origenes,origenes]
  simp [comienzo,pesos,A,B,P,Q]

theorem llega {n x : ℕ} (h : 6800*2^n < x) :
    vector n x = correr x n := by
  induction n with
  | zero => exact empieza _
  | succ n ih =>
    have b : 6800*2^n<x := by rw [pow_succ] at h; omega
    rw [transferir b, ih b, correr]

theorem leer (n : ℕ) : #(candidatos n) = resultado n := by
  let x := 2^(n+14)
  have hu : 6800*2^n < x-1 := by
    have : 0<2^n := by positivity
    unfold x
    rw [pow_add]
    omega
  have a := modulo n (x-1) hu
  rw [Nat.sub_add_cancel (by omega : 1≤x),suma_cuatro x,agregar,agregar,agregar] at a
  rw [exacto,←a]
  change 1 + ((vector n x).a + (vector n x).p + (vector n x).b + (vector n x).q) % (x-1) = _
  rw [llega (by omega : 6800*2^n < x)]
  rfl

#print axioms origenes
#print axioms empieza
#print axioms llega
#print axioms leer
end Letras
