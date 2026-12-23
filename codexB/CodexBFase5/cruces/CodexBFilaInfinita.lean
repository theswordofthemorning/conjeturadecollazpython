import CodexBFilaDePadres
import CodexBFilaSinHuecos
import CodexBTachaPadres
import CodexBPrefijosDeForma

/- Codex B · Paso de las dos listas finitas a infinitas filas de V.
   Las mismas fechas sirven incluso en la fila de índice cero. -/
namespace CodexBFilaInfinita
open Salidas Reinicios IgualdadIdentitaria CodexBIdentidad CodexBVertice
open CodexBCincoDescartes CodexBDireccionPar
attribute [local irreducible] T iterar peso camino
variable {k t r z w x : ℕ}

def origen (k t n r : ℕ) := r+589824*(t+2^k*n)
def destino (z w n : ℕ) := z+3^(w+2)*n
def Base (k t z w r : ℕ) :=
  iterar (16+k) (589824*t+r)=z ∧ peso (16+k) (589824*t+r)=w

theorem expresa (k t n r : ℕ) :
    origen k t n r=589824*t+r+2^(16+k)*9*n := by
  rw [origen,pow_add]
  ring

theorem levanta (p : Base k t z w r) (n : ℕ) :
    iterar (16+k) (origen k t n r)=destino z w n ∧
    peso (16+k) (origen k t n r)=w := by
  have a := tramo (show (16+k)+0=16+k by omega) (589824*t+r) 9 n
  rw [expresa,destino,a.1,a.2,p.1,p.2,pow_add,pow_zero,one_mul]
  exact ⟨rfl,rfl⟩

theorem uve (p : Base k t z w r) (u : z%3=2) (n : ℕ) :
    camino (15+k+w) (origen k t n r)=2*destino z w n ∧
    EsV (2*destino z w n) := by
  obtain ⟨a,b⟩ := levanta p n
  have e := anterior (origen k t n r) (15+k)
  rw [show 15+k+1=16+k by omega,a,b] at e
  refine ⟨e,?_⟩
  rw [EsV,destino,pow_succ]
  generalize 3^(w+1)=A
  rw [mul_right_comm A 3 n];omega

theorem excluye (p : Base k t z w r) (q : Base k t z w 0)
    (v : 0<t) (n : ℕ) :
    Descarta (origen k t n r) (9*(t+2^k*n)) := by
  unfold origen
  apply descarta (by omega) (by omega)
  refine (shortcut _ _).mpr ⟨16+k,k,?_⟩
  have a := (levanta p n).1
  have h := (levanta q n).1
  rw [origen,zero_add,sumar,show 589824*(t+2^k*n)=2^16*(9*(t+2^k*n)) by ring,
    CodexBEsquivaPunto.parte] at h
  exact a.trans h.symm

/-- En la propia V ya se está por debajo incluso del socio 9t. -/
theorem ya_bajo (u : 2*z<9*t) (v : 2*3^(w+2)≤9*2^k) (n : ℕ) :
    2*destino z w n<9*(t+2^k*n) := by
  rw [destino,mul_add,mul_add,←mul_assoc,←mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le u (Nat.mul_le_mul_right n v)

end CodexBFilaInfinita
#print axioms CodexBFilaInfinita.levanta
#print axioms CodexBFilaInfinita.uve
#print axioms CodexBFilaInfinita.excluye
#print axioms CodexBFilaInfinita.ya_bajo
