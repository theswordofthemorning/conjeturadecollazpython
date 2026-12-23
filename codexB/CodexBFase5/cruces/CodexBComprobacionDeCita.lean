import CodexBArbolesDeCita

/- Codex B · El control comprueba que las fechas dictadas por
   cada origen corresponden a una misma primera reunión. -/
namespace CodexBComprobacionDeCita
open Salidas (T iterar)
open Reinicios (peso)
open CodexBResiduoTrazo CodexBLecturaDeCita CodexBArbolesDeCita
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y r s j g k w : ℕ}

def admite (r : ℕ) := Nat.testBit prefijos (r%1024)
def disponible (r : ℕ) := admite r &&
  decide (r%9=0 ∨ r%9=1 ∨ r%9=3 ∨ r%9=6 ∨ r%9=7)

def leeBien (r : ℕ) :=
  !disponible r || (List.range 11).all fun j=>valida (lector j) j (r%modulo j 2)

def tipo (x : ℕ) :=
  bif inicio.testBit (x%729) then 0 else bif pasoUno.testBit (x%729) then 1 else 2

def fecha (x : ℕ) :=
  let t := tipo x
  bif t == 2 then
    bif x%8 != 7 then 4 else bif x%16 != 15 then 5 else
    bif x%32 != 31 then 6 else bif x%64 != 63 then 7 else
    bif x%128 != 127 then 8 else bif x%256 != 255 then 9 else 10
  else t

def cita (x k : ℕ) :=
  (tipo x=0 ∧ k=0) ∨ (tipo x=1 ∧ k=1) ∨
  (tipo x=2 ∧ 4≤k ∧ (x+1)%2^(k-1)=2^(k-2))

instance (x k : ℕ) : Decidable (cita x k) := by unfold cita; infer_instance

def inicial (g j r w : ℕ) := r+modulo j 2*(g/3^(2+w))

def comprueba (s g j : ℕ) :=
  match lee (lector j) g 12 with
  | none => true
  | some (r,w) =>
    let x := inicial g j r w
    let k := fecha x
    decide (k≤j ∧ cita x k ∧
      iterar k x = iterar (16-j+k) s ∧
      (k=0 ∨ iterar (k-1) x%2≠iterar (16-j+(k-1)) s%2) ∧
      s<x ∧ 589824<modulo j 2*3^(peso 16 s-w))

def certifica (s : ℕ) :=
  let g := iterar 16 s
  admite s && (List.range 11).all (comprueba s g)

theorem extrae (p : certifica s=true) (l : j≤10)
    (a : lee (lector j) (iterar 16 s) 12=some (r,w))
    (e : x = inicial (iterar 16 s) j r w) (q : k=fecha x) :
    k≤j ∧ cita x k ∧ iterar k x = iterar (16-j+k) s ∧
    (k=0 ∨ iterar (k-1) x%2≠iterar (16-j+(k-1)) s%2) ∧
    s<x ∧ 589824<modulo j 2*3^(peso 16 s-w) := by
  rw [certifica,Bool.and_eq_true] at p
  have h := List.all_eq_true.mp p.2 j (List.mem_range.mpr (by omega))
  simpa only [comprueba,a,decide_eq_true_eq,←e,←q] using h

end CodexBComprobacionDeCita
#print axioms CodexBComprobacionDeCita.extrae
