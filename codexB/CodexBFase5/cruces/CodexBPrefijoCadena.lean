import CodexBCuotaCadena

/- Codex B · Si todos los orígenes con dos impares adicionales
   a una fecha dada son impares, ningún camino de ese peso puede
   ser más corto. La igualdad en pares fuerza todo el prefijo. -/
namespace CodexBPrefijoCadena
open Salidas Reinicios CodexBTrazo CodexBDatosCadena CodexBDosPares
open CodexBCadenaAguda CodexBPruebaUnica
attribute [local irreducible] iterar T peso
variable {x j y d p c q z : ℕ}

def Impar (x j c : ℕ) := ∀ u, Origen x j c u → u%2=1
def Visita (x j y d : ℕ) := 0<y ∧ y<x ∧ iterar d y=iterar j x
def Empata (x j c y d : ℕ) := Visita x j y d ∧ pares d y=pares j x+c

theorem corto (a : Impar x j c) (h : Trazo d (peso j x+2) y (iterar j x)) :
    j+c+2≤d := by
  by_contra! s
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt s)
  have v := (nulo i (x:=2^i*y) (y:=y)).mpr rfl
  have w : Origen x j c (2^i*y) := by
    unfold Origen
    rw [e,add_comm]
    simpa only [zero_add] using junta v h
  have z := a _ w
  cases i with
  | zero => omega
  | succ i => rw [pow_succ',mul_assoc] at z;omega

theorem fuerza (a : Impar x j c) (g : iterar d y=iterar j x)
    (p : peso d y=peso j x+2+q) :
    j+c+2+q≤d ∧ (d=j+c+2+q → ∀ i<q, iterar i y%2=1) := by
  induction d generalizing q y with
  | zero => rw [peso] at p;omega
  | succ d ih =>
    cases q with
    | zero => exact ⟨corto a ⟨g,p⟩,fun _ i t=>by omega⟩
    | succ q =>
      rw [iterar] at g
      rw [peso] at p
      rcases Nat.mod_two_eq_zero_or_one y with l|l
      · have u := (ih (q:=q+1) g (by omega)).1
        exact ⟨by omega,fun h=>by omega⟩
      obtain ⟨u,f⟩ := ih (q:=q) g (by omega)
      refine ⟨by omega,?_⟩
      rintro t (_|i) h
      · rwa [iterar]
      rw [iterar]
      exact f (by omega) _ (by omega)

theorem limite (a : Impar x j c) (g : Visita x j y d)
    (p : peso j x+2≤peso d y) : pares j x+c≤pares d y := by
  obtain ⟨q,h⟩ := Nat.exists_eq_add_of_le p
  have w := (fuerza a g.2.2 h).1
  have v := cota j x
  unfold pares
  omega

theorem quita (a : Impar x j c) (g : Empata x j c y d)
    (p : peso j x+2≤peso d y) :
    ∃ q u, d=j+c+2+q ∧ Origen x j c u ∧ Rama u y q := by
  obtain ⟨q,h⟩ := Nat.exists_eq_add_of_le p
  have t := g.2
  have v := cota j x
  have b := cota d y
  unfold pares at t
  have w : d=j+c+2+q := by omega
  obtain ⟨u,f⟩ := (RamaImpar.racha q y).mp ((fuerza a g.1.2.2 h).2 w)
  have e := Cimas.subida q y u f
  refine ⟨q,iterar q y,w,⟨?_,?_⟩,u,e,f⟩
  · rw [←sumar,add_comm q,←w,g.1.2.2]
  have m := Cota.sumaPeso q (j+c+2) y
  rw [add_comm q (j+c+2),←w,peso_lleno ⟨u,f⟩] at m
  omega

theorem pon (b : Origen x j c z) (g : Rama z y q) (l : y<x) (p : 0<z) :
    Empata x j c y (j+c+2+q) := by
  obtain ⟨e,t,_⟩ := datos g
  have w := cota j x
  refine ⟨⟨origen g p,l,?_⟩,?_⟩
  · rw [add_comm _ q,sumar q,e,b.1]
  unfold pares
  rw [add_comm _ q,Cota.sumaPeso q,t,e,b.2]
  omega

end CodexBPrefijoCadena
#print axioms CodexBPrefijoCadena.corto
#print axioms CodexBPrefijoCadena.fuerza
#print axioms CodexBPrefijoCadena.limite
#print axioms CodexBPrefijoCadena.quita
#print axioms CodexBPrefijoCadena.pon
