import CodexBTritoUniversal

/- Codex B · El paso de 28 al padre 33279 fija la parte binaria
   de la ecuación de la otra rama. Basta una congruencia en el
   padre previo, de cinco o seis tritos, para construir al rival. -/
namespace CodexBCongruenciaDelCruce
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBUltimoBrazo CodexBCortesPorPadre
open CodexBNudoDeV (En dentro)
open CodexBNudoCorto CodexBCincoPuertas CodexBDosExcepciones
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r t m k c w b a : ℕ}

def coef (r : ℕ) := if r%65536=28415 then 81 else 27
def suma (r : ℕ) := if r%65536=28415 then 77 else if r%65536=5147 then 35 else 31

def encaja (t r : ℕ) :=
  4*iterar 16 t%(coef r*9)=(coef r*r+suma r)%(coef r*9)
instance (t r : ℕ) : Decidable (encaja t r) := by unfold encaja;infer_instance

theorem base (p : Nudo t 33279 w b) :
    ∃ j, iterar 16 w=1983+4096*j ∧ V b=3178+6561*j := by
  obtain ⟨j,g,e⟩ := CodexBRestosDeEntrada.clave p
  rw [show puerta 33279=1983 by decide] at g e
  rw [show iterar 12 1983=3178 by decide +kernel] at e
  exact ⟨j,g,e⟩

theorem binario (p : Nudo t 33279 w b) : 4*iterar 16 w%65536=7932 := by
  obtain ⟨j,g,e⟩ := base p
  have h := CodexBNudoDeV.cuatro p.2.1
  rw [V] at e
  omega

theorem datos (q : Padre r) (h : opuesto r) :
    (coef r*r+suma r)%65536=7932 ∧ coef r*r+suma r<coef r*589824 := by
  have u := (CodexBTachaPadres.padres.2 _ q).2
  unfold coef suma
  rcases h with e|⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> norm_num <;> omega

theorem ternario (p : En t w) (r : ℕ) :
    4*iterar 16 w%(coef r*9)=4*iterar 16 t%(coef r*9) := by
  have g := CodexBRestosDeEntrada.prefijo p
  unfold coef;split <;> omega

theorem aritmetica (p : Nudo t 33279 w b) (q : Padre r) (h : opuesto r) (e : encaja t r) :
    ∃ a, En r a ∧ 4*iterar 16 w=coef r*a+suma r := by
  obtain ⟨i,j⟩ := datos q h
  have co : (coef r*9).Coprime 65536 := by unfold coef;split <;> decide
  have l : 4*iterar 16 w ≡ coef r*r+suma r [MOD coef r*9*65536] :=
    (Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨Eq.trans (ternario p.1 r) e,Eq.trans (binario p) i.symm⟩
  rw [show coef r*9*65536=coef r*589824 by ring] at l
  rw [Nat.ModEq,Nat.mod_eq_of_lt j] at l
  let n := 4*iterar 16 w/(coef r*589824)
  have d := Nat.mod_add_div (4*iterar 16 w) (coef r*589824)
  rw [l] at d
  refine ⟨_,dentro q n,?_⟩
  rw [P,mul_add,←mul_assoc (coef r) 589824,add_right_comm]
  exact d.symm

end CodexBCongruenciaDelCruce
#print axioms CodexBCongruenciaDelCruce.base
#print axioms CodexBCongruenciaDelCruce.binario
#print axioms CodexBCongruenciaDelCruce.datos
#print axioms CodexBCongruenciaDelCruce.aritmetica
