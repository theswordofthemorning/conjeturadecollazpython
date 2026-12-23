import CodexBCongruenciaDelCruce

/- Codex B · Las tres ecuaciones son suficientes y necesarias.
   Se reconstruye la llegada en 28 a partir de la del 33279 en 14. -/
namespace CodexBFormaDelCruce
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBUltimoBrazo CodexBCortesPorPadre
open CodexBNudoDeV (En)
open CodexBNudoCorto CodexBCincoPuertas CodexBDosExcepciones
open CodexBCongruenciaDelCruce
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r t s w b a z : ℕ}

theorem marca (p : En r a) : a%65536=r%65536 := by have := p.2;omega

theorem inversa (p : Nudo t 33279 w b) (q : En r a) (h : opuesto r)
    (e : 4*iterar 16 w=coef r*a+suma r) : 4*iterar 16 a=9*V b+14 := by
  obtain ⟨j,u,v⟩ := base p
  have g := (alzar 16 (a%65536) (a/65536)).1
  rw [show 2^16=65536 by decide,Nat.mod_add_div] at g
  unfold coef suma at e
  have d := marca q
  rcases h with l|⟨l,_⟩|⟨l,_⟩
  · rw [d,l,show iterar 16 5147=125252 by decide +kernel,
      show peso 16 5147=13 by decide +kernel] at g
    rw [l] at e;norm_num at e;omega
  · rw [d,l,show iterar 16 28415=2073869 by decide +kernel,
      show peso 16 28415=14 by decide +kernel] at g
    rw [l] at e;norm_num at e;omega
  rw [d,l,show iterar 16 31847=774791 by decide +kernel,
    show peso 16 31847=13 by decide +kernel] at g
  rw [l] at e;norm_num at e;omega

theorem nudo (q : En r a) (l : Cita 33279 s 14 b z) (h : s%9=0)
    (e : 4*iterar 16 a=9*V b+14) : Nudo r s a z := by
  have i : b%65536=33279 := by have := l.1.2;omega
  have f : puerta s=3455 := by rw [puerta,ite_eq_left h]
  have d := alzar 14 33279 (4*(b/65536))
  rw [←mul_assoc,show 2^14*4=65536 by decide,
    show 33279+65536*(b/65536)=b by omega,show peso 14 33279=11 by decide +kernel,
    show iterar 14 33279=359830 by decide +kernel,l.2.2] at d
  rw [V] at e
  have u : iterar 16 a=puerta s+4096*(54+108*(b/65536)) := by omega
  refine ⟨q,l.2.1,⟨_,u⟩,?_⟩
  rw [show 28=16+12 by decide,Salidas.sumar,u,(levanta (cinco l.2.1.1) _).1,f,
    show iterar 12 3455=5536 by decide +kernel]
  omega

theorem fuerza (p : Nudo t 33279 w b) (q : En r a) (e : 4*iterar 16 a=9*V b+14) :
    opuesto r ∧ 4*iterar 16 w=coef r*a+suma r := by
  have k := CodexBCortesDeRama.trece q e p
  rw [q.2] at k
  refine ⟨k,?_⟩
  unfold coef suma
  rcases CodexBCortesDeRama.pares q e p with ⟨i,f⟩|⟨i,f⟩|⟨i,f⟩ <;>
    rw [←marca q,i] <;> rw [V] at f <;> norm_num <;> omega

theorem ida (p : Nudo t 33279 w b) (l : Cita 33279 s 14 b z) (h : s%9=0)
    (q : Nudo r s a z) : opuesto r ∧ encaja t r := by
  have e := CodexBDosLecturas.otra q l (by rw [puerta,ite_eq_left h])
    (by have := l.1.2;omega)
  obtain ⟨k,u⟩ := fuerza p q.1 e
  refine ⟨k,?_⟩
  rw [encaja,←ternario p.1 r,u,CodexBNudoDeV.origen q.1,P,mul_add,
    add_right_comm,←mul_assoc (coef r) 589824,show coef r*589824=coef r*9*65536 by ring,
    mul_assoc _ 65536,Nat.add_mul_mod_self_left]

theorem vuelta (p : Nudo t 33279 w b) (l : Cita 33279 s 14 b z) (h : s%9=0)
    (q : Padre r) (g : opuesto r) (u : encaja t r) :
    ∃ a, Nudo r s a z ∧ 4*iterar 16 a=9*V b+14 ∧ 4*iterar 16 w=coef r*a+suma r := by
  obtain ⟨a,f,e⟩ := aritmetica p q g u
  have d := inversa p f g e
  exact ⟨a,nudo f l h d,d,e⟩

theorem iff_cruce (p : Nudo t 33279 w b) (l : Cita 33279 s 14 b z) (h : s%9=0)
    (r : ℕ) : (∃ a, Nudo r s a z) ↔ Padre r ∧ opuesto r ∧ encaja t r := by
  constructor
  · rintro ⟨a,q⟩
    exact ⟨q.1.1,ida p l h q⟩
  rintro ⟨q,g,u⟩
  obtain ⟨a,d,_⟩ := vuelta p l h q g u
  exact ⟨a,d⟩

end CodexBFormaDelCruce
#print axioms CodexBFormaDelCruce.inversa
#print axioms CodexBFormaDelCruce.nudo
#print axioms CodexBFormaDelCruce.fuerza
#print axioms CodexBFormaDelCruce.vuelta
#print axioms CodexBFormaDelCruce.iff_cruce
