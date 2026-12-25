import CodexBAvocetasMapasEstablesQuePidenMasTritos

/- Codex B · R2131 · Avocetas. En cada padre con fallos cofinales
hay infinitos planos completos y diferentes que se repiten en sendas
progresiones. Ocurre para las visitas libres y para la regla única. -/
namespace CodexBAvocetasInfinitosPlanosRepetidosEnUnSoloPadre
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion (Todos negativo incompatibles unica_todos Huecos)
open CodexBAvocetasMapasEstablesQuePidenMasTritos (Testigo cumbre tramo)
open CodexBAvocetasCadaProgresionImparContieneUnaReglaAlPrimerPaso (impar)
open CodexBAvocetasSiempreQuedaUnaContinuacionConFallos (sigue)

variable {r x y U V : ℕ}

theorem desde (p : 2≤r) (o : r%2=1) (h : Huecos r 16 2) (l : 2≤U) :
    ∃a,Testigo (r+modulo 16 2*a) U := by
  obtain ⟨q,_,v⟩ := sigue h l
  obtain ⟨t,g⟩ := tramo (x:=r+modulo 16 2*q) (by omega) (impar (by decide) o 2 q) l v
  have e : modulo 16 U=modulo 16 2*3^(U-2) := by
    rw [modulo,modulo,mul_assoc,←pow_add,Nat.add_sub_of_le l]
  refine ⟨q+3^(U-2)*t,?_⟩
  rw [mul_add,←add_assoc,←mul_assoc,←e]
  exact g

theorem distintos (a : Testigo x U) (b : Testigo y V) (l : cumbre U≤V) :
    (Todos x 16 (cumbre U) ∧ ¬Todos y 16 (cumbre U)) ∧
    (Unica x 16 (cumbre U) ∧ ¬Unica y 16 (cumbre U)) := by
  have g := negativo b.1 le_rfl l (dvd_zero _)
  rw [add_zero] at g
  have f := incompatibles g
  exact ⟨⟨unica_todos a.2.1,f⟩,⟨a.2.1,fun t=>f (unica_todos t)⟩⟩

def nivel : ℕ → ℕ
| 0 => 2
| i+1 => cumbre (nivel i)

theorem crece : Monotone nivel :=
  monotone_nat_of_le_succ (fun i=>by rw [nivel];exact Nat.le_add_right ..)

theorem familia (p : 2≤r) (o : r%2=1) (h : Huecos r 16 2) :
    ∃a : ℕ → ℕ,(∀i,Testigo (r+modulo 16 2*a i) (nivel i)) ∧
      ∀i j : ℕ,i<j → ∃U≥2,
        Todos (r+modulo 16 2*a i) 16 U ∧ ¬Todos (r+modulo 16 2*a j) 16 U ∧
        Unica (r+modulo 16 2*a i) 16 U ∧ ¬Unica (r+modulo 16 2*a j) 16 U := by
  have l (i : ℕ) : 2≤nivel i := crece (Nat.zero_le i)
  choose a t using fun i=>desde p o h (l i)
  refine ⟨a,t,fun i j f=>?_⟩
  have z := distintos (t i) (t j) (crece (show i+1≤j from f))
  exact ⟨nivel (i+1),l _,z.1.1,z.1.2,z.2⟩

end CodexBAvocetasInfinitosPlanosRepetidosEnUnSoloPadre
#print axioms CodexBAvocetasInfinitosPlanosRepetidosEnUnSoloPadre.desde
#print axioms CodexBAvocetasInfinitosPlanosRepetidosEnUnSoloPadre.distintos
#print axioms CodexBAvocetasInfinitosPlanosRepetidosEnUnSoloPadre.crece
#print axioms CodexBAvocetasInfinitosPlanosRepetidosEnUnSoloPadre.familia
