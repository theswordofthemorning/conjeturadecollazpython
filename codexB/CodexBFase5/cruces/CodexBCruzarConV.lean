import CodexBArbolDeSalida

/- Codex B · Se puede atravesar un corte cuando es la V de otro
   viajero. El origen puede ser mínimo aun entre todos los positivos
   en la regla anterior y seguir alto un paso después del corte. -/
namespace CodexBCruzarConV
open Salidas (T iterar sumar)
open CodexBRedPorPrimerCorte
open CodexBRedAmpliada (conserva)
open CodexBEnsayoDeCorte (permite)
open CodexBEncuentroDieciseis (viajero grande en)
open CodexBUltimoBrazo (V)
open CodexBRedesEn31483 (primera)
attribute [local irreducible] T iterar QuinceMenos.pendientes
variable {x y z i j d : ℕ}

def mas (z : ℕ) := permite z ∨ z%3=1

theorem prolonga (h : sigue permite x d) : sigue mas x d :=
  fun i a=>Or.inl (h i a)

theorem incluye (h : junto permite x y) : junto mas x y := by
  obtain ⟨z,⟨i,a,g⟩,j,b,f⟩ := h
  exact ⟨z,⟨i,prolonga a,g⟩,j,prolonga b,f⟩

theorem cadena (h : CodexBRedesEn31483.union17 x y) : junto mas x y :=
  incluye (CodexBRedAmpliada.mixta h)

theorem uno (p : viajero y) (f : iterar d x=V y) :
    iterar (d+1) x = iterar 1 y ∧ 2*iterar (d+1) x=V y := by
  have v := CodexBNudoDeV.cuatro (en p)
  rw [sumar,f]
  simp only [iterar,T,V]
  split_ifs <;> omega

theorem cruza (p : viajero y) (a : sigue permite x d) (f : iterar d x=V y) :
    junto mas x y := by
  have l : sigue mas x (d+1) := by
    intro i u
    rcases lt_or_eq_of_le (show i≤d by omega) with v|rfl
    · exact prolonga a i v
    exact Or.inr (by rw [f,V];omega)
  have b : sigue mas y 1 :=
    fun _ i=>Or.inl (CodexBCubreHastaVeintiocho.primer_tramo p (by omega))
  exact ⟨_,⟨_,l,(uno p f).1⟩,_,b,rfl⟩

structure Cruce (x y d : ℕ) : Prop where
  partida : viajero x
  destino : viajero y
  menor : y<x
  corte : salida permite x (V y)
  primera_antes : minima permite x
  anterior : primera x
  distintos : ¬junto permite x y
  contacto : iterar d x=V y
  cita : iterar (d+1) x = iterar 1 y
  por_encima : ∀ i≤d+1, x ≤ iterar i x
  conjunto : junto mas x y
  pierde : ¬minima mas x

theorem certifica (p : viajero x) (q : viajero y) (l : y<x) (t : 2*x<V y)
    (m : minima permite x) (a : sigue permite x d) (f : iterar d x=V y)
    (g : ¬permite (V y)) : Cruce x y d := by
  have v := grande q
  have u : 0<y := by omega
  have j := cruza q a f
  obtain ⟨b,h⟩ := uno q f
  refine ⟨p,q,l,⟨⟨d,a,f⟩,g⟩,m,CodexBRedAmpliada.conserva p m,
    fun r=>l.not_ge (m _ u r),f,b,?_,j,fun r=>l.not_ge (r _ u j)⟩
  intro i e
  rcases le_or_gt i d with s|s
  · exact m _ (BasesPadres.positivo _ _ (by omega))
      ⟨_,⟨i,quedan a s,rfl⟩,comienza _ _⟩
  rw [show i=d+1 by omega]
  omega

end CodexBCruzarConV
#print axioms CodexBCruzarConV.cadena
#print axioms CodexBCruzarConV.uno
#print axioms CodexBCruzarConV.cruza
#print axioms CodexBCruzarConV.certifica
