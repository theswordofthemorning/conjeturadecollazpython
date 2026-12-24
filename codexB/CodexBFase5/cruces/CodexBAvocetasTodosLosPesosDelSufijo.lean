import CodexBAvocetasLosDosCocientesDeUnaVisita

/- Codex B · R1261 · Avocetas. Una visita de peso v suministra representaciones de todos los residuos ternarios de orden u hasta v. Cada impar que se omite ahorra al menos una fecha. -/
namespace CodexBAvocetasTodosLosPesosDelSufijo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasLaAlturaDeUnSoloRepresentante (Origen desde)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista estreno positiva testigo)
open CodexBAvocetasDosAntecesoresDelPisoInferior (Interior Libera Pendiente Reducida)
open CodexBAvocetasLaBajadaEsUnAntecesor (solo_firma)
open CodexBAvocetasTrasladarLaParejaAlta (baja)
open CodexBAvocetasElPesoUnoSeResuelveEnSeis (positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLosDosCocientesDeUnaVisita (inversa sube divide)

theorem final (l : u≤peso k x) :
    ∃j n, j+peso k x≤k+u ∧ peso j n=u ∧ iterar j n=iterar k x := by
  induction k generalizing x with
  | zero =>
    rw [peso] at l
    exact ⟨0,x,by rw [peso];omega,by rw [peso];omega,rfl⟩
  | succ k ih =>
    rcases l.eq_or_lt with e | e
    · exact ⟨k+1,x,by omega,e.symm,rfl⟩
    rw [peso] at e
    have b : u≤peso k (T x) := by omega
    obtain ⟨j,n,t,g,h⟩ := ih b
    refine ⟨j,n,?_,g,?_⟩
    · rw [peso];omega
    rw [iterar];exact h

theorem recorta (l : u≤peso k x) (h : iterar k x=z) :
    ∃j i, j+peso k x≤k+u ∧ Firma j i u (z%3^u) := by
  obtain ⟨j,n,t,g,b⟩ := final l
  exact ⟨j,_,t,(inversa g (b.trans h)).1⟩

theorem menor (f : Firma d i w y) (l : u≤w) :
    ∃m, m+w≤d+u ∧ Origen u (y%3^u) m := by
  obtain ⟨j,n,a,g⟩ := recorta (show u≤peso d i by rw [f.cuenta];exact l) f.valor
  obtain ⟨m,t,p⟩ := desde g
  rw [f.cuenta] at a
  exact ⟨m,by omega,p⟩

end CodexBAvocetasTodosLosPesosDelSufijo
#print axioms CodexBAvocetasTodosLosPesosDelSufijo.final
#print axioms CodexBAvocetasTodosLosPesosDelSufijo.recorta
#print axioms CodexBAvocetasTodosLosPesosDelSufijo.menor
