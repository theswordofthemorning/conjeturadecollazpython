/- Aplicación de la demora en la componente real de un lado.
   Se cuentan fechas, sin presuponer que los índices sean nuevos. -/
import DemoraVisitas
namespace VisitasSalida
open Salidas VecinasPrefijo SalidaTerminal TerminalesHuella
open RedHuellas ComponenteTerminal SincroniaHuellas
variable {L H x n i j k m t K b : Nat}

theorem existe (p : Primera L H x n m) : ∃ K, Encuentro x n K := by
  obtain ⟨r,_,e,_⟩ := interior p.1.2.2
  rw [← sumar] at e
  obtain ⟨K,_,v,u⟩ := RaicesGrafo.minimo (P:=fun i => iterar i x=27*n+20) e
  exact ⟨K,v,u⟩

theorem previo (p : Primera L H x n m) (q : Encuentro x n K) : m<K := by
  apply Nat.lt_of_not_ge
  intro g
  have v := p.2 K g
  rw [q.1] at v
  apply p.1.2.1
  intro t h
  rcases ((forma p.1.2.2).2 t).mp h with a|a
  · exact p.1.1 t a
  have u : Baja (27*n+20) (18*n+13) := .inr (.inr (.inl ⟨by omega,by omega⟩))
  exact v t (FechasTerminales.paso u a)

theorem barrera (p : Primera L H x n m) (q : Encuentro x n K)
    (l : Lista x H K (b+2)) : ∀ i, i≤H+3*b+3 → Dentro L H x (iterar i x) := by
  have := demora p.1.2.2 q l
  exact fun i h => p.2 i (by omega)

theorem cuatro (p : Primera L H x n m) (q : Encuentro x n K)
    (l : Lista x H K 3) : ∀ i, i≤H+6 → Dentro L H x (iterar i x) :=
  barrera (b:=1) p q l

theorem borde (p : Primera L H x n m) (q : Encuentro x n K)
    (l : Lista x H K (b+2)) (h : m+1≤H+3*b+5) :
    Marca x (m+4) ∧ (Marca x m ∨ ∃ i, i+1=m ∧ Marca x i) ∧
    ∃ k, iterar m x=16*k+3 ∧ k%3=2 := by
  obtain ⟨j,_,u,w,i,c,g,v,t⟩ := l
  have a := tercera p.1.2.2 q g u v w
  have y : H+3*b+3≤i := by
    cases b with
    | zero => omega
    | succ b =>
      have := espacio t v
      omega
  have := separacion v w g
  obtain ⟨e,_,z⟩ := antes p.1.2.2 q (by omega) u w
  refine ⟨e ▸ w,?_,z⟩
  by_cases o : i=m
  · exact Or.inl (o ▸ v)
  exact Or.inr ⟨i,by omega,v⟩

end VisitasSalida
#print axioms VisitasSalida.existe
#print axioms VisitasSalida.previo
#print axioms VisitasSalida.cuatro
#print axioms VisitasSalida.borde
