/- Un mínimo no puede descender antes del primer evento. La
   primera caída por tanto obliga a una marca con fecha acotada. -/
import MargenesMarca
namespace AntesDelEvento
open Salidas TechoTerminal MinimosTecho PrimeraMarca ConexionMarca
open EsperaMarcas
variable {x y M X i j k v n a : Nat}

theorem desplazar (g : ∀ j, j<i → Limpio M (iterar j x)) (n : Nat) :
    Primera M x n ↔ Primera M (iterar i x) n := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih =>
    rw [ih (fun j t => g j (by omega)),sumar i 1]
    exact omitir (g i (by omega))

theorem previo (p : Minimo M x)
    (g : ∀ j, j<i → Limpio M (iterar j x)) : x≤iterar i x := by
  by_cases t : iterar i x≤M
  · apply p.2.2
    apply (conexion (by have := p.1; omega) p.2.1
      (TerminalesHuella.positivo (by have := p.1; omega) _) t).mpr
    exact ⟨⟨i,0,rfl⟩,desplazar g⟩
  have := p.2.1
  omega

theorem obliga (p : Minimo M x) (b : iterar i x<x) :
    ∃ n v, v<i ∧ Fecha M x n v := by
  have e : ∃ j, j<i ∧ ∃ n, Evento M (iterar j x) n := by
    apply Classical.byContradiction
    intro r
    exact Nat.not_lt_of_ge (previo p (fun j u n t => r ⟨j,u,n,t⟩)) b
  obtain ⟨j,v,n,t⟩ := e
  clear b
  induction j using Nat.strongRecOn generalizing n with
  | ind j ih =>
    by_cases l : ∀ k, k<j → Limpio M (iterar k x)
    · exact ⟨n,j,v,t,l⟩
    apply Classical.byContradiction
    intro h
    exact l (fun k u a d => h (ih k u (by omega) a d))

theorem hastaMarca (p : Minimo M x) (v : 2*x≤M) (b : iterar i x<x) :
    ∃ n j, j+2<i ∧ Fecha M x n j ∧ iterar (j+2) x=27*n+20 := by
  obtain ⟨n,j,u,s⟩ := obliga p b
  have t : iterar (j+2) x=27*n+20 := by rw [sumar]; exact s.1.2
  refine ⟨n,j,?_,s,t⟩
  have e := formas.mp s.1
  by_cases w : i=j+1
  · subst i
    rw [sumar j 1] at b
    change T (iterar j x)<x at b
    unfold T at b; split at b <;> omega
  by_cases z : i=j+2
  · subst i; omega
  omega

theorem unica (p : Minimo M x) (q : Minimo M y) (s : Primera M x n)
    (t : Primera M y n) : x=y := by
  obtain ⟨_,u,v,a⟩ := (DetectorTecho.exacto (by have := p.1; omega) p.2.1).mp s
  obtain ⟨_,w,z,b⟩ := (DetectorTecho.exacto (by have := q.1; omega) q.2.1).mp t
  rw [← FuenteTerminal.unica v z] at b
  have r := Red.unir a (.vuelta b)
  exact Nat.le_antisymm (p.2.2 _ r) (q.2.2 _ (.vuelta r))

end AntesDelEvento
#print axioms AntesDelEvento.desplazar
#print axioms AntesDelEvento.previo
#print axioms AntesDelEvento.obliga
#print axioms AntesDelEvento.hastaMarca
#print axioms AntesDelEvento.unica
