/- La prioridad de R elige exactamente el primer índice de la clase
   20 módulo 27 desde la segunda fecha, o el terminal 1 si no lo hay. -/
import PrioridadVisita
namespace VisitaFuente
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal RaicesGrafo
variable {x y s t n m u v d r i j : Nat}

theorem final (p : Hasta x s d r) : Hoja x s := by
  induction p with
  | fin h => exact ⟨mismo _,h⟩
  | paso q _ ih => exact FechasTerminales.paso (baja q) ih

theorem primeraRacha (h : x+1=2^r*u) (q : 3^r*u=36*n+27) :
    Primera x n r := by
  induction r generalizing x u with
  | zero =>
    simp at h q
    exact cero.mpr (.inl (by omega))
  | succ r ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h q
    rw [impar (by omega)]
    apply ih (u:=3*u)
    · rw [Nat.mul_left_comm]; unfold T; split <;> omega
    rw [Nat.mul_left_comm]; exact q

theorem fecha (p : Hasta x s d r) (h : Fuente n s) :
    ∃ k u i, s+1=2^k*u ∧ u%2=1 ∧ 3^k*u=36*n+27 ∧ Primera x n i ∧ i+r=k+d := by
  obtain ⟨k,u,a,b,c⟩ := (valor h).1
  obtain ⟨i,w,e⟩ := regresa p (primeraRacha a c.symm)
  exact ⟨k,u,i,a,b,c.symm,w,e⟩

theorem identifica (g : 0<x) (p : Hasta x s d r) :
    (∃ i, Primera x n i) ↔ Fuente n s := by
  constructor
  · rintro ⟨i,a⟩
    obtain ⟨j,w,_⟩ := (cuenta p).mp a
    obtain ⟨t,b⟩ := hay (a:=16*n+11) (by omega)
    have hg := (final p).2
    have hs := (VecinasPrefijo.cota g (Classical.choose_spec (final p).1)).1
    obtain ⟨⟨_,q⟩,_⟩ := primera hs w b
    cases q with
    | fin => exact b
    | paso u _ => exact False.elim (hg _ u)
  intro h
  obtain ⟨_,_,i,_,_,_,w,_⟩ := fecha p h
  exact ⟨i,w⟩

theorem primeraExiste (h : iterar (i+2) x=Z n) :
    ∃ j m, Primera x m j := by
  rw [sumar i 2] at h
  obtain ⟨k,_,⟨m,c⟩,w⟩ := minimo (l:=i)
    (P:=fun j => ∃ t, Previa t (iterar j x)) ⟨n,dos.mpr h⟩
  exact ⟨k,m,c,fun j u v q => w j u ⟨v,q⟩⟩

theorem ausencia (g : 0<x) (p : Hasta x s d r) :
    s=1 ↔ ¬∃ i n, iterar (i+2) x=Z n := by
  constructor
  · rintro rfl ⟨i,n,u⟩
    obtain ⟨j,m,q⟩ := primeraExiste u
    have y := (valor ((identifica g p).mp ⟨j,q⟩)).2
    omega
  intro h
  apply Classical.byContradiction
  intro a
  have hs := (VecinasPrefijo.cota g (Classical.choose_spec (final p).1)).1
  obtain ⟨n,w⟩ := corresponde hs (final p).2 a
  obtain ⟨i,q⟩ := (identifica g p).mpr w
  exact h ⟨i,n,by rw [sumar i 2]; exact dos.mp q.1⟩

theorem mismoFinal (g : 0<x) (p : Hasta x s d r) (q : Hasta x t u v) : s=t := by
  by_cases e : s=1
  · exact e.trans ((ausencia g q).mpr ((ausencia g p).mp e)).symm
  have hs := (VecinasPrefijo.cota g (Classical.choose_spec (final p).1)).1
  obtain ⟨n,w⟩ := corresponde hs (final p).2 e
  exact FuenteTerminal.unica w ((identifica g q).mp ((identifica g p).mpr w))

end VisitaFuente
#print axioms VisitaFuente.fecha
#print axioms VisitaFuente.identifica
#print axioms VisitaFuente.ausencia
#print axioms VisitaFuente.mismoFinal
