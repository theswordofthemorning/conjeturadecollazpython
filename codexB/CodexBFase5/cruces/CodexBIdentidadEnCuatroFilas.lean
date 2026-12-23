import CodexBCuatroFormulasParaTodos

/- Codex B · R203. El reloj de cuatro filas conserva los
   encuentros de TODOS los naturales positivos, con los dos
   desfases libres. El código de 1 es el 0 absorbente. -/
namespace CodexBIdentidadEnCuatroFilas
open Salidas (T iterar)
open CodexBAntesDeDosImpares (toma sigue indice valor reduce par impar propia identifica
  coordenadas vuelta)
open CodexBCuatroFormulasParaTodos (cero)
open IgualdadIdentitaria (Identicos Collatz llega_a_1_iff identicos_trans identicos_refl identicos_symm)
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {r s x y i j : ℕ}
set_option maxHeartbeats 1850000

theorem uno : toma 1=0 := by rw [toma,ite_eq_left le_rfl]

theorem dos : toma 2=0 := by rw [par (by decide) (by decide)];exact uno

theorem recupera (r : ℕ) : toma (valor r)=r := by
  rcases Nat.eq_zero_or_pos r with e|p
  · subst r;exact uno
  have h := coordenadas p
  rw [propia h.2.2.1,h.2.2.2.1]

theorem imagen (r : ℕ) : Identicos (valor r) (valor (sigue r)) := by
  rcases Nat.eq_zero_or_pos r with e|p
  · subst r;rw [cero];exact identicos_refl _
  obtain ⟨k,h,_⟩ := vuelta p
  exact (CodexBIdentidad.shortcut ..).mpr ⟨k+1,0,by rw [h,iterar]⟩

theorem serie (r n : ℕ) : Identicos (valor r) (valor (sigue^[n] r)) := by
  induction n with
  | zero => exact identicos_refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact identicos_trans ih (imagen _)

theorem movimiento (p : 0<x) :
    toma (T x)=toma x ∨ toma (T x)=sigue (toma x) := by
  by_cases h : x=1
  · subst x;left;rw [show T 1=2 by decide +kernel,uno,dos]
  by_cases b : x%2=0
  · left;rw [T,ite_eq_left b,par (x:=x) (by omega) b]
  by_cases t : x%4=3
  · right
    rw [propia t,sigue,T,ite_eq_right b,indice,show (3*x+1)/2=6*((x+1)/4)-1 by omega]
  have q : T x=(3*x+1)/2 := by rw [T,ite_eq_right b]
  left
  rw [impar (x:=x) (by omega) (by omega),par (x:=T x) (by omega) (by omega),
      show T x/2=(3*x+1)/4 by omega]

theorem fecha (p : 0<x) (n : ℕ) :
    ∃ i≤n, sigue^[i] (toma x)=toma (iterar n x) := by
  induction n with
  | zero => exact ⟨0,le_rfl,by rw [iterar];rfl⟩
  | succ n ih =>
    obtain ⟨i,l,h⟩ := ih
    rw [CodexBVisita.paso]
    rcases movimiento (BasesPadres.positivo n x p) with e|e
    · exact ⟨i,by omega,h.trans e.symm⟩
    exact ⟨i+1,by omega,by rw [Function.iterate_succ_apply',h,e]⟩

def Reunion (r s : ℕ) := ∃ i j, sigue^[i] r=sigue^[j] s

theorem exacto (p : 0<x) (q : 0<y) : Identicos x y ↔ Reunion (toma x) (toma y) := by
  constructor
  · intro g
    obtain ⟨u,v,t⟩ := (CodexBIdentidad.shortcut ..).mp g
    obtain ⟨i,_,a⟩ := fecha p u
    obtain ⟨j,_,b⟩ := fecha q v
    exact ⟨i,j,by rw [a,b,t]⟩
  rintro ⟨i,j,e⟩
  have a := identicos_trans (identifica p) (serie _ i)
  have b := identicos_trans (identifica q) (serie _ j)
  rw [e] at a
  exact identicos_trans a (identicos_symm b)

theorem llega (r : ℕ) : Identicos (valor r) 1 ↔ ∃ n, sigue^[n] r=0 := by
  have p : 0<valor r := by unfold valor;split <;> omega
  rw [exacto p (by decide),recupera,uno]
  have z : Function.IsFixedPt sigue 0 := cero
  exact ⟨fun ⟨i,j,h⟩=>⟨i,h.trans (z.iterate j)⟩,fun ⟨i,h⟩=>⟨i,0,h⟩⟩

theorem todos : Collatz ↔ ∀ r, ∃ n, sigue^[n] r=0 := by
  refine ⟨fun g r=>(llega r).mp ((llega_a_1_iff _).mp (g _ ?_)),?_⟩
  · unfold valor;split <;> omega
  intro h x p
  exact (llega_a_1_iff _).mpr (identicos_trans (identifica p) ((llega _).mpr (h _)))

end CodexBIdentidadEnCuatroFilas
#print axioms CodexBIdentidadEnCuatroFilas.recupera
#print axioms CodexBIdentidadEnCuatroFilas.imagen
#print axioms CodexBIdentidadEnCuatroFilas.movimiento
#print axioms CodexBIdentidadEnCuatroFilas.fecha
#print axioms CodexBIdentidadEnCuatroFilas.exacto
#print axioms CodexBIdentidadEnCuatroFilas.llega
#print axioms CodexBIdentidadEnCuatroFilas.todos
