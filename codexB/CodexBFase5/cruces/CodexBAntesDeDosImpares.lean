import CodexBInicioDeUnaSubida

/- Codex B · R201. Otra sección del mismo viaje. Se marca el
   inicio de dos impares consecutivos de T. Desde un sitio de
   ésos se llega a 9r−1 en dos pasos. El 1 se representa por 0. -/
namespace CodexBAntesDeDosImpares
open Salidas (T iterar sumar)
open CodexBEncuentroDieciseis (viajero en)
open CodexBDosSustituciones (punto)
open IgualdadIdentitaria (Identicos identicos_trans)
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z r s k n i j : ℕ}
set_option maxHeartbeats 1800000

def marca (x : ℕ) := x=1 ∨ x%4=3
def valor (r : ℕ) := if r=0 then 1 else 4*r-1
def indice (x : ℕ) := (x+1)/4

def toma (x : ℕ) : ℕ :=
  if x≤1 then 0
  else if x%4=3 then indice x
  else if x%2=0 then toma (x/2)
  else toma ((3*x+1)/4)
termination_by x
decreasing_by all_goals omega

def sigue (r : ℕ) := toma (6*r-1)

def Primero (x k y : ℕ) := iterar k x=y ∧ marca y ∧ ∀ i<k, ¬marca (iterar i x)

theorem pareja (x : ℕ) : x%4=3 ↔ x%2=1 ∧ T x%2=1 := by
  rw [T]
  split <;> omega

theorem coordenadas (p : 0<r) : valor r=4*r-1 ∧ 1<valor r ∧ valor r%4=3 ∧
    indice (valor r)=r ∧ T (valor r)=6*r-1 ∧ iterar 2 (valor r)=punto r := by
  rw [valor,ite_eq_right (by omega),indice,iterar,iterar,iterar,punto]
  have a : T (4*r-1)=6*r-1 := by rw [T,ite_eq_right (by omega)];omega
  rw [a,T,ite_eq_right (by omega)]
  omega

theorem origen (p : viajero x) : 0 < indice x ∧ valor (indice x)=x ∧ iterar 2 x=punto (indice x) := by
  have h : x%4=3 := CodexBNudoDeV.cuatro (en p)
  have a : 0 < indice x := by unfold indice;omega
  have t := coordenadas a
  have e : valor (indice x)=x := by rw [t.1];unfold indice;omega
  exact ⟨a,e,by nth_rw 1 [←e];exact t.2.2.2.2.2⟩

theorem par (a : 1<x) (b : x%2=0) : toma x=toma (x/2) := by
  rw [toma,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left b]

theorem impar (a : 1<x) (b : x%4=1) : toma x=toma ((3*x+1)/4) := by
  rw [toma,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem propia (h : x%4=3) : toma x = indice x := by
  rw [toma,ite_eq_right (by omega),ite_eq_left h]

theorem lleva (h : ¬marca x) (g : Primero (T x) k y) : Primero x (k+1) y := by
  refine ⟨by rw [iterar];exact g.1,g.2.1,?_⟩
  rintro (_|i) v
  · rw [iterar];exact h
  rw [iterar];exact g.2.2 i (by omega)

theorem reduce (p : 0<x) : valor (toma x)≤x ∧ ∃ k, Primero x k (valor (toma x)) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases e : x=1
    · subst x
      rw [toma,ite_eq_left le_rfl]
      exact ⟨le_rfl,0,by rw [iterar];rfl,.inl rfl,by intro i a;omega⟩
    by_cases u : x%4=3
    · have f : valor (toma x)=x := by
        rw [propia u,valor,indice,ite_eq_right (by omega)];omega
      rw [f]
      exact ⟨le_rfl,0,by rw [iterar],.inr u,by intro i a;omega⟩
    have l : ¬marca x := by unfold marca;omega
    by_cases b : x%2=0
    · rw [par (by omega) b]
      obtain ⟨q,k,t⟩ := ih (x/2) (by omega) (by omega)
      exact ⟨by omega,k+1,lleva l (by rw [T,ite_eq_left b];exact t)⟩
    have a : x%4=1 := by omega
    rw [impar (by omega) a]
    obtain ⟨q,k,t⟩ := ih ((3*x+1)/4) (by omega) (by omega)
    have z : T x=(3*x+1)/2 := by rw [T,ite_eq_right b]
    have m : ¬marca (T x) := by rw [z,marca];omega
    have v : T (T x)=(3*x+1)/4 := by rw [z,T,ite_eq_left (by omega)];omega
    exact ⟨by omega,_,lleva l (lleva m (by rw [v];exact t : Primero (T (T x)) k _))⟩

theorem identifica (p : 0<x) : Identicos x (valor (toma x)) := by
  obtain ⟨k,t⟩ := (reduce p).2
  exact (CodexBIdentidad.shortcut ..).mpr ⟨k,0,by rw [iterar];exact t.1⟩

theorem vuelta (p : 0<r) :
    ∃ k, iterar (k+1) (valor r)=valor (sigue r) ∧ marca (valor (sigue r)) ∧
      ∀ i, 0 < i → i<k+1 → ¬marca (iterar i (valor r)) := by
  have u := (coordenadas p).2.2.2.2.1
  obtain ⟨k,h⟩ := (reduce (show 0<6*r-1 by omega)).2
  refine ⟨k,by rw [iterar,u];exact h.1,h.2.1,?_⟩
  rintro (_|i) e a
  · omega
  rw [iterar,u]
  exact h.2.2 i (by omega)

end CodexBAntesDeDosImpares
#print axioms CodexBAntesDeDosImpares.pareja
#print axioms CodexBAntesDeDosImpares.coordenadas
#print axioms CodexBAntesDeDosImpares.origen
#print axioms CodexBAntesDeDosImpares.reduce
#print axioms CodexBAntesDeDosImpares.identifica
#print axioms CodexBAntesDeDosImpares.vuelta
