/- Dos salidas de la misma criba ternaria, con enlace de Leonas para la segunda. -/
import QuinceMenos
import Conservacion
namespace DosDestinos
open Salidas IgualdadIdentitaria QuinceMenos
set_option maxHeartbeats 2600000

def Reduce (n : Nat) := ∃ m, 1≤m ∧ m<n ∧ Identicos n m

theorem derecha {m n : Nat} (p : 0<m) (l : m<n) (h : Identicos m (3*n+2)) :
    Reduce n := by
  rcases Nat.mod_two_eq_zero_or_one n with u|u
  · exact ⟨n/2,by omega,by omega,
      encuentro (i:=1) (j:=0) (by rw [iterar,iterar,iterar,Salidas.paso (n/2) (by omega)])⟩
  have a : Conservacion.Dos (n/2) (T n) (T (3*n+2)) := by
    unfold Conservacion.Dos T
    split <;> split <;> omega
  obtain ⟨i,z⟩ := Conservacion.visita (Or.inr (Or.inr a))
  rcases z with z|z
  · exact ⟨n/2,by omega,by omega,encuentro (i:=i+1) (j:=i) z⟩
  exact ⟨m,p,l,identicos_trans (encuentro (i:=i+1) (j:=i+1) z) (identicos_symm h)⟩

theorem destinos {m n j : Nat} (p : 0<m) (l : m<n)
    (e : iterar j m=n ∨ iterar j m=3*n+2) : Reduce n := by
  rcases e with e|e
  · exact ⟨m,p,l,encuentro (i:=0) (j:=j) e.symm⟩
  · exact derecha p l (encuentro (i:=j) (j:=0) e)

theorem diez (t : Nat) : iterar 6 (7+64*t)=10+81*t :=
  afin (k:=6) (r:=7) (x:=10) (s:=4) (by decide +kernel) 1 t

theorem sesenta (t : Nat) : iterar 6 (47+64*t)=3*(60+81*t)+2 := by
  have a := afin (k:=6) (r:=47) (x:=182) (s:=5) (by decide +kernel) 1 t
  change iterar 6 (47+64*t)=182+243*t at a
  rw [a]
  omega

theorem dos (n : Nat) (r : n%81=10 ∨ n%81=60) : Reduce n := by
  rcases r with r|r
  · rw [show n=10+81*(n/81) by omega]
    exact destinos (m:=7+64*(n/81)) (j:=6) (by omega) (by omega) (Or.inl (diez _))
  · rw [show n=60+81*(n/81) by omega]
    exact destinos (m:=47+64*(n/81)) (j:=6) (by omega) (by omega) (Or.inr (sesenta _))

theorem pendiente : Collatz ↔ ∀ n, 2≤n → n%589824 ∈ pendientes →
    n%81≠10 → n%81≠60 → Reduce n := by
  rw [QuinceMenos.reduccion]
  constructor
  · exact fun h n p l _ _ => h n p l
  intro h n p l
  by_cases b : n%81=10 ∨ n%81=60
  · exact dos n b
  exact h n p l (by omega) (by omega)

#print axioms derecha
#print axioms destinos
#print axioms dos
#print axioms pendiente
end DosDestinos
