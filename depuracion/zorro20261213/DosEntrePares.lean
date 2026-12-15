/- Un único origen, cualquier prefijo. Basta empezar con impar y
   dejar dos impares o más entre cada par de entradas pares. -/
import SeparacionDos
import CentroBloque
namespace RamaImpar.Dos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

theorem dosEntrePares {n H : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (l : Separados n H) (u : 16<H) : Falla n H := by
  have a : 11≤peso 16 n := by have := pesoPendiente p; omega
  have b := sinDosRaiz p
  induction H with
  | zero => omega
  | succ h ih =>
    have esp : Espaciada n (h+1) 1 := leeSeparados l (by omega) (by intro i z q v; omega)
    have g := (creceEspaciada a esp).1
    refine ⟨?_,sinDerecho a b l u (Or.inl rfl),sinDerecho a b l u (Or.inr rfl)⟩
    by_cases f : h=16
    · subst h
      have k := l 16 (by decide) (by decide)
      have i : iterar 16 n%2=1 := by
        by_cases t : iterar 16 n%2=0
        · have := (k t).1; omega
        · omega
      exact (antesBloque (s:=1) (q:=(iterar 16 n+1)/2) p (by decide) (by omega)).1
    have t := ih (recortaPares l (by omega)) (by omega)
    rcases Nat.mod_two_eq_zero_or_one (iterar h n) with w|w
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h≠0 by omega)
      have v := antesDelPar l (by omega) (by omega) w
      have x : iterar (i+1) n%3=2 := by
        rw [(ultimo i _).1]
        rcases marcha (iterar i n) with ⟨_,_⟩|⟨_,_⟩ <;> omega
      exact (pasaPar w g x ⟨t.1,t.2.2⟩).1
    · exact pasaImpar w g t

theorem prefijoVariable {n H : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (l : Separados n H) : ∀ h, 16<h → h≤H → Falla n h :=
  fun _ u b => dosEntrePares p (recortaPares l b) u

#print axioms dosEntrePares
#print axioms prefijoVariable

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem fallaUno : ∃ n, n%589824 ∈ QuinceMenos.pendientes ∧
    (List.range 8).all (fun i => iterar (16+i) n%2 == (i+1)%2) = true ∧
    Directa n 24 := by
  refine ⟨55043931,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · apply daDirecta
    refine ⟨47076958,0,by decide,by decide,?_⟩
    unfold Alcanza
    decide +kernel

#print axioms fallaUno
end RamaImpar.Dos
