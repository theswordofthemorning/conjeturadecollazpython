import CodexBSubfamiliasDelCruce

/- Codex B · Trasladar varias filas a la vez. El extremo derecho
   recibe tritos en lugar de los bits del izquierdo. En cualquier
   subfamilia de bits se puede escoger un origen sin antecesor. -/
namespace CodexBTrasladoDeFilas
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBAjusteEnlace CodexBUltimoBrazo
open CodexBNudoCorto CodexBTextoDeUves CodexBFilasDeLectura CodexBRectasDeRed
open CodexBExtremosDeRama CodexBSubfamiliasDelCruce
open CodexBRestosDeEntrada (catorce veintiocho)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes catorce veintiocho
variable {r s t m x y z j : ℕ} {L : List Pieza}

theorem mueve (h : lee L x y) (n : ℕ) :
    lee L (x+589824*(2^(14*largo L)*n)) (y+589824*(3^total L*n)) := by
  obtain ⟨u,_,v,_,k,rfl,rfl,p⟩ := recta h
  have f := p (k+n)
  simpa only [inicio,fin,mul_add,←mul_assoc,←add_assoc] using f

theorem larga28 (p : Nudo r s x y) (n : ℕ) :
    Nudo r s (x+589824*(2^28*n)) (y+589824*(3^(peso 16 r+7)*n)) :=
  (simple (.dos r s) _ _).mp (mueve ((simple (.dos r s) _ _).mpr p) n)

theorem conserva (p : Inicio x) (b k : ℕ) (l : 6≤k) :
    Inicio (x+589824*(2^b*3^k)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  have t : V (x+589824*(2^b*3^(6+i)))=V x+19683*(65536*2^b*3^i) := by
    rw [V,V,pow_add];ring
  unfold Inicio
  rw [t,Nat.add_mul_mod_self_left,show (V x+19683*(65536*2^b*3^i))%6561=V x%6561 by omega]
  exact p

theorem libre (x : ℕ) (l : x%6561<9) : Inicio x := by
  have v : V x%19683=3*(x%6561)+1 := by rw [V];omega
  have f : V x%19683<27 := by omega
  have g : V x%6561=V x%19683 := by omega
  have e : ∀ i : ℕ, i<27 → i∉catorce ∧ i∉veintiocho := by
    intro i h;interval_cases i <;> decide +kernel
  rw [Inicio,g];exact e _ f

theorem escoge (p : Padre r) (u : t<2^j) :
    ∃ n, Inicio (P r (t+2^j*n)) := by
  have f := (CodexBTachaPadres.padres.2 _ p).2
  have e : r/9+65536*t<2^(16+j) := by
    rw [pow_add]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ u)
    rw [Nat.mul_succ];omega
  obtain ⟨n,_,m,_,g⟩ := rectangulo (Nat.Coprime.pow (16+j) 6
    (by decide : Nat.Coprime 2 3)) (by positivity) (by positivity) e (by decide : 0<3^6)
  rw [pow_add,mul_assoc] at g
  refine ⟨n,libre _ ?_⟩
  rw [P,mul_add];omega

theorem origen (p : Padre r) (q : Filas r s L) :
    ∃ x z, Inicio x ∧ lee L x z := by
  obtain ⟨u,i,v,_,g⟩ := q
  obtain ⟨n,h⟩ := escoge p i
  exact ⟨_,_,h,g n⟩

end CodexBTrasladoDeFilas
#print axioms CodexBTrasladoDeFilas.mueve
#print axioms CodexBTrasladoDeFilas.larga28
#print axioms CodexBTrasladoDeFilas.conserva
#print axioms CodexBTrasladoDeFilas.escoge
#print axioms CodexBTrasladoDeFilas.origen
