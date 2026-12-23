import CodexBLongitudDelVector
import CodexBAlturasCerradas
import CodexBMaximo

/- Codex B · Un retorno de longitud acotada también acota el
   punto de partida. Más allá quedan fijadas las dos coordenadas
   incluso si hay ciclos desconocidos mucho más adelante. -/
namespace CodexBEscalaDeLaV
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBLongitudDelVector (distancia)
open CodexBCartografia
open CodexBDistanciaConCoordenadas (olvida registra)
open CodexBCadenaDeRelevos (cadena)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {m x y i j k n z : ℕ} {u v : Coordenadas}

theorem periodo (p : 0<z) (a : 0<n) (h : iterar n z=z) : z<3^n := by
  have r := BasesPadres.cota n z
  rw [h] at r
  have l : 3^peso n z<2^n := by
    refine lt_of_le_of_ne (Nat.le_of_mul_le_mul_right r p) ?_
    intro g
    have d : 2∣3^peso n z := by rw [g];exact dvd_pow_self _ a.ne'
    exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow d)
  have t := CodexBMaximo.techo n z
  rw [h,PrecioCamino.bruto,mul_add,mul_one] at t
  have b := Nat.mul_le_mul_right z l
  rw [Nat.succ_eq_add_one,add_mul,one_mul] at b
  have d : 0<2^n := by positivity
  omega

theorem repeticion (p : 0<x) (a : i<j) (h : iterar i x = iterar j x) : x<3^j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le a.le
  rw [sumar] at h
  have c := periodo (BasesPadres.positivo i x p) (by omega : 0<n) h.symm
  have g := (Nat.le_mul_of_pos_left x (by positivity : 0<3^peso i x)).trans (BasesPadres.cota i x)
  rw [pow_add]
  exact g.trans_lt (Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left (by decide : 2≤3) i)
    c (by positivity))

theorem giro {D : ℕ} (p : 0<x) (r : Ruta (ventana D) x x k u)
    (a : 0<u.1) : x<3^(k*D) := by
  obtain ⟨s,d,t,e,h,_⟩ := circuito r a
  exact lt_of_lt_of_le (repeticion p (by omega : s<s+d) (by rw [sumar,h]))
    (Nat.pow_le_pow_right (by decide) e)

theorem rigidez (p : viajero x) (a : Ruta (ventana 45) x y k u)
    (b : Ruta (ventana 45) x y n v) (h : 3^((k+n)*45)≤x) : u=v := by
  have r := pega a (revierte b)
  have g : 0<x := by have := grande p;omega
  have e : (u + -v).1=0 := by
    by_contra! f
    rcases lt_or_gt_of_ne f with t|t
    · exact h.not_gt (giro g (revierte r) (by simpa using t))
    exact h.not_gt (giro g r t)
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  exact (CodexBAlturasCerradas.desvia p ⟨_,r⟩).mp e

theorem minima (p : viajero x) (q : viajero (x/2)) (t : 0<m)
    (u : 2^m∣x+1) (d : 4∣iterar m x) (l : 3^((2*distancia m-1)*45)≤x) :
    cadena 45 (distancia m) x (x/2) ∧
    ∀ k, cadena 45 k x (x/2) → distancia m≤k := by
  obtain ⟨a,h⟩ := CodexBLongitudDelVector.exacta p q t u d
  refine ⟨olvida a,fun k g=>?_⟩
  by_contra! e
  obtain ⟨v,r⟩ := registra g
  have c := rigidez p r a ((Nat.pow_le_pow_right (by decide) (by omega)).trans l)
  rw [c] at r
  exact e.not_ge (h _ r)

end CodexBEscalaDeLaV
#print axioms CodexBEscalaDeLaV.repeticion
#print axioms CodexBEscalaDeLaV.rigidez
#print axioms CodexBEscalaDeLaV.minima
