import CodexBDosBloquesDeParidad
import CodexBPrecioInverso

/- Codex B · R225. Una repetición puede empezar después de cualquier
   prefijo. La altura inicial y el reloj de la segunda aparición
   dan un umbral tras el cual se repite el entero mismo. -/
namespace CodexBLongitudDeUnaCopia
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBDosBloquesDeParidad (Iguales Doble criterio baja)
open CodexBRepartoDirecto (entera)
open CodexBPrecioInverso (primer)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {x y n i j k m : ℕ}
set_option maxHeartbeats 1400000

theorem sube (p : 0<x) (a : 2^n<3^peso n x) : x < iterar n x := by
  apply Nat.lt_of_mul_lt_mul_left (a:=2^n)
  rw [entera]
  exact (Nat.mul_lt_mul_of_pos_right a p).trans_le (Nat.le_add_right _ _)

theorem salta (p : 0<x) (h : Iguales x (iterar n x) k) (a : 2^n<3^peso n x) :
    x+2^k ≤ iterar n x := by
  have r := sube p a
  have u := Nat.le_of_dvd (Nat.sub_pos_of_lt r) ((Nat.modEq_iff_dvd' r.le).mp (criterio.mp h))
  omega

theorem altura (p : 0<x) (h : Iguales x (iterar n x) k) (a : 2^n<3^peso n x) :
    2^n*(x+2^k+1) ≤ 3^peso n x*(x+2^(n-peso n x)) :=
  (Nat.mul_le_mul_left _ (Nat.add_le_add_right (salta p h a) 1)).trans (RelojPar.altos _ _)

theorem crece (p : 0<x) (h : Iguales x (iterar n x) k) (a : 2^n<3^peso n x) :
    2^(n+k)<3^n*(x+1) := by
  rw [pow_add]
  exact (Nat.mul_lt_mul_of_pos_left (show 2^k < iterar n x+1 by have := salta p h a;omega)
    (by positivity : 0<2^n)).trans_le (primer rfl (Cota.tope n x))

theorem cabe (e : 3^m*(x+1)≤2^m*k) (f : peso i x≤m) : iterar i x<k :=
  Nat.le_of_mul_le_mul_left ((primer rfl f).trans e) (by positivity : 0<2^m)

theorem copia (h : Iguales (iterar i x) (iterar j x) k)
    (a : peso i x≤m) (b : peso j x≤m) (u : 3^m*(x+1)≤2^(m+k)) :
    iterar i x = iterar j x := by
  rw [pow_add] at u
  have t : iterar i x%2^k = iterar j x%2^k := criterio.mp h
  rwa [Nat.mod_eq_of_lt (cabe u a),Nat.mod_eq_of_lt (cabe u b)] at t

theorem por_fecha (h : Iguales (iterar i x) (iterar j x) k)
    (a : i≤j) (u : 3^j*(x+1)≤2^(j+k)) : iterar i x = iterar j x :=
  copia h ((Cota.tope i x).trans a) (Cota.tope j x) u

theorem doble (h : Doble x n) (u : 3^n*(x+1)≤4^n) : iterar n x=x := by
  rw [show 4=2*2 by decide,mul_pow,←pow_add] at u
  have t : Iguales (iterar 0 x) (iterar n x) n := by rw [iterar];exact h
  simpa only [iterar] using (por_fecha t (Nat.zero_le n) u).symm

theorem preciso (h : Doble x n) (p : 0<x) (e : x≤2^n) :
    iterar n x=x ∨
    (2^n<3^peso n x ∧ x+2^n ≤ iterar n x ∧ 4^n<3^n*(x+1)) := by
  by_cases t : n=0
  · left;rw [t,iterar]
  rcases lt_or_gt_of_ne (CodexBDenominadorDelDibujo.distintos (Nat.pos_of_ne_zero t) (peso n x)) with a|a
  · right
    exact ⟨a,salta p h a,by rw [show 4=2*2 by decide,mul_pow,←pow_add];exact crece p h a⟩
  have := BasesPadres.positivo n x p
  exact .inl ((baja p h a).resolve_right (by omega))

theorem abierta (p : 0<x) (h : Doble x n) (a : 3^peso n x<2^n)
    (e : x ≤ iterar n x) : iterar n x=x := by
  have : 0<2^n := by positivity
  exact (baja p h a).resolve_right (by omega)

end CodexBLongitudDeUnaCopia
#print axioms CodexBLongitudDeUnaCopia.salta
#print axioms CodexBLongitudDeUnaCopia.altura
#print axioms CodexBLongitudDeUnaCopia.crece
#print axioms CodexBLongitudDeUnaCopia.copia
#print axioms CodexBLongitudDeUnaCopia.por_fecha
#print axioms CodexBLongitudDeUnaCopia.doble
#print axioms CodexBLongitudDeUnaCopia.preciso
#print axioms CodexBLongitudDeUnaCopia.abierta

