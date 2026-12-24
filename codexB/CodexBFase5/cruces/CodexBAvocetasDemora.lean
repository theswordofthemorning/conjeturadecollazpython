import CodexBAvocetasDosFases

/- Codex B · R649 · Avocetas. Para visitar la órbita de un sufijo resuelto hace falta pagar también el crecimiento durante sus vueltas. -/
namespace CodexBAvocetasDemora
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDosFases
open CodexBPendientesImpares (Cita)
open CodexBEncuentroDieciseis (continua)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {x y h i j b e : ℕ}

theorem baja (i x : ℕ) : x≤2^i*iterar i x :=
  (Nat.le_mul_of_pos_left _ (by positivity : 0<3^peso i x)).trans (BasesPadres.cota ..)

theorem techo (l : iterar h x=1) (j : ℕ) : iterar j x≤2^(h+1) := by
  rcases le_total j h with g|g
  · have a := baja (h-j) (iterar j x)
    rw [←sumar,Nat.add_sub_of_le g,l,mul_one] at a
    exact a.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [sumar,l,(uno _).1]
  exact (show 1+k%2≤2 by omega).trans (Nat.le_self_pow (Nat.succ_ne_zero h) _)

theorem vista (l : iterar h x=1) (u : i≤e) (g : iterar j x=iterar i y) :
    iterar e y≤2^(h+1) := by
  have a := continua g (e-i)
  rw [Nat.add_sub_of_le u] at a
  rw [←a]
  exact techo l _

theorem coste (l : iterar h x=1) (t e : ℕ) (u : i≤h+t+e)
    (g : iterar j x=iterar i (x+2^(h+t)*b)) :
    1+t%2+3^(peso h x+t/2+t%2)*b ≤ 2^(e+(h+1)) := by
  have a := vista l u g
  rw [sumar,(tras l _ _).2.2] at a
  rw [pow_add (2:ℕ)]
  exact (baja e (salida (t%2) (peso h x+t/2) b)).trans (Nat.mul_le_mul_left _ a)

theorem margen (l : iterar h x=1) (p : 0<b) (t e : ℕ)
    (g : Cita (h+t+e) x (x+2^(h+t)*b)) :
    3^(peso h x+t/2+t%2) < 2^(e+(h+1)) := by
  obtain ⟨_,_,_,u,v⟩ := g
  have a := coste l t e u v
  have f := Nat.le_mul_of_pos_right (3^(peso h x+t/2+t%2)) p
  omega

theorem minimo (l : iterar h x=1) (p : 0<b) (t e : ℕ)
    (g : Cita (h+t+e) x (x+2^(h+t)*b)) :
    3^(t/2)<2^(e+(h+1)) :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) (margen l p t e g)

end CodexBAvocetasDemora
#print axioms CodexBAvocetasDemora.baja
#print axioms CodexBAvocetasDemora.techo
#print axioms CodexBAvocetasDemora.vista
#print axioms CodexBAvocetasDemora.coste
#print axioms CodexBAvocetasDemora.margen
#print axioms CodexBAvocetasDemora.minimo
