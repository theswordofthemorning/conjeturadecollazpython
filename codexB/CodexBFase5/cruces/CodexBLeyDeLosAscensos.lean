import CodexBCancelarDosCimas

/- Codex B · Pregunta de Omar sobre dos viajeros idénticos.
   Después de las dos primeras cimas, una reunión con suficiente
   peso obliga a que coincidan los desplazamientos desde la cima.
   El cociente entre los dos orígenes más uno es una potencia de 2. -/
namespace CodexBLeyDeLosAscensos
open Salidas (iterar)
open Reinicios (peso)
open CodexBCartografia (anota marca)
open CodexBEncuentroDieciseis (viajero)
open CodexBPrimerAscenso (Pico)
open CodexBCotasDesdeLaCima (extrae)
open CodexBCancelarDosCimas (rigidez)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {i j m n x y L : ℕ}
set_option maxHeartbeats 1900000

theorem peso_total (v : viajero x) (p : Pico x m) (i : ℕ) : m≤peso (m+i) x := by
  obtain ⟨_,u⟩ := extrae v p
  rw [Cota.sumaPeso,(CodexBImpulsoDelUltimo.racha ⟨_,u.datos⟩ le_rfl).2]
  omega

def Relacion (x y m n i j : ℕ) := i=j ∧ n<m ∧ x+1=2^(m-n)*(y+1) ∧
  peso (m+i) x=peso (n+j) y ∧ anota x (m+i) y (n+j) ((m:ℤ)-n,0)

theorem ley (v : viajero x) (w : viajero y) (p : Pico x m) (q : Pico y n)
    (o : y<x) (l : 0<L) (a : i≤L) (b : j≤L)
    (u : L≤peso (m+i) x) (t : L≤peso (n+j) y)
    (e : iterar (m+i) x = iterar (n+j) y) : Relacion x y m n i j := by
  obtain ⟨c,r⟩ := extrae v p
  obtain ⟨d,s⟩ := extrae w q
  obtain ⟨f,g,rfl⟩ := rigidez r s l a b u t e
  have z : n<m := by
    by_contra! h
    have y₁ := Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by decide : 0<2) h)
    rw [←r.datos,←s.datos] at y₁
    omega
  refine ⟨f,z,?_,g,e,?_⟩
  · rw [r.datos,s.datos,←mul_assoc,←pow_add,Nat.sub_add_cancel z.le]
  ext <;> simp only [Prod.fst_sub,Prod.snd_sub,marca] <;> omega

theorem cerca (v : viajero x) (w : viajero y) (p : Pico x m) (q : Pico y n)
    (o : y<x) (l : 0<L) (a : i≤L) (b : j≤L) (u : L≤m) (t : L≤n)
    (e : iterar (m+i) x = iterar (n+j) y) : Relacion x y m n i j :=
  ley v w p q o l a b (u.trans (peso_total v p _)) (t.trans (peso_total w q _)) e

theorem dieciseis (v : viajero x) (w : viajero y) (p : Pico x m) (q : Pico y n)
    (o : y<x) (a : i≤16) (b : j≤16) (u : 16≤m) (t : 16≤n)
    (e : iterar (m+i) x = iterar (n+j) y) : Relacion x y m n i j :=
  cerca v w p q o (by decide) a b u t e

theorem misma_distancia (v : viajero x) (w : viajero y) (p : Pico x m) (q : Pico y n)
    (o : y<x) (t : 0 < i) (a : i≤peso (m+i) x) (b : i≤peso (n+i) y)
    (e : iterar (m+i) x = iterar (n+i) y) : Relacion x y m n i i :=
  ley v w p q o t le_rfl le_rfl a b e

end CodexBLeyDeLosAscensos
#print axioms CodexBLeyDeLosAscensos.peso_total
#print axioms CodexBLeyDeLosAscensos.ley
#print axioms CodexBLeyDeLosAscensos.cerca
#print axioms CodexBLeyDeLosAscensos.dieciseis
#print axioms CodexBLeyDeLosAscensos.misma_distancia
