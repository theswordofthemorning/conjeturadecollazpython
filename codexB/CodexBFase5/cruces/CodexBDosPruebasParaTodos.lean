import CodexBArcosDeUnImpar

/- Codex B · Para decidir si basta un impar después de la fecha
   16 en un padre dado, bastan dos destinos fijos. Aunque en ellos
   se permita una espera arbitraria, se obtiene cota uniforme. -/
namespace CodexBDosPruebasParaTodos
open Salidas (iterar T)
open Reinicios (peso)
open CodexBArranque (Padre)
open CodexBNudoDeV (En)
open CodexBPresupuestoDeRodeo (Via)
open CodexBDosDestinosObligados (llega prueba acepta tramo primero segundo sin_impar necesita)
open CodexBTodosLosPadresEnCadaGrupo (un_impar dos_impares)
open CodexBArcosDeUnImpar (arco15 arco16 sirve)
open CodexBResiduoTrazo (vuelve)
open CodexBVentanaTernaria (largo)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r k n z : ℕ}

def basta (r m : ℕ) := ∀ z, z%3≠0 → llega r z m
def en_plazo (r m n : ℕ) := ∀ z, z%3≠0 → ∃ w, En r w ∧ Via (iterar 16 w) z n m

theorem desde_arco (p : Padre r) (t : 2+peso 16 r=k+1)
    (f : CodexBArcosDeUnImpar.prueba k n=true) (l : k+1≤16) (h : tramo r (k+1) n) :
    en_plazo r 1 57395628 := by
  intro z q
  obtain ⟨i,u,e⟩ := h
  obtain ⟨y,b,g⟩ := sirve q f (by omega) u
  have c : 0<y := by
    by_contra! w
    obtain ⟨j,_,_,a,_⟩ := g
    have x := (CodexBSinRadioDeEncuentro.acota j y).2
    rw [a,show y=0 by omega,mul_zero] at x
    omega
  have a := b.trans e
  rw [←t] at a
  obtain ⟨w,_,d,d1,_⟩ := vuelve (J:=16) (K:=2) (CodexBTachaPadres.padres.2 _ p).2 c a
  have b : largo k≤largo 15 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [←d1] at g
  exact ⟨w,⟨p,d⟩,g.amplia (Nat.add_le_add b b) le_rfl⟩

theorem suficiente (p : Padre r) (q : acepta r) : en_plazo r 1 57395628 := by
  rcases q with a|⟨l,h⟩|⟨l,h⟩
  · intro z b
    obtain ⟨y,t,g⟩ := un_impar p a b
    exact ⟨y,t,g.amplia (by decide) le_rfl⟩
  · exact desde_arco p (by rw [l]) arco15 (by decide) h
  exact desde_arco p (by rw [l]) arco16 (by decide) h

theorem ensaya (h : basta r 1) : prueba r := ⟨h _ primero.1,h _ segundo.1⟩

theorem olvida {m : ℕ} (h : en_plazo r m n) : basta r m := by
  intro z p
  obtain ⟨y,g,f⟩ := h _ p
  exact ⟨y,g,n,f⟩

theorem criterio (p : Padre r) :
    (basta r 1 ↔ prueba r) ∧ (basta r 1 ↔ acepta r) ∧
      (basta r 1 ↔ en_plazo r 1 57395628) :=
  ⟨⟨ensaya,fun u=>olvida (suficiente p (necesita u))⟩,
    ⟨fun a=>necesita (ensaya a),fun g=>olvida (suficiente p g)⟩,
    ⟨fun u=>suficiente p (necesita (ensaya u)),olvida⟩⟩

theorem minimo (p : Padre r) :
    ¬basta r 0 ∧ (basta r 1 ↔ acepta r) ∧ en_plazo r 2 516560918 :=
  ⟨fun h=>sin_impar _ (h _ primero.1),(criterio p).2.1,fun _ q=>dos_impares p q⟩

end CodexBDosPruebasParaTodos
#print axioms CodexBDosPruebasParaTodos.desde_arco
#print axioms CodexBDosPruebasParaTodos.suficiente
#print axioms CodexBDosPruebasParaTodos.criterio
#print axioms CodexBDosPruebasParaTodos.minimo
