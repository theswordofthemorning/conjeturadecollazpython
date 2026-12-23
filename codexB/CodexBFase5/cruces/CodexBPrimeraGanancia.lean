import CodexBCortesDeRama

/- Codex B · En una bifurcación, para que un prefijo adicional
   conserve la competencia sólo puede arrancar con peso once. -/
namespace CodexBPrimeraGanancia
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBUltimoBrazo
open CodexBNudoDeV (En origen)
open CodexBNudoCorto CodexBCortesPorPadre CodexBOrdenDeEntradas
open CodexBTextoDeUves CodexBRutaAbierta CodexBSufijoDeCinco
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s m x y z w t n a b : ℕ} {d : Pieza}

theorem primera (h : enlace d x y) (i : y+1≤3*(x+1)) : unidades (x%589824)=7 := by
  cases d with
  | una r s =>
    rw [enlace] at h
    rw [h.1.2]
    apply once h.1.1
    by_contra! f
    have b : 11≤peso 14 x := by
      have := (peso_breve h).2
      rw [origen h.1,traslada _ (by decide : 14≤16)]
      have := (CodexBCincoPuertas.ancho h.1).1
      omega
    have u : 177147*(x+1)≤16384*(iterar 14 x+1) :=
      (Nat.mul_le_mul_right (x+1) (Nat.pow_le_pow_right (by decide) b)).trans
        (CodexBDesfaseDiez.inferior 14 x)
    rw [h.2.2,V] at u;omega
  | dos r s =>
    rw [enlace] at h
    rw [h.1.2]
    apply once h.1.1
    by_contra! f
    have b : 20≤peso 28 x := by
      have := (CodexBPasoVeintiocho.pasos (CodexBCincoPuertas.cinco h.2.1.1) h).1
      have := (CodexBCincoPuertas.ancho h.1).1
      omega
    have u : 3486784401*(x+1)≤268435456*(iterar 28 x+1) :=
      (Nat.mul_le_mul_right (x+1) (Nat.pow_le_pow_right (by decide) b)).trans
        (CodexBDesfaseDiez.inferior 28 x)
    rw [h.2.2.2,V] at u;omega

theorem tiempo (p : En r a) (h : 4*iterar 16 a=9*V b+14) (c : Nudo t m w b)
    (q : Ruta x w n) (l : a<x) : n+3≤unidades (x%589824) := by
  have g := CodexBCincoUnidades.doble p h c
  have f : n<5 := lt_of_not_ge (fun e=>l.not_ge (suficiencia q e g).le)
  rcases CodexBRutaAbierta.primera q with ⟨rfl,rfl⟩|⟨d,y,i,_,u,v,_⟩
  · exact CodexBCortesDeRama.anterior p h c l
  have j := (sube v).1
  unfold CodexBCincoUnidades.cerca at g
  rw [primera u (by omega)];omega

end CodexBPrimeraGanancia
#print axioms CodexBPrimeraGanancia.primera
#print axioms CodexBPrimeraGanancia.tiempo
