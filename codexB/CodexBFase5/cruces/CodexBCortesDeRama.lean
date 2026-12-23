import CodexBOrdenDeEntradas

/- Codex B · Si el antecesor corto ya tenía otro antecesor, las
   dos ramas sólo pueden competir en determinados padres. -/
namespace CodexBCortesDeRama
open Salidas Reinicios CodexBArranque CodexBUltimoBrazo
open CodexBNudoDeV (En origen)
open CodexBNudoCorto CodexBCortesPorPadre CodexBOrdenDeEntradas
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s m x y z w t : ℕ}

theorem pares (p : En r x) (h : 4*iterar 16 x=9*V y+14) (a : Nudo t m w y) :
    (x%65536=5147 ∧ 4*iterar 16 w=9*V x+26) ∨
    (x%65536=28415 ∧ 4*iterar 16 w=27*V x+50) ∨
    (x%65536=31847 ∧ 4*iterar 16 w=9*V x+22) := by
  obtain ⟨b,u⟩ := CodexBPrevioDeV.tres p h a
  obtain ⟨j,k,e⟩ := CodexBBifurcacionInversa.puerta_unica a b
  rw [V]
  have q := (alzar 16 (x%65536) (x/65536)).1
  rw [show 2^16=65536 by decide,Nat.mod_add_div] at q
  rcases u with u|u|u
  · rw [u,show iterar 16 5147=125252 by decide +kernel,
      show peso 16 5147=13 by decide +kernel] at q
    exact .inl ⟨u,by omega⟩
  · rw [u,show iterar 16 28415=2073869 by decide +kernel,
      show peso 16 28415=14 by decide +kernel] at q
    exact .inr (.inl ⟨u,by omega⟩)
  rw [u,show iterar 16 31847=774791 by decide +kernel,
    show peso 16 31847=13 by decide +kernel] at q
  exact .inr (.inr ⟨u,by omega⟩)

theorem trece (p : En r x) (h : 4*iterar 16 x=9*V y+14) (a : Nudo t m w y) :
    opuesto (x%589824) := by
  have g := (ficha a.1).2.1
  have l := (ficha a.1).2.2.1
  unfold opuesto
  rw [show x%589824%65536=x%65536 by omega, show x%589824%9=x%9 by omega]
  rcases pares p h a with ⟨i,e⟩|⟨i,e⟩|⟨i,e⟩
  · exact .inl i
  · rw [V] at e
    exact .inr (.inl ⟨i,fun v=>g (by clear l i;omega)⟩)
  rw [V] at e
  exact .inr (.inr ⟨i,fun v=>l (by clear g i;omega)⟩)

theorem medio (p : En r x) (g : En t w) (e : 4*iterar 16 w=27*V x+50)
    (b : x<w) : intermedio t := by
  have i := CodexBPesoDeBifurcacion.doce g e
  rw [origen g,traslada _ le_rfl] at i
  rw [V] at e
  constructor
  · by_contra! d
    have q : 13≤peso 16 w := by rw [origen g,traslada _ le_rfl];omega
    have u : 1594323*(w+1)≤65536*(iterar 16 w+1) :=
      (Nat.mul_le_mul_right (w+1) (Nat.pow_le_pow_right (by decide) q)).trans
        (CodexBDesfaseDiez.inferior 16 w)
    omega
  have u := CodexBRestosDeEntrada.prefijo g
  rw [show 4*iterar 16 t%729=81*(x%9)+77 by omega]
  rcases restos p with v|v|v|v|v <;> rw [v] <;> decide

theorem anterior (p : En r x) (h : 4*iterar 16 x=9*V y+14) (a : Nudo t m w y)
    (b : x<w) : 3≤unidades (w%589824) := by
  have l : 5147≤x := by have := (CodexBPrevioDeV.tres p h a).2;omega
  rw [a.1.2]
  by_cases i : peso 16 t=11
  · rw [once a.1.1 i];decide
  have u := doce a.1 (by have := (CodexBCincoPuertas.ancho a.1).1;omega)
  rcases CodexBBifurcacionInversa.tres_ecuaciones p h a with e|e|e
  · rw [V] at e;omega
  · exact le_of_eq (tres a.1.1 (medio p a.1 e b)).symm
  rw [V] at e;omega

end CodexBCortesDeRama
#print axioms CodexBCortesDeRama.pares
#print axioms CodexBCortesDeRama.trece
#print axioms CodexBCortesDeRama.medio
#print axioms CodexBCortesDeRama.anterior
