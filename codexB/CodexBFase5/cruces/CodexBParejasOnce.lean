import CodexBOnceCertificado
import CodexBOncePuerta
import CodexBPasoVeintiocho

/- Codex B · Cualquier visita T^d(x)=3y+1 con y>x y d≤28,
   desde peso once a las clases 1 y 6 módulo nueve, está en
   la lista. No se supone que el prefijo sea ascendente. -/
namespace CodexBParejasOnce
open Salidas Reinicios CodexBArranque CodexBNudoDeV CodexBCincoPuertas
open CodexBOncePrefijo CodexBUltimoBrazo
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s x y d : ℕ}

def Dificil (r s : ℕ) := peso 16 r=11 ∧ (s%9=6 ∨ s%9=1)
def Excepcion (r s : ℕ) := s%9=1 ∧ (r%65536=47871 ∨ r%65536=53759)
def Plena (r s : ℕ) := Dificil r s ∧ ¬Excepcion r s

theorem clase (p : En s y) (h : Dificil r s) :
    (s%9=6 ∧ V y%54=46 ∨ s%9=1 ∧ V y%54=4) := by
  have := p.2
  have := cuatro p
  have := h.2
  rw [V];omega

theorem clasifica (p : En r x) (q : En s y) (h : Dificil r s) (l : x<y)
    (m : d≤28) (v : iterar d x=V y) :
    (s%9=1 ∧ Rara r d) ∨ (d=28 ∧ CodexBNudoCorto.Nudo r s x y) := by
  have u := clase q h
  have t := usa p (CodexBOnceCertificado.todas p.1) h.1
  have f : 3*x < iterar d x := by rw [v,V];omega
  by_cases b : d<16
  · have g : 0<d := by
      by_contra! a
      rw [show d=0 by omega,iterar] at f;omega
    have j := t.2 d g b f (by rw [v];omega)
    exact .inl ⟨by rw [v] at j;omega,j.2⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 16≤d by omega)
  obtain ⟨a,e,g⟩ := t.1
  rw [sumar] at v f
  have w := CodexBOncePuerta.salida (by omega : i≤12) a g (by omega) (by rw [v];omega)
  have o : iterar 16 x%4096=puerta s := by
    rw [v] at w
    rcases u with u|u <;> norm_num [puerta,u.1] <;> omega
  have k := w.1
  subst i
  exact .inr ⟨rfl,p,q,⟨_,by rw [←o,Nat.mod_add_div]⟩,by
    rw [show 28=16+12 by decide,sumar,v]⟩

theorem unica (p : En r x) (q : En s y) (h : Plena r s) (l : x<y)
    (m : d≤28) (v : iterar d x=V y) :
    d=28 ∧ CodexBNudoCorto.Nudo r s x y := by
  refine (clasifica p q h.1 l m v).resolve_left ?_
  rintro ⟨a,b⟩
  exact h.2 ⟨a,by rw [Rara] at b;omega⟩

theorem minima (p : En r x) (q : En s y) (h : Plena r s) (l : x<y)
    (v : iterar d x=V y) : 28≤d := by
  by_contra! m
  exact m.ne (unica p q h l m.le v).1

end CodexBParejasOnce
#print axioms CodexBParejasOnce.clasifica
#print axioms CodexBParejasOnce.unica
#print axioms CodexBParejasOnce.minima
