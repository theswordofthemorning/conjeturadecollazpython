import CodexBRedFuncional
import CodexBBiyectaCita

/- Codex B · La visita elegida se traslada sin excepciones.
   Para desempatar números sólo se comparan pendientes iguales. -/
namespace CodexBTrasladoDeLaVisita
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBVisitaElegida
open CodexBBiyectaCita (centro avanza revierte inyectiva)
open CodexBTrasladaCita (mueve factor calcula)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y w a i j d n D : ℕ}
set_option maxHeartbeats 1450000

def alza (D x n : ℕ) := x+6^D*(589824*n)
def cambia (D x i j a n : ℕ) := mueve x i D j a (589824*n)

theorem mismo (a n d : ℕ) : viajero (a+d*(589824*n)) ↔ viajero a := by
  unfold viajero
  rw [mul_left_comm,Nat.add_mul_mod_self_left]

theorem viaja (D x i j a n : ℕ) : viajero (cambia D x i j a n) ↔ viajero a :=
  mismo a n _

theorem identica (l : i≤D) (x n : ℕ) : cambia D x i i x n=alza D x n := by
  obtain ⟨f,s⟩ := calcula (d:= i) (w:=peso i x) l ((Cota.tope i x).trans l)
  unfold cambia mueve alza
  rw [f,←s]

theorem anterior (l : i≤D) (h : j≤D) (p : viajero a)
    (e : iterar j a = iterar i (alza D x n)) :
    ∃ b, viajero b ∧ iterar j b = iterar i x ∧ a=cambia D x i j b n ∧ peso j a=peso j b := by
  obtain ⟨b,u,v⟩ := revierte l h e
  exact ⟨b,(viaja _ _ _ _ _ _).mp (u ▸ p),v,u,by rw [u];exact (avanza h _ _ _ _).2⟩

theorem traslada (l : i≤D) (h : j≤D) (p : Gana w j (iterar i x)) (n : ℕ) :
    Gana (cambia D x i j w n) j (iterar i (alza D x n)) := by
  have t : peso j (cambia D x i j w n)=peso j w := (avanza h _ _ _ _).2
  refine ⟨(viaja _ _ _ _ _ _).mpr p.origen,p.plazo,?_,?_,?_,?_⟩
  · unfold cambia alza
    rw [(avanza h _ _ _ _).1,(centro l _ _).1,p.llega]
  · intro a k pa e
    by_contra! u
    obtain ⟨b,q,g,_⟩ := anterior l (u.le.trans h) pa e
    exact u.not_ge (p.fecha b k q g)
  · intro a pa e
    obtain ⟨b,q,g,_,u⟩ := anterior l h pa e
    rw [t,u]
    exact p.alto b q g
  intro a pa e u
  obtain ⟨b,q,g,s,r⟩ := anterior l h pa e
  rw [t,r] at u
  rw [s]
  unfold cambia mueve
  rw [u]
  exact Nat.add_le_add_right (p.bajo b q g u) _

theorem fiel (l : i≤D) (n : ℕ) :
    Gana (alza D x n) i (iterar i (alza D x n)) ↔ Gana x i (iterar i x) := by
  constructor
  · intro g
    have a : viajero x := (mismo x n _).mp g.origen
    refine ⟨a,g.plazo,rfl,?_,?_,?_⟩
    · intro b k q e
      by_contra! r
      have u := g.fecha _ k ((viaja D x i k b n).mpr q)
        (by unfold cambia alza;rw [(avanza (r.le.trans l) _ _ _ _).1,e,(centro l _ _).1])
      omega
    · intro b q e
      have u := g.alto _ ((viaja D x i i b n).mpr q)
        (by unfold cambia alza;rw [(avanza l _ _ _ _).1,e,(centro l _ _).1])
      unfold cambia alza at u
      rwa [(avanza l _ _ _ _).2,(centro l _ _).2] at u
    intro b q e r
    have u := g.bajo _ ((viaja D x i i b n).mpr q)
      (by unfold cambia alza;rw [(avanza l _ _ _ _).1,e,(centro l _ _).1])
      (by unfold cambia alza;rw [(avanza l _ _ _ _).2,r,(centro l _ _).2])
    rw [←identica l] at u
    unfold cambia mueve at u
    rwa [r,add_le_add_iff_right] at u
  intro g
  have e := traslada l l g n
  rwa [identica l] at e

end CodexBTrasladoDeLaVisita
#print axioms CodexBTrasladoDeLaVisita.mismo
#print axioms CodexBTrasladoDeLaVisita.identica
#print axioms CodexBTrasladoDeLaVisita.anterior
#print axioms CodexBTrasladoDeLaVisita.traslada
#print axioms CodexBTrasladoDeLaVisita.fiel
