/- Hay tres umbrales uniformes distintos. Las alturas de prueba y las de
   contraejemplo se miden con L=2^(h+1), plazo entero 6*h/5. -/
import PlazoTotal
namespace UmbralTotal
open RegresoTotal TramoGeneral ComponenteTerminal RelojTotal
open RetornoElegido EscalaTotal PlazoTotal InduccionImpares

variable {l a p j r b h H t : Nat}

theorem borde (w : Admite (2^(h+1)) (9*l+2)) (g : Inicio l a p)
    (v : Bloque a j r b)
    (d : (13≤h ∧ h≤19 ∧ 6*h/5+2≤2*p+r) ∨
      (30≤h ∧ h≤34 ∧ 6*h/5<2*p+(r+2))) :
    (h=16 ∨ h=34) ∧ p=1 ∧ b=0 ∧ 2*p+r=h+5 ∧ 2^(2*p+r)*3=9*l+2+4^p := by
  obtain ⟨z,k,u,e,o,y⟩ := v
  have z3 := TerminalesHuella.tres (n:=r) (u:=u) (by omega)
  obtain ⟨c,f⟩ := cota w g o e
  clear w
  obtain ⟨n,m,x⟩ := f (by omega)
  clear f
  have i := identidad g e
  rw [x] at i
  have aux := excepcion (h:=h) (q:=2*p+r) m g.1 o z3 i (by omega)
  obtain ⟨q,pp,uu⟩ := aux
  rw [uu] at y
  have u0 : b=0 := by
    by_cases h0 : b=0
    · exact h0
    rw [show b=1 by omega] at y
    rcases (show r=19 ∨ r=37 by omega) with rfl|rfl <;> omega
  refine ⟨by omega,pp,u0,by omega,?_⟩
  rw [← uu]
  exact identidad g e

theorem contacto (w : Admite (2^(h+1)) (9*l+2)) (g : Inicio l a p)
    (v : Bloque a j r b) (m : 13≤h) : RelojTotal.contacto p r b≤6*h/5 := by
  have k := v.2.1
  obtain ⟨u,e,o,_⟩ := v.2.2
  have c := (cota w g o e).1
  unfold RelojTotal.contacto
  split
  · omega
  apply Nat.le_of_not_gt
  intro d
  have z := borde (h:=h) w g v (Or.inl (by omega))
  omega

theorem tardio (w : Admite (2^(h+1)) (9*l+2)) (g : Inicio l a p)
    (v : Bloque a j r b) (m : 30≤h) (d : 6*h/5<2*p+(r+2)) :
    h=34 ∧ p=1 ∧ b=0 ∧ r=37 ∧ 9*l+2=81*20361326440+20 := by
  obtain ⟨u,e,o,y⟩ := v.2.2
  have c := (cota w g o e).1
  obtain ⟨q,pp,bb,z,i⟩ := borde (h:=h) w g v (Or.inr (by omega))
  have k : h=34 := by omega
  have r0 : r=37 := by omega
  rw [pp,r0] at i
  exact ⟨k,pp,bb,r0,Nat.add_right_cancel i.symm⟩

theorem todos (w : Admite (2^(h+1)) (9*l+2)) (v : Primero l j t)
    (m : 35≤h) : t≤6*h/5 := by
  obtain ⟨r,b,a,p,g,z⟩ := RegresoTotal.caracterizacion.mp ⟨_,v⟩
  rw [(univoco v (RegresoTotal.fecha g z)).1]
  exact Nat.le_of_not_gt fun d => by have := tardio w g z (by omega) d;omega

theorem elegidos {x : Nat} (w : Admite (2^(h+1)) (9*l+2)) (v : Primero l j t)
    (m : 30≤h) (u : Elegido x) (f : origen x=9*l+2) : t≤6*h/5 := by
  obtain ⟨r,b,a,p,g,z⟩ := RegresoTotal.caracterizacion.mp ⟨_,v⟩
  rw [(univoco v (RegresoTotal.fecha g z)).1]
  apply Nat.le_of_not_gt
  intro d
  have := tardio w g z m d
  unfold Elegido IndiceTerminal.Clases at u
  dsimp only at u
  unfold origen at f
  split at f <;> omega

theorem nivel (w : Admite (2^(h+1)) (9*l+2)) (g : Inicio l a p)
    (v : Bloque a j r b) (m : 13≤h) (d : 6*h/5≤H) : 1≤rango p r b H := by
  have := contacto w g v m
  have k := v.2.1
  unfold RelojTotal.contacto at this
  unfold rango
  dsimp only
  split at this <;> split <;> try omega
  all_goals split <;> try omega
  all_goals split <;> omega

end UmbralTotal
#print axioms UmbralTotal.contacto
#print axioms UmbralTotal.tardio
#print axioms UmbralTotal.todos
#print axioms UmbralTotal.elegidos
#print axioms UmbralTotal.nivel
