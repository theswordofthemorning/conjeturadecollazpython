import CodexBRedAmpliada
import CodexBNoventaYOcho
import CodexBCapaClasica

/- Codex B · Todo descarte de los 39 patrones aparece en los primeros
   cuatro enlaces de la red de 45, aun con un prefijo de varias piezas. -/
namespace CodexBCuatroEnlaces
open Salidas (T iterar sumar)
open CodexBEncuentroDieciseis (viajero en continua)
open CodexBTextoDeUves (Pieza enlace paso)
open CodexBRutaAbierta (Ruta primera ancho una une)
open CodexBRedDeOmar (Minima)
open CodexBUltimoBrazo (V)
open CodexBRedAmpliada (via)
open CodexBAlcanceDeUnRelevo (radio margen domina)
open CodexBCadenaDeRelevos (cadena arma invierte)
attribute [local irreducible] T iterar QuinceMenos.pendientes
variable {x y z i j k n m : ℕ} {d : Pieza}

theorem paso_v (p : viajero y) (a : iterar i x=V y) :
    iterar (i+1) x = iterar 1 y := by
  have f := CodexBNudoDeV.cuatro (en p)
  rw [sumar,a]
  simp only [iterar,T,V]
  split_ifs <;> omega

theorem pieza (a : enlace d x y) :
    viajero x ∧ viajero y ∧ iterar (14*paso d+1) x = iterar 1 y := by
  cases d with
  | una r s =>
    change CodexBDosExcepciones.Cita r s 14 x y at a
    exact ⟨via a.1,via a.2.1,paso_v (via a.2.1) a.2.2⟩
  | dos r s =>
    change CodexBNudoCorto.Nudo r s x y at a
    exact ⟨via a.1,via a.2.1,paso_v (via a.2.1) a.2.2.2⟩

theorem ruta (a : Ruta x z n) :
    (viajero x ↔ viajero z) ∧ iterar (14*n+1) x = iterar 1 z := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rcases primera a with ⟨rfl,rfl⟩|⟨d,y,m,_,p,b,e⟩
    · exact ⟨Iff.rfl,rfl⟩
    obtain ⟨q,u,f⟩ := pieza p
    obtain ⟨l,g⟩ := ih m (by have := ancho d;omega) b
    have w := continua f (14*m)
    rw [show 14*paso d+1+14*m=14*n+1 by omega,add_comm 1] at w
    exact ⟨iff_of_true q (l.mp u),w.trans g⟩

theorem bloque (a : Ruta x z n) (h : 3<n) :
    ∃ y i j, 2 ≤ i ∧ i≤3 ∧ i+j=n ∧ Ruta x y i ∧ Ruta y z j ∧ viajero y := by
  rcases primera a with e|⟨d,y,m,_,p,b,e⟩
  · omega
  have t := ancho d
  by_cases f : paso d=2
  · exact ⟨_,_,_,by omega,by omega,e.symm,una p,b,(pieza p).2.1⟩
  rcases primera b with g|⟨v,w,r,_,q,c,g⟩
  · omega
  have u := ancho v
  exact ⟨w,paso d+paso v,r,by omega,by omega,by omega,une (una p) (una q),c,(pieza q).2.1⟩

theorem alcance (a : Ruta x z n) (h : n≤2*k+3) : 14*n+1≤radio 45 x k := by
  induction k generalizing x n with
  | zero => rw [radio];omega
  | succ k ih =>
    by_cases l : n≤3
    · exact le_trans (by omega) (margen _ _ _).1
    obtain ⟨y,i,j,u,v,e,b,c,p⟩ := bloque a (by omega)
    have f := domina p (by rw [radio];omega : 14*i+1≤radio 45 x 0)
      (by decide : 1≤45) (ruta b).2 k
    rw [zero_add] at f
    have := ih c (by omega)
    omega

theorem dos (p : viajero x) (a : Ruta x z i) (b : Ruta y z j)
    (l : i≤9) (f : j≤3) : cadena 45 4 x y := by
  obtain ⟨c,u⟩ := ruta a
  obtain ⟨g,v⟩ := ruta b
  exact arma p (g.mpr (c.mp p)) ⟨3,0,rfl,_,alcance a l,_,alcance b f,u.trans v.symm⟩

theorem cuatro (p : viajero x) (a : ¬Minima x) :
    ∃ y, y<x ∧ cadena 45 4 x y := by
  obtain ⟨y,z,i,j,h,r,s,u,v,c⟩ := CodexBNoventaYOcho.plazos a
  refine ⟨y,h.2.1,?_⟩
  rcases (by omega : i≤3 ∨ 3 < i) with t|t
  · exact invierte (dos ((ruta s).1.mpr ((ruta r).1.mp p)) s r (by omega) t)
  exact dos p r s (by omega) (by omega)

end CodexBCuatroEnlaces
#print axioms CodexBCuatroEnlaces.ruta
#print axioms CodexBCuatroEnlaces.alcance
#print axioms CodexBCuatroEnlaces.cuatro
