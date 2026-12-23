import CodexBCadenaDeRelevos

/- Codex B · Distancia exacta en la red, sin abrir su árbol de
   vecinos. Se admiten llegadas asíncronas, repeticiones y ciclos. -/
namespace CodexBDistanciaDeLaRed
open Salidas (iterar sumar)
open CodexBEncuentroDieciseis (viajero continua)
open CodexBRedDePlazo (toca grupo)
open CodexBAlcanceDeUnRelevo
open CodexBCadenaDeRelevos
attribute [local irreducible] Salidas.T iterar QuinceMenos.pendientes
variable {D x y w n i j k l : ℕ}

theorem mueve (h : toca D x w) (u : junta D n w y) : junta D (n+1) x y := by
  obtain ⟨_,p,i,a,j,b,e⟩ := h
  obtain ⟨k,l,v,r,s,t,d,f⟩ := u
  rcases le_total j r with g|g
  · have z := domina p (x:=x) (k:=0) (by exact a : i≤ radio D x 0) b e k
    rw [zero_add] at z
    have z' : i+(r-j)≤ radio D x (k+1) := by omega
    have c := continua e (r-j)
    rw [Nat.add_sub_of_le g] at c
    exact ⟨k+1,l,by omega,i+(r-j),z',t,d,c.trans f⟩
  have z := extiende p d (g.trans b) f.symm
  have z' : t+(j-r)≤ radio D y (l+1) := by omega
  have c := continua f (j-r)
  rw [Nat.add_sub_of_le g] at c
  exact ⟨k,l+1,by omega,i,a.trans (margen D x k).1,t+(j-r),z',e.trans c⟩

theorem reduce (h : cadena D (n+1) x y) : junta D n x y := by
  induction n generalizing x with
  | zero =>
    obtain ⟨w,⟨_,_,i,a,j,b,e⟩,g⟩ := h
    rw [cadena] at g
    rw [g] at e
    exact ⟨0,0,rfl,i,a,j,b,e⟩
  | succ n ih =>
    obtain ⟨w,e,g⟩ := h
    exact mueve e (ih g)

theorem distancia (p : viajero x) (q : viajero y) :
    cadena D (n+1) x y ↔ junta D n x y := ⟨reduce,arma p q⟩

theorem alcanza (p : viajero x) (q : viajero y) (h : 45≤D)
    (e : iterar i x=iterar j y) :
    cadena D (i-D+(j-D)+1) x y :=
  arma p q ⟨i-D,j-D,rfl,i,le_trans (by omega : i≤D+(i-D)) (gana p h _),
    j,le_trans (by omega : j≤D+(j-D)) (gana q h _),e⟩

theorem extremos (h : cadena D (n+1) x y) :
    ∃ i j, i+j≤(n+2)*D ∧ iterar i x=iterar j y := by
  obtain ⟨k,l,rfl,i,a,j,b,e⟩ := reduce h
  have u := a.trans (margen D x k).2
  have v := b.trans (margen D y l).2
  exact ⟨i,j,by rw [show k+l+2=k+1+(l+1) by omega,add_mul];omega,e⟩

end CodexBDistanciaDeLaRed
#print axioms CodexBDistanciaDeLaRed.mueve
#print axioms CodexBDistanciaDeLaRed.distancia
#print axioms CodexBDistanciaDeLaRed.alcanza
#print axioms CodexBDistanciaDeLaRed.extremos
