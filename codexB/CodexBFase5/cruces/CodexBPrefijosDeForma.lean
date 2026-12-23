import CodexBArbolLevantado
import CodexBUveUnica

/- Codex B · El árbol ordenado conserva cada vértice de los
   caminos clásicos, incluidas las V que el atajo no muestra.
   En la caja hasta la reducción, una sola fila positiva
   determina todos los órdenes y todos los encuentros. -/
namespace CodexBPrefijosDeForma
open Salidas Reinicios IgualdadIdentitaria CodexBVertice CodexBArbolLevantado
open CodexBMenorPaso CodexBOrdenTotalAfin CodexBBrechaRelativa
open CodexBUltimaUve CodexBPendientesImpares CodexBDireccionPar
attribute [local irreducible] T iterar peso camino
variable {x y z w d e n k i j m u : ℕ}

theorem par (g : Nodo z w y (d+1)) (h : y%2=0) (n : ℕ) :
    IgualdadIdentitaria.paso (eleva w n y (d+1))=eleva w n (T y) d := by
  obtain ⟨u,v⟩ := arista g n
  rw [paso_par (v.trans h),←u,T,ite_eq_left (v.trans h)]

theorem impar (g : Nodo z w y (d+1)) (h : y%2=1) :
    Nodo z w (3*y+1) (d+1) ∧ altura (d+1) (3*y+1)+1=altura (d+1) y ∧
    ∀ n, IgualdadIdentitaria.paso (eleva w n y (d+1))=eleva w n (3*y+1) (d+1) := by
  have b : (3*y+1)%2=0 := by omega
  have f : T (3*y+1)=T y := by rw [T,ite_eq_left b,T,ite_eq_right (by omega)]
  have s : peso (d+1) (3*y+1)+1=peso (d+1) y := by
    rw [peso,peso,b,f,h];omega
  have a := g.2
  refine ⟨⟨?_,by omega⟩,by unfold altura;omega,?_⟩
  · rw [iterar,f];exact (padre g).1
  intro n
  have t := (arista g n).2.trans h
  rw [paso_impar t,eleva,eleva,salto,salto,
    show w-peso (d+1) (3*y+1)=(w-peso (d+1) y)+1 by omega,pow_succ]
  ring

theorem sigue (g : Nodo z w y d) (l : 0<altura d y) :
    ∃ u e, Nodo z w u e ∧ altura e u+1=altura d y ∧
    ∀ n, IgualdadIdentitaria.paso (eleva w n y d)=eleva w n u e := by
  cases d with
  | zero => simp [altura,peso] at l
  | succ d =>
    rcases Nat.mod_two_eq_zero_or_one y with b|b
    · exact ⟨_,_,padre g,by rw [altura,altura,peso,b];omega,par g b⟩
    exact ⟨_,_,impar g b⟩

theorem tramo (g : Nodo z w y d) (l : k≤altura d y) :
    ∃ u e, Nodo z w u e ∧ altura e u+k=altura d y ∧
    ∀ n, camino k (eleva w n y d)=eleva w n u e := by
  induction k with
  | zero => exact ⟨y,d,g,rfl,by intro n;rw [camino]⟩
  | succ k ih =>
    obtain ⟨u,e,h,b,t⟩ := ih (by omega)
    obtain ⟨v,f,q,c,s⟩ := sigue h (by omega)
    exact ⟨v,f,q,by omega,fun n=>by rw [camino_mas_uno,t,s]⟩

theorem compara (s : Vale w) (p : Nodo z w x d) (q : Nodo z w y e)
    (g : i≤altura d x) (h : j≤altura e y) (v : 0<n) (r : 0<m) :
    (camino i (eleva w n x d)<camino j (eleva w n y e) ↔
     camino i (eleva w m x d)<camino j (eleva w m y e)) ∧
    (camino i (eleva w n x d)=camino j (eleva w n y e) ↔
     camino i (eleva w m x d)=camino j (eleva w m y e)) := by
  obtain ⟨a,b,t,_,u⟩ := tramo p g
  obtain ⟨c,f,l,_,w⟩ := tramo q h
  rw [u,u,w,w]
  exact ⟨(orden s (ruta t) (ruta l) v).trans (orden s (ruta t) (ruta l) r).symm,
    (iguales s (ruta t) (ruta l) v).trans (iguales s (ruta t) (ruta l) r).symm⟩

theorem fecha (s : Vale w) (p : Nodo z w x d) (q : Nodo z w y e)
    (g : i≤altura d x) (h : j≤altura e y) (v : 0<n)
    (l : camino i (eleva w n x d)=camino j (eleva w n y e)) :
    altura d x+j=altura e y+i ∧
    ∀ m, camino i (eleva w m x d)=camino j (eleva w m y e) := by
  obtain ⟨a,b,t,r,u⟩ := tramo p g
  obtain ⟨c,f,k,w,z⟩ := tramo q h
  rw [u,z] at l
  obtain ⟨rfl,rfl⟩ := inyectiva s v t k l
  exact ⟨by omega,fun m=>by rw [u,z]⟩

theorem sin_bucle (s : Vale w) (p : Nodo z w x d)
    (g : i≤altura d x) (h : j≤altura d x) (v : 0<n)
    (l : camino i (eleva w n x d)=camino j (eleva w n x d)) : i=j := by
  have t := (fecha s p p g h v l).1
  omega

end CodexBPrefijosDeForma
#print axioms CodexBPrefijosDeForma.impar
#print axioms CodexBPrefijosDeForma.tramo
#print axioms CodexBPrefijosDeForma.compara
#print axioms CodexBPrefijosDeForma.fecha
#print axioms CodexBPrefijosDeForma.sin_bucle

