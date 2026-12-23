import CodexBCoordenadasEn45
import CodexBDistanciaDeLaRed

/- Codex B · La fórmula de la distancia respeta las dos coordenadas.
   Dos rutas de la misma longitud pueden registrar distintas vueltas. -/
namespace CodexBDistanciaConCoordenadas
open Salidas (iterar)
open CodexBEncuentroDieciseis (viajero continua)
open CodexBAlcanceDeUnRelevo
open CodexBCartografia
open CodexBCadenaDeRelevos (cadena)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes

def junta (D n x y : ℕ) (u : Coordenadas) := ∃ k l, k+l=n ∧
  ∃ i≤ radio D x k, ∃ j≤ radio D y l, anota x i y j u

variable {D x y w n i j k : ℕ} {u v : Coordenadas}

theorem olvida (a : Ruta (ventana D) x y n u) : cadena D n x y := by
  induction a with
  | cero => exact rfl
  | paso e _ h =>
    obtain ⟨p,q,i,j,a,b,t⟩ := e
    exact ⟨_,⟨p,q,i,a,j,b,t.1⟩,h⟩

theorem registra (a : cadena D n x y) : ∃ u, Ruta (ventana D) x y n u := by
  induction n generalizing x with
  | zero =>
    rw [cadena] at a
    rw [a]
    exact ⟨_,.cero _⟩
  | succ n ih =>
    obtain ⟨w,⟨p,q,i,h,j,g,e⟩,r⟩ := a
    obtain ⟨z,t⟩ := ih r
    exact ⟨_,.paso ⟨p,q,i,j,h,g,e,rfl⟩ t⟩

theorem mueve (h : enlace (ventana D) x w u) (t : junta D n w y v) :
    junta D (n+1) x y (u+v) := by
  obtain ⟨_,p,i,j,a,b,e⟩ := h
  unfold ventana at a b
  obtain ⟨k,l,g,r,s,z,d,f⟩ := t
  rcases le_total j r with q|q
  · have u := domina p (x:=x) (k:=0) (by exact a : i≤radio D x 0) b e.1 k
    rw [zero_add] at u
    exact ⟨k+1,l,by omega,_,by omega,_,by omega,triangula e f⟩
  have u := extiende p d (q.trans b) f.1.symm
  have := a.trans (margen D x k).1
  exact ⟨k,l+1,by omega,_,by omega,_,by omega,triangula e f⟩

theorem reduce (h : Ruta (ventana D) x y (n+1) u) : junta D n x y u := by
  induction n generalizing x u with
  | zero =>
    cases h with
    | paso p t =>
      cases t
      rw [add_zero]
      obtain ⟨_,_,i,j,a,b,e⟩ := p
      exact ⟨0,0,rfl,i,a,j,b,e⟩
  | succ n ih =>
    cases h with
    | paso p t => exact mueve p (ih t)

theorem cubre (p : viajero x) (a : i≤radio D x k) :
    ∃ w j, viajero w ∧ j≤D ∧ iterar i x = iterar j w ∧
      Ruta (ventana D) x w k (marca x i-marca w j) := by
  induction k generalizing i with
  | zero => exact ⟨x,i,p,a,rfl,by rw [sub_self];exact .cero _⟩
  | succ k ih =>
    by_cases t : i≤radio D x k
    · obtain ⟨w,j,q,b,e,h⟩ := ih t
      have c : enlace (ventana D) w w 0 := ⟨q,q,j,j,b,b,rfl,sub_self _⟩
      exact ⟨w,j,q,b,e,by simpa using pega h (camino c)⟩
    let r := radio D x k
    rw [radio] at a
    change i≤r+(D-fecha D (iterar r x)) at a
    change ¬i≤r at t
    obtain ⟨w,j,q,b,e,h⟩ := ih (le_refl _)
    obtain ⟨l,v,o,f⟩ := (opcion D (iterar r x)).resolve_left (by omega)
    let s := fecha D (iterar r x)
    have c : enlace (ventana D) w v (marca w j-marca v s) :=
      ⟨q,o,j,s,b,l.le,e.symm.trans f.symm,rfl⟩
    have z := pega h (camino c)
    rw [sub_add_sub_cancel] at z
    have G : anota x r v s (marca x r-marca v s) := ⟨f.symm,rfl⟩
    have g := estira G (i-r)
    rw [Nat.add_sub_of_le (by omega : r ≤ i)] at g
    exact ⟨v,_,o,by unfold s;omega,g.1,by rw [g.2];exact z⟩

theorem arma (p : viajero x) (q : viajero y) (h : junta D n x y u) :
    Ruta (ventana D) x y (n+1) u := by
  obtain ⟨k,l,rfl,i,a,j,b,e⟩ := h
  obtain ⟨w,s,P,c,f,g⟩ := cubre p a
  obtain ⟨z,r,Q,d,t,v⟩ := cubre q b
  have m : enlace (ventana D) w z (marca w s-marca z r) :=
    ⟨P,Q,s,r,c,d,f.symm.trans (e.1.trans t),rfl⟩
  have o := pega (pega g (camino m)) (revierte v)
  rwa [neg_sub,sub_add_sub_cancel,sub_add_sub_cancel,e.2,
    show k+1+l=k+l+1 by omega] at o

theorem distancia (p : viajero x) (q : viajero y) :
    Ruta (ventana D) x y (n+1) u ↔ junta D n x y u :=
  ⟨reduce,arma p q⟩

end CodexBDistanciaConCoordenadas
#print axioms CodexBDistanciaConCoordenadas.registra
#print axioms CodexBDistanciaConCoordenadas.olvida
#print axioms CodexBDistanciaConCoordenadas.distancia
