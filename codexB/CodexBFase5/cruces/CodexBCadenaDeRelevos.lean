import CodexBAlcanceDeUnRelevo

/- Codex B · A cada punto entre la salida y la frontera voraz
   le corresponde una cadena real. Una repetición permite gastar
   un enlace que sobre sin cambiar de viajero. -/
namespace CodexBCadenaDeRelevos
open Salidas (iterar sumar)
open CodexBEncuentroDieciseis (viajero continua)
open CodexBRedDePlazo (toca grupo)
open CodexBAlcanceDeUnRelevo
attribute [local irreducible] Salidas.T iterar QuinceMenos.pendientes

def cadena (D : ℕ) : ℕ → ℕ → ℕ → Prop
| 0,x,y => x=y
| n+1,x,y => ∃ w, toca D x w ∧ cadena D n w y

def junta (D n x y : ℕ) := ∃ k l, k+l=n ∧
  ∃ i≤ radio D x k, ∃ j≤ radio D y l, iterar i x=iterar j y

variable {D x y z n m j i k : ℕ}

theorem vuelta (h : toca D x y) : toca D y x := by
  obtain ⟨p,q,i,a,j,b,e⟩ := h
  exact ⟨q,p,j,b,i,a,e.symm⟩

theorem bucle (p : viajero x) (D : ℕ) : toca D x x :=
  ⟨p,p,0,Nat.zero_le _,0,Nat.zero_le _,rfl⟩

theorem una (h : toca D x y) : cadena D 1 x y := ⟨y,h,rfl⟩

theorem concatena (a : cadena D n x y) (b : cadena D m y z) :
    cadena D (n+m) x z := by
  induction n generalizing x with
  | zero =>
    rw [cadena] at a
    rwa [a,zero_add]
  | succ n ih =>
    obtain ⟨w,h,g⟩ := a
    rw [Nat.succ_add,cadena]
    exact ⟨w,h,ih g⟩

theorem invierte (a : cadena D n x y) : cadena D n y x := by
  induction n generalizing x with
  | zero => exact Eq.symm (by exact a : x=y)
  | succ n ih =>
    obtain ⟨w,h,g⟩ := a
    exact concatena (ih g) (una (vuelta h))

theorem pertenece (a : cadena D n x y) : grupo D x y := by
  induction n generalizing x with
  | zero =>
    rw [cadena] at a
    rw [a];exact .refl _
  | succ n ih =>
    obtain ⟨w,h,g⟩ := a
    exact .trans _ _ _ (.rel _ _ h) (ih g)

theorem grupo_iff : grupo D x y ↔ ∃ n, cadena D n x y := by
  refine ⟨fun g=>?_,fun ⟨_,a⟩=>pertenece a⟩
  induction g with
  | rel _ _ e => exact ⟨1,una e⟩
  | refl => exact ⟨0,rfl⟩
  | symm _ _ _ h => exact h.imp (fun _=>invierte)
  | trans _ _ _ _ _ h k =>
    obtain ⟨n,a⟩ := h
    obtain ⟨m,b⟩ := k
    exact ⟨n+m,concatena a b⟩

theorem cubre (p : viajero x) (a : i≤ radio D x k) :
    ∃ w, cadena D k x w ∧ viajero w ∧ ∃ j≤D, iterar i x=iterar j w := by
  induction k generalizing i with
  | zero => exact ⟨x,rfl,p,i,a,rfl⟩
  | succ k ih =>
    by_cases t : i≤ radio D x k
    · obtain ⟨w,h,q,j,b,e⟩ := ih t
      exact ⟨w,concatena h (una (bucle q D)),q,j,b,e⟩
    let r := radio D x k
    rw [radio] at a
    change i≤ r+(D-fecha D (iterar r x)) at a
    change ¬i≤ r at t
    obtain ⟨w,h,q,j,b,e⟩ := ih (le_refl _)
    obtain ⟨l,v,u,f⟩ := (opcion D (iterar r x)).resolve_left (by omega)
    have s : toca D w v := ⟨q,u,j,b,_,l.le,e.symm.trans f.symm⟩
    have g := continua f.symm (i-r)
    rw [Nat.add_sub_of_le (by omega : r≤ i)] at g
    exact ⟨v,concatena h (una s),u,fecha D (iterar r x)+(i-r),by omega,g⟩

theorem arma (p : viajero x) (q : viajero y) (h : junta D n x y) :
    cadena D (n+1) x y := by
  obtain ⟨k,l,rfl,i,a,j,b,e⟩ := h
  obtain ⟨w,g,p,s,c,f⟩ := cubre p a
  obtain ⟨v,t,q,r,d,u⟩ := cubre q b
  have m : toca D w v := ⟨p,q,s,c,r,d,f.symm.trans (e.trans u)⟩
  rw [show k+l+1=k+1+l by omega]
  exact concatena (concatena g (una m)) (invierte t)

end CodexBCadenaDeRelevos
#print axioms CodexBCadenaDeRelevos.grupo_iff
#print axioms CodexBCadenaDeRelevos.cubre
#print axioms CodexBCadenaDeRelevos.arma
