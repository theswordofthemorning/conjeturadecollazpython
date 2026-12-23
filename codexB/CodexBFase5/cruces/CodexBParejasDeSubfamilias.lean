import CodexBCopiaHastaElDestino
/- Codex B · Todo viajero admite infinitos compañeros más altos
   que sobreviven a la red antigua. Cada pareja se replica en dos
   subfamilias. En todas las copias se elimina el mismo lado. -/
namespace CodexBParejasDeSubfamilias
open Salidas (iterar T)
open Reinicios (peso)
open CodexBRedDeOmar (Minima)
open CodexBEncuentroDieciseis (viajero en grande)
open CodexBRedPorPrimerCorte (sigue)
open CodexBVentanaPorCortes (visto exacta contiene misma)
open CodexBRedDePlazo (grupo minimo)
open CodexBCincoDescartes (Descarta descarta)
open CodexBCopiaHastaElDestino (B copia mantiene conduce destino)
open CodexBArranque (P)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y z j k : ℕ}

def X (x k n : ℕ) := copia x 1 (3^k*n)
def Y (y j n : ℕ) := copia y (j+1) n

def pareja (x y j k : ℕ) :=
  viajero x ∧ viajero y ∧ Minima y ∧ x<y ∧
  sigue (visto 44) y (j+1) ∧ iterar (j+1) y=T x ∧ peso j (T y)=k

def tacha (x y : ℕ) :=
  viajero x ∧ viajero y ∧ Minima y ∧ x<y ∧ grupo 44 x y ∧
    ¬minimo 44 y ∧ Descarta y x

theorem primero (p : viajero x) (j : ℕ) :
    2*T x=3*x+1 ∧ peso (j+1) x=1+peso j (T x) := by
  have l := CodexBNudoDeV.cuatro (en p)
  have e : x%2=1 := by omega
  exact ⟨by rw [T,ite_eq_right (by omega)];omega,by rw [peso,e]⟩

theorem orden (a : pareja x y j k) : 3^k<2^j := by
  obtain ⟨p,q,_,l,_,e,rfl⟩ := a
  have h := BasesPadres.cota (j+1) y
  rw [e,(primero q j).2,pow_add,pow_one,pow_succ,mul_assoc _ 2,(primero p 0).1] at h
  by_contra! b
  have u := Nat.mul_le_mul_right (3*x+1) b
  have w := Nat.mul_lt_mul_of_pos_left (show 3*x+1<3*y by omega)
    (show 0<3^peso j (T y) by positivity)
  apply w.not_ge
  apply le_trans _ (h.trans u)
  exact le_of_eq (by ring)

theorem subfamilias (p : viajero x) (q : viajero y) (j k n : ℕ) :
    X x k n=P (x%589824) (x/589824+2^99*3^(67+k)*n) ∧
    Y y j n=P (y%589824) (y/589824+2^(99+j)*3^67*n) := by
  have a := CodexBNudoDeV.origen (en p)
  have b := CodexBNudoDeV.origen (en q)
  unfold X Y copia B CodexBPeriodoDeRed.D P
  unfold P at a b
  rw [pow_add,pow_add,pow_add]
  constructor
  · linear_combination (norm:=ring) a
  · linear_combination (norm:=ring) b

theorem cita (a : pareja x y j k) (n : ℕ) :
    iterar (j+1) (Y y j n)=T (X x k n) := by
  obtain ⟨p,q,_,_,_,e,rfl⟩ := a
  rw [←show iterar 1 (X x (peso j (T y)) n)=T (X x (peso j (T y)) n) by rw [iterar,iterar]]
  rw [X,Y,destino,destino,e,(primero q j).2,(primero p 0).2,iterar,iterar,peso,pow_add]
  ring

theorem elimina (a : pareja x y j k) (n : ℕ) :
    tacha (X x k n) (Y y j n) ∧ (Minima (X x k n) ↔ Minima x) := by
  have ord := orden a
  have enc := cita a n
  obtain ⟨p,q,m,l,s,_,_⟩ := a
  obtain ⟨u,r⟩ := mantiene p 1 (3^k*n)
  obtain ⟨v,t⟩ := mantiene q (j+1) n
  have h : X x k n < Y y j n := by
    rw [X,Y,copia,copia,pow_one,pow_succ']
    apply Nat.add_lt_add_of_lt_of_le l
    rw [mul_assoc 2 (2^j),mul_left_comm B]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ord.le)
  have g : grupo 44 (X x k n) (Y y j n) := by
    apply (exacta u v).mpr
    exact ⟨_,⟨1,contiene u (by decide),show iterar 1 (X x k n)=T (X x k n) by rw [iterar,iterar]⟩,
      j+1,conduce s _,enc⟩
  have b := grande u
  refine ⟨⟨u,v,t.mpr m,h,g,fun f=>h.not_ge (f _ (.symm _ _ g)),?_⟩,r⟩
  exact descarta (lt_of_lt_of_le (by decide : 0<27) b) h (misma (.symm _ _ g))

theorem abundan (p : viajero x) (K : ℕ) : ∃ y>K, ∃ j k, pareja x y j k := by
  have v : T x%3≠0 := by have := (primero p 0).1;omega
  obtain ⟨y,l,q,m,j,h,g⟩ := CodexBMinimosPorDestino.mayor v (x+K+T x)
  cases j with
  | zero => rw [iterar] at g;omega
  | succ j => exact ⟨y,by omega,j,_,p,q,m,by omega,h,g,rfl⟩

end CodexBParejasDeSubfamilias
#print axioms CodexBParejasDeSubfamilias.orden
#print axioms CodexBParejasDeSubfamilias.subfamilias
#print axioms CodexBParejasDeSubfamilias.cita
#print axioms CodexBParejasDeSubfamilias.elimina
#print axioms CodexBParejasDeSubfamilias.abundan
