import CodexBCimaBaja

/- Codex B · El siguiente récord permite calcular la entrada de la
   derecha. La cima inicial es un corte dentro de su árbol. -/
namespace CodexBCimaSube
open Salidas Reinicios CodexBPrimerExceso CodexBRamasPrecio CodexBUmbralArbol
open CodexBTraslado CodexBLecturaCima CodexBPrimerRecord CodexBCimaBaja
open CodexBPodaRecord CodexBRecordPrecio
variable {b c k K i x t : ℕ}

structure Siguiente (b k c : ℕ) : Prop where
  h : Primero (b+1) 1 k
  e : iterar k (b+1)=c+1

def Derecha (b k c i x : ℕ) := Cabeza c k (b+1) i x

def J (b k K : ℕ) := K+peso k (b+1)

theorem Siguiente.record (a : Siguiente b k c) : Record (b+1) k :=
  minimo (by decide) a.h

theorem Siguiente.entrada (a : Siguiente b k c) : Entrada c k (b+1) :=
  ⟨by omega,a.e,.inr a.record⟩

theorem Siguiente.alta (a : Siguiente b k c) : b<c := by
  have e := (original a.entrada).2 0 a.record.1
  rw [iterar] at e
  omega

theorem Siguiente.longitud (a : Siguiente b k c) : k≤c :=
  CodexBPesoArbol.profundidad (original a.entrada)

theorem centro (b K k t : ℕ) : F (J b k K) t k (b+1)=altura b K k t+1 := by
  unfold F J CodexBTraslado.paso altura
  rw [Nat.add_sub_cancel]
  ring

theorem Siguiente.corte (a : Siguiente b k c) (u : c<K) (v : c<t) :
    Corte c (J b k K) t k (b+1) (altura b K k t) :=
  ⟨⟨by unfold J;omega,v⟩,a.entrada,centro _ _ _ _⟩

theorem Siguiente.salida (a : Siguiente b k c) (g : larga (b+1) k≤t) (K : ℕ) :
    Sale (altura b K k t+1) (altura b K k t+1) (c+3^(J b k K)*t+1) := by
  have f (j : ℕ) (l : j<k) : 3^peso j (b+1)≤2^j := by simpa using a.h.2 j l
  have h : 2^k<3^peso k (b+1) := by simpa using a.h.1
  have w := Nat.mul_le_mul_left (3^K) (Nat.mul_le_mul_right t h.le)
  have u := a.alta
  refine desde (acota rfl g f) ?_
  rw [CodexBCimaBaja.llega,a.e,add_right_comm]
  apply Sale.fuera
  unfold altura
  rw [pow_add,mul_assoc]
  omega

theorem existe (a : Siguiente b k c) (m : (b+1)%6=2) :
    ∃ j y, Derecha b k c j y := by
  let K := c+1
  let t := 2*(c+1+larga (b+1) k)
  let B := altura b K k t
  have g : larga (b+1) k≤t := by unfold t;omega
  have l := a.corte (by omega : c<K) (by unfold t;omega : c<t)
  have q := CodexBTechoFisico.retorno (a.salida g K)
  have f : (B+1)%2=0 := by
    unfold B altura t
    rw [mul_left_comm (2^k),mul_left_comm (3^K)]
    omega
  have e : T (B+1)=(B+1)/2 := by unfold T;rw [ite_eq_left f]
  change Sale B (T (B+1)) _ at q
  rw [e] at q
  exact l.existe (by omega) (by omega) q

end CodexBCimaSube

#print axioms CodexBCimaSube.Siguiente.alta
#print axioms CodexBCimaSube.Siguiente.longitud
#print axioms CodexBCimaSube.Siguiente.salida
#print axioms CodexBCimaSube.existe
