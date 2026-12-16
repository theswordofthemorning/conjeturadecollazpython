/- Infinitas antepasadas impares de un mismo y que no vuelven a visitarse.
   Sus conjuntos de entrada por T son disjuntos. -/
import SemillasBanda
namespace IndiceOnce.Conos
open Salidas Copa Semillas
set_option maxHeartbeats 1200000

def Visita (x y : Nat) := ∃ i, iterar i x=y
def Entrada (y u : Nat) := Apta u ∧ Previa y u ∧ ¬Visita y u

theorem llegada {y u k : Nat} (e : T u=2^k*y) : iterar (k+1) u=y := by
  rw [abrir,e,dobles]

theorem interior {y u k d : Nat} (h : T u=2^k*y) (l : d≤k)
    (o : iterar d u % 2=1) : d=0 := by
  cases d with
  | zero => rfl
  | succ d =>
    obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le l
    rw [abrir,h,e,show d+1+i=d+(i+1) by omega,Nat.pow_add,Nat.mul_assoc,dobles,
        Nat.pow_succ',Nat.mul_assoc] at o
    omega

theorem reloj {y u : Nat} (h : Previa y u) : ∃ k, T u=2^k*y := by
  obtain ⟨o,k,e⟩ := h
  rw [Nat.pow_succ',Nat.mul_assoc] at e
  exact ⟨k,paso _ (Or.inr ⟨o,e⟩)⟩

theorem ordenadas {y u v k l i j : Nat} (hu : T u=2^k*y) (hv : T v=2^l*y)
    (o : u%2=1) (a : iterar i y=u) (b : iterar j y=v) (c : k≤l) : u=v := by
  have p : iterar (i+(k+1)) y=y := by rw [sumar,a,llegada hu]
  have q : iterar (j+(l+1)) y=y := by rw [sumar,b,llegada hv]
  have e : iterar (l-k) v=u := by
    have f : iterar (j+(l+1)+i) y=u := by rw [sumar,q,a]
    rw [show j+(l+1)+i=i+(k+1)+j+(l-k) by omega,sumar,sumar,p,b] at f
    exact f
  have z := interior (d:=l-k) hv (by omega) (by rw [e,o])
  rw [z,iterar] at e
  exact e.symm

theorem unica {y u v : Nat} (hu : Previa y u) (hv : Previa y v)
    (a : Visita y u) (b : Visita y v) : u=v := by
  obtain ⟨k,hk⟩ := reloj hu
  obtain ⟨l,hl⟩ := reloj hv
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  rcases Nat.le_total k l with c|c
  · exact ordenadas hk hl hu.1 hi hj c
  · exact (ordenadas hl hk hv.1 hj hi c).symm

theorem altas {y : Nat} (p : Apta y) (n : Nat) :
    ∃ u, n<u ∧ Apta u ∧ Previa y u := by
  induction n with
  | zero =>
    obtain ⟨u,_,h,_⟩ := dos p
    exact ⟨u,h.2.1.1,h.2.1,h.1⟩
  | succ n ih =>
    obtain ⟨u,b,⟨a,c,d⟩,h⟩ := ih
    exact ⟨_,by show n+1<4*(4*(4*u+1)+1)+1; omega,
      ⟨by omega,by omega,by omega⟩,crece (crece (crece h))⟩

theorem ilimitadas {y : Nat} (p : Apta y) (n : Nat) : ∃ u, n<u ∧ Entrada y u := by
  by_cases e : ∃ v, Previa y v ∧ Visita y v
  · obtain ⟨v,h,g⟩ := e
    obtain ⟨u,b,a,q⟩ := altas p (n+v)
    exact ⟨u,by omega,a,q,fun t => by have := unica h q g t; omega⟩
  obtain ⟨u,b,a,q⟩ := altas p n
  exact ⟨u,b,a,q,fun t => e ⟨u,q,t⟩⟩

theorem despues {y x u v i j : Nat} (hu : Entrada y u) (hv : Entrada y v)
    (a : iterar i x=u) (b : iterar j x=v) (c : i≤j) : u=v := by
  obtain ⟨k,hk⟩ := reloj hu.2.1
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le c
  rw [sumar,a] at b
  by_cases l : d≤k
  · have h := interior hk l (by rw [b]; exact hv.1.2.1)
    rw [h,iterar] at b
    exact b
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show k+1≤d by omega)
  rw [hm,sumar,llegada hk] at b
  exact (hv.2.2 ⟨m,b⟩).elim

theorem disjuntas {y x u v : Nat} (hu : Entrada y u) (hv : Entrada y v)
    (a : Visita x u) (b : Visita x v) : u=v := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  rcases Nat.le_total i j with c|c
  · exact despues hu hv hi hj c
  · exact (despues hv hu hj hi c).symm

#print axioms unica
#print axioms ilimitadas
#print axioms disjuntas
end IndiceOnce.Conos
