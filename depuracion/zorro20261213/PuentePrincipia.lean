/- Traslado de la fila de vecinos a una propiedad invariante por T.
   Antecedente de los cuatro pasos: GapTwoEvenObligation, proyecto Principia. -/
import VecinasLazo
namespace PuentePrincipia
open Salidas Copa BandaLazo

def Invariante (P : Nat → Prop) := ∀ n, P n ↔ P (T n)
def Constante (P : Nat → Prop) := ∀ n, 0<n → (P n ↔ P 1)
def Fila (P : Nat → Prop) := ∀ u, u%9=7 → (P u ↔ P (9*u+1))
def Bandas (P : Nat → Prop) :=
  ∀ N, ∃ Y, N≤Y ∧ ∀ t, Y≤24*t+19 → 24*t+19≤384*Y → (P (9*t+7) ↔ P (81*t+64))

theorem cuatro (u : Nat) :
    iterar 4 (16*u)=u ∧ iterar 4 (16*u+1)=9*u+1 := by
  refine ⟨dobles 4 u,?_⟩
  rw [show 16*u+1=1+2^4*u by omega,TresUnos.trasladar]
  change 1+9*u=_
  omega

theorem origenes (t : Nat) :
    iterar 4 (16*(9*t+7))=iterar 5 (4*(24*t+19)-2) ∧
    iterar 4 (16*(9*t+7)+1)=iterar 5 (4*(24*t+19)-1) := by
  have h := VecinasLazo.cinco (q:=24*t+19) (by omega) (by omega)
  rw [(cuatro _).1,(cuatro _).2,h.2.2.1,h.2.2.2.1]
  omega

variable {P : Nat → Prop} {x y Y a : Nat}

theorem avanzaP (h : Invariante P) (k n : Nat) : P n ↔ P (iterar k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact (h n).trans (ih _)

theorem junta (h : Invariante P) (e : Junta x y) : P x ↔ P y := by
  obtain ⟨i,j,z⟩ := e
  rw [avanzaP h i x,avanzaP h j y,z]

theorem banda (h : Invariante P) (p : 0<a) (c : 517*a≤768*Y)
    (g : ¬(P (2*a-1) ↔ P 1)) :
    ∃ t, Y≤24*t+19 ∧ 24*t+19≤384*Y ∧ ¬(P (9*t+7) ↔ P (81*t+64)) := by
  let C := fun n => P (2*n-1)
  have hc : PasosLazo.Respeta C (2304*Y) :=
    fun {i j} z => junta (P:=P) (x:=2*i-1) (y:=2*j-1) h (PersistenciaTecho.reunion z)
  obtain ⟨q,r,l,u,f⟩ := Bajar.frontera sube Bajar.baja hc (Nat.le_refl _) p c g
  let t := q/24
  have eq : q=24*t+19 := by unfold t; omega
  refine ⟨t,by omega,by omega,fun e => f ?_⟩
  have w := VecinasLazo.cinco (q:=q) (by omega) (by omega)
  have j := junta h (VecinasLazo.previa (q:=q) (by omega))
  unfold Iguales C
  rw [← j,show 2*(2*q)-1=4*q-1 by omega,avanzaP h 5 (4*q-2),avanzaP h 5 (4*q-1),
      w.2.2.1,w.2.2.2.1,show (3*q-1)/8=9*t+7 by omega,show 9*(9*t+7)+1=81*t+64 by omega]
  exact e

theorem global (h : Invariante P) (z : Bandas P) : Constante P := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n%2=0
    · exact (h n).trans (ih _ (by simp only [T,if_pos e]; omega) (by simp only [T,if_pos e]; omega))
    let a := (n+1)/2
    obtain ⟨Y,l,s⟩ := z a
    have p : 0<a := by unfold a; omega
    have eq : 2*a-1=n := by unfold a; omega
    apply Classical.byContradiction
    intro f
    obtain ⟨t,j,k,b⟩ := banda h p (Y:=Y) (by omega) (by rwa [eq])
    exact b (s t j k)

theorem criterios (h : Invariante P) :
    (Constante P ↔ Fila P) ∧ (Constante P ↔ Bandas P) := by
  have a : Constante P → Fila P := fun f u hu =>
    (f u (by omega)).trans (f (9*u+1) (by omega)).symm
  have b : Fila P → Bandas P := by
    intro f N
    refine ⟨N,Nat.le_refl _,fun t _ _ => ?_⟩
    rw [show 81*t+64=9*(9*t+7)+1 by omega]
    exact f _ (by omega)
  exact ⟨⟨a,fun f => global h (b f)⟩,⟨fun f => b (a f),global h⟩⟩

def Acotada (x : Nat) := ∃ M, ∀ i, iterar i x≤M

theorem acotada : Invariante Acotada := by
  intro x
  constructor
  · rintro ⟨M,p⟩
    exact ⟨M,fun i => p (i+1)⟩
  · rintro ⟨M,p⟩
    refine ⟨M+x,?_⟩
    intro i
    cases i with
    | zero => simp [iterar]
    | succ i => rw [iterar]; exact Nat.le_trans (p i) (by omega)

theorem uno : Acotada 1 := by
  have r : ∀ i, iterar i 1≤2 ∧ iterar i 2≤2 := by
    intro i
    induction i with
    | zero => decide
    | succ i ih => exact ⟨ih.2,ih.1⟩
  exact ⟨2,fun i => (r i).1⟩

theorem acotacion : (∀ n, 0<n → Acotada n) ↔ Fila Acotada := by
  rw [← (criterios acotada).1]
  exact ⟨fun h n p => iff_of_true (h n p) uno,fun h n p => (h n p).mpr uno⟩

theorem llegada : UnaClase.Todas ↔ Fila Llega := by
  rw [← (criterios (P:=Llega) (fun n => (Copa.un_paso n).symm)).1]
  have u : Llega 1 := ⟨0,rfl⟩
  exact ⟨fun h n p => iff_of_true (h n p) u,fun h n p => (h n p).mpr u⟩

#print axioms origenes
#print axioms banda
#print axioms criterios
#print axioms acotacion
#print axioms llegada
end PuentePrincipia
