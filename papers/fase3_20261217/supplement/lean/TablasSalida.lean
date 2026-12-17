/- Las búsquedas negativas se deciden en el núcleo de Lean, sobre
   parámetros pequeños. El índice k y la longitud s quedan libres. -/
import ArbolSalida
namespace TablasSalida
open Salidas RachaDerecha MoldeFino BaseSalida ArbolSalida

def bajo (w m : Nat) : Nodo := ⟨81*3^w,51*3^w-m,1,0⟩
def alto (w m : Nat) : Nodo := ⟨162*3^w,42*3^w-m,1,0⟩
def corto : Nodo := ⟨331776,204800,2187,2219⟩
def largo : Nodo := ⟨10616832,2686976,177147,189179⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

theorem tabla : ∀ w ∈ List.range 9, ∀ m ∈ List.range (2^w+1), Breve w m →
    (w≤1 ∨ (w=2 ∧ m=4) ∨ buscar 2 1 0 22 (bajo w m)=[]) ∧
    (w≤1 ∨ buscar 1 0 0 21 (alto w m)=[]) := by decide +kernel

theorem bordes :
    buscar 2 1 0 19 (bajo 2 4)=[] ∧ buscar 2 1 0 14 (bajo 1 2)=[] ∧
    buscar 1 0 0 17 (alto 1 2)=[] ∧
    buscar 2 1 0 12 (bajo 0 1)=[(12,corto)] ∧
    buscar 1 0 0 16 (alto 0 1)=[(16,largo)] := by decide +kernel

def Datos (k A d w m B : Nat) := 0<k ∧ Sitio k A ∧ Fino w m ∧
    iterar d A+m=3^w*B ∧ 2^d*3^w<2*3^d

theorem inferior {t A d w m : Nat} (h : Datos (2*t+1) A d w m (81*t+51)) :
    ∀ D, d≤D → ∃ q, (d,q) ∈ buscar 2 1 0 D (bajo w m) ∧ Vale t A q := by
  obtain ⟨g,a,f,e,_⟩ := h
  rw [Nat.mul_add,Nat.mul_left_comm (3^w),← Nat.mul_assoc 81,Nat.mul_comm (3^w) 51] at e
  have z := producto f
  have b : Vale t (iterar d A) (bajo w m) := by
    unfold Vale bajo; dsimp; omega
  intro D u
  simpa only [Nat.zero_add] using cubre g a D 0 d (bajo w m) (by exact Nat.zero_lt_one) u b

theorem superior {k A d w m : Nat} (h : Datos k A d w m (162*k+42)) :
    ∀ D, d≤D → ∃ q, (d,q) ∈ buscar 1 0 0 D (alto w m) ∧ Vale k A q := by
  obtain ⟨g,a,f,e,_⟩ := h
  rw [Nat.mul_add,Nat.mul_left_comm (3^w),← Nat.mul_assoc 162,Nat.mul_comm (3^w) 42] at e
  have z := producto f
  have b : Vale k (iterar d A) (alto w m) := by
    unfold Vale alto; dsimp; omega
  intro D u
  have x : Sitio (1*k+0) A := by simpa using a
  simpa only [Nat.zero_add] using cubre (by omega) x D 0 d (alto w m) (by exact Nat.zero_lt_one) u b

theorem bajos {t A d w m : Nat} (h : Datos (2*t+1) A d w m (81*t+51)) (l : d≤22) :
    (w=0 ∧ m=1 ∧ (12<d ∨ (d=12 ∧ Vale t A corto))) ∨
    (w=1 ∧ m=2 ∧ 15≤d) ∨ (w=2 ∧ m=4 ∧ 20≤d) := by
  have f := h.2.2.1
  have e := (tabla w (List.mem_range.mpr (Nat.lt_succ_of_le (ocho h.2.2.2.2 l))) m
    (List.mem_range.mpr (Nat.lt_succ_of_le f.2.1)) f.2.2.1).1
  rcases e with u|⟨rfl,rfl⟩|z
  · have b := f.2.2.1
    unfold Breve at b
    rcases (show (w=0 ∧ m=1) ∨ (w=1 ∧ m=2) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine Or.inl ⟨rfl,rfl,?_⟩
      by_cases g : 12<d
      · exact Or.inl g
      obtain ⟨q,p,y⟩ := inferior h 12 (by omega)
      rw [bordes.2.2.2.1,List.mem_singleton,Prod.mk.injEq] at p
      exact Or.inr ⟨p.1,p.2 ▸ y⟩
    refine Or.inr (Or.inl ⟨rfl,rfl,Nat.le_of_not_lt fun u => ?_⟩)
    obtain ⟨q,p,_⟩ := inferior h 14 (by omega)
    rw [bordes.2.1] at p
    contradiction
  · refine Or.inr (Or.inr ⟨rfl,rfl,Nat.le_of_not_lt fun u => ?_⟩)
    obtain ⟨q,p,_⟩ := inferior h 19 (by omega)
    rw [bordes.1] at p
    contradiction
  obtain ⟨q,p,_⟩ := inferior h 22 l
  rw [z] at p
  contradiction

theorem altos {k A d w m : Nat} (h : Datos k A d w m (162*k+42)) (l : d≤21) :
    (w=0 ∧ m=1 ∧ (16<d ∨ (d=16 ∧ Vale k A largo))) ∨ (w=1 ∧ m=2 ∧ 18≤d) := by
  have f := h.2.2.1
  have e := (tabla w (List.mem_range.mpr (by have := ocho h.2.2.2.2 (by omega); omega)) m
    (List.mem_range.mpr (Nat.lt_succ_of_le f.2.1)) f.2.2.1).2
  rcases e with u|z
  · have b := f.2.2.1
    unfold Breve at b
    rcases (show (w=0 ∧ m=1) ∨ (w=1 ∧ m=2) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine Or.inl ⟨rfl,rfl,?_⟩
      by_cases g : 16<d
      · exact Or.inl g
      obtain ⟨q,p,y⟩ := superior h 16 (by omega)
      rw [bordes.2.2.2.2,List.mem_singleton,Prod.mk.injEq] at p
      exact Or.inr ⟨p.1,p.2 ▸ y⟩
    refine Or.inr ⟨rfl,rfl,Nat.le_of_not_lt fun u => ?_⟩
    obtain ⟨q,p,_⟩ := superior h 17 (by omega)
    rw [bordes.2.2.1] at p
    contradiction
  obtain ⟨q,p,_⟩ := superior h 21 l
  rw [z] at p
  contradiction

#print axioms tabla
#print axioms bordes
#print axioms bajos
#print axioms altos
end TablasSalida
