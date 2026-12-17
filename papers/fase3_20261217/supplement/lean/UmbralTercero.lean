/- Cota uniforme y casos que se conservan al plazo 24. -/
import ConstanteDos
namespace UmbralTercero
open Salidas RachaDerecha DosTrasRacha CuatroPares ConstanteDos ArbolSalida

def raiz (s q : Nat) : Nodo :=
    ⟨6*q*3^s*81,6*q*3^s*21+2*2^s,2^s,0⟩

def primero : Nodo := ⟨31850496,8388608,531441,584177⟩
def segundo : Nodo := ⟨95551488,24903680,1594323,1677011⟩
def tercero : Nodo := ⟨1146617856,299368448,19131876,20648420⟩

def borde (s q : Nat) : List (Nat × Nodo) :=
    if s=0 then [(16,if q=1 then primero else segundo)]
    else if s=2 ∧ q=1 then [(18,tercero)] else []

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

theorem tabla : ∀ s ∈ List.range 14, ∀ q ∈ [1,3],
    buscar 1 0 0 (s+16) (raiz s q)=borde s q ∧
    (s=0 ∨ (s=2 ∧ q=1) ∨ buscar 1 0 0 20 (raiz s q)=[]) := by decide +kernel

theorem cambio {k s v q n A : Nat} (h : 81*k+21=2^s*v)
    (p : iterar n A=6*(q*(3^s*v))+2) : Vale k (iterar n A) (raiz s q) := by
  unfold Vale raiz
  dsimp
  rw [p,Nat.mul_add (2^s),Nat.mul_comm (2^s) 2,← Nat.add_assoc,Nat.mul_assoc _ 81 k,
    ← Nat.mul_add,h,Nat.mul_left_comm _ (2^s)]
  simp only [Nat.mul_assoc]

theorem buscar {k s v q n A : Nat} (g : 0<k) (a : Sitio k A) (h : 81*k+21=2^s*v)
    (p : iterar n A=6*(q*(3^s*v))+2) (D : Nat) (l : n≤D) :
    ∃ r, (n,r) ∈ ArbolSalida.buscar 1 0 0 D (raiz s q) ∧ Vale k A r := by
  have b : Sitio (1*k+0) A := by simpa using a
  simpa only [Nat.zero_add] using cubre (by omega) b D 0 n (raiz s q)
    (by exact Nat.pow_pos (by decide)) l (cambio h p)

theorem cotas {k s F j A : Nat} (g : 0<k) (e : Rama k s F) (p : Nueva k A s j) :
    2*s+7≤j ∧ s+20≤j ∧ (j≤24 → (s=0 ∧ (F%8=5 ∨ F%8=7)) ∨ (s=2 ∧ F%8=5)) ∧
    (j=s+20 → (s=0 ∧ F%8=5 ∧ Vale k A primero) ∨
       (s=0 ∧ F%8=7 ∧ Vale k A segundo) ∨ (s=2 ∧ F%8=5 ∧ Vale k A tercero)) := by
  obtain ⟨q,n,c,rfl,z⟩ := cuatro e p
  obtain ⟨v,h,_,rfl⟩ := e
  unfold Caso at c
  obtain ⟨d,l,b⟩ := dividir g p.1 h (by omega) z
  have t := lineal b
  refine ⟨by omega,?_⟩
  by_cases r : s≤13
  case neg => exact ⟨by omega,fun _ => by omega,fun _ => by omega⟩
  have a := tabla s (List.mem_range.mpr (by omega)) q (by simp; omega)
  have control : n≤20 → (s=0 ∧ (3^s*v%8=5 ∨ 3^s*v%8=7)) ∨ (s=2 ∧ 3^s*v%8=5) := by
    intro w
    rcases a.2 with x|x|x
    · omega
    · omega
    obtain ⟨r,m,_⟩ := buscar g p.1 h z 20 w
    rw [x] at m
    contradiction
  by_cases u : n≤s+16
  case neg => exact ⟨by omega,fun _ => control (by omega),fun _ => by omega⟩
  obtain ⟨r,m,y⟩ := buscar g p.1 h z (s+16) u
  rw [a.1] at m
  unfold borde at m
  split at m
  · next x =>
      rw [List.mem_singleton,Prod.mk.injEq] at m
      rcases c with ⟨w,rfl⟩|⟨w,rfl⟩
      · exact ⟨by omega,fun _ => control (by omega),fun _ => Or.inl ⟨x,w,by rw [m.2] at y; exact y⟩⟩
      exact ⟨by omega,fun _ => control (by omega),fun _ => Or.inr (Or.inl ⟨x,w,by rw [m.2] at y; exact y⟩)⟩
  split at m
  · next x =>
      rw [List.mem_singleton,Prod.mk.injEq] at m
      exact ⟨by omega,fun _ => control (by omega),fun _ => Or.inr (Or.inr ⟨x.1,by omega,by rw [m.2] at y; exact y⟩)⟩
  contradiction

#print axioms tabla
#print axioms cotas
end UmbralTercero
