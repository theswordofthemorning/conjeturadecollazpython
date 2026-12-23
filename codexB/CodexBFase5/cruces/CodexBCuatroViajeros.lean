import CodexBQuinceOrigenes
import CodexBLongitudDelVector

/- Codex B · Antes de los dos últimos pasos, las dos entradas
   posibles a la V se reducen a las bandas de 80 y 26. -/
namespace CodexBCuatroViajeros
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBQuinceOrigenes (reduce tablero)
open RelojPar (banda)
attribute [local irreducible] T iterar peso
variable {d n z h m b v x y c i j k : ℕ}
set_option maxHeartbeats 3200000

def Cuatro (x m y j : ℕ) :=
  (2*y+1=x ∧ j=m+1) ∨
  (3*(y+1)=2*x ∧ j=m+3) ∨
  (4*(y+1)=3*(x+1) ∧ j=m) ∨
  (y+1=x ∧ j=m+2)
def origen (b v : ℕ) := 15+16*(3^b*v)
def cima (d b v : ℕ) := 3^d-1+3^(d+b)*v

theorem resuelve (p : d=3 ∨ d=4) (q : y<origen b v)
    (a : banda h (cima d b v) (iterar n y)) (l : peso n y≤d+b+h) :
    d=3 ∧ Cuatro (origen b v) (k+4) y (n+k+2) := by
  obtain ⟨z,c,t,g,r,u⟩ := reduce p q a l
  rw [show d+b+h=d+h+b by omega,pow_add,mul_assoc] at r
  unfold origen at q ⊢
  rcases tablero t p u with ⟨w,rfl,rfl⟩|⟨rfl,rfl,e⟩
  · rw [w,show peso 4 15=4 by decide +kernel] at r
    omega
  refine ⟨rfl,?_⟩
  unfold Cuatro
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show peso 3 7=3 by decide +kernel] at r
    omega
  · rw [show peso 5 9=4 by decide +kernel] at r
    omega
  · rw [show peso 2 11=2 by decide +kernel] at r
    omega
  rw [show peso 4 14=3 by decide +kernel] at r
  omega

theorem mayor (p : d=3 ∨ d=4) : origen b v<cima d b v := by
  unfold origen cima
  rw [pow_add,mul_assoc]
  rcases p with rfl|rfl <;> omega

theorem cima_de_x (e : x=origen b v) : iterar 4 x=cima 4 b v := by
  rw [e,origen,cima,pow_add,mul_assoc]
  exact (Reinicios.alzar 4 15 (3^b*v)).1.trans (by
    rw [show iterar 4 15=80 by decide +kernel,show peso 4 15=4 by decide +kernel];omega)

theorem cima_de_z (e : x=origen b v) : iterar 3 (x/2)=cima 3 b v := by
  have g : x/2=7+2^3*(3^b*v) := by unfold origen at e;omega
  rw [g,cima,pow_add,mul_assoc]
  exact (Reinicios.alzar 3 7 (3^b*v)).1.trans (by
    rw [show iterar 3 7=26 by decide +kernel,show peso 3 7=3 by decide +kernel];omega)

theorem quita (p : d=3 ∨ d=4) (q : y<origen b v)
    (u : 2^k∣cima d b v+1) (f : iterar j y = iterar k (cima d b v))
    (l : peso j y≤k+d+b) : d=3 ∧ Cuatro (origen b v) (k+4) y (j+2) := by
  obtain ⟨a,e⟩ := u
  have t := ImparesSocio.mas_largo e (q.trans (mayor p)) f
  obtain ⟨n,g⟩ := Nat.exists_eq_add_of_le t.le
  rw [add_comm] at g
  rw [g,sumar] at f
  rw [g,Cota.sumaPeso] at l
  have r := RelojPar.estrecha e f
  rw [g]
  exact resuelve p q r (by omega)

theorem divisible (h : 2^(i+k)∣x+1) : 2^k∣iterar i x+1 := by
  obtain ⟨a,e⟩ := h
  rw [pow_add,mul_assoc] at e
  exact ⟨3^i*a,by rw [ImparesSocio.racha e,mul_left_comm]⟩

theorem frente (e : x=origen b v) (u : 2^(k+4)∣x+1) (q : y<x)
    (f : iterar j y = iterar (k+4) x) : k+4+b<peso j y := by
  by_contra! l
  rw [add_comm k 4] at f u
  rw [sumar,cima_de_x e] at f
  have d := divisible u
  rw [cima_de_x e] at d
  have := (quita (Or.inr rfl) (q.trans_eq e) d f l).1
  omega

theorem lado (e : x=origen b v) (u : 2^(k+4)∣x+1) (q : y<x)
    (f : iterar j y = iterar (k+3) (x/2)) (l : peso j y≤k+3+b) :
    Cuatro x (k+4) y (j+2) := by
  have a := CodexBLongitudDelVector.mitad u (by omega)
  rw [show k+4-1=3+k by omega] at a
  rw [add_comm k 3,sumar,cima_de_z e] at f
  have d := divisible a
  rw [cima_de_z e] at d
  have h := (quita (Or.inl rfl) (q.trans_eq e) d f l).2
  rwa [←e] at h

end CodexBCuatroViajeros
#print axioms CodexBCuatroViajeros.resuelve
#print axioms CodexBCuatroViajeros.quita
#print axioms CodexBCuatroViajeros.frente
#print axioms CodexBCuatroViajeros.lado
