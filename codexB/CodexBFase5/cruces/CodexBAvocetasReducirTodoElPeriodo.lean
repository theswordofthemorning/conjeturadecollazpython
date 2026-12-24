import CodexBAvocetasUnTritoMenosDePeriodo

/- Codex B · R834 · Avocetas. Un factor binario se retira por duplicación. El resto de la escala puede elegirse de antemano para quitar todos los factores ternarios a la vez. -/
namespace CodexBAvocetasReducirTodoElPeriodo
open Salidas (iterar T)
open Reinicios (peso)
open CodexBAvocetasColumnas (Respeta Invariantes Distingue)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasEliminacion (Tabla lee)
open CodexBAvocetasCuatroPorImpar (ceros)
open CodexBLasCuatroEscalasDelPuente (variable_grande)
open CodexBLosDosExtremosDeLaDireccion (resto coinciden)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

open CodexBAvocetasUnSaltoQueVuelveAlIntervalo
variable {r k w b c Z N M P i j : ℕ} {f : Fila}

open CodexBAvocetasElMargenDelSalto
open CodexBAvocetasUnTritoMenosDePeriodo (Periodica quita)
variable {W H A B d h : ℕ}

open CodexBAvocetasCuatroPorImpar (unidad)

theorem doble (a : Respeta f) (h i : ℕ) : f (2^h*i)=f i :=
  a ((CodexBIdentidad.shortcut ..).mpr ⟨h,0,by rw [(ceros h i).1,iterar]⟩)

theorem escala (e : Dentro r N i) (h : ℕ) : Dentro r (2^h*N) (2^h*i) := by
  rw [Dentro,mul_assoc,mul_assoc]
  exact ⟨Nat.mul_le_mul_left _ e.1,Nat.mul_lt_mul_of_pos_left e.2 (by positivity)⟩

theorem cancela (a : Respeta f) (z : Periodica f r (2^h*N) (2^h*M)) :
    Periodica f r N M := by
  intro i j u v l m e
  rw [←doble a h i,←doble a h j]
  exact z _ _ (escala u _) (escala v _) (unidad l _) (unidad m _) (e.mul_left' _)

theorem reduce (a : Respeta f) (l : Cerca r k w) (p : 0<P) (u : Nat.Coprime 2 P)
    (z : h+(k+2)+P≤H)
    (g : Periodica f r (3^W*2^H) (3^W*(2^h*P))) :
    Periodica f r (3^W*2^(H-h)) P := by
  let Z := 3^W*2^(H-h-(k+2))
  have c : 3^W*P≤Z := Nat.mul_le_mul_left _ ((Nat.lt_two_pow_self (n:=P)).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega)))
  have v : 3^W*2^(H-h)=talla k Z := by
    rw [show H-h=H-h-(k+2)+(k+2) by omega,talla]
    unfold Z
    ring
  have e : Periodica f r (3^W*2^(H-h)) (3^W*P) := by
    apply cancela (h:=h) a
    rwa [mul_left_comm (2^h) (3^W),←pow_add,Nat.add_sub_of_le (by omega : h≤H),
      mul_left_comm (2^h) (3^W)]
  rw [v] at e ⊢
  exact quita a l p u c e

end CodexBAvocetasReducirTodoElPeriodo
#print axioms CodexBAvocetasReducirTodoElPeriodo.doble
#print axioms CodexBAvocetasReducirTodoElPeriodo.escala
#print axioms CodexBAvocetasReducirTodoElPeriodo.cancela
#print axioms CodexBAvocetasReducirTodoElPeriodo.reduce
