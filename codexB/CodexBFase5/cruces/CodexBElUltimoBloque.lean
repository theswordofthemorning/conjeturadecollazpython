import CodexBUnaClasePorRepeticion

/- Codex B · R250. Al prolongar otra copia, una sola de
   las A ramas continúa. Todas las otras tienen exactamente
   n copias y conservan la libertad de destino. -/
namespace CodexBElUltimoBloque
open Salidas (iterar)
open CodexBResiduoDeCualquierBloque (Vuelta A Copias mayor lee_todas)
open CodexBUnaClasePorRepeticion (construye parametro)
open CodexBCualquierProgresion (alcanza)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {w d n x y M u : ℕ}
set_option maxHeartbeats 1550000

def Exactas (w d x n : ℕ) := Copias w d x n ∧ ¬Copias w d x (n+1)

theorem abre (p : Vuelta w d) (q : x%9=w%9) (o : Nat.Coprime 2 M) (n : ℕ) :
    ∃ i<A w d^(n+1), ∀ c, Copias w d (x+9*M*(i+A w d^n*c)) n ∧
      (Copias w d (x+9*M*(i+A w d^n*c)) (n+1) ↔ A w d∣c) := by
  obtain ⟨i,l,h⟩ := construye p q o (n+1)
  have a : (x+9*M*i)%9=w%9 := by rw [mul_assoc,Nat.add_mul_mod_self_left,q]
  have b : Copias w d (x+9*M*i) n := (lee_todas p a _).mpr
    (dvd_trans (pow_dvd_pow _ (Nat.le_succ n)) ((lee_todas p a _).mp h))
  have t : 0<A w d := Nat.zero_lt_of_lt (mayor p)
  refine ⟨i,l,fun c=>⟨(parametro p q o b _).mpr (Eq.symm (Nat.add_mul_mod_self_left ..)),?_⟩⟩
  rw [parametro p q o h,Nat.modEq_iff_dvd' (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,pow_succ,Nat.mul_dvd_mul_iff_left (pow_pos t n)]

theorem progresion (p : Vuelta w d) (q : x%9=w%9) (o : Nat.Coprime 2 M) (n : ℕ) :
    ∃ j, ∀ k, Exactas w d (x+9*M*(j+A w d^(n+1)*k)) n := by
  obtain ⟨i,_,f⟩ := abre p q o n
  refine ⟨i+A w d^n,fun k=>?_⟩
  have t := f (1+A w d*k)
  have h : ¬A w d∣1+A w d*k := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mayor p)]
    decide
  rw [show i+A w d^n+A w d^(n+1)*k = i+A w d^n*(1+A w d*k) by ring]
  exact ⟨t.1,fun a=>h (t.2.mp a)⟩

theorem todos_los_destinos (p : Vuelta w d) (q : x%9=w%9) (o : Nat.Coprime 2 M)
    (m : 0<M) (e : u%3≠0) (n R N : ℕ) :
    ∃ i j, R < i ∧ N<j ∧ Exactas w d (x+9*M*i) n ∧ iterar j (x+9*M*i)=u := by
  obtain ⟨i,f⟩ := progresion p q o n
  have t : 0<A w d := Nat.zero_lt_of_lt (mayor p)
  obtain ⟨k,j,a,b,g⟩ := alcanza (show 0<9*M*A w d^(n+1) by positivity) e (x+9*M*i) R N
  have z := Nat.le_mul_of_pos_left k (pow_pos t (n+1))
  refine ⟨i+A w d^(n+1)*k,j,by omega,b,f k,?_⟩
  rw [mul_add,←add_assoc,←mul_assoc]
  exact g

theorem termina_en_uno (p : Vuelta w d) (n R N : ℕ) :
    ∃ x j, R<x ∧ N<j ∧ x%9=w%9 ∧ Exactas w d x n ∧ iterar j x=1 := by
  obtain ⟨i,j,t,v,h,e⟩ := todos_los_destinos p (x:=w) rfl (M:=1) (by decide)
    (by decide) (u:=1) (by decide) n R N
  exact ⟨_,j,by omega,v,by rw [mul_one,Nat.add_mul_mod_self_left],h,e⟩

end CodexBElUltimoBloque
#print axioms CodexBElUltimoBloque.abre
#print axioms CodexBElUltimoBloque.progresion
#print axioms CodexBElUltimoBloque.todos_los_destinos
#print axioms CodexBElUltimoBloque.termina_en_uno

