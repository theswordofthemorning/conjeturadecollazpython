import CodexBCuentaDeVueltas

/- Codex B · El mismo entero positivo mide las repeticiones
   a izquierda y derecha de una lista cerrada de etiquetas.
   Se repiten etiquetas, nunca un valor de la trayectoria. -/
namespace CodexBListaRepetida
open CodexBArranque CodexBFichaCorta CodexBUnionCorta
open CodexBIndiceDeVuelta CodexBCuentaDeVueltas
attribute [local irreducible] QuinceMenos.pendientes
variable {r u v x y t k i j : ℕ} {f : Ficha}

def va (f : Ficha) (r t z : ℕ) := f.relacion (P r t) (P r z)
def viene (f : Ficha) (r t z : ℕ) := va f r z t
def indice (f : Ficha) (u v : ℕ) := L (2^f.bits) (3^f.tritos) u v

theorem datos (p : Cadena r r f) (q : Exacta r r f u v) : Datos (2^f.bits) (3^f.tritos) u v := by
  have a : 1<2^f.bits :=
    lt_of_lt_of_le (by decide : 1<2^1) (Nat.pow_le_pow_right (by decide) p.binario)
  refine ⟨a,p.sube,Nat.Coprime.pow _ _ (by decide),q.1,q.2.1,?_⟩
  have b := p.termino (cero q)
  have c := Nat.mul_le_mul_right r p.sube.le
  rw [P,P,mul_add,mul_add,mul_left_comm (3^_) 589824,mul_left_comm (2^_) 589824] at b
  omega

theorem cambios (p : Cadena r r f) (q : Exacta r r f u v) :
    Cambio (va f r) (indice f u v) (2^f.bits) (3^f.tritos) ∧
    Cambio (viene f r) (indice f u v) (3^f.tritos) (2^f.bits) := by
  have h := datos p q
  have ley {a b : ℕ} (m : va f r a b) :
      2^f.bits*indice f u v b=3^f.tritos*indice f u v a := by
    obtain ⟨n,rfl,rfl⟩ := (q.2.2 _ _).mp m
    exact reduce h n
  constructor
  · refine ⟨h.dos,h.cop,positivo h,fun e=>inyectivo h e,?_,fun e=>ley e⟩
    intro x
    rw [indice,derecha h]
    constructor
    · rintro ⟨z,m⟩
      obtain ⟨n,e,_⟩ := (q.2.2 _ _).mp m
      rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt q.1]
    intro e
    have a := fila q (x/2^f.bits)
    rw [←e,Nat.mod_add_div] at a
    exact ⟨_,a⟩
  refine ⟨h.dos.trans h.sube,h.cop.symm,positivo h,fun e=>inyectivo h e,?_,fun e=>(ley e).symm⟩
  intro x
  rw [indice,izquierda h]
  constructor
  · rintro ⟨z,m⟩
    obtain ⟨n,_,e⟩ := (q.2.2 _ _).mp m
    rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt q.2.1]
  intro e
  have a := fila q (x/3^f.tritos)
  rw [←e,Nat.mod_add_div] at a
  exact ⟨_,a⟩

theorem dos_lados (p : Cadena r r f) (q : Exacta r r f u v) (t i j : ℕ) :
    ((∃ y, Veces (va f r) i t y) ∧ (∃ z, Veces (viene f r) j t z)) ↔
      2^(f.bits*i)*3^(f.tritos*j)∣indice f u v t := by
  obtain ⟨a,b⟩ := cambios p q
  rw [existe a,existe b,pow_mul,pow_mul]
  exact ⟨fun h=>(a.cop.pow i j).mul_dvd_of_dvd_of_dvd h.1 h.2,
    fun h=>⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩⟩

theorem no_infinita (p : Cadena r r f) (q : Exacta r r f u v) (t : ℕ) :
    ∃ N, ∀ k≥N, (¬∃ y, Veces (va f r) k t y) ∧ (¬∃ z, Veces (viene f r) k t z) := by
  obtain ⟨a,b⟩ := cambios p q
  exact ⟨indice f u v t,fun _ h=>
    ⟨fun ⟨_,w⟩=>h.not_gt (finito a w),fun ⟨_,w⟩=>h.not_gt (finito b w)⟩⟩

theorem representantes (p : Cadena r r f) (q : Exacta r r f u v)
    (k x y : ℕ) :
    Veces (va f r) k x y ↔
      2^(f.bits*k)*indice f u v y=3^(f.tritos*k)*indice f u v x := by
  rw [pow_mul,pow_mul]
  exact CodexBCuentaDeVueltas.exacta (cambios p q).1 _ _ _

end CodexBListaRepetida
#print axioms CodexBListaRepetida.datos
#print axioms CodexBListaRepetida.cambios
#print axioms CodexBListaRepetida.dos_lados
#print axioms CodexBListaRepetida.no_infinita
#print axioms CodexBListaRepetida.representantes
