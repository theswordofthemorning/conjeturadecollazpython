/- La hoja se evalúa mediante una división exacta. La paridad en
   cada arista se deduce de la ecuación de la hoja. -/
import MetasSalida
namespace ConsultaSalida
open Salidas RachaDerecha DosTrasRacha ArbolSalida TablasSalida MetasSalida

theorem volver {t x : Nat} {p : Nodo} (o : p.g%2=1)
    (b : Vale t x (par p) ∨ Vale t x (impar p)) : Vale t (T x) p := by
  have m : p.g*x%2=x%2 := by rw [Nat.mul_mod,o,Nat.one_mul,Nat.mod_mod]
  unfold Vale par impar at b
  dsimp at b
  simp only [Nat.mul_assoc] at b
  unfold Vale
  rcases b with b|b
  · have z : 2*T x=x := by unfold T; split <;> omega
    have u : 2*(p.g*T x)=p.g*x := by rw [Nat.mul_left_comm,z]
    omega
  have z : 2*T x=3*x+1 := by unfold T; split <;> omega
  have u : 2*(p.g*T x)=3*(p.g*x)+p.g := by
    rw [Nat.mul_left_comm,z,Nat.mul_add,Nat.mul_left_comm p.g 3,Nat.mul_one]
  omega

theorem sonido {u r t A j : Nat} {q : Nodo} (D i : Nat) (p : Nodo)
    (o : p.g%2=1) (h : (j,q) ∈ buscar u r i D p) (v : Vale t A q) :
    i≤j ∧ j≤i+D ∧ Vale t (iterar (j-i) A) p ∧ q.g%2=1 := by
  induction D generalizing i p with
  | zero =>
    rw [buscar] at h
    split at h
    · split at h
      · simp only [List.append_nil,List.mem_singleton,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [Nat.sub_self]
        exact ⟨by omega,by omega,v,o⟩
      · simp at h
    contradiction
  | succ D ih =>
    rw [buscar] at h
    split at h
    case isFalse => contradiction
    rcases List.mem_append.mp h with x|x
    · split at x
      · rw [List.mem_singleton,Prod.mk.injEq] at x
        obtain ⟨rfl,rfl⟩ := x
        rw [Nat.sub_self]
        exact ⟨by omega,by omega,v,o⟩
      contradiction
    rcases List.mem_append.mp x with l|l
    · obtain ⟨a,b,c,d⟩ := ih (i+1) (par p) o l
      rw [show j-i=j-(i+1)+1 by omega,sumar _ 1]
      exact ⟨by omega,by omega,volver o (Or.inl c),d⟩
    obtain ⟨a,b,c,d⟩ := ih (i+1) (impar p) (by unfold impar; dsimp; omega) l
    rw [show j-i=j-(i+1)+1 by omega,sumar _ 1]
    exact ⟨by omega,by omega,volver o (Or.inr c),d⟩

def Consulta (u r D t A d : Nat) (p : Nodo) :=
    ∃ q, (d,q) ∈ buscar u r 0 D p ∧ Vale t A q

theorem exacta {u r t A d D : Nat} {p : Nodo} (g : 0<u*t+r) (a : Sitio (u*t+r) A)
    (o : p.g%2=1) (b : d≤D) : Consulta u r D t A d p ↔ Vale t (iterar d A) p := by
  constructor
  · rintro ⟨q,h,v⟩
    exact (sonido _ _ _ o h v).2.2.1
  intro v
  simpa only [Consulta,Nat.zero_add] using cubre g a D 0 d p (by omega) b v

def Fila (k t : Nat) (p : Nodo) :=
    let A := (p.a*t+p.b-p.c)/p.g
    Sitio k A ∧ Vale t A p

theorem evaluar {q : Nodo} {t k : Nat} (z : q.g≠0) : Fila k t q ↔ ∃ A, Sitio k A ∧ Vale t A q := by
  constructor
  · intro h
    exact ⟨_,h⟩
  rintro ⟨A,a,h⟩
  unfold Fila
  unfold Vale at h
  rw [h,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero z)]
  exact ⟨a,h⟩

theorem cotejo {u r t d D : Nat} {p : Nodo} (g : 0<u*t+r) (o : p.g%2=1) (b : d≤D) :
    (∃ A, Sitio (u*t+r) A ∧ Vale t (iterar d A) p) ↔
    ∃ q, (d,q) ∈ buscar u r 0 D p ∧ Fila (u*t+r) t q := by
  constructor
  · rintro ⟨A,a,h⟩
    obtain ⟨q,l,v⟩ := (exacta g a o b).mpr h
    have y := (sonido _ _ _ o l v).2.2.2
    exact ⟨q,l,(evaluar (by omega)).mpr ⟨A,a,v⟩⟩
  rintro ⟨q,l,h⟩
  exact ⟨_,h.1,(sonido _ _ _ o l h.2).2.2.1⟩

def Opciones (u r D t A d i E : Nat) (p q : Nodo) :=
    Consulta u r D t A d p ∨ (E≤d ∧ 0<i ∧ Consulta u r D t A d q)

theorem menor {t A d i : Nat} (a : Sitio (2*t+1) A) (b : d≤22) :
    Meta A i (81*t+51) d 12 15 ↔
    12≤d ∧ Opciones 2 1 22 t A d i 15 (bajo 0 1) (bajo 1 2) := by
  unfold Opciones
  rw [exacta (by omega) a (by exact rfl) b,exacta (by omega) a (by exact rfl) b]
  unfold Vale bajo Meta
  dsimp
  omega

theorem mayor {k A d i : Nat} (g : 0<k) (a : Sitio k A) (b : d≤21) :
    Meta A i (162*k+42) d 16 18 ↔
    16≤d ∧ Opciones 1 0 21 k A d i 18 (alto 0 1) (alto 1 2) := by
  unfold Opciones
  have z : Sitio (1*k+0) A := by simpa using a
  rw [exacta (by omega) z (by exact rfl) b,exacta (by omega) z (by exact rfl) b]
  unfold Vale alto Meta
  dsimp
  omega

#print axioms exacta
#print axioms evaluar
#print axioms cotejo
#print axioms menor
#print axioms mayor
end ConsultaSalida
