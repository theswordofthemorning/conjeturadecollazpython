import CodexBUveObligada
import CodexBMismoPaso

/- Codex B · De cada acierto de Gao a un test de igualdad
   con fecha y peso fijos para una fila y todas sus traslaciones.
   La fila incluye los dos extremos. -/
namespace CodexBGaoEnBloque
open Salidas Reinicios CodexBMismoPaso Hienas CodexBDensidadGao
open CodexBEncuentroReloj CodexBVueltaAtajo
variable {x y M t k j d u b : ℕ}

def Fila (M d t : ℕ) := ∀ r≤M, Igual d (M*t+r) (M*t)
def Acierto (d x : ℕ) := ∃ j, j≤d ∧ coalescen x j

theorem par (a : coalescen x j) : Igual j x (x+1) := by
  obtain ⟨e,h,_⟩ := a
  have s := suma_cuentas j x
  have q := suma_cuentas j (x+1)
  have r : triples j x=triples j (x+1) := by omega
  have l : 0<triples j x := by
    cases j with
    | zero => simp at e
    | succ n =>
      by_cases f : x%2=0
      · rw [r,triples,ite_eq_right (by omega)];omega
      rw [triples,ite_eq_right f];omega
  have g : saldo 0 j x=saldo 0 j (x+1) := by simp [saldo,h]
  have z : saldo 0 j x+1≤j := by simp [saldo];omega
  refine despues (d:=saldo 0 j x+1) ⟨?_,?_⟩ z
  · rw [pasa,e,g,pasa]
  rw [CodexBVueltaAtajo.cuenta,e,r,g,CodexBVueltaAtajo.cuenta]

theorem sube (h : Acierto d (x%2^d)) : Igual d x (x+1) := by
  obtain ⟨j,l,u⟩ := h
  have v := mueve (despues (par u) l) (x/2^d)
  rw [Nat.add_right_comm _ 1, Nat.mod_add_div] at v
  exact v

theorem bordes : Fila M d t ↔ ∀ r<M, Igual d (M*t+r) (M*t+r+1) := by
  refine ⟨fun a r h=>trans (a r h.le) (sim (a (r+1) h)),?_⟩
  intro p r h
  induction r with
  | zero => exact refl _ _
  | succ r ih => exact trans (sim (p r h)) (ih (by omega))

theorem fallo (h : ¬Fila M d t) :
    ∃ x, t*M≤x ∧ x<(t+1)*M ∧ ¬Acierto d (x%2^d) := by
  rw [bordes] at h
  push Not at h
  obtain ⟨r,l,p⟩ := h
  exact ⟨M*t+r,by rw [mul_comm t];omega,
    by rw [add_mul,one_mul,mul_comm t];omega,mt sube p⟩

theorem traslada (h : Fila (u*2^b) (b+k) t) (q : ℕ) :
    Fila (u*2^b) (b+k) (t+2^k*q) := by
  intro r l
  have g := mueve (h r l) (u*q)
  rw [pow_add] at g
  convert g using 1 <;> ring

theorem fija (h : Fila (u*2^b) (b+k) t) :
    ∃ z w, ∀ q, ∀ r≤u*2^b,
      CodexBTrazo.Trazo (b+k) w (u*2^b*(t+2^k*q)+r) (z+3^w*(u*q)) := by
  let x := u*2^b*t
  refine ⟨iterar (b+k) x,peso (b+k) x,fun q r l=>?_⟩
  have a := alzar (b+k) x (u*q)
  have e : u*2^b*(t+2^k*q)=x+2^(b+k)*(u*q) := by unfold x;rw [pow_add];ring
  obtain ⟨s,v⟩ := traslada h q r l
  rw [e] at s v ⊢
  exact ⟨s.trans a.1,v.trans a.2⟩

end CodexBGaoEnBloque
#print axioms CodexBGaoEnBloque.par
#print axioms CodexBGaoEnBloque.sube
#print axioms CodexBGaoEnBloque.bordes
#print axioms CodexBGaoEnBloque.fallo
#print axioms CodexBGaoEnBloque.traslada
#print axioms CodexBGaoEnBloque.fija
