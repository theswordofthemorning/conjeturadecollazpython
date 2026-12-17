/- Consultas acotadas dentro de la clase estable por R. -/
import TablaOnce
namespace IndiceOnce.Tres
open Banda Ramas Copa Salidas
set_option maxHeartbeats 1000000

def Zona (q : Nat) := ∀ p, p%12=3 → q≤4*p → p≤3072*q → Pregunta p

def Sirve (n p : Afin) : Bool :=
  UnaClase.permite 12 3 p && n.1 ≤ 4*p.1 && n.2 ≤ 4*p.2 &&
  p.1 ≤ 3072*n.1 && p.2 ≤ 3072*n.2

theorem aceptar {v : Nat} {n : Afin} (h : Zona (valor n v)) :
    Acepta (Sirve n) v := by
  intro p _ e
  simp only [Sirve,UnaClase.permite,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,a⟩,b⟩,c⟩,d⟩ := e
  have hm : 12 ∣ p.1*v :=
    Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_mul_right _ v)
  have aa := Nat.mul_le_mul_right v a
  have cc := Nat.mul_le_mul_right v c
  rw [Nat.mul_assoc] at aa cc
  apply h
  · rw [valor,Nat.add_mod,Nat.mod_eq_zero_of_dvd hm,Nat.zero_add,Nat.mod_mod,h2]
  · unfold valor at *
    omega
  · unfold valor at *
    omega

def Hoja (a b : Nat) := ∀ v, Zona (a*v+b) → Pregunta (a*v+b)

theorem cert {a b : Nat} (qs : List Afin)
    (e : valido (Sirve (a,b)) (a,b) (2*a,2*b) qs=true) : Hoja a b := by
  intro v h
  have z := encadenar (a,b) (2*a,2*b) v qs (aceptar (n:=(a,b)) h) e
  simpa only [Pregunta,valor,Nat.mul_assoc,Nat.mul_add] using z

theorem partir {a b : Nat} (l : Hoja (2*a) b) (u : Hoja (2*a) (b+a)) :
    Hoja a b := by
  intro v h
  rcases ramas_paridad a b v with e|e <;> rw [e] at h ⊢
  · exact l _ h
  · exact u _ h

def Tabla := ∀ b, b%12=11 → b≤108 → Hoja 108 b

theorem aplica (c : Tabla) (q : Nat) (p : q%12=11) (h : Zona q) : Pregunta q := by
  have e : 108*(q/108)+q%108=q := by omega
  have g := c (q%108) (by omega) (by omega) (q/108)
  rw [e] at g
  exact g h

theorem falla (c : Tabla) (q : Nat) (p : q%12=11) (h : ¬Pregunta q) :
    ∃ r, r%12=3 ∧ q≤4*r ∧ r≤3072*q ∧ ¬Pregunta r := by
  apply Classical.byContradiction
  intro f
  exact h (aplica c q p (fun r s a b => Classical.byContradiction (fun z => f ⟨r,s,a,b,z⟩)))

theorem trasladar (k : Nat) :
    Pregunta (12*k+3) ↔ Junta (9*k+2) (81*k+20) := by
  have a : Junta (2*(12*k+3)-1) (9*k+2) := by
    refine ⟨3,0,?_⟩
    simp only [iterar]
    rw [paso (x:=2*(12*k+3)-1) (36*k+8) (by omega),paso (x:=36*k+8) (18*k+4) (by omega),paso (9*k+2) (by omega)]
  have b : Junta (2*(2*(12*k+3))-1) (81*k+20) := by
    refine ⟨4,0,?_⟩
    simp only [iterar]
    rw [paso (x:=2*(2*(12*k+3))-1) (72*k+17) (by omega),paso (x:=72*k+17) (108*k+26) (by omega),
      paso (x:=108*k+26) (54*k+13) (by omega),paso (81*k+20) (by omega)]
  exact ⟨fun h => TresUnos.trans (SaltoTrece.vuelta a) (TresUnos.trans h b),
         fun h => TresUnos.trans a (TresUnos.trans h (SaltoTrece.vuelta b))⟩

theorem criterio (c : Tabla) :
    UnaClase.Todas ↔ ∀ k, Junta (9*k+2) (81*k+20) := by
  constructor
  · intro h k
    exact UnaClase.reunion h (by omega) (by omega)
  intro h
  apply Franja.criterio.mpr
  intro K
  refine ⟨K,Nat.le_refl K,?_⟩
  intro q p _ _
  apply aplica c q p
  intro r t _ _
  have e := (trasladar (r/12)).mpr (h _)
  rwa [show 12*(r/12)+3=r by omega] at e

#print axioms cert
#print axioms falla
#print axioms trasladar
#print axioms criterio
end IndiceOnce.Tres
