/- Qué consultas se necesitan para conectar un índice con la raíz. -/
import UnaClase
namespace IndiceOnce
open Salidas Copa Banda Ramas
set_option maxHeartbeats 2000000

def Pregunta (q : Nat) := Une q (2*q)
def Antes (Q : Nat) := ∀ q, q%12=11 → q<Q → Pregunta q
def Anterior (Q p : Afin) : Bool :=
  UnaClase.permite 12 11 p && p.1 ≤ Q.1 && p.2 < Q.2
def Nueve (p : Afin) : Afin := (9*p.1,9*p.2)

theorem aceptar {Q : Afin} {v : Nat} (h : Antes (valor Q v)) :
    Acepta (Anterior Q) v := by
  intro p _ e
  simp only [Anterior, UnaClase.permite, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at e
  apply h
  · have d : 12 ∣ p.1*v :=
      Nat.dvd_trans (Nat.dvd_of_mod_eq_zero e.1.1.1) (Nat.dvd_mul_right _ v)
    rw [valor,Nat.add_mod,Nat.mod_eq_zero_of_dvd d,Nat.zero_add,Nat.mod_mod,e.1.1.2]
  · have := Nat.mul_le_mul_right v e.1.2
    unfold valor
    omega

def Hoja (a b : Nat) := ∀ v, 1<a*v+b → Antes (9*(a*v+b)) → Cae (a*v+b)

theorem cert {a b : Nat} (z : Afin) (qs : List Afin)
    (e : valido (Anterior (Nueve (a,b))) (a,b) z qs=true)
    (p : 0<z.2 ∧ z.1≤a ∧ (z.2<b ∨ (z.2=b ∧ b=1 ∧ z.1<a))) :
    Hoja a b := by
  intro v hv h
  have hh : Antes (valor (Nueve (a,b)) v) := by
    simpa only [valor,Nueve,Nat.mul_assoc,Nat.mul_add] using h
  refine ⟨valor z v,?_,?_,encadenar (a,b) z v qs (aceptar hh) e⟩
  · unfold valor
    omega
  · unfold valor
    have := Nat.mul_le_mul_right v p.2.1
    rcases p.2.2 with l|⟨l,w,k⟩
    · omega
    · have u : 0<v := Nat.pos_of_ne_zero (by intro j; rw [j,Nat.mul_zero] at hv; omega)
      have := Nat.mul_lt_mul_of_pos_right k u
      omega

theorem partir {a b : Nat} (l : Hoja (2*a) b) (u : Hoja (2*a) (b+a)) :
    Hoja a b := by
  intro v hv h
  rcases ramas_paridad a b v with e|e <;> rw [e] at hv h ⊢
  · exact l _ hv h
  · exact u _ hv h

def Tabla := ∀ b, 0<b → b≤12 → Hoja 12 b

theorem cae (c : Tabla) (n : Nat) (hn : 1<n) (h : Antes (9*n)) : Cae n := by
  let b := (n-1)%12+1
  have e : 12*((n-1)/12)+b=n := by
    unfold b
    omega
  have a := c b (by unfold b; omega) (by unfold b; omega) ((n-1)/12)
  rw [e] at a
  exact a hn h

theorem raiz (c : Tabla) {Q : Nat} (h : Antes Q) (n : Nat)
    (hn : 0<n) (hl : 9*n≤Q) : Une n 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n=1
    · rw [h1]; exact identidad _
    obtain ⟨y,hy,hg,he⟩ := cae c n (by omega) (fun q r l => h q r (by omega))
    exact he.encadena (ih y hg hy (by omega))

def Minimo (n : Nat) := 1<n ∧ ¬Une n 1 ∧ ∀ y, 0<y → y<n → Une y 1

theorem banda (c : Tabla) {n : Nat} (m : Minimo n) :
    ∃ q, q%12=11 ∧ n≤2*q ∧ q<9*n ∧ ¬Pregunta q := by
  apply Classical.byContradiction
  intro e
  have : Antes (9*n) := by
    intro q r l
    by_cases b : n≤2*q
    · exact Classical.byContradiction (fun u => e ⟨q,r,b,l,u⟩)
    exact (m.2.2 q (by omega) (by omega)).encadena (m.2.2 (2*q) (by omega) (by omega)).inv
  exact m.2.1 (raiz c this n (by have := m.1; omega) (by omega))

theorem trasladar (k : Nat) :
    Pregunta (12*k+11) ↔ Junta (9*k+8) (81*k+74) := by
  have a : Junta (2*(12*k+11)-1) (9*k+8) := by
    refine ⟨3,0,?_⟩
    simp only [iterar]
    rw [paso (x:=2*(12*k+11)-1) (36*k+32) (by omega),paso (x:=36*k+32) (18*k+16) (by omega),paso (9*k+8) (by omega)]
  have b : Junta (2*(2*(12*k+11))-1) (81*k+74) := by
    refine ⟨4,0,?_⟩
    simp only [iterar]
    rw [paso (x:=2*(2*(12*k+11))-1) (72*k+65) (by omega),paso (x:=72*k+65) (108*k+98) (by omega),
      paso (x:=108*k+98) (54*k+49) (by omega),paso (81*k+74) (by omega)]
  exact ⟨fun h => TresUnos.trans (SaltoTrece.vuelta a) (TresUnos.trans h b),
         fun h => TresUnos.trans a (TresUnos.trans h (SaltoTrece.vuelta b))⟩

#print axioms cert
#print axioms banda
#print axioms trasladar
end IndiceOnce
