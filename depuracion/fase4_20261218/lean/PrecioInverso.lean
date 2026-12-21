import PrecioCamino

/- Mínimo de 3^w x entre todas las llegadas de longitud exacta d.
   El valor se calcula hacia atrás. Se incluyen las entradas 1 y 2. -/
namespace PrecioInverso
open Salidas Reinicios Cota PrecioCamino
variable {m d x y i j l t q : ℕ}

def minimo : ℕ → ℕ → ℕ
  | 0,y => y
  | d+1,y => if y%3=2 then min (minimo d (2*y)) (3*minimo d ((2*y-1)/3))
               else minimo d (2*y)

theorem ultimo (d i x : ℕ) :
    bruto (d+i) x=3^peso i (iterar d x)*bruto d x := by
  unfold bruto
  rw [sumaPeso,pow_add]
  ring

theorem final (d x : ℕ) :
    bruto (d+1) x=3^((iterar d x)%2)*bruto d x := by
  rw [ultimo]
  simp [peso]

theorem paso (d t : ℕ) : minimo (d+1) (T t) ≤ 3^(t%2)*minimo d t := by
  by_cases p : t%2=0
  · rw [minimo,p,pow_zero,one_mul,show 2*T t=t by rw [T,ite_eq_left p];omega]
    split
    · exact min_le_left _ _
    · exact le_rfl
  · have g := primer t
    rw [show t%2=1 by omega,pow_one] at g
    rw [minimo,ite_eq_left (show T t%3=2 by omega),
      show (2*T t-1)/3=t by omega,show t%2=1 by omega,pow_one]
    exact min_le_right _ _

theorem menor (d x : ℕ) : minimo d (iterar d x) ≤ bruto d x := by
  induction d with
  | zero => simp [minimo,bruto,peso,iterar]
  | succ d ih =>
    rw [final,Salidas.sumar]
    exact (paso d _).trans (Nat.mul_le_mul_left _ ih)

theorem anterior (d y : ℕ) :
    ∃ t, T t=y ∧ minimo (d+1) y=3^(t%2)*minimo d t := by
  have a : T (2*y)=y := by simp [T]
  rw [minimo]
  split
  next g =>
    rcases le_total (minimo d (2*y)) (3*minimo d ((2*y-1)/3)) with lo|lo
    · refine ⟨2*y,a,?_⟩
      rw [min_eq_left lo]
      simp
    · have r : ((2*y-1)/3)%2=1 := by omega
      refine ⟨(2*y-1)/3,?_,?_⟩
      · rw [T,ite_eq_right (by omega)]
        omega
      · rw [min_eq_right lo,r,pow_one]
  next => exact ⟨2*y,a,by simp⟩

theorem logrado (d y : ℕ) : ∃ x, iterar d x=y ∧ minimo d y=bruto d x := by
  induction d generalizing y with
  | zero => exact ⟨y,rfl,by simp [minimo,bruto,peso]⟩
  | succ d ih =>
    obtain ⟨t,e,f⟩ := anterior d y
    obtain ⟨x,a,b⟩ := ih t
    refine ⟨x,?_,?_⟩
    · rw [Salidas.sumar,a]
      exact e
    · rw [final,a,f,b]

theorem positivo (d : ℕ) (hy : 0<y) : 0<minimo d y := by
  obtain ⟨x,e,f⟩ := logrado d y
  have g : 0<x := by
    by_contra! z
    rw [show x=0 by omega,Precision.cero] at e
    omega
  rw [f,bruto]
  positivity

theorem arriba (d y : ℕ) : minimo d y ≤ 2^d*y := by
  obtain ⟨x,rfl,f⟩ := logrado d y
  rw [f]
  exact BasesPadres.cota d x

theorem doble (d y : ℕ) : minimo (d+1) y ≤ 2*minimo d y := by
  obtain ⟨x,e,f⟩ := logrado d y
  have h := menor (d+1) (2*x)
  simpa [iterar,T,e,f,par] using h

theorem prolongar (d i y : ℕ) :
    minimo (d+i) (iterar i y) ≤ 3^peso i y*minimo d y := by
  obtain ⟨x,e,f⟩ := logrado d y
  have h := menor (d+i) x
  rwa [Salidas.sumar,ultimo,e,←f] at h

theorem primera (d x : ℕ) : minimo d (iterar (d+1) x) ≤ bruto d (T x) :=
  menor d _

def Bueno (d q : ℕ) := ∀ y, 3≤y → 2*q*minimo d y ≤ (q+1)*minimo (d+1) y

def Local (d q : ℕ) := ∀ x, 3≤x → x%2=1 → 3*x<q →
  3 ≤ iterar (d+1) x →
  2*q*minimo d (iterar (d+1) x) ≤ (q+1)*bruto (d+1) x

theorem previo (h : 3 ≤ T t) : 3≤t := by
  rw [T] at h
  split at h <;> omega

theorem avanza (h : Bueno d q) : Bueno (d+1) q := by
  intro y hy
  obtain ⟨t,rfl,f⟩ := anterior (d+1) y
  rw [f]
  have a := Nat.mul_le_mul_left (2*q) (paso d t)
  have b := Nat.mul_le_mul_left (3^(t%2)) (h t (previo hy))
  linarith only [a,b]

theorem despues (h : Bueno d q) (v : d ≤ i) : Bueno i q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le v
  clear v
  induction k with
  | zero => exact h
  | succ k ih => exact avanza ih

theorem finito : Bueno d q ↔ Local d q := by
  constructor
  · intro h x _ _ _ y
    exact (h _ y).trans (Nat.mul_le_mul_left _ (menor (d+1) x))
  · intro h y hy
    obtain ⟨x,rfl,f⟩ := logrado (d+1) y
    rw [f]
    have hx : 3≤x := by
      clear h f
      induction d generalizing x with
      | zero => exact previo hy
      | succ d ih => exact previo (ih (x:=T x) hy)
    have a := Nat.mul_le_mul_left (2*q) (primera d x)
    rcases show x%2=0 ∨ x%2=1 by omega with e|e
    · have g := separa d x
      rw [e,mul_zero] at g
      linarith only [a,Nat.mul_le_mul_left q g.ge,Nat.zero_le (bruto (d+1) x)]
    rcases lt_or_ge (3*x) q with u|u
    · exact h x hx e u hy
    have b := Nat.mul_le_mul_right (3^peso d (T x)) u
    have c := separa d x
    rw [e,mul_one] at c
    have g : bruto (d+1) x=3^peso d (T x)*(3*x) := by
      unfold bruto
      rw [peso,e,pow_add,pow_one]
      ring
    linarith only [a,b,g,Nat.mul_le_mul_left q c.ge]

end PrecioInverso
#print axioms PrecioInverso.logrado
#print axioms PrecioInverso.menor
#print axioms PrecioInverso.doble
#print axioms PrecioInverso.avanza
#print axioms PrecioInverso.finito
