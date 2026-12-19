import PendienteFina

/-!
  Una ficha del filtro finito. Al terminar se conserva toda ficha que
  todavía pueda recibir el signo 1, sin fijar el futuro del parámetro.
-/
namespace Letras
open Raices Salidas Reinicios PrecioLateral Cota QuinceMenos

structure Ficha where
  w : ℕ
  a : Bool
  pide : Bool
deriving DecidableEq

def inicial (r : ℕ) : Ficha := ⟨peso 16 r, marca (x0 r), false⟩
def exige (j : ℕ) (f : Ficha) := f.pide || decide (f.w ≤ umbral j)

def paso (j : ℕ) (f : Ficha) (p : Bool) : Option Ficha :=
  if p=false ∧ (f.w < umbral (j+1) ∨ (f.a=true ∧ exige j f=true)) then none
  else some ⟨f.w+p.toNat, mueve f.a p, !f.a && exige j f⟩

def letra (r t i : ℕ) := Letras.bit (iterar (16+i) (inicio r t))

def ciclo (r t : ℕ) : ℕ → Option Ficha
  | 0 => some (inicial r)
  | i+1 => (ciclo r t i).bind (fun f => paso (16+i) f (letra r t i))

def Valida (j m : ℕ) (f : Ficha) :=
  f.w = peso j m ∧ f.a = marca (iterar j m) ∧
  (f.pide=true → ∀ s, Elige (iterar j m) s → s=1)

theorem sigue_unidad {x : ℕ} (h : x%3≠0) (j : ℕ) : iterar j x%3≠0 := by
  induction j generalizing x with
  | zero => exact h
  | succ j ih => exact ih (unidad h).1

theorem unidad_minimo {j m : ℕ} (h : 1<m) (hm : Minimo m) (hj : 0<j) :
    iterar j m%3≠0 := by
  have z := central h hm (by decide : 0<1)
  have p : m%2=1 := by simp [umbral,peso] at z; omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [iterar]
  apply sigue_unidad
  unfold T
  split <;> omega

theorem conserva {m j : ℕ} {f : Ficha} (h : 1<m) (hm : Minimo m) (hj : 0<j)
    (hf : Valida j m f) :
    ∃ g, paso j f (Letras.bit (iterar j m)) = some g ∧ Valida (j+1) m g := by
  let x := iterar j m
  have hu : x%3≠0 := unidad_minimo h hm hj
  have eq : iterar (j+1) m = T x := by rw [sumar]; rfl
  have ep : peso (j+1) m = f.w + (Letras.bit x).toNat := by
    rw [paridad,hf.1,sumaPeso]
    simp [peso,x]
  have r (a : exige j f = true) (s : ℕ) (es : Elige x s) : s=1 := by
    simp [exige] at a
    rcases a with a|a
    · exact hf.2.2 a _ es
    · have p := lateral h hm hj es
      have := indice es
      rw [hf.1] at a
      omega
  have pasa : ¬(Letras.bit x = false ∧
      (f.w < umbral (j+1) ∨ f.a=true ∧ exige j f=true)) := by
    rintro ⟨b,d|⟨d,e⟩⟩
    · have c := central h hm (by omega : 0<j+1)
      rw [ep,b] at c
      simp at c
      omega
    · have u : x%3=1 := by simpa [hf.2.1,marca,x] using d
      have := r e _ (Elige.decide x u)
      simp [Letras.bit,this] at b
  unfold paso
  rw [ite_eq_right pasa]
  refine ⟨_,rfl,ep.symm,?_,?_⟩
  · rw [eq,(unidad hu).2]
    exact congrArg (fun a => mueve a (Letras.bit x)) hf.2.1
  · change (!f.a && exige j f)=true → _
    simp only [Bool.and_eq_true,Bool.not_eq_true']
    rintro ⟨a,b⟩ s es
    have u : x%3≠1 := by simpa [hf.2.1,marca,x] using a
    rw [eq] at es
    exact r b s (Elige.sigue x s (by omega) es)

theorem requerido {r t : ℕ} (h : 1 < inicio r t) (hm : Minimo (inicio r t)) (n : ℕ) :
    ∃ f, ciclo r t n = some f ∧ Valida (16+n) (inicio r t) f := by
  induction n with
  | zero =>
    refine ⟨_,rfl,(prefijo r t).2.symm,?_,by simp [inicial]⟩
    have p : (salto r*t)%3=0 := by
      unfold salto
      rw [Nat.mul_mod,Nat.mul_mod _ 9]
      simp
    simp only [inicial,marca, Nat.add_zero, (prefijo r t).1,
      Nat.add_mod (x0 r),p, Nat.add_zero, Nat.mod_mod]
  | succ n ih =>
    obtain ⟨f,e,d⟩ := ih
    obtain ⟨g,l,c⟩ := conserva h hm (by omega : 0<16+n) d
    exact ⟨g,by rw [ciclo,e]; exact l,c⟩

theorem periodo {i n : ℕ} (hi : i ≤ n) (r t : ℕ) :
    ciclo r (t+2^n) i = ciclo r t i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have a : inicio r (t+2^n) = inicio r t + 2^(16+i)*(2*(9*2^(n-(i+1)))) := by
      unfold inicio
      rw [pow_add, show 2^n = 2^(i+1) * 2^(n-(i+1)) by
        rw [←pow_add,Nat.add_sub_of_le hi]]
      ring
    have b : letra r (t+2^n) i = letra r t i := by
      unfold letra Letras.bit
      rw [a,(alzar _ _ _).1,show ∀ a b : ℕ, a*(2*b)=2*(a*b) by intros; ring]
      simp
    rw [ciclo,ciclo,ih (by omega),b]

theorem cambia (r t i : ℕ) : letra r (t+2^i) i = !letra r t i := by
  have a : inicio r (t+2^i) = inicio r t + 2^(16+i)*9 := by
    unfold inicio
    rw [pow_add]
    ring
  have p := impar 9 (peso (16+i) (inicio r t)) (by decide)
  unfold letra Letras.bit
  rw [a,(alzar _ _ _).1]
  rcases Nat.mod_two_eq_zero_or_one (iterar (16+i) (inicio r t)) with h|h <;>
    simp [Nat.add_mod _ (3^_ * 9), h,p]

#print axioms unidad_minimo
#print axioms conserva
#print axioms requerido
#print axioms periodo
#print axioms cambia
end Letras
