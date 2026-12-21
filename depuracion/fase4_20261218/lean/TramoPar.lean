import TablaVecino

/- Progresiones de paso 2^16 a. La condición sobre a se necesita sólo en
   la bifurcación. Al entrar en el paso 16 basta que el peso sea positivo. -/
namespace EnlacePar
open Salidas Reinicios Letras Cota Raices QuinceMenos IgualdadIdentitaria
variable {k x r a t i n : ℕ}

theorem unos (hk : 0<k) (e : peso k x=k) :
    iterar k x = 3 * iterar k (x-1) + 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [sumaPeso] at e
    have u := tope k x
    simp only [peso] at e
    have odd : iterar k x % 2=1 := by omega
    rw [sumar,sumar]
    change T (iterar k x) = 3*T (iterar k (x-1)) + 2
    by_cases p : k=0
    · subst k
      simp only [iterar] at odd ⊢
      unfold T
      split_ifs <;> omega
    · have d := ih (by omega) (by omega)
      unfold T
      split_ifs <;> omega

def entrada (r a t : ℕ) := r + 2^16*(a*t)
def bitEn (r a t j : ℕ) := Letras.bit (iterar (16+j) (entrada r a t))
def arranque (w : ℕ) : ℕ := if w = 16 then 2 else 0
def destino (j i : ℕ) (b : Bool) : ℕ :=
  if j < 68 ∨ i=1 then siguiente i b else 0

def posicion (r a t : ℕ) : ℕ → ℕ
  | 0 => arranque (peso 16 r)
  | i+1 => destino (16+i) (posicion r a t i) (bitEn r a t i)

def trazo (r a t : ℕ) : ℕ → Option Ficha
  | 0 => some (Letras.inicial r)
  | i+1 => (trazo r a t i).bind (fun f => Letras.paso (16+i) f (bitEn r a t i))

theorem absorbe (j : ℕ) (b : Bool) : destino j 1 b=1 := by
  rw [destino,ite_eq_left (.inr rfl)]
  cases b <;> rfl

theorem seguimiento (r a t n : ℕ) :
    relacion (posicion r a t n) (iterar (16+n) (entrada r a t))
      (iterar (16+n) (entrada r a t - 1)) := by
  induction n with
  | zero =>
    rw [posicion,arranque]
    split
    · rename_i e
      exact primera (unos (by decide) ((alzar 16 r (a*t)).2.trans e))
    · exact .inl rfl
  | succ n ih =>
    rw [posicion,destino,←Nat.add_assoc,sumar (16+n),sumar (16+n)]
    split
    · exact EnlacePar.paso ih
    · exact .inl rfl

theorem vivo (h : 1 < entrada r a t) (hm : Minimo (entrada r a t)) (n : ℕ) :
    posicion r a t n ≠ 1 := by
  intro e
  have s := seguimiento r a t n
  rw [e] at s
  have d := adelante (16+n) (entrada r a t)
  rw [iguales s] at d
  have u := hm.2 _ (by omega : 0<entrada r a t - 1)
    (identicos_trans d (identicos_symm (adelante _ _)))
  omega

theorem necesario (h : 1 < entrada r a t) (hm : Minimo (entrada r a t)) (n : ℕ) :
    ∃ f, trazo r a t n = some f ∧ Valida (16+n) (entrada r a t) f := by
  induction n with
  | zero =>
    have e := alzar 16 r (a*t)
    have b := central h hm (by decide : 0 < 16)
    rw [entrada,e.2] at b
    have p : 3 ∣ 3^peso 16 r * (a*t) :=
      dvd_mul_of_dvd_left (dvd_pow_self 3 (by unfold umbral at b;omega)) _
    refine ⟨Letras.inicial r,rfl,e.2.symm,?_,by simp [Letras.inicial]⟩
    simp only [Letras.inicial,marca,x0,Nat.add_zero,entrada,e.1,
      Nat.add_mod (iterar 16 r),Nat.mod_eq_zero_of_dvd p,Nat.mod_mod]
  | succ n ih =>
    obtain ⟨f,e,d⟩ := ih
    obtain ⟨g,l,c⟩ := Letras.conserva h hm (by omega : 0<16+n) d
    exact ⟨g,by rw [trazo,e]; exact l,c⟩

#print axioms unos
#print axioms vivo
#print axioms necesario
end EnlacePar
