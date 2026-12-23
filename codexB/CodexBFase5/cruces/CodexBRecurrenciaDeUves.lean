import CodexBOperadorDeClases

/- Codex B · Dos coeficientes determinan a cualquier distancia
   todas las clases y todos los pesos. Las condiciones del destino
   sólo intervienen en los valores iniciales. -/
namespace CodexBRecurrenciaDeUves
open CodexBExcesoDeTexto CodexBPesoFormal CodexBOperadorDeClases
open CodexBCincoCopias (Valida)
attribute [local irreducible] porClase
variable {R : Type*} [CommSemiring R] {i : ℕ} {V W : ℕ → R} {u v : R}
variable (X : R) (a : ℕ → Bool)

def Plana (V : ℕ → R) (u : R) := ∀ j, Valida j → V j=u

theorem una (h : Plana V u) : forma X (breve V)=A X*u := by
  norm_num [forma,breve,A,h 0 (by decide),h 1 (by decide),h 3 (by decide),h 7 (by decide)]
  ring

theorem dos (h : Plana V u) (g : Plana W v) :
    forma X (fun j=>breve V j+doble W j)=A X*u+B X*v := by
  norm_num [forma,breve,doble,A,B,h 0 (by decide),h 1 (by decide),h 3 (by decide),
    h 7 (by decide),g 0 (by decide),g 1 (by decide),g 3 (by decide),g 6 (by decide),g 7 (by decide)]
  ring

theorem plana (p : Valida i) (n : ℕ) :
    Plana (porClase X a (n+1)) (porClase X a (n+1) i) :=
  fun _ g=>igual X a g p n

theorem universal (p : Valida i) (n : ℕ) :
    porClase X a (n+3) i=A X*porClase X a (n+2) i+B X*porClase X a (n+1) i := by
  rw [siguiente X a p (n+1)]
  exact dos X (plana X a p (n+1)) (plana X a p n)

def secuencia (X : R) : ℕ → R
  | 0 => 1
  | 1 => A X
  | n+2 => A X*secuencia X (n+1)+B X*secuencia X n

theorem todos (h : Plana (porClase X a 0) u) (n : ℕ) :
    Plana (porClase X a n) (secuencia X n*u) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [secuencia,one_mul];exact h
    | 1 => intro j p;rw [secuencia,primera X a p];exact una X h
    | k+2 =>
      intro j p
      rw [siguiente X a p,dos X (ih (k+1) (by omega)) (ih k (by omega)),
        secuencia,add_mul,mul_assoc,mul_assoc]

theorem once (n : ℕ) : secuencia (0:ℕ) (n+2)=
    43*secuencia 0 (n+1)+2496*secuencia 0 n := by
  rw [secuencia];rfl

theorem sin_peso (n : ℕ) : secuencia (1:ℕ) (n+2)=
    60*secuencia 1 (n+1)+6620*secuencia 1 n := by
  rw [secuencia];rfl

end CodexBRecurrenciaDeUves
#print axioms CodexBRecurrenciaDeUves.dos
#print axioms CodexBRecurrenciaDeUves.universal
#print axioms CodexBRecurrenciaDeUves.todos
#print axioms CodexBRecurrenciaDeUves.once
#print axioms CodexBRecurrenciaDeUves.sin_peso
