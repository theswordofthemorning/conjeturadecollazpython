import CodexBAvocetasLosTresDigitosDeUnaVuelta

/- Codex B · R943 · Avocetas. La elección que conserva la mitad vuelve al punto de partida si la potencia de dos devuelve su resto. Todo recorrido de flechas verifica la congruencia necesaria. -/
namespace CodexBAvocetasElRecorridoEnLaMismaMitad
open CodexBAvocetasCincoReglasParaSeguirUnFallo (Legal mueve)
open CodexBAvocetasContarLasGananciasDeTritos (gana)
open CodexBAvocetasLaFraccionDeUnaExcepcion (suma afin)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBAvocetasElOrdenCompletoDelDos (divide_orden)
open CodexBVentanaTernaria (largo periodo)
variable {x y z a b c d i j k m n p w D : ℕ} {e : Fin 5} {S : ℕ → ℕ}

open CodexBAvocetasLosTresDigitosDeUnaVuelta (Dentro Flecha siguiente elige)

def Ruta (D : ℕ) (S : ℕ → ℕ) :=
  (∀ i, Dentro D (S i)) ∧ ∀ i, Flecha D (S i) (S (i+1))

def Vuelta (D a m : ℕ) := ∃ S, Ruta D S ∧ S 0=a ∧ ∀ i, S (i+m)=S i

def gira (D a : ℕ) := fun n : ℕ=>(siguiente D)^[n] a

theorem paso (D a n : ℕ) : gira D a (n+1)=siguiente D (gira D a n) :=
  Function.iterate_succ_apply' ..

theorem posicion (o : D%2=1) (l : Dentro D a) (n : ℕ) :
    Dentro D (gira D a n) ∧ (gira D a n≤D ↔ a≤D) := by
  induction n with
  | zero => exact ⟨l,Iff.rfl⟩
  | succ n ih =>
    have h := elige o ih.1
    rw [paso]
    exact ⟨h.2.1,h.2.2.trans ih.2⟩

theorem ruta (o : D%2=1) (l : Dentro D a) : Ruta D (gira D a) := by
  refine ⟨fun i=>(posicion o l i).1,fun i=>?_⟩
  rw [paso]
  exact (elige o (posicion o l i).1).1

theorem resto (h : Ruta D S) (n : ℕ) : 2^n*S n≡S 0 [MOD D] := by
  induction n with
  | zero => rw [pow_zero,one_mul]
  | succ n ih =>
    obtain ⟨j,_,t⟩ := h.2 n
    rw [pow_succ,mul_assoc,t]
    have r : S n+j*D ≡ S n [MOD D] := Nat.add_mul_mod_self_right _ _ _
    exact (r.mul_left _).trans ih

theorem unicos (a₁ : Dentro D a) (b₁ : Dentro D b) (p : a≤D ↔ b≤D)
    (q : a≡b [MOD D]) : a=b := by
  unfold Dentro at *
  have d : 0<D := by omega
  by_cases r : a≤D
  · have e := p.mp r
    have t : a%D=if a=D then 0 else a := by
      split
      · subst a;simp
      exact Nat.mod_eq_of_lt (by omega)
    have v : b%D=if b=D then 0 else b := by
      split
      · subst b;simp
      exact Nat.mod_eq_of_lt (by omega)
    rw [Nat.ModEq,t,v] at q
    split_ifs at q <;> omega
  have e := p.not.mp r
  rw [Nat.ModEq,Nat.mod_eq_sub_mod (by omega : D≤a),Nat.mod_eq_sub_mod (by omega : D≤b),
    Nat.mod_eq_of_lt (by omega : a-D<D),Nat.mod_eq_of_lt (by omega : b-D<D)] at q
  omega

theorem suficiente (o : D%2=1) (l : Dentro D a) (r : 2^m≡1 [MOD D]) :
    Vuelta D a m := by
  have t := ruta o l
  have c : gira D a m=a := by
    have h := (r.mul_right (gira D a m)).symm.trans (resto t m)
    rw [one_mul] at h
    exact unicos (t.1 m) l (posicion o l m).2 h
  refine ⟨_,t,rfl,fun i=>?_⟩
  unfold gira at *
  rw [Function.iterate_add_apply,c]

theorem necesario (g : Vuelta D a m) (p : Nat.Coprime D a) : 2^m≡1 [MOD D] := by
  obtain ⟨S,t,h,l⟩ := g
  have r := resto t m
  rw [show S m=S 0 from by simpa using l 0,h] at r
  apply Nat.ModEq.cancel_left_of_coprime p.gcd_eq_one
  rwa [mul_comm a (2^m),mul_one]

end CodexBAvocetasElRecorridoEnLaMismaMitad
#print axioms CodexBAvocetasElRecorridoEnLaMismaMitad.paso
#print axioms CodexBAvocetasElRecorridoEnLaMismaMitad.posicion
#print axioms CodexBAvocetasElRecorridoEnLaMismaMitad.ruta
#print axioms CodexBAvocetasElRecorridoEnLaMismaMitad.resto
#print axioms CodexBAvocetasElRecorridoEnLaMismaMitad.unicos
#print axioms CodexBAvocetasElRecorridoEnLaMismaMitad.suficiente
#print axioms CodexBAvocetasElRecorridoEnLaMismaMitad.necesario
