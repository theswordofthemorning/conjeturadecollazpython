import CodexBAvocetasElGiroObligatorioEnCadaVuelta

/- Codex B · R942 · Avocetas. Las reglas que ganan tritos, en coordenadas reducidas, satisfacen 2b=a+jD con j igual a cero, uno o dos. La recíproca se verifica al multiplicar a y D por un factor impar común. -/
namespace CodexBAvocetasLosTresDigitosDeUnaVuelta
open CodexBAvocetasCincoReglasParaSeguirUnFallo (Legal mueve)
open CodexBAvocetasContarLasGananciasDeTritos (gana)
open CodexBAvocetasLaFraccionDeUnaExcepcion (suma afin)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBAvocetasElOrdenCompletoDelDos (divide_orden)
open CodexBVentanaTernaria (largo periodo)
variable {x y z a b c d i j k m n p w D : ℕ} {e : Fin 5} {S : ℕ → ℕ}

def Dentro (D a : ℕ) := 0<a ∧ a<2*D
def Flecha (D a b : ℕ) := ∃ j≤2, 2*b=a+j*D

theorem escala (o : D%2=1) (u : c%2=1) (l : Flecha D a b) :
    ∃ e, Legal (c*a) e ∧ gana e=1 ∧ mueve (c*D) (c*a) e=3*c*b := by
  obtain ⟨j,t,r⟩ := l
  have p : (c*D)%2=1 := by rw [Nat.mul_mod,u,o]
  have q : (c*a)%2=a%2 := by rw [Nat.mul_mod,u,one_mul,Nat.mod_mod]
  have h : 2*(c*b)=c*a+j*(c*D) := by
    rw [mul_left_comm, r]
    ring
  have g (e : Fin 5) (v : Legal (c*a) e) (z : gana e=1) (s : suma e=j) :
      mueve (c*D) (c*a) e=3*c*b := by
    have m := afin p v
    rw [z,pow_one,pow_one,s,←h] at m
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    rw [m]
    ring
  interval_cases j
  · have v : Legal (c*a) 2 := by simp [Legal];omega
    exact ⟨2,v,rfl,g _ v rfl rfl⟩
  · have v : Legal (c*a) 4 := by simp [Legal];omega
    exact ⟨4,v,rfl,g _ v rfl rfl⟩
  have v : Legal (c*a) 3 := by simp [Legal];omega
  exact ⟨3,v,rfl,g _ v rfl rfl⟩

theorem vuelve (o : D%2=1) (u : c%2=1)
    (l : Legal (c*a) e) (z : gana e=1) (r : mueve (c*D) (c*a) e=3*c*b) :
    Flecha D a b := by
  have q : (c*D)%2=1 := by rw [Nat.mul_mod,u,o]
  have h := afin q l
  rw [z,pow_one,pow_one,r] at h
  refine ⟨suma e,by unfold suma;split_ifs <;> omega,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0<3*c)
  calc
    _ = 2*(3*c*b) := by ring
    _ = _ := h
    _ = _ := by ring

def digito (D a : ℕ) := if a%2=1 then 1 else if a≤D then 0 else 2
def siguiente (D a : ℕ) := (a+digito D a*D)/2

theorem elige (o : D%2=1) (l : Dentro D a) :
    Flecha D a (siguiente D a) ∧ Dentro D (siguiente D a) ∧
    (siguiente D a≤D ↔ a≤D) := by
  refine ⟨⟨digito D a,by unfold digito;split_ifs <;> omega,?_⟩,?_⟩
  · unfold siguiente digito
    split_ifs <;> omega
  unfold Dentro at *
  unfold siguiente digito
  split_ifs <;> omega

end CodexBAvocetasLosTresDigitosDeUnaVuelta
#print axioms CodexBAvocetasLosTresDigitosDeUnaVuelta.escala
#print axioms CodexBAvocetasLosTresDigitosDeUnaVuelta.vuelve
#print axioms CodexBAvocetasLosTresDigitosDeUnaVuelta.elige
