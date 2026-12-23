import CodexBMismoViajeEnCincoLetras

/- Codex B · R189. Paso inductivo propuesto por Omar.
   La hipótesis compara únicamente dos posiciones de un mismo viaje.
   Cada origen puede tener un prólogo arbitrariamente largo. -/
namespace CodexBInduccionEnCincoLetras
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (lee)
open CodexBOchoFilas (U impares)
open CodexBRetornoDeLetras (sitio)
open CodexBPalabrasDeCincoLetras (Dibujo extiende mantiene tiempo cuenta pasos avanza)
open CodexBCincoPorCuatro (cantidad repeticion)
open CodexBMismoViajeEnCincoLetras (misma identidad)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y i j m b d N : ℕ}
set_option maxHeartbeats 1600000

def Paso (x b N : ℕ) :=
  ∀ i j, N ≤ i → i<j → j ≤ i+cantidad b →
    Dibujo (U^[i] x) (U^[j] x) b → Dibujo (U^[i] x) (U^[j] x) (b+1)

def Estable (x b : ℕ) := ∃ N, Paso x b N

def Periodo (x k : ℕ) := ∃ i d, 0<d ∧ d≤k ∧ U^[d] (U^[i] x)=U^[i] x

theorem prolonga (s : Paso x b N) (a : N ≤ i) (l : i<j) (k : j ≤ i+cantidad b)
    (h : Dibujo (U^[i] x) (U^[j] x) b) (n : ℕ) :
    Dibujo (U^[n+i] x) (U^[n+j] x) b := by
  induction n with
  | zero => simpa only [zero_add] using h
  | succ n ih =>
    have g := (extiende.mp (s _ _ (by omega) (by omega) (by omega) ih)).2
    rwa [Nat.succ_add,Nat.succ_add,Function.iterate_succ_apply',Function.iterate_succ_apply']

theorem induccion (p : Sitio x) (h : Estable x b) : Periodo x (cantidad b) := by
  obtain ⟨N,s⟩ := h
  obtain ⟨i,j,a,l,k,t⟩ := repeticion p b N
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l.le
  refine ⟨i,d,by omega,by omega,?_⟩
  rw [←Function.iterate_add_apply,add_comm]
  apply ((misma (mantiene p i) (mantiene p (i+d))).mp ?_).symm
  intro n
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply]
  exact prolonga s a l (by omega) t n 0 (by omega)

theorem repite (a : U^[d] (U^[m] x)=U^[m] x) (h : m ≤ i) :
    U^[d] (U^[i] x)=U^[i] x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm m,Function.iterate_add_apply,←Function.iterate_add_apply,add_comm d,
      Function.iterate_add_apply,a]

theorem reconoce (e : U^[d] x=x) (f : U^[d] y=y) (l : 0<d)
    (r : d≤b+1) (h : Dibujo x y b) (i : ℕ) : lee (U^[i] x)=lee (U^[i] y) := by
  have t : Function.IsPeriodicPt U d x := e
  have u : Function.IsPeriodicPt U d y := f
  rw [←t.iterate_mod_apply i,←u.iterate_mod_apply i]
  exact h _ (by have := Nat.mod_lt i l;omega)

theorem necesaria (c : Periodo x (b+1)) : Estable x b := by
  obtain ⟨m,d,l,r,e⟩ := c
  exact ⟨m,fun i j a t _ h u _=>reconoce (repite e a) (repite e (a.trans t.le)) l r h u⟩

theorem positivo (p : Sitio x) : 0<x := by unfold Sitio at p;omega

theorem peso (p : Sitio x) (n : ℕ) : cuenta x n≤n := by
  induction n generalizing x with
  | zero => rw [cuenta,tiempo,Reinicios.peso]
  | succ n ih =>
    rw [pasos p]
    have g := ih (sitio p)
    have h : impares x≤1 := (CodexBCincoLetras.cotas _).2.2.1
    omega

theorem dos : Sitio 2 ∧ U 2=2 := by decide +kernel

theorem termina (p : Sitio x) (h : Identicos x 1) (b : ℕ) : Estable x b := by
  have g : Identicos 2 1 := (CodexBAlturasCerradas.igual_primero _).mpr ⟨1,by decide +kernel⟩
  obtain ⟨i,j,t⟩ := (identidad p dos.1).mp (identicos_trans h (identicos_symm g))
  have a : Function.IsFixedPt U 2 := dos.2
  have e : U^[j] 2=2 := a.iterate j
  exact necesaria ⟨i,1,by decide,by omega,by rw [t,e];exact dos.2⟩

end CodexBInduccionEnCincoLetras
#print axioms CodexBInduccionEnCincoLetras.prolonga
#print axioms CodexBInduccionEnCincoLetras.induccion
#print axioms CodexBInduccionEnCincoLetras.necesaria
#print axioms CodexBInduccionEnCincoLetras.peso
#print axioms CodexBInduccionEnCincoLetras.termina
