import CodexBAntesDeLaCapa25

/- Codex B · Mismo portador en el padre 589759 para toda la
   progresión. De la capa 25 a la 45 quedan exactamente veinte pasos. -/
namespace CodexBCapa25
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBEncuentroDieciseis (viajero en)
open CodexBAntesDeLaCapa25 (base mira control columna)
open CodexBAlcanceDeUnRelevo (fecha radio opcion antes)
open CodexBArranque (rasgo)
open CodexBPadresAltos (todas)
open CodexBDieciochoImpares (inicio)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {i j n h z w k : ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 35000

theorem ausente (p : viajero w) (l : i≤24) (t : 3^26∣iterar i w+1) : False := by
  obtain ⟨c,e⟩ := t
  cases c with
  | zero => omega
  | succ c =>
    rw [Nat.mul_succ] at e
    have a : peso i w ≤24 := (CodexBTrazo.cota i w).trans l
    let m := 3^(26-peso i w)*c
    have e₁ : 3^peso i w*m=3^26*c := by
      rw [show m=3^(26-peso i w)*c from rfl,←mul_assoc,←pow_add,Nat.add_sub_of_le (by omega)]
    have d : 9∣m := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega : 2≤26-peso i w)) _
    have b : 2^i*m≤w := by
      by_contra! g
      have := ImparesSocio.compacto g
      omega
    obtain ⟨y,f⟩ := Nat.exists_eq_add_of_le b
    rw [add_comm] at f
    have q := alzar i y m
    rw [←f] at q
    have s : iterar i y=base := by unfold base;rw [q.2] at e₁;omega
    have v := (rasgo (todas (en p).1)).2.1
    have g : columna y := by
      have : 9∣2^i*m := dvd_mul_of_dvd_right d _
      unfold columna
      omega
    refine mira control g ?_ l s
    intro r a h
    have c := CodexBDieciochoImpares.inicio (en p) a (by omega)
    have t : w=y+2^r*(2^(i-r)*m) := by
      rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (by omega)]
      exact f
    rw [t,(alzar _ _ _).2] at c
    exact c

def puente (z : ℕ) := 2^25*((z+1)/3^12)-65

theorem cubre (z : ℕ) (t : 3^26∣z+1) :
    puente z%589824=589759 ∧ viajero (puente z) ∧
    iterar 25 (puente z)=z ∧ peso 25 (puente z)=12 := by
  obtain ⟨n,e⟩ := t
  have p : 0<n := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at e;omega)
  have v : puente z+65=2^25*(3^14*n) := by
    rw [puente,e,show (3:ℕ)^26=3^12*3^14 by decide,mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
    omega
  have u : puente z%589824=589759 := by omega
  have a : viajero (puente z) := by
    rw [viajero,u]
    decide +kernel
  let b := 3^14*n-1
  have h : puente z=33554367+2^25*b := by unfold b;omega
  have q := alzar 25 33554367 b
  rw [←h,show peso 25 33554367=12 by decide +kernel,
    show iterar 25 33554367=531440 by decide +kernel] at q
  exact ⟨u,a,by unfold b at q;omega,q.2⟩

theorem exacta (t : 3^26∣z+1) (l : 25≤n) : fecha n z=25 := by
  have p := cubre z t
  apply le_antisymm (antes p.2.1 l p.2.2.1)
  by_contra! h
  obtain ⟨_,a,q,g⟩ := (opcion n z).resolve_left (by omega)
  exact ausente q (by omega : fecha n z≤24) (by rw [g];exact t)

theorem veinte (t : 3^26∣iterar (radio 45 w k) w+1) :
    radio 45 w (k+1)=radio 45 w k+20 := by
  rw [radio,exacta t (by decide : 25≤45)]

end CodexBCapa25
#print axioms CodexBCapa25.ausente
#print axioms CodexBCapa25.cubre
#print axioms CodexBCapa25.exacta
#print axioms CodexBCapa25.veinte
