import CodexBRegreso

/- Codex B · Toda clase de reunión, sea cual sea su destino,
   contiene vueltas finitas de L de longitudes sin límite. -/
namespace CodexBVueltasLargas
open Salidas IgualdadIdentitaria CodexBFila CodexBPrimerExceso CodexBPermanencia
open CodexBEntrada CodexBCima CodexBRecorrido CodexBRayo
open CodexBRegreso CodexBPasoTernario
variable {x m u d i j k : ℕ}

theorem mayor_periodo (t : ∀ i<k, L^[i] x<L^[i+1] x)
    (r : L^[j+1] x=x) : k<j+1 := by
  have u (i : ℕ) (h : i≤k) : x≤L^[i] x := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (ih (by omega)).trans (t i (by omega)).le
  by_contra! f
  have q := (u _ (by omega : j≤k)).trans_lt (t j (by omega))
  omega

theorem construye (p : Raices.Minimo m) (k N : ℕ) :
    ∃ x, N<x ∧ Admite x ∧ Identicos m x ∧ Vuelve x ∧
      (∀ i<k, L^[i] x<L^[i+1] x) ∧ ∀ j, L^[j+1] x=x → k<j+1 := by
  let u := T m
  have q : 0<u := by unfold u;have := (siguiente p).1;omega
  obtain ⟨d,r,v,f⟩ := negativas (siguiente p).2
    (9^(k+1)*(N+6)+1) (2*(k+1)+1)
  change 2^d*u+5=_ at f
  rw [pow_succ,pow_mul,show (3:ℕ)^2=9 by decide,mul_assoc] at f
  let w := 3*v
  have z : 2^d*u+5=9^(k+1)*w := f
  have large : N+6<w := by
    by_contra! h
    have l := Nat.mul_le_mul_left (9^(k+1)) h
    have g := Nat.lt_pow_self (n:=d) (a:=2) (by decide)
    have t := Nat.le_mul_of_pos_right (2^d) q
    omega
  let x := 8^(k+1)*w-5
  have bound := Nat.le_mul_of_pos_left w (show 0<8^(k+1) by positivity)
  have t : x+5=8^(k+1)*w := by unfold x;omega
  let b := 2*(2^d*u)-1
  have e : b+1=2*(2^d*u) := by
    unfold b
    have : 0<2^d*u := by positivity
    omega
  obtain ⟨a,j,g,o⟩ := corre k (show 3∣w from Nat.dvd_mul_right _ _) t
    (by omega : b+1+10=2*(9^(k+1)*w))
  obtain ⟨rel,loop⟩ := cierra_al_bajar p
    (by rw [pow_succ',mul_assoc];exact e : b+1=2^(d+1)*T m) (by omega) a (by omega) g
  exact ⟨x,by omega,a,rel,loop,o,fun _ f=>mayor_periodo o f⟩

theorem cualquier_clase (h : 0<u) (k N : ℕ) :
    ∃ x, N<x ∧ Admite x ∧ Identicos u x ∧ Vuelve x ∧
      (∀ i<k, L^[i] x<L^[i+1] x) ∧ ∀ j, L^[j+1] x=x → k<j+1 := by
  obtain ⟨m,p,g,_⟩ := Raices.existe h
  obtain ⟨x,a,b,e,r⟩ := construye p k N
  exact ⟨x,a,b,identicos_trans g e,r⟩

end CodexBVueltasLargas

#print axioms CodexBVueltasLargas.mayor_periodo
#print axioms CodexBVueltasLargas.construye
#print axioms CodexBVueltasLargas.cualquier_clase
