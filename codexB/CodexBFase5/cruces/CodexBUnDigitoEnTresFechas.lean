import CodexBDosCopiasDeMiradaOpuesta

/- Codex B · R397. Codificación de la paridad por bloques con un solo impar. La divisibilidad final da todas las divisibilidades intermedias. -/
namespace CodexBUnDigitoEnTresFechas
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBCopiasEnProgresion (positivo)
open CodexBDosBloquesDeParidad (Iguales criterio)
open IgualdadIdentitaria (Identicos LlegaA1 Collatz llega_a_1_iff)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

def tinta : ℕ → ℕ → ℤ
  | 0, _ => 0
  | k+1, x => 3^k*↑(x%2)+8*tinta k (T x)

def Lee (x : ℕ) (q p : ℤ) (n : ℕ) (r : ℤ) :=
  8^n*r=3^n*p+q*tinta n x

def Admite (x : ℕ) (q p : ℤ) (n : ℕ) := ∃ r, Lee x q p n r

def Siempre (x : ℕ) (q p : ℤ) := ∀ n, Admite x q p n

theorem separa : IsCoprime (8:ℤ) 3 := ⟨-1,3,by decide⟩

theorem cero : Lee x q p 0 r ↔ r=p := by simp [Lee,tinta]

theorem uno : Lee x q p 1 r ↔ 8*r=3*p+q*↑(x%2) := by simp [Lee,tinta]

theorem parte (x m n : ℕ) :
    tinta (m+n) x=3^n*tinta m x+8^m*tinta n (iterar m x) := by
  induction m generalizing x with
  | zero => simp [tinta,iterar]
  | succ m ih =>
    rw [Nat.succ_add,tinta,ih,tinta,iterar,pow_add,pow_succ]
    ring

theorem prolonga (a : Lee x q p m r) (b : Lee (iterar m x) q r n s) :
    Lee x q p (m+n) s := by
  unfold Lee at *
  rw [parte,pow_add,pow_add]
  linear_combination 8^m*b + 3^n*a

theorem abre (e : Lee x q p (m+n) s) :
    ∃ r, Lee x q p m r ∧ Lee (iterar m x) q r n s := by
  unfold Lee at *
  rw [parte,pow_add,pow_add] at e
  have t : (8:ℤ)^m ∣ 3^n*(3^m*p+q*tinta m x) := by
    refine ⟨8^n*s-q*tinta n (iterar m x),?_⟩
    linear_combination -e
  obtain ⟨r,u⟩ := (separa.pow).dvd_of_dvd_mul_left t
  refine ⟨r,u.symm,?_⟩
  apply mul_left_cancel₀ (show (8:ℤ)^m≠0 by positivity)
  linear_combination e + 3^n*u

theorem corta (e : Admite x q p n) (t : m≤n) : Admite x q p m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le t
  obtain ⟨s,a⟩ := e
  obtain ⟨r,u,_⟩ := abre a
  exact ⟨r,u⟩

theorem prueba : Admite x q p n ↔ (8:ℤ)^n ∣ 3^n*p+q*tinta n x := by
  unfold Admite Lee
  exact exists_congr fun r=>eq_comm

theorem unico (e : Lee x q p n r) (g : Lee x q p n s) : r=s :=
  mul_left_cancel₀ (by positivity : (8:ℤ)^n≠0) (e.trans g.symm)

end CodexBUnDigitoEnTresFechas
#print axioms CodexBUnDigitoEnTresFechas.separa
#print axioms CodexBUnDigitoEnTresFechas.cero
#print axioms CodexBUnDigitoEnTresFechas.uno
#print axioms CodexBUnDigitoEnTresFechas.parte
#print axioms CodexBUnDigitoEnTresFechas.prolonga
#print axioms CodexBUnDigitoEnTresFechas.abre
#print axioms CodexBUnDigitoEnTresFechas.corta
#print axioms CodexBUnDigitoEnTresFechas.prueba
#print axioms CodexBUnDigitoEnTresFechas.unico
