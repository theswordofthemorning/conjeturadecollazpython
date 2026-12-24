import CodexBAvocetasElPesoDeUnaVisita

/- Codex B · R1057 · Avocetas. Cada reunión da una franja cerrada de anchura dos elevado a menos el peso total, con un solo signo de error. Las dos franjas comparten una misma coordenada. -/
namespace CodexBAvocetasElErrorAntesDelCorte
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBEncuentroDieciseis (continua)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas izq der)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasContraccion (positivo)
open CodexBAvocetasRecortarElIndice (suelo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma menor)
open CodexBAvocetasCopias (puntas amplia)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b d e i j k l m n p q r s t u v w x y z M : ℕ}
open CodexBAvocetasLasDosVisitasAlCorte (rama fin Salto Reparto Caso llega ordena)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasUmbral (crece)
open CodexBAvocetasElPesoDeUnaVisita (tramo inicial destino recorre total orden maximo)
open CodexBAvocetasRestosDeUnaRecta (resto cotas)
open CodexBAvocetasDosRestosUnError (palabra)
open CodexBAvocetasLasDosPendientes (Cerca)
open CodexBAvocetasElDeterminantePequeno (det cota)

def Franja (w y p q n a : ℕ) : Prop :=
  let E : ℤ := 2^n*((y:ℤ)+3^w*q)-3^a*((y:ℤ)+3^w*p)
  0≤E ∧ 2^w*E≤2^n*3^w

theorem escala (h : a≤w) (b : a≤n) :
    (2:ℤ)^w*(2^(n-a)*3^a)≤2^n*3^w := by
  have t : (2:ℤ)^(w-a)≤3^(w-a) := pow_le_pow_left₀ (by decide) (by decide) _
  calc
    (2:ℤ)^w*(2^(n-a)*3^a) = 2^n*(2^(w-a)*3^a) := by
      rw [←mul_assoc,←pow_add,←mul_assoc,←pow_add,show w+(n-a)=n+(w-a) by omega]
    _ ≤ 2^n*(3^(w-a)*3^a) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t (by positivity)) (by positivity)
    _ = _ := by rw [←pow_add,Nat.sub_add_cancel h]

theorem entre (f : iterar n (fin w y p)=fin w y q) (t : peso n (fin w y p)=a)
    (h : a≤w) : Franja w y p q n a := by
  have b := pocos n (fin w y p)
  have l := (cotas n (fin w y p)).2.2.1
  have u := palabra (le_refl n) (fin w y p)
  rw [Nat.sub_self,pow_zero,one_mul] at u
  rw [t] at b
  have z := (mul_le_mul_of_nonneg_left u (by positivity : (0:ℤ)≤2^w))
  rw [t] at z
  have v := z.trans (escala h b)
  unfold resto at l v
  rw [f,t] at l v
  unfold fin at l v
  push_cast at l v
  exact ⟨l,v⟩

theorem salto (h : Salto d i p q n) :
    Franja (peso d i) (iterar d i) p q n (tramo d i n) :=
  entre (destino h) (total h) (Nat.sub_le ..)

theorem cerca (h : Franja w y p q n a) :
    Cerca ((2:ℤ)^w) (3^w) (3^a) (2^n) (y+3^w*(p:ℤ)) (y+3^w*(q:ℤ)) := by
  unfold Franja at h
  dsimp only at h
  unfold Cerca
  rw [abs_sub_comm,abs_of_nonneg h.1]
  exact h.2.trans (by nlinarith [show (0:ℤ)≤3^w*3^a by positivity,
    show (0:ℤ)≤2^n*3^w by positivity])

theorem determinante (g : Caso d i p q r s n m) :
    let a := tramo d i n
    let b := tramo d i m
    (2:ℤ)^peso d i*|det (3^a) (2^n) (3^b) (2^m) p q r s|≤
      32*(3^a+2^n)*(3^b+2^m) :=
  cota (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (cerca (salto g.largo)) (cerca (salto g.corto))

end CodexBAvocetasElErrorAntesDelCorte
#print axioms CodexBAvocetasElErrorAntesDelCorte.escala
#print axioms CodexBAvocetasElErrorAntesDelCorte.entre
#print axioms CodexBAvocetasElErrorAntesDelCorte.salto
#print axioms CodexBAvocetasElErrorAntesDelCorte.cerca
#print axioms CodexBAvocetasElErrorAntesDelCorte.determinante
