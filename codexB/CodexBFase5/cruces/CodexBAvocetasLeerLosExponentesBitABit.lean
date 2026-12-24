import CodexBAvocetasUnIntervaloParaUnaRazonDePotenciasEnormes

/- Codex B · R1656 · Avocetas. Se certifican potencias de dos y tres a partir del número de bits de los exponentes. Las operaciones del certificado no construyen esas potencias. -/
namespace CodexBAvocetasLeerLosExponentesBitABit
open CodexBAvocetasDosFraccionesConsecutivas (Par)
open CodexBAvocetasLosDosBordesEnUnaSolaLectura (cociente division exacto exacto_sup)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef borde)
open CodexBAvocetasElBordeReducidoDeLasDosPreguntas (reducido)
open CodexBAvocetasLaTasaQueImponeElTamanoDelOrigen (cuota divisor tramo)
open CodexBAvocetasElBordeQueAprovechaLaFaltaDeCiclosCortos (borde_nuevo)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasUnIntervaloParaUnaRazonDePotenciasEnormes (Encierra paso sube doble)

def caja (S x y : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
| 0, _, _ => (S,S)
| i+1, a, b => paso S (x^(a%2)) (y^(b%2)) (caja S x y i (a/2) (b/2))

theorem encierra (p : 0<S) (g : 0<y) (l : a<2^i) (t : b<2^i) (x : ℕ) :
    Encierra S (x^a) (y^b) (caja S x y i a b) := by
  induction i generalizing a b with
  | zero =>
    rw [show a=0 by norm_num at l;omega,show b=0 by norm_num at t;omega]
    simp [Encierra,caja]
  | succ i ih =>
    rw [pow_succ] at l t
    have u := ih ((Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr l)
      ((Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr t)
    have h := sube u p (by positivity : 0<y^(b%2)) (x^(a%2))
    rw [doble,doble] at h
    exact h

theorem lee {I : ℕ × ℕ} (h : Encierra S X Y I) (p : 0<S) (g : 0<Y)
    (e : S<I.1) (l : (q+1)*S≤q*I.1) (u : (q-1)*I.2<q*S) :
    Y<X ∧ cociente X Y=q := by
  have t : Y<X := Nat.lt_of_mul_lt_mul_left
    ((Nat.mul_lt_mul_of_pos_right e g).trans_le h.1)
  have r := division (q:=q) g t
  refine ⟨t,le_antisymm (r.mpr ?_) (le_of_not_gt ?_)⟩
  · apply Nat.le_of_mul_le_mul_left _ p
    have v : (q+1)*S*Y≤q*(S*X) := (Nat.mul_le_mul_right Y l).trans
      (by rw [mul_assoc q];exact Nat.mul_le_mul_left _ h.1)
    rw [mul_comm (q+1),mul_assoc S,mul_left_comm q S] at v
    exact v
  intro b
  have z : q-1+1=q := by omega
  have a := (division (q:=q-1) g t).mp (show cociente X Y≤q-1 by omega)
  rw [z] at a
  have v : S*(q*Y)≤(q-1)*(I.2*Y) := (Nat.mul_le_mul_left S a).trans
    (by rw [mul_left_comm S (q-1)];exact Nat.mul_le_mul_left _ h.2)
  rw [mul_left_comm S q,←mul_assoc,←mul_assoc] at v
  exact (Nat.mul_lt_mul_of_pos_right u g).not_ge v

end CodexBAvocetasLeerLosExponentesBitABit
#print axioms CodexBAvocetasLeerLosExponentesBitABit.encierra
#print axioms CodexBAvocetasLeerLosExponentesBitABit.lee
