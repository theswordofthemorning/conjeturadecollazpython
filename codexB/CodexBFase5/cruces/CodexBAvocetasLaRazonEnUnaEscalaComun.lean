import CodexBAvocetasCadaRelojConErrorDeUnaUnidad

/- Codex B · R1147 · Avocetas. Se normalizan los dos relojes a un denominador dos por tres a la Q. El numerador queda definido por las dos diferencias con signo trasladadas por Q. -/
namespace CodexBAvocetasLaRazonEnUnaEscalaComun
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasReflejo (retro simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLasDosEscalasDelReflejo (escala cae pos suelo tope)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (extra adicion)
open CodexBAvocetasUnSextoDelFactor (seis)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero)
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H I J K L M N P Q R U V W X Y Z : ℕ}
open CodexBAvocetasCadaRelojConErrorDeUnaUnidad (Entre Reloj reloj)

def Razon (x y U V : ℕ) :=
  x*U≤y*V+(U+V) ∧ y*V≤x*U+(U+V)

theorem amplia (h : Entre c U V) (m : ℕ) : Entre c (m*U) (m*V) := by
  obtain ⟨p,q⟩ := h
  have a := Nat.mul_le_mul_left m p
  have b := Nat.mul_le_mul_left m q
  constructor <;> nlinarith only [a,b]

theorem junta (h : Entre x Z U) (f : Entre y Z V) : Razon x y U V := by
  unfold Entre at h f
  unfold Razon
  omega

theorem escalaR (p : 0<F) :
    Razon x y (F*U) (F*V) ↔ Razon x y U V := by
  unfold Razon
  rw [mul_left_comm x,mul_left_comm y,←mul_add,←mul_add,←mul_add]
  exact and_congr (Nat.mul_le_mul_left_iff p) (Nat.mul_le_mul_left_iff p)

theorem reduce (h : Razon x y (2^j*3^a) (2^i*3^b)) (l : i≤Q) (f : b≤Q) :
    Razon x y (2^(Q+j-i)*3^(Q+a-b)) (2^Q*3^Q) := by
  rw [←escalaR (by positivity : 0<2^i*3^b)]
  rw [show 2^i*3^b*(2^(Q+j-i)*3^(Q+a-b))=2^Q*3^Q*(2^j*3^a) by
    calc
      _ = (2^i*2^(Q+j-i))*(3^b*3^(Q+a-b)) := by ring
      _ = _ := by
        rw [←pow_add,←pow_add,Nat.add_sub_of_le (by omega : i≤Q+j),
          Nat.add_sub_of_le (by omega : b≤Q+a),pow_add,pow_add];ring,
    mul_comm (2^i*3^b)]
  exact (escalaR (by positivity : 0<2^Q*3^Q)).mpr h

theorem causa (l : i≤Q) (v : j≤Q) (g : iterar i X=iterar j Y)
    (f : Reloj b x X i) (h : Reloj b y Y j) :
    ∃ u≤2*Q, ∃ w≤2*Q, Razon x y (2^u*3^w) (2^Q*3^Q) := by
  obtain ⟨a,r,p⟩ := f
  obtain ⟨c,k,q⟩ := h
  have z := amplia p (2^j)
  rw [g,mul_left_comm (2^j) (2^i),mul_left_comm (2^j) (2^b)] at z
  have t := amplia q (2^i)
  rw [mul_left_comm (2^i) (2^b)] at t
  exact ⟨Q+j-i,by omega,Q+a-c,by omega,
    reduce ((escalaR (by positivity : 0<2^b)).mp (junta z t)) l (by omega)⟩

end CodexBAvocetasLaRazonEnUnaEscalaComun
#print axioms CodexBAvocetasLaRazonEnUnaEscalaComun.amplia
#print axioms CodexBAvocetasLaRazonEnUnaEscalaComun.junta
#print axioms CodexBAvocetasLaRazonEnUnaEscalaComun.escalaR
#print axioms CodexBAvocetasLaRazonEnUnaEscalaComun.reduce
#print axioms CodexBAvocetasLaRazonEnUnaEscalaComun.causa
