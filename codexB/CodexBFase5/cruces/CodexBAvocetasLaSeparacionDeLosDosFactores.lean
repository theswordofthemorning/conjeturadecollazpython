import CodexBAvocetasMedirCualquierReloj

/- Codex B · R1134 · Avocetas. Una reunión con la rama cero exige dos factores con cociente estrictamente mayor que uno. Se acota su exceso por los dos lados. -/
namespace CodexBAvocetasLaSeparacionDeLosDosFactores
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasReflejo (retro simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLasDosEscalasDelReflejo (escala cae pos suelo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (extra adicion)
open CodexBAvocetasUnSextoDelFactor (seis)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero)
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e h i j k l m n p q r s t u v w x y z A B C D E F G H L M N P Q R U V X : ℕ}
open CodexBAvocetasUnaColumnaJuntoAUnaFraccion (indice rama coef mas cabe delante prefijo llega)
open CodexBAvocetasMedirCualquierReloj (Cerca Vista antes luego)

theorem todas (h : 16*e≤2^b) (l : 1≤s) (g : 16*2^(s+t)≤escala b e) (f : i≤b+s+t)
    (p : ℕ) : Vista b s e p i := by
  rcases le_total i b with a|a
  · exact antes h l a p
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le a
  exact luego h l ((Nat.mul_le_mul_left 16
    (Nat.pow_le_pow_right (by decide) (by omega : n≤s+t))).trans g) p

theorem escala_mas (h : Cerca c U V) (m : ℕ) : Cerca c (m*U) (m*V) := by
  obtain ⟨p,q⟩ := h
  have a := Nat.mul_le_mul_left m p
  have b := Nat.mul_le_mul_left m q
  constructor <;> nlinarith only [a,b]

def Razones (B L R : ℕ) :=
  R<L ∧ R≤4*B*(L-R) ∧ B*(L-R)≤2*R

theorem separa (l : 4≤B) (p : 0<L) (h : 2≤q)
    (a : Cerca (B-1) U L) (b : Cerca (B*q-1) U V) :
    Razones B L (q*V) := by
  have w : 1≤B*q := Nat.mul_pos (by omega) (by omega)
  have n : q*V≥2*V := Nat.mul_le_mul_right _ h
  have y : (B-1)*L+L=B*L := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have z : (B*q-1)*V+V=B*(q*V) := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel w,mul_assoc]
  unfold Cerca at a b
  rw [mul_assoc 16 (B-1)] at a
  rw [mul_assoc 16 (B*q-1)] at b
  have e : 15*L+16*(B*(q*V))≤16*(B*L)+17*V := by omega
  have r : 16*(B*L)≤16*(B*(q*V))+17*L := by omega
  have f : q*V<L := by
    by_contra! g
    have j := Nat.mul_le_mul_left (B-1) g
    have k : (B-1)*(q*V)+q*V=B*(q*V) := by
      rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    omega
  have x : B*(L-q*V)+B*(q*V)=B*L := by
    rw [←mul_add,Nat.sub_add_cancel f.le]
  have v := Nat.mul_le_mul_right (L-q*V) l
  refine ⟨f,?_,?_⟩
  · rw [mul_assoc];omega
  omega

end CodexBAvocetasLaSeparacionDeLosDosFactores
#print axioms CodexBAvocetasLaSeparacionDeLosDosFactores.todas
#print axioms CodexBAvocetasLaSeparacionDeLosDosFactores.escala_mas
#print axioms CodexBAvocetasLaSeparacionDeLosDosFactores.separa
