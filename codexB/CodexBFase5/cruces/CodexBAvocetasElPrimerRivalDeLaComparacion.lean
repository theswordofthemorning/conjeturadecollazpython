import CodexBAvocetasLosDosRelojesConLosPrimerosBits

/- Codex B · R1847 · Avocetas. Si se gana la comparación por primera vez a una hora positiva, la pendiente del rival es a lo sumo tres medios de la del origen. -/
namespace CodexBAvocetasElPrimerRivalDeLaComparacion
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen (deshace empate)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Mismas misma)
open CodexBAvocetasLoQueUnaListaDebeConservarAlSubir (Acuerdo)
open CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen (Seguro real)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}

def Opcion (n d k x : ℕ) := iterar k x=iterar d n ∧
  (2^k*3^peso d n<2^d*3^peso k x ∨ (2^k*3^peso d n=2^d*3^peso k x ∧ x<n))

def Busca (n d K : ℕ) := ∃k≤K,Mejor n d k

def Inicial (n d k x : ℕ) := Opcion n d k x ∧ ∀j<k,¬Mejor n d j

theorem opcion : Mejor n d k ↔ ∃x,Opcion n d k x := Iff.rfl

theorem existe_inicial (h : Busca n d K) : ∃k≤K,∃x,Inicial n d k x := by
  classical
  unfold Busca at h
  obtain ⟨l,x,v⟩ := Nat.find_spec h
  exact ⟨_,l,x,v,fun j z r=>Nat.find_min h z ⟨z.le.trans l,r⟩⟩

theorem cola (m : Inicial n d (j+1) x) :
    2^d*3^peso j (T x)≤2^j*3^peso d n := by
  by_contra! h
  exact m.2 j (Nat.lt_succ_self j) ⟨T x,by simpa only [iterar] using m.1.1,Or.inl h⟩

theorem razon (m : Inicial n d k x) (a : 0<k) :
    2*(2^d*3^peso k x)≤3*(2^k*3^peso d n) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  have s : peso (j+1) x≤peso j (T x)+1 := by rw [peso];omega
  calc
    _ ≤ 2*(2^d*3^(peso j (T x)+1)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) s))
    _ = 6*(2^d*3^peso j (T x)) := by rw [pow_succ];ring
    _ ≤ 6*(2^j*3^peso d n) := Nat.mul_le_mul_left _ (cola m)
    _ = _ := by rw [pow_succ];ring

end CodexBAvocetasElPrimerRivalDeLaComparacion
#print axioms CodexBAvocetasElPrimerRivalDeLaComparacion.opcion
#print axioms CodexBAvocetasElPrimerRivalDeLaComparacion.existe_inicial
#print axioms CodexBAvocetasElPrimerRivalDeLaComparacion.cola
#print axioms CodexBAvocetasElPrimerRivalDeLaComparacion.razon
