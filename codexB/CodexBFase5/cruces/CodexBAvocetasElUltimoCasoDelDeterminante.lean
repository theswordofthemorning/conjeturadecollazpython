import CodexBAvocetasDosRelojesVecinos

/- Codex B · R1063 · Avocetas. Cuando la visita corta dura un paso, la ecuación se reduce a la diferencia entre un múltiplo de tres y una potencia de dos. Se reúnen todos los casos bajo la misma estimación. -/
namespace CodexBAvocetasElUltimoCasoDelDeterminante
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
open CodexBAvocetasElErrorAntesDelCorte (Franja entre salto determinante)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad)
open CodexBAvocetasElTerminoQueSobrevive (Unidad Visible Sumas Nivel termino)
open CodexBAvocetasCuandoSeSeparanLosRelojes (dte prod Cota cuatro)
open CodexBAvocetasUnSoloPasoEntreLlegadas (caso)
variable {X Y C P D A B V L : ℤ}
open CodexBAvocetasDosRelojesVecinos (dos)

theorem separa (n : ℕ) : (2:ℤ)^n%3≠0 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ];omega

theorem dos_terminos (s : Sumas C) (x : Unidad X) (y : Unidad Y)
    (h : 0<X) (l : 0<Y) (e : X≠Y) (r : P≤5*(X+Y)) :
    Cota C P (X-Y) := by
  have z : Unidad 0 := .inl rfl
  have a : Unidad (-Y) := by simpa [Unidad] using y
  have b := s.2 X (-Y) 0 0 x a z z (by unfold Visible;intros;omega)
  have c := s.2 (-Y) X 0 0 a x z z (by unfold Visible;intros;omega)
  rw [abs_of_pos h,add_zero,add_zero,←sub_eq_add_neg] at b
  rw [abs_neg,abs_of_pos l,add_zero,add_zero,add_comm,←sub_eq_add_neg] at c
  rcases le_total X Y with f|f
  · exact ⟨Y,l.le,by omega,c⟩
  exact ⟨X,h.le,by omega,b⟩

theorem distinto (s : Sumas C) (t : 1≤a) (j k : ℕ) (e : D=2^j*3^a-2^k)
    (r : P≤5*(2^j*3^a+2^k)) : Cota C P D := by
  rw [e]
  apply dos_terminos s _ _ (by positivity) (by positivity) _ r
  · exact .inr ⟨j,a,abs_of_pos (by positivity)⟩
  · exact .inr ⟨k,0,by rw [pow_zero,mul_one,abs_of_pos (by positivity)]⟩
  intro b
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
  rw [pow_succ,←mul_assoc] at b
  have := separa k
  omega

theorem completo (g : Caso d i p q r s n m) (h : 0 < i) (e : i<2^d)
    (f : Sumas C) :
    Cota C (prod n m (tramo d i n) (tramo d i m))
      (dte p q r s n m (tramo d i n) (tramo d i m)) := by
  rcases Nat.eq_or_lt_of_le (show 1≤m from g.corto.1) with l|l
  · subst m
    obtain ⟨_,rfl,rfl,u,v⟩ := caso g h e
    have a := u.symm.le.trans (orden g).1
    rw [u]
    unfold dte det prod
    rcases v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · apply distinto f a 0 (n+2)
      · push_cast;ring
      rw [pow_add]
      norm_num
      have := show (0:ℤ)≤2^n by positivity
      omega
    apply distinto f a 2 n
    · push_cast;ring
    norm_num
    have := show (0:ℤ)≤3^tramo d i n by positivity
    omega
  exact dos g l h e f

end CodexBAvocetasElUltimoCasoDelDeterminante
#print axioms CodexBAvocetasElUltimoCasoDelDeterminante.separa
#print axioms CodexBAvocetasElUltimoCasoDelDeterminante.dos_terminos
#print axioms CodexBAvocetasElUltimoCasoDelDeterminante.distinto
#print axioms CodexBAvocetasElUltimoCasoDelDeterminante.completo
